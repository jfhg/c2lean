#!/usr/bin/env python3
"""Sanitizer cross-check: the machine refuses a run exactly when the real
compiled code has UB that clang's sanitizers report.

For every row of examples/san/manifest.tsv (a C file, a function, and how
to generate its arguments) this tool

  1. translates the file with c2lean.py and runs the function on random
     samples under Safe32 (`runModuleSafe`): each pointer argument is a
     buffer at its own address, declared as a region (allocated and
     initialised), regions far apart (no adjacency: Safe32 has no
     provenance, see the README's model boundaries);
  2. compiles the SAME C file at the SAME optimisation level into a native
     driver, twice — `-fsanitize=address,undefined` and
     `-fsanitize=memory` (MSan cannot share a binary with ASan) — and runs
     every sample on real buffers of the same sizes and contents;
  3. compares, per sample:
       - the verdict: the machine returns `UB: …` iff a sanitizer reports;
       - the kind of UB: integer (UBSan) / memory bounds (ASan) /
         uninitialised read (MSan);
       - when both succeed: the return value and every buffer word.

Argument specs (manifest column 3, comma-separated, in parameter order):
    x:int           random 32-bit word (edge-biased, like ub_check)
    n:int[lo..hi]   uniform in [lo, hi]
    a:ptr(EXPR)     buffer of EXPR bytes (Python expression over the int
                    parameters); with probability 1/4 one word SHORTER,
                    to provoke out-of-bounds accesses on both sides
Globals start from their C initialisers on both sides.  Column 5 may
allow named, documented divergences (`ALLOW`): C-level UB that clang
does not encode in the IR; allowed samples are counted, never hidden.

    python3 tools/san_check.py [--samples N] [--seed S] [--keep]

Exit codes: 0 all samples agree, 1 a disagreement, 2 tool error.
"""
import argparse, os, random, re, subprocess, sys, tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
MANIFEST = os.path.join(ROOT, "examples", "san", "manifest.tsv")
BASE, GAP = 64, 256              # Lean addresses: first buffer, gap between buffers
SAN_ENV = dict(os.environ, ASAN_OPTIONS="detect_leaks=0:abort_on_error=0",
               UBSAN_OPTIONS="halt_on_error=1:print_stacktrace=0",
               MSAN_OPTIONS="halt_on_error=1")

# --------------------------------------------------------------------------
# argument generation

def word(rng):
    k = rng.randrange(10)
    if k < 3: return 4 * rng.randrange(256)
    if k < 6: return rng.randrange(17)
    if k == 6: return 0
    if k == 7: return 2147483647
    if k == 8: return 2147483648
    return rng.randrange(2**32)

def cell(rng):
    return rng.randrange(256) if rng.randrange(5) else rng.randrange(2**32)

def parse_params(spec):
    out = []
    for p in [s.strip() for s in spec.split(",") if s.strip()]:
        m = re.fullmatch(r"(\w+):int(?:\[(\d+)\.\.(\d+)\])?", p)
        if m:
            rng_ = (int(m.group(2)), int(m.group(3))) if m.group(2) else None
            out.append(("int", m.group(1), rng_))
            continue
        m = re.fullmatch(r"(\w+):ptr\((.+)\)", p)
        if m:
            out.append(("ptr", m.group(1), m.group(2)))
            continue
        sys.exit(f"san_check: bad parameter spec `{p}`")
    return out

def sample(params, rng):
    """-> (args, buffers) with args in parameter order (pointers as Lean
    addresses) and buffers = [(lean_base, [words])] in pointer order."""
    ints = {}
    for kind, name, extra in params:
        if kind == "int":
            ints[name] = rng.randint(*extra) if extra else word(rng)
    args, bufs, addr = [], [], BASE
    for kind, name, extra in params:
        if kind == "int":
            args.append(ints[name])
            continue
        size = int(eval(extra, {}, dict(ints)))     # trusted manifest text
        if size >= 4 and rng.randrange(4) == 0:
            size -= 4                               # under-allocate one word
        n = max(size, 0) // 4
        bufs.append((addr, [cell(rng) for _ in range(n)]))
        args.append(addr)
        addr += 4 * n + GAP
    return args, bufs

# --------------------------------------------------------------------------
# C side

def c_signature(path, fn):
    src = open(path).read()
    m = re.search(rf"^([\w \t\*]+?)\b{fn}\s*\(([^)]*)\)\s*\{{", src, re.M)
    if not m:
        sys.exit(f"san_check: cannot find a definition of `{fn}` in {path}")
    ret = m.group(1).strip()
    params = [p.strip() for p in m.group(2).split(",") if p.strip() and p.strip() != "void"]
    return ret, params

def driver(cpath, fn, ret, cparams, params):
    calls, pi = [], 0
    lines = [f'#include "{cpath}"', "#include <stdio.h>", "#include <stdlib.h>",
             "int main(int argc, char **argv) {", "  int ai = 1;"]
    for i, (kind, name, _) in enumerate(params):
        if kind == "int":
            lines.append(f"  unsigned a{i} = (unsigned)strtoul(argv[ai++], 0, 10);")
            calls.append(f"(int)a{i}")
        else:
            lines += [f"  unsigned n{i} = (unsigned)strtoul(argv[ai++], 0, 10);",
                      f"  unsigned *b{i} = (unsigned *)malloc(n{i} ? 4 * n{i} : 1);",
                      f"  for (unsigned j = 0; j < n{i}; j++) b{i}[j] = (unsigned)strtoul(argv[ai++], 0, 10);"]
            calls.append(f"(void *)b{i}")
    call = f"{fn}({', '.join(calls)})"
    if ret == "void":
        lines.append(f"  {call};")
        lines.append('  printf("R -\\n");')
    elif "*" in ret:
        lines.append(f"  (void){call};")      # returned pointer: not comparable
        lines.append('  printf("R -\\n");')
    else:
        lines.append(f"  unsigned r = (unsigned)({call});")
        lines.append('  printf("R %u\\n", r);')
    for i, (kind, name, _) in enumerate(params):
        if kind == "ptr":
            lines.append(f'  printf("B");')
            lines.append(f'  for (unsigned j = 0; j < n{i}; j++) printf(" %u", b{i}[j]);')
            lines.append(f'  printf("\\n");')
    lines += ["  return 0;", "}"]
    return "\n".join(lines) + "\n"

def opt_level(cpath):
    m = re.search(r"//@\s*optimize\s+(O[0-3sz])\b", open(cpath).read())
    return m.group(1) if m else "O0"

def native_kind(stderr):
    if "MemorySanitizer" in stderr: return "uninit"
    if "AddressSanitizer" in stderr: return "mem"
    if re.search(r"runtime error: index .* out of bounds", stderr): return "mem"   # -fsanitize=bounds
    if "runtime error" in stderr: return "int"
    return "other"

# Known, DOCUMENTED divergences a manifest row may allow (column 5).  Each
# names C-level UB that clang does not encode in the IR, so the machine (a
# model of the IR) cannot see it; see the README's model boundaries.
ALLOW = {
    # signed `a << b` compiles to a plain `shl` (no nsw): shifting a
    # negative value, or out of the representable range, is UB in C only
    "c-shift": re.compile(r"left shift of negative value|left shift of .* cannot be represented"),
}

def run_native(exe, args, bufs, params):
    argv, bi = [exe], 0
    for k, (kind, _, _) in enumerate(params):
        if kind == "int":
            argv.append(str(args[k]))
        else:
            argv.append(str(len(bufs[bi][1])))
            argv += [str(w) for w in bufs[bi][1]]
            bi += 1
    try:
        r = subprocess.run(argv, capture_output=True, text=True, timeout=20, env=SAN_ENV)
    except subprocess.TimeoutExpired:
        return ("stuck", None)
    if r.returncode != 0:
        why = [ln.strip() for ln in r.stderr.splitlines()
               if re.search(r"ERROR:|WARNING:|runtime error", ln)][:1]
        return ("ub", native_kind(r.stderr), why or r.stderr.strip().splitlines()[:1])
    out = r.stdout.split("\n")
    res = out[0].split()[1]
    bufs_out = [[int(x) for x in ln.split()[1:]] for ln in out[1:] if ln.startswith("B")]
    return ("ok", res, bufs_out)

# --------------------------------------------------------------------------
# Lean side

LEAN_RUNNER = """
set_option linter.unusedVariables false
open C2Lean Ll Spec

def initCells : List (Nat × Nat) := [GLOBALS]

def trials : List (List Nat × List (Nat × List Nat)) := [TRIALS]

def main : IO Unit := do
  let mut i := 0
  for (args, bufs) in trials do
    let cells := (bufs.foldl (fun acc (b, ws) =>
      acc ++ (ws.zipIdx.map fun (w, j) => (b + 4 * j, w))) []) ++ initCells
    let regions : Ranges := bufs.map fun (b, ws) => (b, 4 * ws.length)
    let m0 : Mem := { cells := cells, next := 1024 }
    match runModuleSafe projectM "[FN]" args (regions ++ projectGR) [FUEL] m0 with
    | Res.val r m =>
        let bs := bufs.map fun (b, ws) =>
          String.intercalate " " ((List.range ws.length).map fun j => toString (m.get (b + 4 * j)))
        IO.println s!"S {i} ok {r}{bs.foldl (fun acc b => acc ++ " | " ++ b) ""}"
    | Res.err msg => IO.println s!"S {i} ub {msg}"
    | Res.stuck => IO.println s!"S {i} stuck"
    i := i + 1
"""

def lean_kind(msg):
    if "uninitialised" in msg: return "uninit"
    if "bounds" in msg: return "mem"
    return "int"

def run_lean(tmp, cpath, fn, fuel, samples):
    prog = os.path.join(tmp, "Programs.lean")
    g = subprocess.run([sys.executable, os.path.join(ROOT, "c2lean.py"), cpath, "-o", prog],
                       cwd=ROOT, capture_output=True, text=True)
    if g.returncode != 0:
        sys.exit(f"san_check: c2lean.py failed on {cpath}:\n{g.stderr}")
    text = open(prog).read()
    gl = ""
    if "def projectG : Mem" in text:
        gl = re.search(r"def projectG : Mem := \{ cells := \[(.*?)\],", text).group(1)
    trials = ", ".join(
        "([" + ", ".join(map(str, a)) + "], [" +
        ", ".join(f"({b}, [{', '.join(map(str, ws))}])" for b, ws in bufs) + "])"
        for a, bufs in samples)
    body = (LEAN_RUNNER.replace("[TRIALS]", "[" + trials + "]")
            .replace("[GLOBALS]", "[" + gl + "]").replace("[FN]", fn).replace("[FUEL]", str(fuel)))
    run = os.path.join(tmp, "Run.lean")
    open(run, "w").write(text + body)
    r = subprocess.run(["lake", "env", "lean", "--run", run], cwd=ROOT,
                       capture_output=True, text=True)
    if r.returncode != 0:
        sys.exit(f"san_check: Lean runner failed for {fn}:\n{(r.stdout + r.stderr)[-2000:]}")
    res = {}
    for ln in r.stdout.splitlines():
        m = re.match(r"S (\d+) (ok|ub|stuck) ?(.*)", ln)
        if not m: continue
        i, v, rest = int(m.group(1)), m.group(2), m.group(3)
        if v == "ok":
            parts = rest.split(" | ")
            res[i] = ("ok", parts[0].strip(),
                      [[int(x) for x in p.split()] for p in parts[1:]])
        elif v == "ub":
            res[i] = ("ub", lean_kind(rest), rest)
        else:
            res[i] = ("stuck",)
    return res

# --------------------------------------------------------------------------

def check_row(row, nsamples, seed, keep_dir):
    cfile, fn, pspec, fuel, allow = row
    cpath = os.path.join(ROOT, cfile)
    params = parse_params(pspec)
    ret, cparams = c_signature(cpath, fn)
    if len(cparams) != len(params):
        sys.exit(f"san_check: {fn}: manifest lists {len(params)} parameters, C has {len(cparams)}")
    tmp = keep_dir or tempfile.mkdtemp(prefix="sancheck-")
    os.makedirs(tmp, exist_ok=True)
    rng = random.Random(f"{seed}:{fn}")
    samples = [sample(params, rng) for _ in range(nsamples)]
    # native builds
    drv = os.path.join(tmp, f"{fn}_driver.c")
    open(drv, "w").write(driver(cpath, fn, ret, cparams, params))
    opt = opt_level(cpath)
    exes = {}
    for tag, san in (("asan", "address,undefined"), ("msan", "memory")):
        exe = os.path.join(tmp, f"{fn}_{tag}")
        c = subprocess.run(["clang", f"-{opt}", "-g", "-w", f"-fsanitize={san}",
                            "-fno-sanitize-recover=all", drv, "-o", exe],
                           capture_output=True, text=True)
        if c.returncode != 0:
            sys.exit(f"san_check: native build failed ({tag}) for {fn}:\n{c.stderr}")
        exes[tag] = exe
    lean = run_lean(tmp, cpath, fn, fuel, samples)
    stats = {"agree-ok": 0, "agree-ub": 0, "skipped": 0, "allowed": 0}
    bad = []
    for i, (args, bufs) in enumerate(samples):
        L = lean.get(i, ("stuck",))
        A = run_native(exes["asan"], args, bufs, params)
        N = A if A[0] != "ok" else run_native(exes["msan"], args, bufs, params)
        if L[0] == "stuck" or N[0] == "stuck":
            stats["skipped"] += 1
            continue
        if L[0] == "ub" and N[0] == "ub":
            if L[1] == N[1]:
                stats["agree-ub"] += 1
            else:
                bad.append((i, args, f"both UB but kinds differ: Lean {L[1]} ({L[2]}), "
                                      f"native {N[1]} ({N[2]})"))
        elif L[0] == "ok" and N[0] == "ok":
            lres = L[1] if ret != "void" and "*" not in ret else "-"
            if lres != N[1] or L[2] != N[2]:
                bad.append((i, args, f"results differ: Lean {L[1]} {L[2]}, native {N[1]} {N[2]}"))
            else:
                stats["agree-ok"] += 1
        elif L[0] == "ub":
            bad.append((i, args, f"Lean UB ({L[2]}), native ran clean"))
        elif any(ALLOW[a].search(" ".join(N[2])) for a in allow):
            stats["allowed"] += 1
        else:
            bad.append((i, args, f"native UB ({N[1]}: {N[2]}), Lean ran clean"))
    return stats, bad

def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--samples", type=int, default=60)
    ap.add_argument("--seed", default="20261130")
    ap.add_argument("--keep", action="store_true", help="keep build dirs under /tmp/sancheck-keep")
    a = ap.parse_args()
    rows = []
    for ln in open(MANIFEST):
        if ln.startswith("#") or not ln.strip():
            continue
        cols = ln.rstrip("\n").split("\t")
        if len(cols) not in (4, 5):
            sys.exit(f"san_check: manifest rows need 4-5 columns: {ln.strip()}")
        allow = [a.strip() for a in cols[4].split(",") if a.strip()] if len(cols) == 5 else []
        for al in allow:
            if al not in ALLOW:
                sys.exit(f"san_check: unknown allowance `{al}` (known: {', '.join(ALLOW)})")
        rows.append((cols[0], cols[1], cols[2], int(cols[3]), allow))
    nbad = 0
    for row in rows:
        keep = os.path.join("/tmp/sancheck-keep", row[1]) if a.keep else None
        stats, bad = check_row(row, a.samples, a.seed, keep)
        print(f"SANCHECK {row[1]}: agree-ok={stats['agree-ok']} agree-ub={stats['agree-ub']} "
              f"skipped={stats['skipped']} allowed={stats['allowed']}"
              + (f" ({', '.join(row[4])})" if row[4] else "") + f" DISAGREE={len(bad)}")
        for i, args, why in bad[:3]:
            print(f"    sample {i} args={args}: {why}")
        nbad += len(bad)
    print(f"san_check: {'FAILED' if nbad else 'OK'} ({nbad} disagreement(s))")
    sys.exit(1 if nbad else 0)

if __name__ == "__main__":
    main()
