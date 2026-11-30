#!/usr/bin/env python3
"""UB corpus runner (Phase 0.4): the negative-test acceptance gate.

Each examples/ub/*.c contains exactly one known C undefined behavior.
This tool translates each snippet with c2lean.py (which fails closed on
IR it cannot translate — that is a `refused` verdict), runs the Lean
machine on random inputs, and reports whether the machine ever returns
an error (`Res.err`) for it:

    detected      the machine reported UB on at least one sample
    not-detected  no sample triggered an error
    refused       c2lean.py rejected the translation (counts as
                  not-detected; e.g. `sdiv` until Phase 1)

The verdicts are compared against examples/ub/manifest.tsv, which
encodes what the CURRENT semantics is expected to do.  Two optional
columns select the semantics a row runs under (`Flat32`, the default, or
`Safe32`) and, for Safe32, the caller's declared regions as a Lean term
over the argument list `as`, e.g.
`fun as => [(as.getD 0 0, 4 * as.getD 1 0)]` (default: none), and an
optional precondition `fun as => <Bool>` (default: always) — samples
failing it are skipped, as a spec's `requires` would exclude them (e.g.
`valid`'s bound: a region must lie below `FRAME0`).  Globals are always
regions (`projectGR`).

    python3 tools/ub_check.py [--samples N] [--keep]

Exit codes: 0 all verdicts match the manifest, 1 a verdict mismatched,
2 tool error (translation of a manifest file failed to even run, etc.).
"""
import argparse, os, subprocess, sys, tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
UBDIR = os.path.join(ROOT, "examples", "ub")

# Appended verbatim after the generated Programs.lean (which ends
# `end C2Lean`), so the whole file elaborates as one module under
# `lake env lean --run`.  [TRIALS] is replaced per manifest row.
RUNNER = """
set_option linter.unusedVariables false
open C2Lean Ll Spec

def fuzzArg (g : StdGen) : Nat × StdGen :=
  let (k, g) := randNat g 0 9
  match k with
  | 0 | 1 | 2 =>
      let (a, g) := randNat g 0 255
      (4 * a, g)
  | 3 | 4 | 5 => randNat g 0 16
  | 6 => (0, g)
  | 7 => (2147483647, g)
  | 8 => (2147483648, g)
  | _ => randNat g 0 4294967295

def fillMem (g : StdGen) : Mem × StdGen :=
  let rec go (g : StdGen) (i : Nat) (m : Mem) : Mem × StdGen :=
    if i ≥ 256 then (m, g)
    else
      let (v, g) := randNat g 0 255
      go g (i+1) (Mem.set m (4*i) v)
  go g 0 Mem.empty

def fuzzArgs (g : StdGen) (arity : Nat) : List Nat × StdGen :=
  let rec go (g : StdGen) (i : Nat) (acc : List Nat) : List Nat × StdGen :=
    if i ≥ arity then (acc.reverse, g)
    else
      let (a, g) := fuzzArg g
      go g (i+1) (a :: acc)
  go g 0 []

def trials : List (String × Nat × Nat × Bool × (List Nat → Ranges) × (List Nat → Bool)) := [TRIALS]

def main : IO Unit := do
  let mut g := mkStdGen 20261129
  let mut errs := 0
  for (fn, arity, fuel, safe, regs, pre) in trials do
    let mut nok := 0
    let mut nstuck := 0
    let mut nerr := 0
    for _ in List.range [SAMPLES] do
      let (m, g₁) := fillMem g
      let (as, g₂) := fuzzArgs g₁ arity
      g := g₂
      if !pre as then continue
      let r := if safe then runModuleSafe projectM fn as (regs as ++ projectGR) fuel m
               else runModule projectM fn as fuel m
      match r with
      | Res.err msg =>
        nerr := nerr + 1
        if nerr ≤ 3 then
          IO.println s!"UBERR {fn} args={as} => {msg}"
      | Res.stuck => nstuck := nstuck + 1
      | Res.val _ _ => nok := nok + 1
    IO.println s!"UBCHECK-STATS {fn} ok={nok} stuck={nstuck} err={nerr}"
    errs := errs + nerr
  IO.println s!"UBCHECK-DONE errs={errs}"
"""

def read_manifest():
    rows = []
    with open(os.path.join(UBDIR, "manifest.tsv")) as f:
        for ln in f:
            if ln.startswith("#") or not ln.strip():
                continue
            cols = ln.rstrip("\n").split("\t")
            if len(cols) not in (5, 6, 7, 8):
                sys.exit(f"manifest: expected 5-8 columns: {ln.strip()}")
            fn_, fn, arity, fuel, expect = cols[:5]
            sem = cols[5] if len(cols) > 5 else "Flat32"
            if sem not in ("Flat32", "Safe32"):
                sys.exit(f"manifest: unknown semantics `{sem}`")
            regs = cols[6] if len(cols) > 6 else "fun _ => []"
            if sem == "Flat32" and len(cols) > 6:
                sys.exit(f"manifest: regions given for a Flat32 row: {ln.strip()}")
            pre = cols[7] if len(cols) > 7 else "fun _ => true"
            rows.append((fn_, fn, int(arity), int(fuel), expect, sem, regs, pre))
    return rows

def run_entry(tmp, row, samples):
    cfile, fn, arity, fuel, expect, sem, regs, pre = row
    src = os.path.join(UBDIR, cfile)
    out = os.path.join(tmp, cfile[:-2] + "Programs.lean")
    gen = subprocess.run([sys.executable, os.path.join(ROOT, "c2lean.py"),
                          src, "-o", out],
                         cwd=ROOT, capture_output=True, text=True)
    if gen.returncode != 0:
        return "refused", gen.stderr.strip().splitlines()[-1:] or []
    safe = "true" if sem == "Safe32" else "false"
    trials = f'("{fn}", {arity}, {fuel}, {safe}, ({regs}), ({pre}))'
    body = RUNNER.replace("[TRIALS]", "[" + trials + "]").replace(
        "[SAMPLES]", str(samples))
    run = os.path.join(tmp, cfile[:-2] + "Run.lean")
    with open(run, "w") as f:
        f.write(open(out).read() + body)
    r = subprocess.run(["lake", "env", "lean", "--run", run],
                       cwd=ROOT, capture_output=True, text=True)
    if r.returncode != 0:
        return "error", (r.stdout + r.stderr).splitlines()[-5:]
    errs = [ln for ln in r.stdout.splitlines()
            if ln.startswith("UBCHECK-DONE")]
    n = int(errs[0].split("errs=")[1]) if errs else -1
    if n < 0:
        return "error", ["no UBCHECK-DONE line"]
    return ("detected" if n > 0 else "not-detected"), \
           [ln for ln in r.stdout.splitlines() if ln.startswith("UBERR")][:3]

def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--samples", default="300")
    ap.add_argument("--keep", action="store_true", help="keep temp files")
    a = ap.parse_args()
    rows = read_manifest()
    tmpd = tempfile.TemporaryDirectory(prefix="ubcheck-")
    tmp = tmpd.name if not a.keep else "/tmp/ubcheck-keep"
    if a.keep:
        os.makedirs(tmp, exist_ok=True)
    bad = 0
    for row in rows:
        cfile, fn, _, _, expect, sem, _, _ = row
        verdict, notes = ("error", ["missing " + cfile]) \
            if not os.path.exists(os.path.join(UBDIR, cfile)) \
            else run_entry(tmp, row, a.samples)
        ok = (verdict == expect or
              (verdict == "refused" and expect == "not-detected"))
        bad += 0 if ok else 1
        print(f"UBCHECK {cfile} [{sem}]: {verdict} (expected {expect})"
              + ("" if ok else "  <-- MISMATCH"))
        for n in notes:
            print("   ", n)
    print(f"ub_check: {'FAILED' if bad else 'OK'} "
          f"({len(rows) - bad}/{len(rows)} verdicts as expected)")
    sys.exit(1 if bad else 0)

if __name__ == "__main__":
    main()
