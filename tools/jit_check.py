#!/usr/bin/env python3
"""MCJIT ground truth: run the committed examples as REAL machine code and
emit a Lean file asserting the embedded machine produces identical results.

    cd examples && make calibrate

The generated `build/C2Lean/McjitCheck.lean` is then kernel-checked
(`native_decide`): every assertion is the CPU's own output, so a
translator mistranslation shows up as a failed theorem.  This is the
safety net for `c2lean.py` itself — the one component the kernel cannot
otherwise verify.
"""
import ctypes, os, subprocess, tempfile
from llvmlite import binding as llvm

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(ROOT, "examples", "build", "C2Lean", "McjitCheck.lean")

U = lambda x: x & 0xFFFFFFFF          # int32 -> machine Nat

llvm.initialize_all_targets(); llvm.initialize_native_asmprinter()
tm = llvm.Target.from_default_triple().create_target_machine()
_tmp = tempfile.TemporaryDirectory(prefix="jit-")

def _ll(c):
    c = os.path.join(ROOT, c)
    out = os.path.join(_tmp.name, os.path.basename(c)[:-2] + ".ll")
    subprocess.run(["clang", "-O0", "-emit-llvm", "-S", c, "-o", out], check=True)
    return out

SRCS = ("examples/twice.c", "examples/globals.c", "examples/qsort.c",
        "examples/dijkstra.c", "examples/xtea.c", "examples/sum.c")
mods = [llvm.parse_assembly(open(_ll(c)).read()) for c in SRCS]
for m in mods: m.verify()
ee = llvm.create_mcjit_compiler(mods[0], tm)
for m in mods[1:]: ee.add_module(m)
ee.finalize_object(); ee.run_static_constructors()

I32 = ctypes.c_int32
P = ctypes.POINTER(I32)
cast = lambda addr: ctypes.cast(addr, P)
def fn(name, rest, *args):
    return ctypes.CFUNCTYPE(rest, *args)(ee.get_function_address(name))

lines = []  # generated Lean theorems
def emit(name, lean, cpu):
    lines.append(f"theorem mc_{name} : {lean} = {cpu} := by native_decide")

# --- twice.c: pure functions ------------------------------------------------
twice = fn("twice", I32, I32)
for x in (0, 1, 7, 1000, 1073741823):
    emit(f"twice_{x}", f'(runModule projectM "twice" [{x}] 500 Mem.empty).val?',
         f"some {U(twice(x))}")
addtwice = fn("addtwice", I32, I32, I32)
for a, b in ((0, 0), (3, 4), (1000000, 1)):
    emit(f"addtwice_{a}_{b}",
         f'(runModule projectM "addtwice" [{a}, {b}] 1000 Mem.empty).val?',
         f"some {U(addtwice(a, b))}")

# --- globals.c: global memory starts identically in both worlds --------------
get_ = fn("get", I32, I32)
for i in (0, 1, 2, 3):
    emit(f"get_{i}", f'(runModule projectM "get" [{i}] 500 projectG).val?',
         f"some {U(get_(i))}")
bump = fn("bump", None)
read_counter = fn("read_counter", I32)
bump(); bump()
emit("bump_bump_read",
     "(runModule projectM \"read_counter\" [] 500\n"
     "  (match runModule projectM \"bump\" [] 500\n"
     "     (match runModule projectM \"bump\" [] 500 projectG with\n"
     "       | Res.val _ m => m | _ => Mem.empty) with\n"
     "     | Res.val _ m => m | _ => Mem.empty)).val?",
     f"some {U(read_counter())}")

# --- qsort.c: arrays in the caller region ------------------------------------
swap = fn("swap", None, ctypes.POINTER(I32), ctypes.POINTER(I32))
for arr in ([5, 3], [7, 7]):
    buf = (I32 * len(arr))(*arr)
    swap(ctypes.cast(ctypes.addressof(buf), ctypes.POINTER(I32)),
         ctypes.cast(ctypes.addressof(buf) + 4, ctypes.POINTER(I32)))
    emit(f"swap_{'_'.join(map(str, arr))}",
         f"mcGet (match runModule projectM \"swap\" [0, 4] 100 (mcMem {[x & 0xFFFFFFFF for x in arr]}) with\n"
         f"  | Res.val _ m => m | _ => Mem.empty) {len(arr)}",
         f"[{', '.join(str(U(v)) for v in buf)}]")
qs = fn("quickSort", None, ctypes.POINTER(I32), I32, I32)
for arr in ([5, 3, 8, 1, 2], [42], [3, 3, 3], [9, 7, 5, 3, 1, 8, 6, 4, 2, 0]):
    buf = (I32 * len(arr))(*arr)
    qs(buf, 0, len(arr) - 1)
    emit(f"quickSort_{'_'.join(map(str, arr))}",
         f"mcGet (match runModule projectM \"quickSort\" [0, 0, {len(arr)-1}] 20000 (mcMem {[x & 0xFFFFFFFF for x in arr]}) with\n"
         f"  | Res.val _ m => m | _ => Mem.empty) {len(arr)}",
         f"[{', '.join(str(U(v)) for v in buf)}]")

# --- dijkstra.c: runtime-V void entry, three arrays --------------------------
G4 = [0, 1, 0, 9, 1, 0, 2, 0, 0, 2, 0, 1, 9, 0, 1, 0]
V = 4
dj = fn("dijkstra", None, ctypes.POINTER(I32), ctypes.POINTER(I32),
        ctypes.POINTER(I32), I32, I32)
buf = (I32 * (V * V + 2 * V))(*([x for x in G4] + [0] * (2 * V)))
dj(cast(ctypes.addressof(buf)), cast(ctypes.addressof(buf) + 4 * V * V),
   cast(ctypes.addressof(buf) + 4 * V * V + 4 * V), 0, V)
dist = [U(buf[V * V + i]) for i in range(V)]
gcells = "[" + ", ".join(str(x) for x in G4) + "]"
emit("dijkstra_v4",
     f"mcGetAt (match runModule projectM \"dijkstra\" [0, {4*V*V}, {4*V*V+4*V}, 0, {V}]"
     f" 100000 (mcMem {gcells}) with\n  | Res.val _ m => m | _ => Mem.empty)"
     f" {4*V*V} {V}",
     f"[{', '.join(str(d) for d in dist)}]")
# minDistance ground truth too
sptbuf = (I32 * V)(*[U(buf[V * V + V + i]) for i in range(V)])
emit("dijkstra_v4_spt",
     f"mcGetAt (match runModule projectM \"dijkstra\" [0, {4*V*V}, {4*V*V+4*V}, 0, {V}]"
     f" 100000 (mcMem {gcells}) with\n  | Res.val _ m => m | _ => Mem.empty)"
     f" {4*V*V+4*V} {V}",
     f"[{', '.join(str(U(sptbuf[i])) for i in range(V))}]")

# --- xtea.c: block cipher, encrypt vector + round-trip ------------------------
XV = [0x11112222, 0x33334444]
XK = [0x11111111, 0x22222222, 0x33333333, 0x44444444]
encf = fn("encrypt", None, P, P)
decf = fn("decrypt", None, P, P)
xtf  = fn("xtea", None, P, P)
buf = (I32 * 6)(*(XV + XK))
encf(cast(ctypes.addressof(buf)), cast(ctypes.addressof(buf) + 8))
enc_out = [U(buf[0]), U(buf[1])]
emit("xtea_encrypt",
     f"mcGet (match runModule projectM \"encrypt\" [0, 8] 5000"
     f" (mcMem {[x & 0xFFFFFFFF for x in XV + XK]}) with\n"
     f"  | Res.val _ m => m | _ => Mem.empty) 2",
     f"[{enc_out[0]}, {enc_out[1]}]")
buf = (I32 * 6)(*(enc_out + XK))
decf(cast(ctypes.addressof(buf)), cast(ctypes.addressof(buf) + 8))
emit("xtea_decrypt",
     f"mcGet (match runModule projectM \"decrypt\" [0, 8] 5000"
     f" (mcMem {[x & 0xFFFFFFFF for x in enc_out + XK]}) with\n"
     f"  | Res.val _ m => m | _ => Mem.empty) 2",
     f"[{U(buf[0])}, {U(buf[1])}]")
buf = (I32 * 6)(*(XV + XK))
xtf(cast(ctypes.addressof(buf)), cast(ctypes.addressof(buf) + 8))
emit("xtea_roundtrip",
     f"mcGet (match runModule projectM \"xtea\" [0, 8] 10000"
     f" (mcMem {[x & 0xFFFFFFFF for x in XV + XK]}) with\n"
     f"  | Res.val _ m => m | _ => Mem.empty) 2",
     f"[{U(buf[0])}, {U(buf[1])}]")

# --- sum.c: phi loop over a read-only array (C source pins -O1) --------------
summ = fn("sum", I32, P, I32)
for arr in ([], [7], [1, 2, 3, 4], [268435455, 268435456, 1, 2]):
    buf = (I32 * (len(arr) or 1))(*(list(arr) + [0] * (0 if arr else 1)))
    r = U(summ(ctypes.cast(ctypes.addressof(buf), P), len(arr)))
    tag = "_".join(str(x) for x in arr) or "nil"
    emit(f"sum_{tag}",
         f'(runModule projectM "sum" [0, {len(arr)}] 5000'
         f" (mcMem {[x & 0xFFFFFFFF for x in arr]})).val?",
         f"some {r}")

# Each example is its own program (examples/foo.c -> C2Lean.Foo): every
# `runModule projectM "f"` names the program defining `f`.
PROGRAM = {"twice": "Twice", "addtwice": "Twice",
           "get": "Globals", "bump": "Globals", "read_counter": "Globals",
           "swap": "Qsort", "quickSort": "Qsort", "sum": "Sum",
           "dijkstra": "Dijkstra",
           "encrypt": "Xtea", "decrypt": "Xtea", "xtea": "Xtea"}
def qualify(line):
    import re
    def rm(m):
        if m.group(1) not in PROGRAM:
            raise SystemExit(f"jit_check: no program known for `{m.group(1)}`")
        return f'runModule C2Lean.{PROGRAM[m.group(1)]}.projectM "{m.group(1)}"'
    line = re.sub(r'runModule projectM "(\w+)"', rm, line)
    return re.sub(r'\bprojectG\b', "C2Lean.Globals.projectG", line)
lines = [qualify(ln) for ln in lines]

os.makedirs(os.path.dirname(OUT), exist_ok=True)
with open(OUT, "w") as fh:
    fh.write("""-- GENERATED by tools/jit_check.py -- do not edit; run: (cd examples && make calibrate)
-- Every right-hand side below is the output of MCJIT-compiled machine code
-- for the committed C sources; the left-hand side is the embedded Lean
-- machine.  `native_decide` checking these theorems IS the cross-check.
import Gen
set_option maxHeartbeats 800000000
namespace C2Lean
open Ll

/-- Array `l` at addresses 0, 4, 8, ... in the caller region. -/
def mcMem (l : List Nat) : Mem :=
  { cells := ((List.range l.length).zip l).map fun (i, w) => (4*i, w), next := 0 }

def mcGet (m : Mem) (n : Nat) : List Nat := (List.range n).map (fun i => m.get (4*i))

def mcGetAt (m : Mem) (base : Nat) (n : Nat) : List Nat :=
  (List.range n).map (fun i => m.get (base + 4*i))

""" + "\n".join(lines) + "\nend C2Lean\n")
print(f"wrote {OUT} ({len(lines)} theorems)")
