#!/usr/bin/env python3
"""c2lean.py — the C/LLVM frontend: translate C (or LLVM IR) into Lean.

The unit of translation is a LINKED PROJECT: pass every file that must
be seen together (cross-file calls, shared globals) and get exactly one
Lean file.  A single file is a project of one.

    c2lean.py -o combined.lean a.c b.c              # two-file project
    c2lean.py -o fact.lean fact.c                   # project of one
    c2lean.py qsort.c -o build/Gen/Qsort.lean --module Gen.Qsort \
        --namespace C2Lean.Qsort                    # what `make` does, per file

The output file contains:
  * one `Func` AST per defined function, one `Module` per input file;
  * `projectM` — the static link of all modules (the interpreter's
    universe: cross-file calls resolve through it);
  * `projectG` — initial memory with linker-assigned global addresses;
  * one `def <fn>_cspec_type : Prop` per `//@` spec in the sources.

Inputs are `.c` files (compiled internally with clang — the C source is
the input of record, IR is ephemeral) and/or `.ll` files (hand-written
IR).

Options:
    -o FILE     output file (default: C2Lean/Programs.lean); `-o -`
                writes to a fresh temp dir and prints the path on
                stdout (status messages go to stderr)
    --namespace NS   namespace of the generated program (default C2Lean);
                one per program, so programs can be imported side by side
    --module MOD     module name of the output (default: from -o), imported
                by the generated audit and fuzz runner
    --audit FILE / --fuzz FILE   where those two go (default: Audit.lean /
                Fuzz.lean next to -o)
    --proofs MOD     module the audit imports to find proofs (default Proofs)
    --check     linter mode: validate inputs + verify generated files
                are fresh; write nothing.  Exit 0 = clean, non-zero =
                bad input or stale output.
    -h, --help  show this help

Behavior contract (a trusted translator):
  * Deterministic: same inputs -> byte-identical outputs.
  * Fail-closed: anything outside the supported subset aborts with a
    message on stderr and a non-zero exit code; nothing is guessed.
  * All-or-nothing: either the output is written, or nothing is.

llvmlite gives structured access to functions, blocks, opcodes and
operands; a few things (icmp predicates, branch/phi labels, global
initializers) are only in the instruction text, so those are extracted
by regex from LLVM's own printing of the instruction — never guessed.
"""
import os
import re
import shutil
import subprocess
import sys
import tempfile
from llvmlite import binding as llvm

OPS = {"add": "add", "sub": "sub", "mul": "mul",
       "and": "and", "or": "or", "xor": "xor",
       "shl": "shl", "lshr": "lshr", "ashr": "ashr",
       "sdiv": "sdiv", "udiv": "udiv", "srem": "srem", "urem": "urem"}
RELS = {"ult": "ult", "ule": "ule", "ugt": "ugt", "uge": "uge",
        "slt": "slt", "sle": "sle", "sgt": "sgt", "sge": "sge",
        "eq": "eq", "ne": "ne"}

def is_i32(tref):
    return str(tref) == "i32"

def is_i64(tref):
    return str(tref) == "i64"

# i64 arithmetic is tracked mod 2^32: add/sub/mul/and/or/xor are ring
# homomorphisms mod 2^32, so those are ALWAYS faithful; i64 icmp is
# faithful while the compared values are < 2^32 (loop counters below
# 2^31 — and MCJIT cross-checks catch any divergence empirically).
I64_OK = {"add", "sub", "mul", "and", "or", "xor"}

# textual forms (LLVM's own printing — never guessed):
#   %d = alloca i32, align 4          |  %d = alloca [8 x i32], align 4
RE_ALLOCA = re.compile(r"^(%[-\w.]+) = alloca (?:\[([0-9]+) x i32\]|i32|ptr|i[0-9]+\*)(?=[,\s]|$)")
#   %d = load i32, ptr %p, align 4 [, !tbaa ...]
RE_LOAD = re.compile(r"^(%[-\w.]+) = load (?:i32|ptr), ptr (%[-\w.]+|@[-\w.]+|-?\d+)(?=[,\s]|$)")
#   store i32 %v, ptr %p, align 4 [, ...]
RE_STORE = re.compile(r"^store (?:i32|ptr) (%[-\w.]+|@[-\w.]+|-?\d+), ptr (%[-\w.]+|@[-\w.]+|-?\d+)(?=[,\s]|$)")
#   %d = getelementptr [inbounds] [nuw] (i32 | [N x i32]), ptr %base,
#        i64 %idx  |  i64 0, i64 %idx
RE_GEP = re.compile(
    r"^(%[-\w.]+) = getelementptr(?: (?:inbounds|nuw|exact))*"
    r" (?:\[([0-9]+) x i32\]|i32|i8), ptr (%[-\w.]+|@[-\w.]+|-?\d+), "
    r"i(?:32|64) (%[-\w.]+|@[-\w.]+|-?\d+)(?:, i(?:32|64) (%[-\w.]+|@[-\w.]+|-?\d+))?"
    r"(?=[,\s]|$)")
#   %d = sext|zext [nneg] i32 %x to i64  |  %d = trunc [nuw] i64 %x to i32
RE_CAST = re.compile(
    r"^(%[-\w.]+) = (sext|zext|trunc)(?: (?:nuw|nsw|nneg))*"
    r" i(32|64) (%[-\w.]+|@[-\w.]+|-?\d+) to i(32|64)(?=[,\s]|$)")
#   %d = [tail] call i32 @llvm.smin.i32(i32 %a, i32 %b)  (also smax)
#   lowered to icmp + select — semantically identical
RE_SMINMAX = re.compile(
    r"^(%[-\w.]+) = (?:tail )?call i32 @llvm\.s(min|max)\.i32\("
    r"i32 (%[-\w.]+|@[-\w.]+|-?\d+), i32 (%[-\w.]+|@[-\w.]+|-?\d+)\)$")
# Call sites collected during translation: every callee must be a function
# DEFINED somewhere in the linked project (checked once all files are in).
# External/printf calls would only fail at machine run time -- fail here.
CALL_TARGETS = []

# `//@ using` trust guard: a linked vocabulary file is part of the trusted
# surface (a spec's meaning is whatever its definitions say, and the file
# is imported BEFORE the generated statements, so notation/macros in it
# would affect how even the machine call parses).  We cannot verify these
# files -- but we can refuse vocabulary that SHAPES code: notation,
# macros, syntax extensions, axioms, and option overrides are rejected in
# any vocabulary file we can locate on disk (module path resolved
# relative to the cwd; unlocatable modules are the build's import error).
RE_VOCAB_FORBIDDEN = re.compile(
    r"^\s*(notation|macro|syntax|axiom|set_option|macro_rules)\b"
    r"|^\s*(open|import)\s+C2Lean\.Programs\b")

def check_vocab(mod):
    path = mod.replace(".", os.sep) + ".lean"
    try:
        src = open(path).read().splitlines()
    except OSError:
        return          # not locatable from cwd; lake's import will fail if bogus
    for n, line in enumerate(src, 1):
        if RE_VOCAB_FORBIDDEN.match(line):
            sys.exit(f"//@ using {mod}: {path}:{n}: vocabulary files must be "
                     f"plain definitions (no notation/macros/syntax/axioms/"
                     f"set_option, no import of the generated program):\n"
                     f"  {line.strip()}")

# Global variables: name -> address, assigned in the pre-pass over all
# files (like a linker laying out .data).  Region: from 1048576 up, below
# the stack (alloca frames start at FRAME0 = 2^31).
GLOBALS = {}          # name -> address
GSIZES = {}           # name -> size in bytes (Safe32: globals are live regions)
GVALUES = []          # (addr, value) for projectG
GLOBAL_BASE = 1048576

RE_GDEF = re.compile(
    r"^@(\w+) = (?:private |dso_local |internal |weak |common |thread_local )*"
    r"global (i32|\[([0-9]+) x i32\]) (.+?)(?:, align [0-9]+)?$", re.M)

def globals_prepass(path, text):
    """Collect global DEFINITIONS across the whole project (pass 1)."""
    global GVALUES
    for m in RE_GDEF.finditer(text):
        name, ty, n, init = m.group(1), m.group(2), m.group(3), m.group(4).strip()
        if name in GLOBALS:
            sys.exit(f"{path}: global `{name}` defined twice (duplicate symbol)")
        if name in {"at", "in", "do", "let", "match", "with", "end", "fun",
                    "have", "show", "where", "then", "forall", "exists",
                    "def", "theorem", "axiom", "instance", "open", "by",
                    "Type", "Prop", "Nat", "Bool", "Mem", "some", "none",
                    "true", "false", "result", "fuel", "m", "cur", "old",
                    "projectM", "projectG"}:
            sys.exit(f"{path}: global name `{name}` collides with a reserved "
                     f"name; rename it in C")
        if ty == "i32":
            if not re.fullmatch(r"-?\d+", init):
                sys.exit(f"{path}: unsupported initializer for @{name}: {init}")
            vals = [int(init)]
        elif init == "zeroinitializer":
            vals = [0] * int(n)
        elif init.startswith("["):
            vals = [int(v) for v in re.findall(r"i32 (-?\d+)", init)]
            if len(vals) != int(n):
                sys.exit(f"{path}: array initializer length mismatch for @{name}")
        else:
            sys.exit(f"{path}: unsupported global initializer for @{name}: {init}")
        addr = GLOBAL_BASE + 4 * len(GVALUES)
        GLOBALS[name] = addr
        GSIZES[name] = 4 * len(vals)
        GVALUES.extend((addr + 4 * i, v % 2**32) for i, v in enumerate(vals))

def global_ref(tok):
    if tok not in GLOBALS:
        sys.exit(f"reference to undefined global @{tok} "
                 f"(defined in another TU without a linked definition?)")
    return f"(Ll.Operand.imm {GLOBALS[tok]})"

def val_name(o):
    """Name of a non-constant value; clang often emits nameless `%0`-style
    names that llvmlite's `.name` reports as empty — recover from the
    printed form (LLVM's own output, never guessed)."""
    n = o.name
    if n:
        return n
    m = re.search(r"%(\S+?)(?:\s|$)", str(o))
    if not m:
        sys.exit(f"unsupported operand: {o}")
    return m.group(1)

def operand(o):
    if not o.is_constant and str(o).startswith("@"):
        return global_ref(str(o)[1:].split()[0].rstrip(","))
    if o.is_constant:
        v = o.get_constant_value()
        if isinstance(v, str):
            # `null`, `zeroinitializer` and their explicitly typed pointer
            # forms all denote address 0 in the flat model.  Keep this
            # list exact: the translator is fail-closed, not suffix-based.
            if v in ("null", "zeroinitializer", "ptr null", "ptr zeroinitializer"):
                return "(Ll.Operand.imm 0)"
            sys.exit(f"unsupported constant: {v}")
        return f"(Ll.Operand.imm {v % 2**32})"
    return f'(Ll.Operand.reg "{val_name(o)}")'

def tok_operand(t):
    """Operand from a textual token (used where llvmlite hides structure)."""
    if t.startswith("@"):
        return global_ref(t[1:])
    if t.startswith("%"):
        return f'(Ll.Operand.reg "{t[1:]}")'
    if t == "true":
        return "(Ll.Operand.imm 1)"
    if t == "false":
        return "(Ll.Operand.imm 0)"
    if t in ("null", "zeroinitializer", "ptr null", "ptr zeroinitializer"):
        return "(Ll.Operand.imm 0)"
    return f"(Ll.Operand.imm {int(t) % 2**32})"

def block_name(b):
    """Block label; numeric names like `1:` come back empty from llvmlite."""
    n = b.name
    if n:
        return n
    m = re.match(r"([-\w.]+):", str(b))
    if not m:
        sys.exit(f"cannot name block: {b}")
    return m.group(1)

def block_names(f):
    """Block labels in order.  llvmlite reports numeric names (`1:`) as
    empty, and `str(block)` omits the label — recover from the printed
    function, where every label starts a line (`LLVM's own output`)."""
    blocks = list(f.blocks)
    if all(b.name for b in blocks):
        return [b.name for b in blocks]
    names = re.findall(r"(?m)^([-\w.]+):", str(f))
    if len(names) == len(blocks) - 1:
        # Anonymous entry block: recover its name from a reference to it
        # (labels appear in `br ... label %X` and phi `[..., %X ]`).
        refs = set(re.findall(r"label %([-\w.]+)", str(f)))
        refs |= set(re.findall(r"\[[^,\]]+, %([-\w.]+) \]", str(f)))
        missing = sorted(r for r in refs if r not in names)
        if not missing:
            names = ["0"] + names  # truly anonymous, never referenced
        elif len(missing) == 1:
            names = [missing[0]] + names
        else:
            sys.exit(f"cannot name entry block of {f.name}")
    if len(names) != len(blocks):
        sys.exit(f"cannot name blocks of {f.name}")
    return names

def convert_function(f):
    params = [val_name(p) for p in f.arguments]
    blocks = []
    for bname, b in zip(block_names(f), f.blocks):
        instrs = []
        term = None
        insts = list(b.instructions)
        for i in insts:
            txt = str(i).strip()
            if i.opcode == "call" and "llvm.lifetime." in txt:
                continue  # lifetime intrinsics: semantically no-ops
            if i.opcode == "ret" and len(list(i.operands)) == 1:
                ops = list(i.operands)
                term = f"(Ll.Term.ret {operand(ops[0])})"
            elif i.opcode == "br":
                labels = re.findall(r"label %([-\w.]+)", txt)
                if txt.startswith("br label"):
                    if len(labels) != 1:
                        sys.exit(f"bad jump: {txt}")
                    term = f"(Ll.Term.jump \"{labels[0]}\")"
                else:
                    cond = list(i.operands)[0]
                    if len(labels) != 2:
                        sys.exit(f"bad conditional br: {txt}")
                    term = (f"(Ll.Term.br {operand(cond)} "
                            f"\"{labels[0]}\" \"{labels[1]}\")")
            elif i.opcode == "br" or i.opcode == "unreachable":
                sys.exit(f"unsupported terminator: {txt}")
            elif i.opcode == "icmp":
                # Pointer comparisons are address comparisons in the flat
                # model.  Check the structured operand types as well as the
                # printed type so mixed-type IR cannot slip through.
                m = re.match(r"%\S+ = icmp (\w+) (i32|i64|ptr)(?=\s|$)", txt)
                if not m or m.group(1) not in RELS:
                    sys.exit(f"unsupported icmp: {txt}")
                ops = list(i.operands)
                if len(ops) != 2 or any(str(o.type) != m.group(2) for o in ops):
                    sys.exit(f"unsupported icmp operand types: {txt}")
                instrs.append(f"  Ll.Instr.icmp Rel.{RELS[m.group(1)]} "
                              f"\"{val_name(i)}\" {operand(ops[0])} {operand(ops[1])}")
            elif i.opcode == "select":
                # i1/ptr selects are faithful: the machine's icmp yields
                # 1/0 (so an i1 value is a 0/1 word) and pointers are Nats.
                # Both arms must have the same type, as required by LLVM.
                m = re.match(r"%(?P<d>[\w.]+) = select i1 (?P<c>%[\w.]+|-?\d+|true|false), "
                             r"(?P<ty>i1|i32|ptr) (?P<a>%[\w.]+|-?\d+|true|false|null|ptr null|ptr zeroinitializer), "
                             r"(?P=ty) (?P<b>%[\w.]+|-?\d+|true|false|null|ptr null|ptr zeroinitializer)$", txt)
                if not m:
                    sys.exit(f"unsupported select: {txt}")
                ops = list(i.operands)
                if len(ops) != 3 or str(ops[0].type) != "i1" or \
                        str(ops[1].type) != m.group("ty") or \
                        str(ops[2].type) != m.group("ty"):
                    sys.exit(f"unsupported select types: {txt}")
                instrs.append(f'  Ll.Instr.select "{m["d"]}" {tok_operand(m["c"])} '
                              f'{tok_operand(m["a"])} {tok_operand(m["b"])}')
            elif i.opcode == "phi":
                if not re.search(r"= phi (?:i(?:1|32|64)|ptr) ", txt):
                    sys.exit(f"unsupported phi type: {txt}")
                labels = re.findall(r"\[[^,]+, %([-.\w]+) \]", txt)
                ops = list(i.operands)
                if len(labels) != len(ops) or not ops:
                    sys.exit(f"phi parse mismatch: {txt}")
                pairs = ", ".join(f"({operand(o)}, \"{l}\")"
                                  for o, l in zip(ops, labels))
                instrs.append(f"  Ll.Instr.phi \"{val_name(i)}\" [{pairs}]")
            elif i.opcode in OPS:
                if not (is_i32(i.type) or (is_i64(i.type) and i.opcode in I64_OK)):
                    sys.exit(f"{i.opcode} on type {i.type} (only i32, or i64 add/sub/mul/and/or/xor)")
                ops = list(i.operands)
                if len(ops) != 2:
                    sys.exit(f"{i.opcode} with {len(ops)} operands")
                # `nsw`/`nuw` are KEPT for i32: the machine refuses a
                # violating operation (poison-as-error).  On i64 the
                # machine tracks values mod 2^32, where 64-bit overflow
                # is not visible, so the flags cannot be honored there;
                # they are dropped (as they always were) and MCJIT
                # calibration guards the approximation.
                nsw = nuw = False
                if is_i32(i.type):
                    fm = re.match(r"%\S+ = \w+ ((?:nsw |nuw )*)", txt)
                    if fm:
                        nsw = "nsw" in fm.group(1)
                        nuw = "nuw" in fm.group(1)
                instrs.append(f"  Ll.Instr.bin BinOp.{OPS[i.opcode]} "
                              f"{str(nsw).lower()} {str(nuw).lower()} "
                              f"\"{val_name(i)}\" {operand(ops[0])} {operand(ops[1])}")
            elif i.opcode == "alloca":
                m = RE_ALLOCA.match(txt)
                if not m:
                    sys.exit(f"unsupported alloca: {txt}")
                n = int(m.group(2)) if m.group(2) else 1
                instrs.append(f'  Ll.Instr.alloca "{m.group(1)[1:]}" {4 * n}')
            elif i.opcode == "load":
                m = RE_LOAD.match(txt)
                if not m:
                    sys.exit(f"unsupported load: {txt}")
                instrs.append(f'  Ll.Instr.load "{m.group(1)[1:]}" '
                              f'{tok_operand(m.group(2))}')
            elif i.opcode == "store":
                m = RE_STORE.match(txt)
                if not m:
                    sys.exit(f"unsupported store: {txt}")
                instrs.append(f"  Ll.Instr.store {tok_operand(m.group(1))} "
                              f"{tok_operand(m.group(2))}")
            elif i.opcode == "getelementptr":
                m = RE_GEP.match(txt)
                if not m:
                    sys.exit(f"unsupported gep: {txt}")
                if m.group(2) is not None:
                    # array form `gep [N x i32], ptr %p, i64 0, i64 %i`:
                    # first index must be the constant 0
                    if m.group(4) != "0":
                        sys.exit(f"unsupported gep: {txt}")
                    idx = m.group(5)
                else:
                    idx = m.group(4)
                if " i8," in txt:
                    # byte-scaled gep: `-O1` emits `gep i8, ptr %p, i64 K`
                    # for fixed field offsets.  Scale 1, so a constant K is
                    # plain address arithmetic — emit `add`, not `gep`
                    # (the machine's `gep` hardcodes the i32 scale of 4).
                    if not re.fullmatch(r"-?\d+", idx):
                        sys.exit(f"unsupported gep (nonconstant i8 index): {txt}")
                    instrs.append(f'  Ll.Instr.bin BinOp.add false false "{m.group(1)[1:]}" '
                                  f'{tok_operand(m.group(3))} (Ll.Operand.imm {int(idx) % 2**32})')
                else:
                    instrs.append(f'  Ll.Instr.gep "{m.group(1)[1:]}" '
                                  f'{tok_operand(m.group(3))} {tok_operand(idx)}')
            elif i.opcode in ("sext", "zext", "trunc"):
                m = RE_CAST.match(txt)
                if not m:
                    sys.exit(f"unsupported cast: {txt}")
                d, op, ty, v, ty2 = (m.group(1)[1:], m.group(2), m.group(3),
                                     m.group(4), m.group(5))
                ok = ((op in ("sext", "zext") and ty == "32" and ty2 == "64")
                      or (op == "trunc" and ty == "64" and ty2 == "32"))
                if not ok:
                    sys.exit(f"unsupported cast: {txt}")
                # identity on i32 bit patterns
                instrs.append(f'  Ll.Instr.bin BinOp.add false false "{d}" '
                              f'{tok_operand(v)} (Ll.Operand.imm 0)')
            elif i.opcode == "call" and RE_SMINMAX.match(txt):
                m = RE_SMINMAX.match(txt)
                d = m.group(1)[1:]
                rel = "slt" if m.group(2) == "min" else "sgt"
                a, b = tok_operand(m.group(3)), tok_operand(m.group(4))
                tmp = f"{d}!cmp"
                instrs.append(f'  Ll.Instr.icmp Rel.{rel} "{tmp}" {a} {b}')
                instrs.append(f'  Ll.Instr.select "{d}" (Ll.Operand.reg "{tmp}")'
                              f' {a} {b}')
            elif i.opcode == "ret":
                term = "(Ll.Term.retv)"   # `ret void`
            elif i.opcode == "call":
                op = list(i.operands)[-1]
                # An indirect call has a register/codeptr operand, not a
                # function.  The machine has no function pointers; translating
                # one to a bogus name would fail only at run time -- reject
                # here (fail-closed).
                if op.value_kind.name != "function":
                    sys.exit(f"indirect call not supported: {txt}")
                callee = op.name
                if callee.startswith("llvm."):
                    sys.exit(f"unsupported intrinsic call: {txt}")
                CALL_TARGETS.append((callee, txt))
                args = ", ".join(operand(o) for o in list(i.operands)[:-1])
                if str(i.type) == "void":
                    instrs.append(f'  Ll.Instr.callv "{callee}" [{args}]')
                elif str(i.type) in ("i32", "i64"):
                    instrs.append(f'  Ll.Instr.call "{val_name(i)}" "{callee}" [{args}]')
                else:
                    sys.exit(f"call returning {i.type}: {txt}")
            else:
                sys.exit(f"unsupported instruction: {i.opcode}  ({txt})")
        if term is None:
            sys.exit(f"block {b.name} has no terminator")
        blocks.append((bname, instrs, term))
    return params, blocks

# ---------------------------------------------------------------------------
# Spec extraction: `//@` comments in the matching c/<stem>.c (if present).
# Spec text is spliced VERBATIM into Lean skeletons — no translation to trust.
# ---------------------------------------------------------------------------

RE_SPEC = re.compile(r"//@\s*(requires|ensures|modifies|using|semantics)\s+(.*?)\s*;?\s*$")
RE_FUNC = re.compile(r"^([A-Za-z_]\w*\s+)+\*?\s*(\w+)\s*\(([^)]*)\)\s*\{")
# `__attribute__((...))` between the return type and the name breaks the
# one-line signature pattern; strip it before matching.
RE_ATTR = re.compile(r"__attribute__\s*\(\(.*?\)\)")
# A column-0 line that looks like a function definition (used to detect
# "spec pending but the signature did not parse" -- silent misattribution
# of a spec to the NEXT function is the failure mode being prevented).
RE_FUNC_LOOSE = re.compile(r"^\w[\w\s\*]*\s*\(.*\)\s*(\{.*)?$")
# A function PROTOTYPE (declaration, no body) with a spec pending: the
# spec would silently attach to the NEXT definition.  Reject.
RE_PROTOTYPE = re.compile(r"^\w[\w\s\*]*\s*\([^)]*\)\s*;\s*$")
NON_FUNC_WORDS = {"if", "while", "for", "switch", "return", "else", "do"}

# Spec-language discipline: C variables/params are written `c:<name>` in
# spec text and bound as `c_<name>` in Lean.  Bare names are reserved for
# the spec vocabulary (result, cur, old, library defs).  Consequence:
# binders are never Lean keywords and never shadow the skeleton.

def param_names(arglist, fname):
    arglist = arglist.strip()
    if arglist in ("", "void"):     # `f()` or `f(void)`: no parameters
        return []
    names = []
    for arg in arglist.split(","):
        arg = arg.strip()
        if not arg:
            continue
        if "(" in arg:
            sys.exit(f"{fname}: function-pointer parameter `{arg}` not supported")
        arg = re.sub(r"\[.*?\]", "", arg)   # `int a[10]` -> `int a`
        m = re.findall(r"(\w+)", arg)
        if not m:
            sys.exit(f"{fname}: cannot parse parameter `{arg}`")
        names.append(m[-1])   # last identifier: `int *a`, `int arr[]`
    return names

def parse_c(path):
    """Collect (fname, params, {requires|ensures|modifies}) in source order,
    plus the set of `using` module imports the specs need."""
    specs, pending, usings = [], {}, []
    for raw in open(path):
        m = RE_SPEC.search(raw)
        if m:
            key, val = m.group(1), m.group(2)
            if key == "using":
                mod = val.rstrip(";").strip()
                if not re.fullmatch(r"[A-Za-z_][\w]*(\.[A-Za-z_][\w]*)*", mod):
                    sys.exit(f"{path}: `using` expects a dotted Lean module "
                             f"name, got: {val}")
                if mod not in usings:
                    usings.append(mod)
                continue
            if key == "semantics":
                sem = val.rstrip(";").strip()
                if sem not in SEMANTICS:
                    sys.exit(f"{path}: unknown semantics `{sem}` "
                             f"(known: {', '.join(SEMANTICS)})")
                if "semantics" in pending:
                    sys.exit(f"{path}: two `semantics` clauses for one function")
                pending["semantics"] = sem
                continue
            # `Prop ` marker: this clause is Prop-valued (no Bool cast).
            isprop = val.startswith("Prop ")
            if isprop:
                val = val[len("Prop "):]
            pending.setdefault(key, []).append((isprop, val))
            continue
        line = RE_ATTR.sub("", raw)
        if line != raw:
            # attribute stripping can leave a leading space; the signature
            # is a column-0 definition (attributes only appear on those)
            line = line.lstrip()
        m = RE_FUNC.match(line)
        if m and pending:
            # Multiple `requires` (or `ensures`) lines are conjunctions.
            # Joining with a bare space once produced `SumAt old c_a c_n < 5`
            # -- which type-checks and means something else entirely.
            sp = {}
            if "semantics" in pending:
                sp["semantics"] = pending.pop("semantics")
            # A Safe32 spec may pair Prop-valued `requires` with Bool
            # `valid`-only clauses (regions): split those off, so the
            # Prop/Bool mixing rule applies to the rest.
            vclauses = []
            if "requires" in pending and \
                    any(p for p, _ in pending["requires"]) and \
                    any(not p for p, _ in pending["requires"]):
                rest = []
                for p, t in pending["requires"]:
                    if not p and all(re.match(r"valid\b", strip_outer_parens(c))
                                     for c in split_top(strip_outer_parens(t), "&&")):
                        vclauses.append(t)
                    else:
                        rest.append((p, t))
                pending["requires"] = rest
            for k, clauses in pending.items():
                flags = {p for p, _ in clauses}
                if len(flags) > 1:
                    sys.exit(f"{path}: `{k}` mixes Prop and Bool clauses; "
                             f"mark them consistently")
                sp[k + "_prop"] = bool(flags.pop())
                texts = [t for _, t in clauses]
                joiner = " ∧ " if sp.get(k + "_prop") else " && "
                sp[k] = ("(" + joiner.join(texts) + ")") if len(texts) > 1 \
                    else texts[0]
            if vclauses:
                vt = " && ".join(vclauses)
                sp["valid_text"] = vt
                sp["requires"] = f"(({vt}) = true) \u2227 ({sp['requires']})"
            specs.append((m.group(2), param_names(m.group(3), m.group(2)), sp))
            pending = {}
        elif pending and line.split() and \
                line.split()[0] not in NON_FUNC_WORDS and \
                RE_PROTOTYPE.match(line):
            sys.exit(f"{path}: spec followed by a PROTOTYPE, not a function "
                     f"definition (spec would silently attach to the next "
                     f"definition): {raw.strip()}")
        elif pending and line.split() and \
                line.split()[0] not in NON_FUNC_WORDS and \
                RE_FUNC_LOOSE.match(line):
            sys.exit(f"{path}: spec pending but unparseable function "
                     f"signature (spec would silently attach to the next "
                     f"function): {raw.strip()}")
    if pending:
        sys.exit(f"{path}: spec comment not followed by a parseable function "
                 f"definition (unsupported signature?): {pending}")
    return specs, usings

# Semantics selector (`//@ semantics <name>;`, per function).  The choice
# binds the interpreter the statement quantifies over:
#   Flat32 -- `runModule` (functional correctness, integer UB refused);
#   Safe32 -- `runModuleSafe` (Flat32 + memory-safety monitor; see
#             C2Lean/Semantics/Safe32.lean).  A Safe32 spec implies its
#             Flat32 counterpart (`runSafe_val`), emitted as <fn>_flat_type.
SEMANTICS = ("Flat32", "Safe32")

def split_top(text, sep):
    """Split `text` at top-level (paren-depth 0) occurrences of `sep`."""
    parts, depth, cur, i = [], 0, "", 0
    while i < len(text):
        ch = text[i]
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
        if depth == 0 and text.startswith(sep, i):
            parts.append(cur); cur = ""; i += len(sep); continue
        cur += ch; i += 1
    parts.append(cur)
    return [p.strip() for p in parts]

def strip_outer_parens(t):
    t = t.strip()
    while t.startswith("(") and t.endswith(")"):
        depth = 0
        for i, ch in enumerate(t):
            depth += ch == "("
            depth -= ch == ")"
            if depth == 0 and i < len(t) - 1:
                return t           # the opening paren closes early
        t = t[1:-1].strip()
    return t

def parse_atom(t):
    """One argument of `valid`: an identifier/number or a balanced (...)."""
    t = t.lstrip()
    if t.startswith("("):
        depth = 0
        for i, ch in enumerate(t):
            depth += ch == "("
            depth -= ch == ")"
            if depth == 0:
                return t[:i + 1], t[i + 1:]
        return None, t
    m = re.match(r"[\w.]+", t)
    return (m.group(0), t[m.end():]) if m else (None, t)

def valid_regions(fname, req):
    """`valid A L` conjuncts of a Safe32 precondition -> [(A, L)].  Fail
    closed: `valid` anywhere but as a whole top-level `&&` conjunct would
    let the region list claim more than the precondition guarantees."""
    regions = []
    for conj in split_top(strip_outer_parens(req), "&&"):
        conj = strip_outer_parens(conj)
        if not re.match(r"valid\b", conj):
            if re.search(r"\bvalid\b", conj):
                sys.exit(f"{fname}: `valid` must be a whole top-level `&&` "
                         f"conjunct of `requires` (found inside: {conj})")
            continue
        a, rest = parse_atom(conj[len("valid"):])
        n, rest = parse_atom(rest) if a else (None, rest)
        if not a or not n or rest.strip():
            sys.exit(f"{fname}: cannot parse `{conj}` (expected `valid <addr> <bytes>`)")
        regions.append((a, n))
    return regions

def cmt(text):
    """Text spliced into a Lean block comment.  Lean comments NEST, so a
    `/-` in a path (e.g. `/tmp/x/-y/a.c`) or in spec text would open a
    comment that never closes; `-/` would close one early.  Break both."""
    return str(text).replace("/-", "/ -").replace("-/", "- /")

def emit_specs(out, cpath, mod, specs, ir_params, cchecks):
    import os
    names = []
    for fname, params, sp in specs:
        # The spec skeleton runs `runModule` with the C parameter list;
        # if the compiled function has a different arity the arguments
        # bind to the wrong parameters (clang drops unused parameters of
        # static functions at -O1).  Never emit a misapplied skeleton.
        if fname not in ir_params:
            sys.exit(f"{fname}: spec present but no compiled function "
                     f"`{fname}` in the IR (optimized away? name mismatch?)")
        if len(ir_params[fname]) != len(params):
            sys.exit(f"{fname}: spec lists {len(params)} parameter(s) {params} "
                     f"but the compiled function has "
                     f"{len(ir_params[fname])} {ir_params[fname]} "
                     f"(clang drops unused parameters of static functions)")
        req = sp.get("requires", "True")
        ens = sp.get("ensures", "True")
        # `c:<name>` is the ONLY way spec text refers to C variables:
        for text in (req, ens):
            for p in re.findall(r"c:(\w+)", text):
                if p not in params:
                    sys.exit(f"{fname}: spec refers to `c:{p}` but `{p}` is not a parameter")
        def scope(text):
            return re.sub(r"c:(\w+)", r"c_\1", text)
        req, ens = scope(req), scope(ens)
        sem = sp.get("semantics", "Flat32")
        if re.search(r"\bvalid\b", ens):
            sys.exit(f"{fname}: `valid` belongs in `requires`, not `ensures`")
        if sem == "Safe32":
            vt = sp.get("valid_text")
            if vt is not None:
                vt = scope(vt)
                if re.search(r"\bvalid\b", req.replace(f"(({vt}) = true)", "", 1)):
                    sys.exit(f"{fname}: `valid` inside a Prop-valued `requires` "
                             f"clause; state regions in their own Bool clause")
                regs = valid_regions(fname, vt)
            elif sp.get("requires_prop") and re.search(r"\bvalid\b", req):
                sys.exit(f"{fname}: `valid` inside a Prop-valued `requires` "
                         f"clause; state regions in their own Bool clause")
            else:
                regs = valid_regions(fname, req)
            rtxt = "[" + ", ".join(f"({a}, {n})" for a, n in regs) + "] ++ projectGR"
        elif re.search(r"\bvalid\b", req):
            sys.exit(f"{fname}: `valid` declares memory regions, which only "
                     f"`//@ semantics Safe32;` checks; under Flat32 it would "
                     f"look like a safety guarantee it does not give")
        # bare C param names are now illegal (they were the ambiguity);
        # spec-vocabulary words stay bare-meaning-vocabulary even when a
        # C parameter shares the name (the parameter is `c:<name>`).
        SPEC_VOCAB = {"result", "fuel", "m", "cur", "old"}
        for p in params:
            if p in SPEC_VOCAB:
                continue
            for name, text in (("requires", req), ("ensures", ens)):
                if re.search(rf"\b{p}\b", text):
                    sys.exit(f"{fname}: {name} uses bare `{p}`; C variables "
                             f"must be written `c:{p}`")
        pl = " ".join("c_" + p for p in params)
        if pl:
            pl = pl + " : Nat"
        args = ", ".join("c_" + p for p in params)
        modif = sp.get("modifies")
        out.append(f"/-- GENERATED from {cmt(cpath)} by c2lean.py — do not edit"
                   " (regenerate + review). -/")
        out.append("/-@")
        out.append(f"  spec for `{fname}` in {cmt(os.path.basename(cpath))}:")
        out.append(f"    requires  {cmt(req)}")
        out.append(f"    ensures   {cmt(ens)}")
        out.append(f"    semantics {sem}")
        if modif:
            out.append(f"    modifies  {cmt(modif)}   (frame condition: TODO in conclusion)")
        out.append("-/")
        binders = f"({pl}) (m\u2080 : Mem)" if pl else f"(m\u2080 : Mem)"
        # The WHOLE proposition is emitted as a named Prop constant, no
        # proof and no sorry: external proof files state
        # `theorem {fname}_cspec : {fname}_cspec_type := ...`, so the
        # kernel itself guarantees the proof matches the generated
        # statement (drift is impossible, not merely detected).
        def runner(safe):
            if safe:
                return (f"runModuleSafe projectM \"{fname}\" [{args}] ({rtxt})"
                        f" fuel m\u2080")
            return f"runModule projectM \"{fname}\" [{args}] fuel m\u2080"
        stmts = [("cspec", sem == "Safe32")]
        if sem == "Safe32":
            stmts.append(("flat", False))
        for suffix, safe in stmts:
          if suffix == "flat":
            out.append(f"/-- Flat32 counterpart of `{fname}_cspec_type` (implied "
                       f"by it via `runSafe_val`; not audited). -/")
          out.append(f"def {fname}_{suffix}_type : Prop :=")
          out.append(f"  \u2200 {binders},")
          pre_binds = ("let old : WordAt := fun p => Mem.get m\u2080 p;"
                       if re.search(r"\bold\b", req) else "")
          if sp.get("requires_prop"):
              # NOTE: double parens — a single-paren `( ... )` right after the
              # ∀'s binder list parses as another binder group, not a term.
              out.append(f"    (({pre_binds} {req} : Prop)) \u2192")
          else:
              out.append(f"    (({pre_binds} {req} : Bool) : Prop) \u2192")
          out.append("    \u2203 (fuel result : Nat) (m : Mem),")
          out.append(f"      {runner(safe)} = Res.val result m")
          cur_b = ("let cur : WordAt := fun p => Mem.get m p;\n          "
                   if re.search(r"\bcur\b", ens) else "")
          old_b = ("let old : WordAt := fun p => Mem.get m\u2080 p;\n          "
                   if re.search(r"\bold\b", ens) else "")
          if sp.get("ensures_prop"):
              out.append(f"      \u2227 ({cur_b}{old_b}({ens} : Prop))")
          else:
              out.append(f"      \u2227 (({cur_b}{old_b}({ens} : Bool)) : Prop)")
          out.append("")
        # Executable twin of the spec (counterexample search): same spec
        # text, evaluated on concrete inputs by the fuzz runner.
        # Prop-valued clauses cannot be evaluated -> no checker, and the
        # fuzzer reports the spec as unchecked.
        if not (sp.get("requires_prop") or sp.get("ensures_prop")):
            preb = "true" if req == "True" else f"(({req}) : Bool)"
            ensb = "true" if ens == "True" else f"(({ens}) : Bool)"
            cchecks.append((fname, len(params)))
            cbinders = f"({pl}) (m\u2080 : Mem)" if pl else "(m\u2080 : Mem)"
            out.append("set_option linter.unusedVariables false in")
            out.append(f"def {fname}_ccheck {cbinders} (fuel : Nat) : CVerdict :=")
            out.append("  let old : WordAt := fun p => Mem.get m\u2080 p")
            if sem == "Safe32" and regs:
                rlist = "[" + ", ".join(f"({a}, {n})" for a, n in regs) + "]"
                out.append(f"  if !(fuzzRegionsOk {rlist}) then CVerdict.big else")
            out.append(f"  if {preb} then")
            out.append(f"    match {runner(sem == 'Safe32')} with")
            out.append("    | Res.val result m =>")
            out.append("        let cur : WordAt := fun p => Mem.get m p")
            out.append(f"        if {ensb} then CVerdict.ok else CVerdict.violated")
            out.append("    | Res.err msg => CVerdict.ub msg")
            out.append("    | Res.stuck => CVerdict.stuck")
            out.append("  else CVerdict.pre")
            out.append("")
        else:
            out.append(f"-- {fname}: Prop-valued spec; not fuzz-checkable")
            out.append("")
        names.append(f"{fname}_cspec")
    return names

# The corpus IR (and therefore every Lean proof about IR shapes) was
# produced by clang 21.x.  IR shapes change between major versions,
# so a mismatch is an error, not a warning.
CLANG_MAJOR = 21

# Emitted into Programs.lean: verdict type of the executable spec twins
# (`<fn>_ccheck`) that the counterexample search evaluates.
# CVerdict, fuzzRegionBudget, fuzzRegionsOk: see C2Lean/Check.lean (library).


# Fuzz.lean (generated next to Programs.lean): the counterexample-search
# runner.  Samples random arguments/memories, evaluates every Bool spec's
# executable twin, prints FUZZ-FIND per counterexample, FUZZ-STATS per
# spec, FUZZ-DONE with the total.  Env tunables: FUZZ_SEED, FUZZ_SAMPLES,
# FUZZ_FUEL.  `ENTRIES` is replaced by the per-spec dispatch list.
FUZZ_TEMPLATE = """-- GENERATED by c2lean.py - counterexample search; do not edit.
-- Run: python3 tools/fuzz.py
import [MODULE]

set_option linter.unusedVariables false

open C2Lean [NS] Ll Spec

def envNat (k : String) (d : Nat) : IO Nat := do
  match (← IO.getEnv k) with
  | some s => pure ((String.toNat? s).getD d)
  | none => pure d

/-- One random argument: address-like, small, boundary, or wild. -/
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

/-- Random initial memory: random words at small addresses (256 words from 0). -/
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

/-- (name, arity, executable spec check) for every Bool-valued spec. -/
def ccheck_fns : List (String × Nat × (List Nat → Mem → Nat → CVerdict)) :=
  [ENTRIES]

def main : IO Unit := do
  let seed ← envNat "FUZZ_SEED" 12345
  let samples ← envNat "FUZZ_SAMPLES" 200
  let fuel ← envNat "FUZZ_FUEL" 4000
  let mut g := mkStdGen seed
  let mut findings := 0
  for (name, arity, chk) in ccheck_fns do
    let mut nok := 0
    let mut npre := 0
    let mut nstuck := 0
    let mut nub := 0
    let mut nviol := 0
    let mut nbig := 0
    for _ in List.range samples do
      let (m, g1) := fillMem g
      let (as, g2) := fuzzArgs g1 arity
      g := g2
      match chk as m fuel with
      | CVerdict.ok => nok := nok + 1
      | CVerdict.pre => npre := npre + 1
      | CVerdict.big => nbig := nbig + 1
      | CVerdict.stuck => nstuck := nstuck + 1
      | CVerdict.ub msg =>
        nub := nub + 1
        IO.println s!"FUZZ-FIND {name} args={as} => UB {msg}"
      | CVerdict.violated =>
        nviol := nviol + 1
        IO.println s!"FUZZ-FIND {name} args={as} => postcondition VIOLATED"
    IO.println s!"FUZZ-STATS {name} ok={nok} pre={npre} big={nbig} stuck={nstuck} ub={nub} violated={nviol}"
    findings := findings + nub + nviol
  IO.println s!"FUZZ-DONE findings={findings}"
"""

def check_clang():
    exe = shutil.which("clang")
    if exe is None:
        sys.exit("c2lean: clang not found on PATH — install clang "
                 f"{CLANG_MAJOR}.x, or pass pre-compiled .ll files instead")
    try:
        out = subprocess.run([exe, "--version"], capture_output=True,
                             text=True).stdout
        major = int(re.search(r"version (\d+)", out).group(1))
    except Exception:
        sys.exit("c2lean: could not determine the clang version; need "
                 f"clang {CLANG_MAJOR}.x (`{exe} --version` failed)")
    if major != CLANG_MAJOR:
        sys.exit(f"c2lean: found clang {major}.x, but this tool is calibrated "
                 f"for clang {CLANG_MAJOR}.x — IR shapes (and therefore proofs) "
                 f"differ between versions; use clang-{CLANG_MAJOR} or pass "
                 "matching .ll files directly")

def compile_c(p, tmpdir):
    # A C file may pin its own optimization level with a `//@ optimize O1`
    # comment (the IR shape a proof was written against is part of the
    # example, and the C source is the single place to record that).
    opt = "O0"
    src = open(p, errors="replace").read()
    m = re.search(r"//@\s*optimize\s+(O[0-3sz])\b", src)
    if m:
        opt = m.group(1)
    stem = os.path.splitext(os.path.basename(p))[0]
    ll = os.path.join(tmpdir, stem + ".ll")
    r = subprocess.run(["clang", "-" + opt, "-emit-llvm", "-S", p, "-o", ll],
                       capture_output=True, text=True)
    if r.returncode != 0:
        sys.exit(f"c2lean: clang failed on {p} (exit {r.returncode}):\n"
                 + r.stderr.strip())
    return ll

def main():
    import argparse
    ap = argparse.ArgumentParser(
        prog="c2lean.py",
        description="Translate C (via clang) or LLVM IR into Lean: ASTs + spec skeletons.",
        epilog="Deterministic, fail-closed, all-or-nothing; see the module "
               "docstring for the full behavior contract.",
        formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("paths", nargs="+", metavar="FILE.c|FILE.ll",
                    help="C sources (compiled with clang -O0) and/or LLVM IR "
                         "files — the whole linked project")
    ap.add_argument("-o", metavar="FILE", default=None, dest="out",
                    help="output file (default: C2Lean/Programs.lean)")
    ap.add_argument("--namespace", metavar="NS", default="C2Lean",
                    help="Lean namespace of the generated program (default: "
                         "C2Lean); give each program its own (e.g. "
                         "C2Lean.Qsort) to import several side by side")
    ap.add_argument("--module", metavar="MOD", default=None,
                    help="Lean module name of the output file, imported by "
                         "the generated audit and fuzz runner (default: "
                         "derived from -o, e.g. C2Lean/Programs.lean -> "
                         "C2Lean.Programs)")
    ap.add_argument("--audit", metavar="FILE", default=None,
                    help="where to write the proof audit (default: "
                         "Audit.lean next to -o)")
    ap.add_argument("--fuzz", metavar="FILE", default=None,
                    help="where to write the counterexample-search runner "
                         "(default: Fuzz.lean next to -o)")
    ap.add_argument("--proofs", metavar="MOD", default="Proofs",
                    help="module the audit imports to find the proofs "
                         "(default: Proofs)")
    ap.add_argument("--check", action="store_true",
                    help="linter mode: validate inputs + verify generated "
                         "files are fresh; write nothing, exit non-zero on "
                         "any problem")
    args = ap.parse_args()
    check, paths = args.check, args.paths
    import os.path
    # early validation: fail with messages, never tracebacks
    for p in paths:
        if not os.path.isfile(p):
            sys.exit(f"c2lean: no such file: {p}")
        if not p.endswith((".c", ".ll")):
            sys.exit(f"c2lean: unsupported input (want .c or .ll): {p}")
    out = args.out or os.path.join("C2Lean", "Programs.lean")
    ns = args.namespace
    if not re.fullmatch(r"[A-Za-z_]\w*(\.[A-Za-z_]\w*)*", ns):
        sys.exit(f"c2lean: bad --namespace `{ns}` (want a dotted Lean name)")
    module = args.module
    if module is None:
        rel = os.path.relpath(out) if not os.path.isabs(out) else os.path.basename(out)
        module = os.path.splitext(rel)[0].replace(os.sep, ".")
    if not re.fullmatch(r"[A-Za-z_]\w*(\.[A-Za-z_]\w*)*", module):
        sys.exit(f"c2lean: cannot derive a module name from {out}; pass --module")
    for m_ in (args.proofs,):
        if not re.fullmatch(r"[A-Za-z_]\w*(\.[A-Za-z_]\w*)*", m_):
            sys.exit(f"c2lean: bad module name `{m_}`")
    tmp_out = False
    if out == "-":                      # fresh, collision-free temp target
        stem = os.path.splitext(os.path.basename(paths[0]))[0]
        out = os.path.join(tempfile.mkdtemp(prefix="c2lean-"), stem + ".lean")
        tmp_out = True
    for p in paths:
        if os.path.exists(out) and os.path.samefile(p, out):
            sys.exit(f"c2lean: refusing to write {out}: it is also an input")
    d = os.path.dirname(out)
    if d and not os.path.isdir(d):
        sys.exit(f"c2lean: no such directory: {d} (output: {out})")
    if any(p.endswith(".c") for p in paths):
        check_clang()
    tmpdir = tempfile.TemporaryDirectory(prefix="c2lean-")
    inputs = []                          # (ll_path, explicit_spec_c, label)
    for p in paths:
        if p.endswith(".c"):
            inputs.append((compile_c(p, tmpdir.name), p, p))
        else:
            inputs.append((p, None, p))
    prog, spec_out = [], []
    usings = []
    nspecs = 0
    audit_names = []
    cchecks = []                         # (fname, arity) of fuzz-checkable specs
    defined, module_names = {}, []
    ir_params = {}                       # fname -> [param names] from the IR
    texts = {ll: open(ll).read() for ll, _, _ in inputs}
    for ll, _, label in inputs:         # pass 1: lay out globals
        globals_prepass(label, texts[ll])
    for path, spec_c, label in inputs:
        mod = llvm.parse_assembly(texts[path])
        mod.verify()  # LLVM itself checks the IR — free static analysis
        stem = os.path.splitext(os.path.basename(path))[0]
        for f in mod.functions:
            if f.is_declaration:
                continue
            params, blocks = convert_function(f)
            ir_params[f.name] = params
            pl = ", ".join(f'"{p}"' for p in params)
            prog.append(f"def {f.name}F : Func where")
            prog.append(f"  params := [{pl}]")
            prog.append("  blocks :=")
            rows = []
            for name, instrs, term in blocks:
                indented = ",\n".join("      " + s.strip() for s in instrs)
                if instrs:
                    rows.append(f"  (\"{name}\",\n    ([\n{indented}],\n     {term}))")
                else:
                    rows.append(f"  (\"{name}\", ([], {term}))")
            prog.append("  [" + ",\n".join(rows) + "]")
            prog.append("")
        funcs = [f.name for f in mod.functions if not f.is_declaration]
        for n in funcs:
            if n in defined:
                sys.exit(f"{label}: function `{n}` already defined in "
                         f"{defined[n]} — duplicate symbol (the C linker "
                         f"would reject this too)")
            defined[n] = label
        entries = ", ".join(f'("{n}", {n}F)' for n in funcs)
        prog.append(f"def {stem}M : Module := [{entries}]")
        prog.append("")
        module_names.append(f"{stem}M")
        # spec side: c/<stem-minus-_cl>.c, if it exists
        base = stem[:-3] if stem.endswith("_cl") else stem
        # spec source: the .c given on the command line (if any), else
        # <stem>.c next to the .ll, else c/<stem>.c
        cpath = spec_c or next(
            (c for c in (os.path.join(os.path.dirname(path), base + ".c"),
                         os.path.join("examples", base + ".c"))
             if os.path.exists(c)), None)
        if cpath:
            specs, fusings = parse_c(cpath)
            for u in fusings:
                if u not in usings:
                    check_vocab(u)
                    usings.append(u)
            nspecs += len(specs)
            audit_names += emit_specs(spec_out, cpath, f"{stem}M", specs,
                                      ir_params, cchecks)

    # Cross-file link check: every call target must be defined in the
    # project (this is where `printf` and friends die).
    for callee, txt in CALL_TARGETS:
        if callee not in defined:
            sys.exit(f"call to undefined function `{callee}` (external calls "
                     f"are not supported): {txt}")

    # Safe32: every global is an allocated, initialised region of every run.
    gr = ", ".join(f"({GLOBALS[n]}, {GSIZES[n]})" for n in sorted(GLOBALS))
    prog.append("/-- Global variables as Safe32 regions (allocated + initialised). -/")
    prog.append(f"def projectGR : Ranges := [{gr}]")
    prog.append("")
    if GLOBALS:
        prog.append("/-- Global variable addresses (linker layout). -/")
        for name, addr in sorted(GLOBALS.items()):
            prog.append(f"def {name} : Nat := {addr}")
        cells = ", ".join(f"({a}, {v})" for a, v in GVALUES)
        prog.append(f"def projectG : Mem := {{ cells := [{cells}],"
                    " next := 0 }")
        prog.append("")
    # the linked program: every module concatenated (like a static linker).
    # Cross-file calls resolve here; spec skeletons run against projectM.
    if module_names:
        prog.append("def projectM : Module := " + " ++ ".join(module_names))
        prog.append("")
    progtxt = ("-- GENERATED by c2lean.py from " + ", ".join(paths)
               + " -- do not edit\n"
               + ("import C2Lean.Semantics.Flat32\nimport C2Lean.Semantics.Safe32\nimport C2Lean.SpecLib\nimport C2Lean.Check\n"
                  + "".join(f"import {u}\n" for u in usings)
                  + "set_option autoImplicit false\n\n")
               + f"namespace {ns}\nopen Ll Spec C2Lean\n\n"
               + "\n".join(prog) + "\n"
               + "\n".join(spec_out) + f"\nend {ns}\n")
    # The audit is a *gate*, not a report.  For every spec proof constant it
    # checks, inside the kernel-fed metaprogram:
    #   1. the proof exists (else AUDIT-MISSING, informational);
    #   2. its TYPE is definitionally the generated `<fn>_cspec_type`
    #      (a proof of `True` under the right name is not a proof of the spec);
    #   3. its axiom set is contained in {propext, Classical.choice, Quot.sound}
    #      -- so `sorryAx` fails, and so does `native_decide` (Lean.ofReduceBool),
    #      and any user-declared axiom (e.g. `axiom cheat : False`).
    # Any violation makes this file elaboration FAIL (exit != 0), so the
    # Makefile gate trips without grepping output for anything.
    # STRICT mode (env C2LEAN_STRICT=1, the Makefile default): a spec
    # without a proof is a FAILURE, not an informational line.
    strict = os.environ.get("C2LEAN_STRICT", "0") == "1"
    # C2LEAN_PENDING (comma-separated function names, e.g. "addtwice,sum")
    # marks specs whose handwritten proof is mid-migration: a missing proof
    # for them is reported as AUDIT-PENDING instead of failing the audit.
    pending = [p for p in os.environ.get("C2LEAN_PENDING", "").split(",") if p]
    missing_arm = ("    | none => if pending.contains nm then "
                   "logInfo s!\"AUDIT-PENDING {nm} (proof migration in progress)\" "
                   "else bad := bad.push"
                   " s!\"{nm}: MISSING PROOF (strict mode)\"\n"
                   if strict else
                   "    | none => logInfo s!\"AUDIT-MISSING {nm} (no proof yet)\"\n")
    audtxt = ("-- GENERATED axiom audit -- do not edit; run: "
              "lake env lean <this file>\n"
              f"import Lean\nimport {module}\nimport {args.proofs}\n\n"
              "open Lean Elab Command in\n"
              "#eval show CommandElabM Unit from do\n"
              "  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]\n"
              "  let pending : List Name := [" +
              ", ".join(f"`{ns}.{n}_cspec" for n in pending) + "]\n"
              "  let proofs : Array Name := #[" +
              ", ".join(f"`{ns}.{n}" for n in audit_names) + "]\n"
              "  let mut bad : Array String := #[]\n"
              "  for nm in proofs do\n"
              "    match (\u2190 getEnv).find? nm with\n" +
              missing_arm +
              "    | some ci =>\n"
              "        let tyName := match nm with\n"
              "          | .str p s => .str p (s ++ \"_type\")\n"
              "          | nm => nm\n"
              "        if !(\u2190 getEnv).contains tyName then\n"
              "          bad := bad.push s!\"{nm}: no spec constant {tyName}\"\n"
              "        else\n"
              "          let okType \u2190 liftTermElabM\n"
              "            (Lean.Meta.isDefEq ci.type (mkConst tyName))\n"
              "          let ax \u2190 liftCoreM (Lean.collectAxioms nm)\n"
              "          let off := ax.toList.filter fun a => !allowed.contains a\n"
              "          if !okType then\n"
              "            bad := bad.push s!\"{nm}: TYPE MISMATCH (proof states something other than {tyName})\"\n"
              "          else if !off.isEmpty then\n"
              "            bad := bad.push s!\"{nm}: disallowed axioms {off}\"\n"
              "          else\n"
              "            logInfo s!\"AUDIT {nm}: {ax.toList}\"\n"
              "  unless bad.isEmpty do\n"
              "    throwError (\"AUDIT FAILED:\\n\" ++ String.intercalate \"\\n\" (bad.toList))\n")
    auditpath = args.audit or os.path.join(os.path.dirname(out) or ".", "Audit.lean")
    # Counterexample-search runner (see FUZZ_TEMPLATE): one dispatch
    # entry per Bool-valued spec; Prop-valued specs are not evaluable.
    entries = ",\n  ".join(
        f'("{n}", {a}, fun as m f => {n}_ccheck '
        + " ".join(f"(as.getD {i} 0)" for i in range(a)) + " m f)"
        for n, a in cchecks)
    fuzztxt = (FUZZ_TEMPLATE.replace("[ENTRIES]", "[\n  " + entries + "]\n")
               .replace("[MODULE]", module).replace("[NS]", ns))
    fuzzpath = args.fuzz or os.path.join(os.path.dirname(out) or ".", "Fuzz.lean")
    for p_ in (auditpath, fuzzpath):
        d_ = os.path.dirname(p_)
        if d_ and not os.path.isdir(d_):
            sys.exit(f"c2lean: no such directory: {d_} (output: {p_})")
    targets = [(out, progtxt), (auditpath, audtxt), (fuzzpath, fuzztxt)]
    if check:
        stale = []
        for path, want in targets:
            try:
                if open(path).read() != want:
                    stale.append(path)
            except FileNotFoundError:
                stale.append(path)
        if stale:
            sys.exit("c2lean: STALE: " + ", ".join(stale)
                     + " (rerun without --check)")
        print(f"c2lean: fresh ({len(paths)} modules, {nspecs} specs)")
        return
    for path, want in targets:
        try:
            with open(path, "w") as fh:
                fh.write(want)
        except OSError as e:
            sys.exit(f"c2lean: cannot write {path}: {e.strerror}")
    print(f"c2lean: wrote {out} ({len(paths)} modules, {nspecs} specs)",
          file=sys.stderr)
    if tmp_out:                         # stdout carries ONLY the path
        print(out)

if __name__ == "__main__":
    main()
