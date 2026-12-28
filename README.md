# c2lean — experimental Lean models of compiled C programs

`c2lean.py` translates C (via clang's LLVM IR) into Lean 4.
It implements a small fragment of LLVM IR (SSA, `icmp`/`br`/`phi`,
`alloca`/`load`/`store`/`gep`, calls, recursion, globals) plus a
fuel-bounded abstract machine that executes it.
In the C source code `//@` spec comments express propositions about the
Lean translation, e.g. from `qsort.c`:
```
//@ using Specs.Qsort;
//@ semantics Safe32;
//@ requires valid c:a (4 * c:n);
//@ requires SmallAt old c:a c:n;
//@ ensures  SortedAt cur c:a c:n && PermAt cur old c:a c:n;
```
Spec text is Lean: `c:name` refers to the C variable `name`, `result`
is the return value, `m₀` the initial memory, `old`/`cur` read words out
of the initial/final memory.  Predicates come from two places: the kernel
vocabulary (`C2Lean/SpecLib.lean`: `WordAt`, `getAt`, `valid`) and
per-corpus mathematics linked in with `//@ using`, e.g.
`examples/Specs/Qsort.lean`, `examples/Specs/Dijkstra.lean`.
Propositions too large for one-line clauses can be stated as named
Props: `//@ requires Prop some_pre ...;` / `//@ ensures Prop some_post ...;`
(see `dijkstra.c`).

### Choosing a semantics

Each spec picks the machine its statement quantifies over, with a
per-function clause:
```
//@ semantics Safe32;
//@ requires valid c:a (4 * c:n);
```
- **Flat32** (default): functional correctness; integer UB (`nsw`/`nuw`
  overflow, bad shifts, division by zero) makes the run fail.
- **Safe32**: Flat32 plus a memory-safety monitor
  (`C2Lean/Semantics/Safe32.lean`): every load/store must hit allocated
  memory, every load initialised memory, and dangling frame pointers are
  caught.  The caller's memory is declared with `valid <addr> <bytes>`
  conjuncts in `requires` (allocated and initialised; must lie below the
  stack); globals are always allocated.  A Safe32 spec implies its
  Flat32 counterpart (`runSafe_val`; emitted as `<fn>_flat_type`).
  See "Known model boundaries" for what Safe32 does not check.

Proofs are provided externally in `examples/Proofs/`; the generated
statement is a named `Prop` constant, so the kernel itself guarantees a
proof matches the spec — and the audit re-checks every proof's type and
axioms.  c2lean does not guarantee memory safety; it assumes it.

```
C source + //@ specs  ──c2lean.py──  Lean statements  ──kernel──  proofs
        make:   regen + lake build + axiom audit
```

## Using it

Prerequisites (Ubuntu):
```
sudo apt install elan python3
pip install llvmlite          # the apt python3-llvmlite may be too old for clang 21 IR
```
clang **21.x** is required (IR shapes are calibrated to it; Ubuntu's
default `apt install clang` may give an older major — use
`apt.llvm.org` packages or a matching toolchain).  The Lean toolchain
version is pinned in `lean-toolchain`; `elan` picks it up automatically.

```
git clone … c2lean && cd c2lean
lake build           # the LIBRARY: machine, spec vocabulary, proof tooling
```
`lake build` builds only the library — never the examples, so a fresh
checkout builds without any generated files.

### On your own C files

Your C code lives in its own Lake project that depends on c2lean.
`tests/outoftree/` is a complete, tested instance of everything below.

```
# lakefile.toml                      # lean-toolchain: copy c2lean's
name = "myproj"
defaultTargets = ["MyProj"]

[[require]]
name = "c2lean"
path = "../c2lean"                   # or a git source

[[lean_lib]]
name = "MyProj"                      # MyProj.lean imports MyProj.Program, MyProj.Proof
```
Translate the C file (one program per call; pass several files to link
them into one program), then build, audit and fuzz:
```
python3 ../c2lean/c2lean.py foo.c -o MyProj/Program.lean \
    --module MyProj.Program --namespace MyProj \
    --audit Check/Audit.lean --fuzz Check/Fuzz.lean --proofs MyProj.Proof
lake build                           # program + your proofs
lake env lean Check/Audit.lean       # AUDIT MyProj.f_cspec: [axioms] (C2LEAN_STRICT=1: missing proof fails)
lake env lean --run Check/Fuzz.lean  # counterexample search on random inputs
```
`MyProj/Program.lean` holds the translated functions and, per `//@`
spec, the statement `f_cspec_type`; your proof is
`theorem f_cspec : f_cspec_type` in namespace `MyProj`, using
`import C2Lean.Proof.SReach` (Safe32) or `C2Lean.Proof.Reach` (Flat32).
The generated files are build products: regenerate them after editing
the C file.

### The examples

`examples/` is the test suite and the worked examples; it is built and
checked only from there.  Each `foo.c` is translated on its own, exactly
as above: `build/Gen/Foo.lean`, namespace `C2Lean.Foo`, proofs in
`examples/Proofs/`.

The pointer rung (`ptr.c`) adds `reverse` and `bsearch` under Safe32.
`reverse` proves `Ptr.FrameOutside`; `bsearch` proves `Ptr.SameAll` and
`Ptr.RetInArray`, meaning its result is null or `a + 4*i` for some
`i < n`.  These are safety/frame properties, not full functional
correctness.
```
cd examples
make                 translate every .c, build, print the axiom audits
make gen             only write the generated Lean (into build/)
make proofs          only regenerate the Proofs.lean aggregator
make fuzz            counterexample search: random inputs vs every Bool spec
make ub              UB corpus: verdicts for examples/ub/ vs its manifest
make clean           remove everything generated
make calibrate       MCJIT cross-check: run the examples as real machine
                     code and kernel-check that the Lean machine agrees
```
The audit lists each spec: `AUDIT <name>` with the axioms its proof
uses (and fails the build if a proof states the wrong proposition or
uses more than `propext, Classical.choice, Quot.sound`), or
`AUDIT-MISSING <name>` when no proof exists yet.  In STRICT mode (the
Makefile default, `STRICT=0` to relax) a spec without a proof fails
the build outright.

## Counterexample search and the UB corpus

`make fuzz` (or `python3 tools/fuzz.py`) runs the Lean machine on
random inputs and evaluates the *executable twin* of every Bool spec —
the generator emits `<fn>_ccheck` next to each `<fn>_cspec_type`, same
spec text, `Bool`-valued on concrete arguments.  A `VIOLATED` verdict
is a counterexample to a spec somebody believes; the tool exits nonzero
when any finding appears.  For Safe32 specs the sampler skips (verdict
`big`, counted) any sample whose declared `valid` regions exceed
`fuzzRegionBudget` (4096 bytes) before evaluating the precondition — a
bound on what is sampled, not on what the spec states.  Prop-valued specs
(dijkstra and the pointer examples) are not evaluable and are skipped.

`examples/ub/` is the negative-test corpus: tiny C snippets each
containing one known UB (signed overflow, off-by-one write, return of
a local's address, uninitialised read, shift by 32, division by zero).
`python3 tools/ub_check.py` runs each through the machine on random
inputs and compares the verdict against `examples/ub/manifest.tsv`.
Since Phase 1 the machine REFUSES arithmetic UB: `nsw`/`nuw` flags are
preserved through the frontend, and a violating `add`/`sub`/`mul`/`shl`
or a division by zero (incl. `INT_MIN / -1`) makes `stepOne` return
`StepR.err ("UB: <op>")` — so `sovfl.c`, `shift32.c` and `divzero.c`
are `detected`.  Memory UB (off-by-one, use-after-return, uninitialised
reads) is still `not-detected`; that is Phase 2.

`python3 tools/san_check.py` cross-checks the machine against the real
compiled code: every function in `examples/san/manifest.tsv` runs on the
same random inputs under Safe32 and natively under clang's sanitizers
(ASan+UBSan, and MSan in a separate build), at the same optimisation
level.  The machine must refuse a run (`UB: …`) exactly when a sanitizer
reports, with the same kind of UB (integer / memory bounds /
uninitialised read), and otherwise agree on the result and every buffer
word.  Known divergences are named per row (see "Known model
boundaries") and counted, never hidden.

`tools/check.sh` is the full local gate: make + frontend regression +
calibrate + leanchecker + fuzz + ub corpus + sanitizer cross-check + the
out-of-tree project, in one command.  The pointer frontend regression can
also be run directly with `python3 tests/frontend_regression.py`.

## Handing a spec to a prover

Four kinds of files suffice: `C2Lean/Semantics/Flat32.lean` (the
machine), `C2Lean/SpecLib.lean` (kernel vocabulary), the corpus
vocabulary linked via `//@ using` (`examples/Specs/*.lean`), and the
generated program (`MyProj/Program.lean`, or `examples/build/Gen/<Prog>.lean`
for an example: ASTs + spec statements).  Then ask for a proof of the
respective `<fn>_cspec`.  For anything with a loop the prover will also
want `C2Lean/Proof/Reach.lean` (step-indexed machinery for symbolic runs:
direct reduction on a loop run diverges).  A Safe32 spec additionally needs
`C2Lean/Semantics/Safe32.lean` and `C2Lean/Proof/SReach.lean` (the
same machinery over machine + monitor; `Proofs/SumSafe.lean` is the
worked loop example).

## What must be trusted

- `c2lean.py` itself (its IR parsing is fail-closed: anything it does not
  understand aborts rather than mistranslates) and the clang→IR step.
- The spec text in `//@` comments — it is Lean, spliced verbatim.
- **`examples/Specs/*.lean` vocabulary files** — a spec means whatever
  its definitions say, so review them like the specs themselves.  The
  generator rejects vocabulary files containing notation/macro/syntax
  extensions, axioms, `set_option`, or imports of the generated program;
  review still applies to what remains.
- The proofs, as always, are not trusted: the kernel checks them and the
  audit checks their types and axiom sets.

## Known model boundaries

- Memory is total: unallocated reads return 0 (LLVM calls them poison);
  no `free`, no detection of memory UB (out-of-bounds, use-after-return,
  uninitialised reads).  Safety of memory is a precondition of each spec.
  Phase 2 adds the Safe32 semantics (opt-in per spec, see "Choosing a
  semantics"; all twelve corpus specs use it): Flat32 plus a monitor
  (`C2Lean/Semantics/Safe32.lean`) that refuses accesses to unallocated
  memory, dangling frame pointers and uninitialised reads, at byte
  granularity.  **It has no pointer provenance:** an access that runs out
  of one array into another *allocated* object (a neighbouring array or
  local), or straddles two adjacent allocations, is accepted, although C
  calls it UB.  A Safe32 proof therefore guarantees "only allocated,
  initialised memory is touched", not "every access stays within the
  object its pointer came from".  Guard gaps between allocations, which
  would catch the common small overruns, are planned (TODO.md, Phase 2).
  Integer arithmetic UB is detected (Phase 1): `nsw`/`nuw`/shift/division
  violations make the machine refuse the run (`StepR.err "UB: <op>"`),
  so every spec must — and does, via its proof — exclude them.
  i64 arithmetic is tracked mod 2^32 and its flags are not checked;
  a proof is about the IR under these semantics.

- Pointer comparisons use the flat model's raw addresses.  The pointer
  examples compare pointers into the same array; arbitrary C pointer
  comparisons do not have provenance-aware semantics.
- The machine models LLVM IR, so **C-level UB that clang does not encode
  in the IR is invisible to it**.  Found by the sanitizer cross-check:
  a signed C `a << b` compiles to a plain `shl` (no `nsw`), so shifting a
  negative value, or shifting out of the representable range, is UB in C
  (UBSan reports it) but defined wrapping arithmetic in the IR (the
  machine accepts it).  Shifts by 32 or more are caught on both sides.
  Since the IR carries no such UB, clang cannot exploit it either; a spec
  that must also exclude it has to say so in its precondition.
- IR shapes are calibrated to clang 21.x (opaque pointers since 15);
  the frontend fails closed on anything it does not understand.
