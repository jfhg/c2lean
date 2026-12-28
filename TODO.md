# TODO

## Current status: pointer rung and release preparation

- `ptr.c` adds Safe32 proofs for `reverse` and `bsearch`.  `bsearch`
  also proves `Ptr.RetInArray`: the result is null or an element of the
  declared window.
- The frontend accepts the pointer IR shapes used by these examples, with
  exact null handling and type checks.  `tests/frontend_regression.py` is
  part of `tools/check.sh`.
- `tools/jit_check.py` creates its output directory, so a clean-tree
  `make calibrate` works.
- GitHub Actions is deferred for now.  Remaining release work is
  release metadata/tagging and publishing.

## Phase 1 (integer UB semantics) — done

The machine and frontend are UB-aware (commit `7955303` + follow-ups):
`Instr.bin` carries LLVM's `nsw`/`nuw` flags, `binUB` is the UB oracle,
`stepOne` refuses a flagged violating binop with `StepR.err ("UB: <op>")`,
and the frontend parses `nsw`/`nuw` (i32), `ashr`, `sdiv`/`udiv`,
`srem`/`urem`.  The UB corpus DETECTS `sovfl.c` (add), `shift32.c`
(shl) and `divzero.c` (sdiv).  Specs were tightened where the C itself
had UB: `twice` (x < 2^30), `addtwice` (halves < 2^29), `bump`
(counter < 2^31 - 1), `sum` (elements < 2^28).

**Proof migration: complete.**  Every spec is GREEN in STRICT mode
(`PENDING_PROOFS`/`PENDING_SPECS` are empty).  What it took, for the
record (the earlier diagnosis — "long `runR` chains overflow the
kernel's native stack, split at pinned configs" — was only right for
`Addtwice`):

- `Addtwice`: compositional.  `twice_call` summarizes one call of
  `twice` from an arbitrary caller frame; the caller is a handful of flat
  `stepOne_*` steps around two uses of it (0.6 s, was a stack overflow).
- `stepOneX` (`Reach.lean`), the shared shallow stepper, had three
  performance bugs that made Qsort/DijMin diverge:
  (a) the `binUB_add_ok` alternative was UNGUARDED: `apply` against a
      `sub`/`mul` goal made the unifier unfold `binUB` over the symbolic
      env chain (`maxRecDepth`).  The `binUB` discharge now lives in
      `binUBX`, each alternative guarded by a reducible `show` on the
      opcode, with new lemmas `binUB_sub_ok`, `binUB_sub_nsw_ok`
      (`pi - 1` with `pi = 0`), `binUB_add_m1` (`x + 4294967295`),
      `binUB_mul_ok` (`u * V`);
  (b) every LOSING `apply stepOne_<op>` unfolded `stepOne` over the whole
      config, so a step's cost grew geometrically down a chain.  The flat
      lemmas are now tried first under `with_reducible` (instant mismatch),
      with the old default-transparency alternatives kept as fallback;
  (c) terminators had no lemma and fell through all failing alternatives
      to `rfl` (543 s for one `jump` in `minDistance`).  `stepOne_jump`,
      `stepOne_ret_retTo`, `stepOne_retv_retTo` are now in the fast tier.
- Small proof edits: Qsort's `qs_call` steps its `callv`/`jump`/`retv`
  with the flat lemmas directly; three `dsimp only` after a `dstp` in
  DijMain/DijFinal became `try dsimp only` (the jump step now yields a
  flat config, nothing left to simplify).

Rule for new proofs: never leave a stepper alternative that can lose
at default transparency in front of a likely winner — every `apply` that
fails on a big symbolic config is paid in full.

## Layout: library vs examples (2026-11-30) — done

- `lake build` at the root builds only the LIBRARY (`C2Lean`: machine,
  spec vocabulary, `C2Lean.Check`, proof tooling `C2Lean.Proof.Reach` /
  `SReach`); the examples are built only from `examples/` (`make`).
- Each example is its own program (`foo.c` -> `Gen.Foo`, namespace
  `C2Lean.Foo`), translated exactly like a user's file; corpus-specific
  tactics live with their example (`Proofs/QsortTactics.lean`,
  `Proofs/DijInfra.lean`) because tactic macros resolve names where they
  are DEFINED.
- `c2lean.py --namespace/--module/--audit/--fuzz/--proofs` for
  out-of-tree projects; `tests/outoftree/` is one, run by the gate.
  It found a generator bug on its first run (a program outside the
  `C2Lean` namespace could not see `CVerdict`).
- Possible later: `examples/` as its own Lake package (option b), and a
  multi-file example (one program linked from several C files).

## Phase 2 (memory safety) — architecture chosen, prototype green

### Decision: memory safety is a MONITOR over Flat32, not a new machine

`C2Lean/Semantics/Safe32.lean`: `stepSafe` runs `Flat32.stepOne`
unchanged and keeps a `Mon` (live allocations + initialised ranges) beside
the config.  Before each step `Mon.check` refuses an out-of-bounds
load/store or an uninitialised read (`UB: …`); after it, `Mon.next`
records `alloca`s, stores, and frame pops (returning into `retTo n` drops
everything at or above `n` — frames are bump-allocated, so that is
exactly the callee's frame; dangling pointers to popped locals then fail
the bounds check for free).

This answers both worries — harder proofs, and wanting several semantics:

- **Proofs decompose.**  `runSafe_of_flat`: a Flat32 result plus
  `SafeRun` (the monitor never fires along the *Flat32* run) is the same
  Safe32 result.  So a Safe32 spec = the existing functional proof
  (unchanged) + a separate memory-safety obligation.  Neither proof knows
  about the other; the obligation can also be attempted first, alone.
- **Semantics form a refinement chain, not separate worlds.**
  `runSafe_val`: every Safe32 result is a Flat32 result, so a Safe32 spec
  IMPLIES its Flat32 counterpart.  Choosing the stronger semantics never
  loses anything, and a corpus can prove Flat32 first and upgrade later.
- **Flat32 stays put.**  All 10 original Flat32 proofs are untouched;
  Flat32 remains a selectable semantics (cheap, functional correctness only).

Evidence (all in the gate): `Proofs/TwiceSafe.lean` proves `twice` under
Safe32 as `twice_cspec` + a ~25-line mechanical `twice_saferun`; scratch
runs of the UB corpus give `offbyone` -> `UB: store out of bounds`,
`uninit` -> `UB: read of uninitialised memory`, correct array code ->
same result as Flat32, an under-declared region -> refused; `offbyone`
with an adjacent allocated array -> accepted (by decision), with the
region ending mid-word -> refused (byte granularity).

### Steps, in order

1. ✅ **`SReach`** (`Proofs/SReach.lean`): `Reach` over `(Config, Mon)`
   with `SReach.runSafe`/`toRun`/`toRunQ` transfer lemmas, flat step
   lemmas per instruction, and tactics `sstep`/`srun`/`srunF`/`sbrtF`/
   `sbrnF`/`covers`.  DESIGN CHANGE vs the original plan: new proofs walk
   the run ONCE (single walk), with one `covers` side goal per memory
   access — the Phase 1 `binUB` pattern — instead of a Flat32 proof plus a
   separate `SafeRun` walk.  Reason: safety facts need the functional loop
   invariants (`a[i]` is in bounds BECAUSE `i < n`), so a separate walk
   would restate them.  Decomposition (`runSafe_of_flat`) stays available
   and is regression-tested (`twice_cspec_decomp`).  Pure instructions
   reuse `stepOneX` unchanged (`SReach.pure`).
2. ✅ **Small specs ported**: twice, addtwice (calls + frame pops), sum
   (loop over a caller array), swap (accesses through caller pointers,
   aliasing allowed).  Measured (non-blank, non-comment lines, Flat32 vs
   Safe32): sum 176 vs 161, swap 50 vs 35, addtwice 85 vs 48 — every
   bounds/init check was discharged automatically by the stepping
   tactics; the manual extra is the monitor facts in loop invariants
   (`hL`/`hI` in `sum_iter_safe`) and the region setup.  Globals (get,
   bump, read_counter) ported too (`Proofs/GlobalsSafe.lean`).
3. ✅ **Generator**: per-FUNCTION `//@ semantics Safe32;` (per function,
   not per file: `swap` lives in qsort.c and must not force qsort to
   migrate with it).  `valid a n` (SpecLib: `a + n ≤ FRAME0`) conjuncts
   are extracted into the region list of `runModuleSafe`; rejected under
   Flat32, in `ensures`, or anywhere but a top-level `&&` conjunct.  A
   Safe32 spec also emits `<fn>_flat_type` (its Flat32 counterpart; the
   old Flat32 proofs live on as `<fn>_flat`).  Globals are always regions
   (`projectGR`).  Fuzzer and UB corpus run Safe32 rows: `offbyone` and
   `uninit` are detected; the adjacent-array row is (by decision) not.
   `fuzz.py` now rebuilds the program first (it used to fuzz a STALE
   build after `make gen` — a pre-existing bug found by mutation test).
4. ~~`getelementptr inbounds`~~ — dropped by decision (no provenance;
   see Decisions below).
5. ✅ **Port qsort, xtea and dijkstra.**
   - ✅ **qsort** (`Proofs/QsortSafe.lean`; `sort_cspec` and `swap_cspec`
     audited under Safe32, `valid c:a (4 * c:n)`).  Same architecture as
     the Flat32 proof (continuation-passing lemmas, same loop invariants),
     plus two monitor abstractions in `SReach.lean`: `Mon.Ok mo p` (word
     allocated + initialised) for what a lemma's code touches, and
     `Mon.Le mo mo' n` (everything below `n` stays covered) in
     continuations — pushes only add, a frame pop keeps what is below the
     frame, so callees and loop iterations hand back a `Mon.Le` fact and
     invariants transfer with `Mon.Ok.of_le` / `PMon.of_le`.  Size: 755
     lines vs 628 for the ported Flat32 lemmas (+20%; 50 lines are the
     one-time tactic + `PMon` setup).  Every per-access check is still
     discharged by the stepping tactics.  `outer`/`qs_call` were derived
     from the Flat32 text by scripted substitution.
   - ✅ **xtea** (`Proofs/XteaSafe.lean`, `valid c:v 8 && valid c:k 16`):
     derived from `Proofs/Xtea.lean` by scripted substitution; the
     register-only loops carry a constant monitor (`SReach.pure`), and the
     `covers` search finds every entry/exit access with no extra facts.
     Pitfall: the memory lemmas are applied `with_reducible`, so a folded
     `blkCfg` goal must be unfolded first (`sxstep` does).
   - ✅ **dijkstra** (`Proofs/DijSafe.lean`, the three arrays declared
     `valid`): `minDistance` (`MMon` + a `Mon.Le` handed back through the
     frame pop), init/relax/main loops (`DMon` for the nine frame slots —
     six initialised at entry, `count`/`u`/`v` allocated and initialised
     from their first store — and `DArr` for the arrays).  673 lines vs
     ~516 for the ported Flat32 lemmas (+30%; ~80 lines one-time setup).
     Generator: `valid`-only Bool clauses may now sit beside Prop-valued
     `requires` (joined as `(valid … && …) = true ∧ <prop>`).
     Pitfall found: a late `omega` over the stepped environment in
     `at41_safe` took 145 s; proving the transfer bounds up front, while
     the context is small, brought the module to ~28 s.

   **All 12 corpus specs are audited under Safe32** (the original ten plus
   the two pointer examples).  Follow-ups:
   - `dist`/`sptSet` are declared `valid` (initialised) although
     dijkstra writes them before reading — a stronger precondition than
     needed; an "allocated only" region clause would state it exactly.
   - ✅ The old 1024-byte caller-memory limit is gone everywhere
     (`validAt` deleted from SpecLib; `sum`/`xtea`/`sort` specs keep only
     `valid`; dijkstra's `V <= 15` is gone — `V <= 23169` is DERIVED from
     the `valid` regions, `dij_V_of_valid`).  Proofs now take array
     bounds from `valid` (`a + n <= FRAME0 = 2^31`) and frame bases
     `2^31 <= N`.  Dijkstra's pinned layout (graph at 0, dist and sptSet
     after it) remains a spec hypothesis.  Side effect caught by the gate: with
     no layout bound, the fuzzer drew `sort` lengths up to 2^29 and spent
     minutes evaluating `SmallAt`; it now skips samples whose declared
     regions exceed `fuzzRegionBudget` (verdict `big`, counted).
6. ✅ **Sanitizer cross-check** (see Guards below).  Still open:
   implement `//@ modifies` (the allocation table makes frame conditions
   easy to state).

Guards: ✅ per-module proof-time budget in `tools/check.sh`
(`PROOF_TIME_BUDGET`, default 180 s; only rebuilt modules are timed).
✅ Sanitizer cross-check (`tools/san_check.py`, in the gate) — closes the
Phase 1 UBSan criterion and the Phase 2 ASan criterion (MSan covers
uninitialised reads): 16 functions (UB corpus + every corpus function)
on unconstrained random inputs, Safe32 vs ASan+UBSan / MSan at the same
-O level.  0 disagreements; verdict, UB kind, result and buffer contents
agree.  One documented divergence (`c-shift`): signed `<<` compiles to a
plain `shl`, so C-only shift UB is invisible to the machine (README,
model boundaries).  Mutation-tested: running the Lean side under Flat32
makes every memory-UB sample a reported disagreement.

Lessons from the ports (tactic hazards, same family as Phase 1):
`assumption` must be `with_reducible` in `coversSearch` (else it unfolds
`covers` over `FRAME0 = 2^31` against any `Bool` hypothesis); `done`
checks ALL goals, so `covers` runs under `focus`.

### Decisions (2026-11-30)

- **Region clause: a new `valid` predicate** (not `validAt`), meaning
  "allocated and initialised" — `//@ requires valid c:a (4 * c:n);`.
  Implemented (step 3).
- **Byte granularity now** (done in the prototype): allocations and init
  marks are byte ranges; an access needs every byte allocated (and, for a
  load, initialised).  Today's accesses are all 4 bytes (`accessBytes`);
  i8 accesses later just pass a different width.  Proof-side, coverage is
  shown with `Ranges.covers_of_mem` (one range containing the access), so
  obligations never unfold the byte loop.
- **No provenance, no `inbounds` check**: touching ANOTHER allocated
  object (adjacent array, neighbouring local), or straddling two adjacent
  allocations, is accepted.  Documented in `Safe32.lean` and the README
  ("Known model boundaries").  Step 4 above is therefore dropped.
  Consequence for the corpus: `offbyone.c` is detected only when the
  byte past the array is unallocated — keep its manifest row's regions
  that way.  Provenance was reconsidered and rejected: it needs shadow
  provenance for every register and memory cell, propagated through plain
  `add` (Flat32 has no pointer type; -O1 does address arithmetic with
  `add`), and would roughly double the safety obligation of -O0 code.

### Planned: guard gaps between allocations (accepted today, caught later)

Adjacent-object overflow is ACCEPTED TODAY; the plan to catch the common
case (overrun/underrun by less than the gap: `a[n]`, `a[-1]`) is gaps
between allocations, like ASan red zones.  Not scheduled yet.

1. **Caller regions** — with `valid` (step 3): `valid` additionally
   requires the 4 bytes after each declared region to lie in no other
   declared region.  No machine change, one more hypothesis in proofs.
   Price: specs no longer cover callers passing two adjacent pieces of
   one buffer (narrower, never wrong).
2. **Globals** — generator: `GLOBAL_BASE + 4 * index` gets a gap.  Only
   proofs that hardcode global addresses shift.
3. **Stack (`alloca`)** — change Flat32's `alloca` ONCE, globally, to bump
   by `roundup4 n + gap`.  Flat32 and Safe32 then still execute the same
   run, so `runSafe_eq`/`runSafe_of_flat` stay intact.  Cost: a one-time
   mechanical update of hardcoded frame offsets — ~86 occurrences in 7
   files on 2026-11-30 (Qsort 26, DijMain 20, DijLoops 19, Swap 11,
   DijMin 5, Addtwice 3, Sorting 2), mostly in the frame-layout Props
   (`PEnv`/`MEnv`/`DEnv`) and omega side goals.  Do it BEFORE many Safe32
   proofs exist; the churn grows with every proof that hardcodes offsets.
   Flat32 addresses are already fictional (frames at 2^31) and MCJIT
   calibration compares results, not addresses.
   REJECTED alternative: a gap only Safe32 uses — Flat32 and Safe32 would
   run different layouts, breaking the decomposition; repairing it needs
   a layout-independence theorem, hard because programs can observe
   addresses (pointer comparison).
4. Then add a UB-corpus row: `offbyone` with two adjacent caller arrays
   -> must be detected.

Still missed with gaps: strides that jump the gap (`a[n+5]`), and
overflow within one object (array field into the next struct field —
ASan misses that too).

### Still open / queued

- Frontend gap found by the corpus: calls returning `ptr` are refused,
  so `retlocal.c` cannot be exercised through a caller yet.
- From Phase 1: UBSan cross-check (the one missing exit criterion),
  `exact` flag, `trunc nsw/nuw`, i64 flags.

## Deferred / misc

- Stack-overflow check for `alloca` (deferred from "machine owns the
  stack"): a per-alloca `if next + sz ≤ 2^32` guard would block `rfl`
  stepping of entry blocks under opaque caller memories (the `if` is
  stuck when `m.next` is a variable).  Needs a hypothesis-passing design
  in the call lemmas, or a `bmod`-style bump.  Not urgent: wrapping
  requires ~2 GiB of frames, unreachable under any realistic fuel.
- Auto-discover spec statements in the audit (scan the environment for
  `*_cspec_type` instead of the hardcoded name list) — attempted and parked.
- Spec `c:` scoping discipline: live with it, decide later (history in the
  bflean repo's git log).
- i64/i8 + casts (trunc/sext/zext); byte-granularity memory for strings.
- Pointer initializers and int-only struct globals (frontend work).
- Per-block Hoare rules / loop-invariant framework to make big proofs
  less hand-built.  (`Proofs/Reach.lean` is the current substrate: a
  step-indexed reachability relation + `runI`/`brn` stepping tactics.)

## Semantics selector in spec comments (2nd semantics now exists: Safe32)

Idea: `//@ semantics Flat32;` per file (or per function), so the C author
chooses which interpreter the propositions quantify over.

Why it's a real axis (evidence: qsort): the program's `icmp` is signed,
`SortedAt` is `Nat` — the original spec was FALSE for words >= 2^31.  We
patched with a bridge hypothesis (`SmallAt`); a `semantics signed` choice
would instead bind `SortedAt` to the signed order and need no bridge.

Where the seam already is: the spec vocabulary (`getAt/SortedAt/PermAt`)
is semantics-neutral (`WordAt = Nat → Nat`); each generated spec touches
the machine in exactly ONE clause, `runModule projectM "f" args fuel m₀ =
Res.val result m`.  A selector would swap that clause's interpreter and
import the chosen model's vocabulary namespace.  Precedent for per-file
generator directives: `//@ optimize O1`.

Natural first consumers: Safe32 (Phase 2 — first in line), Flat64 (i64),
byte-granularity memory (i8/strings), the idealized-Nat + refinement
style from the bflean era.  Each new semantics should come with its
refinement theorem against Flat32 (as `runSafe_val` does), so the
semantics form a chain and a stronger spec implies the weaker ones.

Design rule if/when built: the selector MUST bind both the interpreter
AND the spec-vocabulary meanings together.  Same spec text silently
meaning different things under different runners is exactly the qsort
trap; switching one without the other reintroduces it.

## Open (from second external review, 2026-11)

- **leanchecker recheck**: the audit can still be bypassed by
  `set_option debug.skipKernelTC true` or a metaprogram `addDecl`.
  Running `leanchecker` over the built oleans closes this — done via
  `tools/check.sh` (runs `lake env leanchecker --fresh Proofs`; it now
  checks exactly the GREEN aggregator and its imports).
- **STRICT mode**: done — `C2LEAN_STRICT=1` (Makefile default) makes a
  spec without a proof fail the audit (`C2LEAN_PENDING` exempts the
  mid-migration specs, printing `AUDIT-PENDING`).
- **UB/poison semantics**: integer arithmetic done (see top of file);
  memory UB is Phase 2 (`examples/ub/` corpus + `tools/ub_check.py`).
- CI: GitHub Actions is deferred for now; `tools/check.sh` is the local
  gate: make + frontend regression + calibrate + leanchecker + fuzz +
  ub corpus + sanitizer cross-check + the out-of-tree project.
