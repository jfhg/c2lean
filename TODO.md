# TODO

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

## Phase 2 candidates (memory UB)

- out-of-bounds read/write (`offbyone.c` still `not-detected`)
- use-after-return (`retlocal.c`), uninitialized reads (`uninit.c`),
  null deref
- `getelementptr inbounds` violations / pointer provenance
- i64 arithmetic flags (dropped today: the machine tracks values mod
  2^32, so 64-bit overflow is invisible; MCJIT calibration guards it)
- `exact` flag on fdiv; `trunc nsw/nuw`; poison-as-a-value propagation
  (today: refuse at the offending op and stop)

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

## Semantics selector in spec comments (parked until 2nd semantics exists)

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

Natural first consumers: Flat64 (i64), byte-granularity memory (i8/
strings), the idealized-Nat + refinement style from the bflean era.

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
- CI: GitHub Actions deliberately skipped (2026-11); `tools/check.sh`
  is the local gate: make + calibrate + leanchecker + fuzz + ub corpus.
