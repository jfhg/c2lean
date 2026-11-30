# TODO

## Phase 1 (integer UB semantics) — machine done, proof migration open

The machine and frontend are UB-aware (commit `7955303` + this):
`Instr.bin` carries LLVM's `nsw`/`nuw` flags, `binUB` is the UB oracle,
`stepOne` refuses a flagged violating binop with `StepR.err ("UB: <op>")`,
and the frontend parses `nsw`/`nuw` (i32), `ashr`, `sdiv`/`udiv`,
`srem`/`urem`.  The UB corpus now DETECTS `sovfl.c` (add), `shift32.c`
(shl) and `divzero.c` (sdiv); the manifest is flipped accordingly.
Specs were tightened where the C itself had UB: `twice` (x < 2^30),
`addtwice` (halves < 2^29), `bump` (counter < 2^31 - 1), `sum`
(elements < 2^28).

**Open: long-run proofs.**  With flags preserved, whole-run `rfl` no
longer reduces through a flagged binop, so every affected proof must step
via `Reach` and discharge `binUB … = false` at flagged ops.  Status:

- GREEN (gate-checked): `Reach`, `Twice` (`twice_cspec`, ~20 steps),
  `Globals`, `Sum`, `Sorting`, `Swap`, `DijInfra`, `DijGraph`,
  `DijkstraSpec`, `Dijkstra`, `Xtea`.
- PENDING (imported by nothing; `lake build` and the audit skip them,
  audit prints `AUDIT-PENDING`): `Addtwice`, `Qsort`, `DijMin`
  (+ `DijLoops`/`DijMain`/`DijFinal`/`DijNaive`/`DijkstraCspec`
  which import `DijMin`).  Specs affected: addtwice, sort, dijkstra.

The Xtea fix (per-loop stepping + SHALLOW `binUB` discharge, no `hubF`
unfolds) was generalized to `stepOneX`/`runX` in `Reach.lean` and fixed
`Sum` outright (3.1 s, `maxRecDepth 100000`).  `runR` now also steps via
`stepOneX` (with a `hubF` fallback for `m₀.get`-shaped operands), which
keeps `Twice`/`Globals` green.  What still fails: the straight-line
~45-step `Addtwice` chain (kernel stack overflow is the CHAIN, not the
bin side conditions) and the qsort/dijkstra loop proofs.  Qsort/DijMin
were routed through the shallow stepper (`runQ`/`runQb`/`stpQ`/`dstep`
macros added; `binUB_sub_ok` for the `j-1`/`hi-1` flagged subs) but still
fail at the same four Qsort sites (partition-loop `runQb` at the flagged
sub steps, one `refine ih` whnf, the sort-entry `runQ`) and DijMin's
`md_loop` (whnf timeout — the flagged `v+1` operand won't reduce to a
form omega can close; needs per-site goal inspection).  Notes for the
next attempt: (a) `stepOneX`'s quotation must not contain nested `·`
bullets beyond the existing depth — a deeper bullet silently changes the
macro and reintroduces the stack wall (use `<;>` combinators, not
bullets); (b) `binUB_sub_ok` is not yet wired into `stepOneX` for that
reason — wire it as `(apply binUB_sub_ok <;> simp only [...] <;> omega)`.

Root cause for the pending set: `runR` chains of ~45+ machine steps make
the kernel's defeq checks recurse deep enough to overflow lean's native
stack ("Stack overflow detected", exit 134) — independent of
`maxRecDepth`/`maxHeartbeats`/`--tstack` (all knobs were probed; 8 GiB
stacks only convert the crash into a >4M `maxRecDepth` failure: the
whnf chain is genuinely pathological, not merely big).  `twice_cspec`
(~20 steps) is the reference of what passes.  The fix is proof-level:
split each long run at PINNED intermediate configurations (explicit
`have : Reach C_mid D` steps, `C_mid` written out via `blkCfg` + a
concrete env list) so every kernel defeq stays shallow; alternatively
telescope the `Reach` predicate itself.  This is the next work item.

`examples/Makefile` carries the GREEN / PENDING lists (aggregator +
`C2LEAN_PENDING` audit marks); `tools/check.sh` is the gate and is fully
green with the pending set excluded.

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
