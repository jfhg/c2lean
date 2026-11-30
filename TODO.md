# TODO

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
  `tools/check.sh` (runs `lake env leanchecker --fresh Proofs`).
- **STRICT mode**: done — `C2LEAN_STRICT=1` (Makefile default) makes a
  spec without a proof fail the audit.
- **UB/poison semantics** (`nsw`, shifts >= 32, oob gep -> Res.err):
  the acceptance corpus exists (`examples/ub/` + `tools/ub_check.py`,
  all entries currently `not-detected`); the semantics itself is the
  next phase.  `modifies` (parsed, ignored), well-formedness baked into
  generated statements.
- CI: GitHub Actions deliberately skipped (2026-11); `tools/check.sh`
  is the local gate: make + calibrate + leanchecker + fuzz + ub corpus.
