import C2Lean.Semantics.Flat32
/-!
  # Kernel spec vocabulary for C-embedded specs

  Spec text written in `//@` comments is **Lean source**: it is spliced
  verbatim into generated theorem skeletons and elaborated by Lean
  itself.  There is no spec-language translator to trust — the only
  trusted surface is (a) the vocabulary here plus whatever a corpus
  links via `//@ using`, and (b) the fixed skeleton shape (which binds
  `result`, `cur`, `old`).

  This module keeps ONLY what the machine's own conventions require:
  the memory-view type used by the generated bindings, and the
  caller-region bound from the address map.  Algorithm-specific
  predicates (sortedness, permutations, sums, shortest paths, ...) live
  next to the corpus that uses them, e.g. `examples/Specs/Qsort.lean`,
  `examples/Specs/Dijkstra.lean`.
-/

namespace Spec

/-- A memory view: word at each address (bound to `Mem.get m` by the
    skeleton). -/
abbrev WordAt := Nat → Nat

/-- The word of array `a` at index `i` (machine-level addressing helper). -/
def getAt (w : WordAt) (a i : Nat) : Nat := w (a + 4 * i)

/-- Caller-provided arrays must live below the frame region (addresses
    < 1024 are never touched by `alloca`), so `n` words at `a` are
    in-bounds iff they stay below 1024. -/
def validAt (a n : Nat) : Bool := a + 4 * n ≤ 1024

/-- Safe32 (`//@ semantics Safe32;`) caller region: `n` BYTES at `a` are
    allocated and initialised by the caller.  Besides this bound (caller
    memory lies below the frames at `FRAME0`, so no frame pop can drop
    it), each `valid a n` conjunct of a Safe32 `requires` is extracted by
    the generator into the region list the run starts with — that is
    where "allocated and initialised" is enforced.  Rejected anywhere
    else (Flat32 specs, `ensures`, under `||`). -/
def valid (a n : Nat) : Bool := a + n ≤ Ll.FRAME0

end Spec
