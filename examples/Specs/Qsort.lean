import C2Lean.Semantics.Flat32
import C2Lean.SpecLib
/-!
# Qsort spec vocabulary (linked from qsort.c via `//@ using Specs.Qsort;`)

Array predicates over the machine's memory: sortedness, permutation, and
the signed-comparison bound.  These are CORPUS mathematics, not machine
vocabulary — they live here per the layering rule (the kernel knows about
memory and words; it knows nothing about sorting).

Lives in `namespace Spec` so spec text in `qsort.c` keeps using the bare
names (`SortedAt cur c:a c:n`) exactly as before.
-/

namespace Spec

/-- The word of array `a` at index `i`. -/
def getAt (w : WordAt) (a i : Nat) : Nat := w (a + 4 * i)

/-- The first `n` words at `a` are in nondecreasing order. -/
def SortedAt (w : WordAt) (a n : Nat) : Bool :=
  (List.range (n - 1)).all fun i => getAt w a i ≤ getAt w a (i + 1)

/-- The first `n` words at `a` in `at1` are a permutation (equal element
    counts) of those in `at0`: nothing invented, nothing lost. -/
def PermAt (w1 w0 : WordAt) (a n : Nat) : Bool :=
  let l1 := (List.range n).map (getAt w1 a)
  let l0 := (List.range n).map (getAt w0 a)
  (l1 ++ l0).all fun x => l1.count x == l0.count x

/-- The first `n` words at `a` are all `< 2^31`, i.e. non-negative as
    *signed* `i32`.  The C code compares with signed `icmp`; this is what
    makes `SortedAt`'s `Nat` order agree with the program's notion of sorted. -/
def SmallAt (w : WordAt) (a n : Nat) : Bool :=
  (List.range n).all fun i => getAt w a i < 2147483648

theorem smallAt_bound {w : WordAt} {a n : Nat} (h : SmallAt w a n)
    (i : Nat) (hi : i < n) : getAt w a i < 2147483648 := by
  unfold SmallAt at h
  have := (List.all_eq_true (p := fun j => getAt w a j < 2147483648)).mp h i
    (List.mem_range.mpr hi)
  exact of_decide_eq_true this

end Spec
