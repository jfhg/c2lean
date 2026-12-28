import C2Lean.SpecLib
open Spec

/-!
Spec vocabulary for `ptr.c` (the pointer-arithmetic rung), SAFETY lens.

The Safe32 monitor already refuses any access outside the declared
window; these predicates pin the WRITE footprint and the search result's
bounds on top:
`FrameOutside` says everything outside the window is untouched (the
in-place reversal never escapes `[a, a+4n)`), `SameAll` says the
read-only search writes nothing anywhere, and `RetInArray` says the
search result is null or an element of the window.
-/

namespace Ptr

/-- Everything outside the word window `[a, a + 4n)` agrees between the
    final and the initial memory. -/
def FrameOutside (w v : WordAt) (a n : Nat) : Prop :=
  ∀ p, p < a ∨ a + 4 * n ≤ p → w p = v p

/-- The final memory agrees with the initial memory everywhere. -/
def SameAll (w v : WordAt) : Prop := ∀ p, w p = v p

/-- The returned pointer of `bsearch` is either null (`0`, not found) or
    points at an element of the window: `∃ i < n, result = a + 4·i`.
    (The machine represents pointers as raw addresses, and every address
    the function can produce is `a` plus a multiple of the element size.) -/
def RetInArray (a n result : Nat) : Prop :=
  result = 0 ∨ ∃ i, i < n ∧ result = a + 4 * i

end Ptr
