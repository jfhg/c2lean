import C2Lean.Semantics.Flat32
import C2Lean.SpecLib
/-!
# Sum spec vocabulary (linked from sum.c via `//@ using Specs.Sum;`)

The array sum and the overflow guard that makes it honest in a `w32`
machine: with `n ≤ 8` words each `< 2^29`, no partial sum wraps, so the
model's modular arithmetic agrees with ordinary `Nat` arithmetic.

Lives in `namespace Spec` so spec text uses bare names (`SumAt old c:a c:n`).
-/

namespace Spec
open Ll

/-- `w a i` is the `i`-th word of the array at base address `a`. -/
def SumAt (w : WordAt) (a n : Nat) : Nat :=
  ((List.range n).map (getAt w a)).sum

/-- Every word of the array is `< 2^29`; with `n ≤ 8` the sum cannot wrap. -/
def SmallSum (w : WordAt) (a n : Nat) : Bool :=
  (List.range n).all fun i => getAt w a i < 536870912

end Spec
