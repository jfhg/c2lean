import Gen.Dijkstra
import Proofs.DijFinal

/-!
  The generated `dijkstra` spec — discharged from the mountain theorem.

  `dijkstra_cspec_type` was generated from the `//@` comments in
  `dijkstra.c`; its pre/post conditions are the named Props
  `Dijkstra.dij_pre` / `dij_post` (`examples/Specs/Dijkstra.lean`).
  The layout convention lives in `dij_pre` as equalities, so the
  generated call site (with symbolic pointer parameters) specializes to
  the pinned layout of `dijkstra_correct_fixed` by rewriting.
-/

set_option maxHeartbeats 400000000

namespace C2Lean.Dijkstra
open Ll

/-- The three arrays fit below the stack (`valid`, `FRAME0 = 2^31`), so
    `4·V² + 8·V ≤ 2^31`, hence `V ≤ 23169` — the only bound on `V`. -/
theorem dij_V_bound {V : Nat} (h : 4 * V * V + 4 * V + 4 * V ≤ 2147483648) : V ≤ 23169 := by
  rcases Nat.lt_or_ge V 23170 with h1 | h1
  · omega
  · have : 4 * V * 23170 ≤ 4 * V * V := Nat.mul_le_mul_left _ h1
    omega

theorem dij_V_of_valid {V : Nat}
    (h : (Spec.valid 0 (4 * V * V) && Spec.valid (4 * V * V) (4 * V) &&
          Spec.valid (4 * V * V + 4 * V) (4 * V)) = true) : V ≤ 23169 := by
  simp only [Bool.and_eq_true, Spec.valid, FRAME0_val] at h
  exact dij_V_bound (of_decide_eq_true h.2)

theorem dijkstra_flat : dijkstra_flat_type := by
  intro g d s src V m₀ hpre
  obtain ⟨hval, hV1, hsrc, hg, hd, hs, hG⟩ := hpre
  subst hg; subst hsrc; subst hd; subst hs
  have hV := dij_V_of_valid hval
  obtain ⟨fuel, r, m, hrun, hr, hpost⟩ :=
    Dijkstra.dijkstra_correct_fixed V m₀ hV1 hV hG
  exact ⟨fuel, r, m, hrun, hpost⟩

end C2Lean.Dijkstra
