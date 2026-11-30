import C2Lean.Programs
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

namespace C2Lean
open Ll

theorem dijkstra_flat : dijkstra_flat_type := by
  intro g d s src V m₀ hpre
  obtain ⟨_, hV1, hV, hsrc, hg, hd, hs, hG⟩ := hpre
  subst hg; subst hsrc; subst hd; subst hs
  obtain ⟨fuel, r, m, hrun, hr, hpost⟩ :=
    Dijkstra.dijkstra_correct_fixed V m₀ hV1 hV hG
  exact ⟨fuel, r, m, hrun, hpost⟩

end C2Lean
