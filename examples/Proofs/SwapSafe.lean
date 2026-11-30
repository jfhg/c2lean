import C2Lean.Proof.SReach
import Proofs.Swap

/-!
# `swap` under Safe32 — accesses through caller pointers

`swap(int *a, int *b)` dereferences both arguments, so its loads and
stores must land in the CALLER's declared regions `(c_a, 4)`, `(c_b, 4)`,
while its own spill slots live in the frame at `FRAME0`.  The `covers`
search finds frame slots at the head of the monitor's range list and the
caller regions at its tail.  Aliasing (`c_a = c_b`) is allowed, as in C.
-/

namespace C2Lean.Qsort
open Ll

/-- The audited Safe32 spec: `valid c:a 4 && valid c:b 4`. -/
theorem swap_cspec : swap_cspec_type := by
  intro c_a c_b m₀ hpre
  simp only [Bool.and_eq_true, Spec.valid, decide_eq_true_eq] at hpre
  obtain ⟨ha, hb⟩ := hpre
  have hF : FRAME0 = 2147483648 := FRAME0_val
  have hR : SReach projectM (blkCfg "swap" swapF "0" none [("0", c_a), ("1", c_b)] m₀.atStart Cont.top)
      ⟨[(c_a, 4), (c_b, 4)] ++ projectGR, [(c_a, 4), (c_b, 4)] ++ projectGR⟩
      (SFinQ projectM 0 (fun m => m.get c_a = m₀.get c_b ∧ m.get c_b = m₀.get c_a)) := by
    srunF [swapF] [hF, ha, hb]
    refine SReach.retv_topQ ?_
    by_cases he : c_a = c_b
    · subst he
      nrmF [swapF] [hF, ha]
      exact ⟨trivial, trivial⟩
    · nrmF [swapF] [hF, ha, hb, he]
      exact ⟨trivial, trivial⟩
  obtain ⟨n, m, hrun, hq1, hq2⟩ := hR.toRunQ
  exact ⟨n, 0, m, hrun, by simp [hq1, hq2]⟩

end C2Lean.Qsort
