import First.Program
import C2Lean.Proof.SReach

/-! The proof of the user's spec, written against the c2lean library only:
    `C2Lean.Proof.SReach` steps the memory-safe machine; every bounds and
    initialisation check is discharged by `srunF`. -/

namespace First
open Ll C2Lean Spec

theorem second_cspec : second_cspec_type := by
  intro c_a m₀ hpre
  have hv : c_a + 8 ≤ 2147483648 := by
    simp only [valid, FRAME0_val] at hpre; exact of_decide_eq_true hpre
  have hF : FRAME0 = 2147483648 := FRAME0_val
  have hR : SReach projectM (blkCfg "second" secondF "0" none [("0", c_a)] m₀.atStart Cont.top)
      ⟨[(c_a, 8)] ++ projectGR, [(c_a, 8)] ++ projectGR⟩
      (SFin projectM (m₀.get (4 + c_a))) := by
    srunF [secondF, w32_gep] [hF, hv]
    exact SReach.ret_top (by nrmF [secondF, w32_gep] [hF, hv])
  obtain ⟨n, m, hrun⟩ := hR.toRun
  exact ⟨n, _, m, hrun, by simp [Nat.add_comm]⟩

end First
