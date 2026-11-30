import C2Lean.Programs
import Proofs.Reach
set_option maxRecDepth 2000000

/-!
  Specs for `twice.c`: pure functions.  Phase 1 (poison-as-error) makes
  these the canaries: clang marks `x + x` as `add nsw`, so the machine
  REFUSES the run unless `binUB` is discharged — which forces the honest
  precondition `x < 2^30` (at `x = 2^30` the C program itself has UB,
  so the old `x < 2^31` spec was unprovable-by-semantics: a finding,
  fixed in the spec as Phase 1 prescribes).

  The runs are stepped through `Reach` (`runR`): whole-run `rfl` no
  longer reduces through a flagged `binop`, and whole-run `simp` proof
  terms are too deep for the kernel; per-step `Reach` proofs stay small.
-/

namespace C2Lean
open Ll Spec

/-- The one `add nsw` of `twice` is defined exactly when `x < 2^30`. -/
theorem twice_binUB (x : Nat) (h : x < 1073741824) :
    binUB BinOp.add true false x x = false := by
  simp [binUB, sovf32, sgn_id x (by omega)]
  omega

/-- The outer `add nsw` of `addtwice` (adding the two doubled halves). -/
theorem addtwice_binUB (a b : Nat) (ha : a < 536870912) (hb : b < 536870912) :
    binUB BinOp.add true false (w32 (↑a + ↑a)) (w32 (↑b + ↑b)) = false := by
  have wa : w32 (↑a + ↑a) = a + a := w32_add a a (by omega)
  have wb : w32 (↑b + ↑b) = b + b := w32_add b b (by omega)
  rw [wa, wb]
  simp [binUB, sovf32, sgn_id (a + a) (by omega), sgn_id (b + b) (by omega)]
  omega

theorem twice_cspec : twice_cspec_type := by
  intro c_x m₀ hpre
  simp at hpre
  have hu := twice_binUB c_x (by omega)
  let C₀ : Config := blkCfg "twice" twiceF "0" none [("0", c_x)] m₀.atStart Cont.top
  have hR : Reach projectM C₀
      (fun d => ∃ m, stepOne projectM d = StepR.fin (w32 (↑c_x + ↑c_x)) m) := by
    runR [hu, twiceF]
  obtain ⟨n, d, ⟨m, hfin⟩, hrun⟩ := hR.runM
  refine ⟨1 + n, w32 (↑c_x + ↑c_x), m, ?_, ?_⟩
  · have h1 := hrun 1
    have h2 : Ll.runM 1 projectM d = Res.val (w32 (↑c_x + ↑c_x)) m := by
      rw [runM_succ, hfin]
    exact (show runModule projectM "twice" [c_x] (1 + n) m₀ =
        Ll.runM (1 + n) projectM C₀ from rfl) |>.trans (h1.trans h2)
  · rw [w32_add _ _ (by omega)]
    rw [show (2 : Nat) * c_x = c_x + c_x from by omega]
    exact beq_self_eq_true _

theorem addtwice_cspec : addtwice_cspec_type := by
  intro c_a c_b m₀ hpre
  simp at hpre
  have h1 := twice_binUB c_a (by omega)
  have h2 := twice_binUB c_b (by omega)
  have h3 := addtwice_binUB c_a c_b (by omega) (by omega)
  let VAL := w32 (↑(w32 (↑c_a + ↑c_a)) + ↑(w32 (↑c_b + ↑c_b)))
  let C₀ : Config := blkCfg "addtwice" addtwiceF "0" none
      [("0", c_a), ("1", c_b)] m₀.atStart Cont.top
  have hR : Reach projectM C₀ (fun d => ∃ m, stepOne projectM d = StepR.fin VAL m) := by
    runR [h1, h2, h3, twiceF, addtwiceF]
  obtain ⟨n, d, ⟨m, hfin⟩, hrun⟩ := hR.runM
  refine ⟨1 + n, VAL, m, ?_, ?_⟩
  · have h1' := hrun 1
    have h2' : Ll.runM 1 projectM d = Res.val VAL m := by rw [runM_succ, hfin]
    exact (show runModule projectM "addtwice" [c_a, c_b] (1 + n) m₀ =
        Ll.runM (1 + n) projectM C₀ from rfl) |>.trans (h1'.trans h2')
  · unfold VAL
    rw [w32_add c_a c_a (by omega), w32_add c_b c_b (by omega),
        w32_add (c_a + c_a) (c_b + c_b) (by omega)]
    rw [show (2 : Nat) * c_a = c_a + c_a from by omega,
        show (2 : Nat) * c_b = c_b + c_b from by omega]
    exact beq_self_eq_true _

end C2Lean
