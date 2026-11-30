import C2Lean.Proof.SReach
import Proofs.Twice

/-!
  `twice` under Safe32 (the generated `twice_cspec_type`), proved two ways:
  * `twice_cspec` — a SINGLE WALK with `SReach` + `srun`: the style new
    Safe32 proofs use (see `C2Lean/Proof/SReach.lean`, `Proofs/SumSafe.lean`);
  * `twice_cspec_decomp` — by DECOMPOSITION: the unchanged Flat32 proof
    `twice_flat` plus a separate safety obligation `twice_saferun`, joined
    by `runSafe_of_flat`.  Kept as a regression test of that route.
-/

namespace C2Lean.Twice
open Ll

/-- The memory-safety obligation for `twice`, for ANY fuel and ANY
    starting monitor (the callee's slot is its own). -/
theorem twice_saferun (x : Nat) (m₀ : Mem) (mo : Mon) (hx : x < 1073741824) :
    ∀ f, SafeRun projectM f ⟨"twice", "0", none,
      [Instr.alloca "2" 4, Instr.store (Operand.reg "0") (Operand.reg "2"),
       Instr.load "3" (Operand.reg "2"), Instr.load "4" (Operand.reg "2"),
       Instr.bin BinOp.add true false "5" (Operand.reg "3") (Operand.reg "4")],
      Term.ret (Operand.reg "5"), [("0", x)], m₀.atStart, Cont.top⟩ mo := by
  have hu := twice_binUB x hx
  have cov : ∀ L : Ranges, Ranges.covers ((FRAME0, 4) :: L) FRAME0 4 = true :=
    fun _ => Ranges.covers_head (Nat.le_refl _) (Nat.le_refl _)
  intro f
  rcases f with _ | _ | _ | _ | _ | _ | f
  all_goals first | exact SafeRun.zero | skip
  all_goals
    refine SafeRun.step Mon.check_alloca stepOne_alloca ?_
    first | exact SafeRun.zero | skip
  all_goals
    refine SafeRun.step (by simp only [Mon.check, Mon.next, evOperand, Env.set, Env.get,
      Mem.next_atStart, roundup4_4, accessBytes, cov, String.reduceBEq, reduceIte, Bool.not_true,
      Bool.false_eq_true]) stepOne_store ?_
    first | exact SafeRun.zero | skip
  all_goals
    refine SafeRun.step (by simp only [Mon.check, Mon.next, evOperand, Env.set, Env.get,
      Mem.next_atStart, roundup4_4, accessBytes, cov, String.reduceBEq, reduceIte, Bool.not_true,
      Bool.false_eq_true]) stepOne_load ?_
    first | exact SafeRun.zero | skip
  all_goals
    refine SafeRun.step (by simp only [Mon.check, Mon.next, evOperand, Env.set, Env.get,
      Mem.next_atStart, roundup4_4, accessBytes, cov, String.reduceBEq, reduceIte, Bool.not_true,
      Bool.false_eq_true]) stepOne_load ?_
    first | exact SafeRun.zero | skip
  all_goals
    refine SafeRun.step Mon.check_bin (stepOne_bin (by
      simp only [evOperand, Env.set, Env.get, String.reduceBEq, reduceIte, Bool.false_eq_true,
        Mem.next_atStart, Mem.get_set_same]; exact hu)) ?_
    first | exact SafeRun.zero | skip
  all_goals exact SafeRun.fin Mon.check_term stepOne_ret_top

/-- By decomposition: Flat32 proof + safety obligation. -/
theorem twice_cspec_decomp : twice_cspec_type := by
  intro x m₀ hpre
  have hx : x < 1073741824 := by simpa using hpre
  obtain ⟨fuel, r, m, hrun, hpost⟩ := twice_flat x m₀ hpre
  exact ⟨fuel, r, m, runSafe_of_flat hrun (twice_saferun x m₀ _ hx fuel), hpost⟩

/-- The audited proof: a single walk. -/
theorem twice_cspec : twice_cspec_type := by
  intro x m₀ hpre
  have hx : x < 1073741824 := by simpa using hpre
  have hu := twice_binUB x hx
  have hR : SReach projectM ⟨"twice", "0", none,
      [Instr.alloca "2" 4, Instr.store (Operand.reg "0") (Operand.reg "2"),
       Instr.load "3" (Operand.reg "2"), Instr.load "4" (Operand.reg "2"),
       Instr.bin BinOp.add true false "5" (Operand.reg "3") (Operand.reg "4")],
      Term.ret (Operand.reg "5"), [("0", x)], m₀.atStart, Cont.top⟩ ⟨[] ++ projectGR, [] ++ projectGR⟩
      (SFin projectM (x + x)) := by
    srun [hu, Mem.get_set_same]
    exact SReach.ret_top (by
      simp only [evOperand, Env.get_set', Env.get_cons, String.reduceEq, ite_true, ite_false, evBin,
        Mem.get_set_same, Mem.next_atStart, roundup4_4]
      simp only [Env.get, String.reduceBEq, reduceIte]
      exact w32_add x x (by omega))
  obtain ⟨n, m, h⟩ := hR.toRun
  exact ⟨n, x + x, m, h, by simp; omega⟩

end C2Lean.Twice
