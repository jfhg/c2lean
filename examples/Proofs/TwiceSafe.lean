import C2Lean.Semantics.Safe32
import Proofs.Twice

/-!
  Phase 2 prototype: `twice` under Safe32, by DECOMPOSITION.

  `twice_saferun` is the memory-safety obligation (the monitor never fires
  along the Flat32 run, for any fuel); `twice_safe` combines it with the
  unchanged Flat32 proof `twice_cspec` via `runSafe_of_flat`.  Not a
  generated spec yet (the generator has no `//@ semantics` selector) —
  this file pins the Safe32 API so the gate catches regressions in it.
-/
namespace C2Lean
open Ll

/-- The memory-safety obligation for `twice`, for ANY fuel. -/
theorem twice_saferun (x : Nat) (m₀ : Mem) (hx : x < 1073741824) :
    ∀ f, SafeRun projectM f ⟨"twice", "0", none,
      [Instr.alloca "2" 4, Instr.store (Operand.reg "0") (Operand.reg "2"),
       Instr.load "3" (Operand.reg "2"), Instr.load "4" (Operand.reg "2"),
       Instr.bin BinOp.add true false "5" (Operand.reg "3") (Operand.reg "4")],
      Term.ret (Operand.reg "5"), [("0", x)], m₀.atStart, Cont.top⟩ ⟨[], []⟩ := by
  have hu := twice_binUB x hx
  have cov : Ranges.covers [(FRAME0, 4)] FRAME0 4 = true :=
    Ranges.covers_of_mem (List.mem_singleton_self _) (Nat.le_refl _) (Nat.le_refl _)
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

/-- `twice` under Safe32: existing Flat32 proof + the obligation above. -/
theorem twice_safe (x : Nat) (m₀ : Mem) (hx : x < 1073741824) :
    ∃ fuel r m, runModuleSafe projectM "twice" [x] [] fuel m₀ = Res.val r m ∧ r = 2 * x := by
  obtain ⟨fuel, r, m, hrun, hpost⟩ := twice_cspec x m₀ (by simpa using hx)
  refine ⟨fuel, r, m, ?_, by simpa using hpost⟩
  exact runSafe_of_flat hrun (twice_saferun x m₀ hx fuel)

end C2Lean
