import Gen.Twice
import C2Lean.Proof.Reach

/-!
  Spec for `addtwice` in `twice.c` (Phase 1: three flagged `add nsw`).

  The old whole-run `runR` chain (~25 machine steps through two calls)
  drove the kernel's defeq checks into a native stack overflow.  The
  proof is now COMPOSITIONAL: `twice_call` summarizes one call of
  `twice` — callee frame, its flagged add, and the return — for an
  arbitrary caller frame (env, memory, continuation), so the caller's
  run is a handful of flat steps around two applications of it.  Every
  step uses the pattern-variable `stepOne_*` lemmas, so no configuration
  term ever nests and each kernel check stays shallow.
-/

namespace C2Lean.Twice
open Ll Spec

theorem ev_reg (e : Env) (n : String) : evOperand e (Operand.reg n) = Env.get e n := rfl

/-- One call `d = twice(a)` from ANY caller frame: with `a` evaluating to
    `x < 2^30` (so the callee's `add nsw` is defined), the machine returns
    to the caller with `d := x + x`; the callee's only footprint is its
    spilled argument at the caller's bump pointer. -/
theorem twice_call {fn lbl d : String} {prev : Option String} {a : Operand}
    {r : List Instr} {tm : Term} {e : Env} {m : Mem} {k : Cont} {P : Config → Prop}
    (x : Nat) (hx : evOperand e a = x) (hlt : x < 1073741824)
    (h : Reach projectM ⟨fn, lbl, prev, r, tm, Env.set e d (x + x), Mem.set m m.next x, k⟩ P) :
    Reach projectM ⟨fn, lbl, prev, Instr.call d "twice" [a] :: r, tm, e, m, k⟩ P := by
  refine Reach.step _ _ _ (stepOne_call (g := twiceF) rfl rfl) ?_
  simp only [List.map, hx, twiceF, List.zip, List.zipWith]
  refine Reach.step _ _ _ stepOne_alloca ?_
  refine Reach.step _ _ _ stepOne_store ?_
  refine Reach.step _ _ _ stepOne_load ?_
  refine Reach.step _ _ _ stepOne_load ?_
  simp only [ev_reg, Env.set_cons, Env.set_nil, Env.get_cons, Env.get_nil, String.reduceBEq,
    reduceIte, Bool.false_eq_true, Mem.get_set_same]
  refine Reach.step _ _ _ (stepOne_bin ?_) ?_
  · simp only [ev_reg, Env.get_cons, String.reduceBEq, reduceIte, Bool.false_eq_true]
    exact binUB_add_ok (by omega)
  refine Reach.step _ _ _ stepOne_ret_retTo ?_
  simp only [ev_reg, Env.get_cons, String.reduceBEq, reduceIte, Bool.false_eq_true, evBin,
    w32_add x x (by omega)]
  exact h

theorem addtwice_flat : addtwice_flat_type := by
  intro c_a c_b m₀ hpre
  simp at hpre
  have hF : FRAME0 = 2147483648 := FRAME0_val
  let VAL := (c_a + c_a) + (c_b + c_b)
  let C₀ : Config := blkCfg "addtwice" addtwiceF "0" none
      [("0", c_a), ("1", c_b)] m₀.atStart Cont.top
  have hR : Reach projectM C₀ (fun d => ∃ m, stepOne projectM d = StepR.fin VAL m) := by
    simp only [C₀, blkCfg, addtwiceF, List.lookup, String.reduceBEq]
    -- prologue: two slots, spill both arguments, reload `a`
    refine Reach.step _ _ _ stepOne_alloca ?_
    refine Reach.step _ _ _ stepOne_alloca ?_
    refine Reach.step _ _ _ stepOne_store ?_
    refine Reach.step _ _ _ stepOne_store ?_
    refine Reach.step _ _ _ stepOne_load ?_
    simp only [ev_reg, Env.set_cons, Env.set_nil, Env.get_cons, Env.get_nil, String.reduceBEq,
      reduceIte, Bool.false_eq_true, Mem.next_atStart, roundup4_4]
    -- %6 = twice(a)
    refine twice_call c_a (by simp only [ev_reg, Env.get_cons, String.reduceBEq, reduceIte,
      Bool.false_eq_true, Mem.get_set_same,
      Mem.get_set_ne' _ _ _ _ (show FRAME0 ≠ FRAME0 + 4 by omega)]) (by omega) ?_
    -- reload `b` (the callee's spill at FRAME0 + 8 does not alias it); %8 = twice(b)
    refine Reach.step _ _ _ stepOne_load ?_
    simp only [ev_reg, Env.set_cons, Env.set_nil, Env.get_cons, Env.get_nil, String.reduceBEq,
      reduceIte, Bool.false_eq_true, Mem.set_next,
      Mem.get_set_ne' _ _ _ _ (show FRAME0 + 4 ≠ FRAME0 + 4 + 4 by omega), Mem.get_set_same]
    refine twice_call c_b (by simp only [ev_reg, Env.get_cons, String.reduceBEq, reduceIte,
      Bool.false_eq_true]) (by omega) ?_
    -- %9 = add nsw %6, %8 ; ret %9
    refine Reach.step _ _ _ (stepOne_bin ?_) ?_
    · simp only [ev_reg, Env.set_cons, Env.set_nil, Env.get_cons, String.reduceBEq, reduceIte,
        Bool.false_eq_true]
      exact binUB_add_ok (by omega)
    apply Reach.done
    apply Exists.intro
    rw [stepOne_ret_top]
    simp only [ev_reg, Env.set_cons, Env.set_nil, Env.get_cons, String.reduceBEq, reduceIte,
      Bool.false_eq_true, evBin, VAL, w32_add (c_a + c_a) (c_b + c_b) (by omega)]
    rfl
  obtain ⟨n, d, ⟨m, hfin⟩, hrun⟩ := hR.runM
  refine ⟨1 + n, VAL, m, ?_, ?_⟩
  · have h1' := hrun 1
    have h2' : Ll.runM 1 projectM d = Res.val VAL m := by rw [runM_succ, hfin]
    exact (show runModule projectM "addtwice" [c_a, c_b] (1 + n) m₀ =
        Ll.runM (1 + n) projectM C₀ from rfl) |>.trans (h1'.trans h2')
  · show ((c_a + c_a) + (c_b + c_b) == 2 * c_a + 2 * c_b) = true
    rw [show (2 : Nat) * c_a + 2 * c_b = (c_a + c_a) + (c_b + c_b) from by omega]
    exact beq_self_eq_true _

end C2Lean.Twice
