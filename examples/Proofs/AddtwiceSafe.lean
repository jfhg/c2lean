import C2Lean.Proof.SReach
import Proofs.Addtwice

/-!
# `addtwice` under Safe32 — calls and frame pops

Compositional, like `Proofs/Addtwice.lean`: `twice_call_safe` covers one
call of `twice` from ANY caller frame and monitor.  The callee allocates
and initialises one slot at the caller's bump pointer `m.next`; the return
pops it again, leaving the caller's monitor as `mo.pop m.next` — every
caller range below `m.next` survives (`Ranges.covers_below`).
-/

namespace C2Lean.Twice
open Ll

theorem twice_call_safe {fn lbl d : String} {prev : Option String} {a : Operand}
    {r : List Instr} {tm : Term} {e : Env} {m : Mem} {k : Cont} {mo : Mon}
    {P : Config → Mon → Prop}
    (x : Nat) (hx : evOperand e a = x) (hlt : x < 1073741824)
    (h : SReach projectM ⟨fn, lbl, prev, r, tm, Env.set e d (x + x), Mem.set m m.next x, k⟩
      (mo.pop m.next) P) :
    SReach projectM ⟨fn, lbl, prev, Instr.call d "twice" [a] :: r, tm, e, m, k⟩ mo P := by
  refine SReach.call (g := twiceF) rfl rfl ?_
  simp only [List.map, hx, twiceF, List.zip, List.zipWith]
  srun [binUB_add_ok (show x + x < 2147483648 by omega), Mem.get_set_same]
  refine SReach.ret ?_
  simp only [ev_reg, Env.set_cons, Env.set_nil, Env.get_cons, Env.get_nil, String.reduceBEq,
    reduceIte, Bool.false_eq_true, Mem.get_set_same, evBin, w32_add x x (by omega), Mon.pop,
    roundup4_4, Ranges.below_cons_self]
  exact h

/-- The audited Safe32 spec (no caller memory: only the globals). -/
theorem addtwice_cspec : addtwice_cspec_type := by
  intro c_a c_b m₀ hpre
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpre
  obtain ⟨ha, hb⟩ := hpre
  have hF : FRAME0 = 2147483648 := FRAME0_val
  have hR : SReach projectM (blkCfg "addtwice" addtwiceF "0" none [("0", c_a), ("1", c_b)]
      m₀.atStart Cont.top) ⟨[] ++ projectGR, [] ++ projectGR⟩
      (SFin projectM ((c_a + c_a) + (c_b + c_b))) := by
    simp only [blkCfg, addtwiceF, List.lookup, String.reduceBEq]
    srun [hF, Mem.get_set_same, Mem.get_set_ne' _ _ _ _ (show FRAME0 ≠ FRAME0 + 4 by omega)]
    refine twice_call_safe c_a (by nrmF [addtwiceF] [hF]) (by omega) ?_
    srun [hF, Mem.set_next, Mem.get_set_same,
      Mem.get_set_ne' _ _ _ _ (show FRAME0 + 4 ≠ FRAME0 + 4 + 4 by omega)]
    refine twice_call_safe c_b (by nrmF [addtwiceF] [hF]) (by omega) ?_
    srun [hF, binUB_add_ok (show c_a + c_a + (c_b + c_b) < 2147483648 by omega)]
    exact SReach.ret_top (by nrmF [addtwiceF, w32_add] [hF])
  obtain ⟨n, m, hrun⟩ := hR.toRun
  refine ⟨n, _, m, hrun, ?_⟩
  rw [show (2 : Nat) * c_a + 2 * c_b = (c_a + c_a) + (c_b + c_b) from by omega]
  exact beq_self_eq_true _

end C2Lean.Twice
