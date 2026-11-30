import C2Lean.Programs
import Proofs.Reach
set_option maxRecDepth 200000

/-!
  Specs for `globals.c`.  Globals are ordinary memory (linker-laid-out
  cells in `projectG`), and the specs quantify over *every* initial
  memory `m₀` — global reads are then direct `m₀.get` terms, the runs
  reduce by `rfl`, and the proofs are read/write rewrites.

  Note the `bump` precondition `old counter < 2147483647`: `counter++`
  compiles to `add nsw`, so Phase 1 refuses the run at `counter =
  2^31 - 1` — exactly where C itself has UB.  (The old bound `2^32 - 1`
  only kept the *wrapping model* honest; the C contract is stricter.)
-/

namespace C2Lean
open Ll Spec

theorem get_cspec : get_cspec_type := by
  intro c_i m₀ hpre
  simp at hpre                      -- decide(...) = true  ==>  c_i < 4
  refine ⟨100, _, _, rfl, ?_⟩
  have hz : w32 (c_i : Int) = c_i := by
    rw [w32_eq _ (by omega) (by omega)]; omega
  have hw : w32 ((4 : Int) * c_i + 1048580) = 4 * c_i + 1048580 := by
    rw [w32_eq _ (by omega) (by omega)]; omega
  -- the frame slot cannot alias the table: frames live at FRAME0 = 2^31
  have hF : FRAME0 = 2147483648 := FRAME0_val
  have hne : ¬(4 * c_i + 1048580 = FRAME0) := by omega
  simp [getF, Env.set, List.zip, evOperand, roundup4, getAt, table, evBin,
        hz, hw, hne, Mem.get_set_same, Mem.get_set_other,
        Mem.get_of_next_update]
  rw [show (4 : Nat) * c_i + 1048580 = 1048580 + 4 * c_i by omega]

theorem bump_cspec : bump_cspec_type := by
  intro m₀ hpre
  simp at hpre
  have hb : m₀.get 1048576 < 2147483647 := by
    simpa [counter] using hpre   -- omega needs the literal address
  -- `counter` lives at 1048576; hpre now bounds it below 2^31 - 1, so
  -- the `add nsw` is defined:
  have hUB : binUB BinOp.add true false (m₀.get 1048576) 1 = false := by
    simp [binUB, sovf32, sgn_id (m₀.get 1048576) (by omega),
          (show (sgn 1 : Int) = 1 from rfl)]
    omega
  let M := (m₀.atStart).set 1048576 (w32 (↑(m₀.get 1048576) + 1))
  have hR : Reach projectM (blkCfg "bump" bumpF "0" none [] m₀.atStart Cont.top)
      (fun d => stepOne projectM d = StepR.fin 0 M) := by
    runR [hUB, bumpF]
  obtain ⟨n, d, hfin, hrun⟩ := hR.runM
  refine ⟨1 + n, 0, M, ?_, ?_⟩
  · have h1 := hrun 1
    have h2 : Ll.runM 1 projectM d = Res.val 0 M := by rw [runM_succ, hfin]
    exact (show runModule projectM "bump" [] (1 + n) m₀ =
        Ll.runM (1 + n) projectM (blkCfg "bump" bumpF "0" none [] m₀.atStart Cont.top)
        from rfl) |>.trans (h1.trans h2)
  · -- cur counter == old counter + 1
    have hw : w32 ((m₀.get 1048576 : Int) + 1) = m₀.get 1048576 + 1 :=
      w32_add (m₀.get 1048576) 1 (by omega)
    show (Mem.get (m₀.atStart.set 1048576 (w32 (↑(m₀.get 1048576) + 1))) 1048576
          == Mem.get m₀ 1048576 + 1) = true
    rw [Mem.get_set_same, hw]
    exact beq_self_eq_true _

theorem read_counter_cspec : read_counter_cspec_type := by
  intro m₀ _
  refine ⟨100, _, _, rfl, ?_⟩
  simp [read_counterF, Env.set, List.zip, evOperand, counter]

end C2Lean
