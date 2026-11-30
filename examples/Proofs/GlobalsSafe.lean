import C2Lean.Proof.SReach
import Proofs.Globals

/-!
# `globals.c` under Safe32

Globals are allocated and initialised in every Safe32 run (`projectGR`:
`counter` at 1048576, `table` at 1048580..1048595), so these specs need
no `valid` clause.  `get` indexes `table` — the bound `c:i < 4` is what
keeps `table[i]` inside its 16-byte region; past it, Safe32 accepts a
read only if it lands in ANOTHER allocated object (no provenance — see
the README's model boundaries) and refuses it otherwise.
-/

namespace C2Lean.Globals
open Ll Spec

theorem get_cspec : get_cspec_type := by
  intro c_i m₀ hpre
  have hi : c_i < 4 := by simpa using hpre
  have hF : FRAME0 = 2147483648 := FRAME0_val
  have hR : SReach projectM (blkCfg "get" getF "0" none [("0", c_i)] m₀.atStart Cont.top)
      ⟨[] ++ projectGR, [] ++ projectGR⟩
      (SFin projectM (m₀.get (1048580 + 4 * c_i))) := by
    srunF [getF, w32_add, w32_gep, w32_nat, projectGR] [hF, hi]
    exact SReach.ret_top (by
      nrmF [getF, w32_add, w32_gep, w32_nat] [hF, hi]
      rw [show 4 * c_i + 1048580 = 1048580 + 4 * c_i by omega])
  obtain ⟨n, m, hrun⟩ := hR.toRun
  exact ⟨n, _, m, hrun, by simp [getAt, table]⟩

theorem bump_cspec : bump_cspec_type := by
  intro m₀ hpre
  simp at hpre
  have hb : m₀.get 1048576 < 2147483647 := by simpa [counter] using hpre
  have hR : SReach projectM (blkCfg "bump" bumpF "0" none [] m₀.atStart Cont.top)
      ⟨[] ++ projectGR, [] ++ projectGR⟩
      (SFinQ projectM 0 (fun m => m.get 1048576 = m₀.get 1048576 + 1)) := by
    srunF [bumpF, projectGR] [hb, binUB_add_ok (show m₀.get 1048576 + 1 < 2147483648 by omega)]
    refine SReach.retv_topQ ?_
    nrmF [bumpF, evBin, w32_add] [hb]
  obtain ⟨n, m, hrun, hq⟩ := hR.toRunQ
  exact ⟨n, 0, m, hrun, by simp [counter, hq]⟩

theorem read_counter_cspec : read_counter_cspec_type := by
  intro m₀ _
  have hR : SReach projectM (blkCfg "read_counter" read_counterF "0" none [] m₀.atStart Cont.top)
      ⟨[] ++ projectGR, [] ++ projectGR⟩ (SFin projectM (m₀.get 1048576)) := by
    srunF [read_counterF, projectGR] []
    exact SReach.ret_top (by nrmF [read_counterF] [])
  obtain ⟨n, m, hrun⟩ := hR.toRun
  exact ⟨n, _, m, hrun, by simp [counter]⟩

end C2Lean.Globals
