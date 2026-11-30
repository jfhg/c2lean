import C2Lean.Proof.SReach
import Proofs.Sum
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-!
# `sum` under Safe32 — the first loop proof with the memory monitor

Same run, same loop lemma shape as `Proofs/Sum.lean`, stepped with
`SReach` instead of `Reach`.  The monitor is constant (the loop never
stores or allocates), so the loop invariant gains exactly two facts:
every element of the array is allocated (`hL`) and initialised (`hI`).
Each iteration's load then discharges its `covers` side goals from the
instances `hL i`, `hI i` — the bound `i < n` the functional invariant
already carries.

The statement is GENERATED (`sum.c`: `//@ semantics Safe32;` and
`//@ requires valid c:a (4 * c:n);` — caller region `(c:a, 4·c:n)`,
allocated and initialised, plus the globals).  Its Flat32 counterpart
`sum_flat_type` follows from `runSafe_val` (and is proved directly in
`Proofs/Sum.lean`).
-/

namespace C2Lean.Sum
open Ll Spec

theorem sum_iter_safe (m₀ : Mem) (mo : Mon) :
    ∀ (t : Nat), 1 ≤ t →
    ∀ {n a s i : Nat} {E : Env} {M : Mem} {k : Cont} {D : Config → Mon → Prop},
    n = i + t → n ≤ 8 → a + 28 < 4294967296 → M = m₀.atStart →
    s = SumAt (fun p => m₀.get p) a i →
    (∀ j, j < n → m₀.get (a + 4 * j) < 268435456) →
    (∀ j, j < n → mo.live.covers (4 * j + a) accessBytes = true) →
    (∀ j, j < n → mo.init.covers (4 * j + a) accessBytes = true) →
    Env.get E "0" = a → Env.get E "1" = n → Env.get E "5" = n →
    Env.get E "12" = i → Env.get E "11" = s →
    (∀ (E' : Env) (M' : Mem), Env.get E' "15" = SumAt (fun p => m₀.get p) a n →
      SReach projectM ⟨"sum", "14", some "6", [], Term.ret (Operand.reg "15"), E', M', k⟩ mo D) →
    SReach projectM (blkCfg "sum" sumF "6" (some "6") E M k) mo D := by
  intro t
  induction t with
  | zero => intro ht; omega
  | succ t ih =>
    intro ht n a s i E M k D hn hn8 ha hM hs hsmall hL hI hE0 hE1 hE5 hE12 hE11 hk
    have hlt : i < n := by omega
    have hLi := hL i hlt
    have hIi := hI i hlt
    have hsi : i ≤ 7 := by omega
    have hw : m₀.get (a + 4 * i) < 268435456 := hsmall i hlt
    have hw' : m₀.get (4 * i + a) < 268435456 := by
      rw [show (4 * i + a) = (a + 4 * i) from Nat.add_comm _ _]; exact hw
    have hsb : 268435455 * i ≤ 1879048185 :=
      Nat.mul_le_mul (Nat.le_refl _) (by omega)
    have hsbound : s ≤ 1879048185 := by
      have := sumAt_le (fun p => m₀.get p) a i (fun j hj => hsmall j (by omega))
      omega
    have hUBadd : binUB BinOp.add true false s (m₀.get (4 * i + a)) = false := by
      have h2 : s < 2147483648 := by omega
      have h3 : m₀.get (4 * i + a) < 2147483648 := by omega
      simp [binUB, sovf32, sgn_id s (by omega), sgn_id (m₀.get (4 * i + a)) (by omega)]
      omega
    by_cases hex : i + 1 = n
    · srunF [sumF, evPhi, w32_add, Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul, Nat.zero_add, beq_iff_eq]
        [hE0, hE1, hE5, hE12, hE11, hM, hw', hsbound, hsb, ha, hUBadd, hLi, hIi]
      sbrtF [sumF, evPhi, w32_add, Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul, Nat.zero_add, beq_iff_eq] [hex]
      srunF [sumF, evPhi, w32_add, Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul, Nat.zero_add, beq_iff_eq]
        [hE0, hE1, hE5, hE12, hE11, hM, hw', hsbound, hsb, ha, hUBadd]
      refine hk _ _ ?_
      nrmF [sumF, evPhi, w32_add, Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul, Nat.zero_add, beq_iff_eq]
        [hE0, hE1, hE5, hE12, hE11, hM, hw', hsbound, hsb, ha, hUBadd]
      rw [← hex, sumAt_succ, ← hs]
      simp only [getAt]
      rw [show m₀.get (4 * i + a) = m₀.get (a + 4 * i) from
        congrArg (m₀.get ·) (by omega), Nat.add_comm _ _]
    · srunF [sumF, evPhi, w32_add, Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul, Nat.zero_add, beq_iff_eq]
        [hE0, hE1, hE5, hE12, hE11, hM, hw', hsbound, hsb, ha, hUBadd, hLi, hIi]
      sbrnF [sumF, evPhi, w32_add, Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul, Nat.zero_add, beq_iff_eq] [hex]
      refine ih (by omega) (show n = (i + 1) + t from by omega) hn8 ha (by rfl)
        (show m₀.get (4 * i + a) + s = SumAt (fun p => m₀.get p) a (i + 1) from by
          rw [sumAt_succ, ← hs]
          simp only [getAt]
          rw [show m₀.get (4 * i + a) = m₀.get (a + 4 * i) from
            congrArg (m₀.get ·) (by omega), Nat.add_comm _ _]) hsmall hL hI
        (by nrmF [sumF, evPhi, w32_add, Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul, Nat.zero_add, beq_iff_eq]
              [hE0, hE1, hE5, hE12, hE11, hM, hw', hsbound, hsb, ha, hUBadd])
        (by nrmF [sumF, evPhi, w32_add, Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul, Nat.zero_add, beq_iff_eq]
              [hE0, hE1, hE5, hE12, hE11, hM, hw', hsbound, hsb, ha, hUBadd])
        (by nrmF [sumF, evPhi, w32_add, Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul, Nat.zero_add, beq_iff_eq]
              [hE0, hE1, hE5, hE12, hE11, hM, hw', hsbound, hsb, ha, hUBadd])
        (by nrmF [sumF, evPhi, w32_add, Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul, Nat.zero_add, beq_iff_eq]
              [hE0, hE1, hE5, hE12, hE11, hM, hw', hsbound, hsb, ha, hUBadd])
        (by nrmF [sumF, evPhi, w32_add, Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul, Nat.zero_add, beq_iff_eq]
              [hE0, hE1, hE5, hE12, hE11, hM, hw', hsbound, hsb, ha, hUBadd])
        hk

/-- The audited Safe32 spec: caller region `(c_a, 4·c_n)` declared `valid`. -/
theorem sum_cspec : sum_cspec_type := by
  intro c_a c_n m₀ hpre
  have hall : (valid c_a (4 * c_n) && c_n ≤ 8 &&
               SmallSum (fun p => Mem.get m₀ p) c_a c_n) = true := by
    simpa using hpre
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
  obtain ⟨⟨hval, hn⟩, hsmallb⟩ := hall
  -- the array is a declared region below the frames (`valid`)
  have harr : c_a + 4 * c_n ≤ 2147483648 := by
    simp only [valid, FRAME0_val] at hval; exact of_decide_eq_true hval
  have ha : c_a + 28 < 4294967296 := by omega
  have hsmall : ∀ j, j < c_n → m₀.get (c_a + 4 * j) < 268435456 := by
    rw [SmallSum, List.all_eq_true] at hsmallb
    intro j hj
    exact of_decide_eq_true (hsmallb j (List.mem_range.mpr hj))
  -- the monitor: the one declared region, allocated and initialised
  let mo : Mon := ⟨[(c_a, 4 * c_n)] ++ projectGR, [(c_a, 4 * c_n)] ++ projectGR⟩
  have hL : ∀ j, j < c_n → mo.live.covers (4 * j + c_a) accessBytes = true :=
    fun j hj => Ranges.covers_of_mem (List.mem_append_left _ (List.mem_singleton_self _))
      (by omega) (by simp only [accessBytes]; omega)
  have hI : ∀ j, j < c_n → mo.init.covers (4 * j + c_a) accessBytes = true := hL
  have hR : SReach projectM
      (blkCfg "sum" sumF "2" none [("0", c_a), ("1", c_n)] m₀.atStart Cont.top) mo
      (SFin projectM (SumAt (fun p => m₀.get p) c_a c_n)) := by
    by_cases hn0 : c_n = 0
    · have hn0' : ¬ (0 : Nat) < c_n := by omega
      srunF [sumF, evPhi, w32_add, Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul, Nat.zero_add, beq_iff_eq] [hn, hn0, hn0']
      sbrnF [sumF, evPhi, w32_add, Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul, Nat.zero_add, beq_iff_eq] [hn0, hn0']
      srunF [sumF, evPhi, w32_add, Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul, Nat.zero_add, beq_iff_eq] [hn, hn0, hn0']
      exact SReach.ret_top (by
        nrmF [sumF, evPhi]
        simp [SumAt])
    · have hn0' : 0 < c_n := by omega
      have h0 : m₀.get c_a < 268435456 := by simpa using hsmall 0 hn0'
      have hL0 : mo.live.covers c_a accessBytes = true := by simpa using hL 0 hn0'
      have hI0 : mo.init.covers c_a accessBytes = true := hL0
      srunF [sumF, evPhi, w32_add, Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul, Nat.zero_add, beq_iff_eq] [hn, hn0']
      sbrtF [sumF, evPhi, w32_add, Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul, Nat.zero_add, beq_iff_eq] [hn0']
      srunF [sumF, evPhi, w32_add, Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul, Nat.zero_add, beq_iff_eq] [hn]
      refine SReach.jump rfl ?_
      srunF [sumF, evPhi, w32_add, Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul, Nat.zero_add, beq_iff_eq] [hn, hn0', hsmall, ha, h0, hL0, hI0]
      by_cases hn1 : c_n = 1
      · sbrtF [sumF, evPhi, w32_add, Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul, Nat.zero_add, beq_iff_eq] [hn1]
        srunF [sumF, evPhi, w32_add, Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul, Nat.zero_add, beq_iff_eq] [hn, hn0', hsmall, ha, h0]
        exact SReach.ret_top (by
          nrmF [sumF, evPhi, w32_add, Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul, Nat.zero_add, beq_iff_eq] [hn, hn0', hsmall, ha, h0]
          rw [hn1]
          simp [SumAt, getAt, List.range, List.range.loop])
      · sbrnF [sumF, evPhi, w32_add, Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul, Nat.zero_add, beq_iff_eq] [hn1]
        refine sum_iter_safe m₀ mo (c_n - 1) (by omega)
          (show c_n = 1 + (c_n - 1) from by omega) hn ha (by rfl)
          (show m₀.get c_a = SumAt (fun p => m₀.get p) c_a 1 from by
            simp [SumAt, getAt, List.range, List.range.loop]) hsmall hL hI
          (by nrmF [sumF, evPhi, w32_add, Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul, Nat.zero_add, beq_iff_eq]
                [hn, hn0', hsmall, ha, h0])
          (by nrmF [sumF, evPhi, w32_add, Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul, Nat.zero_add, beq_iff_eq]
                [hn, hn0', hsmall, ha, h0])
          (by nrmF [sumF, evPhi, w32_add, Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul, Nat.zero_add, beq_iff_eq]
                [hn, hn0', hsmall, ha, h0])
          (by nrmF [sumF, evPhi, w32_add, Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul, Nat.zero_add, beq_iff_eq]
                [hn, hn0', hsmall, ha, h0])
          (by nrmF [sumF, evPhi, w32_add, Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul, Nat.zero_add, beq_iff_eq]
                [hn, hn0', hsmall, ha, h0])
          (fun E' M' hE' => SReach.ret_top (by simpa [evOperand] using hE'))
  obtain ⟨n, m, hrun⟩ := hR.toRun
  exact ⟨n, _, m, hrun, by simp⟩

end C2Lean.Sum
