import Gen.Sum
import C2Lean.Proof.Reach
import Specs.Sum
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-!
# `sum_cspec` — the `-O1` showcase: loop state lives in registers

`sum.c` is compiled with `//@ optimize O1`: mem2reg eliminates every
`alloca`, so the loop counter `i` and accumulator `s` live in *registers*
(threaded through the header `phi`), and the array is read-only memory.

The loop invariant is therefore two register facts —

    i < n  ∧  s = SumAt m₀ a i

— no slot conjuncts, no frame conjuncts, no memory-modification facts:
the loop never writes memory, so `M` stays `m₀.atStart` and every load
reduces to `m₀.get` directly.  Compare with the `-O0` shape (qsort),
where every invariant must restate slot contents and frame disjointness.
-/

namespace C2Lean.Sum
open Ll Spec Sum

theorem sumAt_succ (w : WordAt) (a i : Nat) :
    SumAt w a (i + 1) = SumAt w a i + getAt w a i := by
  unfold SumAt
  rw [List.range_succ, List.map_append, List.sum_append]
  simp

/-- With `n ≤ 8` words each `< 2^28`, no partial sum reaches `2^31`. -/
theorem sumAt_le (w : WordAt) (a i : Nat)
    (h : ∀ j, j < i → getAt w a j < 268435456) :
    SumAt w a i ≤ 268435455 * i := by
  induction i with
  | zero => simp [SumAt]
  | succ k ih =>
    rw [sumAt_succ]
    have hk := h k (by omega)
    have hi := ih (fun j hj => h j (by omega))
    have hmul : (268435455 : Nat) * (k + 1) = 268435455 * k + 268435455 := by
      rw [Nat.mul_add, Nat.mul_one]
    rw [hmul]; omega

/-- **Loop lemma.**  At the header of `sum`, arriving from the latch
    block `"6"`, the counter and accumulator sit in registers `12`/`11`.
    Induction on the remaining trip count `t = n - i` (must be `≥ 1`). -/
theorem sum_iter (m₀ : Mem) :
    ∀ (t : Nat), 1 ≤ t →
    ∀ {n a s i : Nat} {E : Env} {M : Mem} {k : Cont} {D : Config → Prop},
    n = i + t → n ≤ 8 → a + 28 < 4294967296 → M = m₀.atStart →
    s = SumAt (fun p => m₀.get p) a i →
    (∀ j, j < n → m₀.get (a + 4 * j) < 268435456) →
    Env.get E "0" = a → Env.get E "1" = n → Env.get E "5" = n →
    Env.get E "12" = i → Env.get E "11" = s →
    (∀ (E' : Env) (M' : Mem), Env.get E' "15" = SumAt (fun p => m₀.get p) a n →
      Reach projectM ⟨"sum", "14", some "6", [], Term.ret (Operand.reg "15"), E', M', k⟩ D) →
    Reach projectM (blkCfg "sum" sumF "6" (some "6") E M k) D := by
  intro t
  induction t with
  | zero => intro ht; omega
  | succ t ih =>
    intro ht n a s i E M k D hn hn8 ha hM hs hsmall hE0 hE1 hE5 hE12 hE11 hk
    have hlt : i < n := by omega
    have hsi : i ≤ 7 := by omega
    have hw : m₀.get (a + 4 * i) < 268435456 := hsmall i hlt
    have hw' : m₀.get (4 * i + a) < 268435456 := by
      rw [show (4 * i + a) = (a + 4 * i) from Nat.add_comm _ _]; exact hw
    have hsb : 268435455 * i ≤ 1879048185 :=
      Nat.mul_le_mul (Nat.le_refl _) (by omega)
    have hsbound : s ≤ 1879048185 := by
      have := sumAt_le (fun p => m₀.get p) a i (fun j hj => hsmall j (by omega))
      omega
    -- the loop's `s += a[i]` compiles to `add nsw`; it is defined because
    -- the partial sum and the new element stay below `2^31`
    have hUBadd : binUB BinOp.add true false s (m₀.get (4 * i + a)) = false := by
      have h2 : s < 2147483648 := by omega
      have h3 : m₀.get (4 * i + a) < 2147483648 := by omega
      simp [binUB, sovf32, sgn_id s (by omega), sgn_id (m₀.get (4 * i + a)) (by omega)]
      omega
    by_cases hex : i + 1 = n
    · -- exit: the header's `icmp (i+1 == n)` is true; branch to "14"
      runX [sumF, evPhi, w32_add, Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul, Nat.zero_add, beq_iff_eq]
        [hE0, hE1, hE5, hE12, hE11, hM, hw', hsbound, hsb, ha, hUBadd]
      brtF [sumF, evPhi, w32_add, Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul, Nat.zero_add, beq_iff_eq] [hex]
      runX [sumF, evPhi, w32_add, Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul, Nat.zero_add, beq_iff_eq]
        [hE0, hE1, hE5, hE12, hE11, hM, hw', hsbound, hsb, ha, hUBadd]
      refine hk _ _ ?_
      nrmF [sumF, evPhi, w32_add, Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul, Nat.zero_add, beq_iff_eq]
        [hE0, hE1, hE5, hE12, hE11, hM, hw', hsbound, hsb, ha, hUBadd]
      rw [← hex, sumAt_succ, ← hs]
      simp only [getAt]
      rw [show m₀.get (4 * i + a) = m₀.get (a + 4 * i) from
        congrArg (m₀.get ·) (by omega), Nat.add_comm _ _]
    · -- body: `i+1 ≠ n` with `i+1 ≤ n` means `i+1 < n`; recurse with t
      runX [sumF, evPhi, w32_add, Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul, Nat.zero_add, beq_iff_eq]
        [hE0, hE1, hE5, hE12, hE11, hM, hw', hsbound, hsb, ha, hUBadd]
      brnF [sumF, evPhi, w32_add, Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul, Nat.zero_add, beq_iff_eq] [hex]
      refine ih (by omega) (show n = (i + 1) + t from by omega) hn8 ha (by rfl)
        (show m₀.get (4 * i + a) + s = SumAt (fun p => m₀.get p) a (i + 1) from by
          rw [sumAt_succ, ← hs]
          simp only [getAt]
          rw [show m₀.get (4 * i + a) = m₀.get (a + 4 * i) from
            congrArg (m₀.get ·) (by omega), Nat.add_comm _ _]) hsmall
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

theorem sum_flat : sum_flat_type := by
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
  let P : Config → Prop := fun d =>
    ∃ (v : Nat) (m : Mem), stepOne projectM d = StepR.fin v m ∧
      v = SumAt (fun p => m₀.get p) c_a c_n
  have hR : Reach projectM
      (blkCfg "sum" sumF "2" none [("0", c_a), ("1", c_n)] m₀.atStart Cont.top) P := by
    by_cases hn0 : c_n = 0
    · -- n = 0: entry branch goes straight to "14" returning 0
      have hn0' : ¬ (0 : Nat) < c_n := by omega
      runX [sumF, evPhi, w32_add, Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul, Nat.zero_add, beq_iff_eq] [hn, hn0, hn0']
      brnF [sumF, evPhi, w32_add, Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul, Nat.zero_add, beq_iff_eq] [hn0, hn0']
      runX [sumF, evPhi, w32_add, Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul, Nat.zero_add, beq_iff_eq] [hn, hn0, hn0']
      apply Reach.done
      exact ⟨0, _, rfl, by simp [SumAt, hn0]⟩
    · -- n ≥ 1: entry → "4" → first header trip (prev "4")
      have hn0' : 0 < c_n := by omega
      have h0 : m₀.get c_a < 268435456 := by simpa using hsmall 0 hn0'
      runX [sumF, evPhi, w32_add, Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul, Nat.zero_add, beq_iff_eq] [hn, hn0']
      brtF [sumF, evPhi, w32_add, Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul, Nat.zero_add, beq_iff_eq] [hn0']
      runX [sumF, evPhi, w32_add, Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul, Nat.zero_add, beq_iff_eq] [hn]
      refine Reach.jump rfl ?_
      runX [sumF, evPhi, w32_add, Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul, Nat.zero_add, beq_iff_eq] [hn, hn0', hsmall, ha, h0]
      by_cases hn1 : c_n = 1
      · -- n = 1: the header's exit check fires on the first trip
        brtF [sumF, evPhi, w32_add, Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul, Nat.zero_add, beq_iff_eq] [hn1]
        runX [sumF, evPhi, w32_add, Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul, Nat.zero_add, beq_iff_eq] [hn, hn0', hsmall, ha, h0]
        apply Reach.done
        refine ⟨_, _, rfl, ?_⟩
        nrmF [sumF, evPhi, w32_add, Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul, Nat.zero_add, beq_iff_eq] [hn, hn0', hsmall, ha, h0]
        rw [hn1]
        simp [SumAt, getAt, List.range, List.range.loop]
      · -- n ≥ 2: continue to the latch; hand the rest to the loop lemma
        brnF [sumF, evPhi, w32_add, Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul, Nat.zero_add, beq_iff_eq] [hn1]
        refine sum_iter m₀ (c_n - 1) (by omega)
          (show c_n = 1 + (c_n - 1) from by omega) hn ha (by rfl)
          (show m₀.get c_a = SumAt (fun p => m₀.get p) c_a 1 from by
            simp [SumAt, getAt, List.range, List.range.loop]) hsmall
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
          (by intro E' M' hE'
              apply Reach.done
              exact ⟨_, M', rfl, hE'⟩)
  obtain ⟨n, d, ⟨v, m, hfin, hveq⟩, hrun⟩ := hR.runM
  refine ⟨1 + n, v, m, ?_, ?_⟩
  · have h1 := hrun 1
    have h2 : Ll.runM 1 projectM d = Res.val v m := by rw [runM_succ, hfin]
    exact h1.trans h2
  · rw [hveq]; simp

end C2Lean.Sum
