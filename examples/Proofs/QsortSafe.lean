import C2Lean.Proof.SReach
import Proofs.Qsort
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-!
# `sort` (qsort.c) under Safe32

Same proof architecture as `Proofs/Qsort.lean` — continuation-passing
lemmas per block group, the same loop invariants — stepped with `SReach`.
Monitor facts travel in two forms:
* `Mon.Ok mo p` for the words a lemma's code touches (its frame slots,
  the array segment), discharged per access by the `covers` search;
* `Mon.Le mo mo' n` in continuations: the callee/iteration hands back a
  monitor that still covers everything below `n` (pushes only add; the
  frame pop keeps everything below the frame).
All list/permutation mathematics is reused from `Proofs/Qsort.lean`.
-/

namespace C2Lean.Qsort
open Ll Spec

/-- One call `swap(o1, o2)` from any caller frame whose two words are
    allocated and initialised. -/
theorem swap_call_safe {fn lbl : String} {prev : Option String} {o1 o2 : Operand}
    {r : List Instr} {tm : Term} {e : Env} {m : Mem} {k : Cont} {mo : Mon}
    {D : Config → Mon → Prop}
    (hx : evOperand e o1 < m.next) (hy : evOperand e o2 < m.next)
    (hox : Mon.Ok mo (evOperand e o1)) (hoy : Mon.Ok mo (evOperand e o2))
    (h : ∀ (m' : Mem) (mo' : Mon), m'.next = m.next →
      (∀ p, p < m.next → m'.get p = if p = evOperand e o2 then m.get (evOperand e o1)
          else if p = evOperand e o1 then m.get (evOperand e o2) else m.get p) →
      Mon.Le mo mo' m.next →
      SReach projectM ⟨fn, lbl, prev, r, tm, e, m', k⟩ mo' D) :
    SReach projectM ⟨fn, lbl, prev, Instr.callv "swap" [o1, o2] :: r, tm, e, m, k⟩ mo D := by
  obtain ⟨hxl, hxi⟩ := hox
  obtain ⟨hyl, hyi⟩ := hoy
  refine SReach.callv (g := swapF) rfl rfl ?_
  simp only [List.map, swapF, List.zip, List.zipWith]
  generalize evOperand e o1 = x at *
  generalize evOperand e o2 = y at *
  srunF [swapF] [hx, hy, hxl, hxi, hyl, hyi]
  refine SReach.retv ?_
  refine h _ _ rfl ?_ ?_
  · intro p hp
    have h1 : p ≠ m.next + 8 := by omega
    have h2 : p ≠ m.next + 4 := by omega
    have h3 : p ≠ m.next := by omega
    simp only [Mem.get_set_ite, Mem.get_withNext, h1, h2, h3, ite_false]
  · monle

/-! ## Tactics: the qsort-calibrated stepping (`runQ` & co.) over `SReach` -/

syntax "sstepQ" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| sstepQ $[[$xs,*]]?) => do
    let xs := xs.map (·.getElems) |>.getD #[]
    `(tactic| first
        | ((with_reducible apply SReach.load); (covers [$xs,*]); (covers [$xs,*]))
        | ((with_reducible apply SReach.store); (covers [$xs,*]))
        | (with_reducible apply SReach.alloca)
        | ((apply SReach.pure rfl); (qstep [$xs,*])))

syntax "srunQ" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| srunQ $[[$xs,*]]?) => do
    let xs := xs.map (·.getElems) |>.getD #[]
    `(tactic| ((try nrm [$xs,*]); repeat ((sstepQ [$xs,*]); (try nrm [$xs,*]))))

syntax "sbrnQ" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| sbrnQ $[[$xs,*]]?) => do
    let xs := xs.map (·.getElems) |>.getD #[]
    `(tactic| ((first | (apply SReach.br_t; (focus (nrm [$xs,*]; done)); (focus rfl)) | (apply SReach.br_f; (focus (nrm [$xs,*]; done)); (focus rfl))); try nrm [$xs,*]))

syntax "srunQb" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| srunQb $[[$xs,*]]?) => do
    let xs := xs.map (·.getElems) |>.getD #[]
    `(tactic| ((try nrm [$xs,*]); repeat ((first | (apply SReach.br_t; (focus (nrm [$xs,*]; done)); (focus rfl)) | (apply SReach.br_f; (focus (nrm [$xs,*]; done)); (focus rfl)) | (sstepQ [$xs,*])); (try nrm [$xs,*]))))

/-- One step of anything, including a `jump`. -/
syntax "sstpQ" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| sstpQ $[[$xs,*]]?) => do
    let xs := xs.map (·.getElems) |>.getD #[]
    `(tactic| first | (refine SReach.jump rfl ?_) | (sstepQ [$xs,*]))

/-! ## The partition frame monitor invariant -/

/-- Partition's six frame slots and the array segment `[lo, hi]` are
    allocated and initialised. -/
def PMon (mo : Mon) (N a lo hi : Nat) : Prop :=
  (Mon.Ok mo N ∧ Mon.Ok mo (N + 4) ∧ Mon.Ok mo (N + 8) ∧ Mon.Ok mo (N + 12) ∧
   Mon.Ok mo (N + 16) ∧ Mon.Ok mo (N + 20)) ∧
  ∀ t, lo ≤ t → t ≤ hi → Mon.Ok mo (4 * t + a)

theorem PMon.of_le {mo mo' : Mon} {N a lo hi n : Nat} (h : PMon mo N a lo hi)
    (hle : Mon.Le mo mo' n) (hn : N + 24 ≤ n) (ha : 4 * (hi + 1) + a ≤ n) :
    PMon mo' N a lo hi := by
  obtain ⟨⟨h0, h1, h2, h3, h4, h5⟩, hA⟩ := h
  exact ⟨⟨h0.of_le hle (by simp only [accessBytes]; omega), h1.of_le hle (by simp only [accessBytes]; omega),
    h2.of_le hle (by simp only [accessBytes]; omega), h3.of_le hle (by simp only [accessBytes]; omega),
    h4.of_le hle (by simp only [accessBytes]; omega), h5.of_le hle (by simp only [accessBytes]; omega)⟩,
    fun t h1 h2 => (hA t h1 h2).of_le hle (by simp only [accessBytes]; omega)⟩

theorem PMon.push_init {mo : Mon} {N a lo hi : Nat} (r : Nat × Nat) (h : PMon mo N a lo hi)
    (ha : 4 * (hi + 1) + a ≤ N) : PMon ⟨mo.live, r :: mo.init⟩ N a lo hi :=
  h.of_le (Mon.Le.push_init mo r (N + 24)) (Nat.le_refl _) (by omega)

/-! ## `partition`'s inner loops -/

theorem inner1_safe {N a lo hi pv j : Nat} {k : Cont} {mo₀ : Mon} {D : Config → Mon → Prop}
    (hlh : lo < hi) (ha : 4 * (hi + 1) + a ≤ 2147483648) (hN : 2147483648 ≤ N) (hpv : pv < 2147483648) :
    ∀ n i E M mo prev, hi - i = n → PEnv E N → PSlots M N a lo hi pv i j →
      PMon mo N a lo hi → Mon.Le mo₀ mo N → lo ≤ i → i ≤ hi →
      (∀ t, lo ≤ t → t ≤ hi → M.get (4 * t + a) < 2147483648) →
      (∀ i' E' M' mo', PEnv E' N → PSlots M' N a lo hi pv i' j → M'.next = M.next →
        (∀ p, p ≠ N + 16 → M'.get p = M.get p) → PMon mo' N a lo hi → Mon.Le mo₀ mo' N →
        i ≤ i' → i' ≤ hi →
        (∀ t, i ≤ t → t < i' → M.get (4 * t + a) ≤ pv) → (i' < hi → pv < M.get (4 * i' + a)) →
        SReach projectM (blkCfg "partition" partitionF "40" (some "35") E' M' k) mo' D) →
      SReach projectM (blkCfg "partition" partitionF "22" prev E M k) mo D := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i E M mo prev hn hE hS hM hLe hli hih hb hk
    obtain ⟨e4, e5, e6, e7, e8, e9⟩ := hE
    obtain ⟨s4, s5, s6, s7, s8, s9, sN⟩ := hS
    obtain ⟨⟨⟨l0, i0⟩, ⟨l1, i1⟩, ⟨l2, i2⟩, ⟨l3, i3⟩, ⟨l4, i4⟩, ⟨l5, i5⟩⟩, hA⟩ := id hM
    obtain ⟨la, ia⟩ := hA i hli hih
    have hbi := hb i hli hih
    srunQb [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9, l0, i0, l2, i2, l3, i3, l4, i4, la, ia]
    by_cases hc : M.get (4 * i + a) ≤ pv
    · srunQb [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9, l0, i0, l2, i2, l3, i3, l4, i4, la, ia, hc]
      sstpQ [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9, l0, i0, l2, i2, l3, i3, l4, i4, la, ia, hc]
      by_cases hc2 : i ≤ hi - 1
      · srunQb [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9, l0, i0, l2, i2, l3, i3, l4, i4, la, ia, hc, hc2]
        sstpQ [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9, l0, i0, l2, i2, l3, i3, l4, i4, la, ia, hc, hc2]
        refine ih (hi - (i + 1)) (by omega) (i + 1) _ _ _ _ rfl ?_ ?_
          (PMon.push_init _ hM (by omega)) (hLe.trans (Mon.Le.push_init _ _ _))
          (by omega) (by omega) ?_ ?_
        · simp only [PEnv]; nrm [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9, and_self]
        · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nrm [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9] <;> omega
        · intro t h1 h2; nrm [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9]; exact hb t h1 h2
        · intro i' E' M' mo' hE' hS' hn' hfr' hM' hLe' h1 h2 hle hex
          refine hk i' E' M' mo' hE' hS' (by rw [hn']; nrm [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9]) ?_ hM' hLe' (by omega) h2 ?_ ?_
          · intro p hp; rw [hfr' p hp]; nrm [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9]
          · intro t ht1 ht2
            by_cases hti : t = i
            · subst hti; exact hc
            · have := hle t (by omega) ht2
              revert this; nrm [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9]; exact id
          · intro hlt; have := hex hlt; revert this; nrm [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9]; exact id
      · srunQb [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9, l0, i0, l2, i2, l3, i3, l4, i4, la, ia, hc, hc2]
        refine hk i _ M mo ?_ ⟨s4, s5, s6, s7, s8, s9, sN⟩ rfl (fun _ _ => rfl) hM hLe
          (Nat.le_refl _) hih (fun t h1 h2 => by omega) (fun h => by omega)
        simp only [PEnv]; nrm [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9, and_self]
    · srunQb [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9, l0, i0, l2, i2, l3, i3, l4, i4, la, ia, hc]
      refine hk i _ M mo ?_ ⟨s4, s5, s6, s7, s8, s9, sN⟩ rfl (fun _ _ => rfl) hM hLe
        (Nat.le_refl _) hih (fun t h1 h2 => by omega) (fun _ => by omega)
      simp only [PEnv]; nrm [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9, and_self]

theorem inner2_safe {N a lo hi pv i : Nat} {k : Cont} {mo₀ : Mon} {D : Config → Mon → Prop}
    (hlh : lo < hi) (ha : 4 * (hi + 1) + a ≤ 2147483648) (hN : 2147483648 ≤ N) (hpv : pv < 2147483648) :
    ∀ n j E M mo prev, j - lo = n → PEnv E N → PSlots M N a lo hi pv i j →
      PMon mo N a lo hi → Mon.Le mo₀ mo N → lo ≤ j → j ≤ hi →
      (∀ t, lo ≤ t → t ≤ hi → M.get (4 * t + a) < 2147483648) →
      (∀ j' E' M' mo', PEnv E' N → PSlots M' N a lo hi pv i j' → M'.next = M.next →
        (∀ p, p ≠ N + 20 → M'.get p = M.get p) → PMon mo' N a lo hi → Mon.Le mo₀ mo' N →
        lo ≤ j' → j' ≤ j →
        (∀ t, j' < t → t ≤ j → pv < M.get (4 * t + a)) → (lo < j' → M.get (4 * j' + a) ≤ pv) →
        SReach projectM (blkCfg "partition" partitionF "59" (some "54") E' M' k) mo' D) →
      SReach projectM (blkCfg "partition" partitionF "41" prev E M k) mo D := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro j E M mo prev hn hE hS hM hLe hlj hjh hb hk
    obtain ⟨e4, e5, e6, e7, e8, e9⟩ := hE
    obtain ⟨s4, s5, s6, s7, s8, s9, sN⟩ := hS
    obtain ⟨⟨⟨l0, i0⟩, ⟨l1, i1⟩, ⟨l2, i2⟩, ⟨l3, i3⟩, ⟨l4, i4⟩, ⟨l5, i5⟩⟩, hA⟩ := id hM
    obtain ⟨la, ia⟩ := hA j hlj hjh
    have hbj := hb j hlj hjh
    srunQb [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9, l0, i0, l1, i1, l3, i3, l5, i5, la, ia]
    by_cases hc : pv < M.get (4 * j + a)
    · srunQb [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9, l0, i0, l1, i1, l3, i3, l5, i5, la, ia, hc]
      sstpQ [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9, l0, i0, l1, i1, l3, i3, l5, i5, la, ia, hc]
      by_cases hc2 : lo + 1 ≤ j
      · srunQb [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9, l0, i0, l1, i1, l3, i3, l5, i5, la, ia, hc, hc2]
        sstpQ [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9, l0, i0, l1, i1, l3, i3, l5, i5, la, ia, hc, hc2]
        refine ih (j - 1 - lo) (by omega) (j - 1) _ _ _ _ rfl ?_ ?_
          (PMon.push_init _ hM (by omega)) (hLe.trans (Mon.Le.push_init _ _ _))
          (by omega) (by omega) ?_ ?_
        · simp only [PEnv]; nrm [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9, and_self]
        · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nrm [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9] <;> omega
        · intro t h1 h2; nrm [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9]; exact hb t h1 h2
        · intro j' E' M' mo' hE' hS' hn' hfr' hM' hLe' h1 h2 hgt hex
          refine hk j' E' M' mo' hE' hS' (by rw [hn']; nrm [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9]) ?_ hM' hLe' h1 (by omega) ?_ ?_
          · intro p hp; rw [hfr' p hp]; nrm [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9]
          · intro t ht1 ht2
            by_cases htj : t = j
            · subst htj; exact hc
            · have := hgt t ht1 (by omega)
              revert this; nrm [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9]; exact id
          · intro hlt; have := hex hlt; revert this; nrm [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9]; exact id
      · srunQ [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9, l0, i0, l1, i1, l3, i3, l5, i5, la, ia, hc, hc2]
        sbrnQ [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9, l0, i0, l1, i1, l3, i3, l5, i5, la, ia, hc, hc2]
        refine hk j _ M mo ?_ ⟨s4, s5, s6, s7, s8, s9, sN⟩ rfl (fun _ _ => rfl) hM hLe hlj
          (Nat.le_refl _) (fun t h1 h2 => by omega) (fun h => by omega)
        simp only [PEnv]; nrm [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9, and_self]
    · srunQ [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9, l0, i0, l1, i1, l3, i3, l5, i5, la, ia, hc]
      sbrnQ [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9, l0, i0, l1, i1, l3, i3, l5, i5, la, ia, hc]
      srunQ [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9, l0, i0, l1, i1, l3, i3, l5, i5, la, ia, hc]
      sbrnQ [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9, l0, i0, l1, i1, l3, i3, l5, i5, la, ia, hc]
      refine hk j _ M mo ?_ ⟨s4, s5, s6, s7, s8, s9, sN⟩ rfl (fun _ _ => rfl) hM hLe hlj
        (Nat.le_refl _) (fun t h1 h2 => by omega) (fun _ => by omega)
      simp only [PEnv]; nrm [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9, and_self]

/-! ## `partition`'s outer loop: blocks 73, 59, 17 -/

/-- Final block 73: `swap(&a[low], &a[j]); return j`. -/
theorem at73_safe {N a lo hi pv i j : Nat} {k : Cont} {mo₀ : Mon} {D : Config → Mon → Prop}
    {E : Env} {M : Mem} {mo : Mon}
    (ha : 4 * (hi + 1) + a ≤ 2147483648) (hN : 2147483648 ≤ N)
    (hE : PEnv E N) (hS : PSlots M N a lo hi pv i j) (hM : PMon mo N a lo hi) (hLe : Mon.Le mo₀ mo N)
    (hlj : lo ≤ j) (hjh : j ≤ hi) (hlh : lo ≤ hi)
    (hk : ∀ E' M' mo', Env.get E' "82" = j → M'.next = M.next →
      (∀ p, p < M.next → M'.get p = if p = 4 * j + a then M.get (4 * lo + a)
          else if p = 4 * lo + a then M.get (4 * j + a) else M.get p) →
      Mon.Le mo₀ mo' N →
      SReach projectM ⟨"partition", "73", some "17", [], Term.ret (Operand.reg "82"), E', M', k⟩ mo' D) :
    SReach projectM (blkCfg "partition" partitionF "73" (some "17") E M k) mo D := by
  obtain ⟨e4, e5, e6, e7, e8, e9⟩ := hE
  obtain ⟨s4, s5, s6, s7, s8, s9, sN⟩ := hS
  obtain ⟨⟨⟨l0, i0⟩, ⟨l1, i1⟩, ⟨l2, i2⟩, ⟨l3, i3⟩, ⟨l4, i4⟩, ⟨l5, i5⟩⟩, hA⟩ := id hM
  srunQ [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9, l0, i0, l1, i1, l2, i2, l3, i3, l4, i4, l5, i5]
  apply swap_call_safe
  · nrm [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9]; omega
  · nrm [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9]; omega
  · nrm [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9]; exact hA lo (Nat.le_refl _) hlh
  · nrm [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9]; exact hA j hlj hjh
  intro M3 mo3 hn3 hm3 hLe3
  have hm3' : ∀ p, p < M.next → M3.get p = if p = 4 * j + a then M.get (4 * lo + a)
      else if p = 4 * lo + a then M.get (4 * j + a) else M.get p := by
    intro p hp; rw [hm3 p hp]; nrm [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9]
  have h20 : M3.get (N + 20) = j := by rw [hm3' _ (by omega)]; nrm [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9]
  obtain ⟨⟨_, _, _, _, _, ⟨l5', i5'⟩⟩, _⟩ :=
    hM.of_le hLe3 (by omega) (by omega)
  srunQ [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9, h20, l5', i5']
  exact hk _ M3 mo3 (by nrm [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9, h20]) hn3 hm3' (hLe.trans (hLe3.mono (by omega)))

/-- Block 59: `if (i < j) swap(&a[i], &a[j]);` then back to the loop head. -/
theorem at59_safe {N a lo hi pv i j : Nat} {k : Cont} {mo₀ : Mon} {D : Config → Mon → Prop}
    {E : Env} {M : Mem} {mo : Mon}
    (ha : 4 * (hi + 1) + a ≤ 2147483648) (hN : 2147483648 ≤ N)
    (hE : PEnv E N) (hS : PSlots M N a lo hi pv i j) (hM : PMon mo N a lo hi) (hLe : Mon.Le mo₀ mo N)
    (hli : lo ≤ i) (hih : i ≤ hi) (hlj : lo ≤ j) (hjh : j ≤ hi)
    (hsw : i < j → ∀ E' M' mo', PEnv E' N → PSlots M' N a lo hi pv i j → M'.next = M.next →
      (∀ p, p < M.next → M'.get p = if p = 4 * j + a then M.get (4 * i + a)
          else if p = 4 * i + a then M.get (4 * j + a) else M.get p) →
      PMon mo' N a lo hi → Mon.Le mo₀ mo' N →
      SReach projectM (blkCfg "partition" partitionF "17" (some "72") E' M' k) mo' D)
    (hno : ¬ i < j → ∀ E', PEnv E' N →
      SReach projectM (blkCfg "partition" partitionF "17" (some "72") E' M k) mo D) :
    SReach projectM (blkCfg "partition" partitionF "59" (some "54") E M k) mo D := by
  obtain ⟨e4, e5, e6, e7, e8, e9⟩ := hE
  obtain ⟨s4, s5, s6, s7, s8, s9, sN⟩ := hS
  obtain ⟨⟨⟨l0, i0⟩, ⟨l1, i1⟩, ⟨l2, i2⟩, ⟨l3, i3⟩, ⟨l4, i4⟩, ⟨l5, i5⟩⟩, hA⟩ := id hM
  srunQ [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9, l0, i0, l1, i1, l2, i2, l3, i3, l4, i4, l5, i5]
  by_cases hc : i < j
  · sbrnQ [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9, hc]
    srunQ [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9, l0, i0, l1, i1, l2, i2, l3, i3, l4, i4, l5, i5, hc]
    apply swap_call_safe
    · nrm [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9]; omega
    · nrm [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9]; omega
    · nrm [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9]; exact hA i hli hih
    · nrm [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9]; exact hA j hlj hjh
    intro M3 mo3 hn3 hm3 hLe3
    have hm3' : ∀ p, p < M.next → M3.get p = if p = 4 * j + a then M.get (4 * i + a)
        else if p = 4 * i + a then M.get (4 * j + a) else M.get p := by
      intro p hp; rw [hm3 p hp]; nrm [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9]
    have hsl : ∀ q, N ≤ q → q < N + 24 → M3.get q = M.get q := by
      intro q h1 h2; rw [hm3' q (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    sstpQ [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9]
    sstpQ [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9]
    refine hsw hc _ M3 mo3 ?_ ?_ hn3 hm3' (hM.of_le hLe3 (by omega) (by omega))
      (hLe.trans (hLe3.mono (by omega)))
    · simp only [PEnv]; nrm [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9, and_self]
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by omega⟩
      · rw [hsl _ (by omega) (by omega)]; exact s4
      · rw [hsl _ (by omega) (by omega)]; exact s5
      · rw [hsl _ (by omega) (by omega)]; exact s6
      · rw [hsl _ (by omega) (by omega)]; exact s7
      · rw [hsl _ (by omega) (by omega)]; exact s8
      · rw [hsl _ (by omega) (by omega)]; exact s9
  · sbrnQ [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9, hc]
    sstpQ [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9]
    refine hno hc _ ?_
    simp only [PEnv]; nrm [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9, and_self]

/-- Loop head 17 up to the inner loops' exit (blocks 17, 21, inner1, 40, inner2). -/
theorem at17_safe {N a lo hi pv i j : Nat} {k : Cont} {mo₀ : Mon} {D : Config → Mon → Prop}
    {E : Env} {M : Mem} {mo : Mon} {prev : Option String}
    (hlh : lo < hi) (ha : 4 * (hi + 1) + a ≤ 2147483648) (hN : 2147483648 ≤ N) (hpv : pv < 2147483648)
    (hE : PEnv E N) (hS : PSlots M N a lo hi pv i j) (hM : PMon mo N a lo hi) (hLe : Mon.Le mo₀ mo N)
    (hli : lo ≤ i) (hih : i ≤ hi) (hlj : lo ≤ j) (hjh : j ≤ hi)
    (hb : ∀ t, lo ≤ t → t ≤ hi → M.get (4 * t + a) < 2147483648)
    (hexit : ¬ i < j → ∀ E', PEnv E' N →
      SReach projectM (blkCfg "partition" partitionF "73" (some "17") E' M k) mo D)
    (hbody : i < j → ∀ i1 j1 E2 M2 mo2, PEnv E2 N → PSlots M2 N a lo hi pv i1 j1 →
      M2.next = M.next → (∀ p, p ≠ N + 16 → p ≠ N + 20 → M2.get p = M.get p) →
      PMon mo2 N a lo hi → Mon.Le mo₀ mo2 N → i ≤ i1 → i1 ≤ hi →
      (∀ t, i ≤ t → t < i1 → M.get (4 * t + a) ≤ pv) → (i1 < hi → pv < M.get (4 * i1 + a)) →
      lo ≤ j1 → j1 ≤ j →
      (∀ t, j1 < t → t ≤ j → pv < M.get (4 * t + a)) → (lo < j1 → M.get (4 * j1 + a) ≤ pv) →
      SReach projectM (blkCfg "partition" partitionF "59" (some "54") E2 M2 k) mo2 D) :
    SReach projectM (blkCfg "partition" partitionF "17" prev E M k) mo D := by
  have hS0 := hS
  obtain ⟨e4, e5, e6, e7, e8, e9⟩ := hE
  obtain ⟨s4, s5, s6, s7, s8, s9, sN⟩ := hS
  obtain ⟨⟨⟨l0, i0⟩, ⟨l1, i1⟩, ⟨l2, i2⟩, ⟨l3, i3⟩, ⟨l4, i4⟩, ⟨l5, i5⟩⟩, hA⟩ := id hM
  srunQ [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9, l0, i0, l1, i1, l2, i2, l3, i3, l4, i4, l5, i5]
  by_cases hc : i < j
  · sbrnQ [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9, hc]
    sstpQ [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9]
    refine inner1_safe hlh ha hN hpv (hi - i) i _ M mo (some "21") rfl ?_ hS0 hM hLe hli hih hb ?_
    · simp only [PEnv]; nrm [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9, and_self]
    intro i1 E1 M1 mo1 hE1 hS1 hn1 hfr1 hM1 hLe1 hii1 hi1h hle1 hex1
    obtain ⟨g4, g5, g6, g7, g8, g9⟩ := hE1
    have hS1' := hS1
    obtain ⟨u4, u5, u6, u7, u8, u9, uN⟩ := hS1
    nrm [g4, g5, g6, g7, g8, g9, u4, u5, u6, u7, u8, u9]
    sstpQ [g4, g5, g6, g7, g8, g9, u4, u5, u6, u7, u8, u9]
    refine inner2_safe hlh ha hN hpv (j - lo) j _ M1 mo1 (some "40") rfl ?_ hS1' hM1 hLe1 hlj hjh ?_ ?_
    · simp only [PEnv]; nrm [g4, g5, g6, g7, g8, g9, u4, u5, u6, u7, u8, u9, and_self]
    · intro t h1 h2; rw [hfr1 (4 * t + a) (by omega)]; exact hb t h1 h2
    intro j1 E2 M2 mo2 hE2 hS2 hn2 hfr2 hM2 hLe2 hlj1 hj1j hgt2 hex2
    refine hbody hc i1 j1 E2 M2 mo2 hE2 hS2 (by rw [hn2, hn1]) ?_ hM2 hLe2 hii1 hi1h hle1 hex1
      hlj1 hj1j ?_ ?_
    · intro p hp1 hp2; rw [hfr2 p hp2, hfr1 p hp1]
    · intro t h1 h2; have := hgt2 t h1 h2; rwa [hfr1 (4 * t + a) (by omega)] at this
    · intro h; have := hex2 h; rwa [hfr1 (4 * j1 + a) (by omega)] at this
  · sbrnQ [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9, hc]
    exact hexit hc _ (by simp only [PEnv]; nrm [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9, and_self])

theorem outer_safe {N a lo hi pv : Nat} {m0 : Mem} {k : Cont} {mo₀ : Mon} {D : Config → Mon → Prop}
    (hlh : lo < hi) (ha : 4 * (hi + 1) + a ≤ 2147483648) (hN : 2147483648 ≤ N) (hN0 : m0.next = N)
    (hpv : pv < 2147483648)
    (hk : ∀ E' M' mo' p, Env.get E' "82" = p → PartPost M' m0 a lo hi p → Mon.Le mo₀ mo' N →
      SReach projectM ⟨"partition", "73", some "17", [], Term.ret (Operand.reg "82"), E', M', k⟩ mo' D) :
    ∀ n i j E M mo prev, j - i = n → PEnv E N → PSlots M N a lo hi pv i j →
      PMon mo N a lo hi → Mon.Le mo₀ mo N → OInv M m0 N a lo hi pv i j →
      SReach projectM (blkCfg "partition" partitionF "17" prev E M k) mo D := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i j E M mo prev hn hE hS hM hLe hI
    have hS0 := hS
    obtain ⟨s4, s5, s6, s7, s8, s9, sN⟩ := hS
    obtain ⟨hli, hih, hlj, hjh, hlo, hlt, hgt, hij, hji, hperm, hfr, hb⟩ := hI
    refine at17_safe hlh ha hN hpv hE hS0 hM hLe hli hih hlj hjh hb ?_ ?_
    · -- loop exit
      intro hc E' hE'
      refine at73_safe ha hN hE' hS0 hM hLe hlj hjh (by omega) ?_
      intro E3 M3 mo3 h82 hn3 hm3' hLe3
      have hA : ∀ t, t ≤ hi → M3.get (4 * t + a) = if t = j then M.get (4 * lo + a)
          else if t = lo then M.get (4 * j + a) else M.get (4 * t + a) := by
        intro t ht; rw [hm3' _ (by omega)]
        by_cases h1 : t = j
        · subst h1; simp
        · by_cases h2 : t = lo
          · subst h2; simp [h1]; omega
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h1, ite_eq_right h2]
      have hji' := hji (by omega)
      refine hk _ M3 mo3 j h82 ⟨hlj, hjh, by omega, ?_, ?_, ?_, ?_, ?_⟩ hLe3
      · intro q hq hq2
        rw [hm3' q (by omega), ite_eq_right (hq2 j hlj hjh), ite_eq_right (hq2 lo (Nat.le_refl _) (by omega))]
        exact hfr q (by omega) hq2
      · exact (segL_swap M M3 a lo hi lo j (Nat.le_refl _) (by omega) hlj hjh (by omega) hm3').trans hperm
      · intro t h1 h2
        rw [hA t (by omega), hA j hjh, ite_eq_right (by omega)]
        simp only [ite_true]
        by_cases h3 : t = lo
        · rw [ite_eq_left h3]; omega
        · rw [ite_eq_right h3]; have := hlt t h1 (by omega); omega
      · intro t h1 h2
        have n1 : t ≠ j := by omega
        have n2 : t ≠ lo := by omega
        rw [hA t h2, hA j hjh]
        simp only [n1, n2, ite_true, ite_false]
        have := hgt t h1 h2; omega
      · intro t h1 h2
        rw [hA t h2]
        have := hb t h1 h2; have := hb lo (Nat.le_refl _) (by omega); have := hb j hlj hjh
        split <;> (try split) <;> omega
    · -- loop body
      intro hc i1 j1 E2 M2 mo2 hE2 hS2 hn2 hfr2 hMo2 hLe2 hii1 hi1h hle1 hex1 hlj1 hj1j hgt2 hex2
      have hii : i < i1 := by
        rcases Nat.lt_or_ge i i1 with h | h
        · exact h
        · have := hex1 (by omega); have := hij hc
          have e : i1 = i := by omega
          subst e; omega
      have hM2 : ∀ t, t ≤ hi → M2.get (4 * t + a) = M.get (4 * t + a) := by
        intro t ht; exact hfr2 (4 * t + a) (by omega) (by omega)
      have hM2q : ∀ q, q < N → M2.get q = M.get q := by
        intro q hq; exact hfr2 q (by omega) (by omega)
      have hS2' := hS2
      obtain ⟨t4, t5, t6, t7, t8, t9, tN⟩ := hS2
      refine at59_safe ha hN hE2 hS2' hMo2 hLe2 (by omega) hi1h hlj1 (by omega) ?_ ?_
      · intro hc2 E3 M3 mo3 hE3 hS3 hn3 hm3' hM3 hLe3
        have hA : ∀ t, t ≤ hi → M3.get (4 * t + a) = if t = j1 then M.get (4 * i1 + a)
            else if t = i1 then M.get (4 * j1 + a) else M.get (4 * t + a) := by
          intro t ht; rw [hm3' (4 * t + a) (by omega), hM2 i1 (by omega), hM2 j1 (by omega)]
          by_cases h1 : t = j1
          · subst h1; simp
          · by_cases h2 : t = i1
            · subst h2; simp [h1]; omega
            · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h1, ite_eq_right h2, hM2 t ht]
        refine ih (j1 - i1) (by omega) i1 j1 E3 M3 mo3 (some "72") rfl hE3 hS3 hM3 hLe3 ?_
        have hbj1 := hex2 (by omega)
        refine ⟨by omega, hi1h, hlj1, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hA lo (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact hlo
        · intro t h1 h2
          rw [hA t (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          by_cases h3 : t < i
          · exact hlt t h1 h3
          · exact hle1 t (by omega) h2
        · intro t h1 h2
          rw [hA t h2, ite_eq_right (by omega), ite_eq_right (by omega)]
          by_cases h3 : t ≤ j
          · exact hgt2 t h1 h3
          · exact hgt t (by omega) h2
        · intro _
          rw [hA i1 (by omega), ite_eq_right (by omega), ite_eq_left rfl]
          exact hbj1
        · intro h; omega
        · refine (segL_swap M2 M3 a lo hi i1 j1 (by omega) (by omega) (by omega) (by omega)
            (by omega) hm3').trans ?_
          rw [segL_congr M M2 a lo hi (fun t _ h2 => hM2 t h2)]
          exact hperm
        · intro q hq hq2
          rw [hm3' q (by omega), ite_eq_right (hq2 j1 hlj1 (by omega)),
            ite_eq_right (hq2 i1 (by omega) (by omega)), hM2q q hq]
          exact hfr q hq hq2
        · intro t h1 h2
          rw [hA t h2]
          have := hb t h1 h2; have := hb i1 (by omega) (by omega); have := hb j1 hlj1 (by omega)
          split <;> (try split) <;> omega
      · intro hc2 E3 hE3
        refine ih (j1 - i1) (by omega) i1 j1 E3 M2 mo2 (some "72") rfl hE3 ⟨t4, t5, t6, t7, t8, t9, tN⟩ hMo2 hLe2 ?_
        refine ⟨by omega, hi1h, hlj1, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hM2 lo (by omega)]; exact hlo
        · intro t h1 h2
          rw [hM2 t (by omega)]
          by_cases h3 : t < i
          · exact hlt t h1 h3
          · exact hle1 t (by omega) h2
        · intro t h1 h2
          rw [hM2 t h2]
          by_cases h3 : t ≤ j
          · exact hgt2 t h1 h3
          · exact hgt t (by omega) h2
        · intro h; omega
        · intro _
          rw [hM2 j1 (by omega)]
          by_cases h3 : lo < j1
          · exact hex2 h3
          · have e : j1 = lo := by omega
            rw [e, hlo]; exact Nat.le_refl _
        · rw [segL_congr M M2 a lo hi (fun t _ h2 => hM2 t h2)]; exact hperm
        · intro q hq hq2; rw [hM2q q hq]; exact hfr q hq hq2
        · intro t h1 h2; rw [hM2 t h2]; exact hb t h1 h2


/-! ## Calls: `partition`, short `quickSort` -/

set_option maxHeartbeats 4000000 in
theorem partition_call_safe {fn lbl : String} {prev : Option String} {d x0 x1 x2 : String}
    {r : List Instr} {tm : Term} {e : Env} {m : Mem} {k : Cont} {mo : Mon}
    {D : Config → Mon → Prop} {a lo hi : Nat}
    (h0 : Env.get e x0 = a) (h1 : Env.get e x1 = lo) (h2 : Env.get e x2 = hi)
    (hlh : lo < hi) (ha : 4 * (hi + 1) + a ≤ 2147483648) (hN : 2147483648 ≤ m.next)
    (hb : ∀ t, lo ≤ t → t ≤ hi → m.get (4 * t + a) < 2147483648)
    (hA : ∀ t, lo ≤ t → t ≤ hi → Mon.Ok mo (4 * t + a))
    (h : ∀ m' p mo', PartPost m' m a lo hi p → Mon.Le mo mo' m.next →
      SReach projectM ⟨fn, lbl, prev, r, tm, Env.set e d p, {m' with next := m.next}, k⟩ mo' D) :
    SReach projectM ⟨fn, lbl, prev,
      Instr.call d "partition" [Operand.reg x0, Operand.reg x1, Operand.reg x2] :: r, tm, e, m, k⟩
      mo D := by
  refine SReach.call (g := partitionF) rfl rfl ?_
  have hpv := hb lo (Nat.le_refl _) (by omega)
  obtain ⟨al, ai⟩ := hA lo (Nat.le_refl _) (by omega)
  nrm [h0, h1, h2]
  srunQb [h0, h1, h2, al, ai]
  sstpQ [h0, h1, h2]
  refine outer_safe (mo₀ := mo) hlh ha hN rfl hpv ?_ (hi - lo) lo hi _ _ _ (some "0") rfl
    ?_ ?_ ?_ ?_ ?_
  · intro E' M' mo' p h82 hpost hLe'
    refine SReach.ret ?_
    simp only [evOperand, h82]
    exact h M' p _ hpost hLe'.pop
  · simp only [PEnv]; nrm [and_self]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nrm [] <;> omega
  · refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
    all_goals first
      | (intro t h1 h2
         exact Mon.Ok.of_le (n := 2147483648) (hA t h1 h2) (by monle) (by simp only [accessBytes]; omega))
      | covers []
  · monle
  · refine ⟨Nat.le_refl _, by omega, by omega, Nat.le_refl _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · nrm []
    · intro t h1 h2; omega
    · intro t h1 h2; omega
    · intro _; nrm []; exact Nat.le_refl _
    · intro h; omega
    · rw [segL_congr m _ a lo hi]
      · intro t h1 h2; nrm []
    · intro q hq _; nrm []
    · intro t h1 h2; nrm []; exact hb t h1 h2


/-- `quickSort` on a range where `low < high` (signed) fails: only the frame changes. -/
theorem qs_short_safe {fn lbl : String} {prev : Option String} {o0 o1 o2 : Operand}
    {r : List Instr} {tm : Term} {e : Env} {m : Mem} {k : Cont} {mo : Mon}
    {D : Config → Mon → Prop} {a lo hiW : Nat}
    (h0 : evOperand e o0 = a) (h1 : evOperand e o1 = lo) (h2 : evOperand e o2 = hiW)
    (hc : ¬ sgn lo < sgn hiW)
    (h : ∀ m' mo', m'.next = m.next → (∀ q, q < m.next → m'.get q = m.get q) →
      Mon.Le mo mo' m.next → SReach projectM ⟨fn, lbl, prev, r, tm, e, m', k⟩ mo' D) :
    SReach projectM ⟨fn, lbl, prev,
      Instr.callv "quickSort" [o0, o1, o2] :: r, tm, e, m, k⟩ mo D := by
  refine SReach.callv (g := quickSortF) rfl rfl ?_
  simp only [List.map, h0, h1, h2]
  nrm []
  srunQ [hc]
  sbrnQ [hc]
  refine SReach.retv ?_
  refine h _ _ (by nrm []) ?_ (by monle)
  intro q hq; nrm []


theorem qs_call_safe : ∀ n len, len = n → ∀ {fn lbl : String} {prev : Option String} {o0 o1 o2 : Operand}
    {r : List Instr} {tm : Term} {e : Env} {m : Mem} {k : Cont} {mo : Mon} {D : Config → Mon → Prop} {a lo hiW : Nat},
    evOperand e o0 = a → evOperand e o1 = lo → evOperand e o2 = hiW →
    hiW = w32 (((lo + len : Nat) : Int) - 1) →
    4 * (lo + len) + a ≤ 2147483648 → 2147483648 ≤ m.next →
    (∀ t, lo ≤ t → t < lo + len → m.get (4 * t + a) < 2147483648) →
    (∀ t, lo ≤ t → t < lo + len → Mon.Ok mo (4 * t + a)) →
    (∀ m' mo', QSPost m m' a lo len → Mon.Le mo mo' m.next →
      SReach projectM ⟨fn, lbl, prev, r, tm, e, m', k⟩ mo' D) →
    SReach projectM ⟨fn, lbl, prev,
      Instr.callv "quickSort" [o0, o1, o2] :: r, tm, e, m, k⟩ mo D := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro len hlen fn lbl prev o0 o1 o2 r tm e m k mo D a lo hiW h0 h1 h2 hW ha hN hb hA h
  by_cases hl2 : 2 ≤ len
  · have hW' : hiW = lo + len - 1 := by rw [hW, hiW_pos lo len (by omega) (by omega)]
    have hc : lo < lo + len - 1 := by omega
    refine SReach.callv (g := quickSortF) rfl rfl ?_
    simp only [List.map, h0, h1, h2, hW']
    nrm []
    srunQ [hc]
    sbrnQ [hc]
    srunQ [hc]
    apply partition_call_safe (a := a) (lo := lo) (hi := lo + len - 1)
    · nrm []
    · nrm []
    · nrm []
    · omega
    · omega
    · nrm []; omega
    · intro t h1 h2; nrm []; exact hb t h1 (by omega)
    · intro t h1 h2
      exact Mon.Ok.of_le (n := 2147483648) (hA t h1 (by omega)) (by monle) (by simp only [accessBytes]; omega)
    intro m1 p mo1 hp hLe1
    simp only [Mem.set_next] at hLe1
    -- quickSort's frame slots survive the partition call (its frame lies above them)
    have q0 : Mon.Ok mo1 m.next :=
      Mon.Ok.of_le ⟨by covers [], by covers []⟩ hLe1 (by simp only [accessBytes]; omega)
    have q1 : Mon.Ok mo1 (m.next + 4) :=
      Mon.Ok.of_le ⟨by covers [], by covers []⟩ hLe1 (by simp only [accessBytes]; omega)
    have q2 : Mon.Ok mo1 (m.next + 8) :=
      Mon.Ok.of_le ⟨by covers [], by covers []⟩ hLe1 (by simp only [accessBytes]; omega)
    have q3 : mo1.live.covers (m.next + 12) accessBytes = true :=
      (hLe1 (m.next + 12) (by simp only [accessBytes]; omega)).1 (by covers [])
    -- ... and so does the array
    have hA1 : ∀ t, lo ≤ t → t < lo + len → Mon.Ok mo1 (4 * t + a) := fun t h1 h2 =>
      Mon.Ok.of_le (n := 2147483648) (hA t h1 h2)
        ((by monle : Mon.Le mo _ 2147483648).trans (hLe1.mono (by omega))) (by simp only [accessBytes]; omega)
    obtain ⟨q0l, q0i⟩ := id q0
    obtain ⟨q1l, q1i⟩ := id q1
    obtain ⟨q2l, q2i⟩ := id q2
    obtain ⟨hp1, hp2, hpn, hpfr, hpperm, hpl, hpr, hpb⟩ := hp
    have hM0 : ∀ q, q < m.next → (((({ cells := m.cells, next := m.next + 16 } : Mem).set m.next a).set
        (m.next + 4) lo).set (m.next + 8) (lo + len - 1)).get q = m.get q := by
      intro q hq; nrm []
    have hfr1 : ∀ q, q < m.next + 16 → (∀ t, lo ≤ t → t ≤ lo + len - 1 → q ≠ 4 * t + a) →
        m1.get q = (((({ cells := m.cells, next := m.next + 16 } : Mem).set m.next a).set
        (m.next + 4) lo).set (m.next + 8) (lo + len - 1)).get q := hpfr
    have f4 : m1.get m.next = a := by
      rw [hfr1 _ (by omega) (fun t _ _ => by omega)]; nrm []
    have f5 : m1.get (m.next + 4) = lo := by
      rw [hfr1 _ (by omega) (fun t _ _ => by omega)]; nrm []
    have f6 : m1.get (m.next + 8) = lo + len - 1 := by
      rw [hfr1 _ (by omega) (fun t _ _ => by omega)]; nrm []
    have hpn' : m.next + 16 ≤ m1.next := by simpa using hpn
    srunQ [f4, f5, f6, q0l, q0i, q1l, q1i, q2l, q2i, q3]
    refine ih (p - lo) (by omega) (p - lo) rfl (a := a) (lo := lo) (hiW := w32 (↑p - ↑(1 : Nat)))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · nrm [f4]
    · nrm [f5]
    · nrm []
    · rw [show lo + (p - lo) = p by omega]; rfl
    · omega
    · nrm []; omega
    · intro t h1 h2; nrm []; exact hpb t h1 (by omega)
    · intro t h1 h2
      exact Mon.Ok.of_le (n := 2147483648) (hA1 t h1 (by omega)) (by monle) (by simp only [accessBytes]; omega)
    intro m2 mo2 hq2 hLe2
    try simp only [Mem.set_next] at hLe2
    have r0 : Mon.Ok mo2 m.next :=
      Mon.Ok.of_le (Mon.Ok.of_le (n := m.next + 16) q0 (by monle) (by simp only [accessBytes]; omega))
        hLe2 (by simp only [accessBytes]; omega)
    have r2 : Mon.Ok mo2 (m.next + 8) :=
      Mon.Ok.of_le (Mon.Ok.of_le (n := m.next + 16) q2 (by monle) (by simp only [accessBytes]; omega))
        hLe2 (by simp only [accessBytes]; omega)
    have r3 : Mon.Ok mo2 (m.next + 12) :=
      Mon.Ok.of_le ⟨by covers [q3], by covers []⟩ hLe2 (by simp only [accessBytes]; omega)
    have hA2 : ∀ t, lo ≤ t → t < lo + len → Mon.Ok mo2 (4 * t + a) := fun t h1 h2 =>
      Mon.Ok.of_le (n := 2147483648) (hA1 t h1 h2)
        ((by monle : Mon.Le mo1 _ 2147483648).trans (hLe2.mono (by omega))) (by simp only [accessBytes]; omega)
    obtain ⟨r0l, r0i⟩ := id r0
    obtain ⟨r2l, r2i⟩ := id r2
    obtain ⟨r3l, r3i⟩ := id r3
    obtain ⟨hq2n, hq2fr, hq2perm, hq2sort⟩ := hq2
    have hq2n' : m.next + 16 ≤ m2.next := hq2n
    have hfr2 : ∀ q, q < m.next + 16 → (∀ t, lo ≤ t → t < p → q ≠ 4 * t + a) → q ≠ m.next + 12 →
        m2.get q = m1.get q := by
      intro q hq hq' hq12
      rw [hq2fr q hq (fun t h1 h2 => hq' t h1 (by omega))]; nrm []
    have g4 : m2.get m.next = a := by rw [hfr2 _ (by omega) (fun t _ _ => by omega) (by omega)]; exact f4
    have g6 : m2.get (m.next + 8) = lo + len - 1 := by
      rw [hfr2 _ (by omega) (fun t _ _ => by omega) (by omega)]; exact f6
    have g7 : m2.get (m.next + 12) = p := by
      rw [hq2fr _ (by simp [Mem.set_next]) (fun t _ _ => by omega)]; nrm []
    srunQ [g4, g6, g7, r0l, r0i, r2l, r2i, r3l, r3i]
    refine ih (lo + len - 1 - p) (by omega) _ rfl (a := a) (lo := p + 1) (hiW := lo + len - 1)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · nrm [g4]
    · nrm [g7]
    · nrm [g6]
    · rw [show p + 1 + (lo + len - 1 - p) = lo + len by omega, hiW_pos lo len (by omega) (by omega)]
    · omega
    · omega
    · intro t h1 h2
      rw [hfr2 _ (by omega) (fun u _ _ => by omega) (by omega)]; exact hpb t (by omega) (by omega)
    · intro t h1 h2
      exact Mon.Ok.of_le (n := 2147483648) (hA2 t (by omega) (by omega)) (by monle)
        (by simp only [accessBytes]; omega)
    intro m3 mo3 hq3 hLe3
    try simp only [Mem.set_next] at hLe3
    obtain ⟨hq3n, hq3fr, hq3perm, hq3sort⟩ := hq3
    refine SReach.jump rfl ?_
    refine SReach.retv ?_
    -- array facts
    have hL : segN m3 a lo (p - lo) = segN m2 a lo (p - lo) :=
      segN_congr _ _ _ _ _ (fun t h1 h2 => hq3fr _ (by omega) (fun u _ _ => by omega))
    have hR : segN m2 a (p + 1) (lo + len - 1 - p) = segN m1 a (p + 1) (lo + len - 1 - p) :=
      segN_congr _ _ _ _ _ (fun t h1 h2 => hfr2 _ (by omega) (fun u _ _ => by omega) (by omega))
    have hX : m3.get (4 * p + a) = m1.get (4 * p + a) := by
      rw [hq3fr _ (by omega) (fun u _ _ => by omega), hfr2 _ (by omega) (fun u _ _ => by omega) (by omega)]
    have hL1 : segN (Mem.set m1 (m.next + 12) p) a lo (p - lo) = segN m1 a lo (p - lo) :=
      segN_congr _ _ _ _ _ (fun t h1 h2 => by nrm [])
    have hsplit3 := segN_split m3 a lo len p hp1 (by omega)
    have hsplit1 := segN_split m1 a lo len p hp1 (by omega)
    have hseg1 : segN m1 a lo len = segL m1 a lo (lo + len - 1) := by
      unfold segN segL; rw [show lo + len - 1 + 1 - lo = len by omega]
    have hseg0 : segL (((({ cells := m.cells, next := m.next + 16 } : Mem).set m.next a).set
        (m.next + 4) lo).set (m.next + 8) (lo + len - 1)) a lo (lo + len - 1) = segN m a lo len := by
      unfold segN segL; rw [show lo + len - 1 + 1 - lo = len by omega]
      apply List.map_congr_left
      intro t ht; rw [List.mem_range'] at ht; nrm []
    have hLp : (segN m3 a lo (p - lo)).Perm (segN m1 a lo (p - lo)) := by
      rw [hL, ← hL1]; exact hq2perm
    have hRp : (segN m3 a (p + 1) (lo + len - 1 - p)).Perm (segN m1 a (p + 1) (lo + len - 1 - p)) := by
      rw [← hR]; exact hq3perm
    have hg : ∀ q, ({m3 with next := m.next} : Mem).get q = m3.get q :=
      fun q => Mem.get_of_next_update m3 m.next q
    have hsegp : segN {m3 with next := m.next} a lo len = segN m3 a lo len :=
      segN_congr _ _ _ _ _ fun t _ _ => Mem.get_of_next_update m3 m.next (4 * t + a)
    refine h {m3 with next := m.next} _ ⟨Nat.le_refl _, ?_, ?_, ?_⟩ ?_
    rotate_right
    · exact Mon.Le.pop (((((((by monle : Mon.Le mo _ m.next).trans (hLe1.mono (by omega))).trans
        (by monle)).trans (hLe2.mono (by omega))).trans (by monle)).trans (hLe3.mono (by omega))))
    · intro q hq hq2
      rw [Mem.get_of_next_update]
      rw [hq3fr q (by omega) (fun u h1 h2 => hq2 u (by omega) (by omega)),
        hfr2 q (by omega) (fun u h1 h2 => hq2 u h1 (by omega)) (by omega),
        hfr1 q (by omega) (fun u h1 h2 => hq2 u h1 (by omega)), hM0 q hq]
    · rw [hsegp, hsplit3, hX]
      refine (List.Perm.append hLp (List.Perm.cons _ hRp)).trans ?_
      rw [← hsplit1, hseg1, ← hseg0]; exact hpperm
    · rw [hsegp, hsplit3, List.pairwise_append, List.pairwise_cons]
      refine ⟨by rw [hL]; exact hq2sort, ⟨?_, hq3sort⟩, ?_⟩
      · intro z hz
        rw [hX]
        obtain ⟨t, h1, h2, rfl⟩ := mem_segN.mp (hRp.mem_iff.mp hz)
        exact Nat.le_of_lt (hpr t (by omega) (by omega))
      · intro y hy z hz
        rw [hX] at hz
        obtain ⟨t, h1, h2, rfl⟩ := mem_segN.mp (hLp.mem_iff.mp hy)
        have hyx := hpl t h1 (by omega)
        rcases List.mem_cons.mp hz with hz | hz
        · rw [hz]; exact hyx
        · obtain ⟨u, h3, h4, rfl⟩ := mem_segN.mp (hRp.mem_iff.mp hz)
          have := hpr u (by omega) (by omega)
          omega
  · -- segment of length ≤ 1: nothing to do
    have hc : ¬ sgn lo < sgn hiW := by
      by_cases hz : lo + len = 0
      · have e1 : lo = 0 := by omega
        have e2 : len = 0 := by omega
        subst e1 e2
        rw [hW, hiW_zero, sgn_max, sgn_small 0 (by omega)]; decide
      · rw [hW, hiW_pos lo len (by omega) (by omega), sgn_small _ (by omega), sgn_small _ (by omega)]
        omega
    refine qs_short_safe h0 h1 h2 hc ?_
    intro m' mo' hn' hm' hLe'
    refine h m' mo' ⟨by omega, fun q hq _ => hm' q hq, ?_, segN_short_sorted _ _ _ _ (by omega)⟩ hLe'
    rw [segN_congr m m' a lo len (fun t _ h2 => hm' _ (by omega))]


/-! ## The audited spec -/

theorem sort_cspec : sort_cspec_type := by
  intro c_a c_n m₀ hpre
  have hF : FRAME0 = 2147483648 := FRAME0_val
  have hall : (valid c_a (4 * c_n) &&
               SmallAt (fun p => Mem.get m₀ p) c_a c_n) = true := by
    simpa using hpre
  obtain ⟨hva, hsmallb⟩ := Bool.and_eq_true_iff.mp hall
  -- the array is a declared region below the frames (`valid`)
  have hva' : c_a + 4 * c_n ≤ 2147483648 := by
    simp only [valid, FRAME0_val] at hva; exact of_decide_eq_true hva
  have hsmall : ∀ i, i < c_n → getAt (fun p => Mem.get m₀ p) c_a i < 2147483648 :=
    fun i hi => Spec.smallAt_bound hsmallb i hi
  -- the caller's array: the one declared region (plus the globals)
  let mo : Mon := ⟨[(c_a, 4 * c_n)] ++ projectGR, [(c_a, 4 * c_n)] ++ projectGR⟩
  have hA0 : ∀ t, t < c_n → Mon.Ok mo (4 * t + c_a) := fun t ht =>
    ⟨Ranges.covers_of_mem (List.mem_append_left _ (List.mem_singleton_self _)) (by omega)
      (by simp only [accessBytes]; omega),
     Ranges.covers_of_mem (List.mem_append_left _ (List.mem_singleton_self _)) (by omega)
      (by simp only [accessBytes]; omega)⟩
  have hR : SReach projectM (blkCfg "sort" sortF "0" none [("0", c_a), ("1", c_n)] m₀.atStart Cont.top)
      mo (SFinQ projectM 0 (fun m' => (segN m' c_a 0 c_n).Perm (segN m₀ c_a 0 c_n) ∧
        (segN m' c_a 0 c_n).Pairwise (· ≤ ·))) := by
    have hn8 : c_n < 2147483648 := by omega
    srunQ []
    by_cases hc : 0 < c_n
    · sbrnQ [hc]
      srunQ [hc]
      apply qs_call_safe c_n c_n rfl (a := c_a) (lo := 0) (hiW := w32 (↑c_n - ↑(1 : Nat)))
      · nrm []
      · rfl
      · nrm []
      · rw [Nat.zero_add]; rfl
      · omega
      · nrm []; omega
      · intro t _ h2
        have := hsmall t (by omega)
        simp only [getAt] at this
        nrm []; rw [Nat.add_comm]; exact this
      · intro t _ h2
        exact Mon.Ok.of_le (n := 2147483648) (hA0 t (by omega)) (by monle) (by simp only [accessBytes]; omega)
      intro m' mo' hq _
      obtain ⟨_, _, hperm, hsort⟩ := hq
      refine SReach.jump rfl ?_
      refine SReach.retv_topQ ⟨?_, hsort⟩
      refine hperm.trans ?_
      rw [segN_congr m₀ _ c_a 0 c_n]
      intro t _ h2; nrm []
    · sbrnQ [hc]
      refine SReach.retv_topQ ?_
      have e : c_n = 0 := by omega
      subst e
      exact ⟨by simp [segN], by simp [segN]⟩
  obtain ⟨n, m', hrun, hperm, hsort⟩ := hR.toRunQ
  refine ⟨n, 0, m', hrun, ?_⟩
  simp only [sortedAt_of_pairwise m' c_a c_n hsort, permAt_of_perm m' m₀ c_a c_n hperm, Bool.and_self]

end C2Lean.Qsort
