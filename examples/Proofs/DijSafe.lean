import C2Lean.Proof.SReach
import Proofs.DijkstraCspec
import Proofs.DijMain
set_option maxHeartbeats 4000000

/-!
# `dijkstra` under Safe32

Same proof architecture as `DijMin`/`DijLoops`/`DijMain`/`DijFinal` (and
most lemma bodies derived from them by scripted substitution), stepped
with `SReach`.  Monitor invariants:
* `MMon`: `minDistance`'s six frame slots and the `dist`/`sptSet`
  entries are allocated and initialised; the callee hands back a
  `Mon.Le` fact (frame pop) to the caller.
* `DMon`/`DArr`: `dijkstra`'s frame slots and the three arrays.
-/

namespace DijP
open C2Lean.Dijkstra
open Ll C2Lean Dijkstra

/-! ## Tactics: the dijkstra stepping (`drunI` & co.) over `SReach` -/

syntax "sdstep" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| sdstep $[[$xs,*]]?) => do
    let xs := xs.map (·.getElems) |>.getD #[]
    `(tactic| first
        | ((with_reducible apply SReach.load); (covers [$xs,*]); (covers [$xs,*]))
        | ((with_reducible apply SReach.store); (covers [$xs,*]))
        | (with_reducible apply SReach.alloca)
        | ((apply SReach.pure rfl); (dstep [$xs,*])))

syntax "sdrunI" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| sdrunI $[[$xs,*]]?) => do
    let xs := xs.map (·.getElems) |>.getD #[]
    `(tactic| ((try dnrm [$xs,*]); repeat ((sdstep [$xs,*]); (try dnrm [$xs,*]))))

syntax "sdbrn" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| sdbrn $[[$xs,*]]?) => do
    let xs := xs.map (·.getElems) |>.getD #[]
    `(tactic| ((first | (apply SReach.br_t; (focus (dnrm [$xs,*]; done)); (focus rfl)) | (apply SReach.br_f; (focus (dnrm [$xs,*]; done)); (focus rfl))); try dnrm [$xs,*]))

/-- One step of anything, including a `jump`. -/
syntax "sdstp" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| sdstp $[[$xs,*]]?) => do
    let xs := xs.map (·.getElems) |>.getD #[]
    `(tactic| first | (refine SReach.jump rfl ?_) | (sdstep [$xs,*]))

/-! ## `minDistance` -/

/-- `minDistance`'s six frame slots and the `dist`/`sptSet` entries. -/
def MMon (mo : Mon) (N V D0 S0 : Nat) : Prop :=
  (Mon.Ok mo N ∧ Mon.Ok mo (N + 4) ∧ Mon.Ok mo (N + 8) ∧ Mon.Ok mo (N + 12) ∧
   Mon.Ok mo (N + 16) ∧ Mon.Ok mo (N + 20)) ∧
  ∀ w, w < V → Mon.Ok mo (4 * w + D0) ∧ Mon.Ok mo (4 * w + S0)

theorem MMon.of_le {mo mo' : Mon} {N V D0 S0 n : Nat} (h : MMon mo N V D0 S0)
    (hle : Mon.Le mo mo' n) (hn : N + 24 ≤ n) (hS0 : S0 + 4 * V ≤ n) (hDS : D0 + 4 * V ≤ S0) :
    MMon mo' N V D0 S0 := by
  obtain ⟨⟨h0, h1, h2, h3, h4, h5⟩, hA⟩ := h
  refine ⟨⟨h0.of_le hle (by simp only [accessBytes]; omega), h1.of_le hle (by simp only [accessBytes]; omega),
    h2.of_le hle (by simp only [accessBytes]; omega), h3.of_le hle (by simp only [accessBytes]; omega),
    h4.of_le hle (by simp only [accessBytes]; omega), h5.of_le hle (by simp only [accessBytes]; omega)⟩,
    fun w hw => ⟨(hA w hw).1.of_le hle (by simp only [accessBytes]; omega),
                 (hA w hw).2.of_le hle (by simp only [accessBytes]; omega)⟩⟩

theorem md_loop_safe {N V D0 S0 : Nat} {m0 : Mem} {k : Cont} {mo₀ : Mon} {D : Config → Mon → Prop} (hN : 2147483648 ≤ N)
    (hV : V ≤ 23169) (hDS : D0 + 4 * V ≤ S0) (hS0 : S0 + 4 * V ≤ 2147483648)
    (hD : ∀ w, w < V → m0.get (4 * w + D0) ≤ 2147483647) :
    ∀ n v mn idx E M mo prev, V - v = n → MEnv E N → MMon mo N V D0 S0 → Mon.Le mo₀ mo N →
      M.get N = D0 → M.get (N + 4) = S0 → M.get (N + 8) = V → M.get (N + 12) = mn →
      M.get (N + 16) = idx → M.get (N + 20) = v → M.next = N + 24 →
      (∀ p, p < N → M.get p = m0.get p) →
      MInv m0 V D0 S0 v mn idx →
      (∀ E' M' mo' mn' idx', MEnv E' N → M'.get (N + 16) = idx' → M'.next = N + 24 →
        (∀ p, p < N → M'.get p = m0.get p) → MInv m0 V D0 S0 V mn' idx' →
        MMon mo' N V D0 S0 → Mon.Le mo₀ mo' N →
        SReach projectM (blkCfg "minDistance" minDistanceF "40" (some "10") E' M' k) mo' D) →
      SReach projectM (blkCfg "minDistance" minDistanceF "10" prev E M k) mo D := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro v mn idx E M mo prev hn hE hM hLe s4 s5 s6 s7 s8 s9 sN hfr hI hk
  obtain ⟨⟨⟨l0, i0⟩, ⟨l1, i1⟩, ⟨l2, i2⟩, ⟨l3, i3⟩, ⟨l4, i4⟩, ⟨l5, i5⟩⟩, hA⟩ := id hM
  obtain ⟨e4, e5, e6, e7, e8, e9⟩ := hE
  obtain ⟨hvV, hmn, hI⟩ := hI
  sdrunI [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9, l0, i0, l1, i1, l2, i2, l3, i3, l4, i4, l5, i5]
  by_cases hc : v < V
  · sdbrn [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9, hc]
    have hDv := hD v hc
    obtain ⟨⟨dl, di⟩, ⟨sl, si⟩⟩ := hA v hc
    have fS : M.get (4 * v + S0) = m0.get (4 * v + S0) := hfr _ (by omega)
    have fD : M.get (4 * v + D0) = m0.get (4 * v + D0) := hfr _ (by omega)
    sdrunI [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9, l0, i0, l1, i1, l2, i2, l3, i3, l4, i4, l5, i5, hc, fS, fD, dl, di, sl, si]
    by_cases hs : m0.get (4 * v + S0) = 0
    · sdbrn [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9, hc, fS, fD, hs, dl, di, sl, si]
      sdrunI [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9, l0, i0, l1, i1, l2, i2, l3, i3, l4, i4, l5, i5, hc, fS, fD, hs, dl, di, sl, si]
      by_cases hle : m0.get (4 * v + D0) ≤ mn
      · sdbrn [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9, hc, fS, fD, hs, hle, dl, di, sl, si]
        sdrunI [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9, l0, i0, l1, i1, l2, i2, l3, i3, l4, i4, l5, i5, hc, fS, fD, hs, hle, dl, di, sl, si]
        sdstp; sdstp
        sdrunI [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9, l0, i0, l1, i1, l2, i2, l3, i3, l4, i4, l5, i5, hc, fS, fD, hs, hle, dl, di, sl, si]
        sdstp
        refine ih (V - (v + 1)) (by omega) (v + 1) (m0.get (4 * v + D0)) v _ _ _ _ rfl ?_
          (MMon.of_le (n := N + 24) hM (by monle) (by omega) (by omega) hDS) (hLe.trans (by monle))
          (by dnrm [s4]) (by dnrm [s5]) (by dnrm [s6]) (by dnrm []) (by dnrm []) (by dnrm []) (by dnrm [sN])
          (fun p hp => by dnrm []; exact hfr p hp) ?_ hk
        · simp only [MEnv]; dnrm [e4, e5, e6, e7, e8, e9, and_self]
        · refine ⟨by omega, hDv, Or.inr ⟨by omega, hs, rfl, ?_⟩⟩
          intro w hw hsw
          by_cases hwv : w = v
          · subst hwv; exact Nat.le_refl _
          · rcases hI with ⟨hall, _, _⟩ | ⟨_, _, hmi, hmin⟩
            · exact absurd hsw (hall w (by omega))
            · have := hmin w (by omega) hsw; omega
      · sdbrn [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9, hc, fS, fD, hs, hle, dl, di, sl, si]
        sdstp
        sdrunI [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9, l0, i0, l1, i1, l2, i2, l3, i3, l4, i4, l5, i5, hc]
        sdstp
        refine ih (V - (v + 1)) (by omega) (v + 1) mn idx _ _ _ _ rfl ?_
          (MMon.of_le (n := N + 24) hM (by monle) (by omega) (by omega) hDS) (hLe.trans (by monle))
          (by dnrm [s4]) (by dnrm [s5]) (by dnrm [s6]) (by dnrm [s7]) (by dnrm [s8]) (by dnrm [])
          (by dnrm [sN]) (fun p hp => by dnrm []; exact hfr p hp) ?_ hk
        · simp only [MEnv]; dnrm [e4, e5, e6, e7, e8, e9, and_self]
        · refine ⟨by omega, hmn, ?_⟩
          rcases hI with ⟨_, hm, _⟩ | ⟨hi, hsi, hmi, hmin⟩
          · omega
          · refine Or.inr ⟨by omega, hsi, hmi, ?_⟩
            intro w hw hsw
            by_cases hwv : w = v
            · subst hwv; omega
            · exact hmin w (by omega) hsw
    · sdbrn [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9, hc, fS, fD, hs, dl, di, sl, si]
      sdstp
      sdrunI [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9, l0, i0, l1, i1, l2, i2, l3, i3, l4, i4, l5, i5, hc]
      sdstp
      refine ih (V - (v + 1)) (by omega) (v + 1) mn idx _ _ _ _ rfl ?_
        (MMon.of_le (n := N + 24) hM (by monle) (by omega) (by omega) hDS) (hLe.trans (by monle))
        (by dnrm [s4]) (by dnrm [s5]) (by dnrm [s6]) (by dnrm [s7]) (by dnrm [s8]) (by dnrm [])
        (by dnrm [sN]) (fun p hp => by dnrm []; exact hfr p hp) ?_ hk
      · simp only [MEnv]; dnrm [e4, e5, e6, e7, e8, e9, and_self]
      · refine ⟨by omega, hmn, ?_⟩
        rcases hI with ⟨hall, hm, hid⟩ | ⟨hi, hsi, hmi, hmin⟩
        · refine Or.inl ⟨?_, hm, hid⟩
          intro w hw
          by_cases hwv : w = v
          · subst hwv; exact hs
          · exact hall w (by omega)
        · refine Or.inr ⟨by omega, hsi, hmi, ?_⟩
          intro w hw hsw
          by_cases hwv : w = v
          · subst hwv; exact absurd hsw hs
          · exact hmin w (by omega) hsw
  · sdbrn [e4, e5, e6, e7, e8, e9, s4, s5, s6, s7, s8, s9, hc]
    have eV : v = V := by omega
    subst eV
    exact hk _ M mo mn idx (by simp only [MEnv]; dnrm [e4, e5, e6, e7, e8, e9, and_self]) s8 sN hfr
      ⟨hvV, hmn, hI⟩ hM hLe

theorem md_call_safe {fn lbl : String} {prev : Option String} {d : String} {o0 o1 o2 : Operand}
    {r : List Instr} {tm : Term} {e : Env} {m : Mem} {k : Cont} {mo : Mon} {D : Config → Mon → Prop}
    {V D0 S0 : Nat}
    (h0 : evOperand e o0 = D0) (h1 : evOperand e o1 = S0) (h2 : evOperand e o2 = V)
    (hN : 2147483648 ≤ m.next) (hV : V ≤ 23169) (hDS : D0 + 4 * V ≤ S0) (hS0 : S0 + 4 * V ≤ 2147483648)
    (hD : ∀ w, w < V → m.get (4 * w + D0) ≤ 2147483647)
    (hex : ∃ w, w < V ∧ m.get (4 * w + S0) = 0)
    (hA : ∀ w, w < V → Mon.Ok mo (4 * w + D0) ∧ Mon.Ok mo (4 * w + S0))
    (h : ∀ (Mp : Mem) (mo' : Mon) u, Mp.next = m.next → (∀ p, p < m.next → Mp.get p = m.get p) →
      u < V → m.get (4 * u + S0) = 0 →
      (∀ w, w < V → m.get (4 * w + S0) = 0 → m.get (4 * u + D0) ≤ m.get (4 * w + D0)) →
      Mon.Le mo mo' m.next →
      SReach projectM ⟨fn, lbl, prev, r, tm, Env.set e d u, Mp, k⟩ mo' D) :
    SReach projectM ⟨fn, lbl, prev, Instr.call d "minDistance" [o0, o1, o2] :: r, tm, e, m, k⟩
      mo D := by
  refine SReach.call (g := minDistanceF) rfl rfl ?_
  simp only [List.map, h0, h1, h2]
  dnrm []
  sdrunI []
  sdstp
  refine md_loop_safe (m0 := m) (mo₀ := mo) hN hV hDS hS0 hD (V - 0) 0 2147483647 0 _ _ _ (some "0")
    rfl ?_ ?_ (by monle)
    (by dnrm []) (by dnrm []) (by dnrm []) (by dnrm []) (by dnrm []) (by dnrm []) (by dnrm [])
    (fun p hp => by dnrm [])
    ⟨by omega, Nat.le_refl _, Or.inl ⟨fun w hw => by omega, rfl, rfl⟩⟩ ?_
  · simp only [MEnv]; dnrm [and_self]
  · refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
    all_goals first
      | (intro w hw
         exact ⟨Mon.Ok.of_le (n := 2147483648) (hA w hw).1 (by monle) (by simp only [accessBytes]; omega),
                Mon.Ok.of_le (n := 2147483648) (hA w hw).2 (by monle) (by simp only [accessBytes]; omega)⟩)
      | covers []
  intro E' M' mo' mn idx hE' s8 sN hfr hI hM' hLe'
  obtain ⟨e4, e5, e6, e7, e8, e9⟩ := hE'
  obtain ⟨⟨_, _, _, _, ⟨l4, i4⟩, _⟩, _⟩ := hM'
  sdrunI [e8, s8, l4, i4]
  refine SReach.ret ?_
  simp only [evOperand]
  rw [Env.get_set', ite_eq_left rfl]
  obtain ⟨_, _, hI⟩ := hI
  obtain ⟨w, hw, hsw⟩ := hex
  rcases hI with ⟨hall, _, _⟩ | ⟨hi, hsi, _, hmin⟩
  · exact absurd hsw (hall w hw)
  · refine h _ _ idx rfl ?_ hi hsi hmin hLe'.pop
    intro p hp
    rw [Mem.get_of_next_update]
    exact hfr p (by omega)


/-! ## `dijkstra`'s frame and arrays -/

/-- The word at `p` is allocated (it may not be initialised yet). -/
abbrev Mon.L (mo : Mon) (p : Nat) : Prop := mo.live.covers p accessBytes = true

/-- `dijkstra`'s nine frame slots: the six set in the entry block are
    allocated and initialised; `count`, `u`, `v` are allocated (each lemma
    that reads them also carries their init fact). -/
def DMon (mo : Mon) (N : Nat) : Prop :=
  Mon.Ok mo N ∧ Mon.Ok mo (N + 4) ∧ Mon.Ok mo (N + 8) ∧ Mon.Ok mo (N + 12) ∧
  Mon.Ok mo (N + 16) ∧ Mon.Ok mo (N + 20) ∧
  Mon.L mo (N + 24) ∧ Mon.L mo (N + 28) ∧ Mon.L mo (N + 32)

/-- The three arrays: `graph` (`Q = V·V` words at 0), `dist`, `sptSet`. -/
def DArr (mo : Mon) (V Q D0 S0 : Nat) : Prop :=
  (∀ i, i < Q → Mon.Ok mo (4 * i)) ∧
  ∀ w, w < V → Mon.Ok mo (4 * w + D0) ∧ Mon.Ok mo (4 * w + S0)

theorem DMon.of_le {mo mo' : Mon} {N n : Nat} (h : DMon mo N) (hle : Mon.Le mo mo' n)
    (hn : N + 36 ≤ n) : DMon mo' N := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have L : ∀ p, p + 4 ≤ n → Mon.L mo p → Mon.L mo' p := fun p hp hl =>
    (hle p (by simp only [accessBytes]; omega)).1 hl
  exact ⟨h0.of_le hle (by simp only [accessBytes]; omega), h1.of_le hle (by simp only [accessBytes]; omega),
    h2.of_le hle (by simp only [accessBytes]; omega), h3.of_le hle (by simp only [accessBytes]; omega),
    h4.of_le hle (by simp only [accessBytes]; omega), h5.of_le hle (by simp only [accessBytes]; omega),
    L _ (by omega) h6, L _ (by omega) h7, L _ (by omega) h8⟩

theorem DArr.of_le {mo mo' : Mon} {V Q D0 S0 n : Nat} (h : DArr mo V Q D0 S0)
    (hle : Mon.Le mo mo' n) (hQ : 4 * Q ≤ D0) (hS : S0 + 4 * V ≤ n) (hDS : D0 + 4 * V ≤ S0) :
    DArr mo' V Q D0 S0 :=
  ⟨fun i hi => (h.1 i hi).of_le hle (by simp only [accessBytes]; omega),
   fun w hw => ⟨(h.2 w hw).1.of_le hle (by simp only [accessBytes]; omega),
                (h.2 w hw).2.of_le hle (by simp only [accessBytes]; omega)⟩⟩

set_option maxHeartbeats 2000000 in
theorem init_loop_safe {N V Q D0 S0 : Nat} {m0 : Mem} {k : Cont} {D : Config → Mon → Prop} (hN : 2147483648 ≤ N) (hV1 : 1 ≤ V) (hV : V ≤ 23169) (hQ : Q ≤ 536802561) (hVQ : V ≤ Q) (hD0 : D0 = 4 * Q) (hS0 : S0 = D0 + 4 * V) :
    ∀ n i E M mo prev, V - i = n → DEnv E N → DMon mo N → DArr mo V Q D0 S0 → DS M N V D0 S0 → M.get (N + 20) = i → i ≤ V →
      M.next = N + 36 →
      (∀ w, w < i → M.get (4 * w + D0) = 2147483647 ∧ M.get (4 * w + S0) = 0) →
      (∀ p, p < N → (∀ w, w < i → p ≠ 4 * w + D0 ∧ p ≠ 4 * w + S0) → M.get p = m0.get p) →
      (∀ E' M', DEnv E' N → DS M' N V D0 S0 → M'.next = N + 36 →
        (∀ w, w < V → M'.get (4 * w + D0) = 2147483647 ∧ M'.get (4 * w + S0) = 0) →
        (∀ p, p < N → (∀ w, w < V → p ≠ 4 * w + D0 ∧ p ≠ 4 * w + S0) → M'.get p = m0.get p) →
        ∀ mo', DMon mo' N → DArr mo' V Q D0 S0 →
        SReach projectM (blkCfg "dijkstra" dijkstraF "31" (some "15") E' M' k) mo' D) →
      SReach projectM (blkCfg "dijkstra" dijkstraF "15" prev E M k) mo D := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro i E M mo prev hn hE hM hA hS s11 hiV sN hdone hfr hk
  obtain ⟨⟨l6, i6⟩, ⟨l7, i7⟩, ⟨l8, i8⟩, ⟨l9, i9⟩, ⟨l10, i10⟩, ⟨l11, i11⟩, _, _, _⟩ := id hM
  obtain ⟨e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ := hE
  obtain ⟨s6, s7, s8, s9, s10⟩ := hS
  sdrunI [e6, e7, e8, e9, e10, e11, e12, e13, e14, s6, s7, s8, s9, s10, s11, l6, i6, l7, i7, l8, i8, l9, i9, l10, i10, l11, i11]
  by_cases hc : i < V
  · sdbrn [e6, e7, e8, e9, e10, e11, e12, e13, e14, s6, s7, s8, s9, s10, s11, hc]
    obtain ⟨⟨dl, di⟩, ⟨sl, si⟩⟩ := hA.2 i hc
    sdrunI [e6, e7, e8, e9, e10, e11, e12, e13, e14, s6, s7, s8, s9, s10, s11, l6, i6, l7, i7, l8, i8, l9, i9, l10, i10, l11, i11, hc, dl, di, sl, si]
    sdstp
    sdrunI [e6, e7, e8, e9, e10, e11, e12, e13, e14, s6, s7, s8, s9, s10, s11, l6, i6, l7, i7, l8, i8, l9, i9, l10, i10, l11, i11, hc, dl, di, sl, si]
    sdstp
    refine ih (V - (i + 1)) (by omega) (i + 1) _ _ _ _ rfl ?_
      (DMon.of_le (n := N + 36) hM (by monle) (by omega))
      (DArr.of_le (n := 2147483648) hA (by monle) (by omega) (by omega) (by omega)) ?_ (by dnrm []) (by omega)
      (by dnrm [sN]) ?_ ?_ hk
    · simp only [DEnv]; dnrm [e6, e7, e8, e9, e10, e11, e12, e13, e14, and_self]
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dnrm [s6, s7, s8, s9, s10]
    · intro w hw
      by_cases hwi : w = i
      · subst hwi; constructor <;> dnrm []
      · have := hdone w (by omega)
        constructor <;> dnrm [this.1, this.2]
    · intro p hp hpw
      have := hpw i (by omega)
      dnrm []
      exact hfr p hp (fun w hw => hpw w (by omega))
  · sdbrn [e6, e7, e8, e9, e10, e11, e12, e13, e14, s6, s7, s8, s9, s10, s11, hc]
    have eV : i = V := by omega
    subst eV
    exact hk _ M (by simp only [DEnv]; dnrm [e6, e7, e8, e9, e10, e11, e12, e13, e14, and_self]) ⟨s6, s7, s8, s9, s10⟩ sN hdone hfr mo hM hA

/-- Blocks 121/122: `v++`, back to the loop head. -/
theorem at121_safe {N v : Nat} {k : Cont} {D : Config → Mon → Prop} {E : Env} {M : Mem}
    {mo : Mon} {pr : Option String}
    (_hN : 2147483648 ≤ N) (hE : DEnv E N) (s14 : M.get (N + 32) = v) (hv : v < 23170)
    (h32 : Mon.Ok mo (N + 32))
    (hk : ∀ E' mo', DEnv E' N → Mon.Le mo mo' (N + 36) → Mon.Ok mo' (N + 32) → SReach projectM
      (blkCfg "dijkstra" dijkstraF "50" (some "122") E' (Mem.set M (N + 32) (v + 1)) k) mo' D) :
    SReach projectM (blkCfg "dijkstra" dijkstraF "121" pr E M k) mo D := by
  obtain ⟨e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ := hE
  obtain ⟨l14, i14⟩ := h32
  dnrm []
  sdstp
  sdrunI [e6, e7, e8, e9, e10, e11, e12, e13, e14, s14, l14, i14]
  sdstp
  exact hk _ _ (by simp only [DEnv]; dnrm [e6, e7, e8, e9, e10, e11, e12, e13, e14, and_self])
    (by monle) ⟨by covers [l14], by covers []⟩

-- One relaxation iteration, blocks 54 … 101.
set_option maxHeartbeats 1000000 in
theorem rl_iter_safe {N V Q D0 S0 u v c : Nat} {k : Cont} {D : Config → Mon → Prop} {E : Env} {M : Mem}
    {mo : Mon}
    (hN : 2147483648 ≤ N) (hV1 : 1 ≤ V) (hV : V ≤ 23169) (hQ : Q ≤ 536802561) (_hVQ : V ≤ Q) (hD0 : D0 = 4 * Q) (hS0 : S0 = D0 + 4 * V) (hVQ' : V * V = Q)
    (hu : u < V) (hc : v < V) (hE : DEnv E N) (hS : DS M N V D0 S0)
    (_s12 : M.get (N + 24) = c) (s13 : M.get (N + 28) = u) (s14 : M.get (N + 32) = v)
    (hGv : M.get (4 * (u * V + v)) ≤ 1000) (hDv : M.get (4 * v + D0) ≤ 2147483647)
    (hdu : M.get (4 * u + D0) ≠ 2147483647 → M.get (4 * u + D0) ≤ 1073741824)
    (hM : DMon mo N) (hA : DArr mo V Q D0 S0) (h28 : Mon.Ok mo (N + 28)) (h32 : Mon.Ok mo (N + 32))
    (hk : ∀ M1 mo1, ((M1 = M ∧ ¬ (M.get (4 * v + S0) = 0 ∧ M.get (4 * (u * V + v)) ≠ 0 ∧
          M.get (4 * u + D0) ≠ 2147483647 ∧
          M.get (4 * u + D0) + M.get (4 * (u * V + v)) < M.get (4 * v + D0))) ∨
        ((M.get (4 * v + S0) = 0 ∧ M.get (4 * (u * V + v)) ≠ 0 ∧
          M.get (4 * u + D0) ≠ 2147483647 ∧
          M.get (4 * u + D0) + M.get (4 * (u * V + v)) < M.get (4 * v + D0)) ∧
          M1 = Mem.set M (4 * v + D0) (M.get (4 * u + D0) + M.get (4 * (u * V + v))))) →
      M1.get (N + 32) = v → ∀ pr E1, DEnv E1 N → Mon.Le mo mo1 (N + 36) →
      SReach projectM (blkCfg "dijkstra" dijkstraF "121" pr E1 M1 k) mo1 D) :
    SReach projectM (blkCfg "dijkstra" dijkstraF "54" (some "50") E M k) mo D := by
  obtain ⟨e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ := hE
  obtain ⟨s6, s7, s8, s9, s10⟩ := hS
  have hgi := gidx hu hc hVQ'
  have huV : u * V < Q := by omega
  obtain ⟨⟨l6, i6⟩, ⟨l7, i7⟩, ⟨l8, i8⟩, _, ⟨l10, i10⟩, _, _, _, _⟩ := id hM
  obtain ⟨l13, i13⟩ := h28
  obtain ⟨l14, i14⟩ := h32
  obtain ⟨gl, gi⟩ := hA.1 (u * V + v) hgi
  obtain ⟨⟨dul, dui⟩, _⟩ := hA.2 u hu
  obtain ⟨⟨dvl, dvi⟩, ⟨svl, svi⟩⟩ := hA.2 v hc
  have penv : ∀ E1 : Env, (Env.get E1 "6" = N ∧ Env.get E1 "7" = N + 4 ∧ Env.get E1 "8" = N + 8 ∧
      Env.get E1 "9" = N + 12 ∧ Env.get E1 "10" = N + 16 ∧ Env.get E1 "11" = N + 20 ∧
      Env.get E1 "12" = N + 24 ∧ Env.get E1 "13" = N + 28 ∧ Env.get E1 "14" = N + 32) →
      DEnv E1 N := fun _ h => h
  sdrunI [e6, e7, e8, e9, e10, e11, e12, e13, e14, s6, s7, s8, s9, s10, s13, s14, l6, i6, l7, i7, l8, i8, l10, i10, l13, i13, l14, i14, gl, gi, dul, dui, dvl, dvi, svl, svi, hc]
  by_cases hs : M.get (4 * v + S0) = 0
  · sdbrn [e6, e7, e8, e9, e10, e11, e12, e13, e14, s6, s7, s8, s9, s10, s13, s14, hc, hs]
    sdrunI [e6, e7, e8, e9, e10, e11, e12, e13, e14, s6, s7, s8, s9, s10, s13, s14, l6, i6, l7, i7, l8, i8, l10, i10, l13, i13, l14, i14, gl, gi, dul, dui, dvl, dvi, svl, svi, hc, hs]
    by_cases hg : M.get (4 * (u * V + v)) = 0
    · sdbrn [e6, e7, e8, e9, e10, e11, e12, e13, e14, s6, s7, s8, s9, s10, s13, s14, hc, hs, hg]
      exact hk M mo (Or.inl ⟨rfl, fun h => h.2.1 hg⟩) s14 _ _ (penv _ (by dnrm [e6, e7, e8, e9, e10, e11, e12, e13, e14, and_self])) (Mon.Le.refl _ _)
    · sdbrn [e6, e7, e8, e9, e10, e11, e12, e13, e14, s6, s7, s8, s9, s10, s13, s14, hc, hs, hg]
      sdrunI [e6, e7, e8, e9, e10, e11, e12, e13, e14, s6, s7, s8, s9, s10, s13, s14, l6, i6, l7, i7, l8, i8, l10, i10, l13, i13, l14, i14, gl, gi, dul, dui, dvl, dvi, svl, svi, hc, hs, hg]
      by_cases hd : M.get (4 * u + D0) = 2147483647
      · sdbrn [e6, e7, e8, e9, e10, e11, e12, e13, e14, s6, s7, s8, s9, s10, s13, s14, hc, hs, hg, hd]
        exact hk M mo (Or.inl ⟨rfl, fun h => h.2.2.1 hd⟩) s14 _ _ (penv _ (by dnrm [e6, e7, e8, e9, e10, e11, e12, e13, e14, and_self])) (Mon.Le.refl _ _)
      · have hdu' := hdu hd
        sdbrn [e6, e7, e8, e9, e10, e11, e12, e13, e14, s6, s7, s8, s9, s10, s13, s14, hc, hs, hg, hd]
        sdrunI [e6, e7, e8, e9, e10, e11, e12, e13, e14, s6, s7, s8, s9, s10, s13, s14, l6, i6, l7, i7, l8, i8, l10, i10, l13, i13, l14, i14, gl, gi, dul, dui, dvl, dvi, svl, svi, hc, hs, hg, hd]
        by_cases hlt : M.get (4 * u + D0) + M.get (4 * (u * V + v)) < M.get (4 * v + D0)
        · sdbrn [e6, e7, e8, e9, e10, e11, e12, e13, e14, s6, s7, s8, s9, s10, s13, s14, hc, hs, hg, hd, hlt]
          sdrunI [e6, e7, e8, e9, e10, e11, e12, e13, e14, s6, s7, s8, s9, s10, s13, s14, l6, i6, l7, i7, l8, i8, l10, i10, l13, i13, l14, i14, gl, gi, dul, dui, dvl, dvi, svl, svi, hc, hs, hg, hd, hlt]
          sdstp
          exact hk _ _ (Or.inr ⟨⟨hs, hg, hd, hlt⟩, rfl⟩) (by dnrm [s14]) _ _
            (penv _ (by dnrm [e6, e7, e8, e9, e10, e11, e12, e13, e14, and_self])) (by monle)
        · sdbrn [e6, e7, e8, e9, e10, e11, e12, e13, e14, s6, s7, s8, s9, s10, s13, s14, hc, hs, hg, hd, hlt]
          exact hk M mo (Or.inl ⟨rfl, fun h => hlt h.2.2.2⟩) s14 _ _
            (penv _ (by dnrm [e6, e7, e8, e9, e10, e11, e12, e13, e14, and_self])) (Mon.Le.refl _ _)
  · sdbrn [e6, e7, e8, e9, e10, e11, e12, e13, e14, s6, s7, s8, s9, s10, s13, s14, hc, hs]
    exact hk M mo (Or.inl ⟨rfl, fun h => hs h.1⟩) s14 _ _ (penv _ (by dnrm [e6, e7, e8, e9, e10, e11, e12, e13, e14, and_self])) (Mon.Le.refl _ _)

theorem relax_loop_safe {N V Q D0 S0 u c : Nat} {M0 : Mem} {k : Cont} {D : Config → Mon → Prop}
    (hN : 2147483648 ≤ N) (hV1 : 1 ≤ V) (hV : V ≤ 23169) (hQ : Q ≤ 536802561) (hVQ : V ≤ Q) (hD0 : D0 = 4 * Q) (hS0 : S0 = D0 + 4 * V) (hVQ' : V * V = Q)
    (hu : u < V) (hSu : M0.get (4 * u + S0) ≠ 0)
    (hDb : ∀ w, w < V → M0.get (4 * w + D0) ≤ 2147483647)
    (hdu : M0.get (4 * u + D0) ≠ 2147483647 → M0.get (4 * u + D0) ≤ 1073741824)
    (hG : ∀ w, w < V → M0.get (4 * (u * V + w)) ≤ 1000) :
    ∀ n v E M mo prev, V - v = n → DEnv E N → DMon mo N → DArr mo V Q D0 S0 →
      Mon.Ok mo (N + 24) → Mon.Ok mo (N + 28) → Mon.Ok mo (N + 32) →
      DS M N V D0 S0 → M.get (N + 24) = c →
      M.get (N + 28) = u → M.get (N + 32) = v → v ≤ V → M.next = M0.next →
      (∀ w, w < v → M.get (4 * w + D0) = relaxV M0 V D0 S0 u w) →
      (∀ p, p < N → (∀ w, w < v → p ≠ 4 * w + D0) → M.get p = M0.get p) →
      (∀ E' M', DEnv E' N → DS M' N V D0 S0 → M'.get (N + 24) = c → M'.get (N + 28) = u →
        M'.next = M0.next →
        (∀ w, w < V → M'.get (4 * w + D0) = relaxV M0 V D0 S0 u w) →
        (∀ p, p < N → (∀ w, w < V → p ≠ 4 * w + D0) → M'.get p = M0.get p) →
        ∀ mo', DMon mo' N → DArr mo' V Q D0 S0 → Mon.Ok mo' (N + 24) →
        SReach projectM (blkCfg "dijkstra" dijkstraF "125" (some "50") E' M' k) mo' D) →
      SReach projectM (blkCfg "dijkstra" dijkstraF "50" prev E M k) mo D := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro v E M mo prev hn hE hDM hA h24 h28 h32 hS s12 s13 s14 hvV sN hdone hfr hk
  obtain ⟨_, _, _, _, ⟨l10, i10⟩, _, _, _, _⟩ := id hDM
  obtain ⟨l14, i14⟩ := id h32
  have hS0' := hS
  obtain ⟨e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ := hE
  obtain ⟨s6, s7, s8, s9, s10⟩ := hS
  sdrunI [e6, e7, e8, e9, e10, e11, e12, e13, e14, s6, s7, s8, s9, s10, s14, l10, i10, l14, i14]
  by_cases hc : v < V
  · sdbrn [e6, e7, e8, e9, e10, e11, e12, e13, e14, s6, s7, s8, s9, s10, s14, hc]
    have hgi := gidx hu hc hVQ'
    have fS : M.get (4 * v + S0) = M0.get (4 * v + S0) := hfr _ (by omega) (fun w _ => by omega)
    have fG : M.get (4 * (u * V + v)) = M0.get (4 * (u * V + v)) :=
      hfr _ (by omega) (fun w _ => by omega)
    have fDv : M.get (4 * v + D0) = M0.get (4 * v + D0) :=
      hfr _ (by omega) (fun w hw => by omega)
    have fDu : M.get (4 * u + D0) = M0.get (4 * u + D0) := by
      by_cases huv : u < v
      · rw [hdone u huv]; unfold relaxV; rw [ite_eq_right (fun h => hSu h.1)]
      · exact hfr _ (by omega) (fun w hw => by omega)
    refine rl_iter_safe hN hV1 hV hQ hVQ hD0 hS0 hVQ' hu hc ?_ hS0' s12 s13 s14 (by rw [fG]; exact hG v hc)
      (by rw [fDv]; exact hDb v hc) (by rw [fDu]; exact hdu) hDM hA h28 h32 ?_
    · simp only [DEnv]; dnrm [e6, e7, e8, e9, e10, e11, e12, e13, e14, and_self]
    intro M1 mo1 hM1 t14 pr E1 hE1 hLe1
    have hM1v : M1.get (4 * v + D0) = relaxV M0 V D0 S0 u v := by
      unfold relaxV; rw [← fS, ← fG, ← fDu, ← fDv]
      rcases hM1 with ⟨rfl, hno⟩ | ⟨hyes, rfl⟩
      · rw [ite_eq_right hno]
      · rw [ite_eq_left hyes]; exact Mem.get_set_same _ _ _
    have hM1o : ∀ p, p ≠ 4 * v + D0 → M1.get p = M.get p := by
      intro p hp
      rcases hM1 with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · rfl
      · exact Mem.get_set_other _ _ _ _ hp
    have hM1n : M1.next = M.next := by rcases hM1 with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> rfl
    refine at121_safe hN hE1 t14 (by omega)
      (Mon.Ok.of_le h32 hLe1 (by simp only [accessBytes]; omega)) ?_
    intro E' mo2 hE' hLe2 h32'
    have hLe := hLe1.trans hLe2
    refine ih (V - (v + 1)) (by omega) (v + 1) E' _ mo2 (some "122") rfl hE'
      (DMon.of_le hDM hLe (Nat.le_refl _)) (DArr.of_le hA hLe (by omega) (by omega) (by omega))
      (Mon.Ok.of_le h24 hLe (by simp only [accessBytes]; omega))
      (Mon.Ok.of_le h28 hLe (by simp only [accessBytes]; omega)) h32'
      ?_ ?_ ?_ ?_ (by omega) ?_ ?_ ?_ hk
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        (rw [Mem.get_set_other _ _ _ _ (by omega), hM1o _ (by omega)]; assumption)
    · rw [Mem.get_set_other _ _ _ _ (by omega), hM1o _ (by omega)]; exact s12
    · rw [Mem.get_set_other _ _ _ _ (by omega), hM1o _ (by omega)]; exact s13
    · exact Mem.get_set_same _ _ _
    · show (Mem.set M1 (N + 32) (v + 1)).next = _
      rw [Mem.next_set, hM1n, sN]
    · intro w hw
      rw [Mem.get_set_other _ _ _ _ (by omega)]
      by_cases hwv : w = v
      · subst hwv; exact hM1v
      · rw [hM1o _ (by omega)]; exact hdone w (by omega)
    · intro p hp hpw
      rw [Mem.get_set_other _ _ _ _ (by omega), hM1o _ (hpw v (by omega))]
      exact hfr p hp (fun w hw => hpw w (by omega))
  · sdbrn [e6, e7, e8, e9, e10, e11, e12, e13, e14, s6, s7, s8, s9, s10, s14, hc]
    have eV : v = V := by omega
    subst eV
    exact hk _ M (by simp only [DEnv]; dnrm [e6, e7, e8, e9, e10, e11, e12, e13, e14, and_self]) hS0' s12 s13 sN hdone hfr mo hDM hA h24

set_option maxHeartbeats 2000000 in
/-- One round of the `count` loop: blocks 41 … 126. -/
theorem at41_safe {N V Q D0 S0 c : Nat} {k : Cont} {D : Config → Mon → Prop} {E : Env} {M : Mem}
    {mo : Mon}
    (hN : 2147483648 ≤ N) (hV1 : 1 ≤ V) (hV : V ≤ 23169) (hQ : Q ≤ 536802561) (hVQ : V ≤ Q) (hD0 : D0 = 4 * Q) (hS0 : S0 = D0 + 4 * V) (hVQ' : V * V = Q) (hc : c < V) (hE : DEnv E N) (hS : DS M N V D0 S0) (s12 : M.get (N + 24) = c)
    (sN : N + 36 ≤ M.next)
    (hDb : ∀ w, w < V → M.get (4 * w + D0) ≤ 2147483647)
    (hex : ∃ w, w < V ∧ M.get (4 * w + S0) = 0)
    (hdu : ∀ u, u < V → M.get (4 * u + D0) ≠ 2147483647 → M.get (4 * u + D0) ≤ 1073741824)
    (hG : ∀ a b, a < V → b < V → M.get (4 * (a * V + b)) ≤ 1000)
    (hDM : DMon mo N) (hA : DArr mo V Q D0 S0) (h24 : Mon.Ok mo (N + 24))
    (hk : ∀ u E' M' mo', u < V → M.get (4 * u + S0) = 0 →
      (∀ w, w < V → M.get (4 * w + S0) = 0 → M.get (4 * u + D0) ≤ M.get (4 * w + D0)) →
      DEnv E' N → DS M' N V D0 S0 → M'.get (N + 24) = c + 1 → N + 36 ≤ M'.next →
      (∀ w, w < V → M'.get (4 * w + S0) = if w = u then 1 else M.get (4 * w + S0)) →
      (∀ w, w < V → M'.get (4 * w + D0) = relaxF (fun a b => M.get (4 * (a * V + b)))
        (fun v => M.get (4 * v + D0)) (fun w => if w = u then 1 else M.get (4 * w + S0)) u w) →
      (∀ a b, a < V → b < V → M'.get (4 * (a * V + b)) = M.get (4 * (a * V + b))) →
      DMon mo' N → DArr mo' V Q D0 S0 → Mon.Ok mo' (N + 24) →
      SReach projectM (blkCfg "dijkstra" dijkstraF "36" (some "126") E' M' k) mo' D) :
    SReach projectM (blkCfg "dijkstra" dijkstraF "41" (some "36") E M k) mo D := by
  obtain ⟨e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ := hE
  obtain ⟨s6, s7, s8, s9, s10⟩ := hS
  -- monitor-transfer bounds, proved while the context is small (a late
  -- `omega` over the stepped environment took minutes)
  have bQ : 4 * Q ≤ D0 := by omega
  have bDS : D0 + 4 * V ≤ S0 := by omega
  have bSM : S0 + 4 * V ≤ M.next := by omega
  have bS36 : S0 + 4 * V ≤ N + 36 := by omega
  have b24M : N + 24 + accessBytes ≤ M.next := by simp only [accessBytes]; omega
  have b24 : N + 24 + accessBytes ≤ N + 36 := by simp only [accessBytes]; omega
  obtain ⟨_, ⟨l7, i7⟩, ⟨l8, i8⟩, _, ⟨l10, i10⟩, _, _, _, _⟩ := id hDM
  sdrunI [e6, e7, e8, e9, e10, e11, e12, e13, e14, s6, s7, s8, s9, s10, s12, l7, i7, l8, i8, l10, i10]
  apply md_call_safe (by dnrm [e7, s7]) (by dnrm [e8, s8]) (by dnrm [e10, s10]) (by omega) hV
    (by omega) (by omega) hDb hex (fun w hw => hA.2 w hw)
  intro M1 mo1 u hn1 hfr1 hu hSu hmin hLe1
  have hDM1 : DMon mo1 N := DMon.of_le hDM hLe1 sN
  have hA1 : DArr mo1 V Q D0 S0 := DArr.of_le hA hLe1 bQ bSM bDS
  have h241 : Mon.Ok mo1 (N + 24) := Mon.Ok.of_le h24 hLe1 b24M
  obtain ⟨_, _, ⟨m8l, m8i⟩, _, _, _, _, m13, m14⟩ := id hDM1
  obtain ⟨_, ⟨sul, _⟩⟩ := hA1.2 u hu
  have g : ∀ p, p < N + 36 → M1.get p = M.get p := fun p hp => hfr1 p (by omega)
  have t6 := g N (by omega); have t7 := g (N + 4) (by omega); have t8 := g (N + 8) (by omega)
  have t9 := g (N + 12) (by omega); have t10 := g (N + 16) (by omega)
  have t12 := g (N + 24) (by omega)
  rw [s6] at t6; rw [s7] at t7; rw [s8] at t8; rw [s9] at t9; rw [s10] at t10; rw [s12] at t12
  sdrunI [e6, e7, e8, e9, e10, e11, e12, e13, e14, t6, t7, t8, t9, t10, t12, m8l, m8i, m13, m14, sul]
  sdstp
  try dsimp only
  obtain ⟨r1, r2, r3⟩ := m0r_reads hN hV1 hV hQ hVQ hD0 hS0 hVQ' hu g
  refine relax_loop_safe (c := c) (M0 := M0r M1 N S0 u)
    hN hV1 hV hQ hVQ hD0 hS0 hVQ' hu (by rw [r1 u hu, ite_eq_left rfl]; omega)
    (fun w hw => by rw [r2 w hw]; exact hDb w hw)
    (by rw [r2 u hu]; exact hdu u hu) (fun w hw => by rw [r3 u w hu hw]; exact hG u w hu hw)
    (V - 0) 0 _ _ _ (some "41") rfl ?_
    (DMon.of_le (n := N + 36) hDM1 (by monle) (Nat.le_refl _))
    (DArr.of_le (n := N + 36) hA1 (by monle) bQ bS36 bDS)
    (Mon.Ok.of_le (n := N + 36) h241 (by monle) b24)
    ⟨by covers [m13], by covers []⟩ ⟨by covers [m14], by covers []⟩
    ?_ ?_ ?_ ?_ (by omega) rfl
    (fun w hw => by omega) (fun p _ _ => rfl) ?_
  · simp only [DEnv]; dnrm [e6, e7, e8, e9, e10, e11, e12, e13, e14, and_self]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (dnrm [M0r, t6, t7, t8, t9, t10])
  · dnrm [M0r, t12]
  · dnrm [M0r]
  · dnrm [M0r]
  intro E' M' hE' hS' s12' s13' hn' hrel hfr' mo2 hDM2 hA2 h242
  obtain ⟨f6, f7, f8, f9, f10, f11, f12, f13, f14⟩ := hE'
  obtain ⟨u6, u7, u8, u9, u10⟩ := hS'
  obtain ⟨c24l, c24i⟩ := id h242
  sdstp
  sdrunI [f6, f7, f8, f9, f10, f11, f12, f13, f14, u6, u7, u8, u9, u10, s12', c24l, c24i]
  sdstp
  try dsimp only
  refine hk u _ (Mem.set M' (N + 24) (c + 1)) _ hu hSu hmin ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (DMon.of_le (n := N + 36) hDM2 (by monle) (Nat.le_refl _))
    (DArr.of_le (n := N + 36) hA2 (by monle) bQ bS36 bDS)
    ⟨by covers [c24l], by covers []⟩
  · simp only [DEnv]; dnrm [f6, f7, f8, f9, f10, f11, f12, f13, f14, and_self]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dnrm [u6, u7, u8, u9, u10]
  · exact Mem.get_set_same _ _ _
  · exact Nat.le_trans sN (round_facts hN hV1 hV hQ hVQ hD0 hS0 hVQ' hu g hn1 hn' hrel hfr').1
  · exact (round_facts hN hV1 hV hQ hVQ hD0 hS0 hVQ' hu g hn1 hn' hrel hfr').2.1
  · exact (round_facts hN hV1 hV hQ hVQ hD0 hS0 hVQ' hu g hn1 hn' hrel hfr').2.2.1
  · exact (round_facts hN hV1 hV hQ hVQ hD0 hS0 hVQ' hu g hn1 hn' hrel hfr').2.2.2

theorem main_loop_safe {N V Q D0 S0 : Nat} {m₀ : Mem} {δ : Nat → Nat} {k : Cont} {D : Config → Mon → Prop}
    (hN : 2147483648 ≤ N) (hV1 : 1 ≤ V) (hV : V ≤ 23169) (hQ : Q ≤ 536802561) (hVQ : V ≤ Q) (hD0 : D0 = 4 * Q) (hS0 : S0 = D0 + 4 * V) (hVQ' : V * V = Q)
    (hW0 : ∀ u v, Wv m₀ V u v > 0 → u < V ∧ v < V) (hW1 : ∀ u v, Wv m₀ V u v ≤ 1000)
    (hδ : ∀ v, v < V → IsDist (Wv m₀ V) 0 v (δ v)) :
    ∀ n c E M mo prev, (V - 1) - c = n → c ≤ V - 1 → DEnv E N → DMon mo N →
      DArr mo V Q D0 S0 → Mon.Ok mo (N + 24) → DS M N V D0 S0 →
      M.get (N + 24) = c → N + 36 ≤ M.next →
      (∀ u v, u < V → v < V → M.get (4 * (u * V + v)) = m₀.get (4 * (V * u + v))) →
      DInv (Wv m₀ V) δ V (fun v => M.get (4 * v + D0)) (fun v => M.get (4 * v + S0)) c →
      (∀ E' M' mo', DInv (Wv m₀ V) δ V (fun v => M'.get (4 * v + D0)) (fun v => M'.get (4 * v + S0))
          (V - 1) →
        SReach projectM (blkCfg "dijkstra" dijkstraF "129" (some "36") E' M' k) mo' D) →
      SReach projectM (blkCfg "dijkstra" dijkstraF "36" prev E M k) mo D := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro c E M mo prev hn hcV E0 hDM hA h24 hS s12 sN hgr hI hk
  obtain ⟨_, _, _, _, ⟨l10, i10⟩, _, _, _, _⟩ := id hDM
  obtain ⟨l12, i12⟩ := id h24
  have hE0 := E0
  have hS0' := hS
  obtain ⟨e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ := E0
  obtain ⟨s6, s7, s8, s9, s10⟩ := hS
  have J2 := hI.2.1
  have J6 := hI.2.2.2.2.2.1
  have hgW : ∀ a b, a < V → b < V → M.get (4 * (a * V + b)) = Wv m₀ V a b := by
    intro a b ha hb; rw [hgr a b ha hb]; unfold Wv; rw [ite_eq_left ⟨ha, hb⟩]
  sdrunI [e6, e7, e8, e9, e10, e11, e12, e13, e14, s6, s7, s8, s9, s10, s12, l10, i10, l12, i12]
  by_cases hc : c < V - 1
  · sdbrn [e6, e7, e8, e9, e10, e11, e12, e13, e14, s6, s7, s8, s9, s10, s12, hc]
    refine at41_safe hN hV1 hV hQ hVQ hD0 hS0 hVQ' (by omega) ?_ hS0' s12 sN ?_ ?_ ?_ ?_ hDM hA h24 ?_
    · simp only [DEnv]; dnrm [e6, e7, e8, e9, e10, e11, e12, e13, e14, and_self]
    · intro w hw; rcases J6 w hw with h | h
      · simp only at h; omega
      · simp only at h; omega
    · obtain ⟨w, hw, hpw⟩ := countP_exists (fun v => M.get (4 * v + S0) != 0) V
        (by simp only at J2; omega)
      exact ⟨w, hw, by simpa using hpw⟩
    · intro u hu h; rcases J6 u hu with h' | h'
      · exact absurd h' h
      · simp only at h'; omega
    · intro a b ha hb; rw [hgW a b ha hb]; exact hW1 a b
    intro u E' M' mo' hu hSu hmin hE' hS' s12' sN' hSp hDp hgr' hDM' hA' h24'
    refine ih ((V - 1) - (c + 1)) (by omega) (c + 1) E' M' mo' (some "126") rfl (by omega) hE'
      hDM' hA' h24' hS' s12'
      sN' (fun a b ha hb => by rw [hgr' a b ha hb]; exact hgr a b ha hb) ?_ hk
    refine dinv_congr (by omega) (dinv_step ⟨hV1, hV⟩ hW0 hW1 hδ hI hu hSu hmin) ?_
      (fun v hv => hSp v hv)
    intro v hv
    show M'.get (4 * v + D0) = _
    rw [hDp v hv]
    unfold relaxF
    simp only
    rw [hgW u v hu hv]
  · sdbrn [e6, e7, e8, e9, e10, e11, e12, e13, e14, s6, s7, s8, s9, s10, s12, hc]
    have : c = V - 1 := by omega
    subst this
    exact hk _ M mo hI

set_option maxHeartbeats 2000000 in
theorem dijkstra_reach_safe (V Q D0 S0 : Nat) (m₀ : Mem) (mo : Mon) (hN : 2147483648 ≤ m₀.next) (hV1 : 1 ≤ V)
    (hV : V ≤ 23169) (hVQ' : V * V = Q) (hD0 : D0 = 4 * Q) (hS0 : S0 = D0 + 4 * V) {δ : Nat → Nat}
    (hW0 : ∀ u v, Wv m₀ V u v > 0 → u < V ∧ v < V) (hW1 : ∀ u v, Wv m₀ V u v ≤ 1000)
    (hδ : ∀ v, v < V → IsDist (Wv m₀ V) 0 v (δ v)) (hA : DArr mo V Q D0 S0) :
    SReach projectM (blkCfg "dijkstra" dijkstraF "0" none
      [("0", 0), ("1", D0), ("2", S0), ("3", 0), ("4", V)] m₀ Cont.top) mo
      (SFinQ projectM 0 (fun m' => ∀ v, v < V → m'.get (4 * v + D0) = δ v)) := by
  have hQ : Q ≤ 536802561 := by
    have := Nat.mul_le_mul hV hV; omega
  have hVQ : V ≤ Q := by
    have := Nat.mul_le_mul_right V hV1; omega
  have bQ : 4 * Q ≤ D0 := by omega
  have bDS : D0 + 4 * V ≤ S0 := by omega
  have bS : S0 + 4 * V ≤ m₀.next + 36 := by omega
  sdrunI []
  sdstp
  refine init_loop_safe (m0 := m₀) hN hV1 hV hQ hVQ hD0 hS0 (V - 0) 0 _ _ _ (some "0") rfl ?_ ?_
    (DArr.of_le (n := m₀.next + 36) hA (by monle) bQ bS bDS) ?_
    (by dnrm []) (by omega) (by dnrm []) (fun w hw => by omega) (fun p hp _ => by dnrm []) ?_
  · simp only [DEnv]; dnrm [and_self]
  · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> covers []
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dnrm []
  intro E' M' hE' hS' sN' hdone hfr mo1 hDM1 hA1
  obtain ⟨_, ⟨l7, i7⟩, _, ⟨l9, i9⟩, _, _, l12, _, _⟩ := id hDM1
  have hd0 : mo1.live.covers D0 accessBytes = true := by
    have := (hA1.2 0 (by omega)).1.1; simpa using this
  obtain ⟨e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ := hE'
  obtain ⟨s6, s7, s8, s9, s10⟩ := hS'
  sdrunI [e6, e7, e8, e9, e10, e11, e12, e13, e14, s6, s7, s8, s9, s10, Nat.mul_zero, Nat.zero_add,
    l7, i7, l9, i9, l12, hd0]
  sdstp
  try dsimp only
  refine main_loop_safe (m₀ := m₀) hN hV1 hV hQ hVQ hD0 hS0 hVQ' hW0 hW1 hδ ((V - 1) - 0) 0 _ _ _
    (some "31") rfl (by omega) ?_
    (DMon.of_le (n := m₀.next + 36) hDM1 (by monle) (Nat.le_refl _))
    (DArr.of_le (n := m₀.next + 36) hA1 (by monle) bQ bS bDS)
    ⟨by covers [l12], by covers []⟩ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [DEnv]; dnrm [e6, e7, e8, e9, e10, e11, e12, e13, e14, and_self]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dnrm [s6, s7, s8, s9, s10]
  · exact Mem.get_set_same _ _ _
  · simp only [Mem.next_set]; omega
  · intro u v hu hv
    have := gidx hu hv hVQ'
    rw [Mem.get_set_other _ (m₀.next + 24) (4 * (u * V + v)) 0 (by omega),
      Mem.get_set_other _ D0 (4 * (u * V + v)) 0 (by omega),
      hfr (4 * (u * V + v)) (by omega) (fun w _ => ⟨by omega, by omega⟩), Nat.mul_comm u V]
  · apply dinv_init ⟨hV1, hV⟩ hW0 hW1 hδ
    · intro v hv
      show (Mem.set (Mem.set M' D0 0) (m₀.next + 24) 0).get (4 * v + S0) = 0
      rw [Mem.get_set_other _ _ _ _ (by omega), Mem.get_set_other _ _ _ _ (by omega)]
      exact (hdone v hv).2
    · intro v hv
      show (Mem.set (Mem.set M' D0 0) (m₀.next + 24) 0).get (4 * v + D0) = _
      rw [Mem.get_set_other _ _ _ _ (by omega)]
      by_cases h0 : v = 0
      · subst h0; rw [ite_eq_left rfl, show 4 * 0 + D0 = D0 by omega]; exact Mem.get_set_same _ _ _
      · rw [ite_eq_right h0, Mem.get_set_other _ _ _ _ (by omega)]; exact (hdone v hv).1
  intro E2 M2 mo2 hI
  dnrm []
  exact SReach.retv_topQ (dinv_final ⟨hV1, hV⟩ hW0 hW1 hδ hV1 hI)


end DijP

namespace C2Lean.Dijkstra
open Ll Spec _root_.Dijkstra DijP

/-- The audited Safe32 spec: the three arrays declared `valid`. -/
theorem dijkstra_cspec : dijkstra_cspec_type := by
  intro g d s src V m₀ hpre
  obtain ⟨hval, hV1, hsrc, hg, hd, hs, hG⟩ := hpre
  subst hg; subst hsrc; subst hd; subst hs
  have hV := dij_V_of_valid hval
  obtain ⟨hW, hreach⟩ := hG
  let δ : Nat → Nat := fun v => if h : v < V then Classical.choose (hreach v h) else 0
  have hδ : ∀ v, v < V → IsDist (Wv m₀ V) 0 v (δ v) := by
    intro v hv
    show IsDist (Wv m₀ V) 0 v (if h : v < V then Classical.choose (hreach v h) else 0)
    rw [dite_eq_left hv]; exact Classical.choose_spec (hreach v hv)
  have hW0 : ∀ u v, Wv m₀ V u v > 0 → u < V ∧ v < V := fun u v h => Wv_pos h
  have hW1 : ∀ u v, Wv m₀ V u v ≤ 1000 := by
    intro u v
    by_cases h : u < V ∧ v < V
    · exact hW u v h.1 h.2
    · unfold Wv; rw [ite_eq_right h]; omega
  -- the three declared regions, as the monitor starts
  have e : 4 * V * V = 4 * (V * V) := Nat.mul_assoc 4 V V
  have hVV : V * V ≤ 536802561 := by have := Nat.mul_le_mul hV hV; omega
  let R : Ranges := [(0, 4 * V * V), (4 * V * V, 4 * V), (4 * V * V + 4 * V, 4 * V)] ++ projectGR
  have okR : ∀ p, (∃ r ∈ R, r.1 ≤ p ∧ p + 4 ≤ r.1 + r.2) → Mon.Ok ⟨R, R⟩ p := by
    intro p ⟨r, hr, h1, h2⟩
    exact ⟨Ranges.covers_of_mem hr h1 (by simp only [accessBytes]; omega),
           Ranges.covers_of_mem hr h1 (by simp only [accessBytes]; omega)⟩
  have hA : DArr ⟨R, R⟩ V (V * V) (4 * V * V) (4 * V * V + 4 * V) := by
    refine ⟨fun i hi => okR _ ⟨(0, 4 * V * V), by simp [R], by omega, by omega⟩,
      fun w hw => ⟨okR _ ⟨(4 * V * V, 4 * V), by simp [R], by omega, by omega⟩,
                   okR _ ⟨(4 * V * V + 4 * V, 4 * V), by simp [R], by omega, by omega⟩⟩⟩
  obtain ⟨n, m', hrun, hdist⟩ :=
    (dijkstra_reach_safe V (V * V) (4 * V * V) (4 * V * V + 4 * V) m₀.atStart ⟨R, R⟩
      (by simp [Mem.next_atStart, FRAME0_val]) hV1 hV rfl
      (Nat.mul_assoc 4 V V) rfl hW0 hW1 hδ hA).toRunQ
  refine ⟨n, 0, m', hrun, ?_⟩
  show ∀ v, v < V → IsDist (Wv m₀ V) 0 v (m'.get (4 * V * V + 4 * v))
  intro v hv
  rw [Nat.add_comm, hdist v hv]
  exact hδ v hv

end C2Lean.Dijkstra
