import C2Lean.Programs
import Proofs.Reach

/-!
# `xtea_cspec` — decrypt undoes encrypt, for every key and every block

`xtea.c` is compiled at `-O1`: clang inlines `encrypt` and `decrypt` into
`xtea`, and both 32-round loops keep their whole state (`v0`, `v1`, `sum`,
counter, key words) in registers.  The proof therefore splits cleanly:

1. **Pure math (§1–§2).**  `F`/`encR`/`decR` mirror `xteaF` instruction by
   instruction (same `evBin` calls, same operand order), so the machine's
   register values are *syntactically* these functions.  `decR_encR` is the
   one arithmetic fact (`(x + y) - x = y` mod 2^32, for `y` a word);
   `sumD_eq` checks by `decide` that decrypt's sum schedule is encrypt's,
   reversed; `xtea_roundtrip` composes 32 rounds.
2. **Machine (§3).**  One loop lemma per loop (`enc_loop`, `dec_loop`),
   stated at the loop header *after* its four `phi`s, so the first trip
   (arriving from the entry block) and every later trip (from the latch)
   use the same lemma.  Each is induction on the remaining trip count with a
   continuation hypothesis for the exit block, following `TEMPLATE.md`.
3. **Assembly (`xtea_cspec`).**  Entry block → `enc_loop` → block `37`
   (stores the ciphertext, then *reloads* the key — this is where the
   `v`/`k` disjointness precondition is used) → `dec_loop` → block `66`
   (stores the plaintext) → `ret void`.

The stepping never evaluates `evBin`: the local `xs` simp set only resolves
register reads through `Env.set` chains, which keeps every value in the
shape of `F`/`encR`/`decR` and every iteration cheap (~2 s per loop lemma).
-/

set_option maxRecDepth 100000

namespace C2Lean.Xtea
open Ll

/-! ## 1. Pure round functions, mirroring `xteaF` instruction by instruction -/

/-- The Feistel mixing function, exactly as the IR computes it
    (`((x << 4) + ka) ^ (x + s) ^ ((x >> 5) + kb)`, operand order as in the IR). -/
def F (ka kb x s : Nat) : Nat :=
  evBin .xor (evBin .xor (evBin .add (evBin .shl x 4) ka) (evBin .add x s))
    (evBin .add (evBin .lshr x 5) kb)

/-- One encrypt round with sum `s` on `(v0, v1)`. -/
def encR (k0 k1 k2 k3 s : Nat) (v : Nat × Nat) : Nat × Nat :=
  let a := evBin .add (F k0 k1 v.2 s) v.1
  (a, evBin .add (F k2 k3 a s) v.2)

/-- One decrypt round with sum `t` on `(v0, v1)`. -/
def decR (k0 k1 k2 k3 t : Nat) (v : Nat × Nat) : Nat × Nat :=
  let b := evBin .sub v.2 (F k2 k3 v.1 t)
  (evBin .sub v.1 (F k0 k1 b t), b)

theorem w32_lt (z : Int) : w32 z < 4294967296 := by
  unfold w32 MOD; omega

theorem sub_add_cancel (x y : Nat) (hy : y < 4294967296) :
    evBin .sub (evBin .add x y) x = y := by
  simp only [evBin, w32, MOD]; omega

theorem decR_encR (k0 k1 k2 k3 s : Nat) (v : Nat × Nat)
    (h0 : v.1 < 4294967296) (h1 : v.2 < 4294967296) :
    decR k0 k1 k2 k3 s (encR k0 k1 k2 k3 s v) = v := by
  obtain ⟨v0, v1⟩ := v
  simp only [decR, encR] at *
  rw [sub_add_cancel _ _ h1, sub_add_cancel _ _ h0]

/-! ## 2. The sum schedules and the 32-round composition -/

/-- Encrypt's `sum` before round `i` (register `15`): `0, δ, 2δ, …` mod 2^32. -/
def sumE : Nat → Nat
  | 0 => 0
  | i + 1 => evBin .add (sumE i) 2654435769

/-- Decrypt's `sum` before round `j` (register `44`): starts at `31δ`,
    steps by `+(2^32 - δ)`. -/
def sumD : Nat → Nat
  | 0 => 683130215
  | j + 1 => evBin .add (sumD j) 1640531527

theorem sumD_eq : ∀ j, j < 32 → sumD j = sumE (31 - j) := by decide

def encIter (k0 k1 k2 k3 : Nat) : Nat → Nat × Nat → Nat × Nat
  | 0, v => v
  | i + 1, v => encR k0 k1 k2 k3 (sumE i) (encIter k0 k1 k2 k3 i v)

def decIter (k0 k1 k2 k3 : Nat) : Nat → Nat × Nat → Nat × Nat
  | 0, v => v
  | j + 1, v => decR k0 k1 k2 k3 (sumD j) (decIter k0 k1 k2 k3 j v)

theorem encIter_lt (k0 k1 k2 k3 : Nat) (v : Nat × Nat)
    (h0 : v.1 < 4294967296) (h1 : v.2 < 4294967296) :
    ∀ i, (encIter k0 k1 k2 k3 i v).1 < 4294967296 ∧
         (encIter k0 k1 k2 k3 i v).2 < 4294967296
  | 0 => ⟨h0, h1⟩
  | _ + 1 => by simp only [encIter, encR, evBin]; exact ⟨w32_lt _, w32_lt _⟩

theorem decIter_encIter (k0 k1 k2 k3 : Nat) (v : Nat × Nat)
    (h0 : v.1 < 4294967296) (h1 : v.2 < 4294967296) :
    ∀ j, j ≤ 32 → decIter k0 k1 k2 k3 j (encIter k0 k1 k2 k3 32 v) =
      encIter k0 k1 k2 k3 (32 - j) v := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    rw [decIter, ih (by omega), sumD_eq j (by omega)]
    obtain ⟨b0, b1⟩ := encIter_lt k0 k1 k2 k3 v h0 h1 (31 - j)
    rw [show 32 - j = (31 - j) + 1 by omega, encIter, decR_encR _ _ _ _ _ _ b0 b1]
    congr 1; omega

/-- **XTEA correctness (pure):** 32 decrypt rounds undo 32 encrypt rounds,
    for every key and every in-range block. -/
theorem xtea_roundtrip (k0 k1 k2 k3 : Nat) (v : Nat × Nat)
    (h0 : v.1 < 4294967296) (h1 : v.2 < 4294967296) :
    decIter k0 k1 k2 k3 32 (encIter k0 k1 k2 k3 32 v) = v :=
  decIter_encIter k0 k1 k2 k3 v h0 h1 32 (Nat.le_refl _)


/-! ## 3. Machine side: register facts and the configuration after the phis -/

/-- Loop-invariant register facts: pointers and the four key words. -/
def KeyF (E : Env) (cv ck k0 k1 k2 k3 : Nat) : Prop :=
  Env.get E "0" = cv ∧ Env.get E "4" = cv + 4 ∧ Env.get E "1" = ck ∧
  Env.get E "7" = ck + 4 ∧ Env.get E "9" = ck + 8 ∧ Env.get E "11" = ck + 12 ∧
  Env.get E "6" = k0 ∧ Env.get E "8" = k1 ∧ Env.get E "10" = k2 ∧ Env.get E "12" = k3

/-- Block `lbl` of `xtea`, positioned after its four header `phi`s. -/
def afterPhi (lbl : String) (prev : Option String) (E : Env) (M : Mem) (k : Cont) : Config :=
  match xteaF.blocks.lookup lbl with
  | some (is, t) => ⟨"xtea", lbl, prev, is.drop 4, t, E, M, k⟩
  | none => ⟨"xtea", lbl, prev, [], Term.retv, E, M, k⟩

/-- Register-resolution simp set: rewrites register reads through `Env.set`
    chains, but leaves `evBin` folded so values keep the shape of `F`/`encR`. -/
syntax "xs" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| xs $[[$xs,*]]?) => do
    let xs := xs.map (·.getElems) |>.getD #[]
    `(tactic| simp only [evOperand, Env.get_set', String.reduceEq, ite_true, ite_false,
        reduceIte, $xs,*])

/-- Phase 1 side condition for a flagged `add` (`nsw`/`nuw`): no UB when the
    exact sum stays below `2^31` (then neither signed nor unsigned overflow). -/
theorem binUB_add_ok {nsw nuw : Bool} {a b : Nat} (h : a + b < 2147483648) :
    binUB .add nsw nuw a b = false := by
  simp only [binUB, sovf32, sgn_id a (by omega), sgn_id b (by omega)]
  cases nsw <;> cases nuw <;> simp <;> omega

/-- Step every non-call, non-terminator instruction, normalizing after each. -/
syntax "xstep" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| xstep $[[$xs,*]]?) => do
    let xs := xs.map (·.getElems) |>.getD #[]
    `(tactic| repeat ((apply Reach.step_i rfl; · first | (apply stepOne_bin; first | ((with_reducible show binUB _ false false _ _ = false); rfl) | (apply binUB_add_ok; xs [$xs,*]; omega)) | apply stepOne_icmp | apply stepOne_load | apply stepOne_store | apply stepOne_select | apply stepOne_gep | apply stepOne_alloca); try xs [$xs,*]))

theorem add1 (i : Nat) (h : i < 4294967295) : evBin .add i 1 = i + 1 := by
  simp only [evBin, w32, MOD]; omega

set_option maxHeartbeats 4000000 in
theorem enc_loop (cv ck k0 k1 k2 k3 : Nat) (v : Nat × Nat) (M : Mem) (k : Cont)
    (D : Config → Prop)
    (hk : ∀ E', KeyF E' cv ck k0 k1 k2 k3 →
      Env.get E' "25" = (encIter k0 k1 k2 k3 32 v).1 →
      Env.get E' "33" = (encIter k0 k1 k2 k3 32 v).2 →
      Reach projectM (blkCfg "xtea" xteaF "37" (some "13") E' M k) D) :
    ∀ t i (E : Env) (prev : Option String), i + t = 32 → 0 < t →
      KeyF E cv ck k0 k1 k2 k3 → Env.get E "14" = i → Env.get E "15" = sumE i →
      Env.get E "17" = (encIter k0 k1 k2 k3 i v).1 →
      Env.get E "16" = (encIter k0 k1 k2 k3 i v).2 →
      Reach projectM (afterPhi "13" prev E M k) D := by
  intro t
  induction t with
  | zero => intros; omega
  | succ t ih =>
    intro i E prev hit _ hK h14 h15 h17 h16
    obtain ⟨e0, e4, e1, e7, e9, e11, e6, e8, e10, e12⟩ := hK
    xstep [e0, e4, e1, e7, e9, e11, e6, e8, e10, e12, h14, h15, h16, h17]
    have hi : evBin .add i 1 = i + 1 := add1 i (by omega)
    by_cases hex : i + 1 = 32
    · refine Reach.br_t ?_ rfl ?_
      · xs [hi]; simp [evRel, hex]
      · refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_
        all_goals try (xs [e0, e4, e1, e7, e9, e11, e6, e8, e10, e12]; done)
        all_goals (rw [← hex]; xs [encIter, encR, F])
    · refine Reach.br_f ?_ rfl ?_
      · xs [hi]; simp [evRel]; omega
      · iterate 4 (apply Reach.step_i rfl; · rfl)
        xs
        refine ih (i + 1) _ (some "13") (by omega) (by omega)
          ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_
        all_goals try (xs [e0, e4, e1, e7, e9, e11, e6, e8, e10, e12]; done)
        · xs [hi]
        · xs [sumE]
        all_goals xs [encIter, encR, F]

/-- Decrypt-loop register facts: the block pointer and the reloaded key
    (block `37` reloads `k[2], k[3], k[0], k[1]` into `38..41`). -/
def DecF (E : Env) (cv k0 k1 k2 k3 : Nat) : Prop :=
  Env.get E "0" = cv ∧ Env.get E "4" = cv + 4 ∧
  Env.get E "38" = k2 ∧ Env.get E "39" = k3 ∧ Env.get E "40" = k0 ∧ Env.get E "41" = k1

set_option maxHeartbeats 4000000 in
theorem dec_loop (cv k0 k1 k2 k3 : Nat) (w : Nat × Nat) (M : Mem) (k : Cont)
    (D : Config → Prop)
    (hk : ∀ E', DecF E' cv k0 k1 k2 k3 →
      Env.get E' "62" = (decIter k0 k1 k2 k3 32 w).1 →
      Env.get E' "54" = (decIter k0 k1 k2 k3 32 w).2 →
      Reach projectM (blkCfg "xtea" xteaF "66" (some "42") E' M k) D) :
    ∀ t j (E : Env) (prev : Option String), j + t = 32 → 0 < t →
      DecF E cv k0 k1 k2 k3 → Env.get E "43" = j → Env.get E "44" = sumD j →
      Env.get E "46" = (decIter k0 k1 k2 k3 j w).1 →
      Env.get E "45" = (decIter k0 k1 k2 k3 j w).2 →
      Reach projectM (afterPhi "42" prev E M k) D := by
  intro t
  induction t with
  | zero => intros; omega
  | succ t ih =>
    intro j E prev hjt _ hK h43 h44 h46 h45
    obtain ⟨e0, e4, e38, e39, e40, e41⟩ := hK
    xstep [e0, e4, e38, e39, e40, e41, h43, h44, h45, h46]
    have hj : evBin .add j 1 = j + 1 := add1 j (by omega)
    by_cases hex : j + 1 = 32
    · refine Reach.br_t ?_ rfl ?_
      · xs [hj]; simp [evRel, hex]
      · refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_
        all_goals try (xs [e0, e4, e38, e39, e40, e41]; done)
        all_goals (rw [← hex]; xs [decIter, decR, F])
    · refine Reach.br_f ?_ rfl ?_
      · xs [hj]; simp [evRel]; omega
      · iterate 4 (apply Reach.step_i rfl; · rfl)
        xs
        refine ih (j + 1) _ (some "42") (by omega) (by omega)
          ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_
        all_goals try (xs [e0, e4, e38, e39, e40, e41]; done)
        · xs [hj]
        · xs [sumD]
        all_goals xs [decIter, decR, F]

theorem addw (a b : Nat) (h : a + b < 4294967296) : evBin .add a b = a + b := by
  simp only [evBin, w32, MOD]; omega

end C2Lean.Xtea

namespace C2Lean
open Ll Spec Xtea

set_option maxHeartbeats 4000000 in
theorem xtea_cspec : xtea_cspec_type := by
  intro c_v c_k m₀ hpre
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hpre
  obtain ⟨⟨⟨⟨hv, hkb⟩, hdis⟩, hb0⟩, hb1⟩ := hpre
  -- word addresses never wrap: everything lives below 1024
  have a1 : evBin .add c_v 4 = c_v + 4 := addw _ _ (by omega)
  have a2 : evBin .add c_k 4 = c_k + 4 := addw _ _ (by omega)
  have a3 : evBin .add c_k 8 = c_k + 8 := addw _ _ (by omega)
  have a4 : evBin .add c_k 12 = c_k + 12 := addw _ _ (by omega)
  -- the plaintext block and the key, as read by the entry block
  let v : Nat × Nat := (m₀.get c_v, m₀.get (c_v + 4))
  let k0 := m₀.get c_k
  let k1 := m₀.get (c_k + 4)
  let k2 := m₀.get (c_k + 8)
  let k3 := m₀.get (c_k + 12)
  let P : Config → Prop := fun d => ∃ m, stepOne projectM d = StepR.fin 0 m ∧
    m.get c_v = m₀.get c_v ∧ m.get (c_v + 4) = m₀.get (c_v + 4)
  have hR : Reach projectM
      (blkCfg "xtea" xteaF "2" none [("0", c_v), ("1", c_k)] m₀.atStart Cont.top) P := by
    -- entry block: two block loads, four key loads
    xstep [Env.get_cons, Env.get_nil, String.reduceBEq, Bool.false_eq_true, a1, a2, a3, a4,
      Mem.get_atStart]
    refine Reach.jump rfl ?_
    iterate 4 (apply Reach.step_i rfl; · rfl)
    xs [Env.get_cons, Env.get_nil, String.reduceBEq]
    refine enc_loop c_v c_k k0 k1 k2 k3 v m₀.atStart Cont.top P ?_ 32 0 _ (some "2") rfl
      (by omega) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_
    rotate_left
    all_goals try (xs [Env.get_cons, Env.get_nil, String.reduceBEq, encIter, sumE]; first | done | rfl)
    -- encrypt done: block 37 stores the ciphertext, then reloads the key
    intro E' hK h25 h33
    obtain ⟨e0, e4, e1, e7, e9, e11, e6, e8, e10, e12⟩ := hK
    xstep [e0, e4, e1, e7, e9, e11, e6, e8, e10, e12, h25, h33]
    -- the stores to v[0], v[1] cannot hit the key (v and k are disjoint)
    simp (disch := omega) only [Mem.get_set_ne', Mem.get_atStart]
    refine Reach.jump rfl ?_
    iterate 4 (apply Reach.step_i rfl; · rfl)
    xs
    refine dec_loop c_v k0 k1 k2 k3 (encIter k0 k1 k2 k3 32 v) _ Cont.top P ?_ 32 0 _
      (some "37") rfl (by omega) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_
    rotate_left
    all_goals try (xs [e0, e4, h25, h33, decIter, sumD]; first | done | with_reducible rfl)
    -- decrypt done: block 66 writes the plaintext back, then `ret void`
    intro E'' hD h62 h54
    obtain ⟨d0, d4, -, -, -, -⟩ := hD
    rw [xtea_roundtrip k0 k1 k2 k3 v hb0 hb1] at h62 h54
    xstep [d0, d4, h62, h54]
    apply Reach.done
    refine ⟨_, rfl, ?_, ?_⟩
    · simp (disch := omega) only [Mem.get_set_ne', Mem.get_set_eq']; rfl
    · simp (disch := omega) only [Mem.get_set_eq']; rfl
  -- run the derivation; fuel witness `1 + n` (see TEMPLATE.md)
  obtain ⟨n, d, ⟨m, hfin, hm0, hm1⟩, hrun⟩ := hR.runM
  refine ⟨1 + n, 0, m, ?_, ?_⟩
  · have h1 := hrun 1
    have h2 : Ll.runM 1 projectM d = Res.val 0 m := by rw [runM_succ, hfin]
    exact h1.trans h2
  · simp [getAt, hm0, hm1]

end C2Lean
