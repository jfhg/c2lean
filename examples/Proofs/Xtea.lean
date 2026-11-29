import C2Lean.Programs
import Proofs.Reach

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000000

/-!
# `xtea_cspec` — decrypt undoes encrypt, for every key and every block

At `-O1` the generated `xtea` has no calls, no stack frames and no memory
traffic inside the loops: five blocks

    "2"   load v[0], v[1], k[0..3] into registers        jump 13
    "13"  encrypt loop (4 phis: i, sum, v0, v1)          br 37 / 13
    "37"  store encrypted halves, reload keys            jump 42
    "42"  decrypt loop (4 phis: i, sum, v1, v0)          br 66 / 42
    "66"  store decrypted halves, ret

The two loops are *pure*: they never touch memory, so the whole proof is
register arithmetic.  The mathematical content is three lemmas
(`decRound_encRound` and its fold/collapse corollaries) saying one decrypt
round undoes one encrypt round; the loops are then run by induction on the
remaining trip count, exactly like `sum_cspec`.
-/

namespace C2Lean
open Ll Spec

/-! ## Modular arithmetic over `w32` -/

private theorem modNe : (MOD : Int) ≠ 0 := by
  show (4294967296 : Int) ≠ 0; omega

private theorem canon (z : Int) : 0 ≤ z % (MOD : Int) :=
  Int.emod_nonneg _ modNe

theorem w32_toNat (z : Int) : (w32 z : Int) = z % (MOD : Int) := by
  unfold w32
  rw [Int.toNat_of_nonneg (canon _)]

theorem w32_eq_of_emod_eq {z w : Int} (h : z % (MOD : Int) = w % (MOD : Int)) :
    w32 z = w32 w := by
  apply Int.ofNat_inj.mp
  rw [w32_toNat, w32_toNat, h]

theorem w32_idem (a : Int) : w32 (w32 a) = w32 a :=
  w32_eq_of_emod_eq (by rw [w32_toNat, Int.emod_emod])

theorem w32_idem_add (a : Int) (b : Nat) :
    w32 ((w32 a : Int) + (b : Int)) = w32 (a + (b : Int)) :=
  w32_eq_of_emod_eq (by
    show (((w32 a : Int) + (b : Int)) % (MOD : Int)) = ((a + (b : Int)) % (MOD : Int))
    rw [w32_toNat, Int.add_emod, Int.emod_emod, ← Int.add_emod])

theorem w32_idem_sub (a : Int) (b : Nat) :
    w32 ((w32 a : Int) - (b : Int)) = w32 (a - (b : Int)) :=
  w32_eq_of_emod_eq (by
    show (((w32 a : Int) - (b : Int)) % (MOD : Int)) = ((a - (b : Int)) % (MOD : Int))
    rw [w32_toNat, Int.sub_emod, Int.emod_emod, ← Int.sub_emod])

theorem w32_add_sub (x f : Nat) :
    w32 ((w32 (f + x) : Int) - (f : Int)) = w32 x :=
  w32_eq_of_emod_eq (by
    show ((((w32 (f + x) : Int)) - (f : Int)) % (MOD : Int)) = (((x : Int)) % (MOD : Int))
    rw [w32_toNat, Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
    congr 1
    omega)

theorem w32_lt (z : Int) : w32 z < 4294967296 := by
  have h : (w32 z : Int) < (4294967296 : Int) := by
    rw [w32_toNat]
    refine Int.emod_lt_of_pos z ?_
    show (0 : Int) < 4294967296
    omega
  exact Int.ofNat_lt.mp h

/-! ## XTEA round algebra -/

/-- The XTEA delta. -/
def DD : Nat := 2654435769

/-- The XTEA half-round, in the operand order clang emits:
    `(v<<4) + kA`, `(v + s)`, `(v>>5) + kB`, xored together. -/
def F (v s kA kB : Nat) : Nat :=
  Nat.xor (Nat.xor (w32 (w32 (Nat.shiftLeft v 4) + kA)) (w32 (v + s)))
    (w32 (Nat.shiftRight v 5 + kB))

/-- `683130215 = 31 * DD mod 2^32`, the decrypt loop's initial sum. -/
theorem hD31 : (683130215 : Nat) = w32 ((31 : Int) * DD) := by
  unfold w32 DD
  show (683130215 : Nat) = Int.toNat (((31 : Int) * 2654435769) % 4294967296)
  have h : ((31 : Int) * 2654435769) = 683130215 + 19 * 4294967296 := rfl
  have h2 : ((683130215 + 19 * 4294967296 : Int) % 4294967296) = 683130215 := by
    rw [Int.add_emod, Int.mul_emod, Int.emod_self, Int.mul_zero, Int.zero_emod,
      Int.add_zero, Int.emod_emod, Int.emod_eq_of_lt (by omega) (by omega)]
  rw [h, h2]
  rfl

/-- Literal sum bridges: `Int.reduceMul` does not fire on these forms. -/
theorem hS0 : w32 ((0 : Nat) * (2654435769 : Nat) : Int) = 0 := by
  show w32 (0 : Int) = 0; rfl
theorem hS1 : w32 ((1 : Int) * (2654435769 : Int)) = 2654435769 := by
  show w32 (2654435769 : Int) = 2654435769
  exact w32_nat 2654435769 (by omega)

theorem hsub31 : ((31 : Int) - ↑(31 : Nat)) = 0 := by decide
theorem hD31i : ((683130215 : Nat) : Int) = (w32 ((31 : Int) * DD) : Int) :=
  congrArg Int.ofNat hD31
theorem hT1 : w32 ((683130215 : Int) + 1640531527) = w32 (((31 : Int) - (1 : Int)) * DD) :=
  w32_eq_of_emod_eq (by
    show ((683130215 : Int) + 1640531527) % (MOD : Int) =
      (((31 : Int) - (1 : Int)) * DD) % (MOD : Int)
    decide)

/-- The encrypt loop's sum update: `w32 (sum_i + DD) = sum_{i+1}`. -/
theorem sum_step_enc (i : Nat) :
    w32 ((w32 ((i : Int) * DD) : Int) + (DD : Nat)) = w32 (((i : Int) + 1) * DD) := by
  rw [w32_idem_add]
  apply w32_eq_of_emod_eq
  have h : ((i : Int) * DD + (DD : Int)) = ((i : Int) + 1) * DD := by
    rw [Int.add_mul, Int.one_mul]
  rw [h]

/-- The decrypt loop's sum update: adding `2^32 - DD` subtracts `DD`. -/
theorem sum_step_dec (i : Nat) :
    w32 ((w32 (((31 : Int) - (i : Int)) * DD) : Int) + (1640531527 : Nat)) =
      w32 (((31 : Int) - ((i : Int) + 1)) * DD) := by
  rw [w32_idem_add]
  apply w32_eq_of_emod_eq
  show ((((31 : Int) - (i : Int)) * DD + (1640531527 : Int)) % (MOD : Int)) =
        (((31 : Int) - ((i : Int) + 1)) * DD % (MOD : Int))
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
  have key : ∀ (d : Int) (i : Int),
      ((31 : Int) - i) * d + 1640531527 - ((31 : Int) - (i + 1)) * d = 1640531527 + d := by
    intro d i
    rw [Int.sub_mul, Int.sub_mul, Int.add_mul, Int.one_mul]
    omega
  rw [key]
  show ((1640531527 + 2654435769 : Int) % 4294967296) = 0
  rfl

/-- One XTEA encrypt round on the pair `(v0, v1)`. -/
def encRound (k0 k1 k2 k3 s : Nat) (p : Nat × Nat) : Nat × Nat :=
  let x := w32 (F p.2 s k0 k1 + p.1)
  (x, w32 (F x s k2 k3 + p.2))

/-- One XTEA decrypt round on the pair `(v0, v1)`. -/
def decRound (k0 k1 k2 k3 s : Nat) (p : Nat × Nat) : Nat × Nat :=
  let y := w32 ((p.2 : Int) - F p.1 s k2 k3)
  (w32 ((p.1 : Int) - F y s k0 k1), y)

/-- The pair after `i` encrypt rounds starting from `(x0, y0)`. -/
def encState (k0 k1 k2 k3 x0 y0 : Nat) : Nat → Nat × Nat
  | 0 => (x0, y0)
  | i + 1 => encRound k0 k1 k2 k3 (w32 ((i : Int) * DD)) (encState k0 k1 k2 k3 x0 y0 i)

theorem encState_succ (k0 k1 k2 k3 v0 v1 i : Nat) :
    encState k0 k1 k2 k3 v0 v1 (i + 1) =
      encRound k0 k1 k2 k3 (w32 ((i : Int) * DD)) (encState k0 k1 k2 k3 v0 v1 i) := rfl

theorem encState_lt (k0 k1 k2 k3 x0 y0 i : Nat)
    (hx : x0 < 4294967296) (hy : y0 < 4294967296) :
    (encState k0 k1 k2 k3 x0 y0 i).1 < 4294967296 ∧
      (encState k0 k1 k2 k3 x0 y0 i).2 < 4294967296 := by
  induction i with
  | zero => simp only [encState]; exact ⟨hx, hy⟩
  | succ i ih =>
    simp only [encState, encRound]
    refine ⟨w32_lt _, w32_lt _⟩

/-- **Core cancellation.** One decrypt round undoes one encrypt round. -/
theorem decRound_encRound (k0 k1 k2 k3 s x y : Nat)
    (hx : x < 4294967296) (hy : y < 4294967296) :
    decRound k0 k1 k2 k3 s (encRound k0 k1 k2 k3 s (x, y)) = (x, y) := by
  have h2 : w32 ((w32 (F (w32 (F y s k0 k1 + x)) s k2 k3 + y) : Int)
      - F (w32 (F y s k0 k1 + x)) s k2 k3) = y := by
    rw [w32_add_sub, w32_nat y hy]
  simp only [encRound, decRound, h2, Prod.mk.injEq]
  exact ⟨by rw [w32_add_sub, w32_nat x hx], trivial⟩

/-- Round `i` of the decrypt loop undoes encrypt round `31 - i`. -/
theorem decRound_encState (k0 k1 k2 k3 x0 y0 : Nat)
    (hx : x0 < 4294967296) (hy : y0 < 4294967296) (i : Nat) (hi : i ≤ 31) :
    decRound k0 k1 k2 k3 (w32 (((31 : Int) - (i : Int)) * DD))
        (encState k0 k1 k2 k3 x0 y0 (32 - i)) =
      encState k0 k1 k2 k3 x0 y0 (31 - i) := by
  have h1 : 32 - i = (31 - i) + 1 := by omega
  rw [h1, encState, show ((31 - i : Nat) : Int) = (31 : Int) - (i : Int) from by omega]
  exact decRound_encRound k0 k1 k2 k3 (w32 (((31 : Int) - (i : Int)) * DD))
    ((encState k0 k1 k2 k3 x0 y0 (31 - i)).1)
    ((encState k0 k1 k2 k3 x0 y0 (31 - i)).2)
    (encState_lt k0 k1 k2 k3 x0 y0 (31 - i) hx hy |>.1)
    (encState_lt k0 k1 k2 k3 x0 y0 (31 - i) hx hy |>.2)

/-! ## Stepping macros for the `-O1` xtea corpus -/

syntax "xnrm" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| xnrm $[[$fs,*]]?) => do
    let fs := fs.map (·.getElems) |>.getD #[]
    `(tactic| nrmF [xteaF, evPhi, F, DD, encRound, decRound, Int.add_zero, Int.zero_add, w32_add,
        Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul, Nat.reduceSub,
        Nat.zero_add, Int.reduceMul, Int.reduceAdd, Int.reduceSub, Nat.reduceMod,
        beq_iff_eq] [$fs,*])

syntax "xrunI" : tactic
macro_rules
  | `(tactic| xrunI) => `(tactic| runIF [xteaF, evPhi, F, DD, encRound, decRound, Int.add_zero, Int.zero_add, w32_add,
        Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul, Nat.reduceSub,
        Nat.zero_add, Int.reduceMul, Int.reduceAdd, Int.reduceSub, Nat.reduceMod,
        beq_iff_eq])

syntax "xbrt" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| xbrt $[[$fs,*]]?) => do
    let fs := fs.map (·.getElems) |>.getD #[]
    `(tactic| brtF [xteaF, evPhi, F, DD, encRound, decRound, Int.add_zero, Int.zero_add, w32_add,
        Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul, Nat.reduceSub,
        Nat.zero_add, Int.reduceMul, Int.reduceAdd, Int.reduceSub, Nat.reduceMod,
        beq_iff_eq] [$fs,*])

syntax "xbrn" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| xbrn $[[$fs,*]]?) => do
    let fs := fs.map (·.getElems) |>.getD #[]
    `(tactic| brnF [xteaF, evPhi, F, DD, encRound, decRound, Int.add_zero, Int.zero_add, w32_add,
        Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul, Nat.reduceSub,
        Nat.zero_add, Int.reduceMul, Int.reduceAdd, Int.reduceSub, Nat.reduceMod,
        beq_iff_eq] [$fs,*])

/-- First-encrypt-trip register facts, in the machine's own shape. -/
theorem hE33_1 (c_v c_k : Nat) (m0 : Mem) :
    w32 (F (w32 (F (m0.get (c_v + 4)) 0 (m0.get c_k) (m0.get (c_k + 4)) + m0.get c_v))
        0 (m0.get (c_k + 8)) (m0.get (c_k + 12)) + m0.get (c_v + 4))
      = (encState (m0.get c_k) (m0.get (c_k + 4)) (m0.get (c_k + 8)) (m0.get (c_k + 12))
          (m0.get c_v) (m0.get (c_v + 4)) 1).2 := rfl
theorem hE25_1 (c_v c_k : Nat) (m0 : Mem) :
    w32 (F (m0.get (c_v + 4)) 0 (m0.get c_k) (m0.get (c_k + 4)) + m0.get c_v)
      = (encState (m0.get c_k) (m0.get (c_k + 4)) (m0.get (c_k + 8)) (m0.get (c_k + 12))
          (m0.get c_v) (m0.get (c_v + 4)) 1).1 := rfl
/-! ## The encrypt loop -/

/-- **Encrypt loop lemma.**  At the header of block `"13"` arriving from
    itself, the phi source registers `35/34/33/25` hold `(i, sum_i, v1_i, v0_i)`
    where `(v0_i, v1_i) = encState i`.  Induction on `t = 32 - i`. -/
theorem enc_iter (k0 k1 k2 k3 v0 v1 a0 a4 a1 a7 a9 a11 : Nat) :
    ∀ (t : Nat), 1 ≤ t →
    ∀ {i : Nat} {E : Env} {M : Mem} {k : Cont} {D : Config → Prop},
    32 = i + t →
    Env.get E "35" = i →
    Env.get E "34" = w32 ((i : Int) * DD) →
    Env.get E "33" = (encState k0 k1 k2 k3 v0 v1 i).2 →
    Env.get E "25" = (encState k0 k1 k2 k3 v0 v1 i).1 →
    Env.get E "6" = k0 → Env.get E "8" = k1 →
    Env.get E "10" = k2 → Env.get E "12" = k3 →
    Env.get E "0" = a0 → Env.get E "4" = a4 →
    Env.get E "1" = a1 → Env.get E "7" = a7 →
    Env.get E "9" = a9 → Env.get E "11" = a11 →
    (∀ (E' : Env) (M' : Mem),
        Env.get E' "0" = a0 →
        Env.get E' "4" = a4 →
        Env.get E' "1" = a1 →
        Env.get E' "7" = a7 →
        Env.get E' "9" = a9 →
        Env.get E' "11" = a11 →
        M' = M →
        Env.get E' "25" = (encState k0 k1 k2 k3 v0 v1 32).1 →
        Env.get E' "33" = (encState k0 k1 k2 k3 v0 v1 32).2 →
        Reach projectM (blkCfg "xtea" xteaF "37" (some "13") E' M' k) D) →
    Reach projectM (blkCfg "xtea" xteaF "13" (some "13") E M k) D := by
  intro t
  induction t with
  | zero => intro ht; omega
  | succ t ih =>
    intro ht i E M k D h32 hE35 hE34 hE33 hE25 hE6 hE8 hE10 hE12 hE0 hE4 hE1 hE7 hE9 hE11 hk
    by_cases hex : i = 31
    · -- exit: branch to "37"
      subst hex
      xrunI
      xbrt [hE35]
      refine hk _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · xnrm; exact hE0
      · xnrm; exact hE4
      · xnrm; exact hE1
      · xnrm; exact hE7
      · xnrm; exact hE9
      · xnrm; exact hE11
      · rfl
      · xnrm [hE35, hE34, hE33, hE25, hE6, hE8, hE10, hE12]
        rw [encState_succ k0 k1 k2 k3 v0 v1 31]; xnrm [hE35, hE34, hE33, hE25, hE6, hE8, hE10, hE12]
      · xnrm [hE35, hE34, hE33, hE25, hE6, hE8, hE10, hE12]
        rw [encState_succ k0 k1 k2 k3 v0 v1 31]; xnrm [hE35, hE34, hE33, hE25, hE6, hE8, hE10, hE12]
    · -- body: recurse with the state after one round
      xrunI
      xbrn [hex, hE35]
      refine ih (by omega) (show 32 = (i + 1) + t from by omega)
        (by xnrm [hE35, hE34, hE33, hE25, hE6, hE8, hE10, hE12])
        (by xnrm [hE35, hE34, hE33, hE25, hE6, hE8, hE10, hE12]; exact sum_step_enc i)
        (by xnrm [hE35, hE34, hE33, hE25, hE6, hE8, hE10, hE12]; rw [encState_succ k0 k1 k2 k3 v0 v1 i]; xnrm [hE35, hE34, hE33, hE25, hE6, hE8, hE10, hE12])
        (by xnrm [hE35, hE34, hE33, hE25, hE6, hE8, hE10, hE12]; rw [encState_succ k0 k1 k2 k3 v0 v1 i]; xnrm [hE35, hE34, hE33, hE25, hE6, hE8, hE10, hE12])
        (by xnrm [hE35, hE34, hE33, hE25, hE6, hE8, hE10, hE12])
        (by xnrm [hE35, hE34, hE33, hE25, hE6, hE8, hE10, hE12])
        (by xnrm [hE35, hE34, hE33, hE25, hE6, hE8, hE10, hE12])
        (by xnrm [hE35, hE34, hE33, hE25, hE6, hE8, hE10, hE12])
        (by xnrm; exact hE0) (by xnrm; exact hE4)
        (by xnrm; exact hE1) (by xnrm; exact hE7)
        (by xnrm; exact hE9) (by xnrm; exact hE11)
        hk

/-! ## The decrypt loop -/

/-- **Decrypt loop lemma.**  At the header of block `"42"` arriving from
    itself, the phi source registers `64/63/54/62` hold
    `(i, sum_i, v1_i, v0_i)` where `(v0_i, v1_i) = encState (32 - i)`:
    after `i` decrypt rounds the pair has been unwound `i` steps back
    toward the original `(v0, v1)`. -/
theorem dec_iter (k0 k1 k2 k3 v0 v1 a0 a4 : Nat)
    (hv0 : v0 < 4294967296) (hv1 : v1 < 4294967296) :
    ∀ (t : Nat), 1 ≤ t →
    ∀ {i : Nat} {E : Env} {M : Mem} {k : Cont} {D : Config → Prop},
    32 = i + t →
    Env.get E "64" = i →
    Env.get E "63" = w32 (((31 : Int) - (i : Int)) * DD) →
    Env.get E "54" = (encState k0 k1 k2 k3 v0 v1 (32 - i)).2 →
    Env.get E "62" = (encState k0 k1 k2 k3 v0 v1 (32 - i)).1 →
    Env.get E "38" = k2 → Env.get E "39" = k3 →
    Env.get E "40" = k0 → Env.get E "41" = k1 →
    Env.get E "0" = a0 → Env.get E "4" = a4 →
    (∀ (E' : Env) (M' : Mem),
        Env.get E' "0" = a0 →
        Env.get E' "4" = a4 →
        Env.get E' "62" = (encState k0 k1 k2 k3 v0 v1 0).1 →
        Env.get E' "54" = (encState k0 k1 k2 k3 v0 v1 0).2 →
        Reach projectM (blkCfg "xtea" xteaF "66" (some "42") E' M' k) D) →
    Reach projectM (blkCfg "xtea" xteaF "42" (some "42") E M k) D := by
  intro t
  induction t with
  | zero => intro ht; omega
  | succ t ih =>
    intro ht i E M k D h32 hE64 hE63 hE54 hE62 hE38 hE39 hE40 hE41 hE0 hE4 hk
    by_cases hex : i = 31
    · -- exit: branch to "66"; the last round lands on encState 0 = (v0, v1)
      subst hex
      xrunI
      xbrt [hE64]
      refine hk _ _ ?_ ?_ ?_ ?_
      · xnrm; exact hE0
      · xnrm; exact hE4
      · xnrm [hE64, hE63, hE54, hE62, hE38, hE39, hE40, hE41]
        rw [show (encState k0 k1 k2 k3 v0 v1 0).1 =
            (decRound k0 k1 k2 k3 (w32 (((31 : Int) - (31 : Int)) * DD))
              (encState k0 k1 k2 k3 v0 v1 1)).1 from
          congrArg Prod.fst ((decRound_encState k0 k1 k2 k3 v0 v1 hv0 hv1 31 (by omega)).symm)]
        rw [hsub31]
        xnrm [hE64, hE63, hE54, hE62, hE38, hE39, hE40, hE41]
      · xnrm [hE64, hE63, hE54, hE62, hE38, hE39, hE40, hE41]
        rw [show (encState k0 k1 k2 k3 v0 v1 0).2 =
            (decRound k0 k1 k2 k3 (w32 (((31 : Int) - (31 : Int)) * DD))
              (encState k0 k1 k2 k3 v0 v1 1)).2 from
          congrArg Prod.snd ((decRound_encState k0 k1 k2 k3 v0 v1 hv0 hv1 31 (by omega)).symm)]
        rw [hsub31]
        xnrm [hE64, hE63, hE54, hE62, hE38, hE39, hE40, hE41]
    · -- body: recurse; round i+1 undoes encrypt round 31-i
      xrunI
      xbrn [hex, hE64]
      refine ih (by omega) (show 32 = (i + 1) + t from by omega)
        (by xnrm [hE64, hE63, hE54, hE62, hE38, hE39, hE40, hE41])
        (by xnrm [hE64, hE63, hE54, hE62, hE38, hE39, hE40, hE41]; exact sum_step_dec i)
        (by xnrm [hE64, hE63, hE54, hE62, hE38, hE39, hE40, hE41]; rw [show (32 - (i + 1)) = (31 - i) from (by omega), ← decRound_encState k0 k1 k2 k3 v0 v1 hv0 hv1 i (by omega)]; xnrm [hE64, hE63, hE54, hE62, hE38, hE39, hE40, hE41])
        (by xnrm [hE64, hE63, hE54, hE62, hE38, hE39, hE40, hE41]; rw [show (32 - (i + 1)) = (31 - i) from (by omega), ← decRound_encState k0 k1 k2 k3 v0 v1 hv0 hv1 i (by omega)]; xnrm [hE64, hE63, hE54, hE62, hE38, hE39, hE40, hE41])
        (by xnrm [hE64, hE63, hE54, hE62, hE38, hE39, hE40, hE41])
        (by xnrm [hE64, hE63, hE54, hE62, hE38, hE39, hE40, hE41])
        (by xnrm [hE64, hE63, hE54, hE62, hE38, hE39, hE40, hE41])
        (by xnrm [hE64, hE63, hE54, hE62, hE38, hE39, hE40, hE41])
        (by xnrm; exact hE0) (by xnrm; exact hE4)
        hk

/-! ## The theorem -/

theorem xtea_cspec : xtea_cspec_type := by
  intro c_v c_k m₀ hpre
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hpre
  obtain ⟨⟨⟨⟨hvb, hkb⟩, hsep⟩, hv0⟩, hv1⟩ := hpre
  -- the v and k arrays do not overlap, in either order
  have hne : c_k ≠ c_v ∧ c_k ≠ c_v + 4 ∧ c_k + 4 ≠ c_v ∧ c_k + 4 ≠ c_v + 4 ∧
      c_k + 8 ≠ c_v ∧ c_k + 8 ≠ c_v + 4 ∧ c_k + 12 ≠ c_v ∧ c_k + 12 ≠ c_v + 4 := by
    obtain h | h := hsep
    · omega
    · omega
  obtain ⟨hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8⟩ := hne
  let P : Config → Prop := fun d =>
    ∃ (v : Nat) (m : Mem), stepOne projectM d = StepR.fin v m ∧
      m.get c_v = m₀.get c_v ∧ m.get (c_v + 4) = m₀.get (c_v + 4)
  have hR : Reach projectM
      (blkCfg "xtea" xteaF "2" none [("0", c_v), ("1", c_k)] m₀.atStart Cont.top) P := by
    -- entry block "2": load v0, v1 and the four key words; jump "13"
    xrunI
    refine Reach.jump rfl ?_
    -- first encrypt trip (from "2"): sum = 0, i = 0
    xrunI
    xbrn
    refine enc_iter (m₀.get c_k) (m₀.get (c_k + 4)) (m₀.get (c_k + 8)) (m₀.get (c_k + 12))
      (m₀.get c_v) (m₀.get (c_v + 4)) c_v (c_v + 4) c_k (c_k + 4) (c_k + 8) (c_k + 12)
      31 (by omega)
      (show 32 = 1 + 31 from rfl)
      (by xnrm) (by xnrm; exact hS1.symm)
      (by xnrm; rw [← hE33_1 c_v c_k m₀]; xnrm)
      (by xnrm; rw [← hE25_1 c_v c_k m₀]; xnrm)
      (by xnrm) (by xnrm) (by xnrm) (by xnrm)
      (by xnrm) (by xnrm) (by xnrm) (by xnrm) (by xnrm) (by xnrm)
      (by
        intro E' M' h0 h4 h1 h7 h9 h11 hmk h25 h33
        -- block "37": store the encrypted halves, reload the keys, jump "42"
        xrunI
        rw [h0, h4, h1, h7, h9, h11]
        try xnrm [hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8]
        rw [hmk]
        xnrm [hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8]
        refine Reach.jump rfl ?_
        -- first decrypt trip (from "37"): sum = 683130215, i = 0
        xrunI
        xbrn
        refine dec_iter (m₀.get c_k) (m₀.get (c_k + 4)) (m₀.get (c_k + 8)) (m₀.get (c_k + 12))
          (m₀.get c_v) (m₀.get (c_v + 4)) c_v (c_v + 4) hv0 hv1 31 (by omega)
          (show 32 = 1 + 31 from rfl)
          (by xnrm [h25, h33, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8])
          (by xnrm [h25, h33, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8]; exact hT1)
          (by xnrm [h25, h33]; rw [show (encState (m₀.get c_k) (m₀.get (c_k + 4)) (m₀.get (c_k + 8)) (m₀.get (c_k + 12)) (m₀.get c_v) (m₀.get (c_v + 4)) 31).2 = (decRound (m₀.get c_k) (m₀.get (c_k + 4)) (m₀.get (c_k + 8)) (m₀.get (c_k + 12)) (w32 ((31 : Int) * DD)) (encState (m₀.get c_k) (m₀.get (c_k + 4)) (m₀.get (c_k + 8)) (m₀.get (c_k + 12)) (m₀.get c_v) (m₀.get (c_v + 4)) 32)).2 from congrArg Prod.snd ((decRound_encState (m₀.get c_k) (m₀.get (c_k + 4)) (m₀.get (c_k + 8)) (m₀.get (c_k + 12)) (m₀.get c_v) (m₀.get (c_v + 4)) hv0 hv1 0 (by omega)).symm), hD31i]; xnrm [h25, h33, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8])
          (by xnrm [h25, h33]; rw [show (encState (m₀.get c_k) (m₀.get (c_k + 4)) (m₀.get (c_k + 8)) (m₀.get (c_k + 12)) (m₀.get c_v) (m₀.get (c_v + 4)) 31).1 = (decRound (m₀.get c_k) (m₀.get (c_k + 4)) (m₀.get (c_k + 8)) (m₀.get (c_k + 12)) (w32 ((31 : Int) * DD)) (encState (m₀.get c_k) (m₀.get (c_k + 4)) (m₀.get (c_k + 8)) (m₀.get (c_k + 12)) (m₀.get c_v) (m₀.get (c_v + 4)) 32)).1 from congrArg Prod.fst ((decRound_encState (m₀.get c_k) (m₀.get (c_k + 4)) (m₀.get (c_k + 8)) (m₀.get (c_k + 12)) (m₀.get c_v) (m₀.get (c_v + 4)) hv0 hv1 0 (by omega)).symm), hD31i]; xnrm [h25, h33, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8])
          (by xnrm [h25, h33, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8]) (by xnrm [h25, h33, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8]) (by xnrm [h25, h33, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8]) (by xnrm [h25, h33, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8])
          (by xnrm; rw [h0]) (by xnrm; rw [h4])
          (by
            intro E'' M'' h0' h4' h62 h54
            -- block "66": store the decrypted halves; ret
            xrunI
            rw [h0', h4']
            try xnrm [hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8]
            refine Reach.done _ _ ⟨0, _, rfl, ?_, ?_⟩
            · xnrm [h62, h54]; simp only [encState]
            · xnrm [h62, h54]; simp only [encState]))
  obtain ⟨n, d, ⟨v, m, hfin, hc1, hc2⟩, hrun⟩ := hR.runM
  refine ⟨1 + n, v, m, ?_, ?_⟩
  · have h1 := hrun 1
    have h2 : Ll.runM 1 projectM d = Res.val v m := by rw [runM_succ, hfin]
    exact h1.trans h2
  · simp [getAt, hc1, hc2]

end C2Lean
