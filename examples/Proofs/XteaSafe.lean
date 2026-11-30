import C2Lean.Proof.SReach
import Proofs.Xtea
set_option maxRecDepth 100000

/-!
# `xtea` under Safe32

Derived from `Proofs/Xtea.lean` by substitution (`Reach` -> `SReach`).
Both 32-round loops are register-only (no memory instruction in their
blocks), so `enc_loop_safe`/`dec_loop_safe` carry a CONSTANT monitor and
every loop step goes through `SReach.pure`.  All memory traffic is in the
entry block (block and key loads), block 37 (ciphertext stores, key
reloads) and block 66 (plaintext stores); the `covers` search finds each
access in the declared regions `valid c:v 8`, `valid c:k 16` (or in an
init mark pushed by an earlier store) without any extra facts.
-/

namespace C2Lean.Xtea
open Ll

/-- `xstep` over `SReach`: memory instructions via their flat lemmas plus
    `covers`, everything else via `SReach.pure` and the Flat32 dispatch.
    Unfolds a `blkCfg` goal first: the memory lemmas are applied
    `with_reducible`, which cannot see through it (the Flat32 `xstep`'s
    plain `apply` could). -/
syntax "sxstep" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| sxstep $[[$xs,*]]?) => do
    let xs := xs.map (·.getElems) |>.getD #[]
    `(tactic| (try simp only [blkCfg, List.lookup, xteaF, String.reduceBEq, reduceIte,
        Bool.false_eq_true]); repeat ((first
        | ((with_reducible apply SReach.load); (covers [$xs,*]); (covers [$xs,*]))
        | ((with_reducible apply SReach.store); (covers [$xs,*]))
        | (apply SReach.pure rfl; · first | (apply stepOne_bin; first | ((with_reducible show binUB _ false false _ _ = false); rfl) | (apply binUB_add_ok; xs [$xs,*]; omega)) | apply stepOne_icmp | apply stepOne_select | apply stepOne_gep)); try xs [$xs,*]))

set_option maxHeartbeats 4000000 in
theorem enc_loop_safe (cv ck k0 k1 k2 k3 : Nat) (v : Nat × Nat) (M : Mem) (k : Cont)
    (mo : Mon) (D : Config → Mon → Prop)
    (hk : ∀ E', KeyF E' cv ck k0 k1 k2 k3 →
      Env.get E' "25" = (encIter k0 k1 k2 k3 32 v).1 →
      Env.get E' "33" = (encIter k0 k1 k2 k3 32 v).2 →
      SReach projectM (blkCfg "xtea" xteaF "37" (some "13") E' M k) mo D) :
    ∀ t i (E : Env) (prev : Option String), i + t = 32 → 0 < t →
      KeyF E cv ck k0 k1 k2 k3 → Env.get E "14" = i → Env.get E "15" = sumE i →
      Env.get E "17" = (encIter k0 k1 k2 k3 i v).1 →
      Env.get E "16" = (encIter k0 k1 k2 k3 i v).2 →
      SReach projectM (afterPhi "13" prev E M k) mo D := by
  intro t
  induction t with
  | zero => intros; omega
  | succ t ih =>
    intro i E prev hit _ hK h14 h15 h17 h16
    obtain ⟨e0, e4, e1, e7, e9, e11, e6, e8, e10, e12⟩ := hK
    sxstep [e0, e4, e1, e7, e9, e11, e6, e8, e10, e12, h14, h15, h16, h17]
    have hi : evBin .add i 1 = i + 1 := add1 i (by omega)
    by_cases hex : i + 1 = 32
    · refine SReach.br_t ?_ rfl ?_
      · xs [hi]; simp [evRel, hex]
      · refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_
        all_goals try (xs [e0, e4, e1, e7, e9, e11, e6, e8, e10, e12]; done)
        all_goals (rw [← hex]; xs [encIter, encR, F])
    · refine SReach.br_f ?_ rfl ?_
      · xs [hi]; simp [evRel]; omega
      · iterate 4 (apply SReach.pure rfl; · rfl)
        xs
        refine ih (i + 1) _ (some "13") (by omega) (by omega)
          ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_
        all_goals try (xs [e0, e4, e1, e7, e9, e11, e6, e8, e10, e12]; done)
        · xs [hi]
        · xs [sumE]
        all_goals xs [encIter, encR, F]

set_option maxHeartbeats 4000000 in
theorem dec_loop_safe (cv k0 k1 k2 k3 : Nat) (w : Nat × Nat) (M : Mem) (k : Cont)
    (mo : Mon) (D : Config → Mon → Prop)
    (hk : ∀ E', DecF E' cv k0 k1 k2 k3 →
      Env.get E' "62" = (decIter k0 k1 k2 k3 32 w).1 →
      Env.get E' "54" = (decIter k0 k1 k2 k3 32 w).2 →
      SReach projectM (blkCfg "xtea" xteaF "66" (some "42") E' M k) mo D) :
    ∀ t j (E : Env) (prev : Option String), j + t = 32 → 0 < t →
      DecF E cv k0 k1 k2 k3 → Env.get E "43" = j → Env.get E "44" = sumD j →
      Env.get E "46" = (decIter k0 k1 k2 k3 j w).1 →
      Env.get E "45" = (decIter k0 k1 k2 k3 j w).2 →
      SReach projectM (afterPhi "42" prev E M k) mo D := by
  intro t
  induction t with
  | zero => intros; omega
  | succ t ih =>
    intro j E prev hjt _ hK h43 h44 h46 h45
    obtain ⟨e0, e4, e38, e39, e40, e41⟩ := hK
    sxstep [e0, e4, e38, e39, e40, e41, h43, h44, h45, h46]
    have hj : evBin .add j 1 = j + 1 := add1 j (by omega)
    by_cases hex : j + 1 = 32
    · refine SReach.br_t ?_ rfl ?_
      · xs [hj]; simp [evRel, hex]
      · refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_
        all_goals try (xs [e0, e4, e38, e39, e40, e41]; done)
        all_goals (rw [← hex]; xs [decIter, decR, F])
    · refine SReach.br_f ?_ rfl ?_
      · xs [hj]; simp [evRel]; omega
      · iterate 4 (apply SReach.pure rfl; · rfl)
        xs
        refine ih (j + 1) _ (some "42") (by omega) (by omega)
          ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_
        all_goals try (xs [e0, e4, e38, e39, e40, e41]; done)
        · xs [hj]
        · xs [sumD]
        all_goals xs [decIter, decR, F]

end C2Lean.Xtea

namespace C2Lean.Xtea
open Ll Spec Xtea

set_option maxHeartbeats 4000000 in
theorem xtea_cspec : xtea_cspec_type := by
  intro c_v c_k m₀ hpre
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Spec.valid, FRAME0_val] at hpre
  obtain ⟨⟨⟨⟨hv, hkb⟩, hdis⟩, hb0⟩, hb1⟩ := hpre
  -- word addresses never wrap: block and key are regions below the
  -- frames (`valid`, i.e. below FRAME0 = 2^31)
  have hv := of_decide_eq_true hv
  have hkb := of_decide_eq_true hkb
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
  let Q : Mem → Prop := fun m => m.get c_v = m₀.get c_v ∧ m.get (c_v + 4) = m₀.get (c_v + 4)
  have hR : SReach projectM
      (blkCfg "xtea" xteaF "2" none [("0", c_v), ("1", c_k)] m₀.atStart Cont.top)
      ⟨[(c_v, 8), (c_k, 16)] ++ projectGR, [(c_v, 8), (c_k, 16)] ++ projectGR⟩
      (SFinQ projectM 0 Q) := by
    -- entry block: two block loads, four key loads
    sxstep [Env.get_cons, Env.get_nil, String.reduceBEq, Bool.false_eq_true, a1, a2, a3, a4,
      Mem.get_atStart]
    refine SReach.jump rfl ?_
    iterate 4 (apply SReach.pure rfl; · rfl)
    xs [Env.get_cons, Env.get_nil, String.reduceBEq]
    refine enc_loop_safe c_v c_k k0 k1 k2 k3 v m₀.atStart Cont.top _ _ ?_ 32 0 _ (some "2") rfl
      (by omega) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_
    rotate_left
    all_goals try (xs [Env.get_cons, Env.get_nil, String.reduceBEq, encIter, sumE]; first | done | rfl)
    -- encrypt done: block 37 stores the ciphertext, then reloads the key
    intro E' hK h25 h33
    obtain ⟨e0, e4, e1, e7, e9, e11, e6, e8, e10, e12⟩ := hK
    sxstep [e0, e4, e1, e7, e9, e11, e6, e8, e10, e12, h25, h33]
    -- the stores to v[0], v[1] cannot hit the key (v and k are disjoint)
    simp (disch := omega) only [Mem.get_set_ne', Mem.get_atStart]
    refine SReach.jump rfl ?_
    iterate 4 (apply SReach.pure rfl; · rfl)
    xs
    refine dec_loop_safe c_v k0 k1 k2 k3 (encIter k0 k1 k2 k3 32 v) _ Cont.top _ _ ?_ 32 0 _
      (some "37") rfl (by omega) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_
    rotate_left
    all_goals try (xs [e0, e4, h25, h33, decIter, sumD]; first | done | with_reducible rfl)
    -- decrypt done: block 66 writes the plaintext back, then `ret void`
    intro E'' hD h62 h54
    obtain ⟨d0, d4, -, -, -, -⟩ := hD
    rw [xtea_roundtrip k0 k1 k2 k3 v hb0 hb1] at h62 h54
    sxstep [d0, d4, h62, h54]
    refine SReach.retv_topQ ⟨?_, ?_⟩
    · simp (disch := omega) only [Mem.get_set_ne', Mem.get_set_eq']; rfl
    · simp (disch := omega) only [Mem.get_set_eq']; rfl
  -- run the derivation; fuel witness `1 + n` (see TEMPLATE.md)
  obtain ⟨n, m, hrun, hm0, hm1⟩ := hR.toRunQ
  refine ⟨n, 0, m, hrun, ?_⟩
  simp [getAt, hm0, hm1]

end C2Lean.Xtea
