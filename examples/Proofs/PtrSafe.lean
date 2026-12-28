import C2Lean.Proof.SReach
import Gen.Ptr
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-!
# `ptr.c` under Safe32 — pointer safety: every access inside the window

Both functions declare the caller window `(c_a, 4·c_n)` `valid`
(allocated + initialised); the proofs show every load and store lands in
it, so the runs never fault, and pin the write footprint:
`reverse` writes only inside the window (`FrameOutside`), `bsearch`
writes nothing at all (`SameAll`).  Functional behaviour is NOT claimed.

`reverse` converges two pointers `lo`/`hi` from the ends; the loop lemma
inducts on the gap `n-1-2i` (each iteration shrinks it by 2 elements).
The monitor grows by one initialised range per store, so the loop lemma
is quantified over the monitor and re-proves coverage after each growth.

`bsearch` tracks `lo` plus a length `len`; clang if-converted the body
into selects and computed `len - half - 1` as `len + ~half`
(`xor`/`add nsw`), handled by the bridges below.  No stores: the monitor
is constant and the loop lemma inducts on `len`.
-/

namespace C2Lean.Ptr
open Ll Spec

/-! ## Bridges for the pointer IR -/

/-- `lshr x, 1` is halving. -/
theorem shr1 (x : Nat) : Nat.shiftRight x 1 = x / 2 := by
  have h := Nat.shiftRight_eq_div_pow x 1
  rw [Nat.pow_one] at h
  exact h

/-- `+ 4294967292` is `- 4` (the pointer `hi = &a[n-1]` step-back). -/
theorem w32_sub4 (x : Nat) (h : 4 ≤ x) (h2 : x < 4294967296) :
    w32 ((x : Int) + ((4294967292 : Nat) : Int)) = x - 4 := by
  have e : (x : Int) + ((4294967292 : Nat) : Int) = ((x - 4 : Nat) : Int) + (MOD : Int) := by
    simp only [MOD]; omega
  unfold w32
  rw [e, Int.add_emod_right,
    Int.emod_eq_of_lt (by omega) (by simp only [MOD]; omega)]
  simp

/-- XOR with all-ones is the 32-bit complement (clang's `~half`).  Stated
    with `Nat.xor` (the machine's constant): the `^^^` notation elaborates
    through an `HXor` wrapper that `simp` cannot match against it. -/
theorem xor_not (x : Nat) (h : x < 4294967296) : Nat.xor x 4294967295 = 4294967295 - x := by
  show x ^^^ 4294967295 = 4294967295 - x
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (4294967295 : Nat) = 2^32 - 1 from rfl,
      Nat.testBit_xor,
      show (2^32 - 1 - x : Nat) = 2^32 - (x + 1) from by omega,
      Nat.testBit_two_pow_sub_succ (by omega : x < 2^32),
      Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 32
  · simp [hi]
  · have hx : x.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h
        (Nat.pow_le_pow_of_le (by decide : 1 < (2 : Nat)) (by omega : 32 ≤ i)))
    simp [hi, hx]

/-- `x + ~y` (as `x + (4294967295 - y)`) is `x - y - 1`. -/
theorem w32_add_xor1 (x y : Nat) (h : 1 + y ≤ x) (hx : x < 4294967296) :
    w32 ((x : Int) + ((4294967295 - y : Nat) : Int)) = x - y - 1 := by
  have e : (x : Int) + ((4294967295 - y : Nat) : Int) = ((x - y - 1 : Nat) : Int) + (MOD : Int) := by
    simp only [MOD]; omega
  unfold w32
  rw [e, Int.add_emod_right,
    Int.emod_eq_of_lt (by omega) (by simp only [MOD]; omega)]
  simp

/-- The `nsw` add `len + ~half` is defined when `half + 1 ≤ len`. -/
theorem binUB_add_xor1 (x y : Nat) (hx : x < 2147483648) (hy : y < 2147483648)
    (h : 1 + y ≤ x) : binUB BinOp.add true false x (4294967295 - y) = false := by
  have hs : sgn (4294967295 - y) = -((y : Int) + 1) := by
    unfold sgn
    rw [if_neg (show ¬((4294967295 - y : Nat) : Int) < 2147483648 from by omega)]
    omega
  simp only [binUB, sovf32, sgn_id x hx, hs]
  <;> simp <;> omega

/-! ## Corpus macros -/

syntax "nrmP" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
syntax "srunP" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
syntax "sbrtP" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
syntax "sbrnP" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
syntax "spure" : tactic
macro_rules
  | `(tactic| nrmP [$ts,*]) =>
    `(tactic| nrmF [reverseF, bsearchF, evPhi, shr1, w32_sub4, xor_not, w32_add_xor1,
      w32_add, Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod,
      beq_iff_eq, $ts,*])
  | `(tactic| srunP [$ts,*]) =>
    `(tactic| srunF [reverseF, bsearchF, evPhi, shr1, w32_sub4, xor_not, w32_add_xor1,
      w32_add, Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod,
      beq_iff_eq, $ts,*])
  | `(tactic| sbrtP [$ts,*]) =>
    `(tactic| sbrtF [reverseF, bsearchF, evPhi, shr1, w32_sub4, xor_not, w32_add_xor1,
      w32_add, Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod,
      beq_iff_eq, $ts,*])
  | `(tactic| sbrnP [$ts,*]) =>
    `(tactic| sbrnF [reverseF, bsearchF, evPhi, shr1, w32_sub4, xor_not, w32_add_xor1,
      w32_add, Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod,
      beq_iff_eq, $ts,*])
  | `(tactic| spure) =>
    `(tactic| (first
      | (focus (with_reducible apply SReach.pure rfl; stepOneX
          [reverseF, bsearchF, evPhi, shr1, w32_sub4, xor_not, w32_add_xor1,
            w32_add, Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul,
            Nat.reduceAdd, Nat.reduceMod, beq_iff_eq]))
      | (focus (apply SReach.pure rfl; stepOneX
          [reverseF, bsearchF, evPhi, shr1, w32_sub4, xor_not, w32_add_xor1,
            w32_add, Int.reduceGT, Int.reduceLT, Nat.reduceLT, Nat.reduceMul,
            Nat.reduceAdd, Nat.reduceMod, beq_iff_eq]))))

/-! ## `reverse` -/

/-- The reversal loop, one iteration per `t`.  State: `lo = a + 4i`,
    `hi = a + 4(n-1-i)` with the gap `n-1-2i ≤ 2t`.  The frame fact (writes
    stay in the window) is carried as an invariant; the monitor grows by
    two initialised ranges per iteration, re-covered by `covers_tail`. -/
theorem rev_iter (m₀ : Mem) (a n : Nat) (harr : a + 4 * n ≤ 2147483648) :
    ∀ (t i : Nat), 2 * i + 1 ≤ n → n - 1 - 2 * i ≤ 2 * t →
    4 ≤ 4 * (n - 1 - i) + a →
    ∀ {E : Env} {M : Mem} {k : Cont} {mo : Mon} {prev : Option String}
      {D : Config → Mon → Prop},
    (∀ j, j < n → mo.live.covers (4 * j + a) accessBytes = true) →
    (∀ j, j < n → mo.init.covers (4 * j + a) accessBytes = true) →
    (∀ p, p < a ∨ a + 4 * n ≤ p → M.get p = m₀.get p) →
    Env.get E "10" = 4 * (n - 1 - i) + a → Env.get E "11" = 4 * i + a →
    (∀ (E' : Env) (M' : Mem) (mo' : Mon) (prev : Option String),
        (∀ p, p < a ∨ a + 4 * n ≤ p → M'.get p = m₀.get p) →
        SReach projectM ⟨"reverse", "17", prev, [], Term.retv, E', M', k⟩ mo' D) →
    SReach projectM ⟨"reverse", "9", prev,
      [Instr.load "12" (Operand.reg "11"),
       Instr.load "13" (Operand.reg "10"),
       Instr.store (Operand.reg "13") (Operand.reg "11"),
       Instr.store (Operand.reg "12") (Operand.reg "10"),
       Instr.bin BinOp.add false false "14" (Operand.reg "11") (Operand.imm 4),
       Instr.bin BinOp.add false false "15" (Operand.reg "10") (Operand.imm 4294967292),
       Instr.icmp Rel.ult "16" (Operand.reg "14") (Operand.reg "15")],
      Term.br (Operand.reg "16") "9" "17", E, M, k⟩ mo D := by
  intro t
  induction t with
  | zero =>
    intro i h1 h2 h4 E M k mo prev D hL hI hF hE10 hE11 hk
    have hi : i < n := by omega
    have hni : n - 1 - i < n := by omega
    srunP [hE10, hE11, hL i hi, hL (n - 1 - i) hni, hI i hi, hI (n - 1 - i) hni, h4, harr]
    have h16 : ¬(4 * i + (a + 4) < 4 * (n - 1 - i) + a - 4) := by omega
    sbrnP [h16]
    refine hk _ _ _ _ ?_
    intro p hp
    rw [Mem.get_set_other _ _ _ _ (by omega : ¬(p = 4 * (n - 1 - i) + a)),
        Mem.get_set_other _ _ _ _ (by omega : ¬(p = 4 * i + a))]
    exact hF p hp
  | succ t' ih =>
    intro i h1 h2 h4 E M k mo prev D hL hI hF hE10 hE11 hk
    have hi : i < n := by omega
    have hni : n - 1 - i < n := by omega
    srunP [hE10, hE11, hL i hi, hL (n - 1 - i) hni, hI i hi, hI (n - 1 - i) hni, h4, harr]
    by_cases h16 : 4 * i + (a + 4) < 4 * (n - 1 - i) + a - 4
    · sbrtP [h16]
      spure
      spure
      refine ih (i + 1) (by omega) (by omega) (by omega)
        (fun j hj => hL j hj)
        (fun j hj => Ranges.covers_tail (Ranges.covers_tail (hI j hj)))
        ?_ ?_ ?_ hk
      · intro p hp
        rw [Mem.get_set_other _ _ _ _ (by omega : ¬(p = 4 * (n - 1 - i) + a)),
            Mem.get_set_other _ _ _ _ (by omega : ¬(p = 4 * i + a))]
        exact hF p hp
      · nrmP [hE10, hE11]; omega
      · nrmP [hE10, hE11]; omega
    · sbrnP [h16]
      refine hk _ _ _ _ ?_
      intro p hp
      rw [Mem.get_set_other _ _ _ _ (by omega : ¬(p = 4 * (n - 1 - i) + a)),
          Mem.get_set_other _ _ _ _ (by omega : ¬(p = 4 * i + a))]
      exact hF p hp

/-- The audited Safe32 spec for `reverse`: the window is `valid`, the run
    terminates without a fault, and nothing outside `[a, a+4n)` is written. -/
theorem reverse_cspec : reverse_cspec_type := by
  intro c_a c_n m₀ hpre
  have hval : valid c_a (4 * c_n) = true := hpre
  have harr : c_a + 4 * c_n ≤ 2147483648 := by
    simp only [valid, FRAME0_val] at hval; exact of_decide_eq_true hval
  let mo : Mon := ⟨[(c_a, 4 * c_n)] ++ projectGR, [(c_a, 4 * c_n)] ++ projectGR⟩
  have hL : ∀ j, j < c_n → mo.live.covers (4 * j + c_a) accessBytes = true :=
    fun j hj => Ranges.covers_of_mem (List.mem_append_left _ (List.mem_singleton_self _))
      (by omega) (by simp only [accessBytes]; omega)
  have hI : ∀ j, j < c_n → mo.init.covers (4 * j + c_a) accessBytes = true := hL
  have hR : SReach projectM
      (blkCfg "reverse" reverseF "2" none [("0", c_a), ("1", c_n)] m₀.atStart Cont.top) mo
      (SFinQ projectM 0 (fun m => Ptr.FrameOutside (m.get) (m₀.get) c_a c_n)) := by
    by_cases hn0 : c_n = 0
    · srunP [hn0]
      sbrnP [hn0]
      refine SReach.retv_topQ ?_
      intro p hp; exact Mem.get_atStart m₀ p
    · have hn0' : 0 < c_n := by omega
      by_cases hn1 : c_n = 1
      · srunP [hn0', hn1]
        have h7 : ¬(c_a < 4 + c_a - 4) := by omega
        sbrnP [hn0', hn1, h7]
        refine SReach.retv_topQ ?_
        intro p hp; exact Mem.get_atStart m₀ p
      · have hn1' : 1 < c_n := by omega
        have hgt : (0 : Int) < c_n := by omega
        have h7 : c_a < 4 * c_n + c_a - 4 := by omega
        srunP [hn0', hn1', hgt, h7]
        sbrtP [hn0', hn1', hgt, h7]
        spure
        spure
        refine rev_iter m₀ c_a c_n harr (c_n - 1) 0 (by omega) (by omega) (by omega)
          hL hI (fun p hp => Mem.get_atStart m₀ p) ?_ ?_
          (fun E' M' mo' prev hF => SReach.retv_topQ hF)
        · nrmP [hn0', hn1']; omega
        · nrmP [hn0', hn1']; omega
  obtain ⟨n', m, hrun, hq⟩ := hR.toRunQ
  exact ⟨n', 0, m, hrun, by simp [hq]⟩

/-! ## A terminal predicate that does not fix the returned value

`bsearch` returns `lo` in one branch and `0` in the other, so no single
`v` works for the whole run; the terminal predicate existentially
quantifies the value while still constraining it through `R`. -/

def SAnyFin (mod : Module) (Q : Mem → Prop) (R : Nat → Prop) (d : Config) (mo : Mon) : Prop :=
  mo.check d = none ∧ ∃ v m, stepOne mod d = StepR.fin v m ∧ Q m ∧ R v

theorem SReach.ret_topAny {mod : Module} {fn lbl : String} {prev : Option String}
    {o : Operand} {e : Env} {m : Mem} {mo : Mon} {Q : Mem → Prop} {R : Nat → Prop}
    (hq : Q m) (hr : R (evOperand e o)) :
    SReach mod ⟨fn, lbl, prev, [], Term.ret o, e, m, Cont.top⟩ mo (SAnyFin mod Q R) :=
  SReach.done _ _ _ ⟨rfl, evOperand e o, m, stepOne_ret_top, hq, hr⟩

theorem SReach.toRunAny {mod : Module} {c : Config} {mo : Mon}
    {Q : Mem → Prop} {R : Nat → Prop}
    (h : SReach mod c mo (SAnyFin mod Q R)) :
    ∃ n v m, Ll.runSafe n mod c mo = Res.val v m ∧ Q m ∧ R v := by
  obtain ⟨n, d, mo', ⟨hc, v, m, hfin, hq, hr⟩, hrun⟩ := h.runSafe
  refine ⟨1 + n, v, m, ?_, hq, hr⟩
  rw [hrun 1]
  simp only [Ll.runSafe, stepSafe, hc, hfin]

/-! ## `bsearch` -/

/-- The search loop, one iteration per `t`.  State: `lo = a + 4L`,
    `len ≤ t`, `L + len ≤ n`, `len ≥ 1`.  No stores: the monitor is
    constant and the coverage fact for `mid` is re-derived from the
    window hypothesis at every call. -/
theorem bs_iter (m₀ : Mem) (a n key : Nat) (harr : a + 4 * n ≤ 2147483648) :
    ∀ (t L len : Nat), 1 ≤ len → len ≤ t → L + len ≤ n →
    ∀ {E : Env} {M : Mem} {k : Cont} {mo : Mon} {prev : Option String}
      {D : Config → Mon → Prop},
    (∀ j, j < n → mo.live.covers (4 * j + a) accessBytes = true) →
    (∀ j, j < n → mo.init.covers (4 * j + a) accessBytes = true) →
    M = m₀.atStart →
    Env.get E "0" = key → Env.get E "1" = a → Env.get E "2" = n →
    Env.get E "6" = 4 * L + a → Env.get E "7" = len →
    (∀ (E' : Env) (M' : Mem) (mo' : Mon) (L' : Nat),
        Env.get E' "0" = key →
        Env.get E' "17" = 4 * L' + a →
        Env.get E' "1" = a → Env.get E' "2" = n → M' = m₀.atStart →
        (∀ j, j < n → mo'.live.covers (4 * j + a) accessBytes = true) →
        (∀ j, j < n → mo'.init.covers (4 * j + a) accessBytes = true) →
        SReach projectM (blkCfg "bsearch" bsearchF "19" (some "5") E' M' k) mo' D) →
    SReach projectM ⟨"bsearch", "5", prev,
      [Instr.bin BinOp.lshr false false "8" (Operand.reg "7") (Operand.imm 1),
       Instr.bin BinOp.add false false "9" (Operand.reg "8") (Operand.imm 0),
       Instr.gep "10" (Operand.reg "6") (Operand.reg "9"),
       Instr.load "11" (Operand.reg "10"),
       Instr.icmp Rel.slt "12" (Operand.reg "11") (Operand.reg "0"),
       Instr.bin BinOp.add false false "13" (Operand.reg "10") (Operand.imm 4),
       Instr.bin BinOp.xor false false "14" (Operand.reg "8") (Operand.imm 4294967295),
       Instr.bin BinOp.add true false "15" (Operand.reg "7") (Operand.reg "14"),
       Instr.select "16" (Operand.reg "12") (Operand.reg "15") (Operand.reg "8"),
       Instr.select "17" (Operand.reg "12") (Operand.reg "13") (Operand.reg "6"),
       Instr.icmp Rel.sgt "18" (Operand.reg "16") (Operand.imm 0)],
      Term.br (Operand.reg "18") "5" "19", E, M, k⟩ mo D := by
  intro t
  induction t with
  | zero =>
    intro L len hlen hlen0 _ E M k mo prev D hL hI hM hE0 hE1 hE2 hE6 hE7 hk
    omega
  | succ t' ih =>
    intro L len hlen hlen' hinv E M k mo prev D hL hI hM hE0 hE1 hE2 hE6 hE7 hk
    have hmid : L + len / 2 < n := by omega
    have hLm : mo.live.covers (4 * (len / 2) + (4 * L + a)) accessBytes = true := by
      rw [show 4 * (len / 2) + (4 * L + a) = 4 * (L + len / 2) + a by omega]
      exact hL (L + len / 2) (by omega)
    have hIm : mo.init.covers (4 * (len / 2) + (4 * L + a)) accessBytes = true := by
      rw [show 4 * (len / 2) + (4 * L + a) = 4 * (L + len / 2) + a by omega]
      exact hI (L + len / 2) (by omega)
    -- step the block body explicitly: `srunF` cannot be used across the
    -- `add nsw len, ~half` (its `hubF` fallback rewrites the UB goal
    -- without closing it), so each instruction is stepped by hand.
    -- "8" = len >>> 1: the `lshr` UB side goal needs the operands
    -- normalized first (`binUBX`'s shallow tier cannot see through the
    -- symbolic env here), so step it with an explicit bullet.
    apply SReach.pure rfl
    · refine stepOne_bin ?_
      simp only [evOperand, Env.get_set', Env.get_cons, Env.get_nil,
        reduceIte, String.reduceEq, hE7]
      show binUB BinOp.lshr false false len 1 = false
      rfl
    nrmP [hE7, harr]
    spure                              -- "9" = half + 0
    nrmP [hE7, harr]
    spure                              -- "10" = mid
    nrmP [hE7, harr]
    apply SReach.load                  -- "11" = *mid
    · covers [hLm, hE6, hE7, harr]
    · covers [hIm, hE6, hE7, harr]
    nrmP [hE0, hE6, hE7, hM, harr]
    spure                              -- "12" = *mid < key
    -- "13" = mid + 4 (explicit: see "8" above)
    apply SReach.pure rfl
    · refine stepOne_bin ?_
      rfl
    nrmP [hE7, harr]
    -- "14" = ~half (xor; UB is `false` unconditionally)
    apply SReach.pure rfl
    · refine stepOne_bin ?_
      rfl
    try nrmP [hE7, harr]
    -- "15" = len + ~half (nsw): `binUBX` cannot see through `~half`
    apply SReach.pure rfl
    · refine stepOne_bin ?_
      try simp (disch := omega) only [evOperand, Env.get_set', Env.get_cons, Env.get_nil,
        reduceIte, String.reduceEq, hE7]
      · exact binUB_add_xor1 len (len / 2) (by omega) (by omega) (by omega)
    · nrmP [hE0, hE6, hE7, hM, harr]
      by_cases hc : sgn (m₀.get (4 * (len / 2) + (4 * L + a))) < sgn key
      · -- `*mid < key`: lo = mid+1, len = len - half - 1
        by_cases h18 : len - len / 2 - 1 > 0
        · srunP [hc, h18, hE0, hE6, hE7, hM, harr]
          sbrtP [hc, h18, hE0, hE1, hE2, hE6, hE7, hM, harr]
          with_reducible apply SReach.pure rfl
          · stepOneX [bsearchF, evPhi]
          try nrmP [hc, h18, hE0, hE1, hE2, hE6, hE7, hM, harr]
          with_reducible apply SReach.pure rfl
          · stepOneX [bsearchF, evPhi]
          refine ih (L + len / 2 + 1) (len - len / 2 - 1) (by omega) (by omega)
            (by omega) hL hI (by simp only [hM]) ?_ ?_ ?_ ?_ ?_ hk
          · nrmP [hE0, hE1, hE2, hE6, hE7, hM, harr]
          · nrmP [hE0, hE1, hE2, hE6, hE7, hM, harr]
          · nrmP [hE0, hE1, hE2, hE6, hE7, hM, harr]
          · nrmP [hE0, hE1, hE2, hE6, hE7, hM, harr]; omega
          · nrmP [hE0, hE1, hE2, hE6, hE7, hM, harr]
        · srunP [hc, h18, hE0, hE6, hE7, hM, harr]
          sbrnP [hc, h18, hE0, hE6, hE7, hM, harr]
          refine hk ?_ ?_ mo (L + len / 2 + 1) ?_ ?_ ?_ ?_ ?_ hL hI
          · nrmP [hE0, hE1, hE2, hE6, hE7, hM, harr]
          · nrmP [hE0, hE1, hE2, hE6, hE7, hM, harr]; omega
          · nrmP [hE0, hE1, hE2, hE6, hE7, hM, harr]
          · nrmP [hE0, hE1, hE2, hE6, hE7, hM, harr]
          · nrmP [hE0, hE1, hE2, hE6, hE7, hM, harr]
      · -- `*mid ≥ key`: lo unchanged, len = half
        by_cases h18 : len / 2 > 0
        · srunP [hc, h18, hE0, hE6, hE7, hM, harr]
          sbrtP [hc, h18, hE0, hE1, hE2, hE6, hE7, hM, harr]
          with_reducible apply SReach.pure rfl
          · stepOneX [bsearchF, evPhi]
          try nrmP [hc, h18, hE0, hE1, hE2, hE6, hE7, hM, harr]
          with_reducible apply SReach.pure rfl
          · stepOneX [bsearchF, evPhi]
          refine ih L (len / 2) (by omega) (by omega) (by omega)
            hL hI (by simp only [hM]) ?_ ?_ ?_ ?_ ?_ hk
          · nrmP [hE0, hE1, hE2, hE6, hE7, hM, harr]
          · nrmP [hE0, hE1, hE2, hE6, hE7, hM, harr]
          · nrmP [hE0, hE1, hE2, hE6, hE7, hM, harr]
          · nrmP [hE0, hE1, hE2, hE6, hE7, hM, harr]; try omega
          · nrmP [hE0, hE1, hE2, hE6, hE7, hM, harr]
        · srunP [hc, h18, hE0, hE6, hE7, hM, harr]
          sbrnP [hc, h18, hE0, hE6, hE7, hM, harr]
          refine hk ?_ ?_ mo L ?_ ?_ ?_ ?_ ?_ hL hI
          · nrmP [hE0, hE1, hE2, hE6, hE7, hM, harr]
          · nrmP [hE0, hE1, hE2, hE6, hE7, hM, harr]; try omega
          · nrmP [hE0, hE1, hE2, hE6, hE7, hM, harr]
          · nrmP [hE0, hE1, hE2, hE6, hE7, hM, harr]
          · nrmP [hE0, hE1, hE2, hE6, hE7, hM, harr]

/-- The audited Safe32 spec for `bsearch`: reads only inside the window,
    nothing written anywhere. -/
theorem bsearch_cspec : bsearch_cspec_type := by
  intro c_key c_a c_n m₀ hpre
  have hval : valid c_a (4 * c_n) = true := hpre
  have harr : c_a + 4 * c_n ≤ 2147483648 := by
    simp only [valid, FRAME0_val] at hval; exact of_decide_eq_true hval
  let mo : Mon := ⟨[(c_a, 4 * c_n)] ++ projectGR, [(c_a, 4 * c_n)] ++ projectGR⟩
  have hL : ∀ j, j < c_n → mo.live.covers (4 * j + c_a) accessBytes = true :=
    fun j hj => Ranges.covers_of_mem (List.mem_append_left _ (List.mem_singleton_self _))
      (by omega) (by simp only [accessBytes]; omega)
  have hI : ∀ j, j < c_n → mo.init.covers (4 * j + c_a) accessBytes = true := hL
  -- the tail from block "19": the final bounds-checked read, then return
  have hk : ∀ (E' : Env) (M' : Mem) (mo' : Mon) (L' : Nat),
      Env.get E' "0" = c_key →
      Env.get E' "17" = 4 * L' + c_a → Env.get E' "1" = c_a → Env.get E' "2" = c_n →
      M' = m₀.atStart →
      (∀ j, j < c_n → mo'.live.covers (4 * j + c_a) accessBytes = true) →
      (∀ j, j < c_n → mo'.init.covers (4 * j + c_a) accessBytes = true) →
      SReach projectM (blkCfg "bsearch" bsearchF "19" (some "5") E' M' Cont.top) mo'
        (SAnyFin projectM (fun m => Ptr.SameAll (m.get) (m₀.get))
          (Ptr.RetInArray c_a c_n)) := by
    intro E' M' mo' L' hE0 hE17 hE1 hE2 hM hL' hI'
    srunP [hE0, hE17, hE1, hE2, hM]
    by_cases hlt : 4 * L' + c_a < 4 * c_n + c_a
    · sbrtP [hlt, hE0, hE17, hE1, hE2, hM]
      srunP [hE0, hE17, hE1, hE2, hM, hL' L' (by omega), hI' L' (by omega)]
      by_cases heq : m₀.get (4 * L' + c_a) = c_key
      · sbrtP [heq, hE0, hE17, hE1, hE2, hM]
        srunP [heq, hE0, hE17, hE1, hE2, hM]
        have hq : Ptr.SameAll m₀.atStart.get m₀.get := fun p => Mem.get_atStart m₀ p
        refine SReach.ret_topAny (Q := fun m => Ptr.SameAll (m.get) (m₀.get)) hq ?_
        · right
          refine ⟨L', by omega, ?_⟩
          nrmP [hE17]
          omega
      · sbrnP [heq, hE0, hE17, hE1, hE2, hM]
        refine SReach.jump (is := [Instr.phi "29" [(Operand.imm 0, "27"), (Operand.reg "20", "24")]])
          (tm := Term.ret (Operand.reg "29")) ?_ ?_
        · exact rfl
        srunP [heq, hE0, hE17, hE1, hE2, hM]
        have hq : Ptr.SameAll m₀.atStart.get m₀.get := fun p => Mem.get_atStart m₀ p
        refine SReach.ret_topAny (Q := fun m => Ptr.SameAll (m.get) (m₀.get)) hq (by left; simp [evOperand, Env.get_set', Env.get_cons, Env.get_nil, reduceIte, String.reduceEq])
    · sbrnP [hlt, hE0, hE17, hE1, hE2, hM]
      refine SReach.jump (is := [Instr.phi "29" [(Operand.imm 0, "27"), (Operand.reg "20", "24")]])
        (tm := Term.ret (Operand.reg "29")) ?_ ?_
      · exact rfl
      srunP [hE0, hE17, hE1, hE2, hM]
      have hq : Ptr.SameAll m₀.atStart.get m₀.get := fun p => Mem.get_atStart m₀ p
      refine SReach.ret_topAny (Q := fun m => Ptr.SameAll (m.get) (m₀.get)) hq (by left; simp [evOperand, Env.get_set', Env.get_cons, Env.get_nil, reduceIte, String.reduceEq])
  have hR : SReach projectM
      (blkCfg "bsearch" bsearchF "3" none [("0", c_key), ("1", c_a), ("2", c_n)]
        m₀.atStart Cont.top) mo
      (SAnyFin projectM (fun m => Ptr.SameAll (m.get) (m₀.get))
        (Ptr.RetInArray c_a c_n)) := by
    by_cases hn0 : c_n = 0
    · -- empty range: straight to the tail, return 0
      srunP [hn0]
      sbrnP [hn0]
      have hlt0 : ¬(c_a < 0 + c_a) := by omega
      srunP [hn0, hlt0]
      sbrnP [hn0, hlt0]
      refine SReach.jump (is := [Instr.phi "29" [(Operand.imm 0, "27"), (Operand.reg "20", "24")]])
        (tm := Term.ret (Operand.reg "29")) ?_ ?_
      · exact rfl
      srunP [hn0, hlt0]
      have hq : Ptr.SameAll m₀.atStart.get m₀.get := fun p => Mem.get_atStart m₀ p
      refine SReach.ret_topAny (Q := fun m => Ptr.SameAll (m.get) (m₀.get)) hq (by left; simp [evOperand, Env.get_set', Env.get_cons, Env.get_nil, reduceIte, String.reduceEq])
    · have hn0' : 0 < c_n := by omega
      srunP [hn0']
      sbrtP [hn0']
      spure
      spure
      refine bs_iter m₀ c_a c_n c_key harr c_n 0 c_n (by omega) (by omega) (by omega)
        hL hI (by rfl) ?_ ?_ ?_ ?_ ?_
        (fun E' M' mo' L' hE0 hE17 hE1 hE2 hM hl hi =>
          hk E' M' mo' L' hE0 hE17 hE1 hE2 hM hl hi)
      · nrmP [hn0']; try omega
      · nrmP [hn0']; try omega
      · nrmP [hn0']; try omega
      · nrmP [hn0']; try omega
      · nrmP [hn0']; try omega
  obtain ⟨n', v, m, hrun, hq⟩ := SReach.toRunAny hR
  exact ⟨n', v, m, hrun, by simp [hq]⟩

end C2Lean.Ptr
