import C2Lean.Programs
/-!
# Shared stepping machinery for symbolic whole-run proofs

`Reach mod c P` = "configuration `c` reaches some configuration satisfying `P`".
`Reach.runM` converts a finite step chain into a `runM` equation WITHOUT the
kernel ever whnf-ing a whole run: direct `rfl`/whnf on `runModule` terms for
loop-heavy functions diverges (mystery `maxRecDepth` even at 10^6), so every
symbolic run proof in this repo goes through this interface instead.

`nrm` normalizes one machine step (simp, side conditions to `omega`);
`runI` steps a block's instructions, `brn`/`brt`/`brf` take a branch,
`stp` steps one instruction by hand, `run` mixes all three.

Extracted verbatim from `Proofs/Qsort.lean` (the sorting proof was the
first consumer); `Proofs/Arrsum.lean` is the second.
-/

namespace C2Lean
open Ll Spec

/-- `runModule` inherits fuel monotonicity from `runM`. -/
theorem runModule_mono_val (mod : Module) (fn : String) (args : List Nat)
    (fuel v : Nat) (m₀ m : Mem) (h : runModule mod fn args fuel m₀ = Res.val v m)
    (k : Nat) : runModule mod fn args (fuel + k) m₀ = Res.val v m := by
  unfold runModule at *
  split at h
  · cases h
  · split at h
    · cases h
    · exact runM_mono_val _ _ _ _ _ h k

/-- Determinism across fuel: two successful runs agree. -/
theorem runModule_val_unique (mod : Module) (fn : String) (args : List Nat)
    (f₁ f₂ v₁ v₂ : Nat) (m₀ m₁ m₂ : Mem)
    (h₁ : runModule mod fn args f₁ m₀ = Res.val v₁ m₁)
    (h₂ : runModule mod fn args f₂ m₀ = Res.val v₂ m₂) : v₁ = v₂ ∧ m₁ = m₂ := by
  have a := runModule_mono_val _ _ _ _ _ _ _ h₁ f₂
  have b := runModule_mono_val _ _ _ _ _ _ _ h₂ f₁
  rw [Nat.add_comm] at b
  rw [a] at b
  cases b
  exact ⟨rfl, rfl⟩

/-! ## Reachability in the module machine -/

inductive Reach (mod : Module) : Config → (Config → Prop) → Prop
  | done (c : Config) (P : Config → Prop) : P c → Reach mod c P
  | step (c c' : Config) (P : Config → Prop) :
      stepOne mod c = StepR.cont c' → Reach mod c' P → Reach mod c P

theorem Reach.bind {mod : Module} {a : Config} {Q P : Config → Prop}
    (h1 : Reach mod a Q) (h2 : ∀ b, Q b → Reach mod b P) : Reach mod a P := by
  induction h1 with
  | done c _ h => exact h2 c h
  | step c c' _ hs _ ih => exact Reach.step _ _ _ hs (ih h2)

theorem Reach.trans {mod : Module} {a b : Config} {P : Config → Prop}
    (h1 : Reach mod a (· = b)) (h2 : Reach mod b P) : Reach mod a P :=
  Reach.bind h1 (fun _ h => h ▸ h2)

theorem Reach.runM {mod : Module} {c : Config} {P : Config → Prop} (h : Reach mod c P) :
    ∃ n d, P d ∧ ∀ F, Ll.runM (F + n) mod c = Ll.runM F mod d := by
  induction h with
  | done c _ h => exact ⟨0, c, h, fun F => rfl⟩
  | step c c' _ hs _ ih =>
    obtain ⟨n, d, hd, hn⟩ := ih
    refine ⟨n + 1, d, hd, fun F => ?_⟩
    rw [show F + (n + 1) = (F + n) + 1 by omega, runM_succ, hs]
    exact hn F

/-! ## Simp API -/

theorem Env.get_set' (e : Env) (n m : String) (v : Nat) :
    Env.get (Env.set e n v) m = if m = n then v else Env.get e m := by
  by_cases h : m = n
  · subst h; simp [Env.set_same]
  · simp only [h, ite_false]; rw [Env.set_other]; simpa using h

theorem Mem.get_set_eq' (m : Mem) (a b v : Nat) (h : b = a) :
    Mem.get (Mem.set m a v) b = v := by subst h; exact Mem.get_set_same _ _ _

theorem Mem.get_set_ne' (m : Mem) (a b v : Nat) (h : b ≠ a) :
    Mem.get (Mem.set m a v) b = Mem.get m b := Mem.get_set_other _ _ _ _ h

@[simp] theorem Mem.get_withNext (m : Mem) (n b : Nat) :
    Mem.get { m with next := n } b = Mem.get m b := rfl

@[simp] theorem Mem.set_next (m : Mem) (a v : Nat) : (Mem.set m a v).next = m.next := rfl

theorem w32_nat (n : Nat) (h : n < 4294967296) : w32 (n : Int) = n := by
  rw [w32_eq _ (by omega) (by omega)]; simp

theorem w32_add (a b : Nat) (h : a + b < 4294967296) : w32 ((a : Int) + (b : Int)) = a + b := by
  rw [w32_eq _ (by omega) (by omega)]; omega

theorem w32_sub (a b : Nat) (h : b ≤ a) (h2 : a < 4294967296) :
    w32 ((a : Int) - (b : Int)) = a - b := by
  rw [w32_eq _ (by omega) (by omega)]; omega

theorem w32_dec (a : Nat) (h : 1 ≤ a) (h2 : a < 4294967296) :
    w32 ((a : Int) + ((4294967295 : Nat) : Int)) = a - 1 := by
  have e : (a : Int) + ((4294967295 : Nat) : Int) = ((a - 1 : Nat) : Int) + (MOD : Int) := by
    simp only [MOD]; omega
  unfold w32
  rw [e, Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by simp only [MOD]; omega)]
  simp

theorem sgn_small (x : Nat) (h : x < 2147483648) : sgn x = (x : Int) := sgn_id x h

theorem roundup4_4 : roundup4 4 = 4 := rfl

/-! ## Configs and stepping -/

def blkCfg (fn : String) (g : Func) (lbl : String) (prev : Option String) (e : Env) (m : Mem)
    (k : Cont) : Config :=
  match g.blocks.lookup lbl with
  | some (is, t) => ⟨fn, lbl, prev, is, t, e, m, k⟩
  | none => ⟨fn, lbl, prev, [], Term.retv, e, m, k⟩

theorem Mem.get_set_ite (m : Mem) (a b v : Nat) :
    Mem.get (Mem.set m a v) b = if b = a then v else Mem.get m b := by
  split
  · subst_vars; exact Mem.get_set_same _ _ _
  · exact Mem.get_set_other _ _ _ _ (by assumption)

theorem Reach.step' {mod : Module} {c c' : Config} {d : Config → Prop} (hs : stepOne mod c = StepR.cont c')
  (h : Reach mod c' d) : Reach mod c d := Reach.step _ _ _ hs h

macro "norm" : tactic => `(tactic| simp (disch := omega) only [Mem.get_set_eq', Mem.get_set_ne', blkCfg, swapF, partitionF, quickSortF, sortF, List.lookup, evOperand, Env.get_set', Env.get_cons, Env.get_nil, roundup4_4, Nat.add_assoc, Nat.reduceAdd, reduceIte, String.reduceEq, String.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ite_true, ite_false, Mem.get_withNext, Mem.set_next, Mem.get_of_next_update, Mem.next_atStart, Mem.cells_atStart, Mem.get_atStart, List.zip, List.zipWith, List.map] )
macro "stp" : tactic => `(tactic| (apply Reach.step'; · rfl))

theorem w32_gep (x y : Nat) (h : 4 * x + y < 4294967296) :
    w32 (4 * (x : Int) + (y : Int)) = 4 * x + y := by
  rw [w32_eq _ (by omega) (by omega)]; omega

theorem nat_eq_false {x y : Nat} (h : x ≠ y) : (x = y) = False := by simp [h]

syntax "nrm" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| nrm $[[$xs,*]]?) => do
    let xs := xs.map (·.getElems) |>.getD #[]
    `(tactic| simp (disch := omega) only [Mem.get_set_eq', Mem.get_set_ne', blkCfg, swapF, partitionF, quickSortF, sortF, List.lookup, evOperand, Env.get_set', Env.get_cons, Env.get_nil, roundup4_4, Nat.add_assoc, Nat.reduceAdd, reduceIte, String.reduceEq, String.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ite_true, ite_false, Mem.get_withNext, Mem.set_next, Mem.get_of_next_update, Mem.next_atStart, Mem.cells_atStart, Mem.get_atStart, List.zip, List.zipWith, List.map, evBin, evRel, w32_nat, w32_add, w32_sub, w32_dec, w32_gep, sgn_small, Int.ofNat_lt, Int.ofNat_le, Nat.add_zero, gt_iff_lt, ge_iff_le, ne_eq, Nat.reduceEqDiff, not_false_eq_true, nat_eq_false, Int.reduceLT, Nat.reduceLT, Nat.reduceBEq, decide_eq_true_eq, $xs,*])

theorem Reach.br_t {mod : Module} {fn lbl : String} {prev : Option String} {c : Operand}
    {t fl : String} {e : Env} {m : Mem} {k : Cont} {is : List Instr} {tm : Term} {D : Config → Prop}
    (hc : evOperand e c ≠ 0) (hl : (mod.lookup fn).bind (fun g => g.blocks.lookup t) = some (is, tm))
    (h : Reach mod ⟨fn, t, some lbl, is, tm, e, m, k⟩ D) :
    Reach mod ⟨fn, lbl, prev, [], Term.br c t fl, e, m, k⟩ D := by
  refine Reach.step _ _ _ ?_ h
  have : (evOperand e c == 0) = false := by simpa using hc
  simp only [stepOne, this, Bool.false_eq_true, ite_false, hl]

theorem Reach.br_f {mod : Module} {fn lbl : String} {prev : Option String} {c : Operand}
    {t fl : String} {e : Env} {m : Mem} {k : Cont} {is : List Instr} {tm : Term} {D : Config → Prop}
    (hc : evOperand e c = 0) (hl : (mod.lookup fn).bind (fun g => g.blocks.lookup fl) = some (is, tm))
    (h : Reach mod ⟨fn, fl, some lbl, is, tm, e, m, k⟩ D) :
    Reach mod ⟨fn, lbl, prev, [], Term.br c t fl, e, m, k⟩ D := by
  refine Reach.step _ _ _ ?_ h
  simp only [stepOne, hc, beq_self_eq_true, ite_true, hl]

theorem Reach.jump {mod : Module} {fn lbl : String} {prev : Option String} {t : String}
    {e : Env} {m : Mem} {k : Cont} {is : List Instr} {tm : Term} {D : Config → Prop}
    (hl : (mod.lookup fn).bind (fun g => g.blocks.lookup t) = some (is, tm))
    (h : Reach mod ⟨fn, t, some lbl, is, tm, e, m, k⟩ D) :
    Reach mod ⟨fn, lbl, prev, [], Term.jump t, e, m, k⟩ D := by
  refine Reach.step _ _ _ ?_ h
  show stepOne mod ⟨fn, lbl, prev, [], Term.jump t, e, m, k⟩ = _
  simp only [stepOne, hl]

def _root_.Ll.Instr.isCall : Instr → Bool
  | Instr.call _ _ _ => true
  | Instr.callv _ _ => true
  | _ => false

theorem Reach.step_i {mod : Module} {fn lbl : String} {prev : Option String} {i : Instr}
    {r : List Instr} {tm : Term} {e : Env} {m : Mem} {k : Cont} {c' : Config} {D : Config → Prop}
    (_hnc : i.isCall = false)
    (hs : stepOne mod ⟨fn, lbl, prev, i :: r, tm, e, m, k⟩ = StepR.cont c')
    (h : Reach mod c' D) : Reach mod ⟨fn, lbl, prev, i :: r, tm, e, m, k⟩ D :=
  Reach.step _ _ _ hs h

syntax "brt" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| brt $[[$xs,*]]?) => do
    let xs := xs.map (·.getElems) |>.getD #[]
    `(tactic| (apply Reach.br_t; (focus (nrm [$xs,*]; done)); (focus rfl)))

syntax "runI" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| runI $[[$xs,*]]?) => do
    let xs := xs.map (·.getElems) |>.getD #[]
    `(tactic| ((try nrm [$xs,*]); repeat ((apply Reach.step_i rfl; · rfl); try nrm [$xs,*])))

syntax "brn" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| brn $[[$xs,*]]?) => do
    let xs := xs.map (·.getElems) |>.getD #[]
    `(tactic| ((first | (apply Reach.br_t; (focus (nrm [$xs,*]; done)); (focus rfl)) | (apply Reach.br_f; (focus (nrm [$xs,*]; done)); (focus rfl))); try nrm [$xs,*]))

syntax "run" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| run $[[$xs,*]]?) => do
    let xs := xs.map (·.getElems) |>.getD #[]
    `(tactic| ((try nrm [$xs,*]); repeat ((first | (apply Reach.br_t; (focus (nrm [$xs,*]; done)); (focus rfl)) | (apply Reach.br_f; (focus (nrm [$xs,*]; done)); (focus rfl)) | (apply Reach.step_i rfl; · rfl)); try nrm [$xs,*])))

/-! ## Phase 1: UB-aware stepping

Phase 1 made flagged `binop`s (nsw/nuw, shift bounds, division) *refusable*:
`stepOne` consults `binUB` and returns `StepR.err` on UB.  Every proof must
now discharge `binUB … = false` at each flagged step.  The macros below do
that without letting proof terms or whnf chains blow the kernel stack:

* `cfgF` reduces a `stepOne` goal's configuration to concrete form.
* `hubF` discharges one `binUB … = false` side condition (targeted simp;
  the big `nrmF` set congruence-closes over the carried environment and
  `binUB` unfolding explodes on symbolic operands — hence the two phases:
  facts first, unfold only for unflagged ops).
* `stepOneF` proves one `stepOne … = cont …` equation using FLAT schema
  lemmas (`stepOne_bin`, `stepOne_load`, …) whose right-hand sides are
  stated in pattern variables.  A bare `rfl` re-embeds the carried config
  in every field of the continuation; chains of those assignments nest
  exponentially and every later normalization re-reduces the whole nest.
* `runR` chains `Reach.step'`/`Reach.done` over a straight-line run.
-/

syntax "nrmF" "[" Lean.Parser.Tactic.simpLemma,* "]" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| nrmF [$ps,*] $[[$fs,*]]?) => do
    let fs := fs.map (·.getElems) |>.getD #[]
    let all := ps.getElems ++ fs
    `(tactic| simp (disch := omega) only [Mem.get_set_eq', Mem.get_set_ne', blkCfg, List.lookup, evOperand, Env.get_set', Env.get_cons, Env.get_nil, roundup4_4, Nat.add_assoc, Nat.reduceAdd, reduceIte, String.reduceEq, String.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ite_true, ite_false, Mem.get_withNext, Mem.set_next, Mem.get_of_next_update, Mem.next_atStart, Mem.cells_atStart, Mem.get_atStart, List.zip, List.zipWith, List.map, evBin, evRel, w32_nat, w32_sub, w32_dec, w32_gep, sgn_small, Int.ofNat_lt, Int.ofNat_le, Nat.add_zero, gt_iff_lt, ge_iff_le, ne_eq, Nat.reduceEqDiff, not_false_eq_true, nat_eq_false, $all,*])

syntax "cfgF" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| cfgF $[[$fs,*]]?) => do
    let fs := fs.map (·.getElems) |>.getD #[]
    `(tactic|
      simp only [blkCfg, List.lookup, Option.bind, reduceIte, String.reduceEq,
        String.reduceBEq, beq_self_eq_true, ite_true, ite_false, Bool.false_eq_true,
        Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and, Bool.or_false,
        Bool.false_or, Bool.or_true, Bool.true_or, $fs,*])

syntax "hubF" ("[" Lean.Parser.Tactic.simpLemma,* "]")? ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| hubF $[[$ps,*]]? $[[$fs,*]]?) => do
    let ps := ps.map (·.getElems) |>.getD #[]
    let fs := fs.map (·.getElems) |>.getD #[]
    `(tactic|
      first
      | (simp (disch := omega) only [blkCfg, List.lookup, List.lookup_cons, List.lookup_append,
            List.zip, List.zipWith, List.map, evOperand, Env.get_set', Env.get_cons, Env.get_nil,
            roundup4, Mem.get_set_same, Mem.get_set_other, Mem.get_of_next_update,
            Mem.get_withNext, Mem.set_next, Mem.get_atStart, Mem.cells_atStart, Mem.next_atStart,
            reduceIte, String.reduceEq, String.reduceBEq, beq_self_eq_true, Bool.false_eq_true,
            ite_true, ite_false, $ps,* , $fs,*])
      | (simp (disch := omega) only [blkCfg, List.lookup, List.lookup_cons, List.lookup_append,
            List.zip, List.zipWith, List.map, evOperand, Env.get_set', Env.get_cons, Env.get_nil,
            roundup4, Mem.get_set_same, Mem.get_set_other, Mem.get_of_next_update,
            Mem.get_withNext, Mem.set_next, Mem.get_atStart, Mem.cells_atStart, Mem.next_atStart,
            reduceIte, String.reduceEq, String.reduceBEq, beq_self_eq_true, Bool.false_eq_true,
            ite_true, ite_false, binUB, Bool.and_false, Bool.false_and, Bool.and_true,
            Bool.true_and, Bool.or_false, Bool.false_or, Bool.or_true, Bool.true_or,
            $ps,* , $fs,*]))

syntax "doneF" ("[" Lean.Parser.Tactic.simpLemma,* "]")? ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| doneF $[[$ps,*]]? $[[$fs,*]]?) => do
    let ps := ps.map (·.getElems) |>.getD #[]
    let fs := fs.map (·.getElems) |>.getD #[]
    `(tactic|
      simp (disch := omega) only [stepOne, blkCfg, List.lookup, List.lookup_cons, List.lookup_append,
          List.zip, List.zipWith, List.map, evOperand, evBin, evRel,
          Env.get_set', Env.get_cons, Env.get_nil,
          roundup4, Mem.get_set_same, Mem.get_set_other, Mem.get_of_next_update,
          Mem.get_withNext, Mem.set_next, Mem.get_atStart, Mem.cells_atStart, Mem.next_atStart,
          w32_eq, w32_nat, w32_add, w32_sub, w32_dec, w32_gep, sgn_small,
          reduceIte, String.reduceEq, String.reduceBEq, beq_self_eq_true, Bool.false_eq_true,
          ite_true, ite_false, Int.reduceLT, Int.reduceGT, Nat.reduceAdd, Nat.reduceEqDiff,
          $ps,* , $fs,*])

syntax "stepOneF" ("[" Lean.Parser.Tactic.simpLemma,* "]")? ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| stepOneF $[[$ps,*]]? $[[$fs,*]]?) => do
    let ps := ps.map (·.getElems) |>.getD #[]
    let fs := fs.map (·.getElems) |>.getD #[]
    let all := ps ++ fs
    `(tactic|
      focus ((try cfgF [$all,*]); first
        | (apply stepOne_bin
           · hubF [$ps,*] [$fs,*])
        | apply stepOne_icmp
        | apply stepOne_select
        | apply stepOne_alloca
        | apply stepOne_load
        | apply stepOne_store
        | apply stepOne_gep
        | (apply stepOne_call
           · rfl
           · rfl)
        | (apply stepOne_callv
           · rfl
           · rfl)
        | (apply stepOne_jump
           · rfl)
        | (apply stepOne_br_t
           · first | assumption | (hubF [$ps,*] [$fs,*]; omega)
           · rfl)
        | (apply stepOne_br_f
           · first | assumption | (hubF [$ps,*] [$fs,*]; omega)
           · rfl)
        | apply stepOne_ret_top
        | apply stepOne_retv_top
        | rfl))

/-! ### `stepOneX` / `runX` — the Xtea-calibrated stepper

Same one-instruction-at-a-time discipline as `stepOneF`/`runIF`, but the
flagged-binop side condition is discharged SHALLOWLY: unflagged ops match
`binUB _ false false _ _ = false` syntactically (no `binUB` ever unfolds on
symbolic operands), and flagged adds/subs go through `binUB_add_ok` /
`binUB_sub_ok` / `binUB_add_m1` (the `x + 4294967295` decrement) + omega.
Each of those is GUARDED by a reducible `show` on the opcode: an
unguarded `apply binUB_add_ok` against a `sub` goal makes the unifier
unfold `binUB` on both sides over the symbolic env chain, which is what
hit `maxRecDepth` in the qsort/dijkstra loop bodies.
That keeps every kernel defeq shallow, so loop-body stepping stays cheap
(`Xtea` builds in ~3.5 s at `maxRecDepth 100000`); `stepOneF`'s `hubF`/`rfl`
path can drive the kernel megadeep on flagged steps in long bodies. -/
/-- `x + (-1)` as clang emits a signed decrement (`add nsw x, 4294967295`):
    defined for every non-negative signed `x` (no `nuw` on this form). -/
theorem binUB_add_m1 {nsw : Bool} {a : Nat} (ha : a < 2147483648) :
    binUB .add nsw false a 4294967295 = false := by
  have h1 : sgn 4294967295 = -1 := by decide
  simp only [binUB, sovf32, sgn_id a ha, h1]
  cases nsw <;> simp <;> omega

/-- A signed-only (`nsw`, no `nuw`) subtraction of two non-negative signed
    words never overflows — `0 - 1 = -1` included (qsort's `pi - 1`). -/
theorem binUB_sub_nsw_ok {nsw : Bool} {a b : Nat} (ha : a < 2147483648) (hb : b < 2147483648) :
    binUB .sub nsw false a b = false := by
  simp only [binUB, sovf32, sgn_id a ha, sgn_id b hb]
  cases nsw <;> simp <;> omega

/-- A flagged `mul` of two non-negative signed words whose exact product
    stays below `2^31` (dijkstra's `u * V` row offset). -/
theorem binUB_mul_ok {nsw nuw : Bool} {a b : Nat} (ha : a < 2147483648) (hb : b < 2147483648)
    (h : a * b < 2147483648) : binUB .mul nsw nuw a b = false := by
  have e : (a : Int) * (b : Int) = ((a * b : Nat) : Int) := by simp
  simp only [binUB, sovf32, sgn_id a ha, sgn_id b hb, e]
  cases nsw <;> cases nuw <;> simp <;> omega

/-- Discharge one `binUB … = false` side goal of `stepOne_bin` shallowly
    (see `stepOneX`).  No `·` bullets in here, only `<;>`: see TODO.md. -/
syntax "binUBX" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| binUBX $[[$xs,*]]?) => do
    let xs := xs.map (·.getElems) |>.getD #[]
    `(tactic| first
        | ((with_reducible show binUB _ false false _ _ = false); rfl)
        | ((with_reducible show binUB BinOp.add _ _ _ _ = false)
           apply binUB_add_ok <;> simp only [evOperand, Env.get_set', Env.get_cons,
             Env.get_nil, reduceIte, String.reduceEq, ite_true, ite_false, $xs,*] <;> omega)
        | ((with_reducible show binUB BinOp.sub _ _ _ _ = false)
           apply binUB_sub_ok <;> simp only [evOperand, Env.get_set', Env.get_cons,
             Env.get_nil, reduceIte, String.reduceEq, ite_true, ite_false, $xs,*] <;> omega)
        | ((with_reducible show binUB BinOp.sub _ false _ _ = false)
           apply binUB_sub_nsw_ok <;> simp only [evOperand, Env.get_set', Env.get_cons,
             Env.get_nil, reduceIte, String.reduceEq, ite_true, ite_false, $xs,*] <;> omega)
        | ((with_reducible show binUB BinOp.mul _ _ _ _ = false)
           apply binUB_mul_ok <;> simp only [evOperand, Env.get_set', Env.get_cons,
             Env.get_nil, reduceIte, String.reduceEq, ite_true, ite_false, $xs,*] <;> omega)
        | ((first
             | (with_reducible show binUB BinOp.add _ false _ (evOperand _ (Operand.imm 4294967295)) = false)
             | (with_reducible show binUB BinOp.add _ false _ 4294967295 = false))
           apply binUB_add_m1 <;> simp only [evOperand, Env.get_set', Env.get_cons,
             Env.get_nil, reduceIte, String.reduceEq, ite_true, ite_false, $xs,*] <;> omega)
        | hubF [$xs,*])

/-- One instruction step.  The flat lemmas are tried FIRST under
    `with_reducible`: against a literal config a mismatched opcode then fails
    at once, instead of the unifier unfolding `stepOne` over the whole
    (growing) configuration for every losing alternative — that made each
    step's cost grow geometrically along qsort's `runQ` chains.  The
    default-transparency alternatives stay as the fallback for configs that
    are not yet literal.  Terminators (`jump`, returns into a `retTo` frame)
    get their flat lemmas in the fast tier too: before, they fell through
    every failing default-transparency `apply` to the final `rfl`, which
    cost minutes per step on dijkstra's `minDistance` loop. -/
syntax "stepOneX" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| stepOneX $[[$xs,*]]?) => do
    let xs := xs.map (·.getElems) |>.getD #[]
    `(tactic| (try cfgF [$xs,*]); first
        | ((with_reducible apply stepOne_bin) <;> binUBX [$xs,*])
        | (with_reducible apply stepOne_icmp)
        | (with_reducible apply stepOne_select)
        | (with_reducible apply stepOne_alloca)
        | (with_reducible apply stepOne_load)
        | (with_reducible apply stepOne_store)
        | (with_reducible apply stepOne_gep)
        | ((with_reducible apply stepOne_jump) <;> rfl)
        | (with_reducible apply stepOne_ret_retTo)
        | (with_reducible apply stepOne_retv_retTo)
        | (apply stepOne_bin <;> binUBX [$xs,*])
        | apply stepOne_icmp
        | apply stepOne_select
        | apply stepOne_alloca
        | apply stepOne_load
        | apply stepOne_store
        | apply stepOne_gep
        | rfl)


syntax "runR" ("[" Lean.Parser.Tactic.simpLemma,* "]")? ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| runR $[[$ps,*]]? $[[$fs,*]]?) => do
    let ps := ps.map (·.getElems) |>.getD #[]
    let fs := fs.map (·.getElems) |>.getD #[]
    let all := ps ++ fs
    `(tactic|
      repeat (first
        | (apply Reach.step'
           · stepOneX [$all,*])
        | (apply Reach.done
           · first
             | rfl
             | (focus (doneF [$ps,*] [$fs,*]; rfl))
             | (focus (constructor; doneF [$ps,*] [$fs,*]; rfl))
             | (focus (try doneF [$ps,*] [$fs,*]; rfl)))))




syntax "runX" "[" Lean.Parser.Tactic.simpLemma,* "]" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| runX [$ps,*] $[[$fs,*]]?) => do
    let fs := fs.map (·.getElems) |>.getD #[]
    let all := ps.getElems ++ fs
    `(tactic| ((try nrmF [$ps,*] [$fs,*]); repeat ((apply Reach.step_i rfl; · stepOneX [$all,*]); try nrmF [$ps,*] [$fs,*])))

/-! ### `qstep` / `runQ` / `stpQ` — the qsort-calibrated shallow stepper

The frozen `runI`/`run`/`stp` step slots are plain `rfl`, which no longer
reduces through a flagged binop.  These variants keep the frozen `nrm`
normalization but route each step through `stepOneX` with the qsort corpus
lemmas available to the shallow `binUB` discharge. -/
syntax "qstep" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| qstep $[[$xs,*]]?) => do
    let xs := xs.map (·.getElems) |>.getD #[]
    `(tactic| stepOneX [swapF, partitionF, quickSortF, sortF, List.lookup, roundup4_4,
        Nat.add_assoc, Nat.reduceAdd, Mem.get_withNext, Mem.set_next,
        Mem.get_of_next_update, Mem.next_atStart, Mem.cells_atStart, Mem.get_atStart,
        List.zip, List.zipWith, List.map, evBin, evRel, w32_nat, w32_add, w32_sub,
        w32_dec, w32_gep, sgn_small, Int.ofNat_lt, Int.ofNat_le, Nat.add_zero,
        gt_iff_lt, ge_iff_le, ne_eq, Nat.reduceEqDiff, not_false_eq_true, nat_eq_false,
        Int.reduceLT, Nat.reduceLT, Nat.reduceBEq, decide_eq_true_eq, $xs,*])

syntax "runQ" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| runQ $[[$xs,*]]?) => do
    let xs := xs.map (·.getElems) |>.getD #[]
    `(tactic| ((try nrm [$xs,*]); repeat ((apply Reach.step_i rfl; · qstep [$xs,*]); try nrm [$xs,*])))

syntax "runQb" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| runQb $[[$xs,*]]?) => do
    let xs := xs.map (·.getElems) |>.getD #[]
    `(tactic| ((try nrm [$xs,*]); repeat ((first | (apply Reach.br_t; (focus (nrm [$xs,*]; done)); (focus rfl)) | (apply Reach.br_f; (focus (nrm [$xs,*]; done)); (focus rfl)) | (apply Reach.step_i rfl; · qstep [$xs,*])); try nrm [$xs,*])))

syntax "stpQ" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| stpQ $[[$xs,*]]?) => do
    let xs := xs.map (·.getElems) |>.getD #[]
    `(tactic| (apply Reach.step'; · qstep [$xs,*]))

/-! ## Corpus-parameterized stepping (the template)

`nrm`/`runI`/`brn`/`brt`/`run` hardcode the qsort corpus (its function unfolds
plus the word-arithmetic variants that its `omega`-discharged side goals need).
That hardcoding is the ONLY reason `DijInfra.lean` had to duplicate the whole
interface above under new names. The `F` family takes the corpus-specific part
as an explicit FIRST bracket list, so one shared interface serves every corpus:

- qsort:     `nrmF [swapF, partitionF, quickSortF, sortF, w32_add,
                    Int.reduceLT, Nat.reduceLT, Nat.reduceBEq, decide_eq_true_eq] [facts]`
- dijkstra:  `nrmF [minDistanceF, dijkstraF, w32_add', w32_mul, beq_iff_eq] [facts]`
- xtea:      `nrmF [xteaF, encryptF, decryptF, w32_idem, w32_idem_add, w32_idem_sub,
                    w32_add_sub, hD31, hDD, Int.reduceAdd, Int.reduceSub, Nat.reduceMod,
                    Nat.reduceMul, Nat.zero_add, Int.reduceMul, w32_nat_add] [facts]`

The second bracket list carries the local frame facts (slot equalities, address
inequalities) exactly as before. New proofs should use this family; the
qsort-calibrated originals stay frozen because the tuned proofs are sensitive
to the exact simp set.
-/

syntax "brtF" "[" Lean.Parser.Tactic.simpLemma,* "]" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| brtF [$ps,*] $[[$fs,*]]?) => do
    let fs := fs.map (·.getElems) |>.getD #[]
    `(tactic| (apply Reach.br_t; (focus (nrmF [$ps,*] [$fs,*]; done)); (focus rfl)))

syntax "runIF" "[" Lean.Parser.Tactic.simpLemma,* "]" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| runIF [$ps,*] $[[$fs,*]]?) => do
    let fs := fs.map (·.getElems) |>.getD #[]
    `(tactic| ((try nrmF [$ps,*] [$fs,*]); repeat ((apply Reach.step_i rfl; · stepOneF [$ps,*] [$fs,*]); try nrmF [$ps,*] [$fs,*])))

syntax "brnF" "[" Lean.Parser.Tactic.simpLemma,* "]" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| brnF [$ps,*] $[[$fs,*]]?) => do
    let fs := fs.map (·.getElems) |>.getD #[]
    `(tactic| ((first | (apply Reach.br_t; (focus (nrmF [$ps,*] [$fs,*]; done)); (focus rfl)) | (apply Reach.br_f; (focus (nrmF [$ps,*] [$fs,*]; done)); (focus rfl))); try nrmF [$ps,*] [$fs,*]))

syntax "runF" "[" Lean.Parser.Tactic.simpLemma,* "]" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| runF [$ps,*] $[[$fs,*]]?) => do
    let fs := fs.map (·.getElems) |>.getD #[]
    `(tactic| ((try nrmF [$ps,*] [$fs,*]); repeat ((first | (apply Reach.br_t; (focus (nrmF [$ps,*] [$fs,*]; done)); (focus rfl)) | (apply Reach.br_f; (focus (nrmF [$ps,*] [$fs,*]; done)); (focus rfl)) | (apply Reach.step_i rfl; · stepOneF [$ps,*] [$fs,*])); try nrmF [$ps,*] [$fs,*])))

end C2Lean
