import C2Lean.Semantics.Safe32
import C2Lean.Proof.Reach
/-!
# `SReach` — stepping machinery for Safe32 proofs

`SReach mod c mo P`: the Safe32 machine, from configuration `c` with
monitor `mo`, reaches some `(d, mo')` satisfying `P`, and the monitor
accepts every step on the way.  It is `Reach` over `(Config, Mon)`.

A Safe32 proof walks the run ONCE, like a Flat32 proof, and discharges
one extra side goal per memory access (`covers … = true`), exactly the
way Phase 1 added one `binUB … = false` goal per flagged binop.  Loop
invariants gain monitor facts ("the array is allocated and initialised")
next to the functional ones they depend on (`i < n`).  By `runSafe_val`
the Flat32 statement then follows for free.

Reuse: instructions that touch no memory (`bin`, `icmp`, `select`, `phi`,
`gep`) neither consult nor change the monitor, so `SReach.pure` lifts any
Flat32 step proof — the whole `stepOneX` machinery carries over unchanged.
Only `load`/`store`/`alloca`, calls and returns have their own lemmas.

Coverage side goals are closed with `Ranges.covers_head`/`covers_tail`
(search the monitor's range list) and `Ranges.covers_below` (a frame pop
keeps everything below the frame); see the `covers` tactic.
-/

namespace C2Lean
open Ll

/-! ## Range lemmas -/

theorem Ranges.covers_head {rs : Ranges} {b n a w : Nat} (h1 : b ≤ a) (h2 : a + w ≤ b + n) :
    Ranges.covers ((b, n) :: rs) a w = true :=
  Ranges.covers_of_mem (List.mem_cons_self ..) h1 h2

theorem Ranges.covers_tail {rs : Ranges} {r : Nat × Nat} {a w : Nat}
    (h : rs.covers a w = true) : Ranges.covers (r :: rs) a w = true := by
  unfold Ranges.covers Ranges.hasByte at *
  rw [List.all_eq_true] at *
  intro i hi
  have := h i hi
  rw [List.any_cons, this, Bool.or_true]

/-- A frame pop at `n` keeps every access lying entirely below `n`. -/
theorem Ranges.covers_below {rs : Ranges} {a w n : Nat} (h : rs.covers a w = true)
    (hn : a + w ≤ n) : (rs.below n).covers a w = true := by
  unfold Ranges.covers Ranges.hasByte Ranges.below at *
  rw [List.all_eq_true] at *
  intro i hi
  have hb := h i hi
  rw [List.any_eq_true] at *
  obtain ⟨r, hr, hc⟩ := hb
  refine ⟨r, List.mem_filter.mpr ⟨hr, ?_⟩, hc⟩
  have := List.mem_range.mp hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  simp only [decide_eq_true_eq]
  omega

/-- Popping at `n` removes a range pushed at `n`. -/
theorem Ranges.below_cons_self {rs : Ranges} {n w : Nat} :
    Ranges.below ((n, w) :: rs) n = rs.below n := by
  simp [Ranges.below]

/-! ## Monitor growth: `Mon.Le`

`Mon.Le mo mo' n`: every word below `n` that `mo` covers (allocated, and
separately initialised) is still covered in `mo'`.  It is what a callee
or a loop iteration hands back to the caller: pushes (alloca, store)
only add ranges, and a frame pop at `n` keeps everything below `n`.
Continuations in multi-function proofs (qsort) quantify over the new
monitor together with a `Mon.Le` fact instead of a concrete list. -/

/-- One word at `p` is allocated and initialised. -/
def Mon.Ok (mo : Mon) (p : Nat) : Prop :=
  mo.live.covers p accessBytes = true ∧ mo.init.covers p accessBytes = true

def Mon.Le (mo mo' : Mon) (n : Nat) : Prop :=
  ∀ p, p + accessBytes ≤ n →
    (mo.live.covers p accessBytes = true → mo'.live.covers p accessBytes = true) ∧
    (mo.init.covers p accessBytes = true → mo'.init.covers p accessBytes = true)

theorem Mon.Le.refl (mo : Mon) (n : Nat) : Mon.Le mo mo n := fun _ _ => ⟨id, id⟩

theorem Mon.Le.trans {mo₁ mo₂ mo₃ : Mon} {n : Nat} (h₁ : Mon.Le mo₁ mo₂ n)
    (h₂ : Mon.Le mo₂ mo₃ n) : Mon.Le mo₁ mo₃ n :=
  fun p hp => ⟨fun h => (h₂ p hp).1 ((h₁ p hp).1 h), fun h => (h₂ p hp).2 ((h₁ p hp).2 h)⟩

theorem Mon.Le.mono {mo mo' : Mon} {n n' : Nat} (h : Mon.Le mo mo' n) (hn : n' ≤ n) :
    Mon.Le mo mo' n' := fun p hp => h p (by omega)

theorem Mon.Le.push_live (mo : Mon) (r : Nat × Nat) (n : Nat) :
    Mon.Le mo ⟨r :: mo.live, mo.init⟩ n := fun _ _ => ⟨Ranges.covers_tail, id⟩

theorem Mon.Le.push_init (mo : Mon) (r : Nat × Nat) (n : Nat) :
    Mon.Le mo ⟨mo.live, r :: mo.init⟩ n := fun _ _ => ⟨id, Ranges.covers_tail⟩

theorem Mon.Le.pop {mo mo' : Mon} {n : Nat} (h : Mon.Le mo mo' n) :
    Mon.Le mo (mo'.pop n) n :=
  fun p hp => ⟨fun hl => Ranges.covers_below ((h p hp).1 hl) hp,
               fun hi => Ranges.covers_below ((h p hp).2 hi) hp⟩

theorem Mon.Ok.of_le {mo mo' : Mon} {n p : Nat} (h : Mon.Ok mo p) (hle : Mon.Le mo mo' n)
    (hp : p + accessBytes ≤ n) : Mon.Ok mo' p :=
  ⟨(hle p hp).1 h.1, (hle p hp).2 h.2⟩

/-- Close `Mon.Le mo mo' n` where `mo'` is `mo` under a stack of pushes,
    optionally popped at `n`. -/
syntax "monle" : tactic
macro_rules
  | `(tactic| monle) =>
    `(tactic| (intro p hp; refine ⟨fun h => ?_, fun h => ?_⟩ <;>
        ((try simp only [Mon.pop])
         first
          | (apply Ranges.covers_below
             · repeat (first | exact h | apply Ranges.covers_tail)
             · simp only [accessBytes] at hp ⊢; omega)
          | (repeat (first | exact h | apply Ranges.covers_tail)))))

/-! ## The relation -/

inductive SReach (mod : Module) : Config → Mon → (Config → Mon → Prop) → Prop
  | done (c : Config) (mo : Mon) (P : Config → Mon → Prop) : P c mo → SReach mod c mo P
  | step (c c' : Config) (mo : Mon) (P : Config → Mon → Prop) :
      mo.check c = none → stepOne mod c = StepR.cont c' →
      SReach mod c' (mo.next c) P → SReach mod c mo P

theorem SReach.bind {mod : Module} {c : Config} {mo : Mon} {Q P : Config → Mon → Prop}
    (h1 : SReach mod c mo Q) (h2 : ∀ d mo', Q d mo' → SReach mod d mo' P) :
    SReach mod c mo P := by
  induction h1 with
  | done c mo _ h => exact h2 c mo h
  | step c c' mo _ hc hs _ ih => exact SReach.step _ _ _ _ hc hs (ih h2)

/-- Transfer to the monitored machine (the `Reach.runM` analogue). -/
theorem SReach.runSafe {mod : Module} {c : Config} {mo : Mon} {P : Config → Mon → Prop}
    (h : SReach mod c mo P) :
    ∃ n d mo', P d mo' ∧ ∀ F, Ll.runSafe (F + n) mod c mo = Ll.runSafe F mod d mo' := by
  induction h with
  | done c mo _ h => exact ⟨0, c, mo, h, fun F => rfl⟩
  | step c c' mo _ hc hs _ ih =>
    obtain ⟨n, d, mo', hd, hn⟩ := ih
    refine ⟨n + 1, d, mo', hd, fun F => ?_⟩
    rw [show F + (n + 1) = (F + n) + 1 by omega]
    simp only [Ll.runSafe, stepSafe, hc, hs]
    exact hn F

/-- The usual end of a Safe32 proof: the run returns `v` from the top frame. -/
def SFin (mod : Module) (v : Nat) (d : Config) (mo : Mon) : Prop :=
  mo.check d = none ∧ ∃ m, stepOne mod d = StepR.fin v m

theorem SReach.toRun {mod : Module} {c : Config} {mo : Mon} {v : Nat}
    (h : SReach mod c mo (SFin mod v)) :
    ∃ n m, Ll.runSafe n mod c mo = Res.val v m := by
  obtain ⟨n, d, mo', ⟨hc, m, hfin⟩, hrun⟩ := h.runSafe
  refine ⟨1 + n, m, ?_⟩
  rw [hrun 1]
  simp only [Ll.runSafe, stepSafe, hc, hfin]

/-- The end of a Safe32 proof whose postcondition also talks about the
    final memory (`swap`): returns `v` with a final memory satisfying `Q`. -/
def SFinQ (mod : Module) (v : Nat) (Q : Mem → Prop) (d : Config) (mo : Mon) : Prop :=
  mo.check d = none ∧ ∃ m, stepOne mod d = StepR.fin v m ∧ Q m

theorem SReach.toRunQ {mod : Module} {c : Config} {mo : Mon} {v : Nat} {Q : Mem → Prop}
    (h : SReach mod c mo (SFinQ mod v Q)) :
    ∃ n m, Ll.runSafe n mod c mo = Res.val v m ∧ Q m := by
  obtain ⟨n, d, mo', ⟨hc, m, hfin, hq⟩, hrun⟩ := h.runSafe
  refine ⟨1 + n, m, ?_, hq⟩
  rw [hrun 1]
  simp only [Ll.runSafe, stepSafe, hc, hfin]

/-! ## Flat step lemmas

Each states its successor configuration AND monitor in pattern variables
(no `mo.next c` left to unfold), mirroring `stepOne_*`. -/

/-- Instructions that touch no memory. -/
def _root_.Ll.Instr.isPure : Instr → Bool
  | Instr.bin .. | Instr.icmp .. | Instr.select .. | Instr.phi .. | Instr.gep .. => true
  | _ => false

theorem SReach.pure {mod : Module} {fn lbl : String} {prev : Option String} {i : Instr}
    {r : List Instr} {tm : Term} {e : Env} {m : Mem} {k : Cont} {mo : Mon} {c' : Config}
    {P : Config → Mon → Prop} (hp : i.isPure = true)
    (hs : stepOne mod ⟨fn, lbl, prev, i :: r, tm, e, m, k⟩ = StepR.cont c')
    (h : SReach mod c' mo P) : SReach mod ⟨fn, lbl, prev, i :: r, tm, e, m, k⟩ mo P := by
  have hc : mo.check ⟨fn, lbl, prev, i :: r, tm, e, m, k⟩ = none := by
    cases i <;> first | rfl | cases hp
  have hn : mo.next ⟨fn, lbl, prev, i :: r, tm, e, m, k⟩ = mo := by
    cases i <;> first | rfl | cases hp
  exact SReach.step _ _ _ _ hc hs (by rw [hn]; exact h)

theorem SReach.load {mod : Module} {fn lbl : String} {prev : Option String} {d : String}
    {p : Operand} {r : List Instr} {tm : Term} {e : Env} {m : Mem} {k : Cont} {mo : Mon}
    {P : Config → Mon → Prop}
    (hl : mo.live.covers (evOperand e p) accessBytes = true)
    (hi : mo.init.covers (evOperand e p) accessBytes = true)
    (h : SReach mod ⟨fn, lbl, prev, r, tm, Env.set e d (Mem.get m (evOperand e p)), m, k⟩ mo P) :
    SReach mod ⟨fn, lbl, prev, Instr.load d p :: r, tm, e, m, k⟩ mo P :=
  SReach.step _ _ _ _ (by simp [Mon.check, hl, hi]) stepOne_load h

theorem SReach.store {mod : Module} {fn lbl : String} {prev : Option String}
    {v p : Operand} {r : List Instr} {tm : Term} {e : Env} {m : Mem} {k : Cont} {mo : Mon}
    {P : Config → Mon → Prop}
    (hl : mo.live.covers (evOperand e p) accessBytes = true)
    (h : SReach mod ⟨fn, lbl, prev, r, tm, e, Mem.set m (evOperand e p) (evOperand e v), k⟩
      ⟨mo.live, (evOperand e p, accessBytes) :: mo.init⟩ P) :
    SReach mod ⟨fn, lbl, prev, Instr.store v p :: r, tm, e, m, k⟩ mo P :=
  SReach.step _ _ _ _ (by simp [Mon.check, hl]) stepOne_store h

theorem SReach.alloca {mod : Module} {fn lbl : String} {prev : Option String} {d : String}
    {nb : Nat} {r : List Instr} {tm : Term} {e : Env} {m : Mem} {k : Cont} {mo : Mon}
    {P : Config → Mon → Prop}
    (h : SReach mod ⟨fn, lbl, prev, r, tm, Env.set e d m.next,
      { m with next := m.next + roundup4 nb }, k⟩ ⟨(m.next, roundup4 nb) :: mo.live, mo.init⟩ P) :
    SReach mod ⟨fn, lbl, prev, Instr.alloca d nb :: r, tm, e, m, k⟩ mo P :=
  SReach.step _ _ _ _ rfl stepOne_alloca h

theorem SReach.call {mod : Module} {fn lbl : String} {prev : Option String}
    {d callee : String} {args : List Operand}
    {g : Func} {l0 : String} {is0 : List Instr} {t0 : Term} {bs : List (String × (List Instr × Term))}
    {r : List Instr} {tm : Term} {e : Env} {m : Mem} {k : Cont} {mo : Mon}
    {P : Config → Mon → Prop}
    (hl : mod.lookup callee = some g) (hb : g.blocks = (l0, (is0, t0)) :: bs)
    (h : SReach mod ⟨callee, l0, none, is0, t0, g.params.zip (args.map (evOperand e)), m,
      Cont.retTo m.next fn lbl prev r tm e d k⟩ mo P) :
    SReach mod ⟨fn, lbl, prev, Instr.call d callee args :: r, tm, e, m, k⟩ mo P :=
  SReach.step _ _ _ _ rfl (stepOne_call hl hb) h

theorem SReach.callv {mod : Module} {fn lbl : String} {prev : Option String}
    {callee : String} {args : List Operand}
    {g : Func} {l0 : String} {is0 : List Instr} {t0 : Term} {bs : List (String × (List Instr × Term))}
    {r : List Instr} {tm : Term} {e : Env} {m : Mem} {k : Cont} {mo : Mon}
    {P : Config → Mon → Prop}
    (hl : mod.lookup callee = some g) (hb : g.blocks = (l0, (is0, t0)) :: bs)
    (h : SReach mod ⟨callee, l0, none, is0, t0, g.params.zip (args.map (evOperand e)), m,
      Cont.retTo m.next fn lbl prev r tm e "void" k⟩ mo P) :
    SReach mod ⟨fn, lbl, prev, Instr.callv callee args :: r, tm, e, m, k⟩ mo P :=
  SReach.step _ _ _ _ rfl (stepOne_callv hl hb) h

theorem SReach.ret {mod : Module} {fn lbl : String} {prev : Option String}
    {o : Operand} {e : Env} {m : Mem} {mo : Mon}
    {n : Nat} {fn' lbl' : String} {prev' : Option String}
    {rest : List Instr} {tm' : Term} {e' : Env} {d : String} {k : Cont}
    {P : Config → Mon → Prop}
    (h : SReach mod ⟨fn', lbl', prev', rest, tm', Env.set e' d (evOperand e o), { m with next := n }, k⟩
      (mo.pop n) P) :
    SReach mod ⟨fn, lbl, prev, [], Term.ret o, e, m, Cont.retTo n fn' lbl' prev' rest tm' e' d k⟩ mo P :=
  SReach.step _ _ _ _ rfl stepOne_ret_retTo h

theorem SReach.retv {mod : Module} {fn lbl : String} {prev : Option String}
    {e : Env} {m : Mem} {mo : Mon}
    {n : Nat} {fn' lbl' : String} {prev' : Option String}
    {rest : List Instr} {tm' : Term} {e' : Env} {d : String} {k : Cont}
    {P : Config → Mon → Prop}
    (h : SReach mod ⟨fn', lbl', prev', rest, tm', e', { m with next := n }, k⟩ (mo.pop n) P) :
    SReach mod ⟨fn, lbl, prev, [], Term.retv, e, m, Cont.retTo n fn' lbl' prev' rest tm' e' d k⟩ mo P :=
  SReach.step _ _ _ _ rfl stepOne_retv_retTo h

theorem SReach.jump {mod : Module} {fn lbl : String} {prev : Option String} {t : String}
    {e : Env} {m : Mem} {k : Cont} {is : List Instr} {tm : Term} {mo : Mon}
    {P : Config → Mon → Prop}
    (hl : (mod.lookup fn).bind (fun g => g.blocks.lookup t) = some (is, tm))
    (h : SReach mod ⟨fn, t, some lbl, is, tm, e, m, k⟩ mo P) :
    SReach mod ⟨fn, lbl, prev, [], Term.jump t, e, m, k⟩ mo P :=
  SReach.step _ _ _ _ rfl (stepOne_jump hl) h

theorem SReach.br_t {mod : Module} {fn lbl : String} {prev : Option String} {c : Operand}
    {t fl : String} {e : Env} {m : Mem} {k : Cont} {is : List Instr} {tm : Term} {mo : Mon}
    {P : Config → Mon → Prop}
    (hc : evOperand e c ≠ 0) (hl : (mod.lookup fn).bind (fun g => g.blocks.lookup t) = some (is, tm))
    (h : SReach mod ⟨fn, t, some lbl, is, tm, e, m, k⟩ mo P) :
    SReach mod ⟨fn, lbl, prev, [], Term.br c t fl, e, m, k⟩ mo P :=
  SReach.step _ _ _ _ rfl (stepOne_br_t hc hl) h

theorem SReach.br_f {mod : Module} {fn lbl : String} {prev : Option String} {c : Operand}
    {t fl : String} {e : Env} {m : Mem} {k : Cont} {is : List Instr} {tm : Term} {mo : Mon}
    {P : Config → Mon → Prop}
    (hc : evOperand e c = 0) (hl : (mod.lookup fn).bind (fun g => g.blocks.lookup fl) = some (is, tm))
    (h : SReach mod ⟨fn, fl, some lbl, is, tm, e, m, k⟩ mo P) :
    SReach mod ⟨fn, lbl, prev, [], Term.br c t fl, e, m, k⟩ mo P :=
  SReach.step _ _ _ _ rfl (stepOne_br_f hc hl) h

/-- Final step: `ret` from the top frame. -/
theorem SReach.ret_top {mod : Module} {fn lbl : String} {prev : Option String}
    {o : Operand} {e : Env} {m : Mem} {mo : Mon} {v : Nat} (hv : evOperand e o = v) :
    SReach mod ⟨fn, lbl, prev, [], Term.ret o, e, m, Cont.top⟩ mo (SFin mod v) :=
  SReach.done _ _ _ ⟨rfl, m, hv ▸ stepOne_ret_top⟩

theorem SReach.ret_topQ {mod : Module} {fn lbl : String} {prev : Option String}
    {o : Operand} {e : Env} {m : Mem} {mo : Mon} {v : Nat} {Q : Mem → Prop}
    (hv : evOperand e o = v) (hq : Q m) :
    SReach mod ⟨fn, lbl, prev, [], Term.ret o, e, m, Cont.top⟩ mo (SFinQ mod v Q) :=
  SReach.done _ _ _ ⟨rfl, m, hv ▸ stepOne_ret_top, hq⟩

/-- `ret void` from the top frame returns 0. -/
theorem SReach.retv_topQ {mod : Module} {fn lbl : String} {prev : Option String}
    {e : Env} {m : Mem} {mo : Mon} {Q : Mem → Prop} (hq : Q m) :
    SReach mod ⟨fn, lbl, prev, [], Term.retv, e, m, Cont.top⟩ mo (SFinQ mod 0 Q) :=
  SReach.done _ _ _ ⟨rfl, m, stepOne_retv_top, hq⟩

/-! ## Tactics -/

/-- Close `rs.covers addr accessBytes = true`: normalize the address with
    the given facts, then search the range list (head by omega, else tail),
    falling back to a hypothesis about the abstract remainder.  The
    hypothesis match is `with_reducible`: a plain `assumption` tries every
    `Bool` equation in context (e.g. `binUB … = false`) by unfolding both
    sides, which evaluates `covers` over `FRAME0 = 2^31` — maxRecDepth. -/
syntax "covers" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
syntax "coversSearch" : tactic
macro_rules
  | `(tactic| coversSearch) =>
    `(tactic| first
        | (with_reducible assumption)
        | (apply Ranges.covers_head <;> ((try simp only [accessBytes, roundup4_4]); omega))
        | (apply Ranges.covers_tail; coversSearch)
        | (apply Ranges.covers_below; coversSearch; ((try simp only [accessBytes]); omega)))
macro_rules
  | `(tactic| covers $[[$xs,*]]?) => do
    let xs := xs.map (·.getElems) |>.getD #[]
    `(tactic| focus ((try simp only [evOperand, Env.get_set', Env.get_cons, Env.get_nil, reduceIte,
        String.reduceEq, String.reduceBEq, ite_true, ite_false, Bool.false_eq_true,
        Mem.next_atStart, roundup4_4, Mon.pop, $xs,*]); (first | done | coversSearch)))

/-- One Safe32 step of a straight-line instruction: pure instructions go
    through `stepOneX` (the Flat32 machinery), memory instructions through
    their flat `SReach` lemma plus `covers` side goals.  No `·` bullets
    (see TODO.md); the main goal is always the continuation. -/
syntax "sstep" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| sstep $[[$xs,*]]?) => do
    let xs := xs.map (·.getElems) |>.getD #[]
    `(tactic| first
        | ((with_reducible apply SReach.load); (covers [$xs,*]); (covers [$xs,*]))
        | ((with_reducible apply SReach.store); (covers [$xs,*]))
        | (with_reducible apply SReach.alloca)
        | ((apply SReach.pure rfl); (stepOneX [$xs,*])))

/-- Corpus-parameterized forms, mirroring `runX`/`brtF`/`brnF`: first bracket
    = corpus lemmas, second = local facts (see `Reach.lean`). -/
syntax "srunF" "[" Lean.Parser.Tactic.simpLemma,* "]" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| srunF [$ps,*] $[[$fs,*]]?) => do
    let fs := fs.map (·.getElems) |>.getD #[]
    let all := ps.getElems ++ fs
    `(tactic| ((try nrmF [$ps,*] [$fs,*]); repeat ((sstep [$all,*]); (try nrmF [$ps,*] [$fs,*]))))

syntax "sbrtF" "[" Lean.Parser.Tactic.simpLemma,* "]" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| sbrtF [$ps,*] $[[$fs,*]]?) => do
    let fs := fs.map (·.getElems) |>.getD #[]
    `(tactic| (apply SReach.br_t; (focus (nrmF [$ps,*] [$fs,*]; done)); (focus rfl)))

syntax "sbrnF" "[" Lean.Parser.Tactic.simpLemma,* "]" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| sbrnF [$ps,*] $[[$fs,*]]?) => do
    let fs := fs.map (·.getElems) |>.getD #[]
    `(tactic| ((first | (apply SReach.br_t; (focus (nrmF [$ps,*] [$fs,*]; done)); (focus rfl)) | (apply SReach.br_f; (focus (nrmF [$ps,*] [$fs,*]; done)); (focus rfl))); try nrmF [$ps,*] [$fs,*]))

/-- Run straight-line instructions until a terminator or a call. -/
syntax "srun" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| srun $[[$xs,*]]?) => do
    let xs := xs.map (·.getElems) |>.getD #[]
    `(tactic| repeat (sstep [$xs,*]))

end C2Lean
