import C2Lean.Semantics.Flat32
/-!
  # Safe32 — Flat32 plus a memory-safety monitor (Phase 2 prototype)

  Safe32 is NOT a second machine.  It runs `Flat32.stepOne` unchanged and
  keeps a *monitor* (`Mon`) beside each configuration: the live
  allocations and the initialised regions.  Before every step the monitor
  inspects the instruction about to execute and refuses (`UB: …`) an
  out-of-bounds load/store or a read of uninitialised memory; after every
  step it records allocations, writes, and frame pops.

  Why a monitor instead of a richer `Mem`:
  * Flat32 and all its proofs stay exactly as they are — Flat32 remains a
    selectable semantics, not a superseded one;
  * the two theorems at the bottom make a Safe32 proof DECOMPOSE:
    - `runSafe_val`:  a Safe32 result is a Flat32 result (refinement);
    - `runSafe_eq`:   if the monitor never fires along the Flat32 run
                      (`SafeRun`), Safe32 and Flat32 runs are identical.
    So "spec holds under Safe32" = "spec holds under Flat32" (the existing
    functional proof) + `SafeRun` (a separate memory-safety obligation
    about the same run).  Neither proof has to know about the other.

  Model (decisions of 2026-11-30, see TODO.md Phase 2):
  * BYTE granularity throughout: allocations and initialised memory are
    byte ranges `(base, len)`; an access of `w` bytes at `a` (`w = 4` for
    today's i32 loads/stores) needs EVERY byte `a … a+w-1` to be in some
    live range, and for a load also in some initialised range;
  * `alloca` adds `(m.next, roundup4 n)`; returning into a `retTo n` frame
    drops every range and init mark at or above `n` — frames are bump
    allocated above the caller's `next`, so that is exactly the callee's
    frame (no separate frame stack needed).  A dangling pointer to a
    popped local then fails the bounds check for free;
  * caller memory is whatever the run is started with (`runModuleSafe`
    takes the declared regions — the spec's job to state them);
  * a store marks its bytes initialised; `alloca` does not.

  DELIBERATE BOUNDARY — no provenance, no `inbounds`: the monitor only asks
  "is this memory allocated (and initialised)?", never "does this pointer
  belong to the allocation it was derived from?".  An index that runs out
  of one array into ANOTHER live allocation (e.g. two adjacent caller
  arrays, or a neighbouring local), and an access straddling two adjacent
  allocations, are ACCEPTED.  C calls the first UB; Safe32 does not
  reject it, so a Safe32 proof does not exclude it.  Out-of-bounds into
  UNALLOCATED memory, dangling frame pointers and uninitialised reads are
  rejected.  (`getelementptr inbounds` is accordingly not checked.)
-/

namespace Ll

/-- Byte ranges `(base, len)`. -/
@[reducible] def Ranges : Type := List (Nat × Nat)

/-- Byte `a` lies inside some range. -/
def Ranges.hasByte (rs : Ranges) (a : Nat) : Bool :=
  rs.any (fun r => r.1 ≤ a && a < r.1 + r.2)

/-- Every byte of the `w`-byte access at `a` lies in some range (not
    necessarily the same one — see the boundary note above). -/
def Ranges.covers (rs : Ranges) (a w : Nat) : Bool :=
  (List.range w).all (fun i => rs.hasByte (a + i))

/-- Access width of today's loads and stores (all i32). -/
def accessBytes : Nat := 4

/-- The proof-side way to show coverage: one range containing the whole
    access.  Keeps obligations abstract (no `List.range` unfolding). -/
theorem Ranges.covers_of_mem {rs : Ranges} {b n a w : Nat} (hm : (b, n) ∈ rs)
    (h1 : b ≤ a) (h2 : a + w ≤ b + n) : rs.covers a w = true := by
  unfold Ranges.covers
  rw [List.all_eq_true]
  intro i hi
  rw [List.mem_range] at hi
  unfold Ranges.hasByte
  rw [List.any_eq_true]
  exact ⟨(b, n), hm, by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega⟩

/-- Drop every range starting at or above `n` (a popped frame). -/
def Ranges.below (rs : Ranges) (n : Nat) : Ranges :=
  rs.filter (fun r => r.1 < n)

/-- The monitor state carried beside a `Config`. -/
structure Mon where
  live : Ranges   -- allocated (caller regions + live frames)
  init : Ranges   -- initialised
deriving Repr

/-- The monitor's verdict on the instruction about to execute. -/
def Mon.check (mo : Mon) (c : Config) : Option String :=
  match c.rest with
  | Instr.load _ p :: _ =>
      let a := evOperand c.e p
      if !mo.live.covers a accessBytes then some "UB: load out of bounds"
      else if !mo.init.covers a accessBytes then some "UB: read of uninitialised memory"
      else none
  | Instr.store _ p :: _ =>
      if !mo.live.covers (evOperand c.e p) accessBytes then some "UB: store out of bounds" else none
  | _ => none

/-- Drop the frame above `n`. -/
def Mon.pop (mo : Mon) (n : Nat) : Mon :=
  ⟨mo.live.below n, mo.init.below n⟩

/-- The monitor update for the step taken from `c`. -/
def Mon.next (mo : Mon) (c : Config) : Mon :=
  match c.rest with
  | Instr.alloca _ nb :: _ => { mo with live := (c.m.next, roundup4 nb) :: mo.live }
  | Instr.store _ p :: _ => { mo with init := (evOperand c.e p, accessBytes) :: mo.init }
  | [] =>
      match c.tm, c.cont with
      | Term.ret _, Cont.retTo n _ _ _ _ _ _ _ _ => mo.pop n
      | Term.retv, Cont.retTo n _ _ _ _ _ _ _ _ => mo.pop n
      | _, _ => mo
  | _ => mo

/-- One monitored step. -/
inductive SStepR : Type where
  | cont (c : Config) (mo : Mon)
  | fin (v : Nat) (m : Mem)
  | err (msg : String)

def stepSafe (mod : Module) (c : Config) (mo : Mon) : SStepR :=
  match mo.check c with
  | some msg => SStepR.err msg
  | none =>
      match stepOne mod c with
      | StepR.cont c' => SStepR.cont c' (mo.next c)
      | StepR.fin v m => SStepR.fin v m
      | StepR.err msg => SStepR.err msg

/-- Run at most `fuel` monitored steps. -/
def runSafe : Nat → Module → Config → Mon → Res
  | 0, _, _, _ => Res.stuck
  | fuel + 1, mod, c, mo =>
      match stepSafe mod c mo with
      | SStepR.fin v m => Res.val v m
      | SStepR.err msg => Res.err msg
      | SStepR.cont c' mo' => runSafe fuel mod c' mo'

/-- Enter a module function under Safe32.  `regions` are the caller's
    allocated AND initialised byte ranges (the spec declares them). -/
def runModuleSafe (mod : Module) (fn : String) (args : List Nat) (regions : Ranges)
    (fuel : Nat) (m : Mem) : Res :=
  match mod.lookup fn with
  | none => Res.err ("unknown function " ++ fn)
  | some g =>
      match g.blocks with
      | [] => Res.err "function has no blocks"
      | (l0, (is0, t0)) :: _ =>
          runSafe fuel mod ⟨fn, l0, none, is0, t0, g.params.zip args, m.atStart, Cont.top⟩
            ⟨regions, regions⟩

/-! ## The decomposition theorems -/

/-- Refinement: whatever Safe32 returns, Flat32 returns too. -/
theorem runSafe_val (mod : Module) :
    ∀ (fuel : Nat) (c : Config) (mo : Mon) (v : Nat) (m : Mem),
      runSafe fuel mod c mo = Res.val v m → runM fuel mod c = Res.val v m := by
  intro fuel
  induction fuel with
  | zero => intro c mo v m h; cases h
  | succ f ih =>
      intro c mo v m h
      rw [runM_succ]
      cases hc : mo.check c with
      | some msg => simp only [runSafe, stepSafe, hc] at h; cases h
      | none =>
          cases hs : stepOne mod c with
          | cont c' => simp only [runSafe, stepSafe, hc, hs] at h; exact ih _ _ _ _ h
          | fin v' m' => simp only [runSafe, stepSafe, hc, hs] at h; exact h
          | err msg => simp only [runSafe, stepSafe, hc, hs] at h; cases h

/-- "The monitor never fires along the first `fuel` steps of the FLAT run."
    This is the memory-safety obligation — a statement about the Flat32
    run, so it is proved with the same `Reach`/stepping machinery. -/
def SafeRun (mod : Module) : Nat → Config → Mon → Prop
  | 0, _, _ => True
  | f + 1, c, mo =>
      mo.check c = none ∧
      match stepOne mod c with
      | StepR.cont c' => SafeRun mod f c' (mo.next c)
      | _ => True

/-! Stepping API for the obligation — the `Reach.step` analogue.  A proof
    walks the flat run with the existing `stepOne_*` lemmas and discharges
    one `Mon.check … = none` side goal per memory access. -/

theorem SafeRun.zero {mod : Module} {c : Config} {mo : Mon} : SafeRun mod 0 c mo := trivial

theorem SafeRun.step {mod : Module} {f : Nat} {c c' : Config} {mo : Mon}
    (hc : mo.check c = none) (hs : stepOne mod c = StepR.cont c')
    (h : SafeRun mod f c' (mo.next c)) : SafeRun mod (f + 1) c mo := by
  refine ⟨hc, ?_⟩
  simp only [hs]
  exact h

theorem SafeRun.fin {mod : Module} {f : Nat} {c : Config} {mo : Mon} {v : Nat} {m : Mem}
    (hc : mo.check c = none) (hs : stepOne mod c = StepR.fin v m) : SafeRun mod (f + 1) c mo := by
  refine ⟨hc, ?_⟩
  simp only [hs]

/-- Instructions that touch no memory pass the check unconditionally. -/
theorem Mon.check_bin {mo : Mon} {fn lbl : String} {prev : Option String} {op : BinOp}
    {nsw nuw : Bool} {d : String} {a b : Operand} {r : List Instr} {tm : Term} {e : Env}
    {m : Mem} {k : Cont} :
    mo.check ⟨fn, lbl, prev, Instr.bin op nsw nuw d a b :: r, tm, e, m, k⟩ = none := rfl

theorem Mon.check_alloca {mo : Mon} {fn lbl : String} {prev : Option String} {d : String}
    {n : Nat} {r : List Instr} {tm : Term} {e : Env} {m : Mem} {k : Cont} :
    mo.check ⟨fn, lbl, prev, Instr.alloca d n :: r, tm, e, m, k⟩ = none := rfl

theorem Mon.check_term {mo : Mon} {fn lbl : String} {prev : Option String} {tm : Term}
    {e : Env} {m : Mem} {k : Cont} :
    mo.check ⟨fn, lbl, prev, [], tm, e, m, k⟩ = none := rfl

/-- Agreement: on a run the monitor accepts, Safe32 IS Flat32. -/
theorem runSafe_eq (mod : Module) :
    ∀ (fuel : Nat) (c : Config) (mo : Mon),
      SafeRun mod fuel c mo → runSafe fuel mod c mo = runM fuel mod c := by
  intro fuel
  induction fuel with
  | zero => intro c mo _; rfl
  | succ f ih =>
      intro c mo h
      obtain ⟨hc, hr⟩ := h
      rw [runM_succ]
      cases hs : stepOne mod c with
      | cont c' =>
          simp only [hs] at hr
          simp only [runSafe, stepSafe, hc, hs]
          exact ih _ _ hr
      | fin v m => simp only [runSafe, stepSafe, hc, hs]
      | err msg => simp only [runSafe, stepSafe, hc, hs]

/-- The combination a Safe32 spec proof uses: a Flat32 result plus the
    safety obligation gives the identical Safe32 result. -/
theorem runSafe_of_flat {mod : Module} {fuel : Nat} {c : Config} {mo : Mon} {v : Nat} {m : Mem}
    (hflat : runM fuel mod c = Res.val v m) (hsafe : SafeRun mod fuel c mo) :
    runSafe fuel mod c mo = Res.val v m :=
  (runSafe_eq mod fuel c mo hsafe).trans hflat

end Ll
