import Gen.Qsort
set_option maxRecDepth 400000

/-!
  Spec proof for `swap` (from `examples/qsort.c`) — the acceptance-pipeline demo.

  The precondition `c_a, c_b < FRAME0` keeps the swapped cells out of the
  machine's frame region: `runModule` places `alloca` frames starting at
  `FRAME0 = 2^31`, so caller cells below it can never alias the program's
  own slots (`a`, `b`, `temp`).  In real C this disjointness is free; here
  it is a one-line bound, not a `m₀.next`-relative frame hypothesis.

  Proof shape (both cases): `rfl` for the run, `simp` to reduce the
  environment/address chains, then the memory read/write lemmas
  (`Mem.get_set_same`, `Mem.get_set_other`) with pre-proved address
  inequalities as side-condition facts.
-/

namespace C2Lean.Qsort
open Ll Spec

theorem swap_flat : swap_flat_type := by
  intro c_a c_b m₀ hpre
  simp [valid] at hpre              -- decide(...) = true  ==>  the conjunction
  have hF : FRAME0 = 2147483648 := FRAME0_val
  have ha : c_a < 2147483648 := by omega
  have hb : c_b < 2147483648 := by omega
  refine ⟨25, 0, _, rfl, ?_⟩
  simp [swapF, Env.set, List.zip, evOperand, roundup4]
  by_cases he : c_a = c_b
  · -- aliased pointers: swapping a cell with itself leaves it unchanged
    subst he
    have h1 : ¬(c_a = FRAME0) := by omega
    have h2 : ¬(c_a = FRAME0 + 4) := by omega
    have h3 : ¬(c_a = FRAME0 + 4 + 4) := by omega
    have h12 : ¬(FRAME0 = FRAME0 + 4 + 4) := by omega
    have h13 : ¬(FRAME0 + 4 = c_a) := by omega
    have h17 : ¬(FRAME0 + 4 + 4 = c_a) := by omega
    simp [h1, h2, h3, h12, h13, h17,
         Mem.get_set_same, Mem.get_set_other]
    exact rfl   -- aliased case: both conjuncts are identical, `&&` collapsed
  · -- distinct pointers: the two cells exchange contents
    have hne : ¬(c_a = c_b) := he
    have h1 : ¬(c_a = FRAME0) := by omega
    have h2 : ¬(c_a = FRAME0 + 4) := by omega
    have h4 : ¬(c_a = c_b) := hne
    have h5 : ¬(c_b = FRAME0) := by omega
    have h6 : ¬(c_b = FRAME0 + 4) := by omega
    have h7 : ¬(c_b = FRAME0 + 4 + 4) := by omega
    have h12 : ¬(FRAME0 = FRAME0 + 4 + 4) := by omega
    have h13 : ¬(FRAME0 + 4 = c_a) := by omega
    have h17 : ¬(FRAME0 + 4 + 4 = c_a) := by omega
    simp [h1, h2, h4, h5, h6, h7, h12, h13, h17,
         Mem.get_set_same, Mem.get_set_other]
    exact ⟨rfl, rfl⟩

end C2Lean.Qsort
