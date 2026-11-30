import C2Lean.Proof.Reach
import Gen.Qsort
/-!
# The qsort-calibrated stepping tactics

`nrm`/`norm` (normalization with the qsort functions unfolded) and the
steppers built on them (`runI`, `brn`, `run`, `qstep`, `runQ`, `runQb`,
`stpQ`, …).  They name qsort's functions (`swapF`, `partitionF`, …), so
they are defined here, where those names are in scope: a tactic macro's
identifiers resolve where the macro is DEFINED (hygiene), not where it is
used.  The program-independent tooling stays in `C2Lean/Proof/Reach.lean`.
-/

namespace C2Lean.Qsort
open Ll

macro "norm" : tactic => `(tactic| simp (disch := omega) only [Mem.get_set_eq', Mem.get_set_ne', blkCfg, swapF, partitionF, quickSortF, sortF, List.lookup, evOperand, Env.get_set', Env.get_cons, Env.get_nil, roundup4_4, Nat.add_assoc, Nat.reduceAdd, reduceIte, String.reduceEq, String.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ite_true, ite_false, Mem.get_withNext, Mem.set_next, Mem.get_of_next_update, Mem.next_atStart, Mem.cells_atStart, Mem.get_atStart, List.zip, List.zipWith, List.map] )

macro "stp" : tactic => `(tactic| (apply Reach.step'; · rfl))

syntax "nrm" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| nrm $[[$xs,*]]?) => do
    let xs := xs.map (·.getElems) |>.getD #[]
    `(tactic| simp (disch := omega) only [Mem.get_set_eq', Mem.get_set_ne', blkCfg, swapF, partitionF, quickSortF, sortF, List.lookup, evOperand, Env.get_set', Env.get_cons, Env.get_nil, roundup4_4, Nat.add_assoc, Nat.reduceAdd, reduceIte, String.reduceEq, String.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ite_true, ite_false, Mem.get_withNext, Mem.set_next, Mem.get_of_next_update, Mem.next_atStart, Mem.cells_atStart, Mem.get_atStart, List.zip, List.zipWith, List.map, evBin, evRel, w32_nat, w32_add, w32_sub, w32_dec, w32_gep, sgn_small, Int.ofNat_lt, Int.ofNat_le, Nat.add_zero, gt_iff_lt, ge_iff_le, ne_eq, Nat.reduceEqDiff, not_false_eq_true, nat_eq_false, Int.reduceLT, Nat.reduceLT, Nat.reduceBEq, decide_eq_true_eq, $xs,*])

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

end C2Lean.Qsort
