/-!
  # Executable spec checks — shared by every generated program

  `c2lean.py` emits, next to each Bool-valued spec `<fn>_cspec_type`, an
  executable twin `<fn>_ccheck` returning a `CVerdict`; the generated
  counterexample-search runner (`…Fuzz.lean`, `tools/fuzz.py`) evaluates
  them on random inputs.  These definitions are program-independent, so
  they live here rather than in every generated file (generated programs
  in different namespaces can then be imported side by side).
-/

namespace C2Lean

/-- Verdict of one executable spec check (counterexample search). -/
inductive CVerdict where
  | pre               -- precondition false on this sample (nothing claimed)
  | ok                -- ran; postcondition holds
  | violated          -- ran; postcondition FALSE: counterexample
  | ub (msg : String) -- machine returned an error (UB detection, Phase 1+)
  | stuck             -- fuel exhausted: inconclusive
  | big               -- sample declares more memory than the fuzzer samples
                      -- (Safe32 `valid` regions over `fuzzRegionBudget`):
                      -- skipped before the precondition is evaluated
  deriving Repr

def CVerdict.tag : CVerdict → String
  | .pre => "pre" | .ok => "ok" | .violated => "VIOLATED"
  | .ub _ => "UB" | .stuck => "stuck" | .big => "big"

/-- Sampling budget of the counterexample search: total bytes of a
    sample's declared regions.  Keeps precondition evaluation (e.g. a
    `SmallAt` over every element) cheap; it restricts what is SAMPLED,
    never what a spec states. -/
def fuzzRegionBudget : Nat := 4096

def fuzzRegionsOk (rs : List (Nat × Nat)) : Bool :=
  (rs.map (·.2)).foldl (· + ·) 0 ≤ fuzzRegionBudget

end C2Lean
