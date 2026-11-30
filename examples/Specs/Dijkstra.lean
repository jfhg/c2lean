import C2Lean.Semantics.Flat32
/-!
# Dijkstra spec vocabulary (linked from dijkstra.c via `//@ using Specs.Dijkstra;`)

The propositions `dijkstra.c` states in its `//@` comments are applications
of the definitions here.  Layering rule: a `using`-ed vocabulary module may
import the machine (`Flat32`) and the spec library, but NEVER the generated
`C2Lean.Programs` — the generated file imports THIS module.
Lives under examples/Specs/, NOT in the C2Lean kernel library.

Moved here (from `Proofs/DijkstraSpec.lean` and the proof files) so that
the generated spec, the hand-written mountain proof, and any prover kit
share ONE definition of what "shortest path" means.
-/

namespace Dijkstra
open Ll

/-- Edge weight matrix: `W u v = 0` means no edge `u → v`. -/
abbrev W := Nat → Nat → Nat

/-- `Walk W src vs` — `vs` is a walk from `src`, stored in reverse:
    `vs = [v, ..., src]`, consecutive `u :: vs` carrying edge `u → v`. -/
inductive Walk : W → Nat → List Nat → Prop where
  | single (W : W) (s : Nat) : Walk W s [s]
  | extend {W : W} {s u v : Nat} {vs : List Nat}
      (h : Walk W s (u :: vs)) (huv : W u v > 0) : Walk W s (v :: u :: vs)

/-- Total weight of a reversed walk. -/
def walkWeight (W : W) : List Nat → Nat
  | [] => 0
  | [_] => 0
  | a :: b :: t => W b a + walkWeight W (b :: t)

/-- `d` is the shortest-path distance from `src` to `v`: attained by some
    walk and a lower bound for all walks. -/
def IsDist (W : W) (src v d : Nat) : Prop :=
  (∃ vs : List Nat, Walk W src vs ∧ vs.head? = some v ∧ walkWeight W vs = d) ∧
  (∀ vs : List Nat, Walk W src vs → vs.head? = some v → d ≤ walkWeight W vs)

/-- The graph restricted to the `V` real vertices (no phantom edges by
    construction). -/
def Wv (m₀ : Mem) (V : Nat) : W :=
  fun u v => if u < V ∧ v < V then m₀.get (4 * (V * u + v)) else 0

theorem Wv_pos {m₀ : Mem} {V u v : Nat} (h : Wv m₀ V u v > 0) : u < V ∧ v < V := by
  unfold Wv at h; split at h
  · assumption
  · omega

/-- Admissible inputs: weights ≤ 1000 (no signed overflow near the
    `INT_MAX` sentinel), every vertex reachable from the source. -/
def GraphAtV (V : Nat) (m₀ : Mem) : Prop :=
  (∀ u v, u < V → v < V → Wv m₀ V u v ≤ 1000) ∧
  (∀ v, v < V → ∃ d, IsDist (Wv m₀ V) 0 v d)

/-! ## The named spec clauses used by `dijkstra.c`

The generated skeleton binds the C parameters as arbitrary Nats; the
layout convention (graph at 0, dist at 4·V², sptSet after it, source 0)
is stated HERE, as reviewable hypotheses — not hidden in the call.  The
size of `V` is bounded by the `valid` regions of the Safe32 spec (the
arrays must lie below the stack), not here. -/

def dij_pre (V src g d s : Nat) (m₀ : Mem) : Prop :=
  1 ≤ V ∧ src = 0 ∧ g = 0 ∧ d = 4 * V * V ∧ s = d + 4 * V ∧
    GraphAtV V m₀

def dij_post (V d : Nat) (m₀ : Mem) (cur : Nat → Nat) : Prop :=
  ∀ v, v < V → IsDist (Wv m₀ V) 0 v (cur (d + 4 * v))

end Dijkstra
