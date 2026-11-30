import Gen.Dijkstra
import Specs.Dijkstra
/-!
# Dijkstra correctness — vocabulary + (retired) naive statement

`V` is a runtime parameter of the compiled code.  Layout (caller memory,
below the stack at `FRAME0 = 2^31`, so `4·V² + 8·V ≤ 2^31`, `V ≤ 23169`):

  * graph: `V*V` words at address 0, row-major, `0` = no edge
  * `dist` output: `V` words at address `4*V*V`
  * `sptSet`: `V` words at address `4*V*V + 4*V`
  * source vertex: `0`

The machine call is
`runModule projectM "dijkstra" [0, 4*V*V, 4*V*V + 4*V, 0, V]`.

`GraphAt V m₀` states what the C code silently assumes:
  * weights ≤ 1000 (so `dist[u] + w` cannot overflow `INT_MAX` — C would
    have UB there; the model must state it);
  * no edges touching vertices `>= V` (cells outside the graph region are
    arbitrary memory; forbidding phantom edges keeps the walk semantics
    confined to the `V`-vertex graph);
  * every vertex reachable from the source (so no `INT_MAX` sentinel
    bookkeeping in the postcondition).

The postcondition says: the final `dist` cells are exactly the
shortest-path distances — characterized by walks, independent of the
algorithm.
-/

namespace Dijkstra
open C2Lean.Dijkstra
open C2Lean Ll

/-- The graph encoded in memory, as a matrix. -/
def Wm (m₀ : Mem) (V : Nat) : W := fun u v => m₀.get (4 * (V * u + v))

/-- Admissible inputs for `V` vertices. -/
def GraphAt (V : Nat) (m₀ : Mem) : Prop :=
  (∀ u v, u < V → v < V → Wm m₀ V u v ≤ 1000) ∧
  (∀ u v, V ≤ u ∨ V ≤ v → Wm m₀ V u v = 0) ∧
  (∀ v, v < V → ∃ d, IsDist (Wm m₀ V) 0 v d)

-- NOTE (superseded): the statement below was retired once a proof existed.
-- Its phantom-edge clause `V ≤ u ∨ V ≤ v → Wm = 0` also zeroes REAL graph
-- cells (flat index V·0 + a = a ≥ V), degenerating every admissible
-- graph to a star.  See DijFinal.lean: `graphAt_forces_zero` documents
-- the degeneracy; `dijkstra_correct_fixed` (guarded weights `Wv`) is the
-- theorem.  It once also needed a bound on `m₀.next` — with a lower `next`,
-- alloca frames clobbered the caller arrays (the counterexample this
-- file used to point at).  The machine now owns the stack, so that
-- hypothesis — and the counterexample — are gone; the naive statement
-- below is provable (see DijNaive.lean).

def dijkstra_correct_type : Prop :=
  ∀ (V : Nat) (m₀ : Mem), 1 ≤ V → V ≤ 23169 → GraphAt V m₀ →
    ∃ (fuel result : Nat) (m : Mem),
      runModule projectM "dijkstra" [0, 4 * V * V, 4 * V * V + 4 * V, 0, V]
        fuel m₀ = Res.val result m ∧
      result = 0 ∧
      (∀ v, v < V → IsDist (Wm m₀ V) 0 v (m.get (4 * V * V + 4 * v)))

end Dijkstra
