import Proofs.DijFinal
/-! The historically-retired naive statement `dijkstra_correct_type` —
    the one that was FALSE when frames started at `m₀.next` (a small
    `next` let the `alloca` frame clobber the `dist` array; this file
    used to contain that machine-checked counterexample) — is now a
    THEOREM: the machine owns the stack (frames start at `FRAME0`), so
    `m₀.next` cannot influence a run at all. -/
namespace Dijkstra
open C2Lean.Dijkstra
open Ll C2Lean

theorem dijkstra_correct_naive : dijkstra_correct_type := by
  intro V m₀ hV1 hV hG
  exact dijkstra_correct_with_next V m₀ hV1 hV hG

end Dijkstra
