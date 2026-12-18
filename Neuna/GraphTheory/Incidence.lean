module

public import Mathlib
/-!
Standard Graph Incidence Matrix
-/
@[expose] public section

namespace Neuna.GraphTheory

/-- An edge-indexed multigraph, allowing loops
    and parallel edges. -/
structure EndpointGraph (V E : Type*) where
  tail : E → V
  head : E → V

/-- The degree of a vertex, counting loops twice. Distinct edge values
represent distinct edges, so parallel edges are counted separately. -/
def EndpointGraph.degree [DecidableEq V] [Fintype E]
    (G : EndpointGraph V E) (v : V) : ℕ :=
  ∑ e : E,
    ((if G.tail e = v then 1 else 0) +
     (if G.head e = v then 1 else 0))

/-- The sum of all vertex degrees is twice the number of edges. -/
theorem EndpointGraph.degree_sum_eq_two_mul_card
    [DecidableEq V] [Fintype V] [Fintype E]
    (G : EndpointGraph V E) :
    (∑ v : V, G.degree v) = 2 * Fintype.card E := by
  classical
  simp only [EndpointGraph.degree]
  rw [Finset.sum_comm]
  simp [Finset.sum_add_distrib, eq_comm]
  omega

/-- The incidence matrix over the field F₂.
    Each entry counts incident edge-ends modulo two. -/
def incidenceMatrix {V E : Type*} [DecidableEq V]
    (G : EndpointGraph V E) : Matrix V E (ZMod 2) :=
  fun v e =>
    (if G.tail e = v then 1 else 0) +
    (if G.head e = v then 1 else 0)

/-- The incidence matrix viewed as a linear map
    from edge functions to vertex functions. -/
def incidenceMap {V E : Type*}
    [DecidableEq V] [Fintype E]
    (G : EndpointGraph V E) :
    (E → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) :=
  (incidenceMatrix G).mulVecLin

/-
TODO: A loop produces a zero column.

TODO: A non-loop produces exactly two nonzero entries.

TODO: Swapping the endpoints of an edge leaves
      the incidence matrix unchanged.

TODO: The sum of every column is zero.

TODO: Multiplication by the all-ones edge vector
      gives the parity of each vertex degree.
-/

/- def testGraph : EndpointGraph (Fin 2) (Fin 3) where
  tail := fun _ => 0
  head := fun e => if e = 2 then 0 else 1

#eval List.ofFn (fun v : Fin 2 =>
  List.ofFn (fun e : Fin 3 =>
    (incidenceMatrix testGraph v e).val)) -/

end Neuna.GraphTheory
