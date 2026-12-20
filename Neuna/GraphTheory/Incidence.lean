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

/-- A dart records an edge together with one of its two endpoint incidences.
The second coordinate distinguishes the tail end from the head end, even
when the edge is a loop. -/
abbrev EndpointGraph.Dart (E : Type*) := E × Fin 2

/-- Every edge contributes two distinct darts, including a loop. -/
theorem EndpointGraph.dart_card_eq_two_mul_card_edges
    [Fintype E] :
    Fintype.card (EndpointGraph.Dart E) = 2 * Fintype.card E := by
  simp [EndpointGraph.Dart, Nat.mul_comm]

/-- A four-valent finite endpoint multigraph has twice as many edges as
vertices. Parallel edges and loops are included in both counts. -/
theorem EndpointGraph.card_edges_eq_two_mul_card_vertices_of_degree_eq_four
    [DecidableEq V] [Fintype V] [Fintype E]
    (G : EndpointGraph V E)
    (hdegree : ∀ v : V, G.degree v = 4) :
    Fintype.card E = 2 * Fintype.card V := by
  have hdegrees :
      (∑ v : V, G.degree v) = 4 * Fintype.card V := by
    calc
      (∑ v : V, G.degree v) = ∑ v : V, (4 : ℕ) := by
        apply Finset.sum_congr rfl
        intro v hv
        exact hdegree v
      _ = 4 * Fintype.card V := by simp [Nat.mul_comm]
  have hsum := G.degree_sum_eq_two_mul_card
  rw [hdegrees] at hsum
  omega

/-- A four-valent finite endpoint multigraph has four darts per vertex. -/
theorem EndpointGraph.dart_card_eq_four_mul_card_vertices_of_degree_eq_four
    [DecidableEq V] [Fintype V] [Fintype E]
    (G : EndpointGraph V E)
    (hdegree : ∀ v : V, G.degree v = 4) :
    Fintype.card (EndpointGraph.Dart E) = 4 * Fintype.card V := by
  rw [EndpointGraph.dart_card_eq_two_mul_card_edges,
    G.card_edges_eq_two_mul_card_vertices_of_degree_eq_four hdegree]
  omega

/-- The edges with exactly one endpoint in `S`. Loops never belong to the
cut, and parallel edges are counted separately. -/
def EndpointGraph.edgeCut [DecidableEq V] [Fintype E]
    (G : EndpointGraph V E) (S : Finset V) : Finset E :=
  Finset.univ.filter fun e =>
    (G.tail e ∈ S ∧ G.head e ∉ S) ∨
    (G.tail e ∉ S ∧ G.head e ∈ S)

/-- Modulo two, the size of an edge cut is the sum of the degrees in its
vertex set: each internal edge contributes two ends and each cut edge one. -/
theorem EndpointGraph.edgeCut_card_mod_two [DecidableEq V]
    [Fintype E] (G : EndpointGraph V E) (S : Finset V) :
    ((G.edgeCut S).card : ZMod 2) =
      ∑ v ∈ S, (G.degree v : ZMod 2) := by
  classical
  have hdegree :
      (∑ v ∈ S, (G.degree v : ZMod 2)) =
        ∑ e : E,
          ((if G.tail e ∈ S then (1 : ZMod 2) else 0) +
           (if G.head e ∈ S then (1 : ZMod 2) else 0)) := by
    simp_rw [EndpointGraph.degree, Nat.cast_sum, Nat.cast_add]
    rw [Finset.sum_comm]
    simp [Finset.sum_add_distrib, eq_comm]
  calc
    ((G.edgeCut S).card : ZMod 2) =
        ∑ e : E, if e ∈ G.edgeCut S then (1 : ZMod 2) else 0 := by
          simp
    _ = ∑ e : E,
          ((if G.tail e ∈ S then (1 : ZMod 2) else 0) +
           (if G.head e ∈ S then (1 : ZMod 2) else 0)) := by
          apply Finset.sum_congr rfl
          intro e he
          have h11 : (1 : ZMod 2) + 1 = 0 := by decide
          by_cases ht : G.tail e ∈ S <;>
            by_cases hh : G.head e ∈ S <;>
            simp [EndpointGraph.edgeCut, ht, hh, h11]
    _ = ∑ v ∈ S, (G.degree v : ZMod 2) := hdegree.symm

/-- Every edge cut whose vertices all have even degree has even size. -/
theorem EndpointGraph.edgeCut_card_even_of_even_degrees
    [DecidableEq V] [Fintype E]
    (G : EndpointGraph V E) (S : Finset V)
    (heven : ∀ v ∈ S, Even (G.degree v)) :
    Even (G.edgeCut S).card := by
  apply ZMod.natCast_eq_zero_iff_even.mp
  rw [EndpointGraph.edgeCut_card_mod_two]
  apply Finset.sum_eq_zero
  intro v hv
  exact ZMod.natCast_eq_zero_iff_even.mpr (heven v hv)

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
