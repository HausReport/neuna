/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.GraphTheory

/-!
# Graph-theory regressions

These finite checks exercise endpoint-multigraph conventions: loops count
twice toward degree, parallel edges remain distinct, and loops do not cross a
vertex cut.
-/

public section

namespace Tests.GraphTheory

open Neuna.GraphTheory

/-- Two parallel edges between two vertices, together with a loop at each. -/
def parallelEdgesWithLoops : EndpointGraph (Fin 2) (Fin 4) where
  tail := fun e => if e.val < 3 then 0 else 1
  head := fun e => if e.val < 2 then 1 else if e.val = 2 then 0 else 1

/-- A single edge joining two vertices, with a third vertex isolated. -/
def bridgeWithIsolatedVertex : EndpointGraph (Fin 3) (Fin 1) where
  tail := fun _ => 0
  head := fun _ => 1

/-- Two distinct parallel edges form a length-two Eulerian circuit. -/
def twoParallelEdges : EndpointGraph (Fin 2) (Fin 2) where
  tail := fun _ => 0
  head := fun _ => 1

/-- A loop is a length-one cycle. -/
def oneLoop : EndpointGraph (Fin 1) (Fin 1) where
  tail := fun _ => 0
  head := fun _ => 0

/-- A graph with one isolated vertex and no edges. -/
def isolatedVertex : EndpointGraph (Fin 1) (Fin 0) where
  tail := Fin.elim0
  head := Fin.elim0

/-- A degree-four multigraph has twice as many edges as vertices. -/
example :
    Fintype.card (Fin 4) = 2 * Fintype.card (Fin 2) := by
  exact EndpointGraph.card_edges_eq_two_mul_card_vertices_of_degree_eq_four
    parallelEdgesWithLoops (by intro v; fin_cases v <;> decide)

/-- Counting the two incidences of each edge gives four darts per vertex. -/
example :
    Fintype.card (EndpointGraph.Dart (Fin 4)) =
      4 * Fintype.card (Fin 2) := by
  exact EndpointGraph.dart_card_eq_four_mul_card_vertices_of_degree_eq_four
    parallelEdgesWithLoops (by intro v; fin_cases v <;> decide)

/-- The two crossing edges are counted separately, while both loops stay out. -/
example :
    (parallelEdgesWithLoops.edgeCut ({0} : Finset (Fin 2))).card = 2 := by
  decide

/-- The loop at zero contributes two incident ends to its degree. -/
example : parallelEdgesWithLoops.degree (0 : Fin 2) = 4 := by
  decide

/-- The generic cut-parity theorem applies to this finite multigraph. -/
example :
    Even (parallelEdgesWithLoops.edgeCut ({0} : Finset (Fin 2))).card := by
  apply EndpointGraph.edgeCut_card_even_of_even_degrees
  intro v hv
  have hv0 : v = (0 : Fin 2) := Finset.mem_singleton.mp hv
  subst v
  decide

/-- The bridge definition detects a bridge even when the graph is disconnected. -/
example : bridgeWithIsolatedVertex.IsBridge (0 : Fin 1) := by
  intro h
  let G' := bridgeWithIsolatedVertex.deleteEdge (0 : Fin 1)
  have hAdj : ∀ a b : Fin 3, G'.Adj a b → False := by
    intro a b hadj
    obtain ⟨e, _, _⟩ := hadj
    obtain ⟨f, hne⟩ := e
    fin_cases f
    exact hne rfl
  have heq : ∀ a b : Fin 3, Relation.EqvGen G'.Adj a b → a = b := by
    intro a b hab
    induction hab with
    | rel a b hab => exact False.elim (hAdj a b hab)
    | refl a => rfl
    | symm a b hab ih => exact ih.symm
    | trans a b c hab hbc ih₁ ih₂ => exact ih₁.trans ih₂
  have h01 :=
    heq (bridgeWithIsolatedVertex.tail 0)
      (bridgeWithIsolatedVertex.head 0) h
  norm_num [bridgeWithIsolatedVertex] at h01

/-- Four-valence excludes bridges, including parallel edges and loops. -/
example (e : Fin 4) : ¬ parallelEdgesWithLoops.IsBridge e :=
  EndpointGraph.no_bridges_of_degree_eq_four parallelEdgesWithLoops
    (by intro v; fin_cases v <;> decide)
    e

/-- The route model preserves parallel edge identities in Eulerian circuits. -/
def parallelEdgesCircuit : EndpointGraph.EulerianCircuit twoParallelEdges where
  start := 0
  trail := {
    walk := .cons 0 true rfl rfl (.cons 1 false rfl rfl (.nil 0))
    edge_nodup := by simp [EndpointGraph.Walk.edges]
  }
  covers_edges := by
    intro e
    fin_cases e <;> simp [EndpointGraph.Walk.edges]

/-- The cycle convention includes loops and excludes the final repeated vertex. -/
def loopCycle : EndpointGraph.Cycle oneLoop where
  start := 0
  trail := {
    walk := .cons 0 true rfl rfl (.nil 0)
    edge_nodup := by simp [EndpointGraph.Walk.edges]
  }
  positive := by simp [EndpointGraph.Walk.edges]
  vertices_nodup := by simp [EndpointGraph.Walk.vertices]

/-- A loop itself is an Eulerian circuit and contributes two incidences. -/
def loopEulerianCircuit :
    EndpointGraph.EulerianCircuit oneLoop where
  start := 0
  trail := {
    walk := .cons 0 true rfl rfl (.nil 0)
    edge_nodup := by simp [EndpointGraph.Walk.edges]
  }
  covers_edges := by
    intro e
    fin_cases e
    simp [EndpointGraph.Walk.edges]

/-- A single isolated vertex has a length-zero Eulerian circuit. -/
def isolatedEulerianCircuit :
    EndpointGraph.EulerianCircuit isolatedVertex where
  start := 0
  trail := {
    walk := .nil 0
    edge_nodup := by simp [EndpointGraph.Walk.edges]
  }
  covers_edges := by
    intro e
    exact e.elim0

/-- Every vertex has even degree along the parallel-edge Eulerian circuit. -/
example (v : Fin 2) :
    Even (twoParallelEdges.degree v) :=
  EndpointGraph.EulerianCircuit.degree_even parallelEdgesCircuit v

/-- The necessary-direction theorem counts a loop twice in its degree. -/
example (v : Fin 1) :
    Even (oneLoop.degree v) :=
  EndpointGraph.EulerianCircuit.degree_even loopEulerianCircuit v

/-- A length-zero Eulerian circuit forces the (empty) degree to be even. -/
example (v : Fin 1) :
    Even (isolatedVertex.degree v) :=
  EndpointGraph.EulerianCircuit.degree_even isolatedEulerianCircuit v

end Tests.GraphTheory
