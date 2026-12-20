/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.GraphTheory.IncidenceRank

/-!
# Walks, trails, cycles, and Eulerian circuits

Routes are built from edge identities rather than endpoint pairs, so loops and
parallel edges remain distinct. A Boolean on each step chooses which endpoint
is used to enter the edge.
-/
@[expose] public section

namespace Neuna.GraphTheory

universe uV uE

variable {V : Type uV} {E : Type uE}

/-- The endpoint from which an oriented traversal step enters an edge.
`true` follows `tail` to `head`; `false` traverses the edge in reverse. -/
def EndpointGraph.stepStart (G : EndpointGraph V E) (step : E × Bool) : V :=
  if step.2 then G.tail step.1 else G.head step.1

/-- The endpoint at which an oriented traversal step leaves an edge. -/
def EndpointGraph.stepEnd (G : EndpointGraph V E) (step : E × Bool) : V :=
  if step.2 then G.head step.1 else G.tail step.1

/-- A walk records each traversed edge and its direction. Loops and parallel
edges are represented by their distinct edge values. -/
inductive EndpointGraph.Walk (G : EndpointGraph V E) :
    V → V → Type (max uV uE)
  | nil (v : V) : Walk G v v
  | cons {u v w : V} (e : E) (forward : Bool)
      (hstart : G.stepStart (e, forward) = u)
      (hend : G.stepEnd (e, forward) = v)
      (rest : Walk G v w) : Walk G u w

namespace EndpointGraph.Walk

/-- The edge sequence traversed by a walk. -/
def edges {G : EndpointGraph V E} {u v : V} :
    Walk G u v → List E
  | .nil _ => []
  | .cons e _ _ _ rest => e :: rest.edges

/-- The vertex sequence visited by a walk, including both endpoints. -/
def vertices {G : EndpointGraph V E} {u v : V} :
    Walk G u v → List V
  | .nil x => [x]
  | .cons _ _ _ _ rest => u :: rest.vertices

/-- A walk's vertex sequence has one more entry than its edge sequence. -/
theorem vertices_length_eq_edges_length_add_one
    {G : EndpointGraph V E} {u v : V} (walk : Walk G u v) :
    walk.vertices.length = walk.edges.length + 1 := by
  induction walk with
  | nil x => simp [vertices, edges]
  | cons e forward hstart hend rest ih =>
      simp [vertices, edges, ih]

/-- The number of traversed edge-end incidences at a vertex. -/
def incidenceCount [DecidableEq V] {G : EndpointGraph V E}
    {u v : V} (walk : Walk G u v) (x : V) : ℕ :=
  match walk with
  | .nil _ => 0
  | .cons e _ _ _ rest =>
      (if G.tail e = x then 1 else 0) +
        (if G.head e = x then 1 else 0) + rest.incidenceCount x

/-- The number of steps that leave a given vertex. -/
def startCount [DecidableEq V] {G : EndpointGraph V E}
    {u v : V} (walk : Walk G u v) (x : V) : ℕ :=
  match walk with
  | .nil _ => 0
  | .cons e forward _ _ rest =>
      (if G.stepStart (e, forward) = x then 1 else 0) +
        rest.startCount x

/-- The number of steps that arrive at a given vertex. -/
def endCount [DecidableEq V] {G : EndpointGraph V E}
    {u v : V} (walk : Walk G u v) (x : V) : ℕ :=
  match walk with
  | .nil _ => 0
  | .cons e forward _ _ rest =>
      (if G.stepEnd (e, forward) = x then 1 else 0) +
        rest.endCount x

/-- In a closed walk, arrivals and departures at each vertex occur equally
often. -/
theorem startCount_add_finish_indicator_eq_endCount_add_start_indicator
    [DecidableEq V] {G : EndpointGraph V E} {u v : V}
    (walk : Walk G u v) (x : V) :
    walk.startCount x + (if v = x then 1 else 0) =
      walk.endCount x + (if u = x then 1 else 0) := by
  induction walk with
  | nil y => simp [startCount, endCount]
  | cons e forward hstart hend rest ih =>
      simp [startCount, endCount, hstart, hend] at ih ⊢
      omega

/-- The incidence count is the sum of steps that leave and enter a vertex. -/
theorem incidenceCount_eq_startCount_add_endCount [DecidableEq V]
    {G : EndpointGraph V E} {u v : V}
    (walk : Walk G u v) (x : V) :
    walk.incidenceCount x =
      walk.startCount x + walk.endCount x := by
  induction walk with
  | nil y => rfl
  | cons e forward hstart hend rest ih =>
      cases forward <;>
        simp [incidenceCount, startCount, endCount, stepStart, stepEnd,
          ih, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

/-- The incidence count of a closed walk is even at every vertex. -/
theorem incidenceCount_even_of_closed [DecidableEq V]
    {G : EndpointGraph V E} {v : V}
    (walk : Walk G v v) (x : V) :
    Even (walk.incidenceCount x) := by
  have hbalance :=
    startCount_add_finish_indicator_eq_endCount_add_start_indicator walk x
  have hcounts : walk.startCount x = walk.endCount x := by
    omega
  rw [incidenceCount_eq_startCount_add_endCount, hcounts]
  exact ⟨walk.startCount x, by omega⟩

/-- The incidence count agrees with summing the endpoint incidences of the
walk's edge sequence, independent of each step's chosen direction. -/
theorem incidenceCount_eq_sum_edges [DecidableEq V]
    {G : EndpointGraph V E} {u v : V}
    (walk : Walk G u v) (x : V) :
    walk.incidenceCount x =
      (walk.edges.map fun e =>
        (if G.tail e = x then 1 else 0) +
          (if G.head e = x then 1 else 0)).sum := by
  induction walk with
  | nil y => rfl
  | cons e forward hstart hend rest ih =>
      simp [incidenceCount, edges, ih, Nat.add_assoc]

end EndpointGraph.Walk

/-- A trail is a walk that does not traverse any edge identity twice. -/
structure EndpointGraph.Trail (G : EndpointGraph V E) (u v : V) where
  walk : EndpointGraph.Walk G u v
  edge_nodup : walk.edges.Nodup

/-- A cycle is a positive-length closed trail with no repeated vertices
apart from its coincident initial and terminal vertices. -/
structure EndpointGraph.Cycle (G : EndpointGraph V E) where
  start : V
  trail : EndpointGraph.Trail G start start
  positive : trail.walk.edges ≠ []
  vertices_nodup : trail.walk.vertices.dropLast.Nodup

/-- An Eulerian circuit is a closed trail that traverses every edge exactly
once. Its start vertex permits a length-zero circuit at an isolated vertex. -/
structure EndpointGraph.EulerianCircuit (G : EndpointGraph V E) where
  start : V
  trail : EndpointGraph.Trail G start start
  covers_edges : ∀ e : E, e ∈ trail.walk.edges

/-- An Eulerian circuit forces every vertex of the graph to have even
degree. This is the necessary direction of Euler's theorem. -/
theorem EndpointGraph.EulerianCircuit.degree_even
    [DecidableEq V] [Fintype E]
    {G : EndpointGraph V E} (circuit : EndpointGraph.EulerianCircuit G)
    (v : V) : Even (G.degree v) := by
  classical
  let incidence : E → ℕ := fun e =>
    (if G.tail e = v then 1 else 0) +
      (if G.head e = v then 1 else 0)
  have hEdges :
      circuit.trail.walk.edges.toFinset = Finset.univ := by
    ext e
    simp [circuit.covers_edges]
  have hsum :
      (∑ e : E, incidence e) =
        (circuit.trail.walk.edges.map incidence).sum := by
    rw [← hEdges, List.sum_toFinset incidence circuit.trail.edge_nodup]
  have hdegree :
      G.degree v = circuit.trail.walk.incidenceCount v := by
    change (∑ e : E, incidence e) = _
    rw [hsum]
    exact (EndpointGraph.Walk.incidenceCount_eq_sum_edges
      circuit.trail.walk v).symm
  rw [hdegree,
    EndpointGraph.Walk.incidenceCount_eq_startCount_add_endCount]
  have hcounts :
      circuit.trail.walk.startCount v =
        circuit.trail.walk.endCount v := by
    have hbalance :=
      EndpointGraph.Walk.startCount_add_finish_indicator_eq_endCount_add_start_indicator
        circuit.trail.walk v
    omega
  rw [hcounts]
  exact ⟨circuit.trail.walk.startCount v, by omega⟩

end Neuna.GraphTheory
