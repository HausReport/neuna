module

public import QuadDart.GraphTheory.IncidenceRank
/-!
Description to follow.
-/
@[expose] public section
namespace QuadDart.GraphTheory

open Module
open scoped BigOperators

variable {V E : Type*}
/- We don't currently need cycle bases, cut spaces, Whitney duality,
geometric embeddings, or the general disconnected incidence-rank theorem.
 -/

/-- The cycle space of a graph over F₂. -/
def cycleSpace [DecidableEq V] [Fintype E]
    (G : EndpointGraph V E) :
    Submodule (ZMod 2) (E → ZMod 2) :=
  LinearMap.ker (incidenceMap G)

/-- The degree of a vertex, counting loops twice. -/
def EndpointGraph.degree [DecidableEq V] [Fintype E]
    (G : EndpointGraph V E) (v : V) : ℕ :=
  ∑ e : E,
    ((if G.tail e = v then 1 else 0) +
     (if G.head e = v then 1 else 0))


/-- Dimension of the cycle space of a connected,
    nonempty finite graph. -/
theorem finrank_cycleSpace_connected
    [DecidableEq V] [Fintype V] [Fintype E]
    [Nonempty V]
    (G : EndpointGraph V E)
    (hc : G.Connected) :
    finrank (ZMod 2) (cycleSpace G) +
      Fintype.card V = Fintype.card E + 1 := by
  have hr := incidenceRank_connected G hc
  have hn :=
    (incidenceMap G).finrank_range_add_finrank_ker
  have hRange :
      finrank (ZMod 2)
        (LinearMap.range (incidenceMap G)) =
        (incidenceMatrix G).rank := by
    unfold incidenceMap
    exact Matrix.finrank_range_mulVecLin _
  rw [hRange, Module.finrank_pi] at hn
  unfold cycleSpace
  omega

/-- Applying the incidence operator to the all-ones
    edge vector gives vertex degree parity. -/
theorem incidenceMap_ones_apply
    [DecidableEq V] [Fintype E]
    (G : EndpointGraph V E) (v : V) :
    incidenceMap G (fun _ => 1) v =
      (G.degree v : ZMod 2) := by
  change Matrix.mulVec (incidenceMatrix G)
    (fun _ => 1) v = _
  rw [Matrix.mulVec_apply_eq_sum]
  simp only [mul_one, EndpointGraph.degree,
    Nat.cast_sum, Nat.cast_add]
  apply Finset.sum_congr rfl
  intro e he
  by_cases ht : G.tail e = v <;>
    by_cases hh : G.head e = v <;>
    simp only [incidenceMatrix, ht, hh,
      ite_true, ite_false,Nat.cast_zero, Nat.cast_one]

/-- The entire edge set belongs to the cycle space
    iff every vertex has even degree. -/
theorem ones_mem_cycleSpace_iff
    [DecidableEq V] [Fintype E]
    (G : EndpointGraph V E) :
    (fun _ : E => (1 : ZMod 2)) ∈ cycleSpace G ↔
      ∀ v : V, Even (G.degree v) := by
  rw [cycleSpace, LinearMap.mem_ker]
  constructor
  · intro h v
    have hv := congrFun h v
    change incidenceMap G (fun _ => 1) v = 0 at hv
    rw [incidenceMap_ones_apply] at hv
    exact ZMod.natCast_eq_zero_iff_even.mp hv
  · intro h
    funext v
    change incidenceMap G (fun _ => 1) v = 0
    rw [incidenceMap_ones_apply]
    exact ZMod.natCast_eq_zero_iff_even.mpr (h v)

end QuadDart.GraphTheory






/- Result	Priority
Cycle space definition	Now
Vertex degree definition	Now
Cycle space dimension	Now
All-ones vector membership	Now
Decomposition into simple cycles	Later
Fundamental cycle bases	Later
Cut space	Later
Orthogonality of cycle and cut spaces	Later -/
