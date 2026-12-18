module

public import Neuna.CombinatorialMaps.Basic
/-!
# Faces of 4-valent combinatorial maps
-/
@[expose] public section
namespace Neuna.CombinatorialMaps

/-- The edge containing a given dart. -/
def edgeOf (M : Map4 n) (d : Dart n) :
    Finset (Dart n) :=
  {d, M.edge d}

/-- The collection of all edges in the map. -/
def edges (M : Map4 n) :
    Finset (Finset (Dart n)) :=
  Finset.univ.image (edgeOf M)

/-- The number of edges in the map. -/
def edgeCount (M : Map4 n) : ℕ :=
  (edges M).card

/-- The type of individual edges of a particular map. -/
abbrev Edge (M : Map4 n) :=
  {e : Finset (Dart n) // e ∈ edges M}


theorem edgeOf_edge (M : Map4 n) (d : Dart n) :
    edgeOf M (M.edge d) = edgeOf M d := by
  ext a
  simp [edgeOf, M.edge_involutive d, or_comm]

/-- Every edge consists of exactly two distinct darts. -/
theorem edgeOf_card (M : Map4 n) (d : Dart n) :
    (edgeOf M d).card = 2 := by
  unfold edgeOf
  exact Finset.card_pair (Ne.symm (M.edge_no_fixed d))

/-- Every dart identifies a unique edge. -/
theorem edgeOf_eq_of_mem (M : Map4 n)
    (d a : Dart n) (h : a ∈ edgeOf M d) :
    edgeOf M a = edgeOf M d := by
  simp only [edgeOf, Finset.mem_insert,
    Finset.mem_singleton] at h
  rcases h with h | h
  · rw [h]
  · rw [h, edgeOf_edge]

/-- The darts mapping to an edge are exactly
    the darts belonging to that edge. -/
theorem edgeOf_fiber (M : Map4 n) (d : Dart n) :
    Finset.univ.filter
      (fun a : Dart n => edgeOf M a = edgeOf M d) =
    edgeOf M d := by
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · intro h
    rw [← h]
    simp [edgeOf]
  · intro h
    exact edgeOf_eq_of_mem M d a h

theorem dart_card (n : ℕ) :
    Fintype.card (Dart n) = 4 * n := by
  simp [Dart, Fintype.card_prod, Nat.mul_comm]

/-- A four-valent map with n vertices has 2n edges. -/
theorem edgeCount_eq (M : Map4 n) :
    edgeCount M = 2 * n := by
  have htotal :
      Fintype.card (Dart n) = 2 * edgeCount M := by
    calc
      Fintype.card (Dart n) =
          ∑ e ∈ edges M,
            (Finset.univ.filter
              (fun d : Dart n => edgeOf M d = e)).card := by
        simpa only [edges, Finset.card_univ] using
          (Finset.card_eq_sum_card_image
            (edgeOf M) Finset.univ)
      _ = ∑ e ∈ edges M, (2 : ℕ) := by
        apply Finset.sum_congr rfl
        intro e he
        obtain ⟨d, _, hd⟩ :=
          Finset.mem_image.mp he
        rw [← hd, edgeOf_fiber, edgeOf_card]
      _ = 2 * edgeCount M := by
        simp [edgeCount, Nat.mul_comm]
  rw [dart_card] at htotal
  omega

theorem card_Edge (M : Map4 n) :
    Fintype.card (Edge M) = 2 * n := by
  change Fintype.card (↥(edges M)) = 2 * n
  rw [Fintype.card_coe]
  exact edgeCount_eq M


-- #check Finset.card_eq_sum_card_image
/-
TODO: edgeOf M d = edgeOf M (M.edge d).

TODO: Distinct edges are disjoint.

TODO: The edges partition the dart set.

TODO: edgeCount M = 2 * n.

TODO: Fintype.card (Edge M) = 2 * n.
-/

end Neuna.CombinatorialMaps
