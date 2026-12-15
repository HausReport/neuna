module

public import QuadDart.Basic
public import QuadDart.Path

/-!
  Number of strand components containing crossings.
-/
@[expose] public section

namespace QuadDart

def componentCount (M : Map4 n) : ℕ :=
  pathCount M / 2

/-- All darts belonging to the strand component containing d. -/
def componentOf (M : Map4 n) (d : Dart n) :
    Finset (Dart n) :=
  pathOf M d ∪ pathOf M (M.edge d)

/-- The collection of all unoriented strand components. -/
def components (M : Map4 n) : Finset (Finset (Dart n)) :=
  Finset.univ.image (componentOf M)

variable {n : ℕ} (M : Map4 n)

/-- Forget the traversal direction. -/
def forgetDirection (p : Finset (Dart n)) := p ∪ reversePath M p

@[simp] theorem forgetDirection_pathOf (d : Dart n) :
    forgetDirection M (pathOf M d) = componentOf M d := by
  simp [forgetDirection, componentOf]

/-- Each component has precisely its two directed traversals as preimages. -/
theorem component_fiber (d : Dart n) :
    (paths M).filter (fun p => forgetDirection M p = componentOf M d) =
      {pathOf M d, pathOf M (M.edge d)} := by
  ext p
  rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, he⟩
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
    have hx : x ∈ componentOf M d := by
      rw [← he]
      exact Finset.mem_union_left _ ((mem_pathOf M).mpr (.refl _ _))
    rw [componentOf, Finset.mem_union, mem_path_iff M (pathOf_mem_paths M d),
      mem_path_iff M (pathOf_mem_paths M (M.edge d))] at hx
    exact hx
  · rintro (rfl | rfl)
    · exact ⟨pathOf_mem_paths M _, forgetDirection_pathOf M _⟩
    · refine ⟨pathOf_mem_paths M _, ?_⟩
      rw [forgetDirection_pathOf, componentOf, M.edge_involutive, Finset.union_comm]
      rfl

theorem pathCount_eq_twice_components :
    pathCount M = 2 * (components M).card := by
  have h : (paths M : Set (Finset (Dart n))).MapsTo (forgetDirection M) (components M) := by
    intro p hp
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hp
    rw [forgetDirection_pathOf]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  unfold pathCount
  rw [Finset.card_eq_sum_card_fiberwise h]
  calc
    _ = ∑ _c ∈ components M, 2 := by
      apply Finset.sum_congr rfl
      intro c hc
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hc
      rw [component_fiber, Finset.card_pair ((pathOf_eq_iff M).not.mpr (not_sameCycle_edge M d))]
    _ = _ := by simp [Nat.mul_comm]

theorem pathCount_even : Even (pathCount M) :=
  ⟨(components M).card, by rw [pathCount_eq_twice_components, two_mul]⟩

theorem card_components : (components M).card = componentCount M := by
  rw [componentCount, pathCount_eq_twice_components]
  omega

end QuadDart
