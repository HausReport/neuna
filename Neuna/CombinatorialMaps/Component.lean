module

public import Neuna.CombinatorialMaps.Basic
public import Neuna.CombinatorialMaps.Path

/-!
  Number of strand components containing crossings.
-/
@[expose] public section

namespace Neuna.CombinatorialMaps

def componentCount (M : Map4 n) : ℕ :=
  pathCount M / 2

/-- All darts belonging to the strand component containing d. -/
def componentOf (M : Map4 n) (d : Dart n) :
    Finset (Dart n) :=
  pathOf M d ∪ pathOf M (M.edge d)

/-- The collection of all unoriented strand components. -/
def components (M : Map4 n) : Finset (Finset (Dart n)) :=
  Finset.univ.image (componentOf M)

/-- The crossings visited by a set of darts. -/
def componentVertices (C : Finset (Dart n)) : Finset (Fin n) :=
  C.image Prod.fst

/-- A vertex is visited by a component exactly when one of its darts is in it. -/
@[simp] theorem mem_componentVertices {C : Finset (Dart n)} {v : Fin n} :
    v ∈ componentVertices C ↔ ∃ d ∈ C, d.1 = v := by
  simp [componentVertices]

/-- The common crossings of two strand components. -/
def componentIntersection (C D : Finset (Dart n)) : Finset (Fin n) :=
  componentVertices C ∩ componentVertices D

@[simp] theorem mem_componentIntersection {C D : Finset (Dart n)} {v : Fin n} :
    v ∈ componentIntersection C D ↔
      (∃ d ∈ C, d.1 = v) ∧ (∃ d ∈ D, d.1 = v) := by
  simp [componentIntersection]

@[simp] theorem componentIntersection_comm (C D : Finset (Dart n)) :
    componentIntersection C D = componentIntersection D C :=
  Finset.inter_comm _ _

variable {n : ℕ} (M : Map4 n)

theorem componentOf_opposite_closed {d x : Dart n}
    (h : x ∈ componentOf M d) : opposite x ∈ componentOf M d := by
  rcases Finset.mem_union.mp h with hx | hx
  · have hs : (pathPerm M).SameCycle d x := (mem_pathOf M).mp hx
    have he := sameCycle_edge M hs
    have hnext : (pathPerm M).SameCycle (M.edge x) (opposite x) := by
      have hh := (Equiv.Perm.SameCycle.refl (pathPerm M) (M.edge x)).apply_right
      change (pathPerm M).SameCycle (M.edge x) (opposite (M.edge (M.edge x))) at hh
      rw [M.edge_involutive] at hh
      exact hh
    have hcycle : (pathPerm M).SameCycle (M.edge d) (opposite x) := by
      exact he.trans hnext
    have hmem : opposite x ∈ pathOf M (M.edge d) :=
      (mem_pathOf M).mpr hcycle
    exact Finset.mem_union_right _ hmem
  · have hs : (pathPerm M).SameCycle (M.edge d) x := (mem_pathOf M).mp hx
    have he := sameCycle_edge M hs
    rw [M.edge_involutive] at he
    have he' : (pathPerm M).SameCycle d (M.edge x) := he
    have hnext : (pathPerm M).SameCycle (M.edge x) (opposite x) := by
      have hh := (Equiv.Perm.SameCycle.refl (pathPerm M) (M.edge x)).apply_right
      change (pathPerm M).SameCycle (M.edge x) (opposite (M.edge (M.edge x))) at hh
      rw [M.edge_involutive] at hh
      exact hh
    have hcycle : (pathPerm M).SameCycle d (opposite x) := by
      exact he'.trans hnext
    have hmem : opposite x ∈ pathOf M d :=
      (mem_pathOf M).mpr hcycle
    exact Finset.mem_union_left _ hmem

theorem componentOf_edge_closed {d x : Dart n}
    (h : x ∈ componentOf M d) : M.edge x ∈ componentOf M d := by
  rcases Finset.mem_union.mp h with hx | hx
  · have hs : (pathPerm M).SameCycle d x := (mem_pathOf M).mp hx
    have he := sameCycle_edge M hs
    exact Finset.mem_union_right _ ((mem_pathOf M).mpr he)
  · have hs : (pathPerm M).SameCycle (M.edge d) x := (mem_pathOf M).mp hx
    have he := sameCycle_edge M hs
    have he' : (pathPerm M).SameCycle d (M.edge x) := by
      rw [M.edge_involutive] at he
      exact he
    exact Finset.mem_union_left _ ((mem_pathOf M).mpr he')

theorem componentOf_eq_of_mem {d x : Dart n}
    (h : x ∈ componentOf M d) : componentOf M x = componentOf M d := by
  rcases Finset.mem_union.mp h with hx | hx
  · have hs : (pathPerm M).SameCycle d x := (mem_pathOf M).mp hx
    have hpath : pathOf M x = pathOf M d :=
      (pathOf_eq_iff M).mpr hs.symm
    have hedge : pathOf M (M.edge x) = pathOf M (M.edge d) :=
      (pathOf_eq_iff M).mpr (sameCycle_edge M hs).symm
    simp only [componentOf, hpath, hedge]
  · have hs : (pathPerm M).SameCycle (M.edge d) x := (mem_pathOf M).mp hx
    have hpath : pathOf M x = pathOf M (M.edge d) :=
      (pathOf_eq_iff M).mpr hs.symm
    have hedge : pathOf M (M.edge x) = pathOf M d := by
      apply (pathOf_eq_iff M).mpr
      have he := sameCycle_edge M hs
      rw [M.edge_involutive] at he
      exact he.symm
    simp only [componentOf, hpath, hedge, Finset.union_comm]

/-- Distinct unoriented strand components have disjoint dart sets. -/
theorem componentOf_disjoint {d e : Dart n}
    (h : componentOf M d ≠ componentOf M e) :
    Disjoint (componentOf M d) (componentOf M e) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  have hdx := componentOf_eq_of_mem M hx
  have hex := componentOf_eq_of_mem M hy
  exact h (hdx.symm.trans hex)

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

end Neuna.CombinatorialMaps
