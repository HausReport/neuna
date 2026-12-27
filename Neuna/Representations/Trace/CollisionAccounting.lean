/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.CombinatorialMaps.RotationMapSearch
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Shared finite-partition accounting for generated joints. The embedding accommodates
interior darts of tangles without assigning inherited circle decorations to fictitious darts. -/

set_option linter.missingDocs true

@[expose] public section
namespace Neuna.Representations.CollisionAccounting
open Neuna.CombinatorialMaps

/-- Generated-joint counts on occupied components. Original dart-free circles are added by
callers, as zeros for the old distribution or as inherited counts for the total distribution. -/
def componentCounts {α D : Type*} [DecidableEq α] [DecidableEq D]
    (components : Finset (Finset D)) (joints : Finset (Finset α)) (embed : α → D) :
    Multiset Nat :=
  components.val.map fun C => (joints.filter fun joint => joint.image embed ⊆ C).card

/-- Each occupied component contributes one count, including components with no collision. -/
@[simp] theorem componentCounts_card {α D : Type*} [DecidableEq α] [DecidableEq D]
    (components : Finset (Finset D)) (joints : Finset (Finset α)) (embed : α → D) :
    (componentCounts components joints embed).card = components.card := by
  simp [componentCounts]

/-- Each joint lies in exactly one occupied component when its two ends are connected.
Consequently the component counts sum to the number of joints. This is finite incidence
accounting; it needs neither planarity nor compatibility of inherited arrows. -/
theorem componentCounts_sum {α D : Type*} [DecidableEq α] [Fintype D] [DecidableEq D]
    (M : RotationMap D) (joints : Finset (Finset α)) (embed : α → D) (pair : α → α)
    (hj : ∀ joint ∈ joints, ∃ d, joint = {d, pair d})
    (hc : ∀ d, M.sameGraphComponent (embed d) (embed (pair d))) :
    (componentCounts (RotationMap.Search.components M) joints embed).sum = joints.card := by
  classical
  have owner : ∀ joint ∈ joints, ∃! C,
      C ∈ RotationMap.Search.components M ∧ joint.image embed ⊆ C := by
    intro joint hmem
    obtain ⟨d, rfl⟩ := hj joint hmem
    let C := RotationMap.Search.close M {embed d}
    have hsub : ({d, pair d} : Finset α).image embed ⊆ C := by
      intro x hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      rcases Finset.mem_insert.mp he with rfl | he
      · exact (RotationMap.Search.mem_close M _ _).mpr (.refl _)
      · have he' := Finset.mem_singleton.mp he
        subst e
        exact (RotationMap.Search.mem_close M _ _).mpr (hc d)
    refine ⟨C, ⟨Finset.mem_image.mpr ⟨embed d, Finset.mem_univ _, rfl⟩, hsub⟩, ?_⟩
    intro other ho
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp ho.1
    have he : M.sameGraphComponent e (embed d) :=
      (RotationMap.Search.mem_close M _ _).mp
        (ho.2 (Finset.mem_image_of_mem embed (by simp)))
    ext x
    change x ∈ RotationMap.Search.close M {e} ↔ x ∈ RotationMap.Search.close M {embed d}
    simp only [RotationMap.Search.mem_close]
    exact ⟨fun h => .trans _ _ _ he.symm h, fun h => .trans _ _ _ he h⟩
  change (∑ C ∈ RotationMap.Search.components M,
    (joints.filter fun joint => joint.image embed ⊆ C).card) = joints.card
  simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro joint hjoint
  obtain ⟨C, hC, huniq⟩ := owner joint hjoint
  have heq (other) (ho : other ∈ RotationMap.Search.components M) :
      joint.image embed ⊆ other ↔ other = C :=
    ⟨fun h => huniq other ⟨ho, h⟩, fun h => h ▸ hC.2⟩
  calc
    (∑ other ∈ RotationMap.Search.components M,
        if joint.image embed ⊆ other then 1 else 0) =
        ∑ other ∈ RotationMap.Search.components M, if other = C then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro other ho
      simp only [heq other ho]
    _ = 1 := by simp [hC.1]

end Neuna.Representations.CollisionAccounting
