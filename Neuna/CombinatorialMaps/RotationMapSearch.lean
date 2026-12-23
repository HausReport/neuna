/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.CombinatorialMaps.RotationMap

/-! Executable occupied-component search for arbitrary finite rotation maps.
This additive algorithm leaves the established Map4 search API unchanged. -/

@[expose] public section
namespace Neuna.CombinatorialMaps.RotationMap.Search
variable {D : Type*} [Fintype D] [DecidableEq D] (M : RotationMap D)

/-- One saturation round using edges and both cyclic rotation directions. -/
def expand (s : Finset D) : Finset D :=
  s ∪ (s.image M.edge ∪ s.image M.rotation ∪ s.image M.rotation.symm)

/-- Saturate a finite dart set, terminating by strictly decreasing unvisited darts. -/
def close (s : Finset D) : Finset D :=
  if _h : expand M s = s then s else close (expand M s)
termination_by Fintype.card D - s.card
decreasing_by
  have hlt := Finset.card_lt_card (show s ⊂ expand M s from
    ⟨Finset.subset_union_left, fun h' => _h (Finset.Subset.antisymm h' Finset.subset_union_left)⟩)
  have := Finset.card_le_univ (expand M s)
  omega

/-- Saturation includes its input and is a fixed point of expansion. -/
theorem closed (s : Finset D) : s ⊆ close M s ∧ expand M (close M s) = close M s := by
  induction s using close.induct M with
  | case1 s h => rw [close, dite_eq_left h]; exact ⟨by rfl, h⟩
  | case2 s h ih =>
    rw [close, dite_eq_right h]
    exact ⟨Finset.subset_union_left.trans ih.1, ih.2⟩

/-- Saturation cannot leave the occupied graph component of its starting darts. -/
theorem sound (d : D) (s : Finset D) (h : ∀ x ∈ s, M.sameGraphComponent d x) :
    ∀ x ∈ close M s, M.sameGraphComponent d x := by
  induction s using close.induct M with
  | case1 s he => rw [close, dite_eq_left he]; exact h
  | case2 s he ih =>
    rw [close, dite_eq_right he]
    apply ih
    intro x hx
    simp only [expand, Finset.mem_union, Finset.mem_image] at hx
    rcases hx with hx | ((⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩)
    · exact h x hx
    · exact .trans _ _ _ (h y hy) (.rel _ _ (Or.inl rfl))
    · exact .trans _ _ _ (h y hy) (.rel _ _ (Or.inr rfl))
    · exact .trans _ _ _ (h y hy) (.symm _ _ (.rel _ _ (Or.inr
        (M.rotation.apply_symm_apply y).symm)))

/-- Executable search agrees with the equivalence closure defining graph connectivity. -/
theorem mem_close (d e : D) : e ∈ close M {d} ↔ M.sameGraphComponent d e := by
  refine ⟨sound M d {d} (by simp [RotationMap.sameGraphComponent, Relation.EqvGen.refl]) e, ?_⟩
  let s := close M {d}
  have step (x y : D) (h : M.graphStep x y) : x ∈ s ↔ y ∈ s := by
    have add (f : D → D) (hf : s.image f ⊆ expand M s) (z : D) (hz : z ∈ s) : f z ∈ s := by
      have ha := hf (Finset.mem_image_of_mem f hz)
      rwa [(closed M {d}).2] at ha
    have edge := add M.edge (by unfold expand; exact
      Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_right))
    rcases h with rfl | rfl
    · exact ⟨edge x, fun hx => M.edge_involutive x ▸ edge _ hx⟩
    · constructor
      · exact add M.rotation (Finset.subset_union_right.trans
          (Finset.subset_union_left.trans Finset.subset_union_right)) x
      · intro hx
        have ht := add M.rotation.symm (Finset.subset_union_right.trans
          Finset.subset_union_right) _ hx
        rwa [M.rotation.symm_apply_apply] at ht
  intro h
  have transfer {a b} (hab : M.sameGraphComponent a b) : a ∈ s ↔ b ∈ s := by
    induction hab with
    | rel x y h => exact step x y h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ij => exact ih.trans ij
  exact (transfer h).mp ((closed M {d}).1 (Finset.mem_singleton_self _))

/-- Distinct finite occupied components, represented by their saturated dart sets. -/
def components : Finset (Finset D) := Finset.univ.image (fun d => close M {d})

/-- Count occupied components; metadata for isolates or original circles is separate. -/
def componentCount : ℕ := (components M).card

end Neuna.CombinatorialMaps.RotationMap.Search
