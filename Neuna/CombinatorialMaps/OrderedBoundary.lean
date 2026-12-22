/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.CombinatorialMaps.Map4Adapter
public import Mathlib.Data.List.Dedup

/-!
# Anchored face boundaries and four-port sectors

A boundary is anchored at a supplied dart, follows positive face traversal,
and retains only first visits. At most the size of the dart carrier is needed.
Its list has no duplicates and covers exactly the existing face orbit.
Changing the anchor changes the linear presentation, not the face.
Sector p at a four-port vertex lies between p and p+1. Its face is the face
of outgoing dart p+1. The function on ports intentionally preserves repetition.
-/

@[expose] public section
namespace Neuna.CombinatorialMaps

namespace RotationMap
variable {D : Type*} [Fintype D] [DecidableEq D]

/-- First-visit positive traversal, anchored at a dart; no arbitrary face representative. -/
def orderedOrbit (f : Equiv.Perm D) (d : D) : List D :=
  (((List.range (Fintype.card D)).map (fun k => (f ^ k) d)).reverse.dedup).reverse

/-- Each dart is listed at most once in the anchored traversal. -/
theorem orderedOrbit_nodup (f : Equiv.Perm D) (d : D) : (orderedOrbit f d).Nodup := by
  exact List.nodup_reverse.mpr (List.nodup_dedup _)

/-- The bounded first-visit traversal covers exactly one permutation orbit. -/
theorem mem_orderedOrbit (f : Equiv.Perm D) (d e : D) :
    e ∈ orderedOrbit f d ↔ f.SameCycle d e := by
  simp only [orderedOrbit, List.mem_reverse, List.mem_dedup, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, _, rfl⟩
    exact (Equiv.Perm.SameCycle.refl f d).pow_right
  · intro h
    by_cases hd : d ∈ f.support
    · obtain ⟨k, hk, he⟩ := h.exists_pow_eq_of_mem_support hd
      exact ⟨k, lt_of_lt_of_le hk (Finset.card_le_univ _), he⟩
    · have fixed : f d = d := by simpa using hd
      obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
      have he : e = d := by
        rw [← hk]
        exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self fixed k
      exact ⟨0, Fintype.card_pos_iff.mpr ⟨d⟩, he.symm⟩

/-- Ordered positive boundary of the face containing the anchor dart. -/
def faceBoundary (M : RotationMap D) (d : D) : List D := orderedOrbit M.facePerm d

/-- Ordered boundaries have no duplicate dart incidences. -/
theorem faceBoundary_nodup (M : RotationMap D) (d : D) : (M.faceBoundary d).Nodup :=
  orderedOrbit_nodup _ _

/-- Boundary membership agrees with the set-valued face API. -/
theorem mem_faceBoundary (M : RotationMap D) (d e : D) :
    e ∈ M.faceBoundary d ↔ e ∈ M.faceOf d := by
  simp [faceBoundary, mem_orderedOrbit, faceOf]

/-- Forgetting the order gives precisely the original face orbit. -/
theorem faceBoundary_toFinset (M : RotationMap D) (d : D) :
    (M.faceBoundary d).toFinset = M.faceOf d := by
  ext e
  simp [mem_faceBoundary]

end RotationMap

/-- Anchored ordered boundary for an existing four-port map. -/
def Map4.faceBoundary (M : Map4 n) (d : Dart n) : List (Dart n) :=
  M.toRotationMap.faceBoundary d

/-- Sector p, between clockwise ports p and p+1, including repeated face incidences. -/
def Map4.sectorFaces (M : Map4 n) (v : Fin n) (p : ZMod 4) : Face M :=
  faceIndex M (v, p + 1)

/-- The four-port boundary has exactly its existing face as underlying dart set. -/
theorem Map4.faceBoundary_toFinset (M : Map4 n) (d : Dart n) :
    (M.faceBoundary d).toFinset = faceOf M d :=
  M.toRotationMap.faceBoundary_toFinset d

end Neuna.CombinatorialMaps
