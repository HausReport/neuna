/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.Tangle.Faces

/-! Euler counts for boundary-connected source tangles.
The main theorem counts the actual enumerated interior face-boundary orbits.
Its boundary-component hypothesis excludes source circles and detached interior
components, precisely the case where no geometric boundary-walk merger is needed. -/

@[expose] public section
namespace Neuna.Representations
open Neuna.CombinatorialMaps

namespace TangleBoundary
variable {n m : ℕ}

/-- Label an occupied capped vertex; every boundary end has the exterior label. -/
def capVertexLabel : TangleDart n m → Fin n ⊕ Unit
  | .inl d => .inl d.1
  | .inr _ => .inr ()

/-- Capped vertex labels stay fixed under each positive rotation. -/
theorem cap_label_rotation (d : TangleDart n m) :
    capVertexLabel (TangleMap.capRotation n m d) = capVertexLabel d := by
  cases d <;> rfl

/-- A capped rotation cycle never changes its occupied vertex label. -/
theorem cap_label_same_cycle {d e : TangleDart n m}
    (h : (TangleMap.capRotation n m).SameCycle d e) : capVertexLabel d = capVertexLabel e := by
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  clear h
  symm
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, cap_label_rotation]; exact ih

/-- Interior rotation cycles lift from the existing four-port map unchanged. -/
theorem cap_interior_same_cycle {d e : Dart n} (h : (rotatePerm n).SameCycle d e) :
    (TangleMap.capRotation n m).SameCycle (.inl d) (.inl e) := by
  obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
  have hp (j : ℕ) : (TangleMap.capRotation n m ^ j) (.inl d) =
      .inl ((rotatePerm n ^ j) d) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, TangleMap.cap_rotation_interior,
        pow_succ', Equiv.Perm.mul_apply]
      rfl
  have hh : (TangleMap.capRotation n m).SameCycle (.inl d)
      ((TangleMap.capRotation n m ^ k) (.inl d)) :=
    (Equiv.Perm.SameCycle.refl _ _).pow_right
  rwa [hp, hk] at hh

/-- Every boundary end belongs to the one occupied exterior cap vertex. -/
theorem cap_boundary_same_cycle (hm : 0 < m) (a b : Fin (2 * m)) :
    (TangleMap.capRotation n m).SameCycle (.inr a) (.inr b) := by
  obtain ⟨k, hk⟩ := (boundary_same_cycle hm a b).exists_nat_pow_eq
  have hp (j : ℕ) : (TangleMap.capRotation n m ^ j) (.inr a) =
      .inr ((finRotate (2 * m) ^ j) a) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, TangleMap.cap_rotation_boundary,
        pow_succ', Equiv.Perm.mul_apply]
  have hh : (TangleMap.capRotation n m).SameCycle (.inr a)
      ((TangleMap.capRotation n m ^ k) (.inr a)) :=
    (Equiv.Perm.SameCycle.refl _ _).pow_right
  rwa [hp, hk] at hh

/-- Capped occupied vertices are exactly the original crossings and the exterior cap. -/
theorem cap_same_cycle_iff_label (hm : 0 < m) (d e : TangleDart n m) :
    (TangleMap.capRotation n m).SameCycle d e ↔ capVertexLabel d = capVertexLabel e := by
  refine ⟨cap_label_same_cycle, ?_⟩
  intro h
  cases d with
  | inl d =>
    cases e with
    | inl e =>
      exact cap_interior_same_cycle ((rotatePerm_sameCycle_iff d e).mpr (Sum.inl.inj h))
    | inr b => cases h
  | inr a =>
    cases e with
    | inl e => cases h
    | inr b => exact cap_boundary_same_cycle hm a b

end TangleBoundary

namespace TangleMap
variable {n m : ℕ}

/-- Original graph connectivity uses univalent boundary ends, not the exterior cap. -/
def underlyingMap (M : TangleMap n m) : RotationMap (TangleDart n m) where
  edge := M.edge
  edge_involutive := M.edge_involutive
  edge_no_fixed := M.edge_no_fixed
  rotation := Equiv.sumCongr (rotatePerm n) (Equiv.refl _)

/-- Every occupied original graph component contains a boundary endpoint.
The finite search condition is equivalent to graph connectivity by `Search.mem_close`. -/
def EveryComponentMeetsBoundary (M : TangleMap n m) : Prop :=
  ∀ d, ∃ b : Fin (2 * m), Sum.inr b ∈ RotationMap.Search.close M.underlyingMap {d}

/-- The component-boundary hypothesis can be checked directly on finite sources. -/
instance (M : TangleMap n m) : Decidable M.EveryComponentMeetsBoundary :=
  inferInstanceAs (Decidable (∀ d, ∃ b : Fin (2 * m),
    Sum.inr b ∈ RotationMap.Search.close M.underlyingMap {d}))

/-- Passing to the cap does not destroy any original graph path. -/
theorem underlying_connected_to_cap (M : TangleMap n m) {d e : TangleDart n m}
    (h : M.underlyingMap.sameGraphComponent d e) : M.capMap.sameGraphComponent d e := by
  induction h with
  | rel a b h =>
    rcases h with h | h
    · exact .rel _ _ (Or.inl h)
    · subst b
      cases a with
      | inl a => exact .rel _ _ (Or.inr rfl)
      | inr a => exact .refl _
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ij => exact .trans _ _ _ ih ij

/-- The cap connects all original graph components that meet the boundary. -/
theorem cap_connected (M : TangleMap n m) (hm : 0 < m)
    (hb : M.EveryComponentMeetsBoundary) : M.capMap.Connected := by
  intro d e
  obtain ⟨a, ha⟩ := hb d
  obtain ⟨b, he⟩ := hb e
  have hd := M.underlying_connected_to_cap ((RotationMap.Search.mem_close _ _ _).mp ha)
  have he := M.underlying_connected_to_cap ((RotationMap.Search.mem_close _ _ _).mp he)
  have hc : M.capMap.sameGraphComponent (.inr a) (.inr b) :=
    M.capMap.connected_of_rotation_cycle (TangleBoundary.cap_boundary_same_cycle hm a b)
  exact .trans _ _ _ hd (.trans _ _ _ hc (.symm _ _ he))

/-- A nonempty cap has n original crossing vertices plus one exterior vertex. -/
theorem cap_vertex_count (M : TangleMap n m) (hm : 0 < m) : M.capMap.vertexCount = n + 1 := by
  let rep : Fin n ⊕ Unit → TangleDart n m := fun v => match v with
    | .inl i => .inl (i, 0)
    | .inr _ => .inr ⟨0, by omega⟩
  have hr (x : Fin n ⊕ Unit) : TangleBoundary.capVertexLabel (rep x) = x := by
    cases x with
    | inl i => rfl
    | inr x => cases x; rfl
  have h := M.capMap.vertex_count_eq_card_of_labels
    TangleBoundary.capVertexLabel rep hr (TangleBoundary.cap_same_cycle_iff_label hm)
  simpa using h

/-- The original strand involution contains 2n+m edges; no circumference edges occur here. -/
theorem cap_edge_count (M : TangleMap n m) : M.capMap.edgeCount = 2 * n + m := by
  have h := M.capMap.card_darts_eq_twice_edge_count
  rw [tangle_dart_card] at h
  omega

/-- Connected capped incidence data has exactly one occupied component. -/
theorem cap_component_count (M : TangleMap n m) (hm : 0 < m)
    (hb : M.EveryComponentMeetsBoundary) : RotationMap.Search.componentCount M.capMap = 1 := by
  let : Nonempty (TangleDart n m) := ⟨.inr ⟨0, by omega⟩⟩
  exact M.capMap.search_component_count_eq_one (M.cap_connected hm hb)

/-- The capped Euler certificate gives n+m+1 faces when every component meets the boundary. -/
theorem cap_face_count (M : TangleMap n m) (hm : 0 < m) (hp : M.IsDiskPlanar)
    (hb : M.EveryComponentMeetsBoundary) : M.capMap.faceCount = n + m + 1 := by
  rw [IsDiskPlanar, M.cap_vertex_count hm, M.cap_edge_count,
    M.cap_component_count hm hb] at hp
  omega

end TangleMap

namespace Tangle
variable {n m : ℕ}

/-- Every original graph component, including separately stored circles, meets the boundary. -/
def EveryComponentMeetsBoundary (S : Tangle n m) : Prop :=
  S.freeCircles = 0 ∧ S.toTangleMap.EveryComponentMeetsBoundary

/-- The full boundary-component condition is finite and decidable. -/
instance (S : Tangle n m) : Decidable S.EveryComponentMeetsBoundary :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A boundary-connected disk tangle with n crossings and 2m ends has n+m+1 interior faces.
The boundary hypothesis excludes detached occupied components and source circles, so separate
exterior boundary walks require no geometric merger in this case. Disk-ness is a hypothesis:
the tangle structure does not store it. -/
theorem interior_faces_card (S : Tangle n m) (hm : 0 < m)
    (hPlanar : S.toTangleMap.IsDiskPlanar) (hb : S.EveryComponentMeetsBoundary) :
    (S.interiorFaces hm).card = n + m + 1 := by
  rw [interiorFaces, TangleBoundary.interior_faces_card, TangleBoundary.cap_rotate]
  exact S.toTangleMap.cap_face_count hm hPlanar hb.2

/-- Adding the temporary circumference gives the ordinary augmented face count n+m+2. -/
theorem augmented_face_count (S : Tangle n m) (hm : 0 < m)
    (hPlanar : S.toTangleMap.IsDiskPlanar) (hb : S.EveryComponentMeetsBoundary) :
    S.augmentedMap.faceCount = n + m + 2 := by
  rw [augmentedMap, TangleBoundary.augmentation_face_count, TangleBoundary.cap_rotate,
    S.toTangleMap.cap_face_count hm hPlanar hb.2]
  omega

end Tangle
end Neuna.Representations
