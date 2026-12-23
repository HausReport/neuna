/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.Tangle.Boundary

/-!
# Ordered tangle face boundaries

Interior boundary walks exclude the one all-CW exterior cycle. A face may
include any number of distinct CCW circumference intervals, recorded explicitly
by `boundaryIntervals`. Disconnected component boundary walks are not silently
merged, and source dart-free circles still require extra region-incidence data.
-/

@[expose] public section
namespace Neuna.Representations
open Neuna.CombinatorialMaps

namespace TangleBoundary
variable {n m : ℕ}

/-- Insert the CCW intervals belonging to a capped face, retaining all original darts. -/
def liftFace (f : Finset (TangleDart n m)) : Finset (TangleBoundaryDart n m) :=
  f.image original ∪ (Finset.univ.filter
    (fun b => Sum.inr (finRotate (2 * m) b) ∈ f)).image ccw

/-- Lifting a face neither inserts nor discards an original incidence. -/
@[simp] theorem original_mem_lift_face (f : Finset (TangleDart n m)) (d : TangleDart n m) :
    original d ∈ liftFace f ↔ d ∈ f := by simp [liftFace, original, ccw]

/-- CCW intervals are identified individually, including multiple intervals on one face. -/
@[simp] theorem ccw_mem_lift_face (f : Finset (TangleDart n m)) (b : Fin (2 * m)) :
    ccw b ∈ liftFace f ↔ Sum.inr (finRotate (2 * m) b) ∈ f := by
  simp [liftFace, original, ccw]

/-- Lifting an interior face introduces no exterior-oriented circumference dart. -/
@[simp] theorem cw_not_mem_lift_face (f : Finset (TangleDart n m)) (b : Fin (2 * m)) :
    cw b ∉ liftFace f := by simp [liftFace, original, ccw, cw]

/-- The inserted circumference steps preserve the identity of every capped face. -/
theorem lift_face_injective : Function.Injective (liftFace (n := n) (m := m)) := by
  intro f g h
  ext d
  rw [← original_mem_lift_face, h, original_mem_lift_face]

/-- Augmented faces anchored on strands are exactly capped faces with intervals inserted. -/
theorem face_original_eq_lift (M : TangleMap n m) (R : Equiv.Perm (Dart n))
    (d : TangleDart n m) :
    (augmentation M R).faceOf (original d) = liftFace ((cap M R).faceOf d) := by
  ext q
  rw [RotationMap.mem_face_of]
  rcases q with (e | ⟨b, t⟩)
  · change (augmentation M R).facePerm.SameCycle (original d) (original e) ↔
      original e ∈ liftFace ((cap M R).faceOf d)
    rw [original_mem_lift_face, RotationMap.mem_face_of, original_same_cycle_iff]
  · cases t with
    | true =>
      change (augmentation M R).facePerm.SameCycle (original d) (ccw b) ↔
        ccw b ∈ liftFace ((cap M R).faceOf d)
      rw [ccw_mem_lift_face, RotationMap.mem_face_of, ccw_same_cycle_iff]
    | false =>
      change (augmentation M R).facePerm.SameCycle (original d) (cw b) ↔
        cw b ∈ liftFace ((cap M R).faceOf d)
      exact iff_of_false (not_original_cycle_cw M R d b) (cw_not_mem_lift_face _ _)

/-- Every face anchored on a strand differs from the distinguished exterior. -/
theorem original_face_ne_exterior (M : TangleMap n m) (R : Equiv.Perm (Dart n))
    (hm : 0 < m) (d : TangleDart n m) :
    (augmentation M R).faceOf (original d) ≠ exteriorFace M R hm := by
  intro h
  have hh : original d ∈ (augmentation M R).faceOf (original d) :=
    (RotationMap.mem_face_of _ _ _).mpr (.refl _ _)
  rw [h, exterior_face_eq] at hh
  obtain ⟨b, _, he⟩ := Finset.mem_image.mp hh
  cases he

/-- The exterior is absent from the complete collection of lifted capped faces. -/
theorem exterior_not_mem_lifted (M : TangleMap n m) (R : Equiv.Perm (Dart n))
    (hm : 0 < m) : exteriorFace M R hm ∉ (cap M R).faces.image liftFace := by
  intro h
  obtain ⟨f, hf, he⟩ := Finset.mem_image.mp h
  obtain ⟨d, _, hd⟩ := Finset.mem_image.mp hf
  rw [← hd, ← face_original_eq_lift] at he
  exact original_face_ne_exterior M R hm d he

/-- All augmented faces split into one exterior cycle and the lifted capped faces. -/
theorem faces_eq_insert_exterior (M : TangleMap n m) (R : Equiv.Perm (Dart n))
    (hm : 0 < m) :
    (augmentation M R).faces =
      insert (exteriorFace M R hm) ((cap M R).faces.image liftFace) := by
  ext f
  constructor
  · intro h
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp h
    rcases q with (d | ⟨b, t⟩)
    · apply Finset.mem_insert_of_mem
      rw [show Sum.inl d = original d from rfl, face_original_eq_lift]
      exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ d))
    · cases t with
      | true =>
        apply Finset.mem_insert_of_mem
        have he : (augmentation M R).faceOf (ccw b) =
            (augmentation M R).faceOf (original (.inr (finRotate (2 * m) b))) :=
          (RotationMap.face_of_eq_iff _ _ _).mpr (by
            simpa only [face_ccw] using
              (Equiv.Perm.SameCycle.refl (augmentation M R).facePerm (ccw b)).apply_right)
        rw [show Sum.inr (b, true) = ccw b from rfl, he, face_original_eq_lift]
        exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      | false =>
        apply Finset.mem_insert.mpr
        left
        exact (RotationMap.face_of_eq_iff _ _ _).mpr (cw_same_cycle M R hm b _)
  · intro h
    rcases Finset.mem_insert.mp h with h | h
    · subst f
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hg
      rw [← face_original_eq_lift]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

/-- Occupied interior face-boundary orbits, excluding the distinguished exterior. -/
def interiorFaces (M : TangleMap n m) (R : Equiv.Perm (Dart n)) (hm : 0 < m) :
    Finset (Finset (TangleBoundaryDart n m)) :=
  (augmentation M R).faces.erase (exteriorFace M R hm)

/-- Removing the exterior leaves exactly the lifted capped-face collection. -/
theorem interior_faces_eq_lifted (M : TangleMap n m) (R : Equiv.Perm (Dart n))
    (hm : 0 < m) : interiorFaces M R hm = (cap M R).faces.image liftFace := by
  rw [interiorFaces, faces_eq_insert_exterior M R hm]
  exact Finset.erase_insert (exterior_not_mem_lifted M R hm)

/-- The auxiliary circle adds exactly one exterior orbit, regardless of interior rotation. -/
theorem interior_faces_card (M : TangleMap n m) (R : Equiv.Perm (Dart n)) (hm : 0 < m) :
    (interiorFaces M R hm).card = (cap M R).faceCount := by
  rw [interior_faces_eq_lifted M R hm,
    Finset.card_image_of_injective _ lift_face_injective]
  rfl

/-- The full augmented face count is the capped face count plus one. -/
theorem augmentation_face_count (M : TangleMap n m) (R : Equiv.Perm (Dart n)) (hm : 0 < m) :
    (augmentation M R).faceCount = (cap M R).faceCount + 1 := by
  rw [RotationMap.faceCount, faces_eq_insert_exterior M R hm,
    Finset.card_insert_of_notMem (exterior_not_mem_lifted M R hm),
    Finset.card_image_of_injective _ lift_face_injective]
  rfl

/-- Circumference interval IDs lying on the face of an original strand anchor. -/
def boundaryIntervals (M : TangleMap n m) (R : Equiv.Perm (Dart n))
    (d : TangleDart n m) : Finset (Fin (2 * m)) :=
  Finset.univ.filter (fun b => ccw b ∈ (augmentation M R).faceOf (original d))

/-- Interval membership is determined by capped facial connectivity, without adjacency guesses. -/
theorem mem_boundary_intervals (M : TangleMap n m) (R : Equiv.Perm (Dart n))
    (d : TangleDart n m) (b : Fin (2 * m)) :
    b ∈ boundaryIntervals M R d ↔
      (cap M R).facePerm.SameCycle d (.inr (finRotate (2 * m) b)) := by
  simp only [boundaryIntervals, Finset.mem_filter, Finset.mem_univ, true_and,
    RotationMap.mem_face_of, ccw_same_cycle_iff]

end TangleBoundary

namespace Tangle
variable {n m : ℕ}

/-- Temporary source face map with degree-three boundary vertices. -/
def augmentedMap (S : Tangle n m) : RotationMap (TangleBoundaryDart n m) :=
  TangleBoundary.augmentation S.toTangleMap (rotatePerm n)

/-- An ordered source face walk, anchored at an original strand incidence. -/
def faceBoundary (S : Tangle n m) (d : TangleDart n m) : List (TangleBoundaryDart n m) :=
  S.augmentedMap.faceBoundary (TangleBoundary.original d)

/-- An ordered face walk starting on a specified CCW circumference interval. -/
def faceBoundaryAtInterval (S : Tangle n m) (b : Fin (2 * m)) :
    List (TangleBoundaryDart n m) := S.augmentedMap.faceBoundary (TangleBoundary.ccw b)

/-- Source interior boundary-walk orbits; disconnected geometric regions are not merged. -/
def interiorFaces (S : Tangle n m) (hm : 0 < m) :
    Finset (Finset (TangleBoundaryDart n m)) :=
  TangleBoundary.interiorFaces S.toTangleMap (rotatePerm n) hm

/-- A complete ordered exterior circumference walk with no strand dart. -/
def exteriorBoundary (S : Tangle n m) (hm : 0 < m) : List (TangleBoundaryDart n m) :=
  S.augmentedMap.faceBoundary (TangleBoundary.cw ⟨0, by omega⟩)

/-- All boundary intervals belonging to the source face of a given original incidence. -/
def boundaryIntervals (S : Tangle n m) (d : TangleDart n m) : Finset (Fin (2 * m)) :=
  TangleBoundary.boundaryIntervals S.toTangleMap (rotatePerm n) d

/-- Source exterior traversal covers exactly its clockwise circumference incidences. -/
theorem exterior_boundary_to_finset (S : Tangle n m) (hm : 0 < m) :
    (S.exteriorBoundary hm).toFinset = Finset.univ.image TangleBoundary.cw := by
  rw [exteriorBoundary, RotationMap.faceBoundary_toFinset]
  exact TangleBoundary.exterior_face_eq S.toTangleMap (rotatePerm n) hm

end Tangle

namespace TangleTrace
variable {n m : ℕ} {S : Tangle n m}

/-- Cap the trace's actual graph rotation; smoothings retain their separate degree-two joints. -/
def capMap (T : TangleTrace S) : RotationMap (TangleDart n m) :=
  TangleBoundary.cap S.toTangleMap T.graphInteriorPerm

/-- Temporary face map for the actual partial trace, with degree-three boundary vertices. -/
def augmentedMap (T : TangleTrace S) : RotationMap (TangleBoundaryDart n m) :=
  TangleBoundary.augmentation S.toTangleMap T.graphInteriorPerm

/-- Ordered face traversal of a trace, including its auxiliary boundary intervals. -/
def faceBoundary (T : TangleTrace S) (d : TangleDart n m) : List (TangleBoundaryDart n m) :=
  T.augmentedMap.faceBoundary (TangleBoundary.original d)

/-- Ordered trace face traversal starting at a named CCW circumference interval. -/
def faceBoundaryAtInterval (T : TangleTrace S) (b : Fin (2 * m)) :
    List (TangleBoundaryDart n m) := T.augmentedMap.faceBoundary (TangleBoundary.ccw b)

/-- Interior trace boundary orbits, without an assumed merger of disconnected regions. -/
def interiorFaces (T : TangleTrace S) (hm : 0 < m) :
    Finset (Finset (TangleBoundaryDart n m)) :=
  TangleBoundary.interiorFaces S.toTangleMap T.graphInteriorPerm hm

/-- Exterior trace walk remains the auxiliary circumference, independently of smoothing. -/
def exteriorBoundary (T : TangleTrace S) (hm : 0 < m) : List (TangleBoundaryDart n m) :=
  T.augmentedMap.faceBoundary (TangleBoundary.cw ⟨0, by omega⟩)

/-- Boundary interval incidences for a partial trace's original dart anchor. -/
def boundaryIntervals (T : TangleTrace S) (d : TangleDart n m) : Finset (Fin (2 * m)) :=
  TangleBoundary.boundaryIntervals S.toTangleMap T.graphInteriorPerm d

/-- Unsmoothing recovers the original augmented face map exactly. -/
@[simp] theorem root_augmented_map (S : Tangle n m) :
    (root S).augmentedMap = S.augmentedMap := rfl

/-- A trace's ordered exterior walk contains no original strand incidence. -/
theorem exterior_boundary_to_finset (T : TangleTrace S) (hm : 0 < m) :
    (T.exteriorBoundary hm).toFinset = Finset.univ.image TangleBoundary.cw := by
  rw [exteriorBoundary, RotationMap.faceBoundary_toFinset]
  exact TangleBoundary.exterior_face_eq S.toTangleMap T.graphInteriorPerm hm

end TangleTrace
end Neuna.Representations
