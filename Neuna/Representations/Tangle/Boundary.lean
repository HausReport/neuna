/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.Tangle.Components
public import Neuna.CombinatorialMaps.FiniteCounts
public import Neuna.CombinatorialMaps.OrderedBoundary

/-!
# Auxiliary circumference edges for tangle face walks

The auxiliary dart carrier is a disjoint sum: original tangle darts and two
circumference darts at each boundary vertex. A CCW dart at b pairs with the CW
dart at its successor. Boundary rotation cycles strand, CCW, CW. Interior
rotation is supplied separately, so the construction applies to sources and
partially smoothed traces alike. No auxiliary dart enters the source tangle.

Positive facial traversal has a single all-CW exterior cycle when m > 0.
Every other face orbit corresponds to a capped-map face, with CCW circumference
steps inserted. These are boundary walks, not merged geometric regions for
disconnected occupied components or separately stored source circles.
-/

@[expose] public section
namespace Neuna.Representations
open Neuna.CombinatorialMaps

/-- Original darts plus the CCW/CW circumference incidences at boundary vertices. -/
abbrev TangleBoundaryDart (n m : ℕ) := TangleDart n m ⊕ (Fin (2 * m) × Bool)

namespace TangleBoundary
variable {n m : ℕ}

/-- Embed an original strand incidence, preserving its identity. -/
def original (d : TangleDart n m) : TangleBoundaryDart n m := .inl d

/-- Counterclockwise circumference dart departing its boundary vertex. -/
def ccw (b : Fin (2 * m)) : TangleBoundaryDart n m := .inr (b, true)

/-- Clockwise circumference dart departing its boundary vertex. -/
def cw (b : Fin (2 * m)) : TangleBoundaryDart n m := .inr (b, false)

/-- Original wiring is unchanged; auxiliary circumference ends pair at adjacent vertices. -/
def edge (M : TangleMap n m) : TangleBoundaryDart n m → TangleBoundaryDart n m
  | .inl d => .inl (M.edge d)
  | .inr (b, true) => .inr (finRotate (2 * m) b, false)
  | .inr (b, false) => .inr ((finRotate (2 * m)).symm b, true)

/-- The augmented edge map is an involution on every original and auxiliary dart. -/
theorem edge_involutive (M : TangleMap n m) : Function.Involutive (edge M) := by
  intro d
  cases d with
  | inl d =>
    change (Sum.inl (M.edge (M.edge d)) : TangleBoundaryDart n m) = Sum.inl d
    rw [M.edge_involutive]
  | inr p =>
    rcases p with ⟨b, t⟩
    cases t <;> simp only [edge, Equiv.apply_symm_apply, Equiv.symm_apply_apply]

/-- Each added circumference edge still has two distinct dart incidences. -/
theorem edge_no_fixed (M : TangleMap n m) (d : TangleBoundaryDart n m) : edge M d ≠ d := by
  cases d with
  | inl d => exact fun h => M.edge_no_fixed d (Sum.inl.inj h)
  | inr p =>
    rcases p with ⟨b, t⟩
    cases t with
    | false =>
      intro h
      have hh : true = false := congrArg Prod.snd (Sum.inr.inj h)
      cases hh
    | true =>
      intro h
      have hh : false = true := congrArg Prod.snd (Sum.inr.inj h)
      cases hh

/-- Boundary clockwise rotation cycles strand -> CCW -> CW -> strand. -/
def boundaryTurn : Equiv.Perm (TangleBoundaryDart n m) where
  toFun := fun d => match d with
    | .inl (.inl d) => .inl (.inl d)
    | .inl (.inr b) => ccw b
    | .inr (b, true) => cw b
    | .inr (b, false) => original (.inr b)
  invFun := fun d => match d with
    | .inl (.inl d) => .inl (.inl d)
    | .inl (.inr b) => cw b
    | .inr (b, true) => original (.inr b)
    | .inr (b, false) => ccw b
  left_inv := by
    intro d
    rcases d with (d | ⟨b, t⟩)
    · cases d <;> rfl
    · cases t <;> rfl
  right_inv := by
    intro d
    rcases d with (d | ⟨b, t⟩)
    · cases d <;> rfl
    · cases t <;> rfl

/-- A temporary arbitrary-valence map for face enumeration only. -/
def augmentation (M : TangleMap n m) (R : Equiv.Perm (Dart n)) :
    RotationMap (TangleBoundaryDart n m) where
  edge := {
    toFun := edge M
    invFun := edge M
    left_inv := edge_involutive M
    right_inv := edge_involutive M }
  edge_involutive := edge_involutive M
  edge_no_fixed := edge_no_fixed M
  rotation := (Equiv.sumCongr (Equiv.sumCongr R (Equiv.refl _)) (Equiv.refl _)).trans
    boundaryTurn

/-- Cap the same interior rotation at the marked boundary order, without auxiliary darts. -/
def cap (M : TangleMap n m) (R : Equiv.Perm (Dart n)) : RotationMap (TangleDart n m) where
  edge := M.edge
  edge_involutive := M.edge_involutive
  edge_no_fixed := M.edge_no_fixed
  rotation := Equiv.sumCongr R (finRotate (2 * m))

/-- On a source map, the generic cap agrees with the established disk certificate map. -/
theorem cap_rotate (M : TangleMap n m) : cap M (rotatePerm n) = M.capMap := rfl

/-- An original facial step either turns at an interior vertex or enters the circumference. -/
theorem face_original (M : TangleMap n m) (R : Equiv.Perm (Dart n)) (d : TangleDart n m) :
    (augmentation M R).facePerm (original d) =
      match M.edge d with
      | .inl e => original (.inl (R e))
      | .inr b => ccw b := by
  change boundaryTurn (Sum.inl ((Equiv.sumCongr R (Equiv.refl _)) (M.edge d))) = _
  cases h : M.edge d <;> rfl

/-- A CCW circumference step re-enters the original strand at the next boundary vertex. -/
@[simp] theorem face_ccw (M : TangleMap n m) (R : Equiv.Perm (Dart n)) (b : Fin (2 * m)) :
    (augmentation M R).facePerm (ccw b) = original (.inr (finRotate (2 * m) b)) := rfl

/-- CW circumference darts follow the exterior without entering a strand. -/
@[simp] theorem face_cw (M : TangleMap n m) (R : Equiv.Perm (Dart n)) (b : Fin (2 * m)) :
    (augmentation M R).facePerm (cw b) = cw ((finRotate (2 * m)).symm b) := rfl

/-- Assign a capped face to each interior walk incidence; exterior CW darts get none. -/
def faceProjection (M : TangleMap n m) (R : Equiv.Perm (Dart n)) :
    TangleBoundaryDart n m → Option (Finset (TangleDart n m))
  | .inl d => some ((cap M R).faceOf d)
  | .inr (b, true) => some ((cap M R).faceOf (.inr (finRotate (2 * m) b)))
  | .inr (_, false) => none

/-- Facial traversal preserves the capped face label, including its exterior-none tag. -/
theorem projection_face (M : TangleMap n m) (R : Equiv.Perm (Dart n))
    (d : TangleBoundaryDart n m) :
    faceProjection M R ((augmentation M R).facePerm d) = faceProjection M R d := by
  rcases d with (d | ⟨b, t⟩)
  · rw [show Sum.inl d = original d from rfl, face_original]
    cases h : M.edge d with
    | inl e =>
      change some ((cap M R).faceOf (.inl (R e))) = some ((cap M R).faceOf d)
      have hf : (cap M R).facePerm d = .inl (R e) := by
        simp [cap, RotationMap.facePerm, Equiv.trans_apply, h]
      rw [← hf, RotationMap.face_of_face_perm]
    | inr b =>
      change some ((cap M R).faceOf (.inr (finRotate (2 * m) b))) =
        some ((cap M R).faceOf d)
      have hf : (cap M R).facePerm d = .inr (finRotate (2 * m) b) := by
        simp [cap, RotationMap.facePerm, Equiv.trans_apply, h]
      rw [← hf, RotationMap.face_of_face_perm]
  · cases t <;> rfl

/-- Any two anchors on one augmented facial walk have the same capped face label. -/
theorem projection_same_cycle (M : TangleMap n m) (R : Equiv.Perm (Dart n))
    {d e : TangleBoundaryDart n m} (h : (augmentation M R).facePerm.SameCycle d e) :
    faceProjection M R d = faceProjection M R e := by
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  clear h
  symm
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, projection_face]
    exact ih

/-- One capped facial step lifts to one or two augmented steps. -/
theorem cap_step_lifts (M : TangleMap n m) (R : Equiv.Perm (Dart n)) (d : TangleDart n m) :
    (augmentation M R).facePerm.SameCycle (original d) (original ((cap M R).facePerm d)) := by
  have h := (Equiv.Perm.SameCycle.refl (augmentation M R).facePerm (original d)).apply_right
  rw [face_original] at h
  cases he : M.edge d with
  | inl e => simpa [cap, RotationMap.facePerm, Equiv.trans_apply, he] using h
  | inr b =>
    rw [he] at h
    have hh := h.apply_right
    rw [face_ccw] at hh
    simpa [cap, RotationMap.facePerm, Equiv.trans_apply, he] using hh

/-- A complete capped facial walk lifts through every intervening circumference interval. -/
theorem cap_cycle_lifts (M : TangleMap n m) (R : Equiv.Perm (Dart n))
    {d e : TangleDart n m} (h : (cap M R).facePerm.SameCycle d e) :
    (augmentation M R).facePerm.SameCycle (original d) (original e) := by
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction k with
  | zero => exact .refl _ _
  | succ k ih =>
    simpa [pow_succ', Equiv.Perm.mul_apply] using
      ih.trans (cap_step_lifts M R (((cap M R).facePerm ^ k) d))

/-- Original anchors share an augmented face exactly when they share a capped face. -/
theorem original_same_cycle_iff (M : TangleMap n m) (R : Equiv.Perm (Dart n))
    (d e : TangleDart n m) :
    (augmentation M R).facePerm.SameCycle (original d) (original e) ↔
      (cap M R).facePerm.SameCycle d e := by
  constructor
  · intro h
    exact ((cap M R).face_of_eq_iff d e).mp (Option.some.inj (projection_same_cycle M R h))
  · exact cap_cycle_lifts M R

/-- A CCW interval belongs to the capped face of the strand end where it re-enters. -/
theorem ccw_same_cycle_iff (M : TangleMap n m) (R : Equiv.Perm (Dart n))
    (d : TangleDart n m) (b : Fin (2 * m)) :
    (augmentation M R).facePerm.SameCycle (original d) (ccw b) ↔
      (cap M R).facePerm.SameCycle d (.inr (finRotate (2 * m) b)) := by
  have h : (augmentation M R).facePerm.SameCycle (ccw b)
      (original (.inr (finRotate (2 * m) b))) := by
    simpa only [face_ccw] using
      (Equiv.Perm.SameCycle.refl (augmentation M R).facePerm (ccw b)).apply_right
  exact ⟨fun hh => (original_same_cycle_iff M R _ _).mp (hh.trans h),
    fun hh => (cap_cycle_lifts M R hh).trans h.symm⟩

/-- No original strand incidence lies on the all-CW exterior walk. -/
theorem not_original_cycle_cw (M : TangleMap n m) (R : Equiv.Perm (Dart n))
    (d : TangleDart n m) (b : Fin (2 * m)) :
    ¬ (augmentation M R).facePerm.SameCycle (original d) (cw b) := by
  intro h
  have hh := projection_same_cycle M R h
  change some ((cap M R).faceOf d) = none at hh
  cases hh

/-- The boundary successor cycles through all endpoints when the boundary is nonempty. -/
theorem boundary_same_cycle (hm : 0 < m) (a b : Fin (2 * m)) :
    (finRotate (2 * m)).SameCycle a b := by
  have hle : 2 ≤ 2 * m := by omega
  have ha : finRotate (2 * m) a ≠ a := by
    apply Equiv.Perm.mem_support.mp
    rw [support_finRotate_of_le hle]
    exact Finset.mem_univ _
  have hb : finRotate (2 * m) b ≠ b := by
    apply Equiv.Perm.mem_support.mp
    rw [support_finRotate_of_le hle]
    exact Finset.mem_univ _
  exact (isCycle_finRotate_of_le hle).sameCycle ha hb

/-- Every CW circumference dart belongs to the same exterior facial walk. -/
theorem cw_same_cycle (M : TangleMap n m) (R : Equiv.Perm (Dart n)) (hm : 0 < m)
    (a b : Fin (2 * m)) : (augmentation M R).facePerm.SameCycle (cw a) (cw b) := by
  have hs (x : Fin (2 * m)) : (augmentation M R).facePerm.SameCycle
      (cw x) (cw (finRotate (2 * m) x)) := by
    have hh := (Equiv.Perm.SameCycle.refl (augmentation M R).facePerm
      (cw (finRotate (2 * m) x))).apply_right
    rw [face_cw, Equiv.symm_apply_apply] at hh
    exact hh.symm
  obtain ⟨k, rfl⟩ := (boundary_same_cycle hm a b).exists_nat_pow_eq
  induction k with
  | zero => exact .refl _ _
  | succ k ih =>
    simpa [pow_succ', Equiv.Perm.mul_apply] using
      ih.trans (hs (((finRotate (2 * m)) ^ k) a))

/-- A distinguished exterior face is available precisely in the positive-boundary API. -/
def exteriorFace (M : TangleMap n m) (R : Equiv.Perm (Dart n)) (hm : 0 < m) :
    Finset (TangleBoundaryDart n m) :=
  (augmentation M R).faceOf (cw ⟨0, by omega⟩)

/-- The exterior consists exactly of the auxiliary clockwise circumference darts. -/
theorem exterior_face_eq (M : TangleMap n m) (R : Equiv.Perm (Dart n)) (hm : 0 < m) :
    exteriorFace M R hm = Finset.univ.image cw := by
  ext d
  simp only [exteriorFace, RotationMap.faceOf, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases d with (d | ⟨b, t⟩)
  · constructor
    · intro h; exact False.elim (not_original_cycle_cw M R d _ h.symm)
    · intro h
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h
      cases ha
  · cases t with
    | false =>
      exact ⟨fun _ => Finset.mem_image_of_mem _ (Finset.mem_univ b),
        fun _ => cw_same_cycle M R hm _ b⟩
    | true =>
      constructor
      · intro h
        have hh := projection_same_cycle M R h
        change none = some ((cap M R).faceOf (.inr (finRotate (2 * m) b))) at hh
        cases hh
      · intro h
        obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h
        have hf := congrArg (fun d : TangleBoundaryDart n m =>
          match d with | .inl _ => false | .inr p => p.2) ha
        simp [cw] at hf

end TangleBoundary
end Neuna.Representations
