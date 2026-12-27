/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.Tangle.Faces
public import Neuna.CombinatorialMaps.FiniteCheckerboard

/-!
# Relative checkerboards on tangle face boundaries

Original strand edges separate opposite colors. Auxiliary circumference edges
carry no such requirement: degree-three boundary vertices prevent an ordinary
checkerboard of the whole augmented graph. Capped face colorings lift to the
interior augmented walks, with an arbitrary false color on the sole exterior.
For disconnected components, alignment of different geometric boundary walks
still requires the missing region-incidence/nesting data.
-/

@[expose] public section
namespace Neuna.Representations
open Neuna.CombinatorialMaps

namespace TangleBoundary
variable {n m : ℕ}

/-- Canonical original dart ordering: crossing-major ports, then CCW boundary indices. -/
def originalDarts (n m : ℕ) : List (TangleDart n m) :=
  (List.finRange n).flatMap (fun v =>
    (List.finRange 4).map (fun p => Sum.inl (v, (p.val : ZMod 4)))) ++
      (List.finRange (2 * m)).map Sum.inr

/-- The canonical ordering includes every original incidence. -/
theorem mem_original_darts (d : TangleDart n m) : d ∈ originalDarts n m := by
  cases d with
  | inl d =>
    apply List.mem_append_left
    refine List.mem_flatMap.mpr ⟨d.1, by simp, ?_⟩
    refine List.mem_map.mpr ⟨⟨d.2.val, ZMod.val_lt d.2⟩, by simp, ?_⟩
    simp
  | inr b =>
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨b, by simp, rfl⟩

/-- Color is constant on facial steps and reverses across original strand edges only. -/
def IsCheckerboard (M : TangleMap n m) (R : Equiv.Perm (Dart n))
    (c : TangleBoundaryDart n m → Bool) : Prop :=
  (∀ q, c ((augmentation M R).facePerm q) = c q) ∧
    ∀ d, c (original (M.edge d)) = !c (original d)

/-- Read an existing capped-face color; the exterior-none tag receives false. -/
def liftColoring (M : TangleMap n m) (R : Equiv.Perm (Dart n))
    (c : (cap M R).Face → Bool) (q : TangleBoundaryDart n m) : Bool :=
  match faceProjection M R q with
  | none => false
  | some f => if hf : f ∈ (cap M R).faces then c ⟨f, hf⟩ else false

/-- Lifting preserves the color on every original strand side. -/
theorem lift_coloring_original (M : TangleMap n m) (R : Equiv.Perm (Dart n))
    (c : (cap M R).Face → Bool) (d : TangleDart n m) :
    liftColoring M R c (original d) = c ((cap M R).faceIndex d) := by
  have hm : (cap M R).faceOf d ∈ (cap M R).faces :=
    Finset.mem_image_of_mem _ (Finset.mem_univ d)
  simp only [liftColoring, original, faceProjection, dite_eq_left hm]
  rfl

/-- Capped checkerboards induce valid relative checkerboards on augmented boundary walks. -/
theorem lift_coloring_valid (M : TangleMap n m) (R : Equiv.Perm (Dart n))
    {c : (cap M R).Face → Bool} (hc : (cap M R).IsCheckerboard c) :
    IsCheckerboard M R (liftColoring M R c) := by
  constructor
  · intro q
    simp only [liftColoring, projection_face]
  · intro d
    rw [lift_coloring_original, lift_coloring_original]
    exact hc d

/-- All incidences on one ordered facial orbit have the same relative checkerboard color. -/
theorem color_eq_of_same_face (M : TangleMap n m) (R : Equiv.Perm (Dart n))
    {c : TangleBoundaryDart n m → Bool} (hc : IsCheckerboard M R c)
    {d e : TangleBoundaryDart n m} (h : (augmentation M R).facePerm.SameCycle d e) :
    c d = c e := by
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  clear h
  symm
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hc.1]; exact ih

/-- Complete finite search on capped faces, lifted to augmented dart colors. -/
def checkerboard? (M : TangleMap n m) (R : Equiv.Perm (Dart n)) :
    Option (TangleBoundaryDart n m → Bool) :=
  ((cap M R).checkerboard? (originalDarts n m)).map (liftColoring M R)

/-- Every returned tangle coloring has uniform walks and opposite strand-side colors. -/
theorem checkerboard_valid (M : TangleMap n m) (R : Equiv.Perm (Dart n))
    {c : TangleBoundaryDart n m → Bool} (h : checkerboard? M R = some c) :
    IsCheckerboard M R c := by
  cases he : (cap M R).checkerboard? (originalDarts n m) with
  | none => simp [checkerboard?, he] at h
  | some color =>
    simp only [checkerboard?, he, Option.map_some, Option.some.injEq] at h
    subst c
    exact lift_coloring_valid M R ((cap M R).checkerboard_valid he)

end TangleBoundary

namespace Tangle
variable {n m : ℕ}

/-- Search for a relative checkerboard on the source's augmented face boundary walks. -/
def checkerboard? (S : Tangle n m) : Option (TangleBoundaryDart n m → Bool) :=
  TangleBoundary.checkerboard? S.toTangleMap (rotatePerm n)

/-- A returned source checkerboard is certified across all original strand edges. -/
theorem checkerboard_valid (S : Tangle n m) {c : TangleBoundaryDart n m → Bool}
    (h : S.checkerboard? = some c) :
    TangleBoundary.IsCheckerboard S.toTangleMap (rotatePerm n) c :=
  TangleBoundary.checkerboard_valid _ _ h

end Tangle

namespace TangleTrace
variable {n m : ℕ} {S : Tangle n m}

/-- Search on the partial trace's actual graph rotation, retaining original arrows separately. -/
def checkerboard? (T : TangleTrace S) : Option (TangleBoundaryDart n m → Bool) :=
  TangleBoundary.checkerboard? S.toTangleMap T.graphInteriorPerm

/-- A returned trace coloring satisfies all facial and original-edge constraints. -/
theorem checkerboard_valid (T : TangleTrace S) {c : TangleBoundaryDart n m → Bool}
    (h : T.checkerboard? = some c) :
    TangleBoundary.IsCheckerboard S.toTangleMap T.graphInteriorPerm c :=
  TangleBoundary.checkerboard_valid _ _ h

end TangleTrace
end Neuna.Representations
