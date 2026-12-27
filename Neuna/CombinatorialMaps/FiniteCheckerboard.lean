/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.CombinatorialMaps.FiniteCounts
public import Mathlib.Data.List.Dedup

/-!
# Certified finite checkerboard search

Search enumerates 2^f assignments for f face orbits in a supplied dart ordering,
not 2^d assignments to darts. Completeness requires that ordering to cover every
dart. This finite procedure targets small examples; a polynomial-time algorithm
and a general planar-existence theorem are not asserted by these definitions.

`Bool` is a search vehicle here, not a second notion of checkerboard: on a `Map4` this predicate
is the `ZMod 2` one of `Neuna.CombinatorialMaps.Checkerboard` read through `false ↦ 0`,
`true ↦ 1` (`isCheckerboard_toRotationMap_iff`).
-/

@[expose] public section
namespace Neuna.CombinatorialMaps

namespace FaceColorSearch
variable {A : Type*} [DecidableEq A]

/-- Enumerate Boolean assignments on a listed domain by successive explicit updates. -/
def assignments : List A → List (A → Bool)
  | [] => [fun _ => false]
  | a :: xs => (assignments xs).flatMap (fun c =>
      [Function.update c a false, Function.update c a true])

/-- Every target assignment has an enumerated representative on the listed domain. -/
theorem exists_agree (xs : List A) (target : A → Bool) :
    ∃ c ∈ assignments xs, ∀ a ∈ xs, c a = target a := by
  induction xs with
  | nil => exact ⟨fun _ => false, by simp [assignments], by simp⟩
  | cons a xs ih =>
    obtain ⟨c, hc, he⟩ := ih
    refine ⟨Function.update c a (target a), ?_, ?_⟩
    · apply List.mem_flatMap.mpr
      refine ⟨c, hc, ?_⟩
      cases target a <;> simp
    · intro x hx
      by_cases h : x = a
      · subst x; simp
      · rw [Function.update_of_ne h]
        exact he x ((List.mem_cons.mp hx).resolve_left h)

/-- An ordering covering the full finite domain enumerates every total assignment. -/
theorem mem_assignments (xs : List A) (hx : ∀ a, a ∈ xs) (c : A → Bool) :
    c ∈ assignments xs := by
  obtain ⟨f, hf, he⟩ := exists_agree xs c
  have h : f = c := funext (fun a => he a (hx a))
  rwa [h] at hf

end FaceColorSearch

namespace RotationMap
variable {D : Type*} [Fintype D] [DecidableEq D]

/-- A checkerboard assignment gives different colors to the two sides of every edge. -/
def IsCheckerboard (M : RotationMap D) (c : M.Face → Bool) : Prop :=
  ∀ d, c (M.faceIndex (M.edge d)) = !c (M.faceIndex d)

/-- Finite edge-side color constraints are decidable. -/
instance (M : RotationMap D) (c : M.Face → Bool) : Decidable (M.IsCheckerboard c) :=
  inferInstanceAs (Decidable (∀ d, c (M.faceIndex (M.edge d)) = !c (M.faceIndex d)))

/-- Deterministic face ordering induced by a supplied original-dart ordering. -/
def orderedFaces (M : RotationMap D) (darts : List D) : List M.Face :=
  (darts.map M.faceIndex).dedup

/-- A complete dart list covers every occupied face in the induced ordering. -/
theorem mem_ordered_faces (M : RotationMap D) (darts : List D) (hd : ∀ d, d ∈ darts)
    (f : M.Face) : f ∈ M.orderedFaces darts := by
  obtain ⟨d, _, he⟩ := Finset.mem_image.mp f.property
  apply List.mem_dedup.mpr
  exact List.mem_map.mpr ⟨d, hd d, Subtype.ext he⟩

/-- Return the first valid assignment on the listed face orbits, if one exists. -/
def checkerboard? (M : RotationMap D) (darts : List D) : Option (M.Face → Bool) :=
  (FaceColorSearch.assignments (M.orderedFaces darts)).find?
    (fun c => decide (M.IsCheckerboard c))

/-- Every returned assignment satisfies all original edge-side constraints. -/
theorem checkerboard_valid (M : RotationMap D) {darts : List D} {c : M.Face → Bool}
    (h : M.checkerboard? darts = some c) : M.IsCheckerboard c := by
  have ht : decide (M.IsCheckerboard c) = true :=
    List.find?_some (p := fun color => decide (M.IsCheckerboard color)) h
  exact of_decide_eq_true ht

/-- With a complete dart list, failure is equivalent to the absence of any checkerboard. -/
theorem checkerboard_none_iff (M : RotationMap D) (darts : List D) (hd : ∀ d, d ∈ darts) :
    M.checkerboard? darts = none ↔ ¬ ∃ c, M.IsCheckerboard c := by
  constructor
  · intro h ⟨c, hc⟩
    have hm := FaceColorSearch.mem_assignments (M.orderedFaces darts)
      (M.mem_ordered_faces darts hd) c
    have hn := List.find?_eq_none.mp h c hm
    exact hn (decide_eq_true hc)
  · intro h
    apply List.find?_eq_none.mpr
    intro c _ hc
    exact h ⟨c, of_decide_eq_true hc⟩

/-- Global color exchange preserves the checkerboard condition. -/
theorem checkerboard_complement (M : RotationMap D) {c : M.Face → Bool}
    (hc : M.IsCheckerboard c) : M.IsCheckerboard (fun f => !c f) := by
  intro d
  change (!c (M.faceIndex (M.edge d))) = !(!c (M.faceIndex d))
  rw [hc d]

end RotationMap
end Neuna.CombinatorialMaps
