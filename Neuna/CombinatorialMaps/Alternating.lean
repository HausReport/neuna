module

public import Neuna.CombinatorialMaps.Checkerboard
public import Neuna.CombinatorialMaps.Path

/-!
# Alternating crossings from checkerboard colorings
-/

@[expose] public section

namespace Neuna.CombinatorialMaps

/-- Adjacent darts at a crossing have opposite labels. -/
structure CrossingAssignment (n : ℕ) where
  label : Dart n → ZMod 2
  rotate_flip : ∀ d,
    label (rotate d) = label d + 1

/-- Labels alternate along each strand. -/
def IsAlternating (M : Map4 n)
    (a : CrossingAssignment n) : Prop :=
  ∀ d, a.label (pathNext M d) = a.label d + 1

private theorem opposite_eq_rotate_twice
    (d : Dart n) :
    opposite d = rotate (rotate d) := by
  rcases d with ⟨v, i⟩
  change (v, i + 2) = (v, (i + 1) + 1)
  have hi : i + (2 : ZMod 4) = (i + 1) + 1 := by
    ring
  exact congrArg (fun j : ZMod 4 => (v, j)) hi

/-- Every planar map admits alternating crossing labels. -/
theorem alternating_assignment_exists
    (M : Map4 n) (hp : IsPlanar M) :
    ∃ a : CrossingAssignment n, IsAlternating M a := by
  obtain ⟨c, hc⟩ := checkerboard_exists M hp
  have flip : ∀ x y : ZMod 2,
      x + y = 1 → y = x + 1 := by
    decide
  have twice : ∀ x : ZMod 2,
      (x + 1) + 1 = x := by
    decide
  have hedge (d : Dart n) :
      c (faceIndex M (M.edge d)) =
        c (faceIndex M d) + 1 := by
    exact flip _ _ (hc d)
  have hrotate (d : Dart n) :
      c (faceIndex M (rotate d)) =
        c (faceIndex M d) + 1 := by
    rw [faceIndex_rotate]
    exact hedge d
  have hopposite (d : Dart n) :
      c (faceIndex M (opposite d)) =
        c (faceIndex M d) := by
    rw [opposite_eq_rotate_twice, hrotate, hrotate]
    exact twice _
  refine ⟨⟨fun d => c (faceIndex M d), hrotate⟩, ?_⟩
  intro d
  change c (faceIndex M (opposite (M.edge d))) =
    c (faceIndex M d) + 1
  rw [hopposite, hedge]

/-- On a connected universe, alternating assignments differ only by a
global exchange of over- and under-crossings. -/
theorem alternating_assignment_unique_up_to_swap
    (M : Map4 n) (hc : Connected M) (hn : 0 < n)
    (a b : CrossingAssignment n)
    (ha : IsAlternating M a) (hb : IsAlternating M b) :
    ∃ c : ZMod 2, ∀ d, b.label d = a.label d + c := by
  let diff (d : Dart n) := a.label d + b.label d
  have htwo : (2 : ZMod 2) = 0 := by decide
  have hdouble (x : ZMod 2) : x + x = 0 := by fin_cases x <;> decide
  have hrotate (d : Dart n) : diff (rotate d) = diff d := by
    simp only [diff, a.rotate_flip d, b.rotate_flip d]
    ring_nf
    rw [htwo]
    simp
  have hpath (d : Dart n) : diff (pathNext M d) = diff d := by
    simp only [diff, ha d, hb d]
    ring_nf
    rw [htwo]
    simp
  have hedge (d : Dart n) : diff (M.edge d) = diff d := by
    have hrot := (hrotate (rotate (M.edge d))).trans (hrotate (M.edge d))
    have hpath' : diff (rotate (rotate (M.edge d))) = diff d := by
      have hp := hpath d
      rw [pathNext, opposite_eq_rotate_twice] at hp
      exact hp
    exact hrot.symm.trans hpath'
  have hstep {d e : Dart n} (h : graphStep M d e) : diff d = diff e := by
    rcases h with he | he
    · rw [he, hedge]
    · rw [he, hrotate]
  have hsame {d e : Dart n} (h : sameGraphComponent M d e) : diff d = diff e := by
    induction h with
    | rel _ _ h => exact hstep h
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  let d₀ : Dart n := (⟨0, hn⟩, 0)
  refine ⟨diff d₀, fun d => ?_⟩
  have hd := hsame (hc d d₀)
  dsimp [diff] at hd ⊢
  calc
    b.label d = (a.label d + a.label d) + b.label d := by
      rw [hdouble]
      simp
    _ = a.label d + (a.label d + b.label d) := by ac_rfl
    _ = a.label d + (a.label d₀ + b.label d₀) := by rw [hd]
    _ = a.label d + diff d₀ := by rfl

/-- Every connected planar universe has an alternating assignment, unique
up to globally exchanging over and under. -/
theorem alternating_assignment_exists_unique
    (M : Map4 n) (hp : IsPlanar M) (hn : 0 < n) (hc : Connected M) :
    ∃ a : CrossingAssignment n, IsAlternating M a ∧
      ∀ b, IsAlternating M b → ∃ c : ZMod 2, ∀ d, b.label d = a.label d + c := by
  obtain ⟨a, ha⟩ := alternating_assignment_exists M hp
  exact ⟨a, ha, fun b hb => alternating_assignment_unique_up_to_swap M hc hn a b ha hb⟩

end Neuna.CombinatorialMaps
