module

public import QuadDart.Checkerboard
public import QuadDart.Path

/-!
# Alternating crossings from checkerboard colorings
-/

@[expose] public section

namespace QuadDart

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

end QuadDart
