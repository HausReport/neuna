module

public import Neuna.Algebra.Medial

/-!
# Complementary evaluations

Motivated by the two resolutions of a Reidemeister
type I crossing: adjoining a free circle and introducing
a pair of orientation collisions.

Under strict R1 invariance, the corresponding evaluations
combine in either order to recover the original value.

No identity, inverse, associativity or global
commutativity is assumed.
-/

@[expose] public section

namespace Neuna.Algebra

variable {X : Type*} [SmoothingAlgebra X]

/-- Two evaluations are complementary relative to `x`
when combining them in either order recovers `x`. -/
def Complementary (x a b : X) : Prop :=
  a ⋆ b = x ∧ b ⋆ a = x

/-- Complementarity is symmetric in its two arguments. -/
theorem Complementary.symm
    {x a b : X}
    (h : Complementary x a b) :
    Complementary x b a :=
  ⟨h.2, h.1⟩

/-- In a medial smoothing algebra, complementary
triples are closed under componentwise combination. -/
theorem Complementary.combine
    (hmed : Medial X)
    {x y a b c d : X}
    (hx : Complementary x a b)
    (hy : Complementary y c d) :
    Complementary (x ⋆ y) (a ⋆ c) (b ⋆ d) := by
  constructor
  · calc
      (a ⋆ c) ⋆ (b ⋆ d)
          = (a ⋆ b) ⋆ (c ⋆ d) := hmed a c b d
      _ = x ⋆ y := by rw [hx.1, hy.1]
  · calc
      (b ⋆ d) ⋆ (a ⋆ c)
          = (b ⋆ a) ⋆ (d ⋆ c) := hmed b d a c
      _ = x ⋆ y := by rw [hx.2, hy.2]

/-- Pointwise complementary primitive evaluations
remain complementary after any common sequence
of binary resolutions. -/
theorem Complementary.applyOrder
    (hmed : Medial X)
    (A B : I → S → S)
    {p pC pH : S → X}
    (hp : ∀ s, Complementary (p s) (pC s) (pH s))
    (xs : List I) :
    ∀ s, Complementary
      (Neuna.Algebra.applyOrder
        (fun i => resolve (A i) (B i)) xs p s)
      (Neuna.Algebra.applyOrder
        (fun i => resolve (A i) (B i)) xs pC s)
      (Neuna.Algebra.applyOrder
        (fun i => resolve (A i) (B i)) xs pH s) := by
  induction xs with
  | nil =>
    exact hp
  | cons i xs ih =>
    intro s
    exact Complementary.combine hmed
      (ih (A i s))
      (ih (B i s))

end Neuna.Algebra
