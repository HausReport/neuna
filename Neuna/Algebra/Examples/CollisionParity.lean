module

public import Neuna.Algebra.Smoothing
public import Neuna.Algebra.Twist

/-!
# Collision parity

An example of a smoothing algebra whose primitive
evaluation distinguishes collision-bearing circles
from collision-free circles, while its normalized
evaluation is constant.

Each compatible smoothing contributes a factor of
one and each incompatible smoothing contributes
a factor of negative two.
-/

@[expose] public section

namespace Neuna.Algebra.Examples.CollisionParity

open Neuna.Representations

/-- Combine the evaluations of sibling states
by integer addition. -/
local instance : SmoothingAlgebra ℤ where
  star a b := a + b

/-- Integer addition is medial. -/
theorem addition_medial : Medial ℤ := by
  intro a b c d
  change (a + b) + (c + d) = (a + c) + (b + d)
  abel

/-- The contribution of a single crossing to
the primitive evaluation. -/
def localWeight
    (good : TraceSmoothing)
    (choice : Option TraceSmoothing) : ℤ :=
  match choice with
  | none => 1
  | some s => if s = good then 1 else -2

/-- The two smoothing alternatives have combined
weight negative one, independently of which
smoothing is compatible. -/
theorem localWeight_sum (good : TraceSmoothing) :
    localWeight good (some .adjacentA) +
    localWeight good (some .adjacentB) = -1 := by
  cases good <;> decide

variable {n : ℕ}

/-- The primitive evaluation is the product of
the local crossing weights. -/
def primitive
    (good : Fin n → TraceSmoothing)
    (s : Choice n) : ℤ :=
  ∏ i : Fin n, localWeight (good i) (s i)

/-- The completely unresolved state has weight one. -/
theorem primitive_root
    (good : Fin n → TraceSmoothing) :
    primitive good (fun _ => none) = 1 := by
  simp [primitive, localWeight]

end Neuna.Algebra.Examples.CollisionParity
