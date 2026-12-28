module

public import Neuna.Algebra.Examples.CollisionParity
public import Tests.LinkTrace.R1

/-! Generated joints and inherited source decorations are deliberately separate.
Finite checks include the empty collided-word sentinel and a three-letter inherited word:
no evenness condition on newly generated joints is imposed on inherited metadata. -/
public section

namespace Tests.CollisionParity

open Neuna.Clean
open Neuna.Representations
open Neuna.Algebra.Examples.CollisionParity

/-- A crossing-free, directed unknot. -/
def unknotSource : TraceSource 0 :=
  ⟨{ OrientedDiagram.unlink 1 with
      circles := [Neuna.Clean.Circle.positive] }⟩

def unknot : LinkTrace unknotSource :=
  LinkTrace.root unknotSource

theorem unknot_collisionCount :
    unknot.collisionCount = 0 := by
  exact unknot.collisionCount_eq_zero_of_isDiagram
    (LinkTrace.isDiagram_root unknotSource)

/-- A circle with two generated collisions and an
ordinary circle have distinct primitive evaluations. -/
theorem C2_ne_O :
    tracePrimitive Tests.LinkTrace.R1.state2 ≠
    tracePrimitive unknot := by
  exact tracePrimitive_ne_of_two_of_zero
    Tests.LinkTrace.R1.state2
    unknot
    Tests.LinkTrace.R1.collisions_2
    unknot_collisionCount

end Tests.CollisionParity
