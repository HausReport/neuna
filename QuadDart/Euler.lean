module

public import QuadDart.Face
public import QuadDart.Edge
public import QuadDart.Connectivity
/-!
  Euler characteristic for 4-valent combinatorial maps.
 -/
@[expose] public section

namespace QuadDart

/-- The Euler characteristic of the combinatorial map. -/
def eulerChar (M : Map4 n) : ℤ :=
  (n : ℤ) - (edgeCount M : ℤ) + (faceCount M : ℤ)

/-- A nonempty connected map whose rotation system
    describes a spherical embedding. -/
def IsPlanar (M : Map4 n) : Prop :=
  0 < n ∧ Connected M ∧ eulerChar M = 2

/-
TODO: edgeCount M = 2 * n.

TODO: eulerChar M = (faceCount M : ℤ) - (n : ℤ).

TODO: Euler characteristic is always even.

TODO: A connected nonempty map has eulerChar M ≤ 2.

TODO: Define genus for connected nonempty maps.

TODO: IsPlanar M iff M is nonempty, connected,
      and faceCount M = n + 2.

TODO: IsPlanar M iff M is nonempty, connected,
      and has genus zero.

TODO: Euler characteristic is additive under
      disjoint union.
-/

/- #eval eulerChar (oppositeMap 1)   -- 0
#eval eulerChar (adjacentAMap 1)  -- 2
#eval eulerChar (adjacentBMap 1)  -- 2

#eval eulerChar (oppositeMap 2)   -- 0
#eval eulerChar (adjacentAMap 2)  -- 4 -/
end QuadDart
