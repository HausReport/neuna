module

public import QuadDart.Basic
public import QuadDart.Path

/-!
  Number of strand components containing crossings.
-/
@[expose] public section

namespace QuadDart

def componentCount (M : Map4 n) : ℕ :=
  pathCount M / 2

/-- All darts belonging to the strand component containing d. -/
def componentOf (M : Map4 n) (d : Dart n) :
    Finset (Dart n) :=
  pathOf M d ∪ pathOf M (M.edge d)

/-- The collection of all unoriented strand components. -/
def components (M : Map4 n) : Finset (Finset (Dart n)) :=
  Finset.univ.image (componentOf M)







end QuadDart
