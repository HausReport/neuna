module

public import QuadDart.Basic
/-!
# Strand traversal in 4-valent combinatorial maps
-/

@[expose] public section


namespace QuadDart

/-- Follow an edge and pass straight through the next vertex. -/
def pathNext (M : Map4 n) (d : Dart n) : Dart n :=
  opposite (M.edge d)

/-- The permutation describing directed strand traversal. -/
def pathPerm (M : Map4 n) : Equiv.Perm (Dart n) :=
  M.edge.trans (oppositePerm n)

theorem pathPerm_apply (M : Map4 n) (d : Dart n) :
    pathPerm M d = pathNext M d := by
  rfl

/-- Whether two darts lie on the same directed strand cycle. -/
def samePath (M : Map4 n) (d e : Dart n) : Prop :=
  (pathPerm M).SameCycle d e

/-- All darts belonging to the directed cycle containing d. -/
def pathOf (M : Map4 n) (d : Dart n) :
    Finset (Dart n) :=
  Finset.univ.filter ((pathPerm M).SameCycle d)

/-- The collection of all directed strand cycles. -/
def paths (M : Map4 n) : Finset (Finset (Dart n)) :=
  Finset.univ.image (pathOf M)

/-- The number of directed strand cycles. -/
def pathCount (M : Map4 n) : ℕ :=
  (paths M).card


/-
TODO: The directed paths partition the dart set.

TODO: Reversing a directed path produces a distinct
      directed path of equal length.

TODO: Path reversal is a fixed-point-free involution
      on the set of directed paths.

TODO: Consequently, pathCount M is always even.

TODO: The sum of all path lengths is 4 * n.
-/
/-
TODO: The cycles of pathPerm occur in distinct pairs,
      corresponding to the two orientations of each
      strand component.

TODO: Consequently, the number of pathPerm cycles
      is always even.
-/
end QuadDart
