module

public import QuadDart.Basic
public import QuadDart.Path

/-!
  Number of strand components containing crossings.
-/
@[expose] public section

namespace QuadDart

/-- A single elementary movement through the graph:
    traverse an edge or rotate at a vertex. -/
def graphStep (M : Map4 n) (d e : Dart n) : Prop :=
  e = M.edge d ∨ e = rotate d

/-- Whether two darts belong to the same connected
    component of the underlying graph. -/
def sameGraphComponent (M : Map4 n)
    (d e : Dart n) : Prop :=
  Relation.EqvGen (graphStep M) d e

/-- The underlying graph is connected if every dart
    can be reached from every other dart. -/
def Connected (M : Map4 n) : Prop :=
  ∀ d e : Dart n, sameGraphComponent M d e

/-
TODO: sameGraphComponent is an equivalence relation.

TODO: All four darts at a vertex belong to the same
      graph component.

TODO: Both darts of an edge belong to the same
      graph component.

TODO: Every strand component is contained within
      a graph component.

TODO: One strand component implies Connected.

TODO: A function invariant under edge and rotate
      is constant on each graph component.

TODO: For a connected map, such a function is
      constant on the entire dart set.

TODO: Develop computable graph connectivity.
-/
end QuadDart
