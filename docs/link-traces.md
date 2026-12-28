# Link traces on persistent darts

`Neuna.Representations.TraceSource` retains the original `Map4`, its incoming
arrow assignment and orientation proof, and individually indexed free circles.
It stores no over/under field: the importer puts the overpass on ports 0 and 2,
so an overpass is exactly an even port. Circle
labels and directions are optional metadata; an unknown direction stays unknown.
`TraceSource.ofOrientedDiagram` adapts the existing representation without
changing its APIs.

A `LinkTrace source` assigns each original vertex either `none` (opposite
ports, unsmoothed), `adjacentA`, or `adjacentB`. These are port pairings, not
bracket weights or checkerboard color names. The fixed branch names are
`TraceSmoothing.a = adjacentB` and `TraceSmoothing.b = adjacentA`; both FRED
trees and the choice printer use these definitions without an over assignment.
Every state retains the same
source and original dart set, including complete states. `smooth` requires a
proof that its vertex is unsmoothed. Distinct such updates commute.

Arrows remain attached to original darts. They are not repaired after smoothing.
A collision joint is an unordered pair of original darts with equal incoming
values at a smoothed vertex. `collisionJoints` counts each joint once; it retains
its location and both arrows through the source. The local theorem establishes
zero joints for the compatible choice and two for the incompatible choice.
Previously introduced joints persist under subsequent smoothings.

## Selected local exterior face

`OrientedDiagram.exteriorDart` optionally designates a face by an original dart;
`exteriorFace` returns its `Map4.faceOf` orbit. Gauss import selects the face
immediately left of the directed edge departing the first written crossing
occurrence, skipping crossing-free components. The importer records incoming
visits, so the representative is the opposite of that first visit. Clockwise
rotation after crossing an edge follows its left face from a departing dart.

For a diagram constructed without written traversal data, the field defaults to
the outgoing dart on the port-0 passage at vertex zero: port 0 when outgoing,
otherwise port 2. Crossing-free diagrams have `none`; no darts are invented.
`withExteriorDart` returns a diagram with another selected representative and
preserves the underlying map, orientation and original circle decorations.

This is one local face orbit, not a placement of disconnected components or
circles, a containment tree, or a planarity certificate. The designation is
not encoded in Gauss syntax; reimporting exported code chooses a new default.
String import retains the existing normalized map and crossing numbering while
using the first pre-normalization occurrence to choose the exterior. Existing
structural diagram isomorphisms do not require preservation of this designation.

## Two kinds of components

`strandDartComponents` follows original edges and the selected local pairing.
`graphDartComponents` additionally allows every port at an unsmoothed crossing
to communicate. These counts can differ for partial states, and coincide for
complete states. Both counts include the source's dart-free circles separately.
`collisionMultiset` records one collision count per strand, including zero
entries for free circles. A newly separated circle remains a component
of original darts; it is never confused with a source circle.

The additive `RotationMap.Search` algorithm saturates finite dart sets under
edge and rotation steps. Its membership theorem identifies the result with
the equivalence closure defining occupied graph connectivity. The trace
component theorem proves that each occupied strand is exactly the union of
two disjoint, nonempty traversal cycles. It applies to partial traces too.
The root count agrees with the existing Map4 component count, plus source circles.

## Python boundary and validation

The companion `src/LinkTrace.py` uses immutable source/state records and
portable ID `4*v+p`. It validates edges and inherited arrows before admitting
a source. `RoutedDiagram.trace` translates the renderer's B/W markers into
explicit port pairings. Existing renderer methods remain available;
`componentCount` retains its strand-count meaning, with explicit strand and
graph methods now available. The older complete-state API retains its return
shape and uses the shared connectivity engine.

`generate_trace_fixtures.py` exports six sources and all 50 partial states,
including R1, Hopf, trefoil, double curl, empty data, and two named source circles.
Generated Lean checks compare every local pairing, collision joint/count,
component count and collision multiset against Python observations. They are
finite kernel checks, alongside the general Lean theorems described above.
Neither these records nor their theorems claim geometric nesting, trace
isomorphism classification, Reidemeister invariance, or link equivalence.

## Generated, inherited, and total collisions

`collisionCount` and `collisionMultiset` retain their generated-joint meaning.
An original dart-free circle contributes a zero entry to `collisionMultiset`,
even if its decoration is `Sense.collided word`.
`inheritedCollisionCount` sums the original circles' recorded word lengths;
`totalCollisionCount` adds it to the generated count. `totalCollisionMultiset`
replaces the original-circle zeros by those word lengths, preserving the
number of strand components. These APIs and the general sum/cardinality
proofs are shared with tangle accounting. See [collision-accounting.md](collision-accounting.md)
for the distinction from collided-circle counts and the empty-word sentinel.
