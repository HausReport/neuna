# A combinatorial starting point for disk tangles

`Neuna.Representations.Tangle` is the public umbrella. The model contains no
coordinates or rendering state. `Tangle n m` has n interior crossings and 2m
ordered boundary endpoints. `TangleTrace source` is a partial decorated state
over that fixed source. All pre-existing map and trace APIs remain unchanged.

## Conventions settled for the trace code

These are decisions, not descriptions of the code; they exist so that the Lean
model, the Python fixtures and the book cannot drift apart.

- **Boundary count.** Write `k` for the number of boundary pseudo-vertices and
  keep `k = 2m`; the type stays `Tangle n m`.
- **Boundary positions.** `a` sits at 9 o'clock and labels run clockwise,
  `theta_i = 180 - (i-1) * 360/k`. For `k = 6` that is `240 - 60i`, giving
  `a, b, c` along the top and `f, e, d` along the bottom, left to right. The
  `Fin (2m)` index order is counterclockwise from the marked point `a`, so the
  bridge is `index 0..5 = a, f, e, d, c, b`. The Python sibling project instead
  rotates its boundary array to start at the smallest non-negative angle, which
  for this placement puts `d` at index 0: its order is `d, c, b, a, f, e`. Any
  comparison must use the bridge and not assume the two orders agree.
- **Every boundary pseudo-vertex carries exactly one strand.** Empty points are
  not representable; this matches `edge_no_fixed` and `4n + 2m` darts.
- **Free circles** is the name for the crossing-free source components, in Lean
  (`freeCircles`, `FreeCircleDecoration`), in the book and in prose. Circles
  created by smoothing are ordinary strand components, not free circles.
- **Smoothing vocabulary is `A` and `B`, and it depends on which strand is over.**
  Ports are numbered in the cyclic order `0 1 2 3`. Under an overpass on ports
  `0`/`2`, `A` is the pairing `p ↦ 1 - p` (ports `0`-`1` and `2`-`3`) and `B` is
  `p ↦ 3 - p` (ports `0`-`3` and `1`-`2`); under an overpass on `1`/`3` the two
  swap. In one sentence: **`A` sends each overport to `p + 1` and each underport
  to `p - 1`.** `TraceSmoothing.a`/`b` in `Neuna/Representations/Trace/Core.lean`
  are these two weights and `TraceSmoothing.a_port` is that sentence as a
  theorem; the constructors `adjacentA`/`adjacentB` name the *geometry* and
  neither of them can be called `A` on its own.
- A picture gloss ("`A` is horizontal, `B` is vertical", or "`A` joins the upper
  ports") is only true for one of the two over assignments. The old `H`/`V`
  letters in the book and in `r3_trace_codes.py` were also crosswise with these:
  the old `H` is the `1 - p` pairing, the old `V` the `3 - p` one.
- **Geometric tiles are not branch instructions.** The standalone
  `book/code/r3_trace_codes.py` now selects the through and cup-cap tiles
  as `I` and `E`. Its located-joint trace words are unchanged. This avoids
  conflating a global drawing frame with the signed Gauss smoother's A/B
  convention; it does not settle the local port-zero adapter.
- **Channel markers are not smoothings.** A black/white channel marker resolves
  to `A` or `B` depending on the crossing's checkerboard colour, so the same
  marker can mean different smoothings at different crossings. Channel markers
  are written `k`/`w`; `A`/`B` always denote the smoothing.
- **The marker mnemonic.** The black smoothing is the one that *joins the two
  black faces*; the white smoothing joins the two white faces. Equivalently, the
  black smoothing's arcs run through the two white quadrants. The two are always
  different smoothings, since the four quadrants alternate colour.
- **A marker needs a reference face.** The checkerboard colouring is only
  defined up to a global swap, so `k`/`w` are meaningless until one face is
  named black. The reference face is part of the example, not of the model:
  `R3aHigh` takes the face `a,1,b,a` as black. Because the code samples the
  quadrant between local ports 0 and 1, the marker also depends on port zero
  modulo 2; a shift by two ports changes nothing, a shift by one swaps `k`/`w`.
- **A collision** is an unordered joint of original ports whose inherited
  `incoming` values agree, counted once and never cancelled or reoriented. The
  canonical record is `(vertex, port pair, incoming)`; the Lean `collisionJoints`
  currently stores the equivalent unordered pair of darts.
- **Collisions come in two named kinds.** Both darts point toward the joint: a
  *black hole*, which the book also calls an **incoming collision** and counts as
  `o_-`. Both point away: a *white hole*, the book's **outgoing collision**,
  counted as `o_+`. The `incoming` field of the record already separates them, and
  in Lean `BlackHole`/`WhiteHole` name the two. A collision is exactly one of the
  two; other kinds are expected and not yet named.
- **The two R3a trees correspond only up to relabelling the boundary.** `R3aHigh` at state
  `(x1, x2, x3)` carries the same decorations as `R3aLow` at `(x1, x2, ¬x3)` once every
  boundary label shifts one step counterclockwise, `a→f→e→d→c→b→a`. This holds at all 27
  nodes of each cube, not only the leaves, and the flipped coordinate is the same at every
  node, so nodes with crossing 3 unset match directly. Decorations compared are the boundary
  pairing, the collision count, the per-strand collision multiset and the component count.
  Both collision-count distributions are `{0,2,2,2,4,4,4,6}` and both component-count
  distributions are `{3,3,3,3,3,3,3,4}`. Each tree separately has six decoration-preserving
  symmetries, one per permutation of the three crossings with compensating `A`/`B` flips.
  **With the boundary labels pinned there is no correspondence at all**: 1 of 27 nodes
  agrees, and no crossing permutation with `A`/`B` flips gives an isomorphism. The shift is a
  relabelling of the six ends, not a rotation of the disk, and it is not available for a
  tangle sitting inside a knot, where the ends are pinned by the external strands.
- **A joint carries over/under.** The drawing loses the crossing when it is smoothed, but
  `over` is a field of the source, so every node of the tree carries it, and every joint pairs
  an over end with an under end (`joint_flips_over`, `IsOverDart`). A smoothed crossing is
  therefore not featureless: its ghost is an over-to-under joint. State sums built on exactly
  this data are standard — the Kauffman bracket is the sum over the smoothing tree with weight
  `A` per `A`-smoothing, `A⁻¹` per `B`-smoothing and `d` per loop, so our tree is its index
  set. Nothing in the model prevents carrying crossing type down the tree; only the picture
  omits it.
- **Holes come in pairs at a crossing.** A smoothed crossing has either no holes or exactly
  one black and one white, two ports apart (`white_hole_add_two`, `black_hole_iff_white_hole`).
  Its four ports are two arrows in and two out, and opposite ports disagree, so a joint that
  pairs two equal arrows leaves the other joint pairing two equal arrows of the other value.
  A crossing therefore never hosts a lone hole, and a description placing a single white hole
  at one crossing and a single black hole at another matches no state.
- **An unsmoothed crossing is never a collision site.** A collision needs a
  smoothing choice, and even the pass-through joint of an unsmoothed crossing
  cannot qualify, since `incoming_opposite` makes its two arrows disagree
  (`not_collision_at_unsmoothed`). Only smoothed crossings can host collisions.
- **The code records the local pairing, not the channel.**
- **Port zero is unresolved.** Lean fixes port 0 at N; the Python derives port 0
  from the incident route tangents ("first tangent clockwise from +x"). These
  need not agree, and the correspondence is deferred until a worked example
  pins it.
- **Planarity is not required** of the source for the code's purposes.
- **The Seifert state is the collision-free one.** At each crossing choose the smoothing
  that does not pair ports 0 and 1 when their arrows agree; that choice always leaves both
  joints with opposite arrows, so the Seifert state has no collisions and is the origin of
  the book's state hypercube. In marker terms `R3aHigh` is all white and `R3aLow` all black,
  which is a fact about those two drawings, not about Seifert states.
- **Original circles versus generated edge circles.** Original source circles have no darts;
  their inherited decorations remain separate from smoothing-generated joints. Generated edge
  circles retain original darts. The state-level free-circle counters in `Trace/Counts.lean`
  include both original circles and closed dart components with every crossing resolved.
  `R3aLow`'s Seifert leaf is three short strands `a-f`, `b-c`, `d-e` and one edge circle of
  six darts. Closing that tangle along the leaf's own boundary pairing would turn each
  short strand into a circle, giving four circles in total; the model does not close the
  tangle, since the cap is a rotation-system device for the Euler certificate and leaves
  `edge` untouched.
- **In a complete state every visit is a turn.** Once a crossing is smoothed its joint
  uses adjacent ports, never the opposite pair (`complete_state_turns`), so no strand
  passes straight through a smoothed crossing. A leaf word therefore lists *joints*, not
  over/under passages; a strand can visit one crossing twice and hold both of its joints.
  `R3aHigh` with black at 1 and white at 2 and 3 shows this: the strand `b → a` is a chain
  of four joints and owns all four ports of crossing 1.
- **Dart parity of an open strand.** Interior darts pair up at joints, so a strand's dart
  count has the parity of its number of boundary ends. Every open strand in all eight
  states of `R3aHigh` has exactly two boundary ends and an even dart count, and its two
  ends point the same way exactly when its hole count is odd. The parity of holes is easy;
  the count of boundary ends is the unproved block-size-two invariant.
  `IsDiskPlanar` remains available as a certificate but is not a hypothesis.

## Source data and disk admissibility

`TangleDart n m = Dart n ⊕ Fin (2*m)`. The left summand keeps the existing
`Fin n × ZMod 4` clockwise crossing ports. The right summand lists boundary
endpoints counterclockwise around one marked circle; index zero is marked.
The dart-cardinality theorem gives `4*n + 2*m`. The circumference is not an edge.

`TangleMap` is raw edge pairing: a permutation with involution and no-fixed-point
proofs. To check disk admissibility, `capMap` joins the boundary ends at a single
exterior vertex, with rotation advancing boundary indices. Interior rotation
remains the established clockwise +1. The exterior cap is used only for this
certificate; strand connectivity never joins boundary ends at the cap.

`IsDiskPlanar` asks for

```
occupied vertices + face orbits = edges + 2 * occupied graph components
```

in this capped ribbon map. This is a finite, decidable, combinatorial Euler
certificate, consistent with the existing library convention for genus zero.
`Tangle` requires it. It rejects two crossing-free arcs whose endpoints interlace
in the specified boundary order. For m=0 there is no occupied exterior vertex;
empty incidence data has Euler equality 0=0. Separately indexed source circles
are retained outside the occupied map, as in `TraceSource`.

No geometric realization theorem is being claimed for this certificate. No
nesting placement, exterior-region merging, or analytic disk embedding is stored.
An eventual adapter may supply that additional realization information.

`Tangle` also requires inherited incoming arrows, their edge and opposite-port
laws, and optional labels/reference directions for each free circle. It stores no
over/under field: the interior rotation fixes only the cyclic port order, so which
passage is the overpass is extra data and the readers that need it (`signOf`,
`toCode`, `IsOverDart`) take it as an explicit assignment argument. True selects
ports 0/2 as over, the same polarity the importer uses on the link side. `incoming d` is vertex-relative: the strand points toward `d`'s
vertex. At an interior port the strand enters the crossing; a boundary pseudo-vertex
sits on the rim, so the same rule makes the strand point *out of the disk*.
`strandEntersDisk b` is the disk-relative reading — true when the strand leaves the
rim toward the interior, so the word begins there — and differs from
`incoming (.inr b)` by negation only.
The model has loops, parallel edges, disconnected occupied components and
separate source circles without special restrictions beyond the certificate.

Checkerboard region/color decoration is not yet an extra field of this core.
It can be developed from capped face data, with geometric nesting supplied
separately where required. A/B refer to explicit adjacent port pairings; no
checkerboard or bracket interpretation is silently attached to those names.

## Trace data and first general results

A trace assigns `Option TraceSmoothing` at each interior crossing. None keeps
the original opposite pairing; adjacentA and adjacentB reuse the existing
four-port operations. Boundary endpoints cannot be smoothing targets.

The entire decorated source is retained as a type parameter: arrows, original
edge wiring and individually indexed circles survive every update.
`localPairing` is a total involution without fixed points on interior darts. `dartPairing` returns
an optional original tangle dart, with no value at a boundary. `nextDart` first
crosses the original edge and then applies this optional continuation.

Proved facts include:

- The exact dart cardinality and the boundary orientation-convention bridge.
- Local pairing reversal, fixed-point exclusion, and retention of crossing labels.
- `nextDart = none` precisely on arrival at a boundary, with no artificial return
  edge or opposite port at that endpoint.
- A positive-fuel walk reaching the boundary on its first edge records the
  endpoint and reports actual boundary termination.
- Smoothing changes only its selected crossing, and updates at distinct
  crossings commute as decorated states.
- Previously introduced unordered collision identities persist under smoothing.
- The unsmoothed root has no marked collision joint; the established local
  compatible/incompatible zero-or-two collision theorem applies unchanged.
- Complete trace graph and strand maps coincide, and hence so do their counts.
- Every strand is counted as open or closed, with source circles on the closed side.

`walkPrefix` is deliberately fuel limited and returns both incidence data and a
boundary-termination flag. Exhausted fuel does not declare a walk closed or
finished. A general sharp termination bound is a theorem for subsequent work.

Collision joints are finite unordered pairs of original *interior* darts, so a
boundary incidence cannot accidentally become a collision joint. Equal inherited
incoming values mark a collision; neither cancellation nor reorientation occurs.
Source-arrow consistency across original edges remains available in every state.

## Components and boundary data

`strandMap` feeds the original edge pairing and local joints to the already
certified `RotationMap.Search`. Its rotation fixes each boundary dart separately.
These fixed points are a connectivity device, not local strand continuations.
`graphMap` instead permits all four turns at an unsmoothed crossing. Thus graph
and strand counts can differ before all crossings have been smoothed.

`strandDartComponents` and `graphDartComponents` are computed finite dart sets.
Their count methods add `source.freeCircles`. `openComponentCount` filters for
components with boundary endpoints; `closedComponentCount` includes source
circles. `collisionMultiset` records smoothing-generated joints per strand,
including zero for every original circle regardless of its inherited decoration.
`inheritedCollisionCount` reads the original circle words; `totalCollisionCount`
and `totalCollisionMultiset` include both contributions. Their sum and cardinality
identities hold for partial tangles too. See [collision-accounting.md](collision-accounting.md).

`boundaryConnected` is executable and proved equivalent to the underlying
mathematical connectivity relation. `boundaryBlocks` records nonempty endpoint
sets. Its definition does not assume the desired general two-endpoint theorem.
That theorem, the resulting exact count m of open strands, and complete
endpoint-matching operations are natural next results to prove.

The single-crossing example illustrates a boundary-specific distinction: its
two adjacent smoothings both have two open strands. The incompatible state has
collision multiset [1,1], so a statement that each *closed* component has an even
number of collisions cannot simply be applied to open strands.

## Closed compatibility

`TangleMap.ofMap4` and `toMap4` bridge zero-boundary incidence data. Their round
trip on an existing Map4 is proved to be the identity. `Tangle.toTraceSource`
preserves source arrows and all circle metadata.

`Tangle.ofTraceSource` and `Tangle.ofOrientedDiagram` are total: a decorated source and an
oriented diagram convert without conditions, since `Tangle` stores no planarity certificate.
Disk-ness is `TangleMap.IsDiskPlanar`, decidable on finite incidence tables; a theorem that
needs it takes it as a hypothesis (`Tangle.interior_faces_card` does), so constructions stay
obligation-free. A general equivalence between the old Map4 planarity predicate and the capped
zero-boundary predicate has not been added.

`TangleTrace.toClosedTrace` retains choices and local pairings literally.
General compatibility theorems preserve the complete set of collision identities
and its cardinality. General component-count transport across the dart-type
wrapper is left for subsequent work; concrete closed regressions check it here.

## Working examples and validation

`Examples/Tangles.lean` contains `Arc`, `Crossing`, and `Curl`, with valid edge
involutions and inherited orientations. The
crossing and curl each expose `original`, `smoothedA`, and `smoothedB`.
The tables and finite observations use the Python tangle examples' conventions.

```lean
import Neuna
import Examples.Tangles

open Neuna.Representations

#check Examples.Tangles.Crossing.diagram
#check Examples.Tangles.Crossing.smoothedA
#check TangleTrace.next_dart_eq_none_iff
#check TangleTrace.collision_joints_subset_smooth
#check TangleTrace.counts_eq_of_complete
#check TangleTrace.to_closed_trace_collision_joints

example {n m : ℕ} {S : Tangle n m} (T : TangleTrace S)
    (v : Fin n) (s : TraceSmoothing) (h : T.choice v = none) :
    T.collisionJoints ⊆ (T.smooth v s h).collisionJoints :=
  T.collision_joints_subset_smooth v s h
```

`Tests/Tangle.lean` checks all three states of the crossing and curl, plus the
arc, against Python component, endpoint-block and collision-multiset observations.
It also rejects the interlaced raw map, checks boundary traversal and checks a
closed source with two individually decorated free circles. All finite
checks run in the kernel (`decide` / `decide +kernel`), without new axioms.
These are finite regressions alongside the general theorems above; they are
not general Reidemeister, geometric-realization, or smoothing-equivalence proofs.

Validation of this initial layer: the full `lake build` completed successfully
(18530 jobs), including all existing suites and the new kernel regressions.
Standalone fixture bridges, an outside-checkout consumer importing only the
public library plus worked examples, interpreted tangle calculations, and the
existing verifier's accepted/rejected/error paths also passed. Audited new
structural proofs use only propext, Classical.choice and Quot.sound.
