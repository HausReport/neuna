# Ordered boundaries, sectors, and Tait constructions

The additive APIs are re-exported by `Neuna.CombinatorialMaps` and `Neuna`.
Existing Map4, graph, universe and diagram definitions are unchanged.

## Boundaries and sectors

`RotationMap.faceBoundary M d` starts at the supplied dart and follows positive
face traversal. It computes at most the dart-carrier size of visits and keeps
first occurrences. No representative is chosen implicitly for a face.
`faceBoundary_nodup`, `mem_faceBoundary`, and `faceBoundary_toFinset` establish
uniqueness and exact agreement with the set-valued face orbit.

`Map4.faceBoundary` provides this on the existing specialization.
`Map4.sectorFaces M v p` is the face of outgoing dart `(v,p+1)`, representing
the sector between clockwise ports p and p+1. It is a function on ports, so
repeated face incidences remain present. `Map4.coloredSectorFaces` lists sectors
of one color in clockwise order, also retaining repetitions. Its length is two
under a checkerboard coloring. Adjacent sectors have complementary colors;
opposite face corners have identical colors.

## Abstract and embedded Tait graphs

Fix `c : Face M -> ZMod 2` and `hc : IsCheckerboard M c`. Color one means black,
zero means white. `taitGraph M c hc color` has:

- vertices `TaitVertex M c color`, the original faces of that color;
- edges `Fin n`, the original crossing labels;
- endpoints the two opposite sectors at the crossing of the selected color.

Loops and parallel edges are retained by their crossing identities. All existing
face vertices are retained. `Map4.blackTaitGraph` and `whiteTaitGraph` are
convenience wrappers.

`taitMap M c hc color` uses `TaitDart M c color`, original face-corner darts
of that color. Its edge pairing is original opposite-port pairing; its rotation
is original positive face traversal. This gives cyclic order directly from
ordered face boundaries. `Map4.blackTaitMap` and `whiteTaitMap` are wrappers.

`taitEdgeEquiv` identifies crossings with embedded edges, and `taitMap_edgeCount`
proves there is exactly one edge per crossing. `taitVertexEquiv` identifies
original colored faces with embedded vertex orbits. The vertex count follows.
`taitGraph_tail_incidence` and `taitGraph_head_incidence` relate abstract endpoints
to those embedded corner incidences. These results hold whenever the supplied
coloring is valid; planarity is not needed by the definitions.

Anchor selection and bijections of orbit types are specification-only and
noncomputable. The map permutations, boundary lists, sector lists and abstract
graph endpoint construction are computable. No proof relies on native evaluation.

## Duality orientation: an explicit reversal

Both Tait maps deliberately follow the original positive face boundary order,
matching the Python implementation. Under the already established dual convention
`rotation* = rotation after edge`, these two maps are related by duality with
one side's vertex rotations reversed.

`taitColorChange` sends a corner to its original clockwise predecessor.
`taitColorChange_edge` preserves the Tait pairing, and
`taitColorChange_dual_rotation` sends dual rotation to the inverse of the
opposite-color rotation. `taitDualIso` packages this as an actual embedded-map
isomorphism:

    taitMap(color).dual  ~=  taitMap(1-color).reverseRotation

`RotationMap.Iso` requires a dart equivalence preserving both pairing and
rotation. `reverseRotation` explicitly reverses cyclic orders while retaining
edges. This distinguishes embedded duality from a comparison of abstract graph
counts. It also avoids silently changing the established Python positive-order
convention on only one color. The identity holds even for nonplanar checkerboard
maps; in the planar case it is the black/white Tait duality with the orientation
reversal dictated by these permutation conventions.

## Boundaries of scope and validation

These APIs consume a Map4 with its combinatorial face orbits. They do not add
geometric exterior-region merging, original crossing-free circles, or nesting.
Tait graphs of decorated partial traces require the later trace/region layer.
No crossing assignments, oriented signs, or collision data are inferred.

`Tests/Tait.lean` checks ordered boundaries against the shared Python R1, Hopf,
and trefoil data using the Lean kernel. It checks repeated R1 sectors and the
Tait self-loop, Tait vertex/edge counts, absence of trefoil loops, and the explicit
dual-rotation correspondence. General orbit, incidence and correspondence proofs
are separate from these finite regressions.
