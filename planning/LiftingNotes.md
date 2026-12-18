# Height lifts — remaining formalization

[HeightLifts.lean](../Neuna/Topology/HeightLifts.lean) proves the abstract
topological results in [Spatial Realization of Diagrams](../book/chapters/knots-and-links/spatial-realization-of-diagrams.tex).
It starts with a continuous projection. CrossingFibers controls coincidences
and permits marked singleton fibers. It does not establish geometric regularity.

## Next steps toward the book theorem

1. Construct the strand domain and regular polygonal projection for an
   extended universe. Account for crossing-free circles and prove the
   required fiber description from the drawing.
2. Subdivide at all projection breakpoints and crossing preimages. Assign
   normalized heights consistently at shared vertices and glue the affine
   pieces. Prove the projection and height are PL on the same subdivision.
   Reuse lift_isClosedEmbedding for the topological embedding.
3. Identify the plane times the real line with three-space. Once a polygonal
   lift exists, normalized_lifts_ambient_isotopic transfers tameness to every
   continuous normalized lift of that projection and assignment.

## Separate questions

* Strict heights give an isotopy of embeddings. For ambient isotopy with
  unequal crossing gaps, see the positive affine rescaling proposal in the
  module header. The translation argument requires a displacement constant
  on each projection fiber.
* For an injective projection, exists_ambient_flattening already gives an
  ambient flattening. Classification as an unknot or unlink still requires
  planar topology and, for links, care with nested components.
