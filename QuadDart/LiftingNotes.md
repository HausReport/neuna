1. What the existing theorem proves
Your theorem,
QuadDart.exists_lift_embedding


takes a compact Hausdorff space \(X\), a continuous projection
\[
p:X\longrightarrow Y,
\]

and two finite, disjoint sets \(O,U\subseteq X\), representing the overpassing and underpassing preimages of crossings.

It constructs a continuous height function
\[
h:X\longrightarrow[0,1]
\]

satisfying
\[
h|_O=1,\qquad h|_U=0,
\]

such that
\[
F(x)=(p(x),h(x))
\]

is a closed topological embedding.

The particularly valuable feature is that the projection is preserved exactly. We aren't merely establishing the existence of some embedding in three-dimensional space. We are realizing the particular projection and crossing assignment supplied as input.

The proof is clean:
1. Finite subsets of a Hausdorff space are closed.
2. Compact Hausdorff spaces are normal.
3. Urysohn's lemma separates the two closed sets.
4. The height function distinguishes every pair of points identified by the projection.
5. A continuous injection from a compact space into a Hausdorff space is a closed embedding.
The theorem is independent of our choice of graph representation, which is exactly the sort of separation of responsibilities I would want in our topology layer.
2. What it does not yet prove
There are four remaining distinctions worth making.
Requirement	Status
Continuous height function exists	Proved
Resulting lift is a topological embedding	Proved
Height function can be chosen piecewise-linear	Not proved
Different lifts of the same diagram are ambient isotopic	Not proved
Also, the hypothesis hreg captures the fiber-separation property of a regular projection, but not its full geometric meaning. It does not require transverse intersections, polygonal arcs, or local regularity.

This is not a flaw. It is actually a useful generalization of the theorem.
3. Obtaining the PL result
Suppose \(X\) is the geometric realization of a finite graph and \(p\) is a piecewise-linear projection.

Subdivide the edges at:
- Every preimage of a crossing.
- Every existing breakpoint of the projection.
Assign height \(1\) to overpassing points, height \(0\) to underpassing points, and height \(1/2\), say, to all remaining subdivision vertices.

Then extend the height function linearly along each subdivided edge.
Illustrative piecewise-linear interpolation of prescribed crossing heights along a strand.
On each subdivided interval, the height function is simply
\[
h(t)=(1-t)h_0+th_1.
\]

Since both \(p\) and \(h\) are piecewise-linear, their product map
\[
F=(p,h)
\]

is piecewise-linear as well.

We already have the essential argument establishing injectivity in your existing theorem.

I'd therefore extract that part of the proof into a separate lemma, independent of Urysohn's lemma:
lift_isClosedEmbedding


It would take a supplied continuous height function satisfying the crossing constraints and establish that the lift is a closed embedding.

Both the Urysohn construction and our future PL construction could invoke it.
4. A particularly interesting theorem nearby
I think I've identified something that may save us a substantial amount of work later.

Any two normalized height functions realizing the same projection and crossing assignment give ambient-isotopic embeddings.

And we can prove this using Tietze's extension theorem, without invoking a general isotopy extension theorem.

Suppose \(h_0,h_1:X\to\mathbb R\) are two continuous height functions satisfying our existing crossing constraints.

Define
\[
g(x)=h_1(x)-h_0(x).
\]

At every crossing preimage, \(g(x)=0\), because both height functions assign exactly the same prescribed value.

Consequently,
\[
p(a)=p(b)\implies g(a)=g(b).
\]

This means that \(g\) factors through the projection:
\[
g=\bar g\circ p,
\]

where
\[
\bar g:p(X)\longrightarrow\mathbb R.
\]

Since \(X\) is compact and \(p(X)\) is Hausdorff, the projection onto its image is a quotient map. Therefore \(\bar g\) is continuous.

Now invoke Tietze's extension theorem to extend \(\bar g\) to a continuous function
\[
G:\mathbb R^2\longrightarrow\mathbb R.
\]

Define
\[
H_t(y,z)=\bigl(y,z+tG(y)\bigr),
\qquad t\in[0,1].
\]

Every \(H_t\) is a homeomorphism of three-dimensional space, with explicit inverse
\[
H_t^{-1}(y,z)=\bigl(y,z-tG(y)\bigr).
\]

Moreover,
\[
H_0=\operatorname{id}
\]

and
\[
\begin{aligned}
H_1(p(x),h_0(x))
&=(p(x),h_0(x)+G(p(x)))\\
&=(p(x),h_1(x)).
\end{aligned}
\]

We have an explicit ambient isotopy.

This is rather lovely. It is a vertical shear of the entire ambient space, preserving the planar projection throughout.

Even better, Mathlib already provides the major ingredients for this proof.
5. Relevant Mathlib machinery
I've checked the published documentation for the following declarations.
Declaration	Potential application
exists_continuous_zero_one_of_isClosed	Your existing height construction
Continuous.piecewise	Gluing continuous linear pieces
Topology.IsQuotientMap.of_surjective_continuous	Factoring height differences through the projection
Topology.IsQuotientMap.lift_comp	Constructing the continuous factored map
ContinuousMap.exists_extension'	Extending the height difference to the ambient plane
Homeomorph	Defining the vertical shear and its inverse
The relevant modules are:
- Mathlib.Topology.UrysohnsLemma
- Mathlib.Topology.Piecewise
- Mathlib.Topology.Separation.Hausdorff
- Mathlib.Topology.ContinuousMap.Basic
- Mathlib.Topology.TietzeExtension

leanprover-community.github.io+4
The Tietze argument is sufficiently independent of knots that we could formalize it immediately, using essentially the same abstract setting as your current file, with a normal ambient base space.
6. Further consequences
Several useful results are now within reach.
Proposed theorem	Estimated mathematical difficulty
Every admissible height function produces an embedding	Trivial
Every crossing fiber has at most two elements	Trivial
The set of admissible normalized height functions is convex	Trivial
Any two normalized lifts are ambient isotopic	Low–medium
Every PL projection admits a PL lift	Low mathematically; potentially medium in Lean
Every continuous normalized lift of a PL projection is tame	Corollary of the preceding two
Every crossing-free lift is ambient isotopic to its planar realization	Low
Arbitrary lifts with the same strict crossing inequalities are ambient isotopic	Additional normalization argument
Notice the particularly useful tameness result. Urysohn's lemma does not guarantee a PL embedding, but once we establish the existence of a PL lift and the ambient-isotopy theorem, its continuous lift is automatically tame.

We could also flatten any crossing-free lift using the same Tietze argument, taking \(h_1=0\). The subsequent identification with the standard unknot would require the appropriate planar topology.