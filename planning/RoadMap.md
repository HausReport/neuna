That sounds like an excellent use of the next hour. No apology necessary for the tangent, either. Establishing the ownership and licensing boundaries before consolidation was worthwhile.

I'd treat the braindump as an inventory of possibilities, **not a commitment to implement everything**. We can prioritize later. There are several directions in which the combined library could grow considerably.

## **1. The braindump**

Here's my initial contribution. I'd eventually put this into a `ROADMAP.md` in Neuna, separate from the README.

### **Representation theory**

- ~~General importer completeness.~~
- Bilateral correspondence between oriented darts and signed Gauss codes.
- Bijection on representation equivalence classes.
- Preservation of crossing and component counts.
- Preservation of writhe.
- Classical realizability of signed Gauss codes.
- Canonical forms for diagram isomorphism.
- Disconnected diagram nesting and exterior-face information.
- Planar diagram (PD) code representation.
- Enhanced quandle presentation as a potentially lossless representation.

### **Reidemeister moves**

- Dart-native RI, RII and RIII.
- Enumeration of available moves on a given diagram.
- Constructive as well as reductive moves.
- Preservation of planarity, orientation and component count.
- Correspondence with Gauss-code-based moves.
- Representation and verification of Reidemeister move sequences.
- Automated diagram simplification.
- Bounded Reidemeister-distance searches.
- Examples where RIII enables subsequent simplification.

### **Quandles and algebraic machinery**

- Extract quandle presentations from Gauss codes.
- Extract quandle presentations directly from darts.
- Prove agreement between the two constructions.
- Recover diagrams from sufficiently enriched presentations.
- Fox \\(n\\)-colourings.
- Finite quandle colourings.
- Alexander quandles.
- Wirtinger group presentations.
- Alexander matrices and polynomial calculations.

### **Polynomial invariants**

- Dart-native A/B smoothing.
- Smoothing commutes with representation translation.
- Independent dart-based Kauffman bracket implementation.
- Agreement between both bracket implementations.
- Independence of smoothing order.
- Multiplicativity under connected sum.
- Disjoint union formulas.
- Behaviour under mirroring and orientation reversal.
- Formal proofs of Reidemeister invariance.
- Skein relations.
- More efficient state-sum evaluation.

### **Combinatorial topology and universes**

This is a particularly fertile area given how much groundwork the
`Neuna.CombinatorialMaps` modules already provide.

- Construct checkerboard colourings algorithmically.
- Construct the dual graph of a combinatorial map.
- Construct both Tait graphs of a universe.
- Establish planar duality results for the Tait graphs.
- Characterize nugatory crossings.
- Investigate prime and composite diagrams.
- Enumerate reduced alternating diagrams.
- Adequacy of reduced alternating diagrams.
- Kauffman bracket span of reduced alternating diagrams.
- Spanning-tree formulations of the bracket.
- Connected sum and disjoint union operations.
- Positive-genus diagrams and virtual knot theory.

### **Enumeration and computational experiments**

- Enumerate edge involutions on small dart sets.
- Enumerate universes up to isomorphism.
- Enumerate planar universes.
- Enumerate alternating knot diagrams.
- Count knot versus link diagrams by crossing number.
- Study the distribution of genus among combinatorial maps.
- Study the distribution of strand component counts.
- Search for distinct knots sharing polynomial invariants.
- Search for difficult unknot diagrams.
- Compare simplification strategies experimentally.

### **I/O and visualization**

- SVG rendering of knot diagrams.
- Planar graph layout.
- Graphical over/under and orientation decorations.
- Crossing, edge and dart labels.
- Checkerboard-coloured faces.
- Highlighting candidate Reidemeister moves.
- Rendering intermediate smoothing states.
- JSON serialization of dart diagrams.
- Graphviz export.
- Interactive diagram exploration.
- Expanded knot and link catalog.

### **Mathematical exercises and formalized literature**

- Continue working through Kauffman's *On Knots*.
- Expand `Examples/Universes`.
- ~~Prove existence and uniqueness up to global over/under swap of alternating assignments on connected planar universes.~~
- ~~Formalize the first-encounter-over assignment for a traversal covering every crossing.~~
- Prove that the resulting first-encounter-over diagram is an unknot.
- Identify elementary theorems suited to our permutation machinery.
- Accompany formal proofs with readable mathematical proofs.
- Maintain bibliographic references to source exercises.
- Develop worked examples of representation translations.
- Develop verified knot-theoretic exercises and their solutions.

### **General-purpose mathematical infrastructure**

We've been accumulating useful machinery that isn't inherently knot-theoretic.

- ~~Finite permutation orbit enumeration.~~
- ~~Matching cycle representatives across reordered finite seed lists.~~
- Verified graph search.
- Reconstruction of permutations from cyclic lists.
- Canonical representatives under finite group actions.
- Permutation-system isomorphisms.
- General combinatorial maps beyond valence four.
- Reusable cellular homology machinery.
- ~~Mod-two component cycles bound face chains in planar maps.~~
- ~~Even intersection parity for distinct planar strand components.~~
- ~~Integrality of the signed crossing sum and integer linking-number definition.~~

## **2. Particularly attractive near-term projects**

If we eventually want to pick a handful of tasks with a high mathematical return on effort, these stand out to me:

| Project                                | Mathematical interest | Estimated relative effort |
| -------------------------------------- | --------------------- | ------------------------- |
| Complete representation correspondence | Very high             | Medium–high               |
| Dart-native smoothings                 | Very high             | Medium                    |
| Tait graphs                            | High                  | Medium                    |
| Reidemeister move recognition          | High                  | Medium                    |
| Finite quandle colourings              | High                  | Low–medium                |
| Small universe enumeration             | High                  | Medium                    |
| SVG rendering                          | High practical value  | Medium–high               |
| Further Kauffman exercises             | Variable              | Variable                  |

The effort estimates are preliminary judgments, not assessments based on a fresh source-code audit.

## **3. Additions from Physics/Chemistry Applications**

7. Additions to our braindump
- [ ] Artin braid groups and braid closures.
- [ ] Yang–Baxter equation.
- ~~Linking-number definition and integrality.~~
- [ ] Linking-number invariance under Reidemeister moves.
- [ ] Topological chirality certificates.
- [ ] Tangle representations and composition.
- [ ] Rational tangles and continued fractions.
- [ ] DNA recombination equations.
- [ ] Spatial graphs and molecular chirality.
- [ ] Tutte polynomial.
- [ ] Potts partition function.
- [ ] Verified correspondence between graph, knot and statistical mechanical polynomials.
Rational tangles are the item I'd particularly flag for future exploration. They're computationally approachable, mathematically rich, have established scientific applications, and would give us a fourth representation closely related to our existing three.

## 2.4–2.6 — Cyclic Orderings, Rotation Systems, and Combinatorial Maps

A few particularly useful results from this installment
There are three results here that I think will pay substantial dividends later.

The standard-form theorem. This provides the mathematical justification for our entire Map4 architecture. We are not sacrificing generality by fixing the rotation permutation and storing only the edge involution.

The characterization of relabelings. The exercise near the end is particularly interesting. It is effectively a characterization of the centralizer of the standard rotation permutation.

For four-valent maps, this gives the group
\[
C_{\mathfrak S_{4n}}(\sigma)
\cong (\mathbb Z/4\mathbb Z)^n\rtimes S_n.
\]

This is the wreath product \(C_4\wr S_n\), of order \(4^n n!\).

It could become quite useful when we eventually investigate canonical representations, map enumeration, automorphisms, and the elimination of duplicate computational results.

The number of possible wirings. For our four-valent case, the final exercise becomes
\[
|\operatorname{Map4}(n)|
=(4n-1)!!
=\frac{(4n)!}{2^{2n}(2n)!}.
\]

Growth of the number of labeled four-valent maps
Vertices	Darts	Possible wirings
0	0	1
1	4	3
2	8	105
3	12	10,395
4	16	2,027,025
5	20	654,729,075
6	24	316,234,143,225
These counts include disconnected and nonplanar maps.

There is some potentially interesting computational mathematics lurking here, especially once we begin imposing connectivity and genus-zero constraints.

## Connectivity
Result	Likely usefulness	Mathematical effort
Connectivity as permutation-group orbits	Foundational	Low
Connected-component decomposition	Enumeration and genus	Low
Automorphisms determined by one dart	Canonicalization	Low
Face handshaking lemma	Euler characteristic	Very low
Even number of odd-degree faces	Parity arguments	Very low
Face-degree invariance under reversal	Mirror representations	Low
Small-face characterizations	Reidemeister move detection	Very low
Bipartite graphs have even-degree faces	Duality and coloring	Low
There is also a rather beautiful theorem waiting for us once we establish Euler's formula.

Every nonempty planar four-valent combinatorial map contains a face of degree at most three.

For a connected planar four-valent map with \(n\) vertices, we will have
\[
V=n,\qquad E=2n,\qquad F=n+2.
\]

Consequently, its average face degree is
\[
\frac{\sum_f\deg(f)}{F}
=
\frac{4n}{n+2}
=
4-\frac{8}{n+2}
<4.
\]

Thus some face must be a monogon, bigon, or trigon.

Even better, combining Euler's formula with the face-degree distribution yields
\[
\boxed{\sum_{j\geq1}(4-j)f_j=8.}
\]

Expanding this expression gives
\[
3f_1+2f_2+f_3
=
8+f_5+2f_6+3f_7+\cdots.
\]

This is a remarkably strong constraint on planar knot universes. For example, a connected planar universe containing neither monogons nor bigons must contain at least eight trigons.

We should definitely include this result when we specialize to universes in Chapter 3.

## Duality
Some particularly valuable results
I think this section has yielded considerably more than the definition of duality itself.
1. Three particularly economical identities
The entire construction rests on three identities:
\[
\begin{aligned}
\sigma^*&=\phi,\\
\alpha^*&=\alpha,\\
\phi^*&=\sigma.
\end{aligned}
\]

From these, we obtain involutivity, the interchange of vertices and faces, preservation of connectivity, and equality of automorphism groups.

That's a remarkably good return on a very small amount of mathematical machinery.
2. Checkerboard coloring as a purely algebraic problem
This is particularly relevant to our library.

A checkerboard coloring exists if and only if we can find a function
\[
q:D\longrightarrow\mathbb Z/2\mathbb Z
\]

satisfying
\[
\boxed{
\begin{aligned}
q(\sigma(d))&=q(d)+1,\\
q(\alpha(d))&=q(d)+1.
\end{aligned}
}
\]

There is no need to construct the dual graph explicitly, enumerate face orbits, or work with quotient types.

Moreover, the difference between any two such functions is constant on each connected component. This gives us existence-dependent uniqueness and the exact count \(2^{\kappa(M)}\).

This connects particularly nicely to our earlier work on alternating crossing assignments.
3. Duality as a theorem-generating mechanism
We now have the following relationships.
Property of \(M\)	Equivalent property of \(M^*\)
Connected	Connected
\(k\)-regular	Every face has degree \(k\)
Every face has degree \(k\)	\(k\)-regular
Face-bicolorable	Bipartite underlying graph
Bipartite underlying graph	Face-bicolorable
Every vertex has even degree	Every face has even degree
Edge is a bridge	Corresponding edge is a loop (planar case)
These relationships allow us to obtain entire families of results through duality rather than proving them independently.
Potential Lean development
One architectural observation: the class of four-valent combinatorial maps is not closed under duality.

The dual of a Map4 may have vertices of arbitrary positive degree.

I would therefore resist introducing a dual operation of type
Map4 n → Map4 m


in the general case.

Instead, we might eventually want a lightweight general combinatorial map structure containing an arbitrary finite dart type, a rotation permutation, and a fixed-point-free edge involution.

Much of this chapter could then be formalized at that level, with Map4 serving as a specialized, computationally convenient representation.

There is no urgency to make that architectural change now.




## Chapter 3
What I find particularly appealing about Chapter 3 is that we can establish several substantial theorems there.

For example:

Theorem. A universe with \(k\) strand components admits precisely \(2^k\) distinct orientation assignments.

Theorem. Every planar universe admits a checkerboard colouring.

Theorem. Any two distinct strand components of a planar universe intersect an even number of times.

Theorem. The geometric realization of the resolved strands of a universe is homeomorphic to a finite disjoint union of circles.

All of these are independent of crossing assignments.

I'd reserve Kauffman's alternating-assignment theorem for Chapter 4, since it introduces over/under information.

2. Matrices might be a more fruitful addition
I share your intuition about incidence matrices. There is a beautiful unification lurking here.

For a connected four-valent combinatorial map with \(n\) vertices and \(f\) faces, we have:
Object	Matrix dimensions
Vertex adjacency matrix	\(n\times n\)
Edge permutation matrix	\(4n\times4n\)
Rotation permutation matrix	\(4n\times4n\)
Strand traversal matrix	\(4n\times4n\)
Primal boundary matrix \(\partial_1\)	\(n\times2n\)
Face boundary matrix \(\partial_2\)	\(2n\times f\)
Dual adjacency matrix	\(f\times f\)
Over \(\mathbb F_2\), our chain complex becomes
\[
\mathbb F_2^f
\xrightarrow{\partial_2}
\mathbb F_2^{2n}
\xrightarrow{\partial_1}
\mathbb F_2^n.
\]

Homology becomes computational linear algebra.

In particular,
\[
\begin{aligned}
\beta_1
&=\dim H_1\\
&=\dim\ker\partial_1-\dim\operatorname{im}\partial_2\\
&=2n-\operatorname{rank}\partial_1
      -\operatorname{rank}\partial_2.
\end{aligned}
\]

For a connected, closed, orientable surface,
\[
\boxed{\beta_1=2g.}
\]

So we can express planarity of a connected combinatorial map as a matrix rank condition:
\[
\boxed{
M\text{ is planar}
\iff
\operatorname{rank}\partial_1+
\operatorname{rank}\partial_2=2n.
}
\]

That is quite close to the matrix characterization we were searching for yesterday.

There are several other attractive avenues:
- Graph Laplacians.
- Kirchhoff's matrix-tree theorem.
- Smith normal form and integral homology.
- Permutation matrices and orbit enumeration.
- Characteristic polynomials and map isomorphism invariants.
- Primal–dual relationships between boundary matrices.
A future chapter entitled Algebraic Methods for Combinatorial Maps could accommodate much of this.
3. When deeper homology would become worthwhile
I can envision several occasions in Part II or III where we will have a compelling reason to develop more algebraic topology.
Topic	Machinery worth introducing
Knot and link complements	Homology, fundamental groups
Linking numbers	Homological intersection pairings
Seifert surfaces	Integral homology, intersection forms
Alexander polynomial	Covering spaces, modules, presentation matrices
Khovanov homology	Graded chain complexes, homological algebra
Knots in other surfaces	Surface homology, duality
Spatial realizations	Singular and simplicial homology
The knot complement, in particular, would provide excellent motivation for introducing homology as a topological invariant and distinguishing it from its various computational constructions. That would be a natural occasion to discuss Eilenberg–Steenrod.
4. My recommendation
I'd put the following on our roadmap, but not undertake it now:
- [ ] Matrix representations of combinatorial maps
- [ ] Computational homology and Smith normal form
- [ ] Homology theories and the Eilenberg–Steenrod axioms
- [ ] Homology of knot and link complements

