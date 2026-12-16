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

This is a particularly fertile area given how much groundwork QuadDart already has.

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