# Book-to-Lean Crosswalk

This guide tracks how the book's subject organization relates to the Lean
libraries, and the remaining work to bring them closer together. The mapping is
by mathematical subject, not a promise that every book section will have a
same-named Lean module. The book organizes an explanation; Lean modules should
also reflect dependency boundaries and reusable APIs.

Completed items are shown with Markdown strikethrough. Update this guide as
modules move or the book's active structure changes.

## Completed groundwork

- ~~[x] The active book structure groups Graphs, Combinatorial Maps, and Knot Universes in Part I, and Knots and Links in Part II.~~
- ~~[x] All library modules use the single `Neuna` root and canonical topic namespaces.~~
- ~~[x] Gauss code and dart conversion now lives in `Neuna/Representations/GaussDart/`, including import/export, equivalence, wiring and handedness. Linking lives in Neuna.Metrics.~~
- ~~[x] Establish an initial chapter-to-module-family map below.~~

## Current crosswalk

| Book location | Current Lean or computational home | Alignment and remaining work |
|---|---|---|
| **Part I, Chapter I: Graphs** (`book/chapters/foundations.tex`) | `Neuna/GraphTheory/` for generic finite endpoint multigraphs; `Neuna/CombinatorialMaps/GraphSearch.lean` for map-specific graph search over four-valent darts | ~~The general handshaking lemma is `Neuna.GraphTheory.EndpointGraph.degree_sum_eq_two_mul_card`; cut size modulo two is the degree sum on the chosen vertex set, and even-degree vertex sets have even cuts (`EndpointGraph.edgeCut_card_mod_two`, `EndpointGraph.edgeCut_card_even_of_even_degrees`). `Tests/GraphTheory.lean` checks loops and parallel edges. Four-valent edge and dart counts are formalized. Edge deletion retains vertices, bridgehood is endpoint disconnection after deletion, and cut parity proves even-degree graphs have no bridges (`EndpointGraph.no_bridges_of_even_degrees`). Edge-indexed `Walk`, `Trail`, `Cycle`, and `EulerianCircuit` types now preserve loops and parallel edges; `EulerianCircuit.degree_even` proves the necessary direction of Euler's theorem.~~ Eulerian-circuit existence and cycle-decomposition theorems, and balanced orientations, remain unmatched; expand the formal library where it improves the mathematical API. |
| **Part I, Chapter II: Combinatorial Maps** (`book/chapters/combinatorial-maps.tex`) | `Neuna/CombinatorialMaps/` in `Neuna.CombinatorialMaps`, including map primitives, face/edge/path theory, connectivity, Euler characteristic and genus, duality, checkerboard coloring, graph search/components, traversal, and homology | ~~The Chapter-II map API has canonical module paths and namespace. Map-specific `GroupTheory/` traversal and `Homology/` support, including the linear-algebra exactness dependency, are within this area. The category umbrella is `Neuna.CombinatorialMaps`; generic graph foundations remain in `Neuna/GraphTheory/`.~~ Record section-level correspondences and identify more useful links between the chapter and API. |
| **Part I, Chapter III: Knot Universes** (`book/chapters/knot-universe.tex`) | `Neuna/KnotUniverses/` in `Neuna.KnotUniverses` for construction, enumeration, soundness/completeness, and bicycle universes; executable enumeration in `book/code/canonical_universes.py` | ~~The Lean universe modules have canonical paths and namespace, and their umbrella is `Neuna.KnotUniverses`.~~ The Lean files formalize construction and characterization results; the Python program is a separate computational artifact, not a verified canonicalization procedure. Map the book's construction and algorithm sections to the relevant definitions, theorems, and validation boundaries. |
| **Part II, Chapter IV: Knots and Links** (`book/chapters/knots-and-links.tex`) | `Neuna/Representations/`, `Neuna/Knots/`, `Neuna/Bracket/`, `Neuna/Metrics/`, and `Neuna/Algebra/`; interoperability in `Neuna/Representations/GaussDart/` | Neuna owns the signed Gauss-code representation and most knot/link invariant calculations. Relate each book section to its primary API and tests, while keeping named-knot examples separate from general theory. Representation bridges remain an integration layer. |
| **Part II, Chapter VI: Requirements for Link Invariants** (`book/chapters/requirements-for-link-invariants.tex`) | `Neuna/Representations/ReidemeisterOne.lean`, `Neuna/Representations/Tangle/`, `Neuna/Representations/Trace/Link.lean`, `Neuna/Bracket/`, `Neuna/Metrics/` | The chapter states what a functional on smoothing trees must satisfy: R1 selects a child of a two-leaf tree, R2 the unique collision-free leaf of a four-leaf tree, and R3 a cancellation between two families rather than any leaf. The R1 and R2 sections moved here from Knots and Links. The tangle readings of the three moves, the marked-trigon criterion and the general tree-functional conditions are stated as open obligations, not as results. R2's combinatorial core is now proved in both layers: `TraceCore.collisionFree_iff_compatible` shows collisions are decided crossing by crossing, so `TraceCore.collisionFree_iff_eq_compatibleState` (and its `LinkTrace` and `TangleTrace` readings) pin the collision-free leaf to `TraceCore.compatibleState`, with `existsUnique_collisionFree` giving existence and uniqueness. What remains of R2 is not leaf selection but the analytic step: the weight of that leaf against the tree's other leaves. R1's two-leaf selection and R3's cancellation are untouched. |

The table is a subject-level map. In particular, a row does not claim that every
statement in its chapter has been formalized, or that a listed Lean module
proves every claim made by the corresponding exposition.

## Current Neuna organization

```text
Neuna/
  GraphTheory/          # generic incidence, rank, and cycle-space results
  Representations/      # Gauss codes, oriented diagrams, conversion, I/O and R1
  Bracket/              # smoothing and symbolic bracket solution modules
  Metrics/              # linking, writhe, Kauffman bracket and Jones calculations
  Algebra/               # sparse Laurent arithmetic and interpretation
  CombinatorialMaps/     # 4-valent maps, topology, traversal, and homology
  KnotUniverses/         # universe construction and characterization
  Topology/              # abstract lift and ambient-isotopy results
  Knots/                 # existing named-knot catalog
```

- ~~[x] The listed module families have canonical nested namespaces: `Neuna.GraphTheory`, `Neuna.Representations`, `Neuna.Bracket`, `Neuna.Metrics`, and `Neuna.Algebra`.~~
- ~~[x] Category umbrellas (`Neuna.GraphTheory`, `Neuna.Representations`, `Neuna.Bracket`, `Neuna.Metrics`, and `Neuna.Algebra`) are re-exported by `Neuna.lean`.~~
- ~~[x] Removed legacy module facades. Moved declarations use their canonical namespaces; old fully qualified names are not duplicated as aliases.~~
- ~~[x] The graph handshaking result is `Neuna.GraphTheory.EndpointGraph.degree_sum_eq_two_mul_card`; edge indices preserve parallel edges and degree counts loops twice. Map-specific connectivity and search are in `Neuna.CombinatorialMaps`.~~

Use Neuna.Representations.GaussDart.Basic for executable conversions and
Neuna.Representations.GaussDart for the full proofs. The independent
Neuna.Representations.OrientedDiagram model has no Gauss-code dependency.
Neuna.Diagnostics combines graph and polynomial data. Examples.GaussDart
and Examples.Diagnostics exercise these APIs. `Neuna/Topology/HeightLifts.lean`
contains the representation-independent topological realization results.

## Remaining work

- [ ] Expand the crosswalk to section-level correspondences, citing primary
  declarations and tests where clear. Unmatched exposition is not automatically
  missing formalization.
- ~~[x] Identify the canonical `Neuna.CombinatorialMaps` API and migrate map
  foundations, traversal, and homology support into the single library root.~~
- ~~[x] Migrate the knot-universe construction and soundness/completeness
  modules under `Neuna.KnotUniverses`; keep Python computation distinct from
  Lean-verified results.~~
- ~~[x] Apply cut parity to the bridge result from Chapter I, with an explicit
  connectivity/deletion definition that handles disconnected graphs.~~
- [ ] Keep the distinction between formal theorems, concrete regressions,
  worked examples, and external computation explicit in future mappings.
