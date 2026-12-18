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
- ~~[x] Neuna and QuadDart have separate library roots and Lake targets.~~
- ~~[x] Between these libraries, imports currently flow only from QuadDart to Neuna; Neuna does not import QuadDart.~~
- ~~[x] The main interoperability seam has been identified in `QuadDart/Representations/`, including the Neuna, import/export, equivalence, wiring, handedness, and linking modules.~~
- ~~[x] Establish an initial chapter-to-module-family map below.~~

## Current crosswalk

| Book location | Current Lean or computational home | Alignment and remaining work |
|---|---|---|
| **Part I, Chapter I: Graphs** (`book/chapters/foundations.tex`) | `Neuna/GraphTheory/` for generic finite endpoint multigraphs; `QuadDart/GraphSearch.lean` and `QuadDart/Basic.lean` for map-specific graph search and four-valent darts | ~~The general handshaking lemma is formalized as `Neuna.GraphTheory.EndpointGraph.degree_sum_eq_two_mul_card`; edge indices preserve parallel edges, and degree counts loops twice.~~ Identify which further graph concepts have reusable formal counterparts; expand the formal library to mirror expository coverage inasmuch as it improves the library. |
| **Part I, Chapter II: Combinatorial Maps** (`book/chapters/combinatorial-maps.tex`) | `QuadDart/Basic.lean`, `QuadDart/Face.lean`, and related material in `QuadDart/Connectivity.lean`, `QuadDart/GraphSearch.lean`, `QuadDart/GroupTheory/`, and `QuadDart/Homology/`; generic graph foundations are in `Neuna/GraphTheory/` | This is the closest subject match to QuadDart's core. Record section-level correspondences and identify which modules form the minimal combinatorial-map API. `QuadDart/QuadDart.lean` currently re-exports `Basic` and `Face`, not every QuadDart topic area. |
| **Part I, Chapter III: Knot Universes** (`book/chapters/knot-universe.tex`) | `QuadDart/Universes.lean`, `QuadDart/UniversesSoundness.lean`, `QuadDart/UniversesCompleteness.lean`; executable enumeration in `book/code/canonical_universes.py` | The Lean files formalize construction and characterization results; the Python program is a separate computational artifact, not a verified canonicalization procedure. Map the book's construction and algorithm sections to the relevant definitions, theorems, and validation boundaries. |
| **Part II, Chapter IV: Knots and Links** (`book/chapters/knots-and-links.tex`) | `Neuna/Representations/`, `Neuna/Knots/`, `Neuna/Bracket/`, `Neuna/Metrics/`, and `Neuna/Algebra/`; interoperability in `QuadDart/Representations/` | Neuna owns the signed Gauss-code representation and most knot/link invariant calculations. Relate each book section to its primary API and tests, while keeping named-knot examples separate from general theory. Representation bridges remain an integration layer. |

The table is a subject-level map. In particular, a row does not claim that every
statement in its chapter has been formalized, or that a listed Lean module
proves every claim made by the corresponding exposition.

## Current Neuna organization

```text
Neuna/
  GraphTheory/          # generic incidence, rank, and cycle-space results
  Representations/      # Gauss codes, I/O, allocation history, R1 moves
  Bracket/              # smoothing and symbolic bracket solution modules
  Metrics/              # writhe, Kauffman bracket, and Jones calculations
  Algebra/               # sparse Laurent arithmetic and interpretation
  Knots/                 # existing named-knot catalog
```

- ~~[x] The listed module families have canonical nested namespaces: `Neuna.GraphTheory`, `Neuna.Representations`, `Neuna.Bracket`, `Neuna.Metrics`, and `Neuna.Algebra`.~~
- ~~[x] Category umbrellas (`Neuna.GraphTheory`, `Neuna.Representations`, `Neuna.Bracket`, `Neuna.Metrics`, and `Neuna.Algebra`) are re-exported by `Neuna.lean`.~~
- ~~[x] Former flat Neuna module paths and former `QuadDart.GraphTheory` module paths remain thin import facades. Moved declarations use their canonical namespaces; old fully qualified names are not duplicated as aliases.~~
- ~~[x] The graph handshaking result is `Neuna.GraphTheory.EndpointGraph.degree_sum_eq_two_mul_card`; edge indices preserve parallel edges and degree counts loops twice. Map-specific graph connectivity and search remain in `QuadDart`.~~

## Remaining work

- [ ] Expand the crosswalk to section-level correspondences, citing primary
  declarations and tests where clear. Unmatched exposition is not automatically
  missing formalization.
- [ ] Identify a minimal canonical `Neuna.CombinatorialMaps` API and migrate
  dependency-light map foundations without creating a Neuna-to-QuadDart cycle.
- [ ] Map the knot-universe construction and soundness/completeness modules
  after the combinatorial-map boundary is stable; keep Python computation
  distinct from Lean-verified results.
- [ ] Continue adding useful graph results from Chapter I when they improve the
  library, beginning with cut parity and its application to bridges.
- [ ] Retire the `QuadDart` compatibility root or target only after its
  remaining consumers and external compatibility requirements are resolved.
- [ ] Keep the distinction between formal theorems, concrete regressions,
  worked examples, and external computation explicit in future mappings.
