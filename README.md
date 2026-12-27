<p align="center">
  <img src="nuena-banner.svg"
       alt="Neuna — Computational Knot Theory in Lean 4"
       width="100%">
</p>

# Neuna

**Computational knot theory, combinatorial mathematics, and formal proof
in Lean 4.**

Neuna is an open-source mathematical library and companion book exploring
knot theory through finite combinatorial representations, executable
algorithms, and machine-checked proofs.

Beginning with graphs and combinatorial maps, the project develops the
mathematical foundations needed to represent, construct, enumerate,
and study knots and links computationally.

The library and book are developed together. The book emphasizes mathematical
motivation and accessible proofs; the library makes those constructions
executable and establishes selected results formally in Lean.

## Mathematical scope

| Area | Topics |
| --- | --- |
| Graph theory | Multigraphs, incidence matrices, cycle spaces |
| Combinatorial maps | Darts, permutation representations, faces, duality, connectivity |
| Surface topology | Euler characteristic, genus, cellular homology, planar exactness |
| Knot universes | Strand traversal, components, orientations, checkerboard colouring |
| Enumeration | Universe construction, canonical representations, symmetry |
| Knot representations | Signed Gauss codes, crossing assignments, oriented diagrams |
| Knot invariants | Writhe, linking calculations, Kauffman bracket, Jones polynomial |
| Smoothing trees | Trace states, free circles, collision joints, FRED expansion |
| Algebra | Exact sparse Laurent-polynomial arithmetic |
| Verification | Executable checking of submitted smoothing expansions |

### Selected formal results

The library includes machine-checked results concerning:

- Cellular chain complexes and exactness for spherical maps.
- Existence of checkerboard colourings for planar knot universes.
- Existence and connected-case uniqueness of alternating assignments,
  up to global exchange of overpasses and underpasses.
- Even intersection cardinality of distinct strand components
  in planar universes.
- Enumeration of compatible strand orientations.
- Soundness and completeness of universe growth operations.
- The structure, topology, and symmetries of bicycle universes.

The project distinguishes general formal theorems, executable constructions,
and regression tests on particular examples.

## The book

**Computational Knot Theory**

*Combinatorial Representations, Algorithms, and Formal Proofs in Lean 4*

By T. J. Willis.

The accompanying [book](book/) develops the subject from its foundations,
with mathematical proofs, diagrams, worked examples, exercises, algorithms,
and connections to the Lean implementation.

It is intended for advanced undergraduate and graduate students,
mathematicians, and programmers interested in computational topology
or formal mathematics.

The book is a developing manuscript. Not every mathematical result
presented in it has yet been formalized in Lean.

## Getting started

Install Lean and Lake using the
[official installation instructions](https://lean-lang.org/install/).

```bash
git clone https://github.com/HausReport/neuna.git
cd neuna
lake exe cache get
lake build
```

The project pins its Lean and Mathlib versions in
[`lean-toolchain`](lean-toolchain) and [`lakefile.toml`](lakefile.toml).

The default `lake build` checks the library, examples, and verification
executable. Run the regression suite separately with:

```bash
lake test
```

This builds the `Tests` library, checking its proofs and executing its
elaboration-time checks (including `#guard`). Successful cached tests are
reused until their sources or dependencies change.

### First calculation

Create a file named `Quickstart.lean`:

```lean
import Neuna

#eval Neuna.Metrics.writhe Neuna.trefoilRight
-- 3
```

Then run:

```bash
lake env lean Quickstart.lean
```

## Repository organization

| Directory | Contents |
| --- | --- |
| [`Neuna/`](Neuna/) | Mathematical library |
| [`Examples/`](Examples/) | Worked computational and mathematical examples |
| [`Tests/`](Tests/) | Regression tests |
| [`CLI/`](CLI/) | Command-line utilities |
| [`book/`](book/) | LaTeX source for the companion book |
| [`docs/`](docs/) | Supplementary mathematical and technical documentation |
| [`docbuild/`](docbuild/) | Optional HTML API documentation |
| [`saveme/`](saveme/) | Scratch material, outside every build target |

The public library is re-exported through [`Neuna.lean`](Neuna.lean).

## Building the book

With LuaLaTeX, Biber, latexmk, and the required LaTeX packages installed,
run from the repository root:

```bash
lake exe book
```

This generates Git-based version information and builds the manuscript.

See [`book/README.md`](book/README.md) for detailed instructions,
including the LaTeX authoring workflow.

## API documentation

The optional HTML API documentation can be generated with:

```bash
./docbuild/build.sh
```

See [`docbuild/README.md`](docbuild/README.md) for details.

## Expansion verification

Neuna also provides a command-line utility for checking submitted
Kauffman bracket expansions:

```bash
lake exe verify-expansion problem.json submission.json
```

See [`Neuna/Verifier.lean`](Neuna/Verifier.lean) for the verification API.

## Smoothing-tree demo

The smoothing-tree (FRED) machinery is exercised by a demo that reads entries of the
library's tangle catalog:

```bash
lake exe fred-demo
lake exe fred-demo omega_1a_left omega_1a_right
```

It prints one line per node of each tangle's tree, with the counts of that partial trace and
its free circles, then one block per node listing each free circle's visits and turn signs.

Four smaller launchers print what they are given and nothing else:

```bash
lake exe load-diagram knot 3at_1
lake exe tangle-trees
lake exe diagnostics-demo
lake exe bracket-solution-demo
```

## Scope and limitations

Neuna is an ongoing mathematical and formalization project.

A machine-checked calculation on a diagram encoding does not, by itself,
establish its geometric realizability or prove invariance under
Reidemeister moves. The library distinguishes these obligations and
documents which results have been formally established.

## Contributing

Contributions, mathematical corrections, formal proofs, examples,
and constructive criticism are welcome.

Please preserve the pinned toolchain, keep changes focused, and
distinguish general mathematical theorems from computational
regression tests.

## About the name

Neuna takes its name from Neuna Fata, associated with Nona,
one of the Roman Fates traditionally responsible for spinning
the thread of life.

## License

Copyright (c) 2026 T. J. Willis.

The software is released under the [MIT License](LICENSE). The companion
book is licensed under [CC BY 4.0](book/LICENSE.md), except where otherwise
credited. Software code listings retain the MIT License.
Dependencies retain their respective licenses.
