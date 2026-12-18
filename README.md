<p align="center">
  <img src="nuena-banner.svg"
       alt="Neuna — computational knot theory in Lean 4"
       width="100%">
</p>

# Neuna

Neuna is a Lean 4 library and companion book about combinatorial and
computational knot theory. It represents knot and link diagrams as finite data,
provides executable operations and exact invariant calculations, and proves
selected structural properties in Lean's kernel.

The project is intentionally scoped: a formally checked calculation on a
diagram encoding does not by itself prove that the encoding is geometrically
realizable or that a polynomial is invariant under every Reidemeister move.
The code distinguishes general theorems from concrete regressions and explains
the limits of each result in its source documentation.

## What is here

The public library is re-exported by [`Neuna.lean`](Neuna.lean). Its main areas
are:

- **Representations** — signed Gauss codes, oriented diagrams, validation, and
  normalization.
- **Graph theory, combinatorial maps, and knot universes** — finite structures
  for studying diagrams, strands, and related constructions.
- **Bracket and metrics** — smoothing and expansion, writhe, the Kauffman
  bracket, Jones polynomials, and linking calculations.
- **Algebra** — exact sparse Laurent-polynomial arithmetic.
- **Knots and topology** — reusable named knot/link codes and separate
  topological results.
- **Verification** — JSON interchange and a command-line checker for submitted
  smoothing expansions.

The repository is organized around these complementary resources:

| Path | Contents |
| --- | --- |
| [`Neuna/`](Neuna/) | The library, organized by mathematical subject. |
| [`Examples/`](Examples/) | Worked examples and their accompanying checks. |
| [`Tests/`](Tests/) | Standalone regression tests and parser probes. |
| [`CLI/`](CLI/) | The expansion-verification launcher and fixture bridges. |
| [`book/`](book/) | The developing LaTeX book, *Computational Knot Theory*. |
| [`docs/`](docs/) | Supplementary notes and examples. |
| [`docbuild/`](docbuild/) | The separate, optional HTML API-documentation project. |

## Build the Lean project

Install Lean and Lake using the [official instructions](https://lean-lang.org/install/).
The checkout pins Lean **`v4.37.0-rc1`** in
[`lean-toolchain`](lean-toolchain), with the matching Mathlib revision in
[`lakefile.toml`](lakefile.toml). From the repository root:

```bash
lake exe cache get
lake build
```

The default build checks the library, tests, examples, and
`verify-expansion` executable. Warnings are treated as errors.

For example, after importing `Neuna`, a simple calculation can be run with
`lake env lean --run`:

```lean
import Neuna

#eval Neuna.Metrics.writhe Neuna.trefoilRight
```

## Verify a submitted expansion

The command-line checker takes a trusted problem description and a submitted
expansion:

```bash
lake exe verify-expansion problem.json submission.json
```

It compares the submission with a reference computed by Neuna. Acceptance
means agreement with the executable convention and input checks; it is not a
proof of general smoothing correctness or geometric knot equivalence. See
[`Neuna/Verifier.lean`](Neuna/Verifier.lean) for the API and
[`book/README.md`](book/README.md) for the book's detailed build and authoring
instructions.

## Documentation

Build the book from `book/` with LuaLaTeX and `latexmk`:

```bash
cd book
latexmk -gg -lualatex -interaction=nonstopmode -halt-on-error main.tex
```

The optional HTML API site is built from the repository root:

```bash
./docbuild/build.sh
```

See [`docbuild/README.md`](docbuild/README.md) for viewing the generated site
and details of that separate build.

## Contributing

Keep changes focused, preserve the pinned toolchain, and add standalone
regressions under `Tests/`. When documenting or extending proofs, distinguish
properties established for all inputs from checks on particular examples.

## License

Copyright (c) 2026 T. J. Willis. Neuna is released under the
[MIT License](LICENSE). Dependencies retain their own licenses.
