<p align="center">
  <img src="nuena-banner.svg"
       alt="Nuena — Computational Knot Theory in Lean 4"
       width="100%">
</p>

# Neuna

**Neuna** is a Lean 4 library for selected aspects of computational knot theory. 
It provides representations of mathematical knots and links, supports a variety 
of diagrammatic transformations, computes solutions to knot-theoretic problems, 
and provides step-by-step verification of proposed solutions.


Developed by **T.J. Willis**. Released under the [MIT License](LICENSE).

Neuna combines an executable combinatorial model with kernel-checked structural
proofs. It is intended for studying and checking operations on explicit knot and
link codes, with a clear distinction between what the algorithms compute and
what the theorems establish.

## What the library does

- Represents ordered, oriented link components as signed overpass/underpass visits
  to labeled crossings, retaining crossing-free circles explicitly.
- Checks structural well-formedness and normalizes cyclic starting points while
  preserving crossing identities, component order, and traversal orientation.
- Performs reductive Reidemeister-one deletion with structural preservation and
  counting theorems, and tracks allocation ceilings so deletion does not reset
  the next available crossing label.
- Computes A/B smoothings and complete scheduled frontiers, retaining branch
  paths, repeated diagrams, empty components, and allocation history.
- Calculates writhe, the reduced Kauffman bracket, and the writhe-normalized
  Jones polynomial using exact sparse Laurent arithmetic.
- Parses and prints compact Gauss codes, reads and writes checked JSON, and
  verifies submitted expansions against a reference computed from trusted input.
- Provides named unknot, unlink, Hopf-link, and right/left trefoil codes in a
  separate catalog.

### Mathematical conventions

Each crossing has a positive label and exactly two visits: one overpass and one
underpass, both carrying the same crossing sign. Labels may have gaps. A component
is a cyclic traversal stored as a linear list; normalization chooses its
minimum-label overpass as the start, falling back to the minimum-label underpass.
It does not relabel crossings, reverse traversal, or sort components.

An empty component represents a crossing-free circle. Thus `[[]]` is a valid
one-component diagram, while the raw diagram `[]` has no components and is not
well formed. In the compact **text** format, `[]` denotes that one empty circle.

Schedules contain distinct labels present in the original state, in the order to
be smoothed. Each parent emits its A child before its B child. Paths distinguish
branches even when their diagrams agree; the recorded exponent is the number of
A choices minus the number of B choices. Raw expansions retain their diagram
brackets; a separate evaluator applies circle factors only after every crossing
has been resolved.

### What is proved

General kernel-checked theorems connect executable diagram/state validators to
their structural predicates. They also establish normalization and conditional
relabeling preservation, R1 success/refusal criteria, structural and counting
properties of deletion, and freshness relative to a saved allocation ceiling.
The Laurent-arithmetic bridge proves that executable normalization, addition,
multiplication, shifts, scaling, powers, sums, and checked exponent conversion
agree with their Mathlib specifications. Further results connect successful
terminal-frontier evaluation to its state sum, preserve writhe under cyclic
normalization, and specify the exact Jones-variable conversion.

Smoothing, scheduled expansion, JSON interchange, and verification also have
concrete kernel-checked or runtime regression checks. These finite checks do not
establish universal smoothing correctness, verifier soundness/completeness, or
parser/serialization correctness. General normalization idempotence and cyclic
invariance remain future work. Structural validity does not establish planar
realizability, geometric knot equivalence, or bracket-polynomial invariance.
Declaration docstrings explain each theorem's hypotheses, role, and limits.

## Getting started

Install Lean 4 and Lake using the [official installation instructions](https://lean-lang.org/install/).
The checkout pins **Lean `v4.37.0-rc1`** in [lean-toolchain](lean-toolchain) and the
matching Mathlib revision in [lakefile.toml](lakefile.toml). Let `elan` select that
toolchain rather than substituting another Lean version.

From the repository root:

```bash
lake exe cache get
lake build
```

The first command retrieves available Mathlib build artifacts. The default build
checks the library, named catalog, tests, and examples, and builds the
`verify-expansion` launcher. Project warnings are treated as errors. On Windows,
run these commands inside WSL; the current development environment is Ubuntu 24.04.

To check just the regression and example libraries:

```bash
lake build Tests Examples
```

### A small Lean example

Generate a step-by-step Kauffman bracket solution for the right trefoil and
print it as a two-column Markdown table:

```lean
module
import Neuna
meta import Neuna

open Neuna

public def main : IO Unit := do
  let solution ← match bracketSolution? trefoilRight with
    | .ok solution => pure solution
    | .error message => throw (IO.userError message)
  let markdown ← match solution.toMarkdown with
    | .ok markdown => pure markdown
    | .error message => throw (IO.userError message)
  IO.println markdown
```

Save this as `Quickstart.lean` in the repository root and run:

```bash
lake env lean --run Quickstart.lean > trefoil-solution.md
```

Open `trefoil-solution.md` in a Markdown viewer with LaTeX support. Each row
shows the current expression and an explanation, rewriting one bracket at a
time before substituting `d`, distributing, and collecting terms. The final
bracket polynomial is $-A^{5} - A^{-3} + A^{-7}$.
The rows are pedagogical calculations, not Lean proof certificates.

For a smaller dependency surface, import the specific module you need. Named
codes require `Neuna.Knots` or an individual catalog module, such as
`Neuna.Knots.Unknot`; `Neuna.GaussCode` contains only the general model.

## Bracket, writhe, and Jones calculations

The public functions are `writhe` (a raw overpass-sign sum), `writhe?` (checked),
`kauffmanBracket?`, `normalizedBracket?`, and `jonesPolynomial?`. The polynomial
calculators return `Except String` results and reject malformed diagrams. The
bracket calculator computes a full smoothing expansion and is exponential in
the number of crossings; it does not silently apply R1 simplifications.

For example, save this in a Lean file in the repository root and run it with
`lake env lean --run FILE.lean`:

```lean
module
import Neuna
meta import Neuna

open Neuna

public def main : IO Unit := do
  IO.println s!"writhe: {writhe trefoilRight}"
  match kauffmanBracket? trefoilRight with
  | .ok p => IO.println s!"bracket: {p.format}"
  | .error e => throw (IO.userError e)
  match jonesPolynomial? trefoilRight with
  | .ok p => IO.println s!"Jones: {p.format}"
  | .error e => throw (IO.userError e)
```

The right-trefoil code gives writhe `3`, bracket
`-A^(5) - A^(-3) + A^(-7)`, and Jones polynomial `-t^(4) + t^(3) + t`.

The conventions are

```text
delta = -A^2 - A^(-2)
<unknot> = 1
<D> = sum_s A^(a(s)-b(s)) * delta^(circles(s)-1)
f_D(A) = (-A^3)^(-writhe(D)) * <D>
t = A^(-4)
```

`SparseLaurent` stores `(exponent, coefficient)` terms in strictly decreasing
exponent order, combining duplicates and deleting zero coefficients. Integer
coefficients and exponents are exact; standard `+`, `-`, `*`, and natural powers
are available. Its `toMathlib` interpretation is a noncomputable specification,
while the calculators and printers use only executable sparse arithmetic. Import
`Neuna.LaurentPolynomial.Basic` for the runtime representation and operations, or
`Neuna.LaurentPolynomial.Mathlib` for the interpretation/proofs as well. The
`Neuna.LaurentPolynomial` umbrella continues to re-export both layers.

A `JonesPolynomial` stores integer exponents of **`q = sqrt(t)`** in `inSqrtT`.
This represents links' half-integral `t` exponents without rounding: the
2-component unlink has Jones value `-t^(1/2) - t^(-1/2)`. The normalized `A`
polynomial is available separately through `normalizedBracket?`. Conversion
rejects odd `A` exponents rather than truncating an incompatible substitution.

`bracketOfExpansion?` evaluates an existing structurally admissible **complete**
expansion. It refuses partial schedules or leaves with surviving crossings;
partial expansions still represent sums of residual diagram brackets. It does
not authenticate submitted smoothing results. Continue to use the expansion
verifier when those intermediate diagrams must be checked: equal polynomials
alone do not imply equal expansions.

These are calculations on the supplied Gauss data. The arithmetic/state-sum and
conversion proofs do not establish general geometric Reidemeister invariance,
correctness of smoothing, or planar realizability.

## Command-line verification

The verifier accepts a trusted problem and a submitted expansion:

```bash
lake exe verify-expansion problem.json submission.json
```

For a minimal accepted example, save this as `problem.json`:

```json
{"original":{"code":"[]","max_label_used":0},"schedule":[]}
```

Save this as `submission.json`:

```json
{
  "format": "kt.smoothing-expansion",
  "version": 1,
  "original": {"code": "[]", "max_label_used": 0},
  "schedule": [],
  "branches": [{"path": "", "code": "[]"}]
}
```

An empty schedule has one root branch, whose path is the empty string. The command
emits one JSON result with `status`, `accepted`, `message`, and `mismatches`.

| Exit code | Meaning |
| --- | --- |
| `0` | Accepted: the submission agrees with the computed reference. |
| `1` | Rejected: the submission is malformed, incorrectly bound, or differs. |
| `2` | Invalid trusted input, unreadable files, or a verifier/infrastructure error. |

Trusted-problem validation happens first. Comparison permits cyclic-start changes
and branch-row permutation, while retaining labels, signs, component order and
orientation, explicit circles, allocation ceilings, and schedule order. Acceptance
means agreement with Neuna's executable convention. Run the launcher from a
configured checkout with Lean, Lake, and the project sources available.

## Library layout

| Module | Purpose |
| --- | --- |
| [`Neuna.GaussCode`](Neuna/GaussCode.lean) | Representation, structural validation, normalization, and general theorems. |
| [`Neuna.Knots`](Neuna/Knots.lean) | Unknot, unlink, Hopf, and trefoil catalog with code-specific results. |
| [`Neuna.ReidemeisterOne`](Neuna/ReidemeisterOne.lean) | Adjacency-based R1 deletion and its structural/counting proofs. |
| [`Neuna.LabelHistory`](Neuna/LabelHistory.lean) | Saved allocation ceilings, freshness, and deletion history. |
| [`Neuna.Smoothing`](Neuna/Smoothing.lean) | Sign-dependent A/B splicing and reversal-parity correction. |
| [`Neuna.SmoothingExpansion`](Neuna/SmoothingExpansion.lean) | Ordered schedules, branch paths, and complete final frontiers. |
| [`Neuna.GaussCodeIO`](Neuna/GaussCodeIO.lean) | Compact code syntax and checked state JSON. |
| [`Neuna.SmoothingExpansionValidation`](Neuna/SmoothingExpansionValidation.lean) | Pure structural validation, shared by interchange, verification, and evaluation. |
| [`Neuna.SmoothingExpansionIO`](Neuna/SmoothingExpansionIO.lean) | Expansion JSON conversion and file wrappers. |
| [`Neuna.Verifier`](Neuna/Verifier.lean) | Trusted-problem validation, reference comparison, and diagnostics. |
| [`Neuna.LaurentPolynomial.Basic`](Neuna/LaurentPolynomial/Basic.lean) | Executable canonical sparse arithmetic and storage-invariant proofs. |
| [`Neuna.LaurentPolynomial.Mathlib`](Neuna/LaurentPolynomial/Mathlib.lean) | Noncomputable Laurent-ring interpretation and arithmetic-refinement proofs. |
| [`Neuna.Writhe`](Neuna/Writhe.lean) | Crossing-sign sum, checked writhe, and normalization preservation. |
| [`Neuna.KauffmanBracket`](Neuna/KauffmanBracket.lean) | Full state-sum evaluation with explicit terminal-circle checks. |
| [`Neuna.JonesPolynomial`](Neuna/JonesPolynomial.lean) | Writhe normalization and exact integer/half-integer Jones powers. |

[Tests/](Tests/) contains regression tests and parser probes, including
[`Tests.IO`](Tests/IO.lean) and [`Tests.Verifier`](Tests/Verifier.lean).
[Examples/](Examples/) contains worked examples and their accompanying checks;
the linked-trefoil expansion fixture is shared with the regression suites.
[CLI/](CLI/) contains the command-line launcher, runner, and verifier fixture bridge.

## Documentation

Source modules and declarations document semantics, conventions, preconditions,
failure behavior, and proof scope. The mathematical write-up is in
[docs/](docs/); some historical notes there still refer to an earlier workspace
layout and external Python harnesses.

HTML API documentation is an **opt-in** build, separate from ordinary code checks:

```bash
./docbuild/build.sh
python3 -m http.server 8000 --bind 127.0.0.1 --directory docbuild/.lake/build/doc
```

Then open [the library page](http://localhost:8000/Neuna.html). The initial build
also documents imported dependencies and can take substantially longer than a
normal build. See [docbuild/README.md](docbuild/README.md) for details.

## Contributing

Keep changes focused, run `lake build`, and place standalone regression tests in
`Tests/`. Preserve the pinned toolchain and dependency revisions unless an upgrade
is part of the change. Keep declaration docs current, especially the distinction
between general theorems and concrete checks; do not weaken proofs with `sorry`
or new axioms to make a build pass.

## About the name

**Neuna** recalls *Neuna Fata*, an archaic name associated with
[Nona](https://divinitesgrecoromaines.omeka.net/items/show/55989), one of the Roman
Fates. Nona [spun the thread of life](https://www.getty.edu/cona/CONAIconographyRecord.aspx?iconid=901002189),
a fitting namesake for a library about strands, crossings, and their connections.

## Author and license

Copyright (c) **2026 T.J. Willis**.

Neuna is distributed under the [MIT License](LICENSE). Preserve the copyright and
permission notice when redistributing copies or substantial portions of the
software. Dependencies retain their own licenses.

## Pedagogical bracket solutions

`bracketSolution?` produces a structured calculation and its exact final Laurent
polynomial. `BracketSolution.toMarkdown` renders a two-column table containing
inline LaTeX and explanations. See the [positive-curl solution](docs/examples/positive-curl-solution.md)
for a complete example ending in `-A^3`.

```lean
module
import Neuna
meta import Neuna

public def main : IO Unit := do
  match Neuna.bracketSolution? Neuna.trefoilRight with
  | .error message => throw (IO.userError message)
  | .ok solution =>
    match solution.toMarkdown with
    | .error message => throw (IO.userError message)
    | .ok markdown => IO.println markdown
```

Run a saved example from the checkout with `lake env lean --run FILE.lean`.
A Markdown viewer with LaTeX support displays the mathematical notation.

Output from this sample is shown in the following table.  Note that the table is quite wide.

| Current expression | Explanation |
| --- | --- |
| $\left\langle\mathtt{[O1+U2+O3+U1+O2+U3+]}\right\rangle$ | Input (cyclic starting points normalized) |
| $= A \cdot \left\langle\mathtt{[[O3+U2+],[O2+U3+]]}\right\rangle + A^{-1} \cdot \left\langle\mathtt{[O2-U2-O3-U3-]}\right\rangle$ | Rule 3: smooth crossing 1 in bracket 1; coefficients A and A^(-1) |
| $= A \cdot \left(A \cdot \left\langle\mathtt{[O3+U3+]}\right\rangle + A^{-1} \cdot \left\langle\mathtt{[O3-U3-]}\right\rangle\right) + A^{-1} \cdot \left\langle\mathtt{[O2-U2-O3-U3-]}\right\rangle$ | Rule 3: smooth crossing 2 in bracket 1; coefficients A and A^(-1) |
| $= A \cdot \left(A \cdot \left(A \cdot \left\langle\mathtt{[[],[]]}\right\rangle + A^{-1} \cdot \left\langle\mathtt{[]}\right\rangle\right) + A^{-1} \cdot \left\langle\mathtt{[O3-U3-]}\right\rangle\right) + A^{-1} \cdot \left\langle\mathtt{[O2-U2-O3-U3-]}\right\rangle$ | Rule 3: smooth crossing 3 in bracket 1; coefficients A and A^(-1) |
| $= A \cdot \left(A \cdot \left(A \cdot d \cdot \left\langle\mathtt{[]}\right\rangle + A^{-1} \cdot \left\langle\mathtt{[]}\right\rangle\right) + A^{-1} \cdot \left\langle\mathtt{[O3-U3-]}\right\rangle\right) + A^{-1} \cdot \left\langle\mathtt{[O2-U2-O3-U3-]}\right\rangle$ | Rule 2: remove one extra circle from bracket 1; multiply by d |
| $= A \cdot \left(A \cdot \left(A \cdot d \cdot 1 + A^{-1} \cdot \left\langle\mathtt{[]}\right\rangle\right) + A^{-1} \cdot \left\langle\mathtt{[O3-U3-]}\right\rangle\right) + A^{-1} \cdot \left\langle\mathtt{[O2-U2-O3-U3-]}\right\rangle$ | Rule 1: replace bracket 1 by 1 |
| $= A \cdot \left(A \cdot \left(A \cdot d \cdot 1 + A^{-1} \cdot 1\right) + A^{-1} \cdot \left\langle\mathtt{[O3-U3-]}\right\rangle\right) + A^{-1} \cdot \left\langle\mathtt{[O2-U2-O3-U3-]}\right\rangle$ | Rule 1: replace bracket 1 by 1 |
| $= A \cdot \left(A \cdot \left(A \cdot d \cdot 1 + A^{-1} \cdot 1\right) + A^{-1} \cdot \left(A \cdot \left\langle\mathtt{[]}\right\rangle + A^{-1} \cdot \left\langle\mathtt{[[],[]]}\right\rangle\right)\right) + A^{-1} \cdot \left\langle\mathtt{[O2-U2-O3-U3-]}\right\rangle$ | Rule 3: smooth crossing 3 in bracket 1; coefficients A and A^(-1) |
| $= A \cdot \left(A \cdot \left(A \cdot d \cdot 1 + A^{-1} \cdot 1\right) + A^{-1} \cdot \left(A \cdot 1 + A^{-1} \cdot \left\langle\mathtt{[[],[]]}\right\rangle\right)\right) + A^{-1} \cdot \left\langle\mathtt{[O2-U2-O3-U3-]}\right\rangle$ | Rule 1: replace bracket 1 by 1 |
| $= A \cdot \left(A \cdot \left(A \cdot d \cdot 1 + A^{-1} \cdot 1\right) + A^{-1} \cdot \left(A \cdot 1 + A^{-1} \cdot d \cdot \left\langle\mathtt{[]}\right\rangle\right)\right) + A^{-1} \cdot \left\langle\mathtt{[O2-U2-O3-U3-]}\right\rangle$ | Rule 2: remove one extra circle from bracket 1; multiply by d |
| $= A \cdot \left(A \cdot \left(A \cdot d \cdot 1 + A^{-1} \cdot 1\right) + A^{-1} \cdot \left(A \cdot 1 + A^{-1} \cdot d \cdot 1\right)\right) + A^{-1} \cdot \left\langle\mathtt{[O2-U2-O3-U3-]}\right\rangle$ | Rule 1: replace bracket 1 by 1 |
| $= A \cdot \left(A \cdot \left(A \cdot d \cdot 1 + A^{-1} \cdot 1\right) + A^{-1} \cdot \left(A \cdot 1 + A^{-1} \cdot d \cdot 1\right)\right) + A^{-1} \cdot \left(A \cdot \left\langle\mathtt{[O3-U3-]}\right\rangle + A^{-1} \cdot \left\langle\mathtt{[[],[O3-U3-]]}\right\rangle\right)$ | Rule 3: smooth crossing 2 in bracket 1; coefficients A and A^(-1) |
| $= A \cdot \left(A \cdot \left(A \cdot d \cdot 1 + A^{-1} \cdot 1\right) + A^{-1} \cdot \left(A \cdot 1 + A^{-1} \cdot d \cdot 1\right)\right) + A^{-1} \cdot \left(A \cdot \left(A \cdot \left\langle\mathtt{[]}\right\rangle + A^{-1} \cdot \left\langle\mathtt{[[],[]]}\right\rangle\right) + A^{-1} \cdot \left\langle\mathtt{[[],[O3-U3-]]}\right\rangle\right)$ | Rule 3: smooth crossing 3 in bracket 1; coefficients A and A^(-1) |
| $= A \cdot \left(A \cdot \left(A \cdot d \cdot 1 + A^{-1} \cdot 1\right) + A^{-1} \cdot \left(A \cdot 1 + A^{-1} \cdot d \cdot 1\right)\right) + A^{-1} \cdot \left(A \cdot \left(A \cdot 1 + A^{-1} \cdot \left\langle\mathtt{[[],[]]}\right\rangle\right) + A^{-1} \cdot \left\langle\mathtt{[[],[O3-U3-]]}\right\rangle\right)$ | Rule 1: replace bracket 1 by 1 |
| $= A \cdot \left(A \cdot \left(A \cdot d \cdot 1 + A^{-1} \cdot 1\right) + A^{-1} \cdot \left(A \cdot 1 + A^{-1} \cdot d \cdot 1\right)\right) + A^{-1} \cdot \left(A \cdot \left(A \cdot 1 + A^{-1} \cdot d \cdot \left\langle\mathtt{[]}\right\rangle\right) + A^{-1} \cdot \left\langle\mathtt{[[],[O3-U3-]]}\right\rangle\right)$ | Rule 2: remove one extra circle from bracket 1; multiply by d |
| $= A \cdot \left(A \cdot \left(A \cdot d \cdot 1 + A^{-1} \cdot 1\right) + A^{-1} \cdot \left(A \cdot 1 + A^{-1} \cdot d \cdot 1\right)\right) + A^{-1} \cdot \left(A \cdot \left(A \cdot 1 + A^{-1} \cdot d \cdot 1\right) + A^{-1} \cdot \left\langle\mathtt{[[],[O3-U3-]]}\right\rangle\right)$ | Rule 1: replace bracket 1 by 1 |
| $= A \cdot \left(A \cdot \left(A \cdot d \cdot 1 + A^{-1} \cdot 1\right) + A^{-1} \cdot \left(A \cdot 1 + A^{-1} \cdot d \cdot 1\right)\right) + A^{-1} \cdot \left(A \cdot \left(A \cdot 1 + A^{-1} \cdot d \cdot 1\right) + A^{-1} \cdot d \cdot \left\langle\mathtt{[O3-U3-]}\right\rangle\right)$ | Rule 2: remove one extra circle from bracket 1; multiply by d |
| $= A \cdot \left(A \cdot \left(A \cdot d \cdot 1 + A^{-1} \cdot 1\right) + A^{-1} \cdot \left(A \cdot 1 + A^{-1} \cdot d \cdot 1\right)\right) + A^{-1} \cdot \left(A \cdot \left(A \cdot 1 + A^{-1} \cdot d \cdot 1\right) + A^{-1} \cdot d \cdot \left(A \cdot \left\langle\mathtt{[]}\right\rangle + A^{-1} \cdot \left\langle\mathtt{[[],[]]}\right\rangle\right)\right)$ | Rule 3: smooth crossing 3 in bracket 1; coefficients A and A^(-1) |
| $= A \cdot \left(A \cdot \left(A \cdot d \cdot 1 + A^{-1} \cdot 1\right) + A^{-1} \cdot \left(A \cdot 1 + A^{-1} \cdot d \cdot 1\right)\right) + A^{-1} \cdot \left(A \cdot \left(A \cdot 1 + A^{-1} \cdot d \cdot 1\right) + A^{-1} \cdot d \cdot \left(A \cdot 1 + A^{-1} \cdot \left\langle\mathtt{[[],[]]}\right\rangle\right)\right)$ | Rule 1: replace bracket 1 by 1 |
| $= A \cdot \left(A \cdot \left(A \cdot d \cdot 1 + A^{-1} \cdot 1\right) + A^{-1} \cdot \left(A \cdot 1 + A^{-1} \cdot d \cdot 1\right)\right) + A^{-1} \cdot \left(A \cdot \left(A \cdot 1 + A^{-1} \cdot d \cdot 1\right) + A^{-1} \cdot d \cdot \left(A \cdot 1 + A^{-1} \cdot d \cdot \left\langle\mathtt{[]}\right\rangle\right)\right)$ | Rule 2: remove one extra circle from bracket 1; multiply by d |
| $= A \cdot \left(A \cdot \left(A \cdot d \cdot 1 + A^{-1} \cdot 1\right) + A^{-1} \cdot \left(A \cdot 1 + A^{-1} \cdot d \cdot 1\right)\right) + A^{-1} \cdot \left(A \cdot \left(A \cdot 1 + A^{-1} \cdot d \cdot 1\right) + A^{-1} \cdot d \cdot \left(A \cdot 1 + A^{-1} \cdot d \cdot 1\right)\right)$ | Rule 1: replace bracket 1 by 1 |
| $= A \cdot \left(A \cdot \left(A \cdot d + A^{-1}\right) + A^{-1} \cdot \left(A + A^{-1} \cdot d\right)\right) + A^{-1} \cdot \left(A \cdot \left(A + A^{-1} \cdot d\right) + A^{-1} \cdot d \cdot \left(A + A^{-1} \cdot d\right)\right)$ | Simplify zero and unit factors |
| $= A \cdot \left(A \cdot \left(A \cdot \left(-A^{2} - A^{-2}\right) + A^{-1}\right) + A^{-1} \cdot \left(A + A^{-1} \cdot \left(-A^{2} - A^{-2}\right)\right)\right) + A^{-1} \cdot \left(A \cdot \left(A + A^{-1} \cdot \left(-A^{2} - A^{-2}\right)\right) + A^{-1} \cdot \left(-A^{2} - A^{-2}\right) \cdot \left(A + A^{-1} \cdot \left(-A^{2} - A^{-2}\right)\right)\right)$ | Substitute d = -A^2 - A^(-2) |
| $= A \cdot A \cdot A \cdot \left(-A^{2}\right) + A \cdot A \cdot A \cdot \left(-A^{-2}\right) + A \cdot A \cdot A^{-1} + A \cdot A^{-1} \cdot A + A \cdot A^{-1} \cdot A^{-1} \cdot \left(-A^{2}\right) + A \cdot A^{-1} \cdot A^{-1} \cdot \left(-A^{-2}\right) + A^{-1} \cdot A \cdot A + A^{-1} \cdot A \cdot A^{-1} \cdot \left(-A^{2}\right) + A^{-1} \cdot A \cdot A^{-1} \cdot \left(-A^{-2}\right) + A^{-1} \cdot A^{-1} \cdot \left(-A^{2}\right) \cdot A + A^{-1} \cdot A^{-1} \cdot \left(-A^{2}\right) \cdot A^{-1} \cdot \left(-A^{2}\right) + A^{-1} \cdot A^{-1} \cdot \left(-A^{2}\right) \cdot A^{-1} \cdot \left(-A^{-2}\right) + A^{-1} \cdot A^{-1} \cdot \left(-A^{-2}\right) \cdot A + A^{-1} \cdot A^{-1} \cdot \left(-A^{-2}\right) \cdot A^{-1} \cdot \left(-A^{2}\right) + A^{-1} \cdot A^{-1} \cdot \left(-A^{-2}\right) \cdot A^{-1} \cdot \left(-A^{-2}\right)$ | Distribute products and powers over sums |
| $= -A^{5} + -A^{-3} + A^{-7}$ | Multiply powers of A and collect like terms |

Each bracket-rule row changes **one** selected bracket, searching left to right
and depth first. The generator evaluates a single circle, removes one extra
circle, or expands the smallest crossing label, in that order of priority.
Fresh brackets wait until later rows. Nested products and sums retain their
structure until separately labelled identity simplification, `d` substitution,
distribution, and Laurent collection stages. Cyclic starts are normalized before
the initial row. Malformed diagrams and failed steps return errors rather than
partial solutions. The trace and state-sum calculation grow exponentially with
the number of crossings; these demonstrations suit small diagrams.

The symbolic vocabulary is integers, signed powers of `A`, `d`, diagram brackets,
addition, multiplication, negation, and nonnegative powers of expressions.
There is no text parser. `bracketStateSolution?` also accepts a diagram with an
allocation ceiling. Each explanation retains a rule and selected syntax path;
rendering does not erase this structured data.

`Solution Expression Reason` and `SolutionRow Expression Reason` are independent
of knot theory. Other teaching tools can reuse their Markdown renderer with
expression and explanation callbacks. These are pedagogical records, not Lean
proof certificates. Neither generation nor rendering proves general rewrite
soundness or geometric invariance; regression tests check intermediate values
against the existing exact bracket calculator on concrete examples.
