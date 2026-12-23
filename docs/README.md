# Formalization notes

Paths below follow the current layout. The `check_*.py` cross-check harnesses
and the `examples/*.json` problems this note refers to belong to the older
`kt/formal` checkout and are **not** part of this repository; the Lean theorems
they used to supplement stand on their own.

Run `~/.elan/bin/lake build` in the repository root to check the proofs. The
default target builds the `Neuna` library plus `Examples` and `Tests`.

The first milestone covers structural well-formedness, examples, and a general
proof that normalization preserves validity, component count, and encounter
count. `ValidDiagram` packages a diagram with its proof; `normalizeValid`
retains that guarantee.

Build the write-up from the repository root with:

```bash
mkdir -p output/pdf
tectonic docs/gauss-code-foundations.tex --outdir output/pdf
```

The Lean model accepts arbitrary positive labels for structural validity;
consecutive numbering is a presentation matter. Classical realizability,
normalization idempotence, parser correspondence, general smoothing correctness,
geometric Reidemeister equivalence, and bracket invariance remain future work.
See the write-up for precise scope.
Normalization is now rotation-only: surviving crossing labels never change.
The distinguished encounter is the minimum-label overpass, falling back to
the minimum-label underpass for a component with no overpasses. Empty components
are unchanged. Python tests cover all starting points of several examples, and
Lean includes concrete kernel-checked normalization and cyclic-rotation cases;
a general Lean cyclic-invariance theorem remains future work.

## Document structure and sharing

`gauss-code-foundations.tex` is the main document. It includes:

- `gauss-code-contract.tex`: the English representation, move, schedule,
  branch-order, algebra, and answer-format rules.
- `gauss-code-maintainer-notes.tex`: implementation routes, formal proof
  status, and what different checks establish. This material is separate
  from the solver's task contract.

`task-specification.tex` builds the same contract without the maintainer
appendices. Use that PDF when supplying conventions to a solver.

From the repository root, regenerate the eight-branch example with:

```bash
python3 docs/generate_example_table.py
```

The generator checks the saved JSON against a fresh expansion before writing
the LaTeX table. From `docs`, compile both variants with Tectonic:

```text
tectonic gauss-code-foundations.tex --outdir ../output/pdf
tectonic task-specification.tex --outdir ../output/pdf
```

## Reductive R1

`Neuna/Representations/ReidemeisterOne.lean` implements the ordered-visit adjacency test and
optional normalized removal. General theorems characterize success/refusal and
prove preservation of well-formedness and component count, with exactly two
encounters (one crossing) removed. `removeR1Valid?` returns a proof-carrying
diagram on success. Kernel-checked examples include both signs and O/U orders,
wraparound adjacency, newly empty components, and refusals.

The older checkout compares Python and Lean on a generated finite suite with
`check_r1_python.py`. Those checks supplement the universal Lean theorems and
do not constitute a universal proof of the Python interpreter or a geometric
isotopy theorem.

## Label allocation history

`Neuna/Representations/LabelHistory.lean` records a diagram plus its allocation ceiling.
It proves that the next label (ceiling + 1) is absent from a state satisfying
the bound invariant, and that successful R1 removal preserves both the ceiling
and state validity. This is a freshness proof, not a full formalization of
R1 addition. Python also carries the ceiling through smoothing. Its JSON-ready
`to_dict`/`from_dict` state format preserves history that plain Gauss text omits.
The Python/Lean correspondence script (older checkout) checks removal states as well as codes.

## Native Lean smoothing

`Neuna/Bracket/Smoothing.lean` implements `SmoothingChoice.a` / `.b`, `smooth?`,
`smoothState?`, and the diagram aliases `aSmoothing?` / `bSmoothing?`.
Both entry points reject malformed diagrams and missing labels with `none`;
the state entry point also validates the allocation ceiling. Normalization,
splicing, sign-parity correction, empty components, original labels and ceilings
follow the English task specification. Functions return no polynomial factors.

The executable checks `wellFormedCheck` and `stateWellFormedCheck` have general
equivalence proofs to the existing predicates, in their respective owning
modules. This validation proof is distinct from a proof of smoothing correctness.
The default build imports `Examples/SmoothingExamples.lean`, whose 28 named
regressions cover both choices/signs, split/merge placement, parity, cyclic raw
inputs, malformed input, sparse labels and allocation history.

After `lake build`, run from the repository root:

```bash
python3 <older-checkout>/check_smoothing_python.py
```

The deterministic harness (older checkout) generates concrete Lean equality proofs comparing
both native smoothing entry points to Python, including expected rejection
outcomes. It audits the validator proofs, every named smoothing regression and
all generated equality proofs for unauthorized axioms. Python exceptions for
invalid inputs correspond to Lean `none`; successful comparisons include the
entire code and allocation history. The Lean computation never invokes Python.
The saved generated source under `.lake/` is retained for diagnosis on a failed
comparison. General preservation and geometric/endpoint correctness proofs
remain deferred. Native scheduled expansion and JSON I/O are described below.

## Native Lean scheduled expansion

`Neuna/Bracket/SmoothingExpansion.lean` defines `SmoothingPath`, `SmoothingBranch`
(`path`, `state`) and `SmoothingExpansion` (`original`, `schedule`, `branches`).
All records derive `Repr` and `DecidableEq`. `computeExpansion?` validates the
whole state and schedule before doing any smoothing, stores a normalized
original, and returns `none` on invalid input or any child failure. Schedules
must contain distinct positive labels present in the original. Labels and
allocation history are retained; schedules are never sorted.

At every level each parent emits A then B. An empty schedule returns one root
branch with exponent 0 and index 1. `.exponent : Int` counts A minus B without
natural-number subtraction; `.index : Nat` interprets A/B as binary 0/1 and
adds one. Duplicate diagrams at different paths and all empty components remain.

`Examples/SmoothingExpansionExamples.lean` checks the full linked-trefoil
`[8,7,6]` expansion, including all eight diagrams, paths and metadata, as well
as empty schedules, malformed inputs, sparse labels, reserved ceilings,
normalization, repeated diagrams and atomic frontier failure.

After `lake build`, run from the repository root:

```bash
python3 <older-checkout>/check_expansion_python.py
```

The deterministic harness (older checkout) compares complete records and derived exponent/index
lists to Python using ordinary kernel-checked `decide` proofs. It audits all
named expansion regressions and generated proofs for unauthorized axioms.
Failed fixtures are retained under `.lake/` for diagnosis. These are concrete
checks, not universal expansion-correctness proofs. The expansion layer retains
raw diagram branches. Polynomial evaluation is now provided separately by
`Neuna/Bracket.lean` and `Neuna/Algebra.lean`; see the repository
README for current APIs, normalization conventions, and proof scope. JSON I/O
and verification are described below.

## JSON parser investigation

The pinned Lean `v4.37.0-rc1` native `Lean.Json.parse` rejects duplicate object
keys before insertion, including nested duplicates and keys equal after JSON
escape decoding. It also rejects `NaN`, `Infinity`, `-Infinity` and trailing
input. Unknown object fields and repeated paths in arrays remain available
for explicit schema checks. Version, field sets, paths and schedules must be
validated by our eventual decoder rather than a generic parser.

There is a lexical-number discrepancy with Python: `1` and `1e0` parse to the
same Lean `JsonNumber`, as do `10` and `1.0e1`. Python distinguishes integer
tokens from floats and our decoder rejects floats in integer fields. A check
on the parsed Lean tree cannot recover that distinction. Exact Python parity
therefore needs token-aware validation before information is lost, or a parser
that preserves number tokens. Our schema has no floating-point fields, so a
JSON-aware lexical pass rejecting fraction/exponent syntax in numeric tokens
(while respecting strings and escapes) is the solution implemented below.

Reproduce the runtime probes and guards from the repository root:

```bash
/home/haus/.elan/bin/lake env lean Tests/check_json_parser.lean
```

These are parser behavior probes, not kernel proofs of parser correctness or
an exhaustive claim of Python/Lean JSON compatibility.

## Native Lean text and JSON I/O

`Neuna/Representations/GaussCodeIO.lean` exports `parseCode`, checked `printCode`,
`parseCodeState`, `stateFromJson` / `stateToJson`, and string counterparts.
Code parsing accepts `[O1+U1+]` and `[[O1+U1+]]`, but rejects bare encounters,
whitespace, non-ASCII syntax, zero/leading-zero labels and invalid crossing data.
Finite input-derived parser bounds ensure total recursion; callers do not supply
fuel. Successful parsing and printing normalize cyclic starts only. A missing
standalone ceiling defaults to the maximum present label (zero for unlinks).
JSON state objects always require an explicit ceiling.

`Neuna/Bracket/SmoothingExpansionIO.lean` exports `expansionFromJson`,
`expansionToJson`, their string counterparts, and `loadExpansionJson` /
`saveExpansionJson`. Checked pure conversions return `Except String …`.
Filesystem effects occur only in the wrappers, which raise `IO` errors.

The strict external entry points are the string decoders and file loader.
`validateIntegerTokens` tracks quotes and escapes and rejects decimal/exponent
numeric tokens outside strings; `strictJson` then invokes native `Json.parse`.
Parsed-tree decoders validate types and structure but cannot recover lost
number spelling or duplicate keys collapsed by some upstream tree constructor.
Use them for internal conversions, not as a strict text-loading substitute.

The shared `validateExpansion` checks original/state validity, the schedule,
branch count, unique correctly sized paths, surviving label sets and equal
allocation ceilings. Count plus unique length-m binary paths establishes full
coverage without enumerating expected paths. The serializer also uses this
validator so omitted branch-history fields cannot silently lose inconsistent
allocation data. Checked printing rejects malformed diagrams.

Loading normalizes cyclic starts and sorts rows A first. It never computes
smoothing, repairs connectivity/signs, changes component order/orientation,
removes circles or compares polynomials. Structurally admissible incorrect
results, including a wrong empty-schedule root, remain submitted data.

The default build includes `Tests/IO.lean`: 17 kernel-checked concrete
parser/scanner theorems plus executable JSON and checked-serialization guards.
Run from the repository root after `lake build`:

```bash
python3 <older-checkout>/check_io_python.py
```

`CLI/VerifierInterop.lean` is its executable fixture bridge, not a submission verifier.
The harness compares Python/Lean input acceptance, complete normalized records,
history, exponents and indices; exercises all four producer/consumer
combinations; checks file roundtrips and failures; and audits the pure example
theorems. Native JSON library operations use runtime tests rather than universal
kernel proofs. No universal parser, serialization, filesystem or geometric
correctness claim is made.

## Native Lean verifier

`Neuna/Verifier.lean` is the public library. `SmoothingProblem` has fields
`original : DiagramState` and `schedule : List Nat`. The pure entry points are
`compareExpansions expected submitted`, `verifyExpansion problem submitted`,
and `verifyJson problem text`. `verifyFile problem path : IO VerificationResult`
is a thin read wrapper over JSON verification. Native verification never
serializes, reads files, spawns a process or calls Python.

`VerificationStatus` has mutually exclusive `accepted`, `rejected` and
`verifierError` constructors. `VerificationResult` exposes `status`, `message`,
and a list of `BranchMismatch` records (`path`, `expected`, `submitted` states).
Its `.accepted` predicate is derived from status; `.exitCode` gives 0, 1 or 2.
`toJson` emits status strings `accepted`, `rejected` or `verifier_error`, a Boolean
`accepted`, a diagnostic message and mismatch records.

Trusted-problem validation always happens first, including before JSON decoding
or filesystem access. Reference comparison likewise checks the expected object
before the submitted object. Native submissions cannot bypass `validateExpansion`.
The verifier rejects problem binding mismatches before computing its reference.
It normalizes cyclic starts and matches by typed path; it permits row permutation
but no relabeling, component permutation/reversal, changed signs, moved/removed
circles, or polynomial-only equivalence. Allocation ceilings are compared explicitly.
Mismatch diagnostics use canonical path order. `compareExpansions` checks only
agreement with its supplied reference; `verifyExpansion` computes a trusted one.
The helper `compareComputedExpansion` classifies unexpected `none` as a verifier
error and lets its failure branch be tested without changing smoothing.

Programmatic example:

```lean
import Neuna.Verifier
open GaussCode
def p : SmoothingProblem := ⟨⟨[[]], 0⟩, []⟩
def answer : SmoothingExpansion := ⟨p.original, [], [⟨[], p.original⟩]⟩
#eval (verifyExpansion p answer).accepted  -- true
```

The strict trusted problem decoder `problemFromJsonString` requires exactly:

```json
{"original":{"code":"[]","max_label_used":0},"schedule":[]}
```

It reuses strict integer-token/native JSON parsing, state loading and schedule
validation. The submitted JSON keeps the unchanged version 1 expansion envelope.
From the repository root, run `lake build` and then:

```bash
lake exe verify-expansion <problem.json> <submission.json>
```

`CLI/VerifyExpansionRun.lean` consumes the public API; `CLI/VerifyExpansion.lean` is a
small compiled launcher using the pinned Lake/Lean runner. This avoids compiling
all Mathlib dependencies to native objects. It locates the runner relative to
its build path, uses the checkout as working directory, checks the runner's
structured status against its exit code, and maps launcher failures to code 2.
The executable is not a standalone deployment artifact: the configured checkout,
Lean and Lake must be available. The CLI returns 0/1/2 for acceptance/rejection/
infrastructure or configuration error and emits one JSON result. Incorrect
submission JSON gives 1; invalid/missing trusted files and unreadable submission
files give 2. Invalid trusted input takes precedence over any submission defect.

`Tests/Verifier.lean` supplies kernel-checked concrete native proofs
and runtime JSON guards. `CLI/VerifierInterop.lean` supports the regression harness:

```bash
python3 <older-checkout>/check_verifier_python.py
```

The harness independently computes the Python reference from trusted data,
classifies submission-binding exceptions as rejection, and compares native,
JSON, file and CLI decisions. It includes structurally admissible wrong results
and an independently polynomial-checked circle relocation that must be rejected.
Python participates only in testing, never in Lean verification. General soundness,
completeness, geometric smoothing and formal JSON/filesystem proofs remain deferred.
