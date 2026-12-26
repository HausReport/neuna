# Repository guidance

Read this file before making changes and revisit it when the task scope changes.

## Use Lean 4 conventions/best practices unless instructed otherwise
* UpperCamelCase for types, structures, classes, namespaces, and modules.
* lowerCamelCase for functions, definitions, and local variables.
* snake_case for theorem and lemma names, describing the statement rather than naming it arbitrarily.
* Type top-level f:wqunction signatures always.  Type structure fields and ambiguous literals.
* Don't type local variables with obbious types or match arms where patterns imply types.
* Termination: avoid partial unless absolutely necessary.
* Use structures and classes wisely.  Structures for grouping data, classes for defining behavior such as standard equality tests.

## Environment and validation

- `lean-toolchain` and `lakefile.toml` pin Lean and Mathlib to v4.37.0-rc1. Preserve those pins unless an upgrade is requested.
- The default `lake build` checks the Neuna library, Examples, the verify-expansion launcher and the `fred-demo` launcher, excluding Tests. Run `lake test` separately to build the Tests library and check its proofs and elaboration-time `#guard` checks. Validate both commands when core changes affect the regression suite.
- The project is now under git control, on github.
- The link-trace regression file is generated as one 1256-line module with 774 `by decide`
  kernel checks, and it dominates `lake test`: ~0.5 s per check, serially inside a file. It is
  split one module per knot under `Tests/LinkTrace/`, with `Tests/LinkTrace.lean` as the umbrella,
  so lake builds the parts on separate cores. When regenerating it, keep the split.
- A module that supplies a value other modules must *reduce* (a `TraceSource`, say) needs both
  `public import` (visibility) and `import all` (body exposure). Under the module system a
  `public import` alone leaves the definition visible but irreducible, and `decide` then fails
  with "reduction got stuck at ..." naming a definition that plainly computes.
- The trefoil and Hopf link-trace checks are commented out at the user's request pending a cheaper
  harness; the module bodies are preserved verbatim inside a block comment, so deleting the
  `/- Disabled ...` header re-enables them.

## Commits and authorship

- Author and commit as `T.J. Willis` with no email address (`T.J. Willis <>`). Set both `GIT_AUTHOR_*` and `GIT_COMMITTER_*`; do not fall back to a tool's default identity and do not add a personal address.
- Keep a `Co-authored-by` trailer naming the agent when an agent wrote the change; the author and committer names stay as above.

## Git workflow: `main`, and only `main`

GitHub is storage for one branch. There are no feature branches, no pull requests and no merges; work is committed onto `main` and found there. Branches are how work goes missing: a commit on a branch that nobody merges exists on one disk and one server ref, and nothing points at it later.

- The whole workflow, every time:

  ```
  git add -A
  git commit -m "..."
  git push origin HEAD:main
  ```

  `git add -A` is not optional. Without it, deletions stay behind and a moved file is recorded as a copy of itself.

- Never create a branch for a change. If one exists anyway, put its work on `main` first and then delete it: confirm `git merge-base --is-ancestor <branch> main` succeeds (or that its commits are ported), then `git branch -d <branch>` and `git push origin --delete <branch>`. Never delete a branch that holds commits `main` does not have.
- Never force-push, never rewrite `main`, never `--amend` a commit that has been pushed. `main` moves forward by fast-forward only; if a push is rejected, stop and report rather than overriding.
- Before pushing, `git status -sb` should read exactly `## main...origin/main`, and `lake build` should be green if Lean changed.
- `publish-book-pages` is not a working branch: GitHub Pages serves the book from it. Do not delete it, rename it or repoint it.
- Push early. An unpushed commit exists on one disk only.

## Layout and namespaces

- The trace layer lives under `Neuna/Representations/Trace/`. `Core.lean` holds the smoothing payload and everything provable from a choice alone — the pairing, completeness, smoothing and the collision joints and counts — parameterised by `incoming : Dart n → Bool` rather than by a source. `Link.lean` and `Tangle.lean` supply their sources and delegate, so a new trace lemma belongs in the core unless it mentions a source; `LinkComponents.lean` counts components and `CodeIO.lean` is the code syntax. Both layers name the total interior pairing `localPairing`; the tangle-only partial one is `dartPairing`.
- `Neuna/` owns the library. Topic modules use nested namespaces under `Neuna`: `GraphTheory`, `Representations`, `Bracket`, `Metrics`, `Algebra`, `CombinatorialMaps`, `KnotUniverses`, and `Topology`; diagnostics live under `Neuna`. The named-knot catalog remains under `Neuna.Knots`.
- Chapter-II map primitives and theory live under `Neuna/CombinatorialMaps/` in `Neuna.CombinatorialMaps`. Its umbrella is `Neuna.CombinatorialMaps`; map-specific traversal and homology support are nested beneath that directory.
- Chapter-III universe construction, enumeration, soundness/completeness, and bicycle universes live under `Neuna/KnotUniverses/` in `Neuna.KnotUniverses`. Its umbrella is `Neuna.KnotUniverses`.
- The former `QuadDart/` sources have been relocated into canonical Neuna topology, representation, diagnostics, and combinatorial-map modules, with examples under `Examples/`. Do not restore the retired library root or legacy import facades.
- `Neuna.lean` is the library import root and re-exports the canonical topic umbrellas, including combinatorial maps, knot universes, and topology. Keep examples out of its imports.
- `Examples/` contains the existing worked examples and their accompanying checks, with `Examples.<file>` namespaces and `open Neuna`. `Examples.lean` imports these files. Place standalone regression tests in `Tests/`.
- `Tests/check_json_parser.lean` probes the pinned JSON parser; `Tests/GaussCode.lean` and `Tests/LabelHistory.lean` contain extracted regression tests. `Tests.lean` imports these suites.
- `CLI/VerifyExpansion.lean` is the compiled launcher, which runs `CLI/VerifyExpansionRun.lean` through `lake env lean --run` from this checkout.
- `CLI/FREDDemo.lean` (`fred-demo`, a default target) and `CLI/LoadDiagram.lean` are thin clients: they name a catalog entry, print strings the library returned, and choose an exit code. Tree rendering lives in `Neuna/FRED/Visitors/Print.lean` (`reportLink`, `reportTangle`, `reportLinkCodes`, `reportTangleCodes`), catalog access in `Neuna/IO/DiagramCatalog.lean` (`loadLink`/`loadTangle` by name; `loadLinkEntry`/`loadTangleEntry` when the file must be named). Do not re-create dump/describe helpers in a CLI, and do not name a catalog path, section or field in one.
- `CLI/VerifierInterop.lean` and `IOInterop.lean` are fixture bridges with separate `main` functions; check them separately with `lake env lean`.
- `Sample.lean` is an older standalone scratch example, outside the default targets.

## Scope and documentation

- Preserve the distinction between concrete regression checks and general mathematical correctness proofs. Do not add `sorry` or new axioms to make a build pass.
- `docs/` contains the mathematical write-up and historical implementation notes. Many paths still refer to the prior `formal` / `Formal` layout and external Python harnesses that are not present here; verify paths before using those commands.
- All Lean sources use the module system. The default build is warning-free and `warningAsError = true` enforces this for project targets.
- Library import roots re-export APIs with `public import`. Computational library definitions use `@[expose] public section` so downstream proofs can reduce them. Helpers needed by exposed definitions live in `Neuna.Internal`; they are implementation details despite their required public visibility.
- `meta import` is needed when imported code executes in runtime guards or via `lean --run`. Preserve it in the CLI runner and fixture bridges; ordinary compilation alone does not verify interpreter execution.
- Concrete regression files use targeted `import all` for dependency bodies hidden by the module system (Except equality, string conversion and list sorting). Keep these imports in tests/examples, rather than exporting dependency internals from the library.
- Keep concrete proofs kernel-checked (`decide` / `decide +kernel`); do not replace them with native evaluation. `#guard` remains appropriate for JSON runtime checks.
- Neuna uses the MIT license in `LICENSE`, copyright 2026 T.J. Willis. Preserve Lean-style copyright/author headers. The header linter is enabled with the project-specific MIT license line. The `#`-command rule remains disabled locally for intentional runtime checks.
- Scoped heartbeat/recursion limits in verifier examples support full eight-branch concrete reduction. Explain changes to these limits in place.
- After module/import changes, validate `lake build`, standalone fixture checks and CLI accepted/rejected/error paths from outside the checkout with relative arguments. A small consumer importing only `Neuna` also checks public API visibility.

## API documentation

- Documentation generation is opt-in. Do not refresh generated HTML after ordinary source changes or every successful build. Run it when the user requests a refresh, or when a task specifically requires validating changes to the documentation-generation workflow. Keep source docstrings current independently of HTML generation.

- `docbuild/` is a nested Lake project, separate from the mathematical write-up in `docs/`.
- Build the HTML API site in WSL with `./docbuild/build.sh` from the repository root. The underlying target is `Neuna:docs`, not plain `lake build` inside `docbuild`.
- Its package dependency is named `neuna` (the package); its documentation target is `Neuna` (the library).
- Keep doc-gen4 and the nested toolchain pinned to the parent Lean version. The nested manifest pins generator dependencies; downloaded packages are shared with the parent via `../.lake/packages`.
- The wrapper defaults `DOCGEN_SRC=file` because this checkout has no Git remote. Do not create a Git repository or invent a remote just to satisfy doc-gen4.
- Generated HTML is under `docbuild/.lake/build/doc/`. Serve it over HTTP for working search/navigation; see `docbuild/README.md`.
- Use `MATHLIB_NO_CACHE_ON_UPDATE=1` for nested dependency updates. The initial documentation build includes imported dependencies and can be substantially larger than the normal build.
- Keep `Neuna/Representations/GaussCode.lean` imports narrow (`Mathlib.Data.List.Count` and `Mathlib.Data.List.Rotate`); `Neuna/Verifier.lean` imports `Mathlib.Data.List.Sort` for its comparison routine. Importing all of `Mathlib` unnecessarily expands the documentation dependency graph.

## Documentation standards

- Every explicit declaration in `Neuna/`, including theorems and internal computational helpers, has a docstring. Document structure fields and inductive constructors as well. `linter.missingDocs` is enabled in the library modules.
- Module docs explain mathematical semantics, representation conventions, invariants, validation boundaries, and failure behavior. Keep them aligned with actual code, rather than historical Python harnesses.
- For mathematical theorems, explain what the result establishes, its role and hypotheses, and what it does not establish. Do not merely translate its formal statement. In particular, distinguish structural preservation from geometric equivalence, and finite regressions from general cyclic invariance or correctness theorems.
- Keep dependency source/license headers intact; the project MIT notice does not replace dependency licenses.

## Named knots and regression placement

- `Neuna/Representations/GaussCode.lean` owns the general representation, validation, transformations, and universal preservation theorems in `Neuna.Representations`. Keep named knot/link codes out of it.
- `Neuna/Knots/{Unknot,Unlink,Hopf,Trefoil}.lean` own the named codes and their reusable validity/count results. Concrete normalization regressions live in `Tests/Knots.lean` (`Tests.Knots`), not the catalog. `Neuna/Knots.lean` re-exports the catalog, and the `Neuna` import root exposes it. Existing names such as `Neuna.unknot` stay unchanged.
- General move, smoothing, allocation-history, and verifier modules must not depend on the knot catalog. Import individual catalog modules explicitly in consumers that need them.
- Concrete Gauss-code and allocation-history regression tests live in `Tests/GaussCode.lean` and `Tests/LabelHistory.lean`, in the `Tests.GaussCode` and `Tests.LabelHistory` namespaces. The user explicitly prefers regression tests in `Tests/`; keep future extracted tests there. Existing worked examples and their accompanying checks remain in `Examples/`. Keep `Neuna.lean` free of regression-library imports.

## Laurent, bracket, writhe, and Jones calculations

- `Neuna/Algebra/LaurentPolynomial/Basic.lean` implements `SparseLaurent` as a sorted sparse list with proof-enforced descending exponents and nonzero coefficients. Use `ofTerms` to combine duplicates/cancellations. Algebra-specific raw helpers live in `Neuna.Algebra.LaurentInternal`. `Neuna/Algebra/LaurentPolynomial/Mathlib.lean` owns the noncomputable interpretation and bridge proofs; `Neuna/Algebra/LaurentPolynomial.lean` re-exports both for compatibility.
- Runtime arithmetic is computable; the Mathlib `toMathlib` interpretation and bridge proofs are specification-only. Do not use noncomputable Mathlib arithmetic in the runtime calculator.
- `Neuna/Metrics/Writhe.lean` counts signs once per overpass, not twice per encounter pair; `writhe?` rejects malformed input. `writhe` itself is a raw total sum.
- `Neuna/Metrics/KauffmanBracket.lean` uses delta = -A^2 - A^(-2), unknot = 1, and a terminal state with c >= 1 circles contributes A^(a-b) delta^(c-1). Do not use natural-number truncation to accept an empty state or count unresolved components as circles. Reject partial expansions.
- `kauffmanBracket?` computes its reference; `bracketOfExpansion?` only evaluates supplied structurally admissible terminal data and does not verify smoothing history. Polynomial equality must not replace expansion verification.
- `Neuna/Metrics/JonesPolynomial.lean` normalizes by (-A^3)^(-writhe), then substitutes t=A^(-4). Store integer exponents of q=sqrt(t)=A^(-2) in `JonesPolynomial.inSqrtT`; this permits half-integral powers of t for links. Exact conversion rejects odd A exponents.
- The general proofs cover arithmetic interpretation, successful terminal state-sum evaluation, cyclic writhe preservation, and exact Jones conversion. They do not prove geometric invariance, general smoothing correctness, or schedule independence.
- Polynomial regression suites are in `Tests/LaurentPolynomial.lean` and `Tests/Polynomials.lean`, including kernel-checked known values, complete schedule permutations, malformed/partial inputs, and runtime formatting guards. Keep generated API docs opt-in as above.

## Dependency-layer boundaries

- `Neuna/Bracket/SmoothingExpansionValidation.lean` owns pure `validateExpansion`. It imports the expansion model, not JSON/file modules. `SmoothingExpansionIO` re-exports it and supplies codecs/file wrappers. Bracket evaluation imports the pure validator directly.
- Runtime-only Laurent consumers should import `Neuna.Algebra.LaurentPolynomial.Basic`; semantic/proof consumers use `.Mathlib`. Keep Mathlib's Laurent ring and ring tactic out of `.Basic`. The complete umbrella and the main `Neuna` root expose the algebra APIs in `Neuna.Algebra`.
- I/O and verifier regression suites are `Tests/IO.lean` and `Tests/Verifier.lean`, under `Tests.IO` and `Tests.Verifier`. Their old `Examples.IOExamples` / `Examples.VerifierExamples` modules were removed. Do not add aliases that reintroduce test dependencies into the example/library roots.
- The reusable linked-trefoil fixture remains in `Examples.SmoothingExpansionExamples`; tests may import this worked example, but examples must not depend on the test library.

## Pedagogical solutions

- `Neuna/Solution.lean` owns generic expression/reason rows and two-column Markdown rendering, independently of knot theory. These records are presentation data, not proof certificates.
- `Neuna/Bracket/BracketExpression.lean` owns the small symbolic AST and formatting/algebra operations; `Neuna/Bracket/BracketSolution.lean` generates bracket solutions. No text parser is needed.
- Bracket-rule rows rewrite one selected bracket in left-to-right depth-first order. Keep fresh children for later rows and preserve grouping until the explicit algebra stages. Record rule/location metadata independently of English rendering.
- Worked usage lives in `Examples/BracketSolutions.lean`; runtime regression checks, including intermediate value preservation, live in `Tests/BracketSolution.lean`. The checked-in positive-curl Markdown is a demonstration artifact; it does not require regenerating API HTML.

## Tangle vocabulary and the Python sibling project

- Smoothings are `A` and `B` and nothing else. `A` pairs the two upper ports and the two lower ports; `B` pairs upper to lower. The book's old `H`/`V` letters were **crosswise** with these (`H` = `A`, `V` = `B`); they are retired, and "horizontal"/"vertical" survive only as glosses for a downward picture.
- Channel markers are not smoothings. A black/white channel resolves to `A` or `B` according to the crossing's checkerboard colour, so the same marker means different smoothings at different crossings. Markers are written `k`/`w` (lower case) so they cannot be read as `A`/`B`.
- Source circles are **free circles**: `freeCircles`, `FreeCircleDecoration`. "Original circles" was the old name.
- `incoming` is vertex-relative everywhere, so at a boundary pseudo-vertex the strand points out of the disk. `strandEntersDisk` is the disk-relative reading; the two differ by negation only. Do not store the disk-relative bit in the field.
- Boundary conventions: `k = 2m`; `a` at 9 o'clock, labels clockwise, `theta_i = 180 - (i-1)*360/k`; `Fin (2m)` index order is counterclockwise, so `index 0..5 = a, f, e, d, c, b`. Comparisons must use that bridge, never assume the orders agree.
- Port zero is still unresolved: Lean fixes it at N, the Python derives it from incident tangents. Do not "fix" either side until a worked example pins the correspondence.
- `docs/tangles.md` holds the settled decisions for the trace code; `docs/gauss-code.md` holds the signed Gauss convention.
- The Python sibling project lives at `/mnt/c/Users/Haus/PycharmProjects/PythonProject/knots` (Windows mount, **no git**). Its `Tangle`/`TangleTrace`/`SmoothingTree` already implement the trace object and export `observations` (`boundaryPairing`, `collisions`, `collisionCount`, `collisionMultiset`, `strandCount`, `graphCount`, `traversalCycles`, `closedCount`, `localPairing`) plus `tangle-previews/*-tree.json` fixtures. Tests run with `python3 -m unittest` (needs numpy, networkx, matplotlib). Back up before editing, since there is no history.

- **Channel markers need a reference face.** The black smoothing is the one that *joins the two black faces*; white joins the two white faces. Since the checkerboard colouring is only defined up to a global swap, `k`/`w` are meaningless until an example names a black face: `R3aHigh` takes `a,1,b,a` as black, which makes `blackPairs = (B, A, B)` and the black smoothing at crossing 1 `adjacentB`. The code samples the quadrant between local ports 0 and 1, so the marker also depends on port zero modulo 2.
- **Black hole / white hole are the book's incoming / outgoing collisions.** Both darts point toward the joint (`BlackHole`, `o_-`); both point away (`WhiteHole`, `o_+`). The `incoming` field of the collision record already separates them, and every collision is exactly one of the two. Other kinds are expected.
- A crossing the trace has not smoothed cannot host a collision (`not_collision_at_unsmoothed`); only smoothed crossings can.
- **The Seifert state is the collision-free state**: at each crossing choose the smoothing that avoids pairing ports 0 and 1 when their arrows agree. `R3aHigh`'s is all white, `R3aLow`'s all black. Its closed components are *edge circles*; *free circles* have no darts and come from the source. `R3aLow`'s Seifert leaf is `a-f`, `b-c`, `d-e` plus one six-dart edge circle.
- `R3aLow` is the same three-strand shape as `R3aHigh` with the crossing labels permuted: `d → 2 → 3 → a`, `b → 1 → 2 → e`, `f → 3 → 1 → c`, signs `+ + -`.
- **Holes come in pairs**: a smoothed crossing has no holes or exactly one black and one white, two ports apart (`white_hole_add_two`, `black_hole_iff_white_hole`). A lone hole at a crossing is impossible.
- **The R3aHigh and R3aLow trees correspond only up to relabelling the boundary**: `High(x1,x2,x3)` matches `Low(x1,x2,¬x3)` after shifting every boundary label one step counterclockwise (`a→f→e→d→c→b→a`), at all 27 nodes. With the labels pinned there is no correspondence at all (1/27 nodes agree, no crossing permutation works), so this is a relabelling statement, not a disk symmetry. Both collision-count distributions are `{0,2,2,2,4,4,4,6}`; each tree has six decoration-preserving symmetries.
- **Over/under survives smoothing**: `over` is on the source so every tree node has it, and every joint pairs an over end with an under end (`joint_flips_over`). The Kauffman bracket is the state sum over this tree (A per A-smoothing, A⁻¹ per B, d per loop), so carrying crossing type down the tree is the standard construction, not a new idea.

## State of play (2026-12-23)

- Book: new section `chapters/requirements-for-link-invariants/recursive-tree-functionals.tex` (VI.2), "Recursive Tree Functionals". Book builds 319 pages, no undefined refs.
- Proved there: order invariance ⟺ interchange identity on κ (Prop VI.2.1), and position independence of a node's value is a corollary, not an axiom.
- Domain fixed: `F` acts on smoothing trees labelled A/B, not on channel (k/w) trees. On the channel domain the global colour exchange swaps children at every node, so κ would be forced to commute.
- Recorded as open: three counts (crossing count of the diagram / crossing number of the link / linking number), and two conjectures — the crossing count is not seen, the writhe is not seen.
- Next step: what the R1 requirement demands of κ at a curl. Nothing beyond it has been started.

## State of play (2026-12-24)

- Book §VI.2 `orientation-of-an-isolated-circle.tex`: Reidemeister equivalence named; figure-eight zig-zag proves CW and CCW circles are R1-equivalent (two moves, one adding and one removing, on the two different lobes); rotation number separates them so R1 is indispensable; corollary that no invariant sees an unknotted component's orientation. Book 320 pages.
- Lean: `addR1?` (+ `addR1Positive?`/`addR1Negative?` for Ω1a/Ω1b) in `Neuna/Representations/ReidemeisterOne.lean`, with `nextLabel`, `curl`, `curl_contract`, `addR1_success_iff`, `addR1_none_iff`, plus round-trip examples. NOT proved: `WellFormed` preservation (needs a lemma relating `encounters (D.set ci x)` to `encounters D ++ x`).
- Open model question: the book never marks an outer face, so the model is sphere-like, in which case the CW/CCW lemma needs no R1 at all. Settle before treating R1 as an independent postulate.
- `FreeCircleDecoration.forward : Option Bool` has zero readers and zero writers; keep it optional.

## Plane model: directed crossing-free circles (2026-12-24)

Decision: move to the plane.  `[+]` = counterclockwise circle, `[-]` = clockwise, `[]` = unrecorded.

- `CircleDir` (ccw|cw) and `freeCircleCount` in `Neuna/Representations/GaussCode.lean`.
- `DirectedDiagram` = `{diagram : Diagram, dirs : List (Option CircleDir)}` — a wrapper, NOT a change to
  `Component`, following the `DiagramState`/`TraceSource` house style.  `Consistent`, `Directed`, `forget`,
  `forget_ignores_circle_dir` (rfl), `circle_dir_distinguishes`.
- `parseDirectedCode` / `printDirectedCode` in `GaussCodeIO.lean`.  The old `parseCode` still REJECTS `[+]`
  rather than silently dropping the marker.  Tests in `Tests/DirectedCircles.lean`.
- Tangle side: `FreeCircleDecoration.IsDirected` in `Trace/Link.lean` (storage already existed).
- Correction recorded in the book: R1 stays independent in BOTH models via writhe; the sphere only removes the
  rotation-number argument, since rho is defined only mod 2 there.  Kinked vs plain unknot is the sphere-safe witness.

## The port bridge (2026-12-25)

The code surfaces name ports `n0 n1 s0 s1`; the model's ports at a crossing are `ZMod 4` under
the rotation `p ↦ p + 1`.  The two orders are **not** the same and must never be assumed to be:
`PortName.rank` is the *printing* order (`n0 n1 s0 s1`), while the model's is the *cyclic* order
read clockwise (`n0 n1 s1 s0`), so the two lower names swap.  `Neuna/Representations/PortBridge.lean`
defines the bridge `PortName.toZMod4` (`n0↦0, n1↦1, s0↦3, s1↦2`) and proves against the model's
own functions that a joint is `adjacentA` or `adjacentB` and a passage is `opposite`.  Using the
printing order as the cyclic label instead would make `adjacentB` pair `n0` with `s1` — a diagonal,
i.e. exactly what a code calls a passage — and would turn the joints a code writes (`n0s0`, `n1s1`)
into the model's opposite pairs.

## Code surfaces and the shared lexical layer (2026-12-25)

`DecoratedTrace` is now `LinkTrace` (file `Neuna/Representations/Trace/Link.lean`): the link-layer
sibling of `TangleTrace`, both a single `choice` field over a source.  `root_traversal` is the
justification for the name: `root` is the link itself.

There are three code surfaces, not four.  `Trace/CodeIO`'s own header calls it "Tangle-trace code",
so a separate tangle-trace code would be a duplicate; the genuinely missing one is a *closed*
(link-trace) code, which needs no new syntax.

`Neuna/Representations/CodeCore.lean` holds the lexemes the three code modules had each written
identically: `digit`, `readDigits`, `charsLt`, `stringLt`.  Two traps there:

- In a `module` file with **no imports**, `ℕ` is not in scope (it is not in `Init`), and Lean
  silently auto-binds it as an anonymous implicit, producing nonsense errors like
  `failed to synthesize HMul ℕ Nat (?m acc c cs)`.  CodeCore writes `Nat` for this reason.
- Declarations in a `module` are invisible to importers unless they sit in a `public section`;
  `@[expose] public section` is needed when importers interpret or unfold them (`#guard` on a
  printer, `rfl` on an ordering).

`Neuna/Representations/CodeWord.lean` is the envelope: `CodeWord α` is `arc` (two `End`s, i.e. the
boundary pseudo-vertices) or `closed` (a `Marker`), and `Code α := List (CodeWord α)`.  So
`TangleStrand := CodeWord Encounter` and `TangleCode := Code Encounter`; the constructor is `.arc`,
not `.open`.  The link side keeps `Component := List Encounter` for now, embedded by
`Component.toWord`/`Diagram.toCode`, with `Diagram.toCode_words` as the statement that a link code
is a tangle code with no arcs and no markers.  Both codes now share it: `TraceWord := CodeWord Joint`, `TraceCode := Code Joint`.  The trace
code is bracketed and comma-separated like the tangle code, and a closed trace word is bare
(`[]`); the one difference the notation forces is that a trace word's tokens are
space-separated, because a boundary label takes a digit suffix (`a` next to `1:n0s0` would read
as `a1`).  The line-oriented spelling with `(circle)` and ` - ` is gone: `r3_trace_codes.py` and
the sixteen goldens were regenerated with it.

Renaming a type is not a local edit: `git ls-files` first (module rename = every `public import`),
and `book/*.tex` `\leanref` targets go stale.  `book/` may have uncommitted work: check
`git status` before touching it, and never stage it as part of a Lean commit.
