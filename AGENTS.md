# Repository guidance

Neuna is a Lean 4 library (Mathlib, pinned) for combinatorial knot theory. This file holds
rules that apply to every change. Facts about the mathematics, conventions and project status
live in `docs/`, in module docstrings and in `docbuild/README.md`; read those when you touch
the area, and put new facts there, not here.

## Reuse before writing

The goal is a smaller, more general code base. A change that adds a second way to do
something is a defect.

1. **Search first.** Before adding any definition, lemma or helper, `grep` for it by name and by
   shape (the types, the key identity). If it exists, use it. If something close exists,
   generalize it.
2. **One concept, one definition.** If two definitions differ only by a parameter, make it one
   definition with that parameter. Example: `Trace/Core.lean` is parameterised by
   `incoming : Dart n → Bool`; `Link.lean` and `Tangle.lean` supply sources and delegate. A new
   lemma goes in the most general layer that can state it, and in a source-specific file only
   if it mentions the source.
3. **Polymorphism over copies.** Use structures, classes, instances and dependent arguments
   instead of one copy per case (link/tangle, trace/state). Shared syntax pieces belong in
   `Representations/CodeCore.lean` and `CodeWord.lean`; extend those rather than writing a
   parallel parser or printer. Rendering belongs in `FRED/Visitors/Print.lean`.
4. **Replace, don't accumulate.** When new code supersedes old code, delete the old code and
   update its callers in the same commit. No aliases, compatibility facades or retired roots
   (do not restore `QuadDart/`).
5. **Prove once.** State the general theorem and derive instances from it. Per-instance
   `decide` checks are regressions and belong in `Tests/`; they do not replace a general lemma.
6. **Thin clients.** `CLI/` files name an entry, call the library and print what it returns.
   No logic, no `dump`/`describe` helpers, no catalog paths or field names.
7. **Say what you changed in lines.** Commit messages state the net line change. A commit that
   adds a parallel mechanism needs a stated reason.

## Lean conventions

- UpperCamelCase for types, structures, classes, namespaces and modules; lowerCamelCase for
  functions, definitions and local variables; snake_case for theorem and lemma names, describing
  the statement.
- Always give top-level signatures a type. Type structure fields and ambiguous literals. Omit
  types on obvious locals and on match arms whose patterns imply them.
- No `partial` unless unavoidable. Structures group data; classes define behavior such as
  equality.
- Every explicit declaration in `Neuna/` (theorems, helpers, structure fields, constructors) has
  a docstring (`linter.missingDocs` is on). For theorems, say what the result establishes, its
  role and hypotheses, and what it does not establish; do not paraphrase the formal statement.
  Keep structural preservation, geometric equivalence and finite regressions distinct.
- Preserve the Lean-style MIT copyright/author header. Keep dependency license headers intact.

## Module system traps

- A module whose values another module must *reduce* (a `TraceSource`, say) needs `public import`
  for visibility and `import all` for the body. Otherwise `decide` fails with "reduction got
  stuck" on a definition that plainly computes.
- Declarations are invisible to importers unless they are in a `public section`. Use
  `@[expose] public section` when importers unfold them. Helpers that exposed definitions need
  go in `Neuna.Internal`.
- Code that runs under `lean --run` or in runtime guards needs `meta import`.
- In a `module` file with no imports, write `Nat`, not `ℕ`; Lean silently auto-binds `ℕ`.
- Tests and examples use targeted `import all`. Do not export library internals to avoid it.
- The `Tests` and `Examples` libraries disable `linter.hashCommand` in `lakefile.toml`, because
  their `#guard` and runtime `#eval` checks are the point. Do not re-add per-file `set_option`s, and
  do not add the option to the `Neuna` library: intentional `#`-commands there are rare enough to
  justify the notice.

## Validate

- `lake build` (library, Examples, launchers, excluding Tests) must be warning-free;
  `warningAsError` is on. `lake test` builds and checks `Tests/`. Run both when core changes.
- No `sorry`, no new axioms. Concrete proofs stay kernel-checked (`decide`, `decide +kernel`),
  never native evaluation. `#guard` is for JSON runtime checks.
- After import or module changes, also check the CLI accepted, rejected and error paths from
  outside the checkout, and that a small consumer importing only `Neuna` still sees the API.
- Keep `lean-toolchain` and `lakefile.toml` pinned to v4.37.0-rc1 unless asked to upgrade.
- Split large generated test modules one per case (as `Tests/LinkTrace/`), so lake builds them
  in parallel.

## Git: `main` only

- The workflow, every time: `git add -A`, `git commit`, `git push origin HEAD:main`.
  `git add -A` is required, or deletions and moves are mishandled.
- Never create a branch, force-push, rewrite `main` or `--amend` a pushed commit. If a push is
  rejected, stop and report. `git status -sb` must read `## main...origin/main` before pushing.
- Do not touch the `publish-book-pages` branch; GitHub Pages serves the book from it.
- Author and commit as `T.J. Willis <>`, with both `GIT_AUTHOR_*` and `GIT_COMMITTER_*` set and no
  email. Add a `Co-authored-by` trailer naming the agent when an agent wrote the change.
- `book/` may hold uncommitted work. Check `git status` before touching it and never stage it
  with a Lean commit. Renaming a type or module also updates `public import`s (use
  `git ls-files` first) and the `\leanref` targets in `book/*.tex`.

## Layout

- `Neuna/` is the library, with topic namespaces: `GraphTheory`, `Representations`,
  `CombinatorialMaps`, `KnotUniverses`, `Topology`, `Bracket`, `Metrics`, `Algebra`, `Knots`.
  `Neuna.lean` re-exports the topic umbrellas and never imports `Examples` or `Tests`.
- Named knot and link codes live only in `Neuna/Knots/`. General move, smoothing, history and
  verifier modules must not import the catalog.
- `Examples/` holds worked examples; `Tests/` holds regression tests. Examples must not depend
  on Tests. Do not add aliases that let test dependencies leak into the library or examples.
- Pure validators (`SmoothingExpansionValidation`) stay free of I/O. Runtime Laurent code
  imports `Algebra.LaurentPolynomial.Basic`; proof and semantic code imports `.Mathlib`.
- `docs/` is the mathematical write-up and settled conventions (`docs/gauss-code.md`,
  `docs/tangles.md`). Verify its paths before using them; some predate the current layout.

## Invariants that have caused bugs

- Smoothings are `A` and `B` only. Channel markers `k`/`w` are not smoothings and depend on a
  named reference face (see `docs/tangles.md`).
- A/B use fixed cyclic ports, independently of over/under data: A swaps 3/0 and 1/2
  (`adjacentB`); B swaps 3/2 and 0/1 (`adjacentA`). Use `TraceSmoothing.a`/`b` from
  `Trace/Core.lean` for branch names in trees, printers and examples. Geometric constructor
  suffixes are not the A/B labels. Leave the legacy Gauss-code smoothing implementation alone.
- Printing order of port names is not their cyclic order. Always convert through
  `PortBridge.toZMod4`.
- `incoming` is vertex-relative, so at a boundary pseudo-vertex a strand points out of the
  disk. Do not store the disk-relative bit in that field.
- Do not use noncomputable Mathlib arithmetic in the runtime Laurent calculator.
- Kauffman bracket conventions are fixed in `Neuna/Metrics/KauffmanBracket.lean`; do not accept
  empty or partial expansions by truncation.

## API docs

Generated HTML is opt-in: build it only when asked, or when changing the doc workflow
(`./docbuild/build.sh`; see `docbuild/README.md`). Keep source docstrings current regardless.
