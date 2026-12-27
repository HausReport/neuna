# Neuna — project memory

Index of durable facts. Working detail lives in the daily logs (`YYYY-MM-DD.md`).

## Environment
- Lean core in this toolchain keeps `String` opaque (no `String.data`), but
  `String.toList`, `String.toList_append`, `String.ext`, `String.empty_append`,
  `String.append_empty`, `String.append_assoc` and `String.length_append` work
  with **no imports**. Literal lengths such as `"A".length = 1` need `decide`;
  `(p ++ "A").length = p.length + 1` needs `rw [String.length_append]; congr 1`.
- Core has `List.nodup_append`, `List.Pairwise.map`, `List.append_inj`,
  `List.append_cancel_left/right`, `List.foldl_append`, `List.map_map`,
  `List.map_append`, `List.mem_map`; **not** `List.Nodup.map`,
  `List.nodup_singleton`, `pow_succ` (use `Nat.pow_succ`).
- A `let rec` inside a `def` becomes a real constant named after the binder
  (e.g. `Neuna.FRED.go`) and *can* be proved about — it is just not API. Lift it
  when a theorem must name the recursion.

## Project conventions worth remembering
- Theorem/lemma names are snake_case; defs lowerCamelCase.
- A node holds the object of interest; it is not the object. Don't strip
  materialised payload fields as "redundant" without asking.
- Keep structural (shape) theorems separate from domain-validity theorems; the
  user wants the cheap structural infrastructure accumulated in Lean.

## Bridges
- Code → trace: `TraceSource.ofDiagram (D : Diagram) : Option (Σ n, TraceSource n)` in
  `Neuna/Representations/Trace/OfCode.lean`, composing `GaussDart.fromGaussCode` with
  `TraceSource.ofOrientedDiagram`; success ⟺ `WellFormed D`. Imported trees match the Python
  trefoil fixture only up to the **global A/B swap** — compare accordingly.

## Over/under convention
- No structure stores an over bit any more (removed 607362d link side, 8d933ce tangle side).
  The link side puts the overpass on ports 0/2 at import, so `isOver d = d.2 == 0 || d.2 == 2`.
  On the tangle side a rotation fixes only the cyclic port order, so the assignment is real
  data; it is passed explicitly as `overChoice` to `signOf`, `IsOverDart`, `toCode`,
  the tangle `visitEncounter` and `printTangleCodes`. `Tangle` = arrowed source + `diskPlanar`.
- `over` is a reserved token: `def over` and `(T : X) (over : Fin n → Bool)` are syntax errors
  ("unexpected token 'over'"), though a lone first binder `(over : Nat)` parses. Use
  `overChoice`, or `«over»` for structure fields.

## Nothing stores a certificate or dispatches by type
- `Tangle` has no `diskPlanar` field (7bf6d35): no theorem needs a stored certificate, so
  `TangleMap.IsDiskPlanar` is a decidable predicate and the two face-count theorems take it as a
  hypothesis. `Tangle.ofTraceSource` / `ofOrientedDiagram` are total, so a parser can build a
  `Tangle` — and `Tangle n m` is now exactly the arrowed source, which is why no separate
  `Source n m` type is needed.
- `HasLinkingNumber` is gone (same commit): the linking number is `linkLinkingNumber` on a
  `LinkTrace`, and `Neuna.FRED.Visitors.foo` takes a `τ → ℤ` argument. The class existed only to
  make one demo function typecheck over four types, and its `LinkDiagram` instance was a reason
  for the sigma-with-nonemptiness-witness `GaussDart.LinkDiagram` to exist.
- The five counting classes (`StrandCount`, `CollisionCount`, `Positive/Negative/CollidedFreeCircles`)
  are gone too (46e3528). `Neuna.FRED.Obs` holds all six counts — strands, graphs, collisions and the
  free-circle partition — because `Smoothable.statistics` already stored three of them per node;
  `bar : Obs → List ℤ` is now a pure projection and `foo [Smoothable τ τ Obs] (ln : τ → ℤ)` has one
  constraint instead of seven. The free-circle functions stay in `Trace/Counts.lean` as plain
  functions (`freeCircleSenseCount T true/false`, `freeCircleCollisionCount T`); the layer's own
  `strandComponentCount` / `collisionCount` are what `Obs` records.
- `Smoothable` (`FRED/Build.lean:111`) is now the library's **only** class. Its four fields are
  `toTrace`, `crossingCount`, `split`, `statistics`; on the knot path `toTrace` is the identity, so
  only `crossingCount` and `split` are load-bearing.
- `ℤ` is Mathlib notation (`Mathlib.Data.Int.Notation`), not core. `FRED/Build.lean` and
  `FRED/Observations.lean` import nothing, so a module over them that mentions `ℤ` must import that
  file; `Trace/Counts` used to supply it transitively by accident.

## FRED order
- `FRED d (order : List Nat := List.range (crossingCount root))`; the class is
  `split : List Nat → τ → τ × τ`. The list is a *priority* consulted per node (skip out-of-range
  and resolved indices, fall back to least-unsmoothed), so any list works and the measure still
  drops by one per split. `dif_pos`/`dif_neg` are deprecated here: use `dite_eq_left`/`dite_eq_right`.

## FRED visitors
- `Neuna.FRED.Visitors` (`Neuna/FRED/Visitors/Basic.lean`): `countNodes` (all nodes — 15 for a
  3-crossing tree), `countLeaves` (8), `countBelowRoot` (14, structural not a fold). `Tree.fold`
  visits root + internal + leaves, so a "node counter" is 15, never 14.

## A/B smoothings
- `A` sends an overport `p` to `p + 1`, an underport to `p - 1`; `B` the reverse. So `A` is
  `adjacentA` when the overpass is on ports 0/2 and `adjacentB` when it is on 1/3. Use
  `TraceSmoothing.a`/`b` with the crossing's over bit (`TraceSmoothing.a_port` is the theorem);
  never spell a geometry where a weight is meant. `TangleTrace` carries `overChoice`.
- `over` is a **parser keyword** under `Tangle.Basic`'s imports; a field or binder named `over`
  fails to parse there.
- The tangle `sense` rule is the *fixed* 0/2 crossing sum, not the assignment's sign; deliberately
  so (it is what reproduces the R1 table). See `2026-12-25.md`.

## Checkerboards
- Canonical: `CombinatorialMaps/Checkerboard.lean` — `Map4` carrier, `C2 M = Face M → ZMod 2`,
  `Map4.Checkerboard` bundle, `blackEven` (sectors at ports 0/2 black), `Map4.checkerboard?`
  (search returning `C2 M`, with `_valid` and `_none_iff`). The black smoothing is `adjacentB`
  iff `blackEven` — still prose, no region model.
- `FiniteCheckerboard.lean` = the same predicate on `RotationMap` with `Bool`, for capped tangles;
  `isCheckerboard_toRotationMap_iff` is the bridge. `Representations/Tangle/Checkerboard.lean` is
  relative (boundary) and unreferenced.
- `planning/checkerboard.md` holds the survey and the open decisions.

## Lakefile and linters
- The `Neuna` library needs `globs = ["Neuna", "Neuna.+"]`; without it only modules reached from
  the `Neuna` root are built and unreferenced ones rot silently. Lake hashes content, so `touch`
  does not trigger a rebuild.
- Five demos are `[[lean_exe]]`s in `defaultTargets` (`fred-demo`, `load-diagram`, `tangle-trees`,
  `diagnostics-demo`, `bracket-solution-demo`); a launcher outside `defaultTargets` rots silently.
- `weak.linter.mathlibStandardSet` already enables `linter.missingDocs`: never write
  `set_option linter.missingDocs true` in a file. `linter.hashCommand` is off for the `Tests` and
  `Examples` libraries via `weak.linter.hashCommand = false` (bare option names are rejected in a
  library `-D`; `weak.` is the conditional form).
- Naming a def `Code.map` is a trap: `Code` is an abbrev for a list, so `.map` on a code starts
  resolving to it. Use `Code.mapPayload` (`CodeWord.map` is fine).

## Reports
- `Neuna/FRED/Visitors/Print.lean` owns every report: `reportLink`/`reportTangle`,
  `...Codes`, `reportTangleTurns`. All take `overChoice` and `order`, so a client never builds a
  tree or formats a node.

## Codes
- Bracket rule (user ruling): outer brackets are the code, inner ones the components, ALWAYS —
  a knot is `[[O1+…]]`, never `[O1+…]`. `printCode`, `printTangleCode` and the FRED print visitor
  all follow it, and a node's code equals `printCode` of the same diagram exactly.
- Trace → code lives in `Neuna/Representations/Trace/ToCode.lean` (`LinkTrace.toTraceCode`,
  `TangleTrace.toTraceCode`); `CodeIO` only parses/prints. A **joint is a visit, not a dart**:
  mark both darts of a joint visited or every strand is reported twice. `parseTraceCode` rejects
  opposite pairs, so only complete states round-trip.

## Clients and catalogues
- A CLI names a catalogue entry and prints a string the library returned: `loadLink "3at_1"`,
  `loadTangle "omega_3a_left"`, `reportTangle`/`reportTangleCodes` (+ `reportLink`, `reportLinkCodes`).
  Library constants hold the paths (`defaultLinkCatalog`, `defaultTangleCatalog`,
  `defaultTangleGroup`); only `loadLinkEntry`/`loadTangleEntry` name a file. Never re-create
  dump/describe helpers in a client.
- The library returns `String`/`Except String _` and never prints; `main` owns stdout and exit codes.

## Collisions and marked codes
- A smoothing's joint is `●` (both darts in) or `○` (both out) or nothing; the word is the walk's
  order. `Hole`, `holeOfIncoming`, `TraceCore.senseOfWalk`, `Trace/ToMark.lean`, `CodeMark.lean`.
- Marked arcs report from the **entering** end (`strandEntersDisk`), which is what makes the R1
  strings come out; a tangle circle's sense is the **crossing-sign sum**; the link still uses signed
  visits — the two rules differ on a kink (open item, `docs/collisions.md`).
- `?` = word not recorded (`Circle.collided []`), `?n` retired and rejected.
- `by decide` on `print = "literal"` does **not** reduce inside a `module` file: use `#guard`. A
  docstring before `#guard` is an error. `Tree` inside `namespace Neuna.FRED` = deprecated core `Tree`.

## Pointers
- An unreferenced checkerboard cluster exists: `Tangle/{Boundary,Faces,Checkerboard,DiskCount}` +
  `CombinatorialMaps/Finite{Checkerboard,Counts}` — compiled by the glob, nothing imports it.
- `Neuna/Representations/TODO.md` sits in the library tree and is linked from `docs/`.
- Untracked `Neuna/Algebra/Basic.lean` is the user's scratch; never commit it.
- `saveme/` is outside every `lean_lib`, and now holds the archived `Examples/exp` and `pipeline.html`.

## Free circles a smoothing makes
- Walked, never sampled: `strandStep = map.edge ∘ localPairing`; a joint whose two darts agree is a
  collision (`●` both in / `○` both out), otherwise the visit runs arrival → departure.
- Five unreconciled senses: link `visitSignAt`/`strandSense`/`componentSense` (crossing sign ×
  over-port parity, walked from an arrival), tangle `sense` (crossing-sign sum, `Trace/ToCode.lean`),
  `repPositive`+`senseOfComponent` (one dart's arrow), `kinkRotation`/`kinkSense` (source kink), and
  `senseAt`. They disagree on CurlB — see `2026-12-25.md`.
- `turnSign` (`Tangle/Closed.lean`) is the per-visit port-rotation turn; its sum is a **disk**
  quantity. The code-order agreement rule for links was designed and **dropped**; the next attempt is
  checkerboard-based. cw/ccw wording is synthetic — do not reintroduce it.
