# Loading concrete diagrams from strings and TOML

String import returns a dart model, not a Gauss-code list. Parse failures return
`Except.error`; no partially constructed model is returned.

## Pure constructors

Import `Neuna` (or the two narrow representation modules below):

```lean
import Neuna.Representations.OrientedDiagramIO
import Neuna.Representations.Tangle.OfCode

open Neuna.Clean Neuna.Representations

-- Except String (Σ n, OrientedDiagram n)
def trefoil : Except String (Σ n, OrientedDiagram n) := OrientedDiagram.parsePlane "[O1+U2+O3+U1+O2+U3+]"

-- Except String (Σ n, Σ m, Tangle n m)
def arcWithCircle : Except String (Σ n, Σ m, Tangle n m) := Tangle.parseDisk "[[ab],[+]]"
```

`n` is the number of crossings; `2*m` is the number of tangle endpoints. Those
counts come from the string, so the result packages them with the model.
After matching `.ok ⟨n, diagram⟩`, `diagram.toMap4` is its actual edge-involution
map. After matching `.ok ⟨n, m, tangle⟩`, `tangle.toTangleMap` contains its
boundary-aware edge involution and `tangle.toTangleMap.capMap` is its capped
rotation map. These are usable model values with orientation proofs, not
summaries of the input string.

`OrientedDiagram.parse` and `Tangle.parse` construct oriented incidence models
on arbitrary orientable surfaces. `parsePlane` and `parseDisk` additionally
reject positive genus using the executable Euler checks. The diagram check is
componentwise; the tangle check uses the prescribed boundary cyclic order, so
`[[ac],[bd]]` is structurally valid but fails the disk check. No constructor
records geometric nesting of separate circles or a distinguished exterior face.

The knot path checks signed crossing multiplicities before the existing Gauss
importer certifies wiring and arrows. The tangle path additionally checks
boundary labels and primes, assembles original edges and certifies the edge
involution, lack of fixed darts and orientation compatibility. Free circles
are retained as decorated source circles; the parser does not add one when
finishing a component that has crossings.

The imported crossing frame has ports 0/2 over. Tangle readers that request
an over assignment therefore take `Tangle.importedOverChoice`, which is
`fun _ => true`. This is the Gauss importer's existing frame, not a change to
the independent trace-code port-name bridge.
Boundary labels are clockwise and boundary indices counterclockwise. Primed
arcs are assembled in their inherited orientation, not their printed direction.
External crossing numbers become vertices in first-visit order; callers needing
the original code's labels/basepoints should retain that presentation separately.

Free-circle markers are preserved. A marker on a closed word WITH crossings is
rejected by tangle import: the current `Tangle` type has no corresponding field,
and importing it would silently discard supplied metadata. This is an explicit
representation limitation, not a claim that the syntax is malformed.

## TOML catalogs

Import the opt-in file/format adapter:

```lean
import Neuna.IO.DiagramCatalog

-- IO (Except String (Σ n, Neuna.Clean.OrientedDiagram n))
def loadTrefoil : IO (Except String (Σ n, Neuna.Clean.OrientedDiagram n)) :=
  Neuna.IO.DiagramCatalog.loadLink "3at_1"

-- IO (Except String (Σ n, Σ m, Neuna.Representations.Tangle n m))
def loadArc : IO (Except String (Σ n, Σ m, Neuna.Representations.Tangle n m)) :=
  Neuna.IO.DiagramCatalog.loadTangle "arc"
```

A name is the whole input. The catalog the library ships, the section it lives in and the field
the entry must carry are library constants — `defaultLinkCatalog`, `defaultTangleCatalog`,
`defaultTangleGroup` — because the data files ship with the library. `loadLink` searches every
group of the link catalog, so a knot name needs no `[3a-torus]`; `loadTangle` reads the tangle
section. Both return `Except String` values and never print: a client decides what an error means,
and a name the catalog lacks is reported together with the entries it does have.

The explicit form, for pointing at another catalog, takes all three names:

```lean
Neuna.IO.DiagramCatalog.loadLinkEntry "Neuna/data/knots-3-12.toml" "3a-torus" "3at_1"
Neuna.IO.DiagramCatalog.loadTangleEntry "Neuna/data/Tangles.toml" "tangles" "arc"
```

The knot catalog uses `gauss` fields. The tangle catalog uses `code`:

```toml
[tangles]
arc = { code = "[[ab]]" }
arc_and_circle = { code = "[[ab],[+]]" }
```

Both loaders construct and check the selected model before returning it.
They use Lean's bundled standard TOML parser and report file, TOML, missing-key,
wrong-field-type, code and nonplanarity errors. Other catalog fields are metadata;
a Regina `sig` is not used as a certificate of handedness or map validity.
The selected entry is constructed on demand, rather than constructing every
knot each time the catalog is read.

`OrientedDiagram.summary` and `Tangle.summary` are the one-line dimension reports a loader's
caller usually wants; they read the constructed model. A smoothing tree over a loaded source is
rendered by `Neuna.FRED.Visitors` — `reportLink`, `reportTangle`, `reportLinkCodes`,
`reportTangleCodes`, `reportTangleTurns` — so a client never folds over a tree or formats a node
itself.

Run the concrete consumers from the checkout, after `lake build`:

```sh
lake exe load-diagram knot 3at_1
lake exe load-diagram tangle arc_and_circle
lake exe fred-demo omega_3a_left
lake exe tangle-trees omega_3a_left
```

`LoadDiagram` reports dimensions read from the constructed models; `FREDDemo` prints the smoothing
tree with its partial-trace counts and then the free circles' turns; `TangleTrees` prints the code
at each node, relabelled to the catalog's own crossing labels. All four are thin clients: they name
entries, print strings the library returned, and choose an exit code — 0 for success and 1 for a
load or validation failure, plus 2 in `LoadDiagram` and `VerifyExpansion` for a usage error.
Pure regressions live in `Tests/DiagramLoading.lean`, including kernel checks
of the edge wiring and boundary arrows on a crossing-free arc and its reverse,
and runtime checks that the shipped catalogs exist and load by name.
