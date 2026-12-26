# Neuna representation harmonization and circle correctness

Implementation specification for DeepSeek

## Objective

Audit, harmonize, unify, and repair the representation pipeline. Reuse the mathematics and implementation already migrated from QuadDart into Neuna. Reduce independent implementations of the same operation. Make orientation and circle information survive every conversion that claims to preserve it.

The central user requirement is:

> If a knot or link can contain an oriented or unoriented circle, its trace must represent that same circle with that same information. This applies at zero crossings and at every smoothing state.

A successful result is a smaller, coherent implementation with preserved mathematical distinctions and working consumers. Merely adding adapters, aliases, classes, or documentation around contradictory behavior is not completion.

This is a specification, not a claim that the current data can determine geometric information it never recorded. Inspect the actual checkout before implementing; there is substantial uncommitted work.

## 1. Scope and working rules

Read the current AGENTS.md and follow its Lean conventions, main-only Git workflow, authorship, module/public-body rules, and validation instructions. Preserve the pinned Lean/Mathlib versions. Coordinate with active work before touching overlapping files; do not overwrite concurrent changes. Follow the repository's staging workflow only once the changes being included have been reviewed and validated. Do not resurrect a QuadDart root or old import facades.

Keep FRED's generic tree construction, addresses, visit, fold, and aggregation semantics unchanged. Fix data, adapters, instance implementations, and measurements upstream. Do not change the aggregation rule to conceal an incorrect measurement. Do not disable additional tests, reduce proof strength, use native evaluation instead of kernel checks for concrete proofs, or introduce sorry/new axioms.

Work in the phases below. Record the inventory and design before structural changes, then implement and validate bounded steps. Routine implementation choices do not require repeated permission. Report genuine mathematical ambiguities with their consequences; continue independent, settled repairs. Do not declare the whole task complete while mandatory acceptance criteria remain unmet.

## 2. Inventory before refactoring

Produce a concise representation inventory and conversion/dependency map. Cover tracked files AND relevant untracked additions, including FRED and new Trace modules. For every public representation record:

- State what mathematical object it represents and its owning file/namespace.
- List its stored data and hypotheses: carrier, wiring, cyclic rotation, boundary, over/under, arrows, circle metadata, genus/planarity, exterior/placement, and unresolved choices.
- Distinguish raw syntax, validated data, mathematical structure, source, state, and derived view.
- Identify executable consumers and theorem consumers, including those outside umbrella imports.
- For every conversion, say what is preserved, what is forgotten, what is defaulted, what is required, and whether failure is possible.
- Classify overlaps as genuine duplicate implementations, useful specializations, derived views, or distinct objects. Do not delete a type because its name resembles another or it has few runtime users.

At minimum inspect:

| Existing surface | Required interpretation to assess |
| --- | --- |
| `Representations/GaussCode.lean`: `Component`, `Diagram`, `DirectedDiagram`, `CircleDir` | Encounter syntax and circle metadata; not automatically a plane embedding |
| `CodeCore`, `CodeWord`, `CodePayload`, Gauss/tangle/trace parsers | Shared lexical/envelope layers versus differing payload/validity requirements |
| `GaussDart/*`: `BasedDiagram`, `ValidCode`, `LinkDiagram`, `DiagramIso` | Certified representation bridges, nonemptiness, and representation equivalence; not Reidemeister equivalence |
| `OrientedDiagram` | Oriented crossing map, currently only a count of dart-free circles |
| `Trace/Link`: `TraceSource`, `LinkTrace` | Immutable source and source-relative smoothing choice |
| `Tangle/Basic`: `TangleMap`, `Tangle`; `Trace/Tangle`: `TangleTrace` | Boundary incidence, source decorations, and disk certificate |
| `Trace/Core`, `LinkComponents`, `Counts`, `ToCode`, `ToGauss`, `OfCode` | Existing common core, component searches, measurements, import/export |
| `Tangle/Closed`, `CombinatorialMaps/Map4Adapter` | Existing zero-boundary and arbitrary-valence bridges; reuse before adding another |
| `Map4`, `RotationMap`, graph incidence/search/face modules | Fixed-valence specialization, general ribbon map, and underlying graph views |
| `KnotUniverses/*` | Map growth/enumeration and its proofs; not another fully decorated link type |
| `FRED/*`, metrics, catalog, CLI, tests, Python fixture contracts | Real end-to-end consumers and duplicated operations |

Inventory every implementation of local pairing, component discovery, strand walking, collision counting, crossing signs, over/under defaults, mirror/reverse, and code rendering. Give each shared operation one owning implementation, with proved or tested adapter agreement.

## 3. Architecture requirements: share behavior without erasing distinctions

Prefer a common computational core plus thin, lawful views/specializations. Sources supply data; states supply choices; derived views supply graph/strand/face interpretations. Do not persist multiple independently editable copies of the same wiring, metadata, or counts.

Use polymorphism for operations that actually have common semantics across carriers: component folds, source-relative pairing, supported measurements, and reader/writer helpers. Use structures to group data and typeclasses for lawful behavior/capabilities where they simplify real consumers. A forest of one-method classes, one per statistic, is not by itself unification. Avoid a universal record with dozens of unrelated optional fields and no invariants.

Do not force every closed link into the current certified `Tangle n 0`: link sources currently allow arbitrary orientable surfaces, while `Tangle` carries a disk-planarity certificate. Share the underlying incidence/trace operations without inventing certificates. A new broader source abstraction or a proved specialization is acceptable if the inventory justifies it. Names in this spec describe roles, not mandated new declarations.

Keep these distinctions:

- A graph/ribbon map is not yet a crossing-decorated oriented link.
- A knot universe supports growth/enumeration; it need not store link orientations and trace history.
- Syntax validity, arrow consistency, genus zero, global planar placement, and knot equivalence are different predicates.
- Source graph components, link strand components, and current trace strand components are different partitions.
- A trace at its root represents its source. A partial trace is not an ordinary crossing diagram if it contains incompatible smoothing joints.

When diagram and root-trace operations mean the same thing, route them through the same core and prove their agreement. Retain standalone APIs only where the feature or hypotheses differ. Move consumers to the canonical implementations; do not leave a second implementation behind a renamed wrapper. Document intentional remaining specializations and any temporary migration names.

## 4. Circle contract

A **resolved circle of a current state** is a closed strand component containing no unresolved crossing and no boundary endpoint. Source versus smoothing-created provenance does not change that classification.

Separately, a **dart-free source circle** is a source component stored without darts. Existing `freeCircles` fields have historically counted these. Make that distinction explicit in names/documentation and migrate consistently; do not silently reinterpret a storage count as the count of all resolved circles. Choose one public vocabulary and explain its bridge to the book and existing APIs.

A source circle may have a known planar direction or no supplied direction. A trace must preserve either case. Mixed oriented/unoriented source circles must work. Zero-crossing objects are first-class cases, not an exception handled in probes.

Separate three notions currently conflated:

1. Inherited arrow compatibility: unknown where no arrows were supplied, compatible, or conflicting, with an exact conflict count only when known.
2. Agreement of a chosen traversal with arrows. This changes when the reporting traversal reverses and is not geometric CW/CCW.
3. Planar circle direction: clockwise/counterclockwise, defined using supplied direction or adequate oriented planar embedding data.

These can share storage machinery only with explicit semantics and lawful conversions. Do not send a traversal-relative Bool through `Marker.ofSense` and then claim the result is geometric. Changing representative dart, port labels, discovery order, or component order must not change a geometric measurement when the corresponding context is transported.

A conflicting circle has no globally coherent inherited direction. It remains a resolved circle. Unknown orientation and conflicting arrows are distinct. A source circle with known CW/CCW but unknown placement must remain representable: storing its direction does not require inventing its nesting.

The bare marker and `?` must remain distinguishable. If `?` does not encode an exact number of conflicts, parsing it must not invent an exact count of one and expose that as measured data. Either represent the unknown count honestly or make an explicitly documented abstract-summary interface separate from exact joint counts.

## 5. Conversion and I/O contracts

Provide one supported end-to-end path from input through validated source, root/partial trace, measurements, transformations, and output. It must preserve all represented circle labels, direction/unknown/conflict status, known conflict information, and placement metadata whenever that path claims fidelity.

An `OrientedDiagram` projection may legitimately forget decorations for calculations that do not use them, including the current linking-number projection. Keep such projections explicit and documented; they are not automatically broken because they are lossy. Do not use them as a supposedly faithful bridge for orientation-sensitive operations. No unnecessary rewrite of linking number merely to avoid a legitimate projection.

A conversion requiring missing over/under, planar context, or validity evidence must request that evidence explicitly or return failure/unknown. It must not invent it. Reconcile the current disagreement where missing over data becomes false in `TraceSource.overBit` and true in `TraceSource.toOrientedDiagram`. There must be one documented policy, used by every consumer; a policy may reject unavailable data instead of defaulting it.

Reuse `CodeWord`'s envelope and existing payload/validation layers where appropriate. Different payloads may have different validity requirements. Explicitly distinguish a trace snapshot printer from a round-tripping serialization: a string containing summary markers may not preserve source, choices, ports, or conflict counts. State and test the actual preservation contract.

Normalize/reorder components only while transporting their metadata and stable identities. Metadata must not attach to a different component after normalization.

Retain existing syntax where possible. Old codes such as `[[],[]]` carry no nesting information; interpret that as unspecified placement unless an existing explicit contract says otherwise. Do not infer side-by-side placement from the absence of metadata. A typed sidecar or TOML metadata is acceptable; extending the bracket grammar is not mandatory merely to add richer input.

The routine TOML use requested in the conversation must have a real file-reading path, or an explicitly identified reusable existing loader. Copying a `gauss` string manually into a probe is not a TOML reader. Keep catalog/file parsing separate from the mathematical core and preserve the common validated importer.

## 6. Planar context, regions, and containment

Reuse the existing `RotationMap`, `OrderedBoundary`, Tait, `Tangle/Boundary`, `Tangle/Faces`, `Tangle/Closed`, and adapter machinery. Do not implement an independent face walker, port order, or sign convention.

Respect the existing theorem:

```lean
(augmentation M R).faceCount = (cap M R).faceCount + 1
```

Tangle augmentation adds a circumference/exterior orbit. It does not merge disconnected regions, introduce a universal vertex at infinity, or recover absent placement. The current face and boundary theorems do not require an invented connectedness restriction; preserve their actual hypotheses.

For a connected genus-zero occupied map, a chosen face distinguishes the plane exterior. For disconnected occupied maps, add enough placement/region-gluing information to locate each connected projection-graph piece and each dart-free circle. One chosen face in the existing componentwise face collection is not enough. Higher-genus maps must not be silently declared planar.

Do not assume a parent index per **link strand component** is sufficient: link strands can cross, a connected projection piece can have many faces, and a disconnected piece must be placed in a particular host region. Determine an adequate representation, for example local exterior-face choices plus host-region attachments and validation. A containment forest is sufficient for a collection of disjoint resolved circles; it is not automatically sufficient for every source diagram. Document what is known, what is unspecified, and how stable identities are transported.

Placement belongs to the whole embedding context, not solely to `FreeCircleDecoration`. Source circles, disconnected pieces with darts, and smoothing-created circles must all be covered. Smoothing must derive the state's region relationships from the original context and local surgery, rather than guessing from disconnected leaf maps or manually assigning every leaf an independent answer. Preserve source context with the trace.

For a clean resolved circle, determine direction by following its actual arrows and finding the side connected to the supplied exterior without crossing that circle. Calibrate left/right against worked examples using Neuna's pinned clockwise rotation and port bridge. A dual connectivity computation can be reused only after its vertices represent actual global regions. Prove or explicitly state every needed correspondence between the source sectors, smoothed map, and region structure.

Nesting's requested statistic is the number of ordered strict-containment pairs of resolved circles: one contribution for each circle inside another. Two sibling circles give 0; two nested circles give 1; a chain of three gives 3; one outer circle enclosing two siblings gives 2. Do not substitute maximum depth or number of non-root circles. Count geometry even for conflicting-arrow circles if they are geometrically resolved simple circles. If simplicity or placement is unavailable, report that limitation explicitly rather than 0.

Choosing a different exterior need not flip every sign together. Coherent reflection flips known CW/CCW directions and crossing signs while preserving containment relationships; component orientation reversal flips the selected component's coherent direction without changing its placement.

## 7. Measurement and FRED contracts

Count each current component exactly once, not once per directed traversal orbit. Preserve the existing distinction between strand connectivity and underlying graph connectivity at unsmoothed crossings.

`positive`/`negative` must have one meaning throughout statistics, parsers, printers, and FRED: known CCW/CW under the stated convention. Retain traversal-relative diagnostics only under explicit names that cannot be confused with geometric counts. If geometric orientation is unavailable, expose unknown/error; never select the first dart and silently manufacture a geometric sign.

For a complete closed state define disjoint categories:

- `p`: resolved circles with known coherent CCW direction;
- `m`: resolved circles with known coherent CW direction;
- `h`: resolved circles with inherited conflicts;
- `u`: remaining resolved circles whose direction is unavailable/unsupplied.

The correct exhaustive identity is `c = p + h + m + u`. Derive `c = p + h + m` under an explicit `u = 0` hypothesis. For partial states, the classified resolved-circle total is at most the strand count; account separately for open/unresolved components when making an exhaustive partition.

Specify whether `q` counts actual joints retained in the trace, conflicts summarized on source circles, or both. Prove `q = 0 iff h = 0` only under hypotheses making it true: completeness/closedness and a consistent policy for source conflict decorations. Current `[?]` is a counterexample to an unrestricted claim because its summary conflict can contribute to `h` without appearing among smoothing joints.

The legacy seven-coordinate visitor must not hide unknown geometry as zero. Preserve FRED's generic algebra; adapt the measurement interface or validate its preconditions before aggregation. If a legacy numeric result remains, name its nongeometric meaning explicitly. Document the coordinate order and distinguish it from the prime encoding order. A total over every tree node is not thereby a Reidemeister invariant.

## 8. Mandatory acceptance tests

Use small kernel-checked tests for mathematical regressions and runtime guards for parsers/formatting. Include independently justified expected answers, not only agreement between two functions sharing the same bug.

1. **Zero crossings:** empty object versus one bare circle; one `+`, one `-`, one unknown, one conflicting summary, and mixed circles. Retain any existing distinction between an empty raw object and a nonempty link. Diagram/root-trace measurements agree wherever both APIs preserve the same data.
2. **Faithful round trips:** direction/unknown/conflict metadata survive code -> supported source -> trace -> faithful output -> input. Placement survives its supported serialization/sidecar. Tests of intentionally lossy projections explicitly show the documented loss instead of claiming identity.
3. **Negative curl:** root is not resolved; colliding child has one resolved conflicting circle; compatible child has two clean resolved circles. With a supplied planar context independently establishing one CCW and one CW, the compatible child reports `(p,h,m)=(1,0,1)`. Without that context it must not fabricate this split. Statistics and geometric marker output agree.
4. **Relabelling:** transport the same fixture by cyclic port rotation, crossing renaming, and component reordering. Pairings and geometry transport correctly; geometric measurements stay unchanged. Reversing a reporting traversal changes only traversal-relative reports. The two-port rotation from the review must no longer interchange the positive and negative statistics for the same transported planar state.
5. **Placement:** distinguish side-by-side versus nested oriented circles using explicit, different context inputs with the same structural code. Also test unknown placement, three-circle chain/siblings, and a disconnected dart-bearing piece placed in different host faces. Reject self-parenting, cycles, invalid region references, incompatible embeddings, and unsupported genus assumptions.
6. **Smoothing context:** a connected source splitting into several circles retains derived containment and orientation. No leaf-specific hand patches. Include the curl and a multi-crossing fixture.
7. **Mirror/reverse:** known isolated-circle directions transform correctly; unknown stays unknown; conflicts remain conflicts; placement is transported; applying either involution twice restores the represented data. Do not infer chirality properties from an incomplete/broken statistic.
8. **Adapter agreement:** existing Map4/RotationMap and closed-link/zero-boundary-tangle adapters preserve their actual contracts. For equivalent inputs, component/collision/sign/code results agree. Arbitrary-surface or unknown-over inputs do not acquire unsupported disk certificates or crossing assignments.
9. **Partition:** verify the four-category leaf identity including unknown circles, its three-category corollary, the partial-state inequality, and the properly qualified collision identity. Tests must include bare and `?` source circles.
10. **I/O and catalog:** read a trefoil from the actual TOML file through the supported loader; reverse and mirror it through public APIs. Test `[[-],[-]]`, `[[-],[+],[+]]`, `[+]`, `[-]`, and malformed `[-1]`, while retaining existing bracket/normalization contracts. Report missing metadata honestly.
11. **FRED preservation:** tree heights, addresses, node/leaf counts, traversal order, visit/fold results for unaffected measurements, and linking-number semantics remain valid. Do not re-enable the deliberately disabled expensive suites without a separate user instruction.

The temporary review probe `/tmp/neuna-orientation-audit.lean`, if still present, supplies useful reproductions: sign counts change under a two-port relabelling; statistics and Gauss markers disagree; a decorated zero-crossing source loses direction through OrientedDiagram; absent over data receives contradictory defaults. Inspect and promote suitable small regressions rather than relying on the temporary file's continued existence.

## 9. Delivery phases and completion criteria

A. Inventory, conversion matrix, duplication map, and proposed ownership. Identify which types survive, become views/specializations, or are retired, with reasons and real consumers.

B. Repair demonstrable semantic contradictions and faithful circle transport. Centralize shared signs, pairings, traversals, metadata operations, and reader/writer policies. Preserve intentional loss explicitly. The public pipeline must handle oriented and unoriented zero-crossing circles without manual reconstruction in probes.

C. Consolidate representations and polymorphic consumers using the audited design. Reuse existing adapters and proofs. Add agreement/preservation theorems at the boundaries; migrate consumers. Account for the entire source/trace circle pipeline rather than adding one more parallel family.

D. Implement validated planar context and region propagation sufficient for the placement/orientation/nesting acceptance tests. Do not declare this phase solved by adding an exterior field alone. If a geometric correspondence theorem is not established, state the exact remaining limitation; executable examples are not its proof.

E. Validate `lake build` and `lake test` separately. Tests remain excluded from the default build. After import/module changes, run the standalone fixture bridges, CLI accepted/rejected/error cases from outside the checkout with relative arguments, and a small consumer importing only Neuna. Update affected source documentation, crosswalks, and book references; build the book if its sources change. Do not regenerate API HTML unless requested.

Deliver a concise final report: the resulting representation/ownership map; eliminated duplicate implementations; remaining legitimate distinctions; exact conversion-loss contracts; tested behavior and proof coverage; and genuine unresolved gaps. Report any changed public behavior and migration path. Keep finite regression evidence distinct from general mathematical theorems and from knot-invariance claims.