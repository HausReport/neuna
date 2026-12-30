# Assignment C.2 — Research-note dispatch completion

## Outcome

Reviewed **41 unique research-note input files**, plus their appendix wrapper
(**42 source files**). Accounted for **45 sections, 112 subsections and both
appendix openings** in the current source. The complete coverage table below
identifies every heading unit and all finer paragraph splits by source lines.

Staged **193 unique verbatim excerpts** and **35 comment-only secondary pointers**.
There are **87 nonempty destination files**: **72 principal files** containing
research text and **15 additional files** containing related-material comments.
Nothing was retired. Both undecided.tex and retired.tex remain empty; no
substantive passage required a destination outside the existing section files.

All original LaTeX, labels, hypotheses, proofs, examples, caveats, citations,
implementation names and formalization qualifications are retained. No source
prose, mathematical convention, manuscript hierarchy, Lean source or build
configuration was changed. No commit or push was performed.

## Current structure and scope

- The current standalone driver reaches a first appendix with 28 sections and
  a second appendix beginning in whale-9.tex, with 17 sections. Provenance uses
  this source order, actual titles, physical paths and line ranges. Historical
  section numbers from earlier assessments were not used to choose destinations.
- A Touch of History exists at chapters/the-link-as-a-tree/a-touch-of-history.tex,
  but the current Chapter VI wrapper does not input it. This was left unchanged.
  Its shadow contains bibliographic pointers only; no historical prose was invented.
- All research inputs were read, including the extensionless curls-and-pascal.
  No additional nested note inputs were found. The separate book/whale-17.tex
  is not in the current preview input closure and was not treated as a second
  authoritative research source.
- The current chapter wrappers, their section titles/labels and destination
  paths were used alongside the Assignment A/B.1 and shadow-tree documentation.
  New subsection suggestions occur only in staging comments, not the manuscript.
- Original chapter/section commands remain verbatim in the excerpts. These are
  revision material, not ready-to-include chapter fragments. Original labels
  must be reconciled deliberately during integration; shadow files are not compiled.

## Populated files by chapter

Counts include comment-only secondary destinations because status treats
non-whitespace comments as staged content.

| Chapter | Principal files | Additional comment-only files | Total |
| --- | ---: | ---: | ---: |
| V — Gauss Codes and Diagram Representations | 1 | 1 | 2 |
| VI — The Link as a Tree | 12 | 3 | 15 |
| VII — Decorated States and Reconstruction | 15 | 0 | 15 |
| VIII — Tangles, Traces and Locality | 9 | 1 | 10 |
| IX — The Algebra of Smoothing | 11 | 2 | 13 |
| X — Requirements for Link Invariants | 7 | 0 | 7 |
| XI — Framing, Writhe and Normalization | 6 | 2 | 8 |
| XII — State Sums and Classical Invariants | 3 | 3 | 6 |
| XIII — Information Loss and Distinguishing Power | 8 | 3 | 11 |

## Duplicates and related developments

- **B.15 and B.16 remain exact duplicates in whale-20.tex.** Its two halves
  are byte-identical (7,878 bytes each). One copy of each passage is staged,
  with both source locations in its provenance. Six finer excerpts represent
  the four duplicated heading units after the face-recovery/experiment split.
- **The former A.19/A.21 repetition is absent from the current wrapper.**
  univ-alg.tex is included once. Current A.21 is What does a smoothing tree
  remember?, not a second universal-evaluation input.
- The later fixed-frame rewiring obstruction extends the earlier
  sign-dependent collision-only comparison to classical links under its stated
  writhe-only hypotheses. Both arguments and their different limits survive.
- The minimum/shortest-path observation and the later Seifert-forest criterion,
  enumerator, girth and diagram-genus discussion all survive.
- Incoming-start reconstruction, colored anchors, port-free sufficient records
  and literal detached-record recovery are different specifications, not
  duplicates. Each retains its own validity/equivalence assumptions.
- The compact free-magma note, later explicit universal-property proof and
  warning about primitives concealing arbitrary computations are all retained.
  No stronger-looking note was used to discard an earlier argument.
- Original wrapper introductions and book-fragment placement comments are kept
  with the corresponding openings. They are contextual/administrative source
  text, not instructions to change compilation. No material was sent to retired.tex.

## Editorial hold points carried in comments

Every excerpt is marked as copied, not newly mathematically or formally verified.
The comments identify pertinent dependencies and, where appropriate, the following:

- Fixed-port A/B versus overpass-relative labels, sign versus compatibility,
  source-specific addresses and opposite-operation conventions.
- Free/edge/completed circles and generated versus inherited collisions; birth
  pairing is not cyclic collision adjacency.
- Strand components versus universe components; local face cycles, cap-map
  classes and placed global regions; Tait, Seifert, ghost and identification
  graphs have distinct meanings.
- Valid labelled reconstruction versus map/Gauss/link equivalence; starting
  phase, directed readings, companion labels, original circles and exterior
  placement are separate data.
- Finite resolution lists with repetitions versus legal complete orders;
  orbit functions, sibling values and realizable simultaneous quadruples.
- Geometric composition versus the recursive operation; cancellation versus
  division; root equality versus intermediate equality and local sufficiency.
- Strict move invariance versus twist equivariance; normalization of a
  completed value does not imply propagation through recursion. Equal-parity
  subgroup actions need not extend to the whole integer lattice.
- Diagram Seifert genus versus minimum knot genus. Proposed tensor, grading,
  primitive and comparison constructions are not automatically invariants.
- Historical Lean-status claims, computational checks and prose deductions
  retain their original qualifications and were not re-audited or upgraded.

The uncertain matters here are mathematical hypotheses/status during future
revision, not missing dispatch destinations. Proposed subsections for universal
quotients, port-free encodings, color witnesses and certified curls are comments
inside existing destination files only.

## Verification

1. Ran shadow sync before dispatch and again afterward. Final check passed:
   210 manuscript chapter files, 210 corresponding shadow files, no missing
   directories/files, orphans or structural conflicts.
2. Status reports 87 nonempty destination files; zero undecided, retired or
   orphaned staged files. There is no material awaiting an unchosen destination.
3. Partition verification covers every byte of all 41 note inputs and the
   wrapper's introductory span. Input directives themselves are not dispatched.
   Every split span matches its original source bytes. Explicit theorem/proof,
   display and table environments are balanced at the split boundaries.
4. Every unique excerpt is present verbatim at its destination. Duplicate spans
   were compared with their retained copies and their two locations documented.
   Statements/proofs and qualifying paragraphs were not rewritten.
5. All original research-note and manuscript source hashes, Lean sources,
   scripts/styles and build configuration in the initial snapshot are unchanged.
   Existing shadow contents remain prefixes; existing shadow documentation is
   untouched. No current staged changes were committed or pushed.
6. Executing the same temporary dispatch procedure a second time appended
   **zero** excerpts or pointers. Full shadow content hashes and modification
   times were unchanged. Repeated sync, status and check were also non-mutating.
7. Dispatch/coverage helpers and their temporary data live only under /tmp.
   This report and the provenance comments are the only new editorial records.
   No permanent relocation utility, database or identifier system was added.
8. No manuscript or Lean build was run: active compilation inputs are unchanged.

Commands:

    python3 book/scripts/shadow_tree.py sync
    python3 book/scripts/shadow_tree.py status
    python3 book/scripts/shadow_tree.py check

## Coverage table

Numbers below are current standalone-source addresses, not destination section
numbers. Each source heading and its nested subsections has its own row. Ranges
after destination titles are original source line spans for finer splits.
Links lead to the actual shadow files. A duplicate row points to the same
principal destinations as its retained copy.


### `book/appendices/research-notes.tex`

| Source unit and title | Principal destination(s), source lines |
| --- | --- |
| A — Mathematical Observations and Research Notes | [Representations, Observations and Evaluations](chapters/information-loss-and-distinguishing-power/representations-observations-and-evaluations.tex) (L1–22) |

### `book/appendices/notes/assoc.tex`

| Source unit and title | Principal destination(s), source lines |
| --- | --- |
| A.1 — An Associativity Obstruction from R1 | [Identities, Inverses and Cancellation](chapters/the-algebra-of-smoothing/identities-inverses-and-cancellation.tex) (L1–44) |

### `book/appendices/notes/beware-mediality.tex`

| Source unit and title | Principal destination(s), source lines |
| --- | --- |
| A.2 — Mediality and Affine State Sums | [Affine Operations and State Sums](chapters/the-algebra-of-smoothing/affine-operations-and-state-sums.tex) (L1–41) |

### `book/appendices/notes/checkerboard-orientation.tex`

| Source unit and title | Principal destination(s), source lines |
| --- | --- |
| A.3 — Checkerboard-Relative Orientation | [Checkerboard Smoothings](chapters/the-link-as-a-tree/checkerboard-smoothings.tex) (L1–54) |

### `book/appendices/notes/collision-alternation.tex`

| Source unit and title | Principal destination(s), source lines |
| --- | --- |
| A.4 — Collision Alternation and Boundary Imbalance | [Orientation Collisions on Individual Components](chapters/the-link-as-a-tree/orientation-collisions-on-individual-components.tex) (L1–23)<br>[Orientation Collisions on Open Strands](chapters/tangles-traces-and-locality/orientation-collisions-on-open-strands.tex) (L24–53) |

### `book/appendices/notes/commute.tex`

| Source unit and title | Principal destination(s), source lines |
| --- | --- |
| A.5 — Commutativity and Chirality | [Reflection, Orientation and Crossing Switches](chapters/requirements-for-link-invariants/reflection-and-crossing-switches.tex) (L1–35) |

### `book/appendices/notes/complex-evals.tex`

| Source unit and title | Principal destination(s), source lines |
| --- | --- |
| A.6 — Complex Evaluations and Mirror Conjugation | [Computational Comparisons](chapters/information-loss-and-distinguishing-power/computational-comparisons.tex) (L1–38) |

### `book/appendices/notes/curls-and-pascal`

| Source unit and title | Principal destination(s), source lines |
| --- | --- |
| A.7 — Independent Curls and Pascal's Triangle | [Joint Distributions of Smoothing States](chapters/the-link-as-a-tree/joint-state-distributions.tex) (L1–59) |

### `book/appendices/notes/fail-invariant.tex`

| Source unit and title | Principal destination(s), source lines |
| --- | --- |
| A.8 — The Cost of Discarding Collision-Free Circles | [The Cost of Discarding a Circle](chapters/information-loss-and-distinguishing-power/the-cost-of-discarding-a-circle.tex) (L1–36) |

### `book/appendices/notes/geo-alg.tex`

| Source unit and title | Principal destination(s), source lines |
| --- | --- |
| A.9 — Geometric Composition and Algebraic Identity | [Composition and Gluing](chapters/tangles-traces-and-locality/composition-and-gluing.tex) (L1–39) |

### `book/appendices/notes/how-many-omegas.tex`

| Source unit and title | Principal destination(s), source lines |
| --- | --- |
| A.10 — Topological Redundancy and Algebraic Consequences | [Minimal Generating Sets of Oriented Moves](chapters/requirements-for-link-invariants/minimal-generating-sets.tex) (L1–32) |

### `book/appendices/notes/mutations-and-dist-collisions.tex`

| Source unit and title | Principal destination(s), source lines |
| --- | --- |
| A.11 — Mutation and the Distribution of Collisions | [Mutation](chapters/information-loss-and-distinguishing-power/mutation.tex) (L1–74) |

### `book/appendices/notes/orientation-planar-sense.tex`

| Source unit and title | Principal destination(s), source lines |
| --- | --- |
| A.12 — Orientation and Planar Sense | [Rotation Number and Whitney Degree](chapters/framing-writhe-and-normalization/rotation-number-and-whitney-degree.tex) (L1–40) |

### `book/appendices/notes/orientation.tex`

| Source unit and title | Principal destination(s), source lines |
| --- | --- |
| A.13 — Equivariance Under Reversal of Orientation | [Magmas and Binary Tree Evaluations](chapters/the-algebra-of-smoothing/magmas-and-binary-tree-evaluations.tex) (L1–48) |

### `book/appendices/notes/primative-evaluations.tex`

| Source unit and title | Principal destination(s), source lines |
| --- | --- |
| A.14 — A Recurrence for Independent Curls | [Primitive Evaluations](chapters/the-algebra-of-smoothing/primitive-evaluations.tex) (L1–57) |

### `book/appendices/notes/rel-orient-sphere.tex`

| Source unit and title | Principal destination(s), source lines |
| --- | --- |
| A.15 — Relative Orientation on the Sphere | [Checkerboard Smoothings](chapters/the-link-as-a-tree/checkerboard-smoothings.tex) (L1–39) |

### `book/appendices/notes/rep-eval.tex`

| Source unit and title | Principal destination(s), source lines |
| --- | --- |
| A.16 — Representation and Evaluation | [Representations, Observations and Evaluations](chapters/information-loss-and-distinguishing-power/representations-observations-and-evaluations.tex) (L1–47) |

### `book/appendices/notes/requirements-class.tex`

| Source unit and title | Principal destination(s), source lines |
| --- | --- |
| A.17 — A Classification of Requirements | [A Register of Requirements](chapters/requirements-for-link-invariants/register-of-requirements.tex) (L1–6) |
| A.17.1 — Representation identities | [A Register of Requirements](chapters/requirements-for-link-invariants/register-of-requirements.tex) (L7–27) |
| A.17.2 — Geometric requirements | [A Register of Requirements](chapters/requirements-for-link-invariants/register-of-requirements.tex) (L28–46) |
| A.17.3 — Algebraic hypotheses | [A Register of Requirements](chapters/requirements-for-link-invariants/register-of-requirements.tex) (L47–55) |
| A.17.4 — Discrimination requirements | [A Register of Requirements](chapters/requirements-for-link-invariants/register-of-requirements.tex) (L56–67) |

### `book/appendices/notes/rmove-alg.tex`

| Source unit and title | Principal destination(s), source lines |
| --- | --- |
| A.18 — Reidemeister Moves as Fixed-Point Equations | [R2 and Smoothing](chapters/requirements-for-link-invariants/r2-and-smoothing.tex) (L1–38) |

### `book/appendices/notes/univ-alg.tex`

| Source unit and title | Principal destination(s), source lines |
| --- | --- |
| A.19 — A Universal Recursive Evaluation | [Magmas and Binary Tree Evaluations](chapters/the-algebra-of-smoothing/magmas-and-binary-tree-evaluations.tex) (L1–44) |

### `book/appendices/notes/reversals.tex`

| Source unit and title | Principal destination(s), source lines |
| --- | --- |
| A.20 — Traversal Reversal and Orientation Reversal | [Traversal Reversal](chapters/tangles-traces-and-locality/traversal-reversal.tex) (L1–38) |

### `book/appendices/notes/whale.tex`

| Source unit and title | Principal destination(s), source lines |
| --- | --- |
| A.21 — What does a smoothing tree remember? | [Rotation Number and Whitney Degree](chapters/framing-writhe-and-normalization/rotation-number-and-whitney-degree.tex) (L1–15) |
| A.21.1 — Moving infinity across an edge | [Planarity and Euler Characteristic](chapters/the-link-as-a-tree/planarity-and-euler-characteristic.tex) (L16–77) |
| A.21.2 — Rotation and the parity constraint | [The State Hypercube and the Seifert State](chapters/the-link-as-a-tree/the-state-hypercube-and-the-seifert-state.tex) (L78–104) |
| A.21.3 — How much mediality do we need? | [Resolution Operators](chapters/the-algebra-of-smoothing/resolution-operators.tex) (L105–116)<br>[Universal Order Independence](chapters/the-algebra-of-smoothing/universal-order-independence.tex) (L117–128)<br>[Orbits and Restricted Mediality](chapters/the-algebra-of-smoothing/orbits-and-restricted-mediality.tex) (L129–154)<br>[R3 and Smoothing](chapters/requirements-for-link-invariants/r3-and-smoothing.tex) (L155–170) |
| A.21.4 — What normalization forces on the leaves | [The Correspondence Between Invariants and Equivariant Evaluations](chapters/framing-writhe-and-normalization/the-correspondence-between-invariants-and-equivariant-evaluations.tex) (L171–204)<br>[Writhe and Rotation Equivariance](chapters/framing-writhe-and-normalization/writhe-and-rotation-equivariance.tex) (L205–213) |
| A.21.5 — A collision can survive and still tell us nothing | [Primitive Values and Normalized Values](chapters/information-loss-and-distinguishing-power/primitive-values-and-normalized-values.tex) (L214–236)<br>[Obstructions to Completeness](chapters/information-loss-and-distinguishing-power/obstructions-to-completeness.tex) (L237–265)<br>[Collision Distributions](chapters/information-loss-and-distinguishing-power/collision-distributions.tex) (L266–279)<br>[Mediality](chapters/the-algebra-of-smoothing/mediality.tex) (L280–284) |

### `book/appendices/notes/whale-2.tex`

| Source unit and title | Principal destination(s), source lines |
| --- | --- |
| A.22 — Ghost circles and complementarity | [Traces and Smoothings](chapters/the-link-as-a-tree/traces-and-smoothings.tex) (L1–15) |
| A.22.1 — Which components are we counting? | [Traces and Smoothings](chapters/the-link-as-a-tree/traces-and-smoothings.tex) (L16–56) |
| A.22.2 — Faces of a component and regions of a diagram | [Planarity and Euler Characteristic](chapters/the-link-as-a-tree/planarity-and-euler-characteristic.tex) (L57–112) |
| A.22.3 — One smoothing, two records of the change | [Smoothing and the Dual](chapters/the-link-as-a-tree/smoothing-and-the-dual.tex) (L113–167) |
| A.22.4 — Birth pairs and traversal order | [Orientation Collisions on Individual Components](chapters/the-link-as-a-tree/orientation-collisions-on-individual-components.tex) (L168–214) |
| A.22.5 — How much of a missing circle does a ghost replace? | [Adjacent States and Component-Count Parity](chapters/the-link-as-a-tree/adjacent-states-and-component-count-parity.tex) (L215–233)<br>[The State Hypercube and the Seifert State](chapters/the-link-as-a-tree/the-state-hypercube-and-the-seifert-state.tex) (L234–273) |
| A.22.6 — Which operation has the trivial arc as its identity? | [Composition and Gluing](chapters/tangles-traces-and-locality/composition-and-gluing.tex) (L274–305) |
| A.22.7 — Complementarity at a curl | [Analysis of R1](chapters/requirements-for-link-invariants/analysis-of-r1.tex) (L306–329)<br>[Mediality](chapters/the-algebra-of-smoothing/mediality.tex) (L330–385)<br>[Analysis of R1](chapters/requirements-for-link-invariants/analysis-of-r1.tex) (L386–392) |
| A.22.8 — Which values can actually occur together? | [Realizable Quadruples](chapters/the-algebra-of-smoothing/realizable-quadruples.tex) (L393–414) |
| A.22.9 — A qualification about twist actions | [Writhe and Rotation Equivariance](chapters/framing-writhe-and-normalization/writhe-and-rotation-equivariance.tex) (L415–439) |

### `book/appendices/notes/whale-3.tex`

| Source unit and title | Principal destination(s), source lines |
| --- | --- |
| A.23 — What does the smoothing algebra require? | [Orbits and Restricted Mediality](chapters/the-algebra-of-smoothing/orbits-and-restricted-mediality.tex) (L1–14) |
| A.23.1 — An operation and two independent questions | [Magmas and Binary Tree Evaluations](chapters/the-algebra-of-smoothing/magmas-and-binary-tree-evaluations.tex) (L15–40)<br>[Identities, Inverses and Cancellation](chapters/the-algebra-of-smoothing/identities-inverses-and-cancellation.tex) (L41–60) |
| A.23.2 — Functions, values and simultaneous observations | [Realizable Quadruples](chapters/the-algebra-of-smoothing/realizable-quadruples.tex) (L61–113) |
| A.23.3 — The same values, opposite answers | [A Strictly Nonmedial Example](chapters/the-algebra-of-smoothing/a-strictly-nonmedial-example.tex) (L114–161) |

### `book/appendices/notes/whale-4.tex`

| Source unit and title | Principal destination(s), source lines |
| --- | --- |
| A.24 — Which collisions count? | [Joint Distributions of Smoothing States](chapters/the-link-as-a-tree/joint-state-distributions.tex) (L1–15) |
| A.24.1 — A joint has one owner | [Traces and Smoothings](chapters/the-link-as-a-tree/traces-and-smoothings.tex) (L16–53)<br>[Joint Distributions of Smoothing States](chapters/the-link-as-a-tree/joint-state-distributions.tex) (L54–95) |
| A.24.2 — Counting the same joints by crossing | [Orientation Collisions](chapters/the-link-as-a-tree/orientation-collisions.tex) (L96–118)<br>[Complete Smoothing States](chapters/the-link-as-a-tree/complete-smoothing-states.tex) (L119–137) |
| A.24.3 — A calculation at every node of the tree | [State Sums](chapters/state-sums-and-classical-invariants/state-sums.tex) (L138–198) |
| A.24.4 — Why every move relation works in this example | [Group Actions on Evaluations](chapters/framing-writhe-and-normalization/group-actions-on-evaluations.tex) (L199–226) |
| A.24.5 — What information must every evaluation lose? | [Magmas and Binary Tree Evaluations](chapters/the-algebra-of-smoothing/magmas-and-binary-tree-evaluations.tex) (L227–262) |

### `book/appendices/notes/whale-5.tex`

| Source unit and title | Principal destination(s), source lines |
| --- | --- |
| A.25 — Two involutions and a region quotient | [Orientation Collisions on Individual Components](chapters/the-link-as-a-tree/orientation-collisions-on-individual-components.tex) (L1–15) |
| A.25.1 — Balance before the last crossing | [Orientation Collisions on Individual Components](chapters/the-link-as-a-tree/orientation-collisions-on-individual-components.tex) (L16–67) |
| A.25.2 — The ghost count in two coordinate systems | [Joint Distributions of Smoothing States](chapters/the-link-as-a-tree/joint-state-distributions.tex) (L68–101)<br>[State Sums](chapters/state-sums-and-classical-invariants/state-sums.tex) (L102–122) |
| A.25.3 — Which smoothing is A? | [Local Smoothings](chapters/the-link-as-a-tree/local-smoothings.tex) (L123–153)<br>[Analysis of R1](chapters/requirements-for-link-invariants/analysis-of-r1.tex) (L154–162)<br>[Obstructions to Completeness](chapters/information-loss-and-distinguishing-power/obstructions-to-completeness.tex) (L163–169)<br>[Complete Smoothing States](chapters/the-link-as-a-tree/complete-smoothing-states.tex) (L170–181) |
| A.25.4 — Tangle regions as classes of original faces | [Smoothing and the Dual](chapters/the-link-as-a-tree/smoothing-and-the-dual.tex) (L182–262) |

### `book/appendices/notes/whale-6.tex`

| Source unit and title | Principal destination(s), source lines |
| --- | --- |
| A.26 — Reading a smoothed strand | [Tangle Traces](chapters/tangles-traces-and-locality/tangle-traces.tex) (L1–15) |
| A.26.1 — One word per open strand | [Open and Closed Strand Components](chapters/tangles-traces-and-locality/open-and-closed-strand-components.tex) (L16–83) |
| A.26.2 — What the collision histogram can certify | [The Smoothing Tree](chapters/the-link-as-a-tree/the-smoothing-tree.tex) (L84–117) |
| A.26.3 — Choosing the face to the left of a departure | [Exterior Faces and Plane Diagrams](chapters/gauss-codes-and-diagram-representations/exterior-faces-and-plane-diagrams.tex) (L118–162) |
| A.26.4 — A circle as a cyclic list of joints | [Cyclic Joint Lists](chapters/decorated-states-and-reconstruction/cyclic-joint-lists.tex) (L163–180)<br>[Rotation and Reversal of Traversal](chapters/decorated-states-and-reconstruction/rotation-and-reversal-of-traversal.tex) (L181–194) |
| A.26.5 — Eight readings of the right trefoil | [Complete Smoothing States](chapters/the-link-as-a-tree/complete-smoothing-states.tex) (L195–240)<br>[Counting Joints and Darts](chapters/decorated-states-and-reconstruction/counting-joints-and-darts.tex) (L241–252) |

### `book/appendices/notes/whale-7.tex`

| Source unit and title | Principal destination(s), source lines |
| --- | --- |
| A.27 — Reconstructing a diagram from one smoothing leaf | [Reconstruction of the Underlying Universe](chapters/decorated-states-and-reconstruction/reconstruction-of-the-underlying-universe.tex) (L1–16) |
| A.27.1 — Reading the gaps | [Recovering Original Edges](chapters/decorated-states-and-reconstruction/recovering-original-edges.tex) (L17–57) |
| A.27.2 — Why the reader's choices disappear | [Rotation and Reversal of Traversal](chapters/decorated-states-and-reconstruction/rotation-and-reversal-of-traversal.tex) (L58–77) |
| A.27.3 — Every original edge occurs exactly once | [Reconstruction of the Underlying Universe](chapters/decorated-states-and-reconstruction/reconstruction-of-the-underlying-universe.tex) (L78–135) |
| A.27.4 — Recovering the arrows | [Collision Indicators and Phase Propagation](chapters/decorated-states-and-reconstruction/collision-indicators-and-phase-propagation.tex) (L136–152)<br>[Reconstruction of Orientation](chapters/decorated-states-and-reconstruction/reconstruction-of-orientation.tex) (L153–177) |
| A.27.5 — How many initial bits are really needed? | [Reconstruction of Orientation](chapters/decorated-states-and-reconstruction/reconstruction-of-orientation.tex) (L178–216) |
| A.27.6 — What has been inverted? | [An Inventory of Retained Information](chapters/decorated-states-and-reconstruction/an-inventory-of-retained-information.tex) (L217–234) |

### `book/appendices/notes/whale-8.tex`

| Source unit and title | Principal destination(s), source lines |
| --- | --- |
| A.28 — Can we throw away the source? | [Detached Leaves](chapters/decorated-states-and-reconstruction/detached-leaves.tex) (L1–16) |
| A.28.1 — Equality of oriented diagrams | [Reconstruction of Oriented Diagrams](chapters/decorated-states-and-reconstruction/reconstruction-of-oriented-diagrams.tex) (L17–56) |
| A.28.2 — What a detached leaf contains | [Detached Leaves](chapters/decorated-states-and-reconstruction/detached-leaves.tex) (L57–94) |
| A.28.3 — Removing the dependency on the trace | [Reconstruction of Oriented Diagrams](chapters/decorated-states-and-reconstruction/reconstruction-of-oriented-diagrams.tex) (L95–157) |
| A.28.4 — Can two leaves have the same detached record? | [Injectivity of Decorated Smoothing](chapters/decorated-states-and-reconstruction/injectivity-of-decorated-smoothing.tex) (L158–208) |
| A.28.5 — How much decoration is doing mathematical work? | [An Inventory of Retained Information](chapters/decorated-states-and-reconstruction/an-inventory-of-retained-information.tex) (L209–228) |

### `book/appendices/notes/whale-9.tex`

| Source unit and title | Principal destination(s), source lines |
| --- | --- |
| B — What survives smoothing? A research program | [Research Directions](chapters/information-loss-and-distinguishing-power/research-directions.tex) (L1–24) |
| B.1 — The six questions | [Research Directions](chapters/information-loss-and-distinguishing-power/research-directions.tex) (L25–26) |
| B.1.1 — 1. Which identities make the computation well defined? | [Orbits and Restricted Mediality](chapters/the-algebra-of-smoothing/orbits-and-restricted-mediality.tex) (L27–51) |
| B.1.2 — 2. What can total collisions tell us? | [Obstructions to Completeness](chapters/information-loss-and-distinguishing-power/obstructions-to-completeness.tex) (L52–92) |
| B.1.3 — 3. Which additional data should a primitive retain? | [Representations, Observations and Evaluations](chapters/information-loss-and-distinguishing-power/representations-observations-and-evaluations.tex) (L93–127) |
| B.1.4 — 4. Which identities do the moves impose? | [What an Invariant Must Satisfy](chapters/requirements-for-link-invariants/what-an-invariant-must-satisfy.tex) (L128–158) |
| B.1.5 — 5. Which algebras are worth searching? | [Realizable Quadruples](chapters/the-algebra-of-smoothing/realizable-quadruples.tex) (L159–174) |
| B.1.6 — 6. What would count as a gain? | [Computational Comparisons](chapters/information-loss-and-distinguishing-power/computational-comparisons.tex) (L175–195) |
| B.2 — A test case for the passage from $P_1$ to $P_2$ | [Obstructions to Completeness](chapters/information-loss-and-distinguishing-power/obstructions-to-completeness.tex) (L196–235) |
| B.2.1 — A cancellation obstruction | [Obstructions to Completeness](chapters/information-loss-and-distinguishing-power/obstructions-to-completeness.tex) (L236–299) |
| B.3 — The parallel geometric problem | [Smoothing and the Dual](chapters/the-link-as-a-tree/smoothing-and-the-dual.tex) (L300–323) |
| B.4 — Where to resume | [Primitive Values and Normalized Values](chapters/information-loss-and-distinguishing-power/primitive-values-and-normalized-values.tex) (L324–340)<br>[Computational Comparisons](chapters/information-loss-and-distinguishing-power/computational-comparisons.tex) (L341–357) |

### `book/appendices/notes/whale-10.tex`

| Source unit and title | Principal destination(s), source lines |
| --- | --- |
| B.5 — Which ghosts replace circles? | [The State Hypercube and the Seifert State](chapters/the-link-as-a-tree/the-state-hypercube-and-the-seifert-state.tex) (L1–16) |
| B.5.1 — An insertion proof of balance | [Orientation Collisions on Individual Components](chapters/the-link-as-a-tree/orientation-collisions-on-individual-components.tex) (L17–42)<br>[Orientation Collisions on Open Strands](chapters/tangles-traces-and-locality/orientation-collisions-on-open-strands.tex) (L43–53) |
| B.5.2 — Distance from the Seifert state | [The State Hypercube and the Seifert State](chapters/the-link-as-a-tree/the-state-hypercube-and-the-seifert-state.tex) (L54–81) |
| B.5.3 — The forest criterion | [The State Hypercube and the Seifert State](chapters/the-link-as-a-tree/the-state-hypercube-and-the-seifert-state.tex) (L82–141) |
| B.5.4 — When is the count constant? | [The State Hypercube and the Seifert State](chapters/the-link-as-a-tree/the-state-hypercube-and-the-seifert-state.tex) (L142–185) |

### `book/appendices/notes/whale-11.tex`

| Source unit and title | Principal destination(s), source lines |
| --- | --- |
| B.6 — Signed ghosts, circle labels and the second move | [Joint Distributions of Smoothing States](chapters/the-link-as-a-tree/joint-state-distributions.tex) (L1–9) |
| B.6.1 — Two distances on the resolution cube | [Joint Distributions of Smoothing States](chapters/the-link-as-a-tree/joint-state-distributions.tex) (L10–49)<br>[The Jones Polynomial](chapters/state-sums-and-classical-invariants/the-jones-polynomial.tex) (L50–58) |
| B.6.2 — The Jones state sum in ghost coordinates | [The Jones Polynomial](chapters/state-sums-and-classical-invariants/the-jones-polynomial.tex) (L59–106) |
| B.6.3 — A relative orientation label on the sphere | [Checkerboard Smoothings](chapters/the-link-as-a-tree/checkerboard-smoothings.tex) (L107–143)<br>[Collision Indicators and Phase Propagation](chapters/decorated-states-and-reconstruction/collision-indicators-and-phase-propagation.tex) (L144–154) |
| B.6.4 — The circle created by a second move | [R2 and Smoothing](chapters/requirements-for-link-invariants/r2-and-smoothing.tex) (L155–198) |
| B.6.5 — What the linear two-strand model forces | [The Loop Value](chapters/state-sums-and-classical-invariants/the-loop-value.tex) (L199–256) |

### `book/appendices/notes/whale-12.tex`

| Source unit and title | Principal destination(s), source lines |
| --- | --- |
| B.7 — Cutting a knot and finding the unit | [Composition and Gluing](chapters/tangles-traces-and-locality/composition-and-gluing.tex) (L1–8) |
| B.7.1 — Two disks on the sphere | [Tangles and Boundary Data](chapters/tangles-traces-and-locality/tangles-and-boundary-data.tex) (L9–28) |
| B.7.2 — One marked arc | [Closure](chapters/tangles-traces-and-locality/closure.tex) (L29–62)<br>[Composition and Gluing](chapters/tangles-traces-and-locality/composition-and-gluing.tex) (L63–79) |
| B.7.3 — Three operations at one curl | [Composition and Gluing](chapters/tangles-traces-and-locality/composition-and-gluing.tex) (L80–116)<br>[Analysis of R1](chapters/requirements-for-link-invariants/analysis-of-r1.tex) (L117–148)<br>[Composition and Gluing](chapters/tangles-traces-and-locality/composition-and-gluing.tex) (L149–168) |

### `book/appendices/notes/whale-13.tex`

| Source unit and title | Principal destination(s), source lines |
| --- | --- |
| B.8 — What a redundant union remembers | [Smoothing and the Dual](chapters/the-link-as-a-tree/smoothing-and-the-dual.tex) (L1–9) |
| B.8.1 — Two graphs on one leaf | [Smoothing and the Dual](chapters/the-link-as-a-tree/smoothing-and-the-dual.tex) (L10–37) |
| B.8.2 — Permanent names for the regions | [Smoothing and the Dual](chapters/the-link-as-a-tree/smoothing-and-the-dual.tex) (L38–73) |
| B.8.3 — Recovering the tree without a circle walk | [Smoothing and the Dual](chapters/the-link-as-a-tree/smoothing-and-the-dual.tex) (L74–117) |
| B.8.4 — The number of boundary circles of one region | [Smoothing and the Dual](chapters/the-link-as-a-tree/smoothing-and-the-dual.tex) (L118–173) |
| B.8.5 — Reading containment and direction | [Smoothing and the Dual](chapters/the-link-as-a-tree/smoothing-and-the-dual.tex) (L174–204) |
| B.8.6 — If the source was disconnected | [Smoothing and the Dual](chapters/the-link-as-a-tree/smoothing-and-the-dual.tex) (L205–249) |

### `book/appendices/notes/whale-14.tex`

| Source unit and title | Principal destination(s), source lines |
| --- | --- |
| B.9 — Throw away the wiring | [Obstructions to Completeness](chapters/information-loss-and-distinguishing-power/obstructions-to-completeness.tex) (L1–12) |
| B.9.1 — A local statistic on the entire tree | [Obstructions to Completeness](chapters/information-loss-and-distinguishing-power/obstructions-to-completeness.tex) (L13–39) |
| B.9.2 — A comparison diagram built from the source | [Obstructions to Completeness](chapters/information-loss-and-distinguishing-power/obstructions-to-completeness.tex) (L40–74) |
| B.9.3 — The obstruction for all classical links | [Obstructions to Completeness](chapters/information-loss-and-distinguishing-power/obstructions-to-completeness.tex) (L75–127) |
| B.9.4 — An arrow remembers which side it came from | [Checkerboard Smoothings](chapters/the-link-as-a-tree/checkerboard-smoothings.tex) (L128–163)<br>[What Survives Smoothing?](chapters/decorated-states-and-reconstruction/what-survives-smoothing.tex) (L164–172) |

### `book/appendices/notes/whale-15.tex`

| Source unit and title | Principal destination(s), source lines |
| --- | --- |
| B.10 — Resolve the exterior first | [Exterior Contexts](chapters/tangles-traces-and-locality/exterior-contexts.tex) (L1–13) |
| B.10.1 — A finite list of boundary matchings | [Boundary Matchings](chapters/tangles-traces-and-locality/boundary-matchings.tex) (L14–45) |
| B.10.2 — The boundary term in collision balance | [Orientation Collisions on Open Strands](chapters/tangles-traces-and-locality/orientation-collisions-on-open-strands.tex) (L46–67) |
| B.10.3 — A closure table for six ends | [Closure](chapters/tangles-traces-and-locality/closure.tex) (L68–113) |
| B.10.4 — Closing a distribution | [Closure](chapters/tangles-traces-and-locality/closure.tex) (L114–148) |
| B.10.5 — A sufficient local test for closed invariance | [Exterior Contexts](chapters/tangles-traces-and-locality/exterior-contexts.tex) (L149–174)<br>[Twist Equivariance](chapters/framing-writhe-and-normalization/twist-equivariance.tex) (L175–187)<br>[Exterior Contexts](chapters/tangles-traces-and-locality/exterior-contexts.tex) (L188–196) |

### `book/appendices/notes/whale-16.tex`

| Source unit and title | Principal destination(s), source lines |
| --- | --- |
| B.11 — A crossing becomes a pair of places | [Joints and Original Darts](chapters/decorated-states-and-reconstruction/joints-and-original-darts.tex) (L1–16) |
| B.11.1 — The two readings of a curl | [Analysis of R1](chapters/requirements-for-link-invariants/analysis-of-r1.tex) (L17–44) |
| B.11.2 — Two kinds of adjacency | [Joints and Original Darts](chapters/decorated-states-and-reconstruction/joints-and-original-darts.tex) (L45–71) |
| B.11.3 — One local bit in place of port numbers | [Reconstruction of Oriented Diagrams](chapters/decorated-states-and-reconstruction/reconstruction-of-oriented-diagrams.tex) (L72–165) |
| B.11.4 — What is being inverted? | [An Inventory of Retained Information](chapters/decorated-states-and-reconstruction/an-inventory-of-retained-information.tex) (L166–187) |

### `book/appendices/notes/whale-17.tex`

| Source unit and title | Principal destination(s), source lines |
| --- | --- |
| B.12 — Painting the strands | [Research Directions](chapters/information-loss-and-distinguishing-power/research-directions.tex) (L1–8) |
| B.12.1 — One color per original edge | [Joints and Original Darts](chapters/decorated-states-and-reconstruction/joints-and-original-darts.tex) (L9–53) |
| B.12.2 — One color per Wirtinger arc | [An Inventory of Retained Information](chapters/decorated-states-and-reconstruction/an-inventory-of-retained-information.tex) (L54–77) |
| B.12.3 — Two colors on the sides of a ribbon | [Framing](chapters/framing-writhe-and-normalization/framing.tex) (L78–156) |
| B.12.4 — A first tensor experiment | [State Sums](chapters/state-sums-and-classical-invariants/state-sums.tex) (L157–212) |

### `book/appendices/notes/whale-18.tex`

| Source unit and title | Principal destination(s), source lines |
| --- | --- |
| B.13 — From any leaf back to the Gauss code | [Reconstruction of Oriented Diagrams](chapters/decorated-states-and-reconstruction/reconstruction-of-oriented-diagrams.tex) (L1–14) |
| B.13.1 — A circle can be set aside as soon as it closes | [Generated and Inherited Circles](chapters/decorated-states-and-reconstruction/generated-and-inherited-circles.tex) (L15–48)<br>[Counting Joints and Darts](chapters/decorated-states-and-reconstruction/counting-joints-and-darts.tex) (L49–57) |
| B.13.2 — Three relations, two walks | [Directed Traversal Cycles](chapters/decorated-states-and-reconstruction/directed-traversal-cycles.tex) (L58–82) |
| B.13.3 — Where does the orientation bit come from? | [Reconstruction of Orientation](chapters/decorated-states-and-reconstruction/reconstruction-of-orientation.tex) (L83–127) |
| B.13.4 — The decoder | [Reconstruction of Oriented Diagrams](chapters/decorated-states-and-reconstruction/reconstruction-of-oriented-diagrams.tex) (L128–175) |
| B.13.5 — A three-circle reading of a one-component knot | [Reconstruction of Oriented Diagrams](chapters/decorated-states-and-reconstruction/reconstruction-of-oriented-diagrams.tex) (L176–211) |
| B.13.6 — The exceptional leaf depends on the encoding | [Collision Indicators and Phase Propagation](chapters/decorated-states-and-reconstruction/collision-indicators-and-phase-propagation.tex) (L212–247) |
| B.13.7 — Recovering plane rotation | [Rotation Number and Whitney Degree](chapters/framing-writhe-and-normalization/rotation-number-and-whitney-degree.tex) (L248–266)<br>[Reconstruction of Oriented Diagrams](chapters/decorated-states-and-reconstruction/reconstruction-of-oriented-diagrams.tex) (L267–277) |

### `book/appendices/notes/whale-19.tex`

| Source unit and title | Principal destination(s), source lines |
| --- | --- |
| B.14 — The invisible seam | [What Survives Smoothing?](chapters/decorated-states-and-reconstruction/what-survives-smoothing.tex) (L1–13) |
| B.14.1 — Which map is injective? | [Injectivity of Decorated Smoothing](chapters/decorated-states-and-reconstruction/injectivity-of-decorated-smoothing.tex) (L14–40)<br>[Reconstruction of the Underlying Universe](chapters/decorated-states-and-reconstruction/reconstruction-of-the-underlying-universe.tex) (L41–51) |
| B.14.2 — Which circles are monochromatic? | [Joints and Original Darts](chapters/decorated-states-and-reconstruction/joints-and-original-darts.tex) (L52–103) |
| B.14.3 — A false positive with three crossings | [Joints and Original Darts](chapters/decorated-states-and-reconstruction/joints-and-original-darts.tex) (L104–128) |
| B.14.4 — Recognizing a curl in either child | [Reconstruction of the Underlying Universe](chapters/decorated-states-and-reconstruction/reconstruction-of-the-underlying-universe.tex) (L129–165) |
| B.14.5 — Erasing a certified curl | [Reconstruction of the Underlying Universe](chapters/decorated-states-and-reconstruction/reconstruction-of-the-underlying-universe.tex) (L166–209) |
| B.14.6 — The algebraic price of forgetting | [Analysis of R1](chapters/requirements-for-link-invariants/analysis-of-r1.tex) (L210–229)<br>[Obstructions to Completeness](chapters/information-loss-and-distinguishing-power/obstructions-to-completeness.tex) (L230–245) |
| B.14.7 — Which equivalence remains to be found? | [What an Invariant Must Satisfy](chapters/requirements-for-link-invariants/what-an-invariant-must-satisfy.tex) (L246–275) |

### `book/appendices/notes/whale-20.tex`

| Source unit and title | Principal destination(s), source lines |
| --- | --- |
| B.15 — Which face did we lose? | [An Inventory of Retained Information](chapters/decorated-states-and-reconstruction/an-inventory-of-retained-information.tex) (L1–13) |
| B.15.1 — An arrow at the starting point | [Collision Indicators and Phase Propagation](chapters/decorated-states-and-reconstruction/collision-indicators-and-phase-propagation.tex) (L14–71) |
| B.15.2 — The exterior as a vector of circle senses | [Writhe and Rotation Equivariance](chapters/framing-writhe-and-normalization/writhe-and-rotation-equivariance.tex) (L72–111) |
| B.15.3 — Would the other leaves help? | [An Inventory of Retained Information](chapters/decorated-states-and-reconstruction/an-inventory-of-retained-information.tex) (L112–134)<br>[Reconstruction of Oriented Diagrams](chapters/decorated-states-and-reconstruction/reconstruction-of-oriented-diagrams.tex) (L135–159)<br>[Computational Comparisons](chapters/information-loss-and-distinguishing-power/computational-comparisons.tex) (L160–170) |
| B.16 — Which face did we lose? | [An Inventory of Retained Information](chapters/decorated-states-and-reconstruction/an-inventory-of-retained-information.tex) (L171–183) — duplicate of B.15 |
| B.16.1 — An arrow at the starting point | [Collision Indicators and Phase Propagation](chapters/decorated-states-and-reconstruction/collision-indicators-and-phase-propagation.tex) (L184–241) — duplicate of B.15.1 |
| B.16.2 — The exterior as a vector of circle senses | [Writhe and Rotation Equivariance](chapters/framing-writhe-and-normalization/writhe-and-rotation-equivariance.tex) (L242–281) — duplicate of B.15.2 |
| B.16.3 — Would the other leaves help? | [An Inventory of Retained Information](chapters/decorated-states-and-reconstruction/an-inventory-of-retained-information.tex) (L282–304) — duplicate of B.15.3<br>[Reconstruction of Oriented Diagrams](chapters/decorated-states-and-reconstruction/reconstruction-of-oriented-diagrams.tex) (L305–329) — duplicate of B.15.3<br>[Computational Comparisons](chapters/information-loss-and-distinguishing-power/computational-comparisons.tex) (L330–340) — duplicate of B.15.3 |

### `book/appendices/notes/whale-21.tex`

| Source unit and title | Principal destination(s), source lines |
| --- | --- |
| B.17 — What may the primitive see? | [Primitive Evaluations](chapters/the-algebra-of-smoothing/primitive-evaluations.tex) (L1–9) |
| B.17.1 — Changing the domain | [Primitive Evaluations](chapters/the-algebra-of-smoothing/primitive-evaluations.tex) (L10–39) |
| B.17.2 — A universal construction with very little to teach us | [Primitive Discrimination and Invariant Discrimination](chapters/the-algebra-of-smoothing/primitive-discrimination-and-invariant-discrimination.tex) (L40–56) |
| B.17.3 — Separate the observation from its value | [Representations, Observations and Evaluations](chapters/information-loss-and-distinguishing-power/representations-observations-and-evaluations.tex) (L57–87)<br>[Obstructions to Completeness](chapters/information-loss-and-distinguishing-power/obstructions-to-completeness.tex) (L88–103) |
| B.17.4 — What a finer observation buys us | [Primitive Discrimination and Invariant Discrimination](chapters/the-algebra-of-smoothing/primitive-discrimination-and-invariant-discrimination.tex) (L104–118) |

## Remaining disposition

No research text is left unassigned and no source text was retired. The only
deduplication was the exact repeated B.15/B.16 material. Future revision should
consult each destination's comments before integrating its staged passages;
this dispatch neither resolves the flagged mathematical issues nor adopts
research claims as manuscript axioms.
