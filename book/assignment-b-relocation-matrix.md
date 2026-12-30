# Assignment B.1 — Chapter X relocation matrix

## Scope and recommendation

Assessment only. The [Assignment A report](assignment-a-report.md) was read first.
All 34 direct Chapter X section inputs, their three nested exposition inputs,
included figures, seven destination wrappers and 88 placeholders were inspected.
No LaTeX source, convention, Lean file, asset or script was edited. No build,
commit or push was run. This report is the only output file.

Numbers X.1–X.34 below refer to current wrapper order, not future numbering.
Preserve existing mathematical labels by default. Statements, hypotheses, proofs
and evidence qualifications travel together. A destination heading does not
establish that the corresponding mathematics is complete.

Recommended responsibilities:

- **X:** question/domain/register; move requirements; mirror qualifications;
  conditional equations; geometric R1/R2/R3 analyses; generating schemas; open
  joint-sensitive comparisons and evidence.
- **VIII:** tangles/traces, ends, traversal, boundary matching, composition,
  exterior substitution and geometric local move support.
- **IX:** recursive folds, primitives, interchange, mediality, conditional
  identity/division arguments and affine state sums.
- **XI:** regular/ambient isotopy, writhe/rotation and permutation normalization.
- **XII:** matching-valued sums, bracket computations, normalization, Tait
  dictionary and linking number.
- **XIII:** observations/discrimination, closure dependence, circle deletion,
  mutation and augmented records.
- **V:** representation fragments only. 
**VII:** examples and pointers, not a
  purported completed reconstruction theory.

Work classes: **M**, mechanical ownership/input changes retaining content;
**E**, editorial organization/transitions/consolidation; **J**, mathematical
conventions, hypotheses or new arguments. Intact moves usually need M plus
short E. Splits are E. Flagged mathematical issues are J and remain unresolved.

The numbered matrix below is accompanied by a source/reference inventory and
an exact destination-file coverage table. Together they specify each source's
current title/path/label, destination, prerequisites, dependencies, transitions,
overlap, treatment and incidental issues. Subsection line numbers in the
inventory are navigation aids for this checkout, not permanent identifiers.

## Convention and scope hold points

**C1 — fixed ports versus signed A/B (J).** Repository guidance fixes A =
adjacentB, pairing (3,0)/(1,2), and B = adjacentA, pairing (3,2)/(0,1),
independently of overpass. X.20 explicitly assumes the signed Gauss-smoother
rule “A=P at positive, A=R at negative”; X.11/21–23/29/32 depend on this or
related branch-exchange assertions. X.10's crossing-switch argument assumes
complementary states have corresponding geometric pairings, which is not
automatic for fixed overpass-independent port labels. An explicit frame/weight
bridge may relate the settings, but relocation does not supply one. Keep I/E
connectivity, P/R compatibility, A/B instructions and checkerboard channels
distinct. Do not repair or propagate a convention through a mechanical move.

**C2 — sources, observations and folds (E/J).** A decorated leaf is not the new
move-target source simply because unmarked curves agree. Compressed observation
q forgets located compatible/collision joints. Arbitrary F, uniform-star folds
and crossing-indexed kappa folds have different hypotheses. A geometric identity
arc supplies no identity for star. Local scalar equality needs substitution
before it can be used in every exterior.

**C3 — boundaries and traversal (E/J).** Disk-relative entering/leaving and the
implementation's vertex-relative incoming have opposite boundary readings.
Clockwise labels cannot be identified with Fin indices without the bridge.
Traversal reversal changes prime notation; inherited-arrow reversal changes the
oriented object. Relabelled boundary symmetry is not fixed-boundary equivalence.
An interior R1 preserves boundary pairing.

**C4 — circles and collision scope (E/J).** Original dart-free free circles
differ from generated edge circles. Compatible joints remain when collision
count is zero. If source circles carry inherited collision decorations,
statements about “all collisions” or zero free-circle counts need scope: the
generated-joint binomial law does not count arbitrary inherited decorations.
Clean means collision-free, not original. A selected local face orbit alone
does not place disconnected components or establish containment. Count records
are not complete joint records.

**C5 — R1, plane model and evidence (E/J).** The earlier
`knots-and-links/reidemeister-moves.tex` calls Polyak's selected pair “one curl
of each handedness,” while X.11/28 explicitly say both selected additions are
positive with opposite rotation changes. Flag separately, without editing IV.
X.14's figure-eight “two faces” wording needs a bounded-face qualification.
X.17's sentence identifying opposite loop/outward ports conflicts with the
preceding passages; check the inverse algorithm's isolated one-crossing
component case before generalization. Classical citations, conditional text
proofs, finite experiments and Lean results have different scopes. Trigon
recognition and general fixed-boundary decorated R3 remain open.

## Section-by-section recommendations

### X.1 — The Question

**Keep in X**, intact except its roadmap. Prerequisites: IV oriented diagrams,
VI trees, VIII boundary types and IX arbitrary-functional versus fold distinction.
Its X.8/15 references become backward links to IX; state sums become an optional
XII example. The three paragraphs about structure, mirroring and component
arrangement should point to IX.1–2, the retained X reflection section and
VIII.9/XIII.7. No placeholder replaces this question. Rewrite “the last item is
suspended” after moving its target. Reflection has C1 scope; keep the general
domain broader than the adopted magma hypothesis. **E.**

### X.2 — A Register of Requirements

**Keep in X**, after domain/requirements, as a synthesis rather than the first
definition of its symbols. It needs VIII traversal/boundaries, IX recursion and
X's conditional R1/R2 equations. “Names for particular traces and values”
depends on X.11/18; either place after those examples or mark as a notation
preview. Its last paragraph becomes forward guidance to XI/XIII. No placeholder
has this function. Preserve assumption/requirement/consequence distinctions,
common-C qualifications and actual operand ordering (C1/C2). **E.**

### X.3 — Three Spaces

**Keep in X**, immediately after The Question. XIII.1 should cite its
diagram → tree → value diagram and introduce observation/forgetting as an
additional layer, not absorb this section. It needs IV/VI/VIII objects and X.1's
F; X.4 consumes its three-compositions distinction. IX's extra fold structure is
not an automatic compatibility law. Update chapter-local scope prose. Keep
geometric, tree and value compositions separate (C2). **E, small.**

### X.4 — Working Locally

**Split:** geometric setup and complete “Fixed ports and variable angles”
subsection → **VIII.1 Tangles and Boundary Data**; exterior-obligation paragraph
→ **VIII.11 Exterior Contexts**. Keep a short local-to-global motivation in X;
place the Polyak paragraph with X.24. Prerequisites: disk embeddings, oriented
ends, IV moves, smooth/PL representatives and isotopy extension. Move X.18's
incidence proposition before the angle discussion citing it. VIII must not
depend on X's invariant theory. Replace “the chapter works locally” by a
definition-level explanation. Avoid duplicating VIII.13. Preserve positions,
tangents and collar distinctions (C3). **E.**

### X.5 — The Ends of a Trace

**Split at its three child inputs:** Endpoint Notation → **VIII.5 Decorated
Ends**; Collision Notation → **VIII.7 Orientation Collisions on Open Strands**;
Collision Count → VIII.7 through the colour-word proposition. Whole-leaf,
binomial and weak-composition paragraphs beginning at the reference to
`thm:depth-collision-distribution` → **XIII.5 Collision Distributions**. Final
nesting/matching paragraph becomes VIII.8/XIII.7 pointers. Keep the old section
anchor at the decorated-ends opening. It needs VI zero-or-two, alternation and
equal-colour theorems; its R1 display belongs beside X.11 or as an optional
forward example. Wrapper says two subsections but inputs three. Free-circle
zero-count claim needs C4 scope. **E/J for that qualification.**

### X.6 — Traversal Reversal

**Move intact → VIII.6 Traversal Reversal.** It needs VIII.5 primes; X's register
consumes the requirement. The proposed anti-involution depends on VIII.9
composition and remains a candidate. VII.5 can cite this open-word example but
still needs cyclic joint starting-point/direction treatment. Clarify shorthand
for evaluation of traces versus F on trees. Traversal reversal is not arrow
reversal (C2/C3). **M plus small E.**

### X.7 — The Geometric Identity

**Move → VIII.9 Composition and Gluing.** Keep the warning against inferring a
star identity there and cite it from IX.12, without copying the argument. It
needs typed ends, ordinary isotopy and composition; the isolated-circle
comparison must not be prerequisite to defining an identity arc. X.12/IX.12
consume the warning. Introduce composition/re-marking before its unit; turn the
state-sum dependency into an optional XII pointer. Scope equality to the stated
ordinary tangle geometry (C2). **M/E.**

### X.8 — The Recursive Hypothesis

**Move → IX.1 Magmas and Binary Tree Evaluations**, retaining its anchor at the
uniform-operation specialization. Consolidate its short definition with X.15
eventually. It needs VI ordered trees, not moves. X.1 adopts it by reference;
IX.2 receives primitive values. Replace “for the remainder of this
investigation” by scope to the common-star case, with general kappa defined
first. Mirror blindness is a later application, not support for the definition
(C2). **M/E.**

### X.9 — Primitive Values

**Move essentially intact → IX.2 Primitive Evaluations**, including “The algebra
of terms.” It needs VI terminal decorated traces and IX.1 recursion; X.12 and
circle topology are later applications, not prerequisites. IX's affine theorem
uses its leaf map. Preserve naming-f versus constructing-F and realized versus
universal equations. IX.9 gains a useful caveat, not a realizability theorem.
Rewrite the chapter programme sentence and clarify T(D) on complete traces
without forgetting their source (C2). **M/E.**

### X.10 — Reflection, Orientation and Crossing Switches

**Keep in X**, after recalling recursion. Retain conditional proposition/proof;
XIII.8 cites its retained-source qualification. It needs V/VIII orientation
distinctions, IX uniform folds and mirror/switch operations. Jones references
are optional forward examples to XII. The complementary-state claim under
crossing switching is a C1 hold point under fixed overpass-independent labels.
Do not promote this to an unconditional chirality theorem or silently alter
its proof during relocation. **E; J before any convention repair.**

### X.11 — Analysis of R1

**Keep in X**, beside X.17 geometry. Consolidate repeated introduction/notation
later, retaining geometric-child versus leaf-value distinctions. It needs VIII
ends/collisions, IX uniform folds and X.17. Its reference to XIII's extreme-leaf
theorem as a convention creates a backward prerequisite: a separate local
adapter should support the calculation, not the late observational theorem.
XI correction is a forward comparison. Preserve C_a/C_b versus common C and
distinguish isolated r_-/r_+ pictures from Polyak generators (C1/C5). **E/J.**

### X.12 — Principal Result

**Split:** inverse-uniqueness proposition/proof, corollary and “The local form”
→ **IX.12 Identities, Inverses and Cancellation**, as conditional algebra. Keep
a consequence in X. Final “What the algebra cannot be asked for” remark →
**XI.1**, alongside X.14's ordinary-circle topology, with later consolidation.
Algebra requires four constants/two assumed equations, not a future proof of
R1. IX.12's general identities from X.19 precede this example. Keep hypotheses,
source-sensitive exception and proofs intact. Replace vague visible title
eventually, retaining label. Separation of decorated values is not separation
of ordinary unknots (C2/C5). **E.**

### X.13 — What an Invariant Must Satisfy

**Keep in X** as its central move-requirement definition, after domain and before
calculations. It needs IV Reidemeister theorem, VIII locality/substitution and
IX optional folds. X.24 reduces the list; XI/XII are applications. No placeholder
replaces it. Rewrite “rest of the chapter … in order” after reorganizing, and
keep the framing caveat short/forward-looking. Preserve incoming references
from IV. Its endpoint/state-sum/general-tree distinction remains essential
(C2). **E.**

### X.14 — The Orientation of an Isolated Circle

**Split at named boundaries:** opening, Names, R1-equivalence definition,
two-move lemma/proof/corollary → **XI.1 Regular and Ambient Isotopy**, retaining
section anchor. “Why R1 is indispensable,” rotation definition/per-move remark
→ **XI.4 Rotation Number and Whitney Degree**, summarized in XI.5. “Which model”
supplies a qualification in **V.10 Exterior Faces and Plane Diagrams**, or a XI
remark cited there. “Recording a direction in the code” → **V.12 Crossing-Free
Components**, linked from V.11. Needs smooth immersion for rotation and marked
exterior for plane comparisons. Keep the geometric proof unit together; IX's
conditional algebra must not depend on it. V gets representation facts, not
late invariant theory. Bounded-face/sphere scope is C5. **E/J.**

### X.15 — Recursive Tree Functionals

**Split at seven subsections:** Object and What is not assumed → **IX.1**;
Order of smoothing, with interchange and position-independence proofs →
**IX.4 Commuting Resolutions**; **IX.6 Permutations of Smoothing Order** presents
adjacent-transposition interpretation without repeating proof. Domain:
smoothings, not channels → **IX.3 Resolution Operators** as setup. The question,
compatibility/preclusion → **X**. Two candidate statements/three counts →
**XIII.3**, retaining R1 hypotheses. Replace final scope subsection by local
notes. Needs VI state cube, trace-rooted domain/common continuation order; do
not cancel arbitrary operations above a square. Keep section anchor at IX.1
general definition and fine-grained anchors with statements. IX.7–9 necessity,
orbits and realizability are not thereby solved (C1/C2). **E.**

### X.16 — Tangles and Tangle Traces

**Split:** first definition → **VIII.1**; source geometry/figure/types →
**VIII.2 Tangle Diagrams**; retained choices/joints/implementation →
**VIII.3 Tangle Traces**; open/closed/free/edge and graph/strand distinctions →
**VIII.4**; pairing paragraph → **VIII.8 Boundary Matchings**; final exterior
paragraph → **VIII.11**. Keep sec:tangles at opening. Needs IV crossings and VI
darts/pairings. Define connectivity before counts. Write connected exposition,
not isolated sentences beneath six headings. Exterior paragraph is not gluing
implementation. DecoratedTrace.collisionJoints is a stale-name candidate, not
verified against Lean here. Preserve toClosedTrace limitation (C3/C4). **E.**

### X.17 — R1 and Smoothing

**Keep geometric core in X:** local picture, pre-image recovery, retained data,
caveats, checks and Lean scope. VII may cite an example, not claim general
reconstruction. **Move bracket-factor subsection and unknot example → XII.4**
R1 defect, linked to XI.7–8. Geometry needs VI alpha/epsilon and VIII support;
bracket needs XII.1–3. Keep figure/listing with geometry and example label with
example. Opening “one child is the diagram we started with” needs the theorem's
unmarked-curve qualification. Opposite-port sentence and isolated-component
inverse case are C5 flags; don't fix them mechanically. **E/J.**

### X.18 — R2 and Smoothing

**Keep most in X:** collision/connectivity analysis, two trees, boundary
comparison, parenthesized equations, invariance definition and scope/evidence.
Move **incidence-orientation proposition/proof → VIII.1**. Move **Leaf state
sums, equations and unlink example → XII.4**. Tait and bracket-outcome paragraphs
become forward pointers. Needs VI collisions, VIII boundary types, IX fold and
generic fixed-point algebra; matching module precedes extracted skein proof.
Keep R/P display order versus A/B operands, q versus full states and II versus
PP. SHARK is not a new target source. Port adapter remains unresolved; preserve
all numbered equations (C1/C2/C3). **E/J.**

### X.19 — The Algebra of Recursive Evaluation

**Split by subsections:** identities, fixed points and division → **IX.12**;
mediality → **IX.5**, universal sufficiency seeds IX.7 and realized-input caution
IX.9. Mod-five example → IX.5, **not IX.11 Strictly Nonmedial Example**. Existing
construction/affine case → **IX.13 Affine Operations and State Sums**, preserving
constant/classification hypotheses. Root-versus-leaf → **IX.14 Primitive
Discrimination and Invariant Discrimination**. Needs magmas/interchange;
introduce R1/R2 equations abstractly, interpret in X. Put section anchor at IX
algebra overview, preferably IX.5, and finer anchors with content. Broad links
need review. Mediality does not force Jones; precedent is not necessity (C2).
**E.**

### X.20 — What Does a Numerical Smoothing Tree Remember?

**Split:** definition/barrier → **XIII.1 Representations, Observations and
Evaluations**, continuing into XIII.2; Reading crossing count and writhe →
**XIII.3**, intact. Keep section anchor with definition and sec:wt-writhe with
theorem. Needs VI collision increments, VIII component scope, IX fold only for
its special consequence. Define q's generated/inherited scope and c's open/closed
scope. Signed formula is not automatically fixed-port labeling. X.11/21/29 must
not use this late theorem as their foundational convention (C1/C4). **E/J.**

### X.21 — R3 and Smoothing

**Keep in X:** local picture, marked trigon/conjecture, joint-sensitive
qualifications/problem, retained data and caveats. **Two families/table/graded
algebra and Cancellation → XII.4**, with braid/cyclic scope. **Trace codes →
VIII.3** as optional worked example, or leave with XII.4 until earlier syntax
exists. Tait view points to XII.7. Needs VIII six-port/code, IX folds, X.24
generating routes and XII.1–3 for algebra. Keep main section anchor in X and
fine-grained anchors with content. Trigon remains conjectural. “Trace has no
sense to write” needs scope; lack of coherent orientation does not erase every
traversal datum. No decorated-family equivalence follows (C1/C2). **E/J.**

### X.22 — Cyclic R3 States and Their Exteriors

**Move primarily → XIII.7 Containment and Exterior Dependence**, retaining both
subsections together initially. VIII.10–11 and X cyclic R3 point forward rather
than copy tables. Needs VIII matchings/gluing, XIII numerical observation/barrier
and X cyclic-versus-braid distinction. Closing uses alternating matching cycles
plus separate circles; OCI is cited classical evidence. Replace “We now give”
by standalone setup. P/R table is independent of its signed A/B conversion;
half-turn includes relabelling and arrow reversal, not fixed-boundary equality.
Move both figures/tables/citations together (C1/C3). **M/E.**

### X.23 — The Cost of Discarding a Circle

**Opening and trefoil obstruction/proof → XIII.4**, intact. Split at **A
containment tree at each leaf → XIII.7**, with complete subsection, figure and
curl experiment, before cyclic closure example. Needs XIII observation, X R1
hypothesis, VI dual/nesting result and specified plane placement. Trefoil proof
uses corresponding addresses and nonempty closed singleton evaluation. Replace
“above” with named examples. Containment is lossy, not reconstructed placement.
Clean is collision-free, not original; keep signed branch/direction scope
(C1/C4). **E/J.**

### X.24 — Minimal Generating Sets of Oriented Moves

**Keep intact in X**, before detailed verification. VIII.13 cites it, not its
whole catalogue. Needs IV schemas, VIII support/substitution, X every-site
requirements. Two economies points forward to X geometry/XII verification;
XI normalization relies on it. Preserve citations and schema names. Keep
minimal versus minimum-size and isolated tests versus every-context schemas
distinct. IV handedness inconsistency and table caption suggesting all
generating sets use four moves are incidental C5 flags. **E; J if corrected.**

### X.25 — Reidemeister Moves for Tangles

**Split:** typed geometry and geometric R1/R2/R3 support → **VIII.13**;
Local equality in context, substitution and collision additivity → **VIII.11**.
Keep evaluation requirements/joint-sensitive R3 and evaluation questions in X,
eventually alongside corresponding moves. Main section anchor follows VIII.13;
rem:tangle-requirement stays with X's evaluation discussion. Needs VIII.1–10;
ordinary moves use IV, not bracket algebra. Replace “three sections before.”
Explain different-source replacements, preserve interior-R1 pairing and seam
hypotheses. Keep historical prob:substitution key (C2/C3/C4). **E.**

### X.26 — Linking Number

**Move intact → XII.9 Linking Number**, largely filling it. Keep a sentence in
X as an invariant needing no R1 correction. Needs IV signs/components, planar
intersection parity or prior theorem citation and X move requirements. Replace
“first example” if misleading. Preserve mathematical inclusion of crossing-free
components despite dart-based interface limitations; retain planarity/distinct
component hypotheses and classical-versus-formal status. No additional issue
found. **M plus small E.**

### X.27 — The Tait-Graph Dictionary

**Move intact → XII.7**, largely filling it. Formula seeds XII.8 but is not a
Tutte definition/derivation. Needs VI checkerboard/Tait circle formula, X local
configurations and XII weights; R2/R3 references become backward pointers.
Specify channel inclusion independently of A/B and oriented sign. Preserve
connected-plane hypothesis; graph pattern alone does not recognize a move site.
XII.8 still needs exposition. **M plus small E.**

### X.28 — Framing, Writhe and Normalization

**Split:** regular/ambient distinction → **XI.1**; writhe → **XI.3**; effects →
**XI.5**; permutation action/hypotheses → **XI.6–7**; normalization proposition
and proof → **XI.8**. Keep theorem/proof contiguous, section anchor at XI
overview. Bracket specialization/implementation → **XII.5**, citing XI.8.
Needs X requirements/Polyak, permutation integer powers and writhe changes.
Preserve bijective T, common action for actual positive generators and every
exterior. One permutation is not a general action/correspondence theorem;
XI.2 and XI.9–12 remain incomplete (C1/C5). **E/J for extensions.**

### X.29 — Numerical Trees and Writhe Correction

**Split by subsections:** curl/bigon equations and normalized-bracket recovery
proposition/proof → **XIII.8 Primitive Values and Normalized Values**. Complex
specializations stays there or → XIII.11 only with a defined comparison
protocol. XII.6 refers forward after defining Jones independently. Needs XIII
count record/signed theorem, XI normalization, XII bracket/Jones and IX ordered
operation. Thus XI.12 Collision Parity is not its primary home: pair-count
minima are not parity. Preserve nonempty closed domain and restricted, not
universal, medial/order claims. Inherits C1. **E/J.**

### X.30 — The State Sum

**Move intact → XII.1 State Sums**, substantially filling matching-module
construction. Elementary relations stay there or move to XII.2 without copying.
Needs VIII matchings/gluing/exteriors, IX fold/order and coefficient ring;
XI normalization and X requirements precede it. Preserve explicit forgetting,
open delta^q versus nonempty closed delta^(q-1) and module equality versus
arbitrary scalar equality. Bracket pointers become local forward references
(C2/C4). **M plus small E.**

### X.31 — An Example: The Kauffman Bracket Polynomial

**Split at stages, preserving eight-product pedagogy:** elementary tangles and
Weights → **XII.2**; Subtraction and Using identities → **XII.4**; Circle factor
→ **XII.3**; second move and final scope/evidence → XII.4. Normalization/Jones
sentences point to XII.5–6. Needs matching module, X generators and XI theorem.
XII.3 now precedes its derivation in XII.4: preview parameter/relation then prove
later, or keep derivation contiguous in XII.4. Author choice needed. Consolidate
overlap with moved X.18/21 only later, preserving every equation/table/figure
key once. Units/free basis, braid-generator and forgetting scope stay attached
(C1/C2). **E/J.**

### X.32 — Two Obstructions to Completeness

**Split at Conway mutation:** reversal proposition/proof → **XIII.10**;
mutation setup/lemmas/theorem/proof → **XIII.9**; final incompleteness corollary
and interpretation → XIII.10. Main section anchor follows mutation; reversal
keeps its own key. Needs numerical trees, VIII closure matchings, classical
noninvertible/mutant examples and transported schedule. XIII.9 needs a short
setup from XIII.1, not future XIII.10. Retain knot-only observation scope and
unlabelled lemmas/proofs. Mutation's double A/B exchange is C1-sensitive. **E/J.**

### X.33 — Keeping the Individual Circles

**Split at four subsections:** Moving a collision pair → **XIII.5**; Augmented
arithmetic record → **XIII.6**; Necessary distinction → **XIII.8**; Next
comparison/open problem → **XIII.11**, cited by XIII.12. Section anchor stays
with record. Needs earlier XIII observation/distributions, VI nesting/placement,
XII linking number and XI normalization; experiment needs XIII.9. Define eta
briefly before forward XIII.7 reference. Keep positive rational encoding for
negative linking number. c=p+h+m assumes directions on all clean circles;
record is not full joint/multiset data. Experiment is open (C4). **E/J.**

### X.34 — What the Checks Establish

**Keep in X**, shortened to its retained requirements/analyses. Numerical status
paragraph → **XIII.11–12**; attach algebra evidence to IX examples and bracket
evidence to XII.4 without copying the entire table. Dependencies are status
pointers, not proof premises. Replace ownership/“this chapter” claims; verify
API names during later evidence maintenance. Do not upgrade trigon recognition,
decorated R3 or adapter merely because prose moved or compiled. **E.**

## What remains in Chapter X

Retain X.1–3/13 opening, with X.2 positioned where symbols are introduced;
X.10–11 and geometric/requirement cores of X.17–18/21; X.24 generators;
X.34 requirements/status; compatibility/preclusion from X.15 and evaluation
questions from X.25. Keep a compact circle/conditional-algebra consequence
pointing to IX/XI. These are content recommendations, not a demand to preserve
34 headings. No section should be deleted merely because it overlaps a scaffold.

Suggested shorter sequence: question/domain; scope/register; generating schemas;
R1; R2; cyclic versus braid R3; exterior obligations/open decorated comparisons;
evidence. Moving algebra does not remove its hypotheses from each requirement.
Keep chap:requirements in X, including incoming IV references.

## Preservation and forward-reference rules

1. Keep old and new placeholder keys once. A new heading can carry its qualified
   key while an adjacent meaningful opening block carries its old section key.
   Subordinate labels follow actual content. Never leave an anchor on an empty
   heading merely to hide an incorrect target.
2. After splits, review broad incoming references against principal owners above;
   use existing finer keys when the intended content moved elsewhere. Preserve
   strings, not historical numbers/types. Inspect cleveref prose if an anchored
   section becomes a subsection. Historical conj:/prob: prefixes need not change.
3. IV's reidemeister-moves.tex references chap:requirements,
   sec:invariance-requirements and sec:generating-sets; retain these in X.
   VI's conditional reconstruction theorem is outside this redistribution.
4. Keep book-root-relative figure inputs, listing source/range and bibliography
   keys with content. A prose move does not authorize moving scripts/assets/Lean.
   No alias mechanism is needed. Remove old reachable inputs when moving; a
   temporary wrapper must have only one reachable inclusion.
5. VIII definitions must not depend on X/XII applications. Use IV/VI for basic
   moves/traces. Move the incidence proposition before its use in the angle
   argument. Leave full E_i trace-code examples late if basic syntax is absent.
6. IX's R1/R2 algebra examples precede X geometry: formulate conditional equations
   on named constants and interpret them later. Interchange requires no moves.
   Universal necessity/realizability are not proved by relocating its sufficiency.
7. X.11/21 referencing XIII.3 as a smoothing convention is problematic: commission
   the adapter separately or keep explicit qualifications. Later observational
   conclusions cannot supply unannounced early conventions.
8. X states general move requirements; XII proves a specialized bracket example.
   Forward examples are acceptable, circular proofs are not. XI normalization
   has a sound backward dependency on X generators and in-context hypotheses.
9. XII.3's loop value precedes XII.4's current derivation: preview delta as a
   parameter/relation and prove later, or keep derivation contiguous. XIII.6
   must briefly define eta before XIII.7. XIII.9 needs its own observation setup
   before XIII.10's reversal/incompleteness discussion.
10. Register/status forward references to XI–XIII should be labelled applications
    or later consequences, not prerequisites for the move definitions. Keep the
    augmented experiment late, after normalization, linking and mutation.

## Work that cannot be supplied by relocation alone

- VII reconstruction cannot be obtained by strengthening VI retained-alpha or
  X R1 inversion claims. Universe, over/under diagram, detached-data and plane
  reconstruction are different. Cyclic joint lists are not collision-colour
  words or prime-exponent statistics; compatible joints and darts matter.
- IX.11 needs a genuinely nonmedial example; the mod-five one is medial. IX.10
  needs a Tutte-magma definition, not a renamed bracket-magma citation. Universal
  necessity, orbits and realizability require further exposition/arguments.
- XI converse/correspondence, joint writhe/rotation action, commuting kink actions
  and collision-parity example need more than the one-permutation theorem.
- XII needs full Jones/Tutte definitions and evaluation accounts. VIII.12 has no
  substantial Chapter X source. General gluing/region/placement constructions
  do not follow from moving their motivating paragraphs.
- Preserve evidence scopes; no referenced Lean API/checker was revalidated here.
  No comprehensive duplication audit or mathematical inconsistency repair was
  undertaken.

## Appendix A — Current sources and preservation inventory

Each entry supplements the recommendation with the same X number. Labels include
transitive figure inputs and the R1 listing. Incoming references exclude the same
section and identify referring source sections, not a complete logical dependency
graph. Outgoing keys are explicit ref/cref/eqref/pageref/autoref/nameref commands,
not arbitrary macro expansion. Citations and Lean links remain with their source
paragraphs. Unreferenced labels and unlabelled results must also be preserved.


### Inventory X.1 — The Question

**Current source:** `book/chapters/requirements-for-link-invariants/the-question.tex`. **Section label:** `sec:the-question`.

**All labels to preserve:** `sec:the-question`.

**Outgoing references:** `sec:recursive-hypothesis`, `sec:recursive-tree-functionals`, `sec:state-sum`, `sec:reflection-and-crossing-switches`.

**Incoming references:** X.8, X.3.

### Inventory X.2 — A Register of Requirements

**Current source:** `book/chapters/requirements-for-link-invariants/register-of-requirements.tex`. **Section label:** `sec:register`.

**All labels to preserve:** `sec:register`.

**Outgoing references:** `sec:traversal-reversal`, `sec:working-locally`, `subsec:root-versus-leaf-invariance`, `sec:analysis-of-r1`, `subsec:parenthesized-r2`, `sec:r3-and-smoothing`, `prop:interchange`, `subsec:mediality`, `prop:commutative-cannot-see-mirror`, `sec:principal-result`, `subsec:quasigroups`, `thm:r2-identity-leaf`, `prop:numerical-tree-information-barrier`, `thm:mutation-numerical-tree`, `thm:deleting-clean-circles`, `subsec:augmented-arithmetic-record`, `prop:permutation-writhe-correction`.

**Incoming references:** X.33.

### Inventory X.3 — Three Spaces

**Current source:** `book/chapters/requirements-for-link-invariants/three-spaces.tex`. **Section label:** `sec:three-spaces`.

**All labels to preserve:** `sec:three-spaces`.

**Outgoing references:** `sec:the-question`.

**Incoming references:** X.4.

### Inventory X.4 — Working Locally

**Current source:** `book/chapters/requirements-for-link-invariants/working-locally.tex`. **Section label:** `sec:working-locally`.

**All labels to preserve:** `sec:working-locally`, `subsec:boundary-angular-freedom`.

**Outgoing references:** `sec:tangles`, `sec:reidemeister-for-tangles`, `tab:oriented-move-counts`, `sec:generating-sets`, `sec:three-spaces`, `prop:incidence-orientation-invariant`.

**Incoming references:** X.2.

**Subsection boundaries:** `working-locally.tex:50` — Fixed ports and variable angles.

### Inventory X.5 — The Ends of a Trace

**Current source:** `book/chapters/requirements-for-link-invariants/ends-of-a-trace.tex`. **Section label:** `sec:ends-of-a-trace`.

**All labels to preserve:** `sec:ends-of-a-trace`, `sec:endpoint-notation`, `subsec:collision-notation`, `subsec:collision-count`, `prop:collision-count-sufficient`.

**Outgoing references:** `thm:local-smoothing-orientation-collisions`, `thm:alternation-of-component-collisions`, `cor:equal-collision-types`, `sec:analysis-of-r1`, `thm:depth-collision-distribution`.

**Incoming references:** none found in scanned commands.

**Subsection boundaries:** `endpoint-notation.tex:2` — Endpoint Notation; `orientation-collisions.tex:2` — Collision Notation; `collision-count.tex:2` — The Collision Count.

**Nested exposition inputs:** `book/chapters/requirements-for-link-invariants/endpoint-notation.tex`, `book/chapters/requirements-for-link-invariants/orientation-collisions.tex`, `book/chapters/requirements-for-link-invariants/collision-count.tex`.

### Inventory X.6 — Traversal Reversal

**Current source:** `book/chapters/requirements-for-link-invariants/traversal-reversal.tex`. **Section label:** `sec:traversal-reversal`.

**All labels to preserve:** `sec:traversal-reversal`.

**Outgoing references:** none.

**Incoming references:** X.2.

### Inventory X.7 — The Geometric Identity

**Current source:** `book/chapters/requirements-for-link-invariants/geometric-identity.tex`. **Section label:** `sec:geometric-identity`.

**All labels to preserve:** `sec:geometric-identity`.

**Outgoing references:** `sec:orientation-of-an-isolated-circle`, `sec:state-sum`.

**Incoming references:** none found in scanned commands.

### Inventory X.8 — The Recursive Hypothesis

**Current source:** `book/chapters/requirements-for-link-invariants/recursive-hypothesis.tex`. **Section label:** `sec:recursive-hypothesis`.

**All labels to preserve:** `sec:recursive-hypothesis`.

**Outgoing references:** `sec:the-question`, `prop:commutative-cannot-see-mirror`, `sec:primitive-values`.

**Incoming references:** X.9, X.15, X.1.

### Inventory X.9 — Primitive Values

**Current source:** `book/chapters/requirements-for-link-invariants/primitive-values.tex`. **Section label:** `sec:primitive-values`.

**All labels to preserve:** `sec:primitive-values`, `prop:crossing-free-singleton-tree`, `def:leaf-evaluation`, `rem:f-is-not-a-construction`, `subsec:algebra-of-terms`.

**Outgoing references:** `sec:recursive-hypothesis`, `def:leaf-evaluation`, `sec:principal-result`, `sec:orientation-of-an-isolated-circle`.

**Incoming references:** X.8.

**Subsection boundaries:** `primitive-values.tex:72` — The algebra of terms.

### Inventory X.10 — Reflection, Orientation and Crossing Switches

**Current source:** `book/chapters/requirements-for-link-invariants/reflection-and-crossing-switches.tex`. **Section label:** `sec:reflection-and-crossing-switches`.

**All labels to preserve:** `sec:reflection-and-crossing-switches`, `subsec:mirror-as-crossing-switch`, `prop:commutative-cannot-see-mirror`, `cor:noncommutativity-required`, `rem:commutativity-not-sufficient`.

**Outgoing references:** `prop:commutative-cannot-see-mirror`.

**Incoming references:** X.19, X.8, X.2, X.1.

**Subsection boundaries:** `reflection-and-crossing-switches.tex:31` — A conditional obstruction from crossing switches; `reflection-and-crossing-switches.tex:69` — Orientation independence does not forfeit chirality.

### Inventory X.11 — Analysis of R1

**Current source:** `book/chapters/requirements-for-link-invariants/analysis-of-r1.tex`. **Section label:** `sec:analysis-of-r1`.

**All labels to preserve:** `sec:analysis-of-r1`.

**Outgoing references:** `thm:extreme-leaves-writhe`, `prop:permutation-writhe-correction`.

**Incoming references:** X.5, X.12, X.15, X.2.

### Inventory X.12 — Principal Result

**Current source:** `book/chapters/requirements-for-link-invariants/principal-result.tex`. **Section label:** `sec:principal-result`.

**All labels to preserve:** `sec:principal-result`, `prop:r1-uniqueness-of-inverses`, `cor:obstruction-to-circle-orientations`, `subsec:principal-local`, `rem:pn-is-topological`.

**Outgoing references:** `sec:analysis-of-r1`, `prop:r1-uniqueness-of-inverses`, `cor:obstruction-to-circle-orientations`, `sec:orientation-of-an-isolated-circle`.

**Incoming references:** X.9, X.2.

**Subsection boundaries:** `principal-result.tex:53` — The local form.

### Inventory X.13 — What an Invariant Must Satisfy

**Current source:** `book/chapters/requirements-for-link-invariants/what-an-invariant-must-satisfy.tex`. **Section label:** `sec:invariance-requirements`.

**All labels to preserve:** `sec:invariance-requirements`, `def:move-requirement`, `rem:three-shapes`.

**Outgoing references:** `sec:framing-and-writhe`, `sec:generating-sets`, `rem:three-shapes`.

**Incoming references:** book/chapters/knots-and-links/reidemeister-moves.tex, X.15, X.34.

### Inventory X.14 — The Orientation of an Isolated Circle

**Current source:** `book/chapters/requirements-for-link-invariants/orientation-of-an-isolated-circle.tex`. **Section label:** `sec:orientation-of-an-isolated-circle`.

**All labels to preserve:** `sec:orientation-of-an-isolated-circle`, `def:r1-equivalence`, `lem:circle-orientations`, `rem:zig-zag-not-cancelling`, `def:rotation-number`, `rem:rotation-number-per-move`, `rem:orientation-model`, `cor:invariant-blind-to-circle-orientation`.

**Outgoing references:** `def:r1-equivalence`, `lem:circle-orientations`, `rem:rotation-number-per-move`, `def:rotation-number`.

**Incoming references:** X.19, X.7, X.24, X.9, X.12.

**Subsection boundaries:** `orientation-of-an-isolated-circle.tex:65` — Why R1 is indispensable; `orientation-of-an-isolated-circle.tex:99` — Which model; `orientation-of-an-isolated-circle.tex:127` — Recording a direction in the code.

### Inventory X.15 — Recursive Tree Functionals

**Current source:** `book/chapters/requirements-for-link-invariants/recursive-tree-functionals.tex`. **Section label:** `sec:recursive-tree-functionals`.

**All labels to preserve:** `sec:recursive-tree-functionals`, `def:tree-functional`, `def:recursive-functional`, `rem:why-crossing-index`, `def:order-invariant`, `prop:interchange`, `cor:state-well-defined`, `rem:no-uniformity-axiom`, `rem:ab-domain`, `rem:colouring-discharged`, `rem:kw-forces-commutative`, `rem:not-assumed`, `rem:scope-r123`, `def:compatibility`, `rem:three-counts`, `conj:crossings`, `conj:writhe`.

**Outgoing references:** `sec:invariance-requirements`, `rem:ab-domain`, `prop:interchange`, `sec:state-hypercube-and-seifert-state`, `def:tree-functional`, `def:recursive-functional`, `cor:state-well-defined`, `def:order-invariant`, `rem:kw-forces-commutative`, `chap:requirements`, `def:move-requirement`, `sec:framing-and-writhe`, `rem:colouring-discharged`, `conj:writhe`, `thm:extreme-leaves-writhe`, `sec:recursive-hypothesis`, `sec:analysis-of-r1`, `sec:recursive-evaluation-algebra`.

**Incoming references:** X.19, X.24, X.20, X.2, X.1, X.30, X.34.

**Subsection boundaries:** `recursive-tree-functionals.tex:27` — The object; `recursive-tree-functionals.tex:81` — Order of smoothing; `recursive-tree-functionals.tex:159` — The domain: smoothings, not channels; `recursive-tree-functionals.tex:200` — What is not assumed; `recursive-tree-functionals.tex:223` — The question; `recursive-tree-functionals.tex:248` — Two candidate statements, and three counts; `recursive-tree-functionals.tex:315` — What this section does not do.

### Inventory X.16 — Tangles and Tangle Traces

**Current source:** `book/chapters/requirements-for-link-invariants/tangles.tex`. **Section label:** `sec:tangles`.

**All labels to preserve:** `sec:tangles`, `fig:tangle-disk`.

**Outgoing references:** none.

**Incoming references:** X.24, X.20, X.34, X.4.

### Inventory X.17 — R1 and Smoothing

**Current source:** `book/chapters/requirements-for-link-invariants/r1-and-smoothing.tex`. **Section label:** `sec:r1-and-smoothing`.

**All labels to preserve:** `sec:r1-and-smoothing`, `eq:r1-epsilon`, `thm:r1-inversion`, `rem:r1-independence`, `prop:r1-inverse`, `rem:r1-caveats`, `ex:r1-unknot`, `lst:r1-four-cases`, `fig:r1-smoothing`.

**Outgoing references:** `chap:the-link-as-a-tree`, `fig:r1-smoothing`, `sec:local-smoothings`, `eq:r1-epsilon`, `sec:traces-and-smoothings`, `sec:joint-state-distributions`, `lst:r1-four-cases`.

**Incoming references:** X.31, X.24.

**Subsection boundaries:** `r1-and-smoothing.tex:36` — The local picture; `r1-and-smoothing.tex:135` — Recovering the pre-image; `r1-and-smoothing.tex:168` — What must be recorded; `r1-and-smoothing.tex:210` — The bracket factor as a smoothing identity.

**Figure inputs:** `book/figures/r1-and-smoothing.tex`.

### Inventory X.18 — R2 and Smoothing

**Current source:** `book/chapters/requirements-for-link-invariants/r2-and-smoothing.tex`. **Section label:** `sec:r2-and-smoothing`.

**All labels to preserve:** `sec:r2-and-smoothing`, `lem:r2-local-collision`, `thm:r2-identity-leaf`, `rem:r2-four-cases`, `subsec:the-two-r2-trees`, `def:global-orientation-reversal`, `prop:seifert-leaf-is-crossing-free`, `prop:incidence-orientation-invariant`, `subsec:parenthesized-r2`, `eq:r2a-parenthesized`, `eq:r2b-parenthesized`, `def:r2-invariance`, `eq:r2-state-sum`, `eq:r2-D_e-sum`, `ex:r2-unlink`, `subsec:r2-tait-dictionary`, `rem:r2-caveats`, `fig:r2-four-cases`, `fig:r2-tree`.

**Outgoing references:** `fig:r2-four-cases`, `sec:generating-sets`, `thm:r2-identity-leaf`, `subsec:r2-fixed-point`, `sec:tait-dictionary`, `sec:framing-and-writhe`, `sec:r3-and-smoothing`.

**Incoming references:** X.22, X.31, X.24, X.20, X.21, X.2, X.25, X.27, X.34, X.4.

**Subsection boundaries:** `r2-and-smoothing.tex:13` — Local collisions and geometric connectivity; `r2-and-smoothing.tex:85` — The Two R2 Trees; `r2-and-smoothing.tex:179` — The two oriented boundaries are not identified; `r2-and-smoothing.tex:214` — The parenthesized R2 equations; `r2-and-smoothing.tex:255` — R2 invariance for a tree functional; `r2-and-smoothing.tex:277` — Leaf state sums; `r2-and-smoothing.tex:330` — Comparison with R1; `r2-and-smoothing.tex:339` — The Tait-graph dictionary; `r2-and-smoothing.tex:348` — What must be recorded; `r2-and-smoothing.tex:374` — What R2 leaves to R3; `r2-and-smoothing.tex:382` — Summary.

**Figure inputs:** `book/figures/r2-and-smoothing.tex`, `book/figures/r2-smoothing-tree.tex`.

### Inventory X.19 — The Algebra of Recursive Evaluation

**Current source:** `book/chapters/requirements-for-link-invariants/algebra-of-recursive-evaluation.tex`. **Section label:** `sec:recursive-evaluation-algebra`.

**All labels to preserve:** `sec:recursive-evaluation-algebra`, `prop:one-sided-identities-coincide`, `subsec:r2-fixed-point`, `subsec:mediality`, `eq:medial-law`, `cor:medial-order-independence`, `prop:medial-identity-commutative`, `subsec:quasigroups`, `prop:joint-injectivity-r1`, `subsec:five-element-algebra`, `subsec:bracket-magmas`, `prop:affine-fold-state-sum`, `subsec:root-versus-leaf-invariance`.

**Outgoing references:** `prop:interchange`, `eq:medial-law`, `prop:commutative-cannot-see-mirror`, `sec:orientation-of-an-isolated-circle`.

**Incoming references:** X.18, X.15, X.2, X.34.

**Subsection boundaries:** `algebra-of-recursive-evaluation.tex:9` — Identities: global, local and typed; `algebra-of-recursive-evaluation.tex:32` — R2 as a fixed-point equation; `algebra-of-recursive-evaluation.tex:61` — Mediality and the order of resolution; `algebra-of-recursive-evaluation.tex:108` — Division and recovery of children; `algebra-of-recursive-evaluation.tex:154` — A five-element experimental algebra; `algebra-of-recursive-evaluation.tex:189` — The existing construction and the affine case; `algebra-of-recursive-evaluation.tex:247` — Root invariance and intermediate information.

### Inventory X.20 — What Does a Numerical Smoothing Tree Remember?

**Current source:** `book/chapters/requirements-for-link-invariants/numerical-tree-information.tex`. **Section label:** `sec:numerical-tree-information`.

**All labels to preserve:** `sec:numerical-tree-information`, `def:numerical-leaf-tree`, `prop:numerical-tree-information-barrier`, `sec:wt-writhe`, `thm:extreme-leaves-writhe`.

**Outgoing references:** `sec:tangles`, `lem:r2-local-collision`, `conj:crossings`, `conj:writhe`.

**Incoming references:** X.11, X.22, X.29, X.21, X.15, X.2, X.34.

**Subsection boundaries:** `numerical-tree-information.tex:42` — Reading crossing count and writhe.

### Inventory X.21 — R3 and Smoothing

**Current source:** `book/chapters/requirements-for-link-invariants/r3-and-smoothing.tex`. **Section label:** `sec:r3-and-smoothing`.

**All labels to preserve:** `sec:r3-and-smoothing`, `subsec:r3-local-picture`, `subsec:marked-trigon`, `def:marked-trigon`, `conj:trigon-criterion`, `subsec:r3-two-families`, `tab:r3-leaves`, `eq:r3-graded-difference`, `rem:r3-what-the-table-shows`, `rem:r3-collision-sensitive-entry`, `subsec:r3-trace-codes`, `rem:r3-distribution`, `rem:r3-code-purpose`, `subsec:r3-family-cancellation`, `rem:r3-is-braid-like`, `subsec:r3-tait-view`, `subsec:r3-what-to-record`, `subsec:r3-caveats`.

**Outgoing references:** `subsec:two-economies`, `thm:extreme-leaves-writhe`, `sec:kauffman-bracket`, `lem:r2-local-collision`, `tab:r3-leaves`, `eq:r3-graded-difference`, `subsec:moves-orientation-convention`, `sec:generating-sets`, `sec:tait-dictionary`, `sec:framing-and-writhe`.

**Incoming references:** X.22, X.31, X.24, X.18, X.2, X.25, X.27, X.34.

**Subsection boundaries:** `r3-and-smoothing.tex:20` — The local picture; `r3-and-smoothing.tex:43` — The marked trigon; `r3-and-smoothing.tex:80` — The two families; `r3-and-smoothing.tex:234` — Trace codes; `r3-and-smoothing.tex:313` — The cancellation; `r3-and-smoothing.tex:357` — The Tait-graph view; `r3-and-smoothing.tex:366` — What must be recorded; `r3-and-smoothing.tex:389` — Caveats.

### Inventory X.22 — Cyclic R3 States and Their Exteriors

**Current source:** `book/chapters/requirements-for-link-invariants/cyclic-r3-states.tex`. **Section label:** `sec:wt-rosetta`.

**All labels to preserve:** `sec:wt-rosetta`, `tab:cyclic-r3-information`, `prop:cyclic-r3-half-turn`, `tab:six-port-closure-counts`, `fig:cyclic-r3-information`, `fig:cyclic-r3-closures`.

**Outgoing references:** `sec:r3-and-smoothing`, `sec:numerical-tree-information`, `subsec:the-two-r2-trees`, `prop:numerical-tree-information-barrier`.

**Incoming references:** X.24, X.34.

**Subsection boundaries:** `cyclic-r3-states.tex:27` — Eight states in compatible/incompatible coordinates; `cyclic-r3-states.tex:88` — Closing the disk.

**Figure inputs:** `book/figures/cyclic-r3-information.tex`, `book/figures/cyclic-r3-closures.tex`.

### Inventory X.23 — The Cost of Discarding a Circle

**Current source:** `book/chapters/requirements-for-link-invariants/discarding-circles.tex`. **Section label:** `sec:wt-circles`.

**All labels to preserve:** `sec:wt-circles`, `thm:deleting-clean-circles`, `fig:trace-containment-examples`.

**Outgoing references:** `subsec:tree-duals-and-circle-nesting`, `fig:trace-containment-examples`.

**Incoming references:** X.2, X.34.

**Subsection boundaries:** `discarding-circles.tex:61` — A containment tree at each leaf.

**Figure inputs:** `book/figures/trace-containment-examples.tex`.

### Inventory X.24 — Minimal Generating Sets of Oriented Moves

**Current source:** `book/chapters/requirements-for-link-invariants/minimal-generating-sets.tex`. **Section label:** `sec:generating-sets`.

**All labels to preserve:** `sec:generating-sets`, `tab:oriented-move-counts`, `subsec:generating-meaning`, `subsec:four-move-theorem`, `thm:polyak-generating`, `rem:second-generating-set`, `subsec:braid-like-cost`, `thm:polyak-braid`, `subsec:two-economies`, `subsec:generating-consequence`.

**Outgoing references:** `sec:tangles`, `thm:polyak-generating`, `sec:r3-and-smoothing`, `sec:wt-rosetta`, `thm:polyak-braid`, `sec:r1-and-smoothing`, `sec:r2-and-smoothing`, `prop:interchange`, `thm:r2-identity-leaf`, `def:substitution`, `subsec:two-economies`, `sec:orientation-of-an-isolated-circle`.

**Incoming references:** book/chapters/knots-and-links/reidemeister-moves.tex, X.28, X.31, X.18, X.21, X.25, X.13, X.34, X.4.

**Subsection boundaries:** `minimal-generating-sets.tex:39` — What generating means; `minimal-generating-sets.tex:66` — The four-move theorem; `minimal-generating-sets.tex:101` — The braid-like move costs a fifth generator; `minimal-generating-sets.tex:140` — Two economies; `minimal-generating-sets.tex:201` — What this asks of an invariant.

### Inventory X.25 — Reidemeister Moves for Tangles

**Current source:** `book/chapters/requirements-for-link-invariants/reidemeister-moves-for-tangles.tex`. **Section label:** `sec:reidemeister-for-tangles`.

**All labels to preserve:** `sec:reidemeister-for-tangles`, `rem:tangle-requirement`, `subsec:local-equality-context`, `def:substitution`, `rem:polyak-substitution`, `prob:substitution`, `subsec:tangle-r1`, `subsec:tangle-r2`, `subsec:tangle-r3`, `subsec:tangle-open-questions`, `prob:tangle-framing`, `prob:tangle-r2-leaves`, `prob:tangle-r3-leafwise`.

**Outgoing references:** `sec:generating-sets`, `sec:state-sum`, `thm:r2-identity-leaf`, `sec:r3-and-smoothing`, `conj:trigon-criterion`, `sec:framing-and-writhe`.

**Incoming references:** X.24, X.30, X.4.

**Subsection boundaries:** `reidemeister-moves-for-tangles.tex:29` — Local equality in context; `reidemeister-moves-for-tangles.tex:85` — R1 for tangles; `reidemeister-moves-for-tangles.tex:110` — R2 for tangles; `reidemeister-moves-for-tangles.tex:128` — R3 for tangles; `reidemeister-moves-for-tangles.tex:147` — Open questions.

### Inventory X.26 — Linking Number

**Current source:** `book/chapters/requirements-for-link-invariants/linking-number.tex`. **Section label:** `sec:linking-number`.

**All labels to preserve:** `sec:linking-number`.

**Outgoing references:** none.

**Incoming references:** X.34.

### Inventory X.27 — The Tait-Graph Dictionary

**Current source:** `book/chapters/requirements-for-link-invariants/tait-graph-dictionary.tex`. **Section label:** `sec:tait-dictionary`.

**All labels to preserve:** `sec:tait-dictionary`.

**Outgoing references:** `sec:tait-graphs-and-smoothing`, `subsec:r2-tait-dictionary`, `subsec:r3-tait-view`.

**Incoming references:** X.18, X.21.

### Inventory X.28 — Framing, Writhe and Normalization

**Current source:** `book/chapters/requirements-for-link-invariants/framing-writhe-and-normalization.tex`. **Section label:** `sec:framing-and-writhe`.

**All labels to preserve:** `sec:framing-and-writhe`, `prop:permutation-writhe-correction`.

**Outgoing references:** `thm:polyak-generating`.

**Incoming references:** X.11, X.33, X.31, X.29, X.18, X.21, X.15, X.2, X.25, X.30, X.13.

**Subsection boundaries:** `framing-writhe-and-normalization.tex:19` — Equivariance before invariance.

### Inventory X.29 — Numerical Trees and Writhe Correction

**Current source:** `book/chapters/requirements-for-link-invariants/numerical-writhe-correction.tex`. **Section label:** `sec:numerical-writhe-correction`.

**All labels to preserve:** `sec:numerical-writhe-correction`, `subsec:normalized-bracket-from-counts`, `prop:count-tree-normalized-bracket`.

**Outgoing references:** `prop:permutation-writhe-correction`, `thm:extreme-leaves-writhe`.

**Incoming references:** none found in scanned commands.

**Subsection boundaries:** `numerical-writhe-correction.tex:5` — Curl and bigon equations for the count record; `numerical-writhe-correction.tex:40` — Recovering a familiar invariant from $f_0$; `numerical-writhe-correction.tex:84` — Complex specializations.

### Inventory X.30 — The State Sum

**Current source:** `book/chapters/requirements-for-link-invariants/the-state-sum.tex`. **Section label:** `sec:state-sum`.

**All labels to preserve:** `sec:state-sum`.

**Outgoing references:** `prop:interchange`, `def:substitution`, `sec:kauffman-bracket`, `sec:framing-and-writhe`.

**Incoming references:** X.7, X.25, X.1.

### Inventory X.31 — An Example: The Kauffman Bracket Polynomial

**Current source:** `book/chapters/requirements-for-link-invariants/kauffman-bracket.tex`. **Section label:** `sec:kauffman-bracket`.

**All labels to preserve:** `sec:kauffman-bracket`, `subsec:bracket-two-tangles`, `eq:bracket-geometric-identities`, `fig:bracket-elementary-tangles`, `subsec:bracket-weights`, `eq:bracket-crossing`, `eq:bracket-left-expansion`, `eq:bracket-left-collected`, `eq:bracket-right-collected`, `subsec:bracket-subtraction`, `tab:bracket-expansion`, `eq:bracket-difference-raw`, `subsec:bracket-using-identities`, `eq:bracket-factored`, `eq:bracket-r3-condition`, `rem:bracket-condition-necessary`, `rem:bracket-numeric-check`, `subsec:bracket-circle-factor`, `eq:bracket-delta`, `eq:bracket-kauffman-delta`, `subsec:bracket-r2-same-equation`, `eq:bracket-r2-product`, `subsec:bracket-what-it-shows`.

**Outgoing references:** `eq:bracket-geometric-identities`, `sec:r1-and-smoothing`, `subsec:bracket-two-tangles`, `tab:bracket-expansion`, `eq:bracket-left-collected`, `eq:bracket-right-collected`, `eq:bracket-difference-raw`, `eq:bracket-r3-condition`, `sec:r2-and-smoothing`, `eq:bracket-delta`, `sec:r3-and-smoothing`, `sec:framing-and-writhe`, `subsec:two-economies`, `eq:bracket-factored`, `tab:r3-leaves`, `subsec:r3-trace-codes`.

**Incoming references:** X.21, X.30.

**Subsection boundaries:** `kauffman-bracket.tex:16` — Two elementary tangles; `kauffman-bracket.tex:89` — Weights; `kauffman-bracket.tex:171` — Subtracting, term by term; `kauffman-bracket.tex:222` — Using the three identities; `kauffman-bracket.tex:278` — The circle factor; `kauffman-bracket.tex:323` — The second move gives the same equation; `kauffman-bracket.tex:363` — What the example establishes.

### Inventory X.32 — Two Obstructions to Completeness

**Current source:** `book/chapters/requirements-for-link-invariants/numerical-tree-completeness.tex`. **Section label:** `sec:wt-mutation`.

**All labels to preserve:** `sec:wt-mutation`, `prop:numerical-tree-reversal`, `lem:four-port-matchings`, `thm:mutation-numerical-tree`.

**Outgoing references:** none.

**Incoming references:** X.2, X.34.

**Subsection boundaries:** `numerical-tree-completeness.tex:27` — Conway mutation.

### Inventory X.33 — Keeping the Individual Circles

**Current source:** `book/chapters/requirements-for-link-invariants/augmented-trace-information.tex`. **Section label:** `sec:wt-extended`.

**All labels to preserve:** `sec:wt-extended`, `subsec:augmented-arithmetic-record`, `prob:augmented-mutation-record`.

**Outgoing references:** `sec:framing-and-writhe`, `sec:register`.

**Incoming references:** X.2, X.34.

**Subsection boundaries:** `augmented-trace-information.tex:8` — Moving a collision pair; `augmented-trace-information.tex:38` — An augmented arithmetic record; `augmented-trace-information.tex:87` — A necessary distinction; `augmented-trace-information.tex:97` — The next comparison.

### Inventory X.34 — What the Checks Establish

**Current source:** `book/chapters/requirements-for-link-invariants/what-the-checks-establish.tex`. **Section label:** `sec:what-the-checks-establish`.

**All labels to preserve:** `sec:what-the-checks-establish`.

**Outgoing references:** `sec:tangles`, `sec:linking-number`, `sec:generating-sets`, `sec:recursive-tree-functionals`, `sec:invariance-requirements`, `thm:r2-identity-leaf`, `conj:trigon-criterion`, `sec:recursive-evaluation-algebra`, `sec:numerical-tree-information`, `sec:wt-rosetta`, `sec:wt-circles`, `sec:wt-mutation`, `prob:augmented-mutation-record`.

**Incoming references:** none found in scanned commands.

## Appendix B — Coverage of every new placeholder

F = existing block can populate almost completely after transitions;
S = substantial exposition; P = partial seeds; G = genuinely new exposition
needed from outside Chapter X. F/S do not certify correctness or formal proof
completeness. P/G may later use earlier chapters or Lean, beyond this assessment.
Each row supplies the exact current destination file and its qualified label.
Old mathematical anchors coexist with these anchors; never replace them silently.


### Chapter V

| Destination | Coverage/source | File and existing placeholder label |
| --- | --- | --- |
| V.1 Encoding a Knot Diagram | **G** — X.3 is motivation only, without general diagram encoding. | `book/chapters/gauss-codes-and-diagram-representations/encoding-a-knot-diagram.tex`<br>`sec:gauss-codes-and-diagram-representations-encoding-a-knot-diagram` |
| V.2 Gauss Words | **G** — No Gauss-word definition in X. | `book/chapters/gauss-codes-and-diagram-representations/gauss-words.tex`<br>`sec:gauss-codes-and-diagram-representations-gauss-words` |
| V.3 Gauss Codes | **G** — X uses codes, without general construction/validation. | `book/chapters/gauss-codes-and-diagram-representations/gauss-codes.tex`<br>`sec:gauss-codes-and-diagram-representations-gauss-codes` |
| V.4 Signed Gauss Codes | **G** — Examples X.11/18/22 do not establish signed-code convention; C1. | `book/chapters/gauss-codes-and-diagram-representations/signed-gauss-codes.tex`<br>`sec:gauss-codes-and-diagram-representations-signed-gauss-codes` |
| V.5 Gauss Codes for Links | **G** — Component signs X.26 do not define link codes. | `book/chapters/gauss-codes-and-diagram-representations/gauss-codes-for-links.tex`<br>`sec:gauss-codes-and-diagram-representations-gauss-codes-for-links` |
| V.6 Realizability | **G** — No realizability development. | `book/chapters/gauss-codes-and-diagram-representations/realizability.tex`<br>`sec:gauss-codes-and-diagram-representations-realizability` |
| V.7 From Gauss Codes to Combinatorial Maps | **G** — No code-to-map construction. | `book/chapters/gauss-codes-and-diagram-representations/from-gauss-codes-to-combinatorial-maps.tex`<br>`sec:gauss-codes-and-diagram-representations-from-gauss-codes-to-combinatorial-maps` |
| V.8 From Combinatorial Maps to Gauss Codes | **G** — No map-to-code construction. | `book/chapters/gauss-codes-and-diagram-representations/from-combinatorial-maps-to-gauss-codes.tex`<br>`sec:gauss-codes-and-diagram-representations-from-combinatorial-maps-to-gauss-codes` |
| V.9 Basepoints, Relabelling and Representation Equivalence | **G** — X.15 schedules are not basepoint/representation equivalence. | `book/chapters/gauss-codes-and-diagram-representations/basepoints-relabelling-and-representation-equivalence.tex`<br>`sec:gauss-codes-and-diagram-representations-basepoints-relabelling-and-representation-equivalence` |
| V.10 Exterior Faces and Plane Diagrams | **P** — X.14 Which model supplies qualification, not disconnected placement. | `book/chapters/gauss-codes-and-diagram-representations/exterior-faces-and-plane-diagrams.tex`<br>`sec:gauss-codes-and-diagram-representations-exterior-faces-and-plane-diagrams` |
| V.11 Extended Gauss Codes | **P** — X.14 direction-marker syntax, not full extended grammar. | `book/chapters/gauss-codes-and-diagram-representations/extended-gauss-codes.tex`<br>`sec:gauss-codes-and-diagram-representations-extended-gauss-codes` |
| V.12 Crossing-Free Components | **S** — X.14 Recording a direction in the code, plus X.16 circle distinction. | `book/chapters/gauss-codes-and-diagram-representations/crossing-free-components.tex`<br>`sec:gauss-codes-and-diagram-representations-crossing-free-components` |
| V.13 Limitations of the Representation | **P** — X.14 unrecorded directions and X.16 adapter limitations seed account. | `book/chapters/gauss-codes-and-diagram-representations/limitations-of-the-representation.tex`<br>`sec:gauss-codes-and-diagram-representations-limitations-of-the-representation` |

### Chapter VII

| Destination | Coverage/source | File and existing placeholder label |
| --- | --- | --- |
| VII.1 What Survives Smoothing? | **P** — X.16/17/18 retained-data inventory; VI main definition remains. | `book/chapters/decorated-states-and-reconstruction/what-survives-smoothing.tex`<br>`sec:decorated-states-and-reconstruction-what-survives-smoothing` |
| VII.2 Generated and Inherited Circles | **P** — X.16 circle distinction; full accounting/identity exposition remains. | `book/chapters/decorated-states-and-reconstruction/generated-and-inherited-circles.tex`<br>`sec:decorated-states-and-reconstruction-generated-and-inherited-circles` |
| VII.3 Joints and Original Darts | **P** — X.16/17/21 located-joint examples, no standalone interface. | `book/chapters/decorated-states-and-reconstruction/joints-and-original-darts.tex`<br>`sec:decorated-states-and-reconstruction-joints-and-original-darts` |
| VII.4 Cyclic Joint Lists | **G** — X.21 open words are not cyclic free-circle joint lists. | `book/chapters/decorated-states-and-reconstruction/cyclic-joint-lists.tex`<br>`sec:decorated-states-and-reconstruction-cyclic-joint-lists` |
| VII.5 Rotation and Reversal of Traversal | **P** — X.6 open reversal; cyclic starting-point/direction treatment needed. | `book/chapters/decorated-states-and-reconstruction/rotation-and-reversal-of-traversal.tex`<br>`sec:decorated-states-and-reconstruction-rotation-and-reversal-of-traversal` |
| VII.6 Recovering Original Edges | **G** — No joint-list edge-recovery construction/proof. | `book/chapters/decorated-states-and-reconstruction/recovering-original-edges.tex`<br>`sec:decorated-states-and-reconstruction-recovering-original-edges` |
| VII.7 Directed Traversal Cycles | **G** — No directed-traversal-cycle development. | `book/chapters/decorated-states-and-reconstruction/directed-traversal-cycles.tex`<br>`sec:decorated-states-and-reconstruction-directed-traversal-cycles` |
| VII.8 Counting Joints and Darts | **P** — X.5/18 collision counts do not count all compatible/collision joints/darts. | `book/chapters/decorated-states-and-reconstruction/counting-joints-and-darts.tex`<br>`sec:decorated-states-and-reconstruction-counting-joints-and-darts` |
| VII.9 Reconstruction of the Underlying Universe | **G** — X.17 local R1 inversion only; VI conditional reconstruction outside this relocation. | `book/chapters/decorated-states-and-reconstruction/reconstruction-of-the-underlying-universe.tex`<br>`sec:decorated-states-and-reconstruction-reconstruction-of-the-underlying-universe` |
| VII.10 Collision Indicators and Phase Propagation | **P** — X.5 alternation motivates propagation, no general reconstruction argument. | `book/chapters/decorated-states-and-reconstruction/collision-indicators-and-phase-propagation.tex`<br>`sec:decorated-states-and-reconstruction-collision-indicators-and-phase-propagation` |
| VII.11 Reconstruction of Orientation | **G** — No standalone orientation reconstruction theorem. | `book/chapters/decorated-states-and-reconstruction/reconstruction-of-orientation.tex`<br>`sec:decorated-states-and-reconstruction-reconstruction-of-orientation` |
| VII.12 Reconstruction of Oriented Diagrams | **G** — No oriented-diagram reconstruction theorem. | `book/chapters/decorated-states-and-reconstruction/reconstruction-of-oriented-diagrams.tex`<br>`sec:decorated-states-and-reconstruction-reconstruction-of-oriented-diagrams` |
| VII.13 Detached Leaves | **G** — No self-contained detached record despite source-retaining leaf discussion. | `book/chapters/decorated-states-and-reconstruction/detached-leaves.tex`<br>`sec:decorated-states-and-reconstruction-detached-leaves` |
| VII.14 Injectivity of Decorated Smoothing | **G** — X.19 operation injectivity is not decorated-smoothing injectivity. | `book/chapters/decorated-states-and-reconstruction/injectivity-of-decorated-smoothing.tex`<br>`sec:decorated-states-and-reconstruction-injectivity-of-decorated-smoothing` |
| VII.15 An Inventory of Retained Information | **P** — X.16–18/21/33 inventory examples; unified retained-information account needed. | `book/chapters/decorated-states-and-reconstruction/an-inventory-of-retained-information.tex`<br>`sec:decorated-states-and-reconstruction-an-inventory-of-retained-information` |

### Chapter VIII

| Destination | Coverage/source | File and existing placeholder label |
| --- | --- | --- |
| VIII.1 Tangles and Boundary Data | **S** — X.16 definition, X.4 endpoints/angles, X.18 incidence proposition. | `book/chapters/tangles-traces-and-locality/tangles-and-boundary-data.tex`<br>`sec:tangles-traces-and-locality-tangles-and-boundary-data` |
| VIII.2 Tangle Diagrams | **S** — X.16 geometry, figure and typed representation. | `book/chapters/tangles-traces-and-locality/tangle-diagrams.tex`<br>`sec:tangles-traces-and-locality-tangle-diagrams` |
| VIII.3 Tangle Traces | **S** — X.16 retained choices; X.21 optional code example after syntax. | `book/chapters/tangles-traces-and-locality/tangle-traces.tex`<br>`sec:tangles-traces-and-locality-tangle-traces` |
| VIII.4 Open and Closed Strand Components | **S** — X.16 open/closed and graph/strand distinctions; X.5 scope. | `book/chapters/tangles-traces-and-locality/open-and-closed-strand-components.tex`<br>`sec:tangles-traces-and-locality-open-and-closed-strand-components` |
| VIII.5 Decorated Ends | **F** — X.5 endpoint-notation child input largely fills this. | `book/chapters/tangles-traces-and-locality/decorated-ends.tex`<br>`sec:tangles-traces-and-locality-decorated-ends` |
| VIII.6 Traversal Reversal | **F** — X.6 largely fills this; clarify trace evaluation shorthand. | `book/chapters/tangles-traces-and-locality/traversal-reversal.tex`<br>`sec:tangles-traces-and-locality-traversal-reversal` |
| VIII.7 Orientation Collisions on Open Strands | **S** — X.5 notation/counts with VI dependencies. | `book/chapters/tangles-traces-and-locality/orientation-collisions-on-open-strands.tex`<br>`sec:tangles-traces-and-locality-orientation-collisions-on-open-strands` |
| VIII.8 Boundary Matchings | **S** — X.16 pairing definition; X.22 later closure example. | `book/chapters/tangles-traces-and-locality/boundary-matchings.tex`<br>`sec:tangles-traces-and-locality-boundary-matchings` |
| VIII.9 Composition and Gluing | **P** — X.7 identity/X.16/25 interface, not full gluing construction/proofs. | `book/chapters/tangles-traces-and-locality/composition-and-gluing.tex`<br>`sec:tangles-traces-and-locality-composition-and-gluing` |
| VIII.10 Closure | **P** — X.22 matching closure counts; define closure independently of f_0 first. | `book/chapters/tangles-traces-and-locality/closure.tex`<br>`sec:tangles-traces-and-locality-closure` |
| VIII.11 Exterior Contexts | **S** — X.4 exterior obligation/X.25 substitution/additivity; X.22 counterexample later. | `book/chapters/tangles-traces-and-locality/exterior-contexts.tex`<br>`sec:tangles-traces-and-locality-exterior-contexts` |
| VIII.12 Faces and Regions in a Disk | **G** — No cap/auxiliary-boundary facial-walk or region exposition in X. | `book/chapters/tangles-traces-and-locality/faces-and-regions-in-a-disk.tex`<br>`sec:tangles-traces-and-locality-faces-and-regions-in-a-disk` |
| VIII.13 Reidemeister Moves for Tangles | **S** — Geometric X.25/IV moves; evaluation obligations stay X. | `book/chapters/tangles-traces-and-locality/reidemeister-moves-for-tangles.tex`<br>`sec:tangles-traces-and-locality-reidemeister-moves-for-tangles` |

### Chapter IX

| Destination | Coverage/source | File and existing placeholder label |
| --- | --- | --- |
| IX.1 Magmas and Binary Tree Evaluations | **S** — X.8/X.15 object and assumptions; general versus uniform operation. | `book/chapters/the-algebra-of-smoothing/magmas-and-binary-tree-evaluations.tex`<br>`sec:the-algebra-of-smoothing-magmas-and-binary-tree-evaluations` |
| IX.2 Primitive Evaluations | **F** — X.9 primitive evaluations/term algebra. | `book/chapters/the-algebra-of-smoothing/primitive-evaluations.tex`<br>`sec:the-algebra-of-smoothing-primitive-evaluations` |
| IX.3 Resolution Operators | **P** — X.15 domain/A/B material seeds definitions; operator theory remains. | `book/chapters/the-algebra-of-smoothing/resolution-operators.tex`<br>`sec:the-algebra-of-smoothing-resolution-operators` |
| IX.4 Commuting Resolutions | **S** — X.15 interchange and node-value corollary. | `book/chapters/the-algebra-of-smoothing/commuting-resolutions.tex`<br>`sec:the-algebra-of-smoothing-commuting-resolutions` |
| IX.5 Mediality | **S** — X.19 medial law, identity consequence and medial mod-five example. | `book/chapters/the-algebra-of-smoothing/mediality.tex`<br>`sec:the-algebra-of-smoothing-mediality` |
| IX.6 Permutations of Smoothing Order | **S** — X.15 adjacent-transposition argument; avoid duplicated IX.4 proof. | `book/chapters/the-algebra-of-smoothing/permutations-of-smoothing-order.tex`<br>`sec:the-algebra-of-smoothing-permutations-of-smoothing-order` |
| IX.7 Universal Order Independence | **P** — X.19 universal sufficiency, not universal necessity. | `book/chapters/the-algebra-of-smoothing/universal-order-independence.tex`<br>`sec:the-algebra-of-smoothing-universal-order-independence` |
| IX.8 Orbits and Restricted Mediality | **P** — X.19 realized-input restriction motivates it; orbit development absent. | `book/chapters/the-algebra-of-smoothing/orbits-and-restricted-mediality.tex`<br>`sec:the-algebra-of-smoothing-orbits-and-restricted-mediality` |
| IX.9 Realizable Quadruples | **P** — X.9 term caveat/X.19 warning, no realization theorem. | `book/chapters/the-algebra-of-smoothing/realizable-quadruples.tex`<br>`sec:the-algebra-of-smoothing-realizable-quadruples` |
| IX.10 Tutte Magmas | **P** — X.19 bracket-magma precedent, not Tutte-magma definition. | `book/chapters/the-algebra-of-smoothing/tutte-magmas.tex`<br>`sec:the-algebra-of-smoothing-tutte-magmas` |
| IX.11 A Strictly Nonmedial Example | **G** — Mod-five example is medial; no strictly nonmedial example. | `book/chapters/the-algebra-of-smoothing/a-strictly-nonmedial-example.tex`<br>`sec:the-algebra-of-smoothing-a-strictly-nonmedial-example` |
| IX.12 Identities, Inverses and Cancellation | **S** — X.12 inverse argument/X.19 identity/fixed-point/division. | `book/chapters/the-algebra-of-smoothing/identities-inverses-and-cancellation.tex`<br>`sec:the-algebra-of-smoothing-identities-inverses-and-cancellation` |
| IX.13 Affine Operations and State Sums | **S** — X.19 classification and affine-fold theorem with constant. | `book/chapters/the-algebra-of-smoothing/affine-operations-and-state-sums.tex`<br>`sec:the-algebra-of-smoothing-affine-operations-and-state-sums` |
| IX.14 Primitive Discrimination and Invariant Discrimination | **S** — X.19 root/leaf distinction and X.10/33 applications; synthesis needed. | `book/chapters/the-algebra-of-smoothing/primitive-discrimination-and-invariant-discrimination.tex`<br>`sec:the-algebra-of-smoothing-primitive-discrimination-and-invariant-discrimination` |

### Chapter XI

| Destination | Coverage/source | File and existing placeholder label |
| --- | --- | --- |
| XI.1 Regular and Ambient Isotopy | **S** — X.14 circle equivalence/X.28 regular-isotopy distinction. | `book/chapters/framing-writhe-and-normalization/regular-and-ambient-isotopy.tex`<br>`sec:framing-writhe-and-normalization-regular-and-ambient-isotopy` |
| XI.2 Framing | **P** — X.28 motivation, without framed-link/ribbon-equivalence definition. | `book/chapters/framing-writhe-and-normalization/framing.tex`<br>`sec:framing-writhe-and-normalization-framing` |
| XI.3 Writhe | **F** — X.28 writhe definition/counting; effects go XI.5. | `book/chapters/framing-writhe-and-normalization/writhe.tex`<br>`sec:framing-writhe-and-normalization-writhe` |
| XI.4 Rotation Number and Whitney Degree | **S** — X.14 rotation definition/witness, not full Whitney theory. | `book/chapters/framing-writhe-and-normalization/rotation-number-and-whitney-degree.tex`<br>`sec:framing-writhe-and-normalization-rotation-number-and-whitney-degree` |
| XI.5 The Effect of Reidemeister Moves | **S** — X.14 rotation/X.28 writhe effects with stated scope. | `book/chapters/framing-writhe-and-normalization/the-effect-of-reidemeister-moves.tex`<br>`sec:framing-writhe-and-normalization-the-effect-of-reidemeister-moves` |
| XI.6 Group Actions on Evaluations | **P** — X.28 one permutation and iterates seed Z-action, not general action theory. | `book/chapters/framing-writhe-and-normalization/group-actions-on-evaluations.tex`<br>`sec:framing-writhe-and-normalization-group-actions-on-evaluations` |
| XI.7 Twist Equivariance | **S** — X.28 uniform invertible curl action and context hypotheses. | `book/chapters/framing-writhe-and-normalization/twist-equivariance.tex`<br>`sec:framing-writhe-and-normalization-twist-equivariance` |
| XI.8 The Normalization Theorem | **F** — X.28 normalization proposition/proof fills stated one-action result. | `book/chapters/framing-writhe-and-normalization/the-normalization-theorem.tex`<br>`sec:framing-writhe-and-normalization-the-normalization-theorem` |
| XI.9 The Correspondence Between Invariants and Equivariant Evaluations | **G** — No converse/correspondence theorem. | `book/chapters/framing-writhe-and-normalization/the-correspondence-between-invariants-and-equivariant-evaluations.tex`<br>`sec:framing-writhe-and-normalization-the-correspondence-between-invariants-and-equivariant-evaluations` |
| XI.10 Writhe and Rotation Equivariance | **P** — Separate writhe/rotation data, no joint equivariance theory. | `book/chapters/framing-writhe-and-normalization/writhe-and-rotation-equivariance.tex`<br>`sec:framing-writhe-and-normalization-writhe-and-rotation-equivariance` |
| XI.11 Commuting Kink Transformations | **G** — No commuting two-kink action theorem. | `book/chapters/framing-writhe-and-normalization/commuting-kink-transformations.tex`<br>`sec:framing-writhe-and-normalization-commuting-kink-transformations` |
| XI.12 An Example from Collision Parity | **G** — X.29 uses collision-pair minima/counts, not parity normalization example. | `book/chapters/framing-writhe-and-normalization/an-example-from-collision-parity.tex`<br>`sec:framing-writhe-and-normalization-an-example-from-collision-parity` |

### Chapter XII

| Destination | Coverage/source | File and existing placeholder label |
| --- | --- | --- |
| XII.1 State Sums | **F** — X.30 matching-module construction/gluing. | `book/chapters/state-sums-and-classical-invariants/state-sums.tex`<br>`sec:state-sums-and-classical-invariants-state-sums` |
| XII.2 The Kauffman Bracket | **S** — X.31 elementary tangles/weights, supported by X.30. | `book/chapters/state-sums-and-classical-invariants/the-kauffman-bracket.tex`<br>`sec:state-sums-and-classical-invariants-the-kauffman-bracket` |
| XII.3 The Loop Value | **S** — X.31 loop derivation; resolve XII.4 order. X.17 explains R1 insufficient. | `book/chapters/state-sums-and-classical-invariants/the-loop-value.tex`<br>`sec:state-sums-and-classical-invariants-the-loop-value` |
| XII.4 Reidemeister Invariance of the Bracket | **S** — X.18/21/31 skein algebra/X.17 curl defect; editorial consolidation needed. | `book/chapters/state-sums-and-classical-invariants/reidemeister-invariance-of-the-bracket.tex`<br>`sec:state-sums-and-classical-invariants-reidemeister-invariance-of-the-bracket` |
| XII.5 Writhe Normalization | **S** — X.28 specialization citing XI normalization. | `book/chapters/state-sums-and-classical-invariants/writhe-normalization.tex`<br>`sec:state-sums-and-classical-invariants-writhe-normalization` |
| XII.6 The Jones Polynomial | **P** — X.28/31 t=A^(-4) mentions; full Jones definition/variables needed. | `book/chapters/state-sums-and-classical-invariants/the-jones-polynomial.tex`<br>`sec:state-sums-and-classical-invariants-the-jones-polynomial` |
| XII.7 The Tait-Graph Dictionary | **F** — X.27 dictionary with hypotheses. | `book/chapters/state-sums-and-classical-invariants/the-tait-graph-dictionary.tex`<br>`sec:state-sums-and-classical-invariants-the-tait-graph-dictionary` |
| XII.8 The Tutte Polynomial | **P** — X.27 formula/X.19 precedent, no Tutte definition/evaluation derivation. | `book/chapters/state-sums-and-classical-invariants/the-tutte-polynomial.tex`<br>`sec:state-sums-and-classical-invariants-the-tutte-polynomial` |
| XII.9 Linking Number | **F** — X.26 definition/examples/classical invariance and Lean scope. | `book/chapters/state-sums-and-classical-invariants/linking-number.tex`<br>`sec:state-sums-and-classical-invariants-linking-number` |

### Chapter XIII

| Destination | Coverage/source | File and existing placeholder label |
| --- | --- | --- |
| XIII.1 Representations, Observations and Evaluations | **S** — X.20 observation/barrier contrasted with X.3 and VI full traces. | `book/chapters/information-loss-and-distinguishing-power/representations-observations-and-evaluations.tex`<br>`sec:information-loss-and-distinguishing-power-representations-observations-and-evaluations` |
| XIII.2 Information Retained by Numerical Trees | **S** — X.20 addressed record/losses, distinct from XIII.3 theorem. | `book/chapters/information-loss-and-distinguishing-power/information-retained-by-numerical-trees.tex`<br>`sec:information-loss-and-distinguishing-power-information-retained-by-numerical-trees` |
| XIII.3 Recovering Crossing Count and Writhe | **S** — X.20 extremes/X.15 R1-answer consequences; C1 hold point. | `book/chapters/information-loss-and-distinguishing-power/recovering-crossing-count-and-writhe.tex`<br>`sec:information-loss-and-distinguishing-power-recovering-crossing-count-and-writhe` |
| XIII.4 The Cost of Discarding a Circle | **F** — X.23 trefoil obstruction/proof. | `book/chapters/information-loss-and-distinguishing-power/the-cost-of-discarding-a-circle.tex`<br>`sec:information-loss-and-distinguishing-power-the-cost-of-discarding-a-circle` |
| XIII.5 Collision Distributions | **S** — X.5 weak compositions/X.33 moving-pair example, not all attainable tuples. | `book/chapters/information-loss-and-distinguishing-power/collision-distributions.tex`<br>`sec:information-loss-and-distinguishing-power-collision-distributions` |
| XIII.6 Individual Circles and Their Decorations | **S** — X.33 augmented record/limits; X.16 source/generated distinction. | `book/chapters/information-loss-and-distinguishing-power/individual-circles-and-their-decorations.tex`<br>`sec:information-loss-and-distinguishing-power-individual-circles-and-their-decorations` |
| XIII.7 Containment and Exterior Dependence | **S** — X.23 containment/X.22 closures; placement assumed, not constructed. | `book/chapters/information-loss-and-distinguishing-power/containment-and-exterior-dependence.tex`<br>`sec:information-loss-and-distinguishing-power-containment-and-exterior-dependence` |
| XIII.8 Primitive Values and Normalized Values | **S** — X.29 normalized fold/X.33 necessary distinction; X.19 pointer. | `book/chapters/information-loss-and-distinguishing-power/primitive-values-and-normalized-values.tex`<br>`sec:information-loss-and-distinguishing-power-primitive-values-and-normalized-values` |
| XIII.9 Mutation | **S** — X.32 mutation lemmas/theorem, knot-only scope/C1. | `book/chapters/information-loss-and-distinguishing-power/mutation.tex`<br>`sec:information-loss-and-distinguishing-power-mutation` |
| XIII.10 Obstructions to Completeness | **S** — X.32 reversal/incompleteness after XIII.9. | `book/chapters/information-loss-and-distinguishing-power/obstructions-to-completeness.tex`<br>`sec:information-loss-and-distinguishing-power-obstructions-to-completeness` |
| XIII.11 Computational Comparisons | **P** — X.33 open protocol/X.29 conditional test/X.34 evidence, no completed large comparison. | `book/chapters/information-loss-and-distinguishing-power/computational-comparisons.tex`<br>`sec:information-loss-and-distinguishing-power-computational-comparisons` |
| XIII.12 Research Directions | **S** — X.33 open experiment/X.34 status/X decorated-R3 pointers; synthesis needed. | `book/chapters/information-loss-and-distinguishing-power/research-directions.tex`<br>`sec:information-loss-and-distinguishing-power-research-directions` |

## Proposed bounded implementation assignments

Each ends with the established **draft** build and checks of transitive inputs,
duplicate/undefined labels, references/citations and preserved statements,
proofs/figures. Refresh preservation baseline first, following Assignment A.
Intermediate placeholders and cosmetic warnings may remain. No Lean build is
implied. These proposals do not authorize implementation.

| Assignment | Bounded scope and stopping point | Class / prerequisites |
| --- | --- | --- |
| B.2 — Classical whole sections | X.26 → XII.9, X.27 → XII.7, X.30 → XII.1. Remove old inputs, preserve old/new anchors, add only transitions. | M + small E; no convention/Tutte repair. |
| B.3 — VIII vocabulary | X.16 → VIII.1–4/8/11, X.5 → VIII.5/7, X.6 → VIII.6. Keep nested inputs single-owned. Move distribution tail to XIII.5 or retain intact temporarily. | M/E; circle scope decision; no gluing implementation. |
| B.4 — Locality/composition | X.4 angle/support and X.18 incidence; X.7 and geometric/substitution X.25 → VIII.9/11/13. Keep evaluation questions in X. | E after B.3; preserve disk/seam hypotheses. |
| B.5a — Recursion/interchange | X.8/9 and foundational X.15 → IX.1–6. Preserve definitions/proofs, consolidate short repeated introductions only. | M/E; general kappa versus star explicit. |
| B.5b — Conditional algebra | X.12 algebra and X.19 → IX.5/7/9/12–14; retain X interpretation pointers. | E after B.5a; no new necessity/nonmedial/Tutte result. |
| B.6 — Circle model/normalization | X.14 → V.10–12/XI; X.28 general theorem → XI. Keep X qualification. | E; C5 review before corrections; no stronger action theorem. |
| B.7 — Bracket account | Skein X.17/18/21 and X.31 → XII.2–5. Keep X geometry, detailed derivation/labels; choose loop-value order. | E/J before consolidation: C1 bridge and XII.3/4 decision. Pure moves may retain qualifications without validating them. |
| B.8a — Observations/deletion | X.20/X.23 and X.15 R1-answer consequences → XIII.1–4/7. | M/E; convention-sensitive formulas remain qualified. |
| B.8b — Exteriors/mutation/records | X.22/29/32/33 → XIII.5–12. Keep mutation proof units and open experiments. | E after vocabulary/XI/XII; no invented comparison or mutation repair. |
| B.9 — Reconnect X/status | Reorder retained question/register/generators/moves/evidence; rewrite introduction/time-dependent prose; review broad references; distribute X.34 application evidence. | E; no new theorem/comprehensive duplication audit/decorated-R3 resolution. |

Temporary extra subsections under destination headings are acceptable. Editorial
consolidation is not permission to drop anchors or abbreviate proofs. Commission
new P/G exposition separately rather than conceal it in relocation work.

## Decisions requiring author input

1. Move C1-sensitive blocks verbatim with existing qualifications first, or
   commission a fixed-port/signed-weight adapter review before B.7/B.8?
2. Approve the shorter X and subsection splits, or prefer whole labelled blocks
   moved first with consolidation deferred?
3. Keep XII.3 before XII.4 with relation preview/proof later, or change the
   derivation order?
4. Approve X.14's split between representation facts in V and topology in XI,
   retaining X's ordinary-versus-decorated consequence?
5. Confirm that VII reconstruction, VIII.12, IX stronger algebra, XI stronger
   actions and full Jones/Tutte expositions remain unfilled pending separate work?

The inventories above complete this matrix with exact source paths, labels,
reference keys, subsection boundaries and destination coverage. No relocation,
mathematical repair, new proof or LaTeX edit has been undertaken in B.1.
