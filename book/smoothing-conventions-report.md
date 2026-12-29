# Assignment C.1 — smoothing conventions

## Result and authoritative dictionary

The trace convention is unchanged: **A = adjacentB; B = adjacentA**.
The legacy signed Gauss smoother and the bracket calculator use a different
instruction convention. The book now distinguishes those instructions as
**A_G/B_G**, rather than giving both meanings to unqualified A/B.

The authoritative book passage is
[Local Smoothings](chapters/the-link-as-a-tree/local-smoothings.tex), at the
new anchor `subsec:local-smoothing-conventions`. Existing labels are retained.
No Lean, legacy smoother, catalog, checker, chapter input or relocation was changed.

| Instruction | Lean geometric constructor | Pairing | Previous book name |
| --- | --- | --- | --- |
| Fixed A | `TraceSmoothing.a = adjacentB` | (0,3), (1,2); p ↦ 3−p | s_U |
| Fixed B | `TraceSmoothing.b = adjacentA` | (0,1), (2,3); p ↦ 1−p | s_L |

Put h=1 when the arrows at ports 0 and 1 agree, otherwise h=0. Put e=+1
when ports 0/2 are over, e=−1 when ports 1/3 are over. The existing arrow
law fixes the opposite ports, giving the following complete local table.
P means compatible, R incompatible (two generated collisions).

| Overpass | h | Crossing sign | Fixed A | Fixed B | A_G | B_G |
| --- | ---: | --- | --- | --- | --- | --- |
| even | 0 | positive | R | P | fixed B | fixed A |
| even | 1 | negative | P | R | fixed B | fixed A |
| odd | 0 | negative | R | P | fixed A | fixed B |
| odd | 1 | positive | P | R | fixed A | fixed B |

Equivalently, sign=e(1−2h). Compatibility reads only the arrows/pairing;
the crossing sign additionally reads the overpass assignment. The link
importer normalizes the incoming overport to 0, so all imported link sources
are even-over. The tangle importer uses the same normalization, while a
hand-constructed tangle can carry either over assignment.

The local A_G resolution pairs an overport p with p+1; B_G pairs it with
p−1. Thus A_G=P at a positive crossing and A_G=R at a negative one,
matching `Bracket.preservesTraversal`. This is a local correspondence, not
a theorem equating recursively reoriented legacy output with a persistent
decorated trace.

### Frames, switching and reflection

| Operation/comparison | Fixed A/B | Overpass parity | Oriented sign |
| --- | --- | --- | --- |
| Cyclic reindex p′=p+k, k even | preserved | preserved | preserved |
| Cyclic reindex p′=p+k, k odd | exchanged | exchanged | preserved |
| Switch over/under, leave ports/arrows fixed | preserved | exchanged | reversed |
| Reflect with labels p′=−p | exchanged | preserved | reversed |
| Reflect with labels p′=1−p | preserved | exchanged | reversed |

More generally reflection p′=k−p exchanges fixed letters for even k,
preserves them for odd k. The physical image of a pairing is obtained by
conjugating it by the specified port bijection. Switching over/under does
not reindex any dart. Restoring the even-over import convention after a
switch involves an odd shift, which does exchange fixed letters. These
different comparisons explain why a blanket global swap is inadequate.

In the diagnostic picture frame `(n0,n1,s1,s0)=(0,1,2,3)`, fixed A=I
(through), fixed B=E (cup–cap). Printing order `n0,n1,s0,s1` is not cyclic
order. With both strands downward, P=I independently of overpass; positivity
in this picture requires the odd passage over. Thus the positive braid's
I=A_G is also fixed A in that picture, but fixed B after even-over import.

Checkerboard channels are independent names. With sector (0,1) black,
fixed A opens the black channel and fixed B the white channel. Swapping
the reference colouring or port-zero parity changes that dictionary.

### Bracket and writhe

Write z for the bracket variable (usually printed A in existing formulas).

| Frame | Weight on fixed A | Weight on fixed B |
| --- | --- | --- |
| even-over | z^−1 | z |
| odd-over | z | z^−1 |
| overpass-relative instructions | z on A_G | z^−1 on B_G |

The loop factor remains δ=−z²−z^−2. The reduced nonempty closed state has
factor δ^(c−1); an open matching with q separate circles has δ^q.
For a static fixed state its exponent is the sum of −e over A choices and
+e over B choices. For an even-over source this is #B−#A, whereas the
legacy bracket expansion exponent is #A_G−#B_G. The positive/negative curl
factors remain −z³/−z^−3, normalization remains (−z³)^−w, and the Jones
substitution remains t=z^−4. No inversion of the bracket variable is needed
when the weights are attached to the correct geometric resolutions.

With no inherited collisions and all overpasses even, fixed extremes have
q_A=2N_+, q_B=2N_−, so N=(q_A+q_B)/2 and **w=(q_A−q_B)/2**.
The existing signed result has the opposite difference for the explicitly
renamed legacy extremes q_A^G/q_B^G. Its proof/assumptions were not strengthened.
With varying overpass parity, unweighted fixed extremes alone do not recover
writhe: an overpass switch changes sign but leaves those collisions unchanged.

## Source evidence

The dictionary was read against these existing declarations:

- `Representations/Trace/Core.lean`: `TraceSmoothing.a`, `.b`, `.port`,
  `compatibleChoice`, `compatible_iff`, `collisionPorts_card`, `overDart`.
- `Representations/CrossingSign.lean`: `crossingSignFrom`; and
  `Representations/Tangle/Sign.lean`: `signOf` with an explicit over assignment.
- `Representations/GaussDart/Basic.lean`: `Gauss.port` maps incoming over
  to 0, incoming positive under to 3 and incoming negative under to 1.
  `Gauss.assemble` retains these arrows/edges. `Trace/OfCode.lean` wraps it.
- `Representations/PortBridge.lean`: cyclic named-port correspondence.
- `FRED/Link.lean` and `FRED/Tangle.lean`: fixed `.a` then `.b` children.
- `Bracket/Smoothing.lean`: sign-dependent `preservesTraversal` and splice,
  including later reorientation/sign correction; no implementation changes.
- `Metrics/KauffmanBracket.lean`, `Tests/Polynomials.lean` and
  `Examples/SmoothingExamples.lean`: existing legacy weights/curl/trefoil values.

## Checks against examples

Small Lean stdin evaluations used the already built modules and actual FRED
nodes. They did not introduce a source file or new traversal implementation.
Pairs below are **(strand components, generated collisions)**. No complete
Lean build/test suite was run.

| Imported fixture | Fixed A leaf | Fixed B leaf |
| --- | --- | --- |
| positive curl `[[O1+U1+]]` | (1,2) | (2,0) |
| negative curl `[[O1-U1-]]` | (2,0) | (1,2) |
| catalog omega_1a_right | (1,2) | (2,0) |
| catalog omega_1b_right | (2,0) | (1,2) |

The hand-built `Examples.Tangles.Curl` and `CurlB` both evaluate positive
under their supplied over assignments, but use even and odd overpasses
respectively. Their A/B collision counts are (2,0) and (0,2). This directly
demonstrates why sign alone does not determine compatibility in arbitrary
fixed frames. Nearby source comments giving older sign descriptions were
not edited; their maintenance is outside the permitted book-only changes.
Catalog omega names are fixture names, not a newly verified identification
with all of Polyak's numbered oriented schemas.

| Fixed address | Right trefoil | Left trefoil | omega_3a_left | omega_3a_right |
| --- | --- | --- | --- | --- |
| AAA | (3,6) | (2,0) | (3,4) | (3,4) |
| AAB | (2,4) | (1,2) | (3,6) | (3,6) |
| ABA | (2,4) | (1,2) | (3,2) | (3,2) |
| ABB | (1,2) | (2,4) | (3,4) | (3,4) |
| BAA | (2,4) | (1,2) | (3,2) | (3,2) |
| BAB | (1,2) | (2,4) | (3,4) | (3,4) |
| BBA | (1,2) | (2,4) | (4,0) | (4,0) |
| BBB | (2,0) | (3,6) | (3,2) | (3,2) |

Schedules here use internal indices [0,1,2]. The imported right and left
trefoil writhes are +3 and −3, confirmed by their fixed extremes. Catalog
cyclic R3 sources both have internal sign order (+,+,−), hence Seifert
address BBA. The book's P/R table remains unchanged: only its claimed
conversion to A/B needed correction to (R,R,P) for fixed all-A.

For catalog `omega_2a_right`, the default internal schedule [0,1] gives
AA=(2,2), AB=(2,0), BA=(3,4), BB=(2,2). Internal signs are (−,+).
Canonicalization reverses/reorders the written arcs before internal crossing
allocation; internal indices 0,1 correspond to written crossing labels 2,1.
For the book's explicitly written labels 1 positive, 2 negative and that
written schedule, R is fixed A first and fixed B second. Consequently
star_1(x,y)=x star y and star_2(x,y)=y star x. Those statements are consistent,
not competing R2 branch conventions.

The current right catalog R3 code also renames the book's corresponding
crossings: its written labels (1,3,2) correspond to book-right (2,1,3).
After canonicalization internal right order is book-right (2,1,3), while
left internal order is book-left (1,2,3). Equality of the numerical rows
above is not a proof of a labelled decorated-state correspondence.

The existing legacy bracket calculator was evaluated on both curls and both
trefoils, giving −z³, −z^−3, −z⁵−z^−3+z^−7 and
z⁷+z³−z^−5 respectively. For example, the positive fixed curl has weighted
sum z^−1+zδ=−z³. From the right-trefoil fixed leaves the corresponding sum is
z^−3δ²+3z^−1δ+3z+z³δ, giving the same right-trefoil bracket.
Assigning the legacy weights to fixed letters without converting them would
instead interchange these mirror-polynomial conventions.

Existing checkers ran unchanged with `python3 -B`:

- `book/code/r1_smoothing_check.py`: all loop placements/orientations passed.
- `book/code/r2_smoothing_check.py`: both connectivity and collisions for all
  four strand-orientation choices passed. I/E is its geometric frame.
- `book/code/r3_smoothing_check.py`: open Temperley–Lieb cancellation and
  collision strata passed; its weighted I/E terms are not automatic FRED names.
- `book/code/trace_information_check.py`: cyclic P/R fixture, closures,
  numerical records and legacy signed-address formulas passed. This checker
  does not prove a fixed-port representation adapter or general mutation theorem.

## Corrections made and their limits

- Added fixed/legacy/compatibility/sign/weight tables and frame-change rules
  to Local Smoothings, including the fixed extreme-leaf writhe sign.
- Removed the blanket claim that planar reflection always exchanges fixed
  letters; specified the reflected port identification. Corrected unchanged-frame
  crossing switching to preserve fixed addresses, and retained the mirror
  proposition's complementary-value condition as a separate hypothesis.
- Distinguished legacy extremes explicitly in the existing writhe theorem's
  notation. Its mathematical content and proof remain in their already declared
  signed convention; it is not asserted for arbitrary mixed-over fixed frames.
- Marked R1 equations and numerical normalized folds as legacy ordered examples,
  requiring opposite operation/child order for an even-over fixed reading.
- Gave the written-label R2 operand conversion and warned about internal index
  allocation. Marked the R2 figure as P/R display order, not fixed A/B order.
- Corrected the cyclic R3 all-A compatibility tuple and documented the separate
  braid picture frame. P/R and I/E tables and their algebra were retained.
- Attached bracket weights to A_G/B_G, or explicitly to geometric I/E tiles,
  including the Tait dictionary. Loop value, curl factors and normalization
  remain unchanged. No unrelated figure was regenerated.
- Added an explicit author-review notice before mutation's address argument;
  its lemma/theorem hypotheses and proofs were left unchanged.

## Outstanding author-review decisions

1. **Mutation transport:** the proof's two label exchanges are justified for
   overpass-relative bracket names or normalized frames, not arbitrary fixed
   frames. A general transport of the original dart data, frames and addresses
   through the mutation is needed before its same-address theorem is applied
   to FRED. This is the substantive stopping point; no replacement theorem or
   new proof was attempted.
2. **Legacy versus persistent recursive outputs:** the local dictionary does
   not identify a crossing-deleting algorithm that reorients surviving arcs
   with a trace retaining original arrows, joints and labels. A full adapter
   would require independently scoped specifications/proofs.
3. **Noncommutative applications:** R1/common-star and normalized count-fold
   formulas now clearly retain signed-address scope. Adopting fixed order as
   their primary presentation requires explicit opposite-operation conversion;
   mixed-over sources require crossing-dependent weights, not one global swap.
   No theorem was silently strengthened to cover those sources.
4. **Mirror obstruction:** the conditional complementary-value proposition is
   retained. Its hypothesis is not automatically supplied by unchanged-frame
   crossing switching; a chosen observation/functional must justify it.
5. **R2/R3 full decorated identification:** written labels, canonical internal
   indices, physical port frames and located joints must be matched. Local
   tables/numerical coincidence do not supply that nontrivial adapter or
   settle the existing fixed-boundary decorated-R3 problem.

## Files changed

- `book/chapters/the-link-as-a-tree/local-smoothings.tex` — authoritative dictionary.
- Under `book/chapters/requirements-for-link-invariants/`:
  `the-question.tex`, `reflection-and-crossing-switches.tex`,
  `numerical-tree-information.tex`, `analysis-of-r1.tex`,
  `r1-and-smoothing.tex`, `r2-and-smoothing.tex`, `r3-and-smoothing.tex`,
  `cyclic-r3-states.tex`, `numerical-writhe-correction.tex`,
  `the-state-sum.tex`, `kauffman-bracket.tex`, `tait-graph-dictionary.tex`,
  `numerical-tree-completeness.tex` — corrections/scopes above.
- `book/figures/r2-smoothing-tree.tex` — caption only.
- This report. The pre-existing untracked Assignment B matrix was not edited.

## Validation

Source checks: no removed existing mathematical label keys; no Lean/code/catalog
changes; `git diff --check` clean. Successful final Lean stdin probes used
existing modules; exploratory probe syntax/visibility mistakes were corrected
without changing repository sources. No full Lean build/test suite was run.

The single draft book build **passed** (exit 0), producing **366 pages**.
It used the established command:
`latexmk -g -lualatex -interaction=nonstopmode -halt-on-error main.tex`
from `book/`, with the unchanged draft default. No publication validation,
commit or push was performed. The final engine log has no undefined
references/citations, multiply-defined labels or missing characters. Existing
typesetting warnings were not polished and the book was not rebuilt for them.
The build log is /tmp/neuna-c1-draft-build.log.
