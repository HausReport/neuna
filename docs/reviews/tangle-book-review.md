# Light review and completion specification: tangles and invariant requirements

Reviewed committed material from `7cec426` through `d9c3862`. This is a light
consistency/mathematics review, not a full Lean proof audit or book rebuild.
Concurrent uncommitted Lean changes were excluded.
No book or implementation files were edited by this review.

## Findings to fix before expanding the chapter

### 1. R2: collision-free does not always mean identity (high priority)

`r2-and-smoothing.tex`, theorem `thm:r2-identity-leaf` and the following
four-cases remark, identify the unique collision-free state with the straight
R2-free tangle for parallel and antiparallel orientations alike. The local
zero-or-two lemma proves uniqueness of a collision-free state, not its
boundary connectivity. This identification fails for antiparallel strands.

I checked the existing Python `r2_pair()` after reversing the orientation of
`s2` while keeping all geometry and overpasses fixed. The original boundary
pairing is `{a-c, b-d}`. The complete states give the following table. A/B here denote Python
`adjacentA`/`adjacentB` in that fixture's port frame; this does not resolve the
outstanding general port-zero correspondence with the book:

| A/B state | Collisions | Boundary pairing | Closed components |
| --- | ---: | --- | ---: |
| AA | 0 | `{a-b, c-d}` | 1 |
| AB | 2 | `{a-b, c-d}` | 0 |
| BA | 2 | `{a-b, c-d}` | 0 |
| BB | 4 | `{a-c, b-d}` | 0 |

For the parallel version, BB is collision-free and has the identity pairing.
Thus the universal multiset of counts `{0,2,2,4}` remains correct; the identity
leaf's collision count depends on co-orientation. This is a finite executable
counterexample to the stated universal identification, not a new general proof.

Required correction: separate the geometric I/E connectivity classification
from the P/R compatibility classification. Rewrite every later use of
"unique collision-free identity" accordingly, including the tangle R2 TODO
and the uniformity discussion in `minimal-generating-sets.tex`.

### 2. Substitution claims are too strong (high priority)

`reidemeister-moves-for-tangles.tex:51-75` makes two incorrect general claims.

- Local state-sum weights alone do not guarantee scalar substitution. Gluing
  can create different numbers of circles depending on boundary pairing;
  the exterior is not generally a fixed scalar factor. Two crossing-free
  two-tangles I and E both have zero internal circles, but an exterior closing
  can make I into two circles and E into one. A scalar that forgot their
  boundary pairing therefore need not respect that closing. Use a
  boundary-sensitive skein-module value or prove the particular scalar's
  contextual property.
- A move-obstruction functional need not fail substitution. Writhe is additive
  under compatible gluing, is preserved by R2/R3, and detects R1. It is already
  a counterexample to the assertion that a substitutive functional can never
  witness failure of a generating set.

The collision-count problem at lines 78-86 also needs a specified functional.
For total interior-joint count and orientation-compatible gluing that inserts
no smoothing joints at the seams, additivity is available. A per-strand
collision multiset or arbitrary tree functional needs more boundary/context
information; those are different questions.

### 3. R1 does not change the fixed boundary pairing

`reidemeister-moves-for-tangles.tex:97-106` says removing a curl on a boundary
arc changes which ports are joined. A genuine R1 move supported inside the
disk preserves that pairing. With two endpoints there is only one possible
pairing in any event. The open-arc curl belongs in the same local R1 argument;
it is not an additional port-changing case.

The framing question at lines 143-148 is also answerable now. A fixed boundary
does not absorb the bracket's curl factor. Distinguish ambient isotopy
(including R1) from framed/regular isotopy; normalize the bracket when the
former is intended. Do not suggest every R2/R3-invariant functional admits a
writhe correction without first proving its curl response has that form.

### 4. Interchange needs a precise domain and quantifier

In `recursive-tree-functionals.tex:36-66,99-146`, F is defined on trees of
ordinary diagrams, but recursion/order invariance then evaluates trace-rooted
subtrees. Include all rooted trace smoothing trees in the domain.

The interchange identity must apply to the four *evaluated residual subtrees*
below any two-crossing square, for every common order of the remaining
crossings. Values of four terminal leaves alone do not cover adjacent swaps
higher in a larger tree. Apply order invariance to the square's trace as a
root; do not infer equality of its values merely from equality after an
arbitrary, potentially non-injective prefix of combining maps.

Also remove the claim that node values are independent of how many crossings
remain. Order independence says that the same decorated trace has the same
value. With leaf value 1 and combining map addition, an order-independent
node has value `2^r`, where r is its remaining crossing count.

### 5. The Temperley--Lieb algebra is not free of zero divisors

`kauffman-bracket.tex:234-246` says a product of tangles can vanish only if a
factor vanishes. Its own relation supplies a counterexample:
`E(E - delta I) = 0`. Retain the intended argument using the free diagram
basis: `q(E1-E2)=0` implies the scalar q is zero. To cancel the additional
factor b, assume b is a unit (as the later derivation does), or specify a
suitable coefficient domain. The final bracket specialization remains usable.
Also correct the swapped a-squared/b-squared underbrace explanations in the
R2 multiplication display.

## Proposed completion work, in order

### Patch A: correct the claims above

Make this a correctness patch before deleting instructional TODOs. Add a
parallel/antiparallel R2 table with endpoint pairings, free/edge circles and
joint counts. Add corresponding small Lean regression examples, without
claiming an unproved general geometric move theorem.

Tighten the circle-orientation prose to *isolated* circles. The precise lemma
and corollary already say that; the opening sentence and corollary heading
say the broader "unknotted component". Reversing an unknotted component linked
to another can change linking number, so preserve the isolation qualification.

### Patch B: finish material that is already determined

| File / note | Finished replacement | Scope |
| --- | --- | --- |
| `tangles.tex`, introductory section TODO | Define projected oriented tangles, `Tangle n m`, source circles, traces, endpoint blocks, compatible exterior gluing and closures. | Use n crossings and 2m endpoints, not "two boundary counts". |
| `linking-number.tex`, first-complete-example TODO | Define the half signed mixed-crossing sum; explain integrality, R1/R2/R3 invariance, unlink value and a signed Hopf example. | Distinct planar components; classical move proof, with existing Lean parity/computation cited separately. |
| `framing-writhe-and-normalization.tex` | Define writhe once per crossing; give the bracket curl factors and derive `(-A^3)^(-w)` normalization; explain that fixed tangle endpoints do not change the local calculation. | Conditional correction for the bracket, not an automatic repair for arbitrary F. |
| `what-the-checks-establish.tex` | A claim/status/location table covering general Lean structural lemmas, finite kernel checks, Python comparisons, classical theorems, and outstanding move/gluing obligations. | Correct the table after Patch A; no assertion of general formal Reidemeister invariance. |
| `minimal-generating-sets.tex`, citation-check note | Complete the existing Polyak bibliography entry with issue 4, pages 399--411 and DOI `10.4171/QT/10`; remove the resolved note. | Verified against the publisher. |

The tangle introduction should also fix its current figure: it marks eight
boundary points but the sole arc ends at two different, unmarked points.
Use a valid one-arc/two-endpoint picture or attach strands to all eight points.
Write "immersed strands with crossing data" rather than embedded planar arcs
if crossings are allowed. Replace the incorrect citation describing
`collision_joints_subset_smooth` as an unsmoothed-vertex exclusion theorem;
that theorem establishes persistence, whereas `not_collision_at_unsmoothed`
establishes exclusion. Say counts *agree for* complete states, not *only for*
complete states: an unresolved one-component curl already has both counts 1.

A mathematical closure can be defined in prose now, but the existing Lean
zero-boundary adapter is not a general closure/gluing implementation. State
that distinction explicitly rather than claiming that code already exists.

### Patch C: fill structural exposition after its assumptions are fixed

- `the-state-sum.tex`: define the coefficient ring, free module on crossing-free
  boundary matchings, the circle relation, and bilinear gluing. Derive the
  smoothing state sum and substitution there. Make forgetting collision and
  orientation decorations explicit when forming the bracket quotient.
- `tait-graph-dictionary.tex`: consolidate the existing local dictionary and
  distinguish checkerboard/A-B edge type from oriented writhe sign. The
  Kauffman bracket is unoriented; changing a component's orientation is not
  itself a change to its bracket.
- Replace the two "not seen" conjectures in `recursive-tree-functionals.tex`
  by short propositions: insert curls, once for writhe and k times for crossing
  count. Require a diagram with a strand to support the insertion; the empty
  link is an exception to the universal crossing-count wording. Recursion and
  order invariance are unnecessary beyond any role they already play in defining
  a diagram's root value; curl insertion is the additional argument needed.

### Leave genuine open work explicit

Do not remove the universal R3/trigon and fixed-boundary family-comparison
obligations just because finite R3aHigh/R3aLow data agree after a boundary
relabeling. That is not an identity with endpoint labels fixed. Retain these
as precise problems, including the required gluing/substitution hypotheses.
Likewise, the general two-endpoint-per-strand theorem, full closure code,
R1 well-formedness preservation and a universal geometric move formalization
remain separate Lean work unless independently proved.

## Acceptance criteria

1. No instructional section TODO is removed until its replacement text exists.
2. Existing labels/Lean references stay valid; each cited theorem says what
   the prose attributes to it.
3. Recheck the R2 counterexample, a Hopf orientation reversal, the open-arc
   curl and the I/E closing example.
4. Rebuild the book and inspect the repaired figures and references. Run
   targeted Lean tests for any added examples. Keep concurrent in-progress
   source changes outside this work unless explicitly included later.
5. Keep classical arguments, finite computation and general Lean proofs
   distinguishable in the finished status table.

Publisher record for the citation completion:
[Polyak, Quantum Topology 1 (2010), no. 4, 399--411](https://ems.press/journals/qt/articles/3910).
