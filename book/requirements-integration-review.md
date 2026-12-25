# Requirements chapter integration review

Source: [Reidemeister Invariance](https://chatgpt.com/share/6b2d7da4-2894-83e9-9068-071daf8e1723), 63 messages. This review concentrates on the response rejecting the proposed orientation/chirality dichotomy and everything after it, including the checklist and literature discussion. The earlier ten-part research brief was also checked as context.

The tracked working tree was initially clean. The existing integration was in recent commits ending at f55e9eb; only `saveme/` was untracked. This review's edits remain uncommitted.

## Coverage

| Material | Assessment and action |
| --- | --- |
| Chirality and three orientations | Moved into the requirements chapter. Removed the Jones/Kauffman dichotomy. Qualified mirror blindness by equality of complementary leaf values; retained source crossing data can differ. |
| Identities | Added the proof comparing a left identity with a right identity, without associativity. Distinguished global, local and typed identities. One-sided identities alone need not be unique. |
| Primitive values | Preserved the constant-symbol interpretation and made the leaf domain include complete decorated traces with collisions. |
| Collision classification | Restricted losslessness to the alternating colour word. Added missing embedding, nesting and boundary-matching distinctions. Preserved source locations as extra data. |
| Component distributions | Added weak compositions for distinguished components versus partitions after forgetting order; fixed-source realisability is separate. |
| Two R2 trees | Retained the hand calculation with indentation. Identified its compressed observation explicitly, distinguished located mixed states and the new move target, and corrected free-circle terminology to edge circle. |
| Parentheses and fixed points | Corrected incompatible-first operand order with adapters; gave the general A/B equation. Fixed-point and cancellation arguments have explicit leaf/target equality hypotheses. |
| Mediality | Named the common-operation interchange law and proved sufficiency from the existing interchange result. Necessity remains restricted to realised quadruples. |
| Quasigroups | Added divisions, child recovery, the finite cardinality obstruction and conditional common-C R1 collapse. Separated recovering one child from recovering both. |
| Five-element algebra | Added the Cayley table, noncommutativity/nonassociativity witnesses, mediality, divisions, one-sided identity analysis and isolated R1 solution. Explicitly not an invariant construction. |
| Boundary and global reversal | Added angular freedom and boundary hierarchy. Distinguished disk-relative from vertex-relative directions. Global reversal preserves collision locations, exchanges colours and commutes with smoothing. |
| Root versus leaf invariance | Qualified P=N to ordinary tangles after forgetting source structure. Preserved conditional algebraic obstructions and separated them from invariance of whole curls. Updated the plane-model statement. |
| Literature and affine folds | Verified the bracket-magma paper and classification. Added a proof of the affine-fold formula including its constant contribution and the condition for shifting it away. Affine combination does not restrict the leaf map to circle counts. |
| Alexander connection | Included the elementary operation and invertibility condition, without identifying quandle colouring with smoothing evaluation or deriving the Alexander polynomial. |

The main additions are in `chapters/requirements-for-link-invariants/algebra-of-recursive-evaluation.tex` and `reflection-and-crossing-switches.tex`. The former desired-qualities chapter contained only the chirality discussion; its content is now in the requirements chapter and its separate chapter input has been removed. The register and validation-status section were updated.

## Remaining obligations

- The hand-drawn R2 port frame still needs a checked bridge to the implementation's A/B convention. The I/E checker does not provide it. The book now states order-correct equations without claiming that bridge.
- Equal compressed mixed-leaf descriptions do not prove equal full leaf values. A selected evaluation must state its factorisation hypothesis.
- The common-C R1 shorthand similarly needs a hypothesis identifying values from the two curl sources; subsequent algebraic results are conditional on it.
- Mediality on geometric squares does not automatically imply universal mediality.
- No example here proves every move requirement or compatibility with arbitrary exteriors. No Lean move-invariance theorem was added.

## Validation

- `python3 book/code/recursive_algebra_check.py`: passed, including exhaustive mod-five mediality, division and recovery checks, plus affine folds with nonzero constants.
- `python3 book/code/r2_smoothing_check.py`: passed for parallel and antiparallel connectivity/collision cases; not an A/B port-adapter check.
- Full book build: passed, 339 pages, with no undefined references or citations.
  The reviewed chapter has no overfull boxes. Two overfull boxes remain in
  unchanged earlier chapters (foundations and the universe algorithm).
  The final consistency edits were included in the successful rebuild.

## Integration of trace-information.tex (2026-12-25)

The separate 682-line draft in `saveme/trace-information.tex` has been
integrated into the requirements chapter. The original draft is preserved.
Its custom theorem counters were replaced by the book's theorem environments;
figures use the existing TikZ styles and figure directory; citations use
BibLaTeX entries and section references use the book's cross-reference system.

| Draft material | Integrated location |
| --- | --- |
| Numerical leaf trees, information barrier, extreme-leaf writhe | `numerical-tree-information.tex` |
| Cyclic R3 words, eight-state table, half-turn and exterior matrix | `cyclic-r3-states.tex` and two accompanying figures |
| Deleting clean circles, trefoil obstruction, containment trees and curl experiment | `discarding-circles.tex` and the containment figure |
| Permutation-valued curl correction and generator hypotheses | Existing `framing-writhe-and-normalization.tex` |
| Numerical R1/R2 equations, normalized-bracket reconstruction and complex specialization | `numerical-writhe-correction.tex` |
| Reversal and Conway mutation obstructions | `numerical-tree-completeness.tex` |
| Collision redistribution, augmented prime record, singleton test and open mutant experiment | `augmented-trace-information.tex` |
| Mediality plus an identity forces commutativity | Existing `algebra-of-recursive-evaluation.tex` |
| Working hypotheses and validation boundaries | Existing register and checks sections |

Corrections and qualifications:

- The cyclic R3 drawing was rotated and relabelled into the book's clockwise
  boundary convention, with `a` at nine o'clock. P/R describe compatibility;
  A/B remain the smoothing instructions. Closed circles made by smoothing
  are edge circles, not free circles of the source.
- The collision-redistribution example needs reversal of both interior
  strands after the half-turn to preserve boundary arrows. Rotation alone
  does not do so.
- The R1 algebra's exploratory opposite-sign curl examples are no longer
  called Polyak's two type-one generators: both of those generators add a
  positive crossing. The conditional algebraic result is preserved.
- The older braid table now counts geometric cup-cap choices as E, rather
  than conflating a drawing frame with signed A/B instructions. Its diagnostic
  checker uses geometric I/E tiles and preserves all 16 generated trace-word
  outputs. This changes no Lean smoothing convention or port-zero adapter.
- Writhe recoverable from an addressed numerical tree is distinguished from
  writhe that an R1-invariant final answer cannot determine.
- The augmented prime record encodes only its stated statistics, not a full
  decorated trace. The Conway/Kinoshita--Terasaka comparison remains an open
  problem, not a reported experiment.
- The mutation obstruction concerns the count-based tree alone, not all
  source-retaining decorated trees or evaluations using independent metadata.

`book/code/trace_information_check.py` checks the cyclic state table with
located collision joints, all closure-matrix entries, four-port mutation
permutations, deleted-circle counts, redistribution and the normalized-bracket
fold against its direct state sum. These are independent finite graph checks;
no Lean geometric correspondence or new complete invariant is claimed.

The integrated book builds to 353 pages with no undefined references or
citations and no overfull boxes in the requirements chapter. The two earlier
overfull boxes in unchanged chapters remain. The new figures and tables were
also inspected in the rendered PDF. The final build, including the
cross-reference and trace-code display corrections, passed; both diagnostic
scripts passed again, and `git diff --check` reported no whitespace errors.
