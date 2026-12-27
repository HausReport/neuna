# A/B smoothing convention audit

**Status.** This audit is the case for the change that commit `f2ea550` made, and the
findings it lists below have been applied: `TraceSmoothing.a`/`b` are the over-aware
adapter, `TangleTrace` carries `overChoice`, the tree, the printer and the reports route
through them, and the guidance and fixtures it names were corrected. The line numbers and
file states it quotes are the ones it saw, so read them as history, not as the current
tree; the two `Examples/exp` paths now live under `saveme/exp/`.

The reference convention is the user's over-strand rule, with ports numbered
clockwise. Choose either over-port `o`. A joins `o` to `o+1` and `o+2` to
`o-1`; B joins `o` to `o-1` and `o+2` to `o+1`, modulo four. Choosing the
other over-port gives the same unordered pairs. Inherited arrows and the
checkerboard coloring do not define A/B.

## Comparison with the existing port primitives

| Overpass | A | B |
| --- | --- | --- |
| Ports 0 and 2 | `adjacentA`, `1-p`, pairs 01/23 | `adjacentB`, `3-p`, pairs 03/12 |
| Ports 1 and 3 | `adjacentB`, `3-p`, pairs 03/12 | `adjacentA`, `1-p`, pairs 01/23 |

The primitives in `Neuna/CombinatorialMaps/Basic.lean:79-85` are valid
geometric pairings. They are not unconditional definitions of the bracket's
A/B operations. A map without crossing information cannot choose between the
rows of this table.

Four finite kernel checks in `/tmp/neuna-ab-pairing-audit.lean` establish both
rows for every port and independence of the chosen over-port. An independent
enumeration of all eight compatible arrow/overpass configurations confirms:
the orientation-compatible smoothing is A at a positive crossing and B at a
negative crossing, under the current crossing-sign convention. These checks
do not prove correctness of the old global Gauss splicing algorithm.

## Conflicting descriptions and consumers

1. **Repository guidance and tangle specifications.** `AGENTS.md:138`,
   `docs/tangles.md:28-34`, and `docs/tangle-code-grammar.md:292-294` identify
   A with joining the upper ports and B with joining upper to lower without
   specifying the over-strand. That is only correct in the appropriate
   over-even frame. The reference should be the rule and table above; upper/
   lower and horizontal/vertical can describe geometric tiles only.

2. **General tangle tree branch labels.** `Neuna/FRED/Tangle.lean:53-57`
   calls its branches A then B but always uses `adjacentA` then `adjacentB`.
   It has no over assignment. The tree still enumerates all smoothing states,
   but with an odd-port overpass its branch names and any A/B-dependent
   weights are exchanged. `Neuna/FRED/Visitors/Print.lean:77-83` similarly
   prints the two port-choice constructors as A/B without over context.

3. **Examples and current collision tests.** `Examples/Tangles.lean:144`
   and `:196` put the curls' overpasses on odd ports. For those fixtures,
   semantic A is `adjacentB`. The `smoothedA`/`smoothedB` names under `Curl`
   instead follow the geometric constructor letters. The prose and theorem
   names in `Tests/Collisions.lean:39-62` mix the two readings: a global
   claim that the letters are "crosswise" is no replacement for checking
   the over assignment at each crossing. Facts about the resulting port
   pairings may remain true while their A/B descriptions are wrong.

4. **Historical TODO.** `Neuna/Representations/TODO.md:43-48` describes the
   curl-letter discrepancy as an unresolved house convention. The overpass
   table resolves which geometric operation is A/B; it is not an arbitrary
   global interchange of the letters.

## Descriptions that are correctly qualified

- `Neuna/Representations/Trace/Core.lean:31-49` explicitly says that
  `TraceSmoothing.adjacentA/adjacentB` name port pairings, not bracket weights.
- `Neuna/Representations/PortBridge.lean` describes port pairings and the
  printing/cyclic-port bridge. Its formulas do not themselves select the
  overpass and need not be swapped.
- `docs/gauss-code-contract.tex:164-185` fixes the overpass before giving its
  pairings. Its positive/A and negative/B traversal-compatibility table
  agrees with the reference convention.
- `saveme/exp/Trace.lean` (archived from `Examples/exp/`) contains the correct conditional swap
  using the overpass bit. It is historical experimental code, not a reason
  to copy its surrounding implementation into the current trace core.
- `saveme/exp/README.md` limits its fixed 01/23 A description to
  imported codes whose port zero is the incoming overpass.
- `book/code/r3_trace_codes.py:22-32` now uses geometric I/E tiles and
  explicitly says that an A/B adapter must account for the crossing frame.
  `book/code/r3_smoothing_check.py` uses through weight A and cup-cap weight
  A-inverse for its positive downward braid. This is a qualified drawing
  convention, not an unconditional horizontal/vertical definition.

## The older bracket path

`Neuna/Metrics/KauffmanBracket.lean` evaluates Laurent weights and terminal
circle counts. It delegates the smoothing itself through the expansion API
to `Neuna/Bracket/Smoothing.lean`. The sign-dependent convention is defined
in the latter's `preservesTraversal`, not in the polynomial arithmetic.
That local compatibility table agrees with the reference rule. The global
algorithm splices and reorients Gauss components and therefore cannot be
used as a decorated-trace smoother that preserves inherited collisions.
Replacing that old backend is distinct from changing the Laurent arithmetic.
No attempt was made here to salvage or delete that backend.

## Minimal correction boundary

Keep the two geometric port primitives and their existing structural proofs.
Use one over-aware adapter wherever semantic A/B is requested. Give general
tangle-tree branch labeling the required over assignment, and update the
guidance, specifications, fixture names and diagnostics to use that adapter.
Do not globally interchange A/B or change the source arrows to make a chosen
geometric smoothing compatible.

The new `CLI/TangleTrees.lean` is correct in this respect: its catalog importer
puts every overpass on ports 0/2. Its branch order therefore agrees with the
reference A/B definition. Both trees were checked to have 15 nodes in preorder
and indentation of four spaces per depth.

This audit is read-only with respect to existing algorithms and documentation.
Other representation changes were already in progress in the working tree;
their unfinished files were not edited or bundled into a commit by this review.
