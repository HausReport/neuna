# A/B smoothing convention audit

## Current rule

A/B are fixed in cyclic port order, independently of the over assignment:

| Branch | Port swaps | Geometric constructor | Port formula |
| --- | --- | --- | --- |
| A | 3/0 and 1/2 | `adjacentB` | `3 - p` |
| B | 3/2 and 0/1 | `adjacentA` | `1 - p` |

`TraceSmoothing.a` and `TraceSmoothing.b` in
`Neuna/Representations/Trace/Core.lean` are the single definition of the branch
names. Their `port` operation delegates to the dart-level pairing primitives in
`Neuna/CombinatorialMaps/Basic.lean`, which own the arithmetic.

Both `Neuna/FRED/Link.lean` and `Neuna/FRED/Tangle.lean` split A first using
these definitions. `Neuna/FRED/Visitors/Print.lean` reads the same definitions
for choice columns. Changing over/under data cannot exchange the branch names.
Over/under data remains available for diagram codes and crossing-sensitive observations.

The earlier implementation was inconsistent: the link tree used `adjacentA`
first, while the tangle tree and printer used an over-dependent A/B adapter.
The former order was reversed relative to the fixed rule; the latter matched
it only for an odd-port overpass. The previous version of this audit endorsed
that over-dependent rule; it is superseded by the user's fixed convention.

## Regression implications

The one-crossing and `Curl` fixtures exchange their formerly named A/B states;
`CurlB` retains its former names. `Curl` closes at B, `CurlB` at A. Counts on a
particular geometric state do not change, and both trees still enumerate the
same states. Branch addresses and ordered output change where the old names
disagreed, so an A/B-dependent fold must use the corrected branch order.

Tests cover the port swaps, both trees' branch choices, choice printing, and
tangles read under both over assignments. Collision and component fixtures
retain expectations tied to the actual geometric states.

The legacy Gauss-code smoothing implementation is outside this migration.
This convention change does not establish bracket or Reidemeister invariance.
