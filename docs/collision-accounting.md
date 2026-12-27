# Circle and collision accounting

There are three different quantities; no existing count was reinterpreted.

| API | Meaning |
| --- | --- |
| `collisionCount` | Smoothing-generated collision **joints**, each unordered pair counted once. |
| `collisionMultiset` | Those generated joints distributed over every strand; original dart-free circles contribute zero entries. |
| `inheritedCollisionCount` | Recorded collision occurrences in the words of original dart-free circles. |
| `totalCollisionCount` | Generated joints plus inherited recorded occurrences. |
| `totalCollisionMultiset` | Generated counts on dart-bearing strands and inherited word lengths on original circles; one entry per strand. |
| FRED `Obs.collisions` | Still generated joints only. |
| FRED `Obs.collidedCircles` | Number of free circles with a **positive recorded occurrence count**, not number of occurrences. |

The inherited source count is available on `TraceSource` and `Tangle`, and is
read by the identically named link/tangle trace accessors. The shared circle
list operations are `Circle.collisionMultiset` and `Circle.collisionSum`.
The immutable source fixes the inherited contribution throughout smoothing.

The total distribution substitutes inherited lengths for the old source-circle
zeros. It does not append additional entries to the whole old distribution:
that would count original circles twice. Multiplicities and zero entries remain.
A partial tangle's open strands are included in the component distributions.

For both link traces and tangle traces, general Lean results establish:

- `total_collision_count_eq`: total = generated + inherited;
- `collision_multiset_sum`: the old multiset sums to the generated count;
- `collision_multiset_card`: the old multiset has one entry per strand;
- `total_collision_multiset_sum`: the total multiset sums to the total count;
- `total_collision_multiset_card`: the total multiset has one entry per strand.

The shared `CollisionAccounting.componentCounts_sum` proves that each joint
belongs to exactly one component, using existing finite component search.
It requires connected endpoints, not planarity, completeness or consistent
arrows after smoothing. Inherited circles have no darts and no fabricated
incidences are introduced to include them.

## The empty collided word

`Sense.collided []` remains representable and unchanged. Existing uses include:

- `Clean/Circle.lean`: `Circle.spell` writes it as `?`;
- `Representations/GaussCodeIO.lean`: parses the bare `?` circle marker;
- `Representations/TangleCodeIO.lean`: retains the same marker on closed words;
- `Representations/CodeMark.lean`: the shared marked-code parser retains `?`;
- `Representations/GaussCode.lean`: a distinctness theorem for directed-code data;
- `Tests/DirectedCircles.lean`, `Tests/TangleToCode.lean`, and `Tests/Knots.lean`:
  parsing, printing, mirroring, direction and distinctness regressions.

It is not `unoriented` and is not directed, but its recorded word length is
zero. `toInt = 0` and `collisionCount = 0` cannot distinguish it from
`unoriented`; inspecting the constructor can. The trace-generated operation
`senseOf [] positive` yields `directed positive`, never `collided []`.

Recommendation: retain this value as the existing `?` compatibility/unspecified
conflict sentinel, rather than silently replacing it with `unoriented` or a
direction. Its empty word is not positive evidence of a recorded collision.
If the project later requires a complete, nonempty witness for every collided
value, that is a separate representation and parser migration. This task does
not undertake it or infer missing letters.

Consequently the signed and positive-collision circle counts do not always
partition all free circles: `unoriented` and `collided []` source circles are
in none of those categories. All numeric counts here measure **recorded**
occurrences; a `?` sentinel does not supply a hidden positive count.

## Regressions

`Tests/CollisionAccounting.lean` checks links and zero-boundary tangles with:

1. original circles carrying a three-letter inherited word, a directed marker,
   and the empty collided sentinel: generated 0, inherited 3, total 3;
2. a newly smoothed collided circle: generated 2, inherited 0, total 2;
3. their mixture: generated 2, inherited 3, total 5, with total distribution
   `[2,3,0,0]` and four strand components.

The inherited word is intentionally not constrained by the evenness property
of generated collision joints. Existing circle representations and sense
calculations, FRED observation fields, Algebra and planar placement are unchanged.

## Modified files and validation

- `Clean/Circle.lean`: common inherited list counts and documentation.
- `Representations/Sense.lean`: empty-word and recorded-occurrence documentation.
- `Representations/Trace/{Link,Tangle}.lean` and `Tangle/Basic.lean`: inherited
  and total count accessors without changing generated counts.
- `Representations/Trace/CollisionAccounting.lean`: shared component counting proof.
- `Representations/Trace/LinkComponents.lean` and `Tangle/Components.lean`:
  combined distributions and general sum/cardinality identities.
- `Representations/Trace/Counts.lean` and `FRED/{Observations,Link,Tangle}.lean`:
  corrected count/category documentation, with observation fields unchanged.
- `Tests/CollisionAccounting.lean` (registered in `Tests.lean`): kernel-checked
  original/generated/mixed cases, including an open tangle distribution `[1,1,3,0,0]`.
- `docs/{link-traces,tangles,collision-accounting}.md`: user-facing definitions and audit.

Targeted validation passed for `Neuna.FRED.Link`, `Neuna.FRED.Tangle`, and these
11 test modules: `CollisionAccounting`, `Tangle`, `Circles`, `Collisions`,
`DirectedCircles`, `TangleToCode`, `FRED`, `LinkTrace.Empty`, `LinkTrace.R1`,
`LinkTrace.DoubleCurl`, and `LinkTrace.TwoFreeCircles`. No Algebra source was edited.
