# Collisions, and the colour of a circle

A smoothing closes a strand. Where it closes, the strand either runs *through* the crossing or turns
out of it; when it turns, its two darts can point the same way and the strand has a **collision**
there. A collision is therefore not a property of the crossing but of the joint: the same crossing
carries a collision at one smoothing and none at the other.

## Black, white, and the two holes

Both darts point at the joint -- `BlackHole`, the book's `o_-` -- or both point away -- `WhiteHole`,
`o_+`. That is the whole of the colour:

| word | both darts | book | reading |
| --- | --- | --- | --- |
| `●` | point at the joint | `o_-` | black hole |
| `○` | point away | `o_+` | white hole |

`Hole.black`/`Hole.white` in `Neuna/Representations/Hole.lean`; `holeOfIncoming` in
`Neuna/Representations/Trace/Core.lean` decides one from the one bit that says which.

A smoothed crossing has either no holes or exactly one black and one white, at the two ports two
apart (`Trace/Link.lean`), so a strand that visits a crossing twice and turns out both times meets
one of each, and the order they are met in is information the count throws away.

## The word

A strand walks its joints in an order and writes the colours it meets in that order. The order is
the traversal's -- `visitHole` and the hole word in `Trace/Link.lean`, `walkMarkWord` in
`Trace/ToMark.lean` -- because the joints themselves are a set and a set has no order.

`[a●○●○b]` and `[b○●○●a]` are one strand. The letters carry strictly more than a prime could, which
is why a marked code prints none: a closed word is written along the arrows, from the end the strand
enters the disk at, so neither end needs to say which way the word runs.

A closed strand writes its word as the circle's marker -- `[[ab],[●○]]` -- because a crossing-free
circle has no payload left to write into. An open strand writes the letters inline -- `[[a●○b]]`.

### `?` and the retired `?n`

`?` is a circle whose word was not recorded. It parses, and it spells, so a code from before the
word existed still reads; it is not a word and never was. `?n`, a bare count, is **gone**: it parsed
into a `Nat` that no longer exists, it cannot be rendered back from a word, and a code that carries
one is no longer a code.

## Orientation

A circle's sense is the net sign of its crossings, with `[]` (unoriented) when they cancel:

* `Trace/Counts.lean` -- `visitSign`/`strandSense` for a link, from signed visits;
* `Trace/ToCode.lean` -- `sense` for a closed tangle strand, from the crossing-sign sum.

Both go through `TraceCore.senseOfWalk`, which also holds the collision rule: any collision makes
the sense unreportable, so the walk reports its words instead. The two layers still compute the sum
differently, which is recorded as an open item below.

## Which joint is `A`, and which is `B`

`A` is not a picture. It is fixed by the over strand: `A` sends each overport one step up the port
rotation (`p ↦ p + 1`) and each under-port one step down, and `B` does the reverse. So with the
overpass on ports `0`/`2` the `A` joint is the one pairing `0`-`1` and `2`-`3` (`adjacentA`), and
with it on ports `1`/`3` the `A` joint is the one pairing `0`-`3` and `1`-`2` (`adjacentB`).

`TraceSmoothing.a`/`b` in `Neuna/Representations/Trace/Core.lean` are that rule, `TraceSmoothing.a_port`
is the theorem, and `TraceSmoothing.a_ne_b`/`a_or_b` say the two letters name the two joints and
nothing else. Everything that prints a letter -- the tree's node addresses, the choice columns, the
FRED reports -- goes through them, and the trace carries the assignment (`TangleTrace.overChoice`)
so a node can name its own state.

The two curls are the case that catches the mistake, because their kinks sit on different passages:

| fixture | kink | over on | `A` is | `A` gives |
| --- | --- | --- | --- | --- |
| `Curl` (`Ω1b`) | `2`-`3` | `0`/`2` | `adjacentA` | `[[ba],[+]]` |
| `CurlB` (`Ω1a`) | `1`-`2` | `1`/`3` | `adjacentB` | `[[ab],[-]]` |

Both `A` rows close the kink, which is the property `R1` requires of them; a test that spelled
`adjacentA` instead of `.a` would pass for one curl and fail for the other, which is why
`Tests/Collisions.lean` chooses the letter through `TraceSmoothing.a`/`b` and each fixture's own
assignment.

## The R1 table

Both curls, at both smoothings, with `over` imported onto ports 0 and 2:

```
CurlB  [[aO1-U1-b]]   A -> [[a●○b]]     B -> [[ab],[-]]
Curl   [[aO1+U1+b]]   A -> [[ba],[+]]   B -> [[b●○a]]
```

Note the letters are **crosswise**: `Ω1a`'s circle-closing smoothing is `adjacentB` and `Ω1b`'s is
`adjacentA`. A kink's circle carries the sign of its crossing, which is why the two curls differ in
marker while looking alike.

These four strings are pinned in `Tests/Collisions.lean`, together with their round-trip.

## The clean-leaf rule

For a leaf of a smoothing tree, let its count be the collisions its strands report. Then a leaf
carrying no damaged strand reports no collision, and a leaf carrying one reports at least one.
`Tests/Collisions.lean` checks it over the whole tree, and checks the damaged words against the
joint count -- two different routes to the same number -- on both 3-crossing orientations, both
curls, and the one-crossing example. The 15-node tree reports are the same thing by eye:
`CLI/FREDDemo.lean` prints each node's marked code beside its counts.

## Open items

* The link and tangle orientation sums differ on a kink: `visitSignAt` weighs a visit by whether it
  enters at the overport (`Trace/Counts.lean`), the tangle sums crossing signs (`Trace/ToCode.lean`).
  They agree on every circle checked so far, but they are two rules and should be one. Changing the
  link's would move the trefoil goldens, so it is not a drive-by edit.
* `LinkTrace.toMarkCode` prints a closed strand's marker from the same walk, but the link code path
  in the FRED report still prints Gauss codes, where a collision is a bare `?`. Switching that
  report over is the same one-line change the tangle side has had.
