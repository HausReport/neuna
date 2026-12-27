# Tangle and tangle-trace code

**Nothing here is implemented**; no Lean parser, no tests, no book section. Every
lexical, structural and conventional decision is **[settled]**; only proof obligations
and one binding remain, listed in §10.

Companion documents: `docs/tangles.md` (conventions the model and the book share),
`book/code/r3_trace_codes.py` (the trace notation, and 32 golden traces to test
against), `planning/todo-representations.md` (what is outstanding).

## 0. Layers

    signed code  --(this document)-->  dart map  -->  drawing
    representation                     representation    presentation

The code records which strand each boundary end belongs to, the order of crossing
visits along each strand, over/under per visit, the crossing signs, the direction of
each closed component, and, through primes, whether the direction of travel at a
boundary end agrees with that end's dart. It does not record where crossings sit, the
angle of anything, or which port a passage uses. The first two are presentation; the port
numbering is a canonical convention fixed in §6.

## 1. Lexical rules

- **Boundary labels** are one lowercase letter followed by optional decimal digits with
  no leading zeros: `a`, `b`, …, `z`, `a1`, `b1`, …, `z1`, `a2`, ….  Unbounded in
  number.  **[settled]**
- **Crossing labels** are positive decimal integers, no leading zeros, and the
  alphabet is disjoint from the boundary alphabet. **[settled]**
- **Crossing tokens** are `O`/`U`, then a crossing label, then `+`/`-`. Identical to
  the knot grammar. **[settled]**
- **No whitespace** anywhere. **[settled]**
- Structural characters: `[` `]` `,`; prime `'`; a leading `+`/`-` inside a strand is a
  closure marker, never a sign.

### Why digits are safe here, and why there is no cap

An earlier draft capped labels at one letter, on the grounds that `a…z, aa, ab, …` is
ambiguous where two ends abut with no crossing token between them: an arc from `a` to
`bc` and one from `ab` to `c` both print as `[abc]`.  The observation is correct but it
was over-generalised twice.

First, multi-letter runs are not needed.  A token starts with `[`, `]`, `,`, `O`/`U`
(a crossing), a letter (an end), or `+`/`-` (a marker, only at the start of a strand);
**digits never start a token**.  So digits following a letter belong to that letter's
label and an `O` or `U` terminates it: `[a1b2]` is `a1` then `b2`, and
`[a1O1+U2-b2']` is `a1`, `O1+`, `U2-`, `b2'`, with one reading each.  Note that `aa`
is not a label in this scheme — it is the end `a` twice, which validity rejects — so
the rejected multi-letter continuation does not come back.

Second, prefix-freeness is sufficient for unique decodability but not necessary, so the
earlier argument proved less than it claimed: `{a, ab}` is not prefix-free and is
uniquely decodable, and so is the alphabet above.  What matters is that the first
character of a token determines its kind.

There is therefore no bound on `m`.  Capping at thirteen boundary pairs for lexical
reasons would have imposed an incidental limit on the mathematics.

### Labels, indices, and their order

A label names a boundary vertex; an index gives its position in the cyclic order.
These are different notions and the code keeps them apart, because their orders do not
coincide.  The **label order** is

    a, b, …, z, a1, b1, …, z1, a2, b2, …, z2, …

that is, by digit suffix as a number with a bare letter counting as suffix zero, then
by letter.  This is *not* lexicographic order: `a1` sorts before `b` as a string but
stands at position 27, after `z`.  Wherever this document says "earlier end" it means
earlier in the label order, never in string order.

## 2. Grammar

```
tangle   ::= '[' ( strand ( ',' strand )* )? ']'      -- [] is the empty tangle
strand   ::= '[' end crossing* end ']'                 -- open: exactly two boundary ends
           | '[' marker? crossing* ']'                 -- closed: no boundary ends
end      ::= label prime?
prime    ::= '\''
label    ::= [a-z] [0-9]*          -- one letter, optional digit suffix
crossing ::= ( 'O' | 'U' ) number sign
marker   ::= '+' | '-' | '?'
```

A closed strand with no visits is a crossing-free circle, so `[+]`, `[-]`, `[?]` and `[]`
are degenerate cases of the closed form, and the marker is optional on any closed strand.
`Directed` is what demands it, not the grammar.

The two markers that name no sense are not the same marker. `[]` says no sense was supplied;
`[?]` says the circle's arrows conflict with each other, so there is no sense to supply. The
code keeps the two apart, but it cannot say how many conflicts there are: `?` records that
there are some, and the count stays in the decoration.

Examples, all over `m = 2` so labels are `a`–`d` except where a single strand is shown:

| code | reading |
|---|---|
| `[]` | the empty tangle: no strands |
| `[[+]]` | one counterclockwise crossing-free circle |
| `[[-]]` | one clockwise crossing-free circle |
| `[[]]` | one crossing-free circle, no sense supplied |
| `[[?]]` | one crossing-free circle whose arrows conflict, so it has no sense |
| `[[ab]]` | one crossing-free arc from `a` to `b` |
| `[[ab']]` | the same arc, arriving at `b` against `b`'s dart |
| `[[aO1+U2-b],[cU1+O2-d]]` | two arcs; crossing 1 is over on the first and under on
  the second |
| `[[+O1+U1+]]` | a counterclockwise closed strand with one crossing |
| `[[ab],[cd],[ef]]` | three crossing-free arcs, `m = 3`, `n = 0` |

## 3. Primes

**A prime at either end means the direction of travel at that end is opposite the
dart's arrow.** Unprimed means it agrees. Uniform at both ends, so there is one rule
and no start/end asymmetry. **[settled]**

With `s` the alphabetically smaller end, the four spellings correspond to these darts:

| dart at `s` | dart at `e` | string |
|---|---|---|
| in | out | `[s … e]` |
| out | in | `[s' … e']` |
| in | in | `[s … e']` |
| out | out | `[s' … e]` |

Only the first two rows are realizable.  The reason is parity, not planarity.  Reading the
strand from `s` to `e`, the arrow flips at every step: across each edge, because the two
ends of an edge carry opposite arrows (`Tangle.incoming_edge`), and across each passage,
because opposite ports carry opposite arrows (`Tangle.incoming_opposite`).  A strand with
`k` visits is traversed by `k + 1` edges and `k` passages, so there are `2k + 1` flips,
which is odd, and the darts at the two ends always point opposite ways.  So the last two
rows never occur, and the parser rejects them.

The parity step is proved in Lean: `openWord_primes_agree` in
`Neuna/Representations/Tangle/ToCode.lean`.

The primes therefore carry one bit, not two.  Read `s` to `e`, the prime at `s` is
`incoming` at `s`, and the prime at `e` is its negation; since those arrows are opposite,
the two primes are equal.  Reversal flips both, so an open strand has exactly two
spellings, `[p … q] ≡ [q' … p']`.

## 4. Canonical form

1. **Marker only where it is needed.** A marker is required for a strand with no
   boundary ends, because an open strand's direction is already recorded by its
   primes and a closed strand has no ends to prime. `[+]` is the zero-crossing case of
   `[+O1+U1+]`. **[settled]**
2. **Canonical start, open strands:** begin at the end that is earlier in the label
   order of §1, which is not the lexicographically smaller one.  Every boundary label
   occurs once in the code, so no two open strands share a start and this is never a
   tie. **[settled]**
3. **Canonical start, closed strands:** the crossing sequence is cyclic, so take its
   lexicographically least rotation. **Rotation only, no reversal:** the marker is
   absolute orientation data, so reversing a closed strand gives a different object,
   not another spelling. Quotienting by reversal would identify `[+O1+U1+]` with
   `[-U1+O1+]` — the two directions of one circle — and canonicalising would then fix
   the marker as a function of the word, destroying the datum it exists to carry.
   **[settled]**
   The asymmetry with open strands is real: an open strand can be read from either
   end, and the primes absorb the reversal, which is exactly why rule 2 is legitimate
   there.
4. **Sort order:** by kind rank, then by position. Kind rank is open strand, then
   closed strand with crossings, then crossing-free circle. Open strands sort by the
   label order of their first end, so they come out in boundary order and read
   correctly; closed strands sort by canonical string, which is the only key available
   for them and only ever decides among themselves. **[settled]**
   This makes "the first `m` strands are the open ones" a one-line validity check and
   keeps diffs against `r3_trace_codes.py` readable.
5. **Direction is optional syntax, mandatory under a predicate.** `[]` and, for a
   closed strand, an absent marker, mean "direction unrecorded". `toCode` prints a free
   circle's marker from that circle's `Circle.sense` (`freeCircleWords`), and
   `kinkForward` computes the sense of the circle a kink smooths to: `true` is `+`. The
   sense comes from the kink edge's arrows alone, since the strand travels from the end
   pointing away from the crossing to the end pointing toward it and the ports are
   numbered clockwise, which is why the turn-sign convention and this one must be kept in
   step. A plane model needs
   every circle directed, so the requirement belongs to a predicate such as
   `Directed` (as `DirectedDiagram.Directed` already does for the knot code) rather
   than to the grammar. **[settled]**

## 5. Validity

1. Every boundary label occurs exactly once across the whole code, primed or not.
2. A strand's two ends never carry the same label. (Equivalently: a boundary
   pseudo-vertex carries exactly one strand, per `docs/tangles.md`.)
3. The label set is exactly `a` … the first `2m` in the layout of §7, with no gaps.
4. Every crossing label occurs exactly twice, once `O` and once `U`, with equal signs.
5. `n` is the largest crossing label; `m` is half the number of boundary ends.
6. The number of open strands equals `m`; the number of ends is `2m`.
7. A crossing-free circle and a closed strand are the only strands without ends.
8. The primes at the two ends of an open strand agree, by the parity argument of §3.
   This is not a disk condition: it follows from the arrow axioms alone.

Structural validity is 1–8, the analogue of `WellFormed`.  Realizability on the disk is
not a validity condition of the code, any more than it is for the knot code.

**Implemented.**  `Neuna/Representations/TangleCodeIO.lean` provides `parseTangleCode`
and `printTangleCode`, which check 1–8 and normalise to §4, with regressions in
`Tests/TangleCode.lean`.  The other direction, a code read off a tangle, is `toCode` in
`Neuna/Representations/Tangle/ToCode.lean`, checked against both Polyak drawings in
`Tests/TangleToCode.lean`; it reports open strands only, since a closed strand needs a
canonical port relabelling.  Port reconstruction — a dart map built *from* a code — is
still missing.

**Canonicity is a separate question.**  A canonical representation does not require the
parser to accept only canonical representations.  The parser accepts both spellings of
an open strand, `[p … q]` and `[q' … p']`, and normalises to §4; whether the input was
already canonical is a separate predicate, not a precondition for parsing.

## 6. Ports, and what is not recorded

Not recorded, and deliberately so:

- **Placement** of crossings, and the local rotation at an untouched crossing:
  presentation.  Which strand goes over is recorded; where the crossing sits is not.
- **Port numbers.**  At a crossing the two passages always use *opposite* ports, since a
  passage runs straight through: opposition is the crossing, adjacency is the
  smoothing.  The pairing is therefore forced, and only two things are conventional.
  Both are settled here.

**The convention. [settled]**  At each crossing, order its two passages by when they are
encountered: strand order first, then position within the strand's string.  The first
passage enters at port `0` and leaves at port `2`.  The second passage uses ports `1`
and `3`.

The second passage's *entry* is not a convention.  Let the first passage be `0 → 2` and
let the second use `{1,3}`, entering at `1` or at `3`.  Exactly one of those two choices
reproduces the sign the code records for the crossing, because reversing one passage
reverses the sign.  So the second passage enters at the one of `1`, `3` for which

> the orientation of the ordered pair (over-passage direction, under-passage direction),
> taken in the clockwise port frame, equals the crossing's recorded sign.

The case table is no longer open.  In the model a dart's `incoming` flag says the strand
points toward the incident vertex, so **the entry port of a passage is the port whose
dart is incoming**, and the exit is the opposite port.  Port zero is taken north and the
ports run clockwise, matching `TangleMap.capRotation`, and the sign is the determinant of
the ordered pair (over direction, under direction).  `Neuna/Representations/Tangle/Sign.lean`
defines this as `signOf`, and `Tests/Tangle.lean` proves it reproduces the signs recorded
as data in both Polyak drawings, `+ - +` for the high one and `+ + -` for the low one.
Rotating the local frame moves port zero and leaves the sign unchanged, so the choice of
zero is immaterial.

This is a **canonical labelling convention, not a geometric placement decision**: port
numbering is arbitrary up to a cyclic relabelling at each crossing.

**Round-trip property. [settled]**  Reconstructing a dart map from a code with the
canonical labelling yields a map **isomorphic to the original as a combinatorial map, up
to an independent cyclic relabelling of the ports at each crossing** — not literal
equality of port labels.  Consequently `print` then `parse` is the identity on codes,
while `parse` then `print` preserves the isomorphism class only and may return the port
numbers shifted.  A test that compares port labels literally is testing the wrong thing.

**Why the sign is data here.**  The string gives each passage's direction *along its
strand* but not which port it enters, so the sign is the one local bit the crossing
supplies beyond strand data.  It is data in the code, not a quantity derived from an
arbitrary port convention.  The source-level statement `sign v = f (over v, incoming v)`
is a different claim at a different layer, about darts the code does not carry.  Both
can be true; `planning/todo-representations.md` records the source-level one as unproved.

## 7. Boundary layout

As in `docs/tangles.md`, restated so this document stands alone. With `k = 2m`,
`θᵢ = 180 − (i−1)·360/k` clockwise from `a` at 9 o'clock; for `k = 6` that is
`240 − 60i`, giving `a, b, c` along the top and `f, e, d` along the bottom. The `Fin
(2m)` index order is counterclockwise from `a`, so `index 0..5 = a, f, e, d, c, b` on
the disk; the Python sibling project starts at `d`. Compare through the bridge, never
by assuming the two orders agree.

The bridge is arithmetic: labels run clockwise and indices counterclockwise, so the label
at position `p` is boundary index `2m − p`, with `a` at index zero.
`TangleCodeIO.boundaryIndex` computes it, and for `m = 3` the labels `a, b, c, d, e, f`
land on indices `0, 5, 4, 3, 2, 1`.

## 8. Tangle-trace code

Partly settled, and not a grammar of independent data.

- The trace envelope is the tangle code's: `[[w],[w],...]`, one bracketed word per
  strand, and a closed word is **bare** (`[]`), since the bracket says it has no ends and
  a trace has no sense to write. A word runs from one boundary pseudo-vertex to another
  and records the joints along that arc as `k:PS`, with `k` the crossing and `PS` the
  port pair, and a leading `*` when the joint is a collision. Tokens inside a word are
  **space-separated** — the one difference from the tangle code that the notation
  forces, because a boundary label takes a digit suffix and `a` next to `1:n0s0` would
  read as the label `a1`. **[settled; revised]** The earlier line-oriented spelling
  (`(circle) 1:n0s0`, `a 1:n0s0 - b`, one word per line) was replaced for consistency
  with the tangle code, and `book/code/r3_trace_codes.py` plus the sixteen golden traces
  were regenerated with this one.
- **Implemented:** `Neuna/Representations/Trace/CodeIO.lean` provides `parseTraceCode`
  and `printTraceCode`, with the sixteen harness traces as regressions in
  `Tests/TraceCode.lean`. Only the syntax layer: nothing ties a parsed code to a
  `TangleTrace` yet. **[settled]**
- A trace is **over a source plus a state**: the source is a tangle code, the state is
  `A`, `B` or untouched at each crossing, and the state is read under the source's
  over assignment. `A` sends each overport to `p + 1` and each underport to `p - 1`;
  `B` does the reverse. Which *geometry* that is depends on the crossing: with the
  overpass on ports `0`/`2`, `A` pairs `0`-`1` and `2`-`3`; with it on `1`/`3`, `A`
  pairs `0`-`3` and `1`-`2`. `Neuna/Trace/Core` proves this as `TraceSmoothing.a_port`.
  The pre-2026 gloss "`A` pairs the upper ports and the lower ports" is only true
  under one of the two assignments, and it was retired. **[settled]**
- **[open]** How a trace code is bound to its source: a header carrying `n`, `m` and
  the state, or a trace code that is only meaningful as an argument to a tangle code.
- **[open]** Whether the trace code records free-circle directions, which the source
  code now does.

Because a trace is determined by source plus state, a trace code is a *checkable
rendering*, not an independent representation. That is worth saying in the book, since
the same is not true of the tangle code.

## 9. Worked examples

Not written by hand here. The first real examples will be the `R3aHigh` and `R3aLow`
states, emitted by a printer from the Lean `Tangle` objects rather than typed, and
checked against the 32 golden traces in `r3_trace_codes.py`. A hand-written example
that disagrees with the model would be worse than none.

## 10. Open items

Everything lexical and structural is now settled.  What remains is proof and one
binding.

- **[settled]** labels are `[a-z][0-9]*` with no bound on `m`, and the label order of §1
  is positional, not lexicographic.
- **[settled]** ports: the first encountered passage takes `0 → 2`, the second takes
  `{1,3}` with its entry fixed by the sign; the round trip preserves the combinatorial
  map up to an independent cyclic relabelling at each crossing.
- **[open]** the trace code header, and how a trace code is bound to its source.
- **[open]** the proof of the round-trip property, which needs a proper read of
  `TangleMap` and `IsDiskPlanar`, together with the source-level identity
  `sign v = f (over v, incoming v)`.
