# Tangle and tangle-trace code

Draft for review. **Nothing here is implemented**; no Lean parser, no tests, no book
section. Tags: **[settled]** agreed in discussion, **[proposed]** my recommendation and
needs a word from you, **[open]** unresolved.

Companion documents: `docs/tangles.md` (conventions the model and the book share),
`book/code/r3_trace_codes.py` (the trace notation, and 32 golden traces to test
against), `Neuna/Representations/TODO.md` (what is outstanding).

## 0. Layers

    signed code  --(this document)-->  dart map  -->  drawing
    representation                     representation    presentation

The code records which strand each boundary end belongs to, the order of crossing
visits along each strand, over/under per visit, the crossing signs, the direction of
each closed component, and, through primes, whether the direction of travel at a
boundary end agrees with that end's dart. It does not record where crossings sit, the
angle of anything, or which port a passage uses. The first two are presentation; the
port choice is derived (§6).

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
           | '[' marker crossing+ ']'                  -- closed, with crossings
           | '[' marker? ']'                           -- crossing-free circle, maybe undirected
end      ::= label prime?
prime    ::= '\''
label    ::= [a-z] [0-9]*          -- one letter, optional digit suffix
crossing ::= ( 'O' | 'U' ) number sign
marker   ::= '+' | '-'
```

Examples, all over `m = 3` so labels are `a`–`f`:

| code | reading |
|---|---|
| `[]` | the empty tangle: no strands |
| `[[+]]` | one counterclockwise crossing-free circle |
| `[[-]]` | one clockwise crossing-free circle |
| `[[]]` | one crossing-free circle, direction unrecorded |
| `[[ab]]` | one crossing-free arc from `a` to `b` |
| `[[ab']]` | the same arc, arriving at `b` against `b`'s dart |
| `[[aO1+U2-b]]` | an arc from `a` to `b` visiting crossing 1 over then crossing 2 under |
| `[[+O1+U1+]]` | a counterclockwise closed strand with one crossing |
| `[[ab],[cd],[ef]]` | three crossing-free arcs, `m = 3`, `n = 0` |

## 3. Primes

**A prime at either end means the direction of travel at that end is opposite the
dart's arrow.** Unprimed means it agrees. Uniform at both ends, so there is one rule
and no start/end asymmetry. **[settled]**

With `s` the alphabetically smaller end, the four possibilities are:

| dart at `s` | dart at `e` | canonical string | geometry |
|---|---|---|---|
| in | out | `[s … e]` | plain arc, with the flow |
| out | in | `[s' … e']` | plain arc, against the flow |
| in | in | `[s … e']` | black hole |
| out | out | `[s' … e]` | white hole |

Reversal flips both primes and swaps the ends, so an open strand has exactly two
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
   closed strand, an absent marker, mean "direction unrecorded". A plane model needs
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

Structural validity is 1–7, the analogue of `WellFormed`.  Realizability on the disk is
not a validity condition of the code, any more than it is for the knot code.

**Canonicity is a separate question.**  A canonical representation does not require the
parser to accept only canonical representations.  The parser accepts both spellings of
an open strand, `[p … q]` and `[q' … p']`, and normalises to §4; whether the input was
already canonical is a separate predicate, not a precondition for parsing.

## 6. What is derived, and what is not recorded

Not recorded, and deliberately so:

- **Placement** of crossings and the local rotation at an untouched crossing:
  presentation. Which strand goes over is recorded; where the crossing sits is not.
- **Port choice.** At a crossing the two passages always use *opposite* ports, since a
  passage runs straight through; opposition is the crossing and adjacency is the
  smoothing. So the pairing is forced, and only two things are conventional: which
  opposite pair each passage owns, and which port of that pair it enters.

Derivation, for a strand visiting a crossing:

- **Which pair a passage owns** is fixed by strand order: the first incident passage
  takes `{0,2}`, the next takes `{1,3}`. **[proposed]** — your rule; I recommend
  stating it per *passage*, not per strand, because a closed strand can use all four
  ports of one crossing. **[proposed]**
- **Which port it enters** is fixed by the crossing sign. This is the point where the
  other agent was right and I had it backwards: the string gives the direction each
  passage travels along its strand but not which port it enters, so the sign is the
  one local bit the crossing supplies beyond strand data. It is **data, not a
  derived quantity**. Two port choices with a fixed over/under assignment and fixed
  strand directions have opposite signs, so they are distinguishable only by the sign.

The source-level statement `sign v = f (over v, incoming v)` is a different claim at a
different layer: it is about darts, which the code does not carry. Both can be true.
`Neuna/Representations/TODO.md` records it as unproved.

## 7. Boundary layout

As in `docs/tangles.md`, restated so this document stands alone. With `k = 2m`,
`θᵢ = 180 − (i−1)·360/k` clockwise from `a` at 9 o'clock; for `k = 6` that is
`240 − 60i`, giving `a, b, c` along the top and `f, e, d` along the bottom. The `Fin
(2m)` index order is counterclockwise from `a`, so `index 0..5 = a, f, e, d, c, b` on
the disk; the Python sibling project starts at `d`. Compare through the bridge, never
by assuming the two orders agree.

## 8. Tangle-trace code

Partly settled, and not a grammar of independent data.

- The notation is fixed by `book/code/r3_trace_codes.py`: a trace is a **sorted list of
  words**; a word runs from one boundary pseudo-vertex to another and records the
  joints along that arc as `k:PS`, with `k` the crossing and `PS` the port pair, and a
  leading `*` when the joint is a collision. Closed arcs start `(circle)`. **[settled]**
- A trace is **over a source plus a state**: the source is a tangle code, the state is
  `A`, `B` or untouched at each crossing. `A` pairs the upper ports and the lower
  ports; `B` pairs upper to lower. **[settled]**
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

- **[settled]** labels are `[a-z][0-9]*` with no bound on `m`, and the label order of §1
  is positional, not lexicographic.
- **[proposed]** port pairs per passage by strand order; entry port from the sign.
- **[open]** trace code header and the binding to a source.
- **[open]** the isomorphism statement: canonical port assignment yields a map
  isomorphic to the original up to independent cyclic relabelling of ports at each
  crossing. Needs a proper read of `TangleMap` and `IsDiskPlanar` before it is stated.
