# Outstanding work: representations

Newest first. The decisions these items answer to live in `docs/` (`tangles.md`, `gauss-code.md`,
`tangle-code-grammar.md`); the reviews in `docs/reviews/` argue the ones that changed.

**Trace code, syntax layer.** Done: `Trace/CodeIO.lean` parses and prints trace codes,
checked against the sixteen traces the harness emits. Outstanding above it: binding a parsed
code to a `TangleTrace` (the trace header is still an open question in the spec), and a
round-trip theorem, since the tests are concrete cases only.

**Tangle code, syntax layer.** Done: `TangleCodeIO.lean` parses, validates and prints
tangle codes, with regressions in `Tests/TangleCode.lean`. Outstanding: port
reconstruction from the code (the §6 convention), a round-trip theorem, and the book
section. Nothing ties a code to a `Tangle` object yet.

**Primes carry one bit, not two.** The darts at the two ends of an open strand always
point opposite ways: reading along the strand the arrow flips at every edge and at every
passage, so the flip count is `2k + 1`, odd. So `[s … e]` and `[s' … e']` are the only
realizable spellings and the parser rejects `[s' … e]` and `[s … e']`. This corrects §3,
which had listed four cases and named two of them holes.

**Reading a code off a tangle.** Done: `Tangle/ToCode.lean` walks the strands (`edge`
from a boundary end, then `opposite` and `edge` from an interior dart), takes primes from
`incoming`, over and under from port parity against `over`, signs from `signOf`. The two
examples give `[[a'O1+O2-d'],[bU1+O3+e],[c'U2-U3+f']]` for `R3aHigh` and
`[[a'O3-O2+d'],[bO1+U2+e],[c'U1+U3-f']]` for `R3aLow`, both derived and both parsing
again. The parity argument is a theorem there, not an argument on paper.

Two limits. Closed strands are not reported: they need a canonical port relabelling and a
rotation, and no example has one yet. And the ports reported are the source's own, not
canonical in the §6 sense.

One loose end resolved: `R3aLow`'s prose in `Examples/Tangles.lean` matches the derived
code exactly, crossing numbers included, so it is `R3aHigh`'s prose that is displaced —
same boundary pairs and over/under patterns, crossing numbers shifted by one cyclically.
The `edge` table is authoritative and the `R3aHigh` docstring needs a look.

A caveat for future tests: `decide +kernel` does not get through the printing pipeline on
these examples, so `Tests/TangleToCode.lean` uses `#guard`, which the interpreter
evaluates. The kernel-checked content is the general theorem in `ToCode.lean`.

**Circle rotation.** **Open, and the reason for the decision of 2026-12-25.** `kinkForward`
and `turnSign` both compute a rotation from arrows and the port frame, and they disagree on
CurlB: `kinkForward` gives `+` for both example curls, the turn sum gives `-` for the one whose
lower kink port points outward. The A/B question this item used to raise is settled elsewhere —
`A` is `TraceSmoothing.a` of the crossing's over bit, so `Curl` is `overChoice = true` and its
`smoothedA` is `adjacentA` — but the rotation itself is not. A plane reading (inside/outside,
clockwise/counterclockwise) was rejected for knots and links; the next attempt is
checkerboard-based. See `docs/reviews/ab-smoothing-audit.md` for the A/B half.

**Knot and link code.** Implemented and covers the `[+]`/`[-]`/`[]` circle markers, but
nothing there knows about boundary ends, primes, or strands: see the deferred surgery
above.

**Knot Gauss code surgery, direction discipline.** `Diagram` records the direction of
every component that has encounters, in visit order, and of none that has no
encounters, so a crossing-free component is directionless unless a `DirectedDiagram`
wrapper supplies it. The tangle code makes the boundary-end agreement explicit with
primes; the knot code has no equivalent. Revisit once the tangle code is working, so
that the two grammars agree about where direction lives. Decided 2026-12-24 that this
is deferred, not dropped.

**`addR1?` preservation of `WellFormed`.** Proved for the inserted crossing
(`curl_contract`) but not for the whole diagram. Needs a lemma relating
`encounters (D.set ci x)` to `encounters D ++ x`; with that, the result should be short.

**Crossing signs.** `signOf` in `Tangle/Sign.lean` computes the sign from `over` and
`incoming`: port zero north, ports clockwise, entry port is the incoming dart, sign is
the determinant of the ordered pair (over direction, under direction). `Tests/Tangle.lean`
proves it reproduces the recorded signs of `R3aHigh` (`+ - +`) and `R3aLow` (`+ + -`).
Since `Tangle` carries no sign field, the identity is now a definition rather than a
conjecture. Still open: that the definition agrees with the standard oriented crossing
sign of an underlying drawing, which needs the geometric realization the model does not
claim.

**Port assignment, and the round-trip theorem.** The convention is settled: at each
crossing the first encountered passage takes ports 0 and 2, the second takes 1 and 3
with its entry fixed by the crossing sign, and renumbering ports is a canonical
labelling choice rather than geometry. One piece of the model has to be kept in view
when building it: strands are the orbits of `d ↦ opposite (edge d)` on interior darts,
terminating at boundary darts, so the reconstruction has to build `edge` such that those
orbits are the code's strands. What is outstanding is the proof. The statement
to prove: reconstructing a dart map from a code yields a map isomorphic to the original
as a combinatorial map, up to an independent cyclic relabelling of the ports at each
crossing. Not literal equality of labels. The case table relating sign to entry port is
an implementation detail and has to be pinned against `R3aHigh`. `TangleMap` and
`IsDiskPlanar` have not been read closely enough to start.
