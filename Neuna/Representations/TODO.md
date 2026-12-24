Outstanding work in this area, newest first.

**Trace code, syntax layer.** Done: `TraceCodeIO.lean` parses and prints trace codes,
checked against the 32 traces the harness emits. Outstanding above it: binding a parsed
code to a `TangleTrace` (the trace header is still an open question in the spec), and a
round-trip theorem, since the tests are concrete cases only.

**Tangle code, syntax layer.** Done: `TangleCodeIO.lean` parses, validates and prints
tangle codes, with regressions in `Tests/TangleCode.lean`. Outstanding: port
reconstruction from the code (the §6 convention), a round-trip theorem, and the book
section. Nothing ties a code to a `Tangle` object yet.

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
