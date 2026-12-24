Outstanding work in this area, newest first.

**Tangle and tangle-trace code.** Not implemented. The specification is
`docs/tangle-code-grammar.md`; no Lean parser, no tests, no book section yet. The knot
and link code (`GaussCodeIO.lean`) is implemented and covers the `[+]`/`[-]`/`[]`
circle markers, but nothing there knows about boundary ends, primes, or strands.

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

**The crossing-sign identity.** `sign v = f (over v, incoming v)` on the four ports of
`v`, i.e. the sign is the orientation of the ordered pair (over-passage direction,
under-passage direction) in the clockwise port frame. Holds in `R3aHigh`; not proved.
Until it is, `signs` stays source data and the tangle code keeps its `+`/`-` per visit.

**Port assignment from the sign.** The tangle code reconstructs port pairs from strand
order and derives which port a passage enters from the crossing sign. That is a
conjecture about `TangleMap` until checked, and it needs the isomorphism statement
first: canonical port assignment gives a map isomorphic to the original up to an
independent cyclic relabelling of ports at each crossing. `TangleMap` and
`IsDiskPlanar` have not been read closely enough to state it.
