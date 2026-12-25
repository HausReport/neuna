# The signed Gauss code

This note states, in one place, what the signed Gauss code is in this library
and what the Lean development actually claims about it. It exists because the
module docstrings said "the fixed Gauss-code convention" without ever fixing it.

Code: `Neuna/Representations/CodePayload.lean` (the payload types `Strand`, `Sign`,
`Encounter`), `Neuna/Representations/GaussCode.lean` (the structural model) and
`Neuna/Representations/GaussDart/` (the port model and the conversions).
Solver-facing prose: `gauss-code-contract.tex`; that document is written against
an older repository layout, so prefer this note for names and scope.

## The code

A diagram is an ordered list of components. A component is an oriented cyclic
word of encounters; a cyclic word is stored as a linear list, so its starting
point is representational.

An encounter is

```
O or U   label   + or -
```

written `O12-`: over or under, a positive label, and the crossing sign.

- Labels are global: a label belongs to a crossing, not to a component.
- A crossing is met exactly twice, once over and once under, carrying the same
  sign. The two visits may lie on one component or on two.
- `[]` is one crossing-free circle; `[[],[]]` is the two-component unlink; an
  empty component may sit anywhere in the list. A diagram with no components has
  no code (`empty_not_wellFormed`).

## The sign convention

This is the part that was implicit. **Face along the oriented overpassing
strand. If the oriented underpassing strand points to your left, the crossing is
positive; if it points to your right, it is negative.** With tangents taken in
the direction of travel, that is

```
det(over tangent, under tangent) > 0   <=>   positive.
```

Three consequences worth keeping straight:

1. The sign belongs to the crossing, so both encounters carry it. In Lean this
   is enforced structurally: `WellFormed` demands that `Encounter.mate` — same
   label and sign, opposite strand — also occur in the diagram.
2. The sign is neither a traversal flag nor an over/under flag. Over/under is
   local to the visit; the sign is not, and it does not change when a component
   is read from a different starting point.
3. The convention is not a free choice. On the port model, `crossingSign` is
   defined from the rotation of the four ports, and `crossingSign_det`
   (`GaussDart/Handedness.lean`) proves that it agrees with the determinant above
   at every crossing of every oriented diagram. That theorem is what makes
   `Sign.positive` mean something geometric rather than being a label.

## What is proved

Structural, for arbitrary data:

- `wellFormedCheck_eq_true_iff` — the executable validator agrees with
  `WellFormed`.
- `encounters_rotate_perm`, `rotateDiagram_wellFormed`,
  `normalize_wellFormed` — rotation preserves encounters as a permutation and
  preserves well-formedness.
- `relabel_wellFormed` — a label map that is positive and injective on the
  labels actually present preserves well-formedness.
- `normalize_component_count`, `normalize_encounter_count`,
  `normalize_encounters_perm` — normalization preserves components and visits.

Bridging codes and diagrams:

- `fromGaussCode_iff` — a code imports to a based diagram exactly when it is
  well formed.
- `exportCode : LinkDiagram → ValidCode`, with `exportCode_respects` and
  `exportQuotient` — export respects diagram isomorphism and descends to
  quotients; `DiagramIso.export_match` and `DiagramIso.sign` say the exported
  codes agree, signs included.
- `crossingSign_det` — the handedness check described above.

Normalization is rotation to the minimum-label overpass, falling back to the
minimum-label underpass (`componentStart`, `normalize`).

## Not claimed

No planar-realizability test: `WellFormed` accepts codes with no planar
realization. No consecutive-labelling requirement. No general cyclic-invariance
or idempotence theorem for `normalize` (only concrete kernel-checked cases). No
geometric isotopy model and no classification.

## Where the port went

An encounter records over/under, label and sign, but **not which of the four
ports the visit uses**. That is not an information loss: the port is a global
function of the word, not of the encounter, which is why a single `O3` is
ambiguous while the whole component is not, and why `fromGaussCode` can
reconstruct the diagram.

The port model is `Dart n = Fin n × ZMod 4`: four ports per crossing at
N, E, S, W, rotation `+1` clockwise, overpass on ports `0` and `2`, with an
`incoming` arrow per dart (`OrientedDiagram`).

This distinction is the one to keep in view for the smoothing work. A joint is a
pair of *ports*, and the smoothing chosen at a crossing is exactly a choice of
which ports are joined: `V` joins `n0s0` and `n1s1`, `H` joins `n0n1` and
`s0s1`. An encounter names neither, so a trace code cannot be built by writing
down encounters alone; it needs the resolved-crossing bit that the R3 trace-code
section carries.
