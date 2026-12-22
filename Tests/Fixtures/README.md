# Shared dart-map fixtures, version 1

`dart-maps-v1.json` contains deterministic finite inputs and Python observations.
`Tests/FiniteFixtures.lean` is generated from the same records and is imported
by `Tests.lean`. It uses kernel-checked `decide`, not native evaluation.
The default Lean build does not need Python or read JSON at runtime.

Generate from the companion Python checkout:

```powershell
.\.venv\Scripts\python.exe generate_fixtures.py --neuna '\\wsl.localhost\Ubuntu-24.04\home\haus\projects\neuna'
.\.venv\Scripts\python.exe generate_fixtures.py --neuna '\\wsl.localhost\Ubuntu-24.04\home\haus\projects\neuna' --check
.\.venv\Scripts\python.exe -m unittest -q
```

Pass any checkout path to `--neuna`. `--check` verifies both generated files
without writing. The generator and validation live in the Python project at
`generate_fixtures.py` and `src/FiniteFixtures.py`. All text is UTF-8.

## Contract

Each record has `name`, `source`, and `expected`. The source has:

- `version`: exactly `neuna-darts-v1`.
- `kind`: `map4` or `rotation-map`.
- `portCounts`: allocated slots per original vertex; includes isolates.
- `dartPorts`: occupied `[vertexIndex, portIndex]` pairs, unique and sorted.
  Array position is the portable dart ID. Thus Map4 ID is `4*v+p`.
- `edge`: partner IDs, a fixed-point-free involution.
- `rotation`: next occupied port in the positive cyclic direction at that vertex.
- `originalCircles`: separately recorded unique circle identities.
- Optional `incoming`: one Bool per dart, checked across edges and opposite
  ports; allowed only for complete four-port original sources.
- Optional `over`: one Bool per Map4 vertex, using Lean polarity: true means 0/2.
- Optional `state`: one of `unchanged`, `adjacentA`, `adjacentB` per Map4 vertex.
  This preserves a state selection but does not yet implement decorated traces.

Import validates structure and preserves decorations in the fixture record;
`importFixture` returns the underlying general `Thing` only. Arrows and over
bits are not silently installed as new Thing attributes. Admission to Map4
rejects any general-map record. Original-circle identities remain in the
record; `Thing` receives only their count.

No Python object identities or set iteration order become external identifiers.
Serialization is deterministic, not canonicalization up to map isomorphism.
Cycles start at their least dart and follow positive rotation. Color names
and geometric positions are not inferred. This format has no nesting or
geometric realization field yet; those require a later explicit extension.

## Coverage and evidence

The 12 fixtures cover empty data, one/two original circles, triangle, single
edge, theta, R1, Hopf, trefoil, interlaced loops, higher valence with a vacant
slot, and disconnected data with isolated vertices.

Python tests compare the table observations against the actual object API:
face-next, face sets, sector incidence with repetition, dual rotation, and dual
face-next through the returned dart correspondence. They check round trips,
malformed inputs, and regeneration determinism.

Lean builds actual `Map4` values, verifies involution/no-fixed-point laws,
checks face-next and every expected dart face against `faceOf`, checks face
counts and supplied orientation laws, and constructs oriented diagrams to
check supplied over bits. Empty-circle component counts use the existing
`OrientedDiagram.unlink` API.

General-valence records currently have kernel-checked finite edge/rotation
laws and the expected face-step tables. They are also consumed by `Tests/RotationMap.lean`, which instantiates the
production `RotationMap` and checks face tables, counts, and duality.
Likewise, dual/Tait correctness theorems, collision-retaining semantics and
geometric nesting are not established by these finite regressions.
