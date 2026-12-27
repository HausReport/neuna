# Checkerboards: the versions there are, and one to use

Written before any work on an `OrientedDiagram` colouring, to settle which of the existing
definitions that is. Nothing here is a decision on the user's behalf; the questions are at the end.

## The versions

| module | carrier | colours | has |
|---|---|---|---|
| `Neuna/CombinatorialMaps/Checkerboard.lean` | `Map4 n` (four ports at every vertex) | `C2 M = Face M → ZMod 2` | `IsCheckerboard`, `checkerboard_exists` for planar maps, and (new) the crossing bit and a certified search |
| `Neuna/CombinatorialMaps/FiniteCheckerboard.lean` | `RotationMap D` (any valence) | `M.Face → Bool` | `IsCheckerboard`, decidability, brute-force `checkerboard?`, completeness, complement |
| `Neuna/Representations/Tangle/Checkerboard.lean` | a tangle | `TangleBoundaryDart n m → Bool` | a *relative* colouring: constant along augmented facial steps, flipped across original strand edges, lifted from a capped-face colouring |
| `Examples/Tangles.lean` (prose) | `R3aHigh` | — | `blackPairs = (B, A, B)` computed by hand against a chosen black face |
| `Examples/KauffmanExercise23.lean` (prose) | a universe | — | the chain-complex argument, in words |

Consumers: the first is what `Tait.lean`, `Alternating.lean` and `KnotUniverses/BicycleUniverse.lean`
use. The second is imported by the third and by nothing else. The third is imported by nothing.

## Are the first two the same thing?

The carriers differ genuinely once: a *capped* tangle has degree-three boundary vertices, so it is
not a `Map4` at all and `RotationMap` is its honest carrier. For everything four-valent the two
carriers agree definitionally — `Map4.toRotationMap` (`Map4Adapter.lean`) keeps the darts and the
edge permutation and has the same faces (`toRotationMap_faces` is `rfl`) — so `Map4` and
`RotationMap` are not two notions.

What is duplicated is the *codomain*: `ZMod 2` (homology-friendly: the predicate is literally "the
all-ones edge chain is a boundary of this face chain") against `Bool` (decidable, so searchable).
Neither predates the other in usefulness, and nobody had stated that they agree, which is why it
looked like two definitions. The bridge is now proved, in `Checkerboard.lean`:

```
isCheckerboard_toRotationMap_iff (M : Map4 n) (c : Face M → Bool) :
  M.toRotationMap.IsCheckerboard c ↔ IsCheckerboard M (fun f => if c f then 1 else 0)
```

a two-case check on `ZMod 2`. So "a checkerboard" is one predicate on two carriers, and the `Bool`
codomain survives only as the enumeration the search runs over
(`FiniteCheckerboard.FaceColorSearch.assignments`).

The search on `Map4` now returns `C2 M` rather than a `Bool`-valued function, so a link-side caller
never meets the `Bool` codomain: `Map4.checkerboard? (M) (darts) : Option (C2 M)`, with
`checkerboard?_valid` certifying a hit and `checkerboard?_none_iff` turning a miss into a proof that
no colouring exists.

## What a colouring gives you, and what is still prose

All of this is now theorems in `CombinatorialMaps/Checkerboard.lean`:

* neighbouring sectors at a crossing differ, sectors two ports apart agree
  (`cornerBlack_rotate`, `cornerBlack_opposite`);
* hence one bit per crossing — `blackEven`, the sectors at ports `0` and `2` are black —
  determines all four sector colours (`sectors_determined`);
* exchanging both colours is again a colouring (`complement`) and flips every crossing's bit
  (`complement_blackEven`).

The smoothing correspondence is still prose. Pairing ports `0`–`3` and `1`–`2` leaves the sectors at
ports `0` and `2` in one region of the smoothed crossing, so it joins the black faces exactly when
`blackEven` holds; the other pairing separates them. In `TraceSmoothing` terms that is
`blackEven → .adjacentB` and `!blackEven → .adjacentA`. This is the fact `Examples/Tangles.lean`
asserts by hand (`blackPairs = (B, A, B)` against the reference face `a,1,b,a`), and it is not yet a
Lean theorem because "the regions of a smoothed crossing" is not modelled. Stating it needs the
region model, not more checkerboard theory.

## A colouring on an `OrientedDiagram`

`OrientedDiagram n extends Map4 n`, so a colouring is a `C2 D.toMap4`. **The arrows are not used**:
this is a property of the four-valent map, not of the orientation, so no definition is needed at the
`Clean` level — an alias there would be a second name for `Map4.Checkerboard D.toMap4`. Three ways to
obtain one:

1. `D.toMap4.checkerboard? (interiorDarts n)` — `2 ^ faces` assignments, certified and complete;
   fine for the 3–12-crossing catalog, useless beyond it.
2. `checkerboard_exists` — needs `IsPlanar D.toMap4`, is noncomputable, and returns no data.
3. Constructive: root one face and propagate across arcs. This is the only version that scales, and
   it needs the bipartiteness of the face-adjacency graph for planar maps, which is not proved here.

Note that (2) needs planarity, and `OrientedDiagram` imposes none ("arbitrary orientable surfaces"),
so a colouring genuinely may not exist. Keep the certificate (`Map4.Checkerboard`, a colouring plus
its proof, or an `Option`) rather than a total function.

Nothing fixes *which* colour is black. `blackEven` is a fact about a chosen colouring, and
`complement_blackEven` says the other choice flips every bit. A canonical black needs a canonical
thing to point at, and the model deliberately records no plane placement — no outer face, no
geometric regions — so the honest candidates are a root face or a root dart (both would be new
data), or nothing at all.

## Housekeeping found on the way

* `lake build` was not building the whole library. `[[lean_lib]] name = "Neuna"` carried no `globs`,
  so only modules reachable from the `Neuna` root were compiled, and unreferenced modules rotted
  silently: `FiniteCheckerboard` had two errors (an unused `simp` argument, and a `change` that
  parsed `!c a = !!c b` as `!(c a = !!c b)` because `!` binds looser than `=`) and
  `Representations/Tangle/Checkerboard` had three (a `Sum.inl (v, p)` with `p : Fin 4` where a
  `ZMod 4` was wanted, a deprecated `dif_pos`, and a `mem_finRange` step). All five are fixed and
  `globs = ["Neuna", "Neuna.+"]` now builds every module: 27822 jobs, green, warning-free.
* Regression: `Tests/Checkerboard.lean`. One uncolourable map (`loopPair`: one crossing whose
  passages close on themselves, one face) proved uncolourable through `checkerboard?_none_iff`, and
  the right trefoil's colouring read bit by bit — an alternating diagram has a single crossing bit,
  here with the sectors at ports `1` and `3` black.

## Questions

1. Is a colouring a field of `OrientedDiagram`, or the bundle `Map4.Checkerboard`? The bundle keeps
   the diagram free of a derivable choice; a field would make every construction carry it.
2. A canonical black face — root face, root dart, or leave the swap unbroken?
3. Do you want the smoothing correspondence proved now? It needs a region model for a smoothed
   crossing, which is the same machinery the free-circle sense question needs.
4. Keep `Representations/Tangle/Checkerboard` (unreferenced, now compiling) or delete it until the
   capped-face question is on the table?
