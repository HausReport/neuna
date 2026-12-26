/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.Tangle
import all Mathlib.Data.List.Defs
import all Mathlib.Data.List.Perm.Basic

/-! Small oriented disk tangles with kernel-checked capped Euler certificates.
Boundary labels are the Python examples' counterclockwise endpoint order.
These are concrete constructions, not Reidemeister-invariance proofs. -/
public section
-- Permit kernel reduction of certified well-founded component saturation.
attribute [local semireducible] Neuna.CombinatorialMaps.RotationMap.Search.close
namespace Examples.Tangles
open Neuna.CombinatorialMaps Neuna.Representations

namespace Arc
/-- Original edge table in interior-then-CCW-boundary dart order. -/
def edge (d : TangleDart 0 1) : TangleDart 0 1 :=
  match d with
  | .inl (v, p) => match v.val, p.val with
    | _, _ => .inl (v, p)
  | .inr b => match b.val with
    | 0 => (Sum.inr 1)
    | 1 => (Sum.inr 0)
    | _ => .inr b
/-- Valid original edge wiring, allowing loops and boundary ends. -/
def map : TangleMap 0 1 where
  edge := { toFun := edge, invFun := edge, left_inv := by decide, right_inv := by decide }
  edge_involutive := by change ∀ d, edge (edge d) = d; decide
  edge_no_fixed := by decide
/-- Incoming-to-vertex arrows; incoming-to-disk boundary arrows are their negation. -/
def incoming (d : TangleDart 0 1) : Bool :=
  match d with
  | .inl (v, p) => match v.val, p.val with
    | _, _ => false
  | .inr b => match b.val with
    | 0 => true
    | 1 => false
    | _ => false
/-- The over assignment: `true` puts the overpass on interior ports 0 and 2. -/
def overChoice : Fin 0 → Bool := fun _ => true

/-- The oriented source, including its checked disk-admissibility certificate. -/
def diagram : Tangle 0 1 where
  toTangleMap := map
  incoming := incoming
  incoming_edge := by decide
  incoming_opposite := by decide
/-- The original source as an unsmoothed tangle trace. -/
def original : TangleTrace diagram := TangleTrace.root diagram
end Arc

namespace Crossing
/-- Original edge table in interior-then-CCW-boundary dart order. -/
def edge (d : TangleDart 1 2) : TangleDart 1 2 :=
  match d with
  | .inl (v, p) => match v.val, p.val with
    | 0, 0 => (Sum.inr 3)
    | 0, 1 => (Sum.inr 2)
    | 0, 2 => (Sum.inr 1)
    | 0, 3 => (Sum.inr 0)
    | _, _ => .inl (v, p)
  | .inr b => match b.val with
    | 0 => (Sum.inl (0, 3))
    | 1 => (Sum.inl (0, 2))
    | 2 => (Sum.inl (0, 1))
    | 3 => (Sum.inl (0, 0))
    | _ => .inr b
/-- Valid original edge wiring, allowing loops and boundary ends. -/
def map : TangleMap 1 2 where
  edge := { toFun := edge, invFun := edge, left_inv := by decide, right_inv := by decide }
  edge_involutive := by change ∀ d, edge (edge d) = d; decide
  edge_no_fixed := by decide
/-- Incoming-to-vertex arrows; incoming-to-disk boundary arrows are their negation. -/
def incoming (d : TangleDart 1 2) : Bool :=
  match d with
  | .inl (v, p) => match v.val, p.val with
    | 0, 0 => false
    | 0, 1 => false
    | 0, 2 => true
    | 0, 3 => true
    | _, _ => false
  | .inr b => match b.val with
    | 0 => false
    | 1 => false
    | 2 => true
    | 3 => true
    | _ => false
/-- The over assignment: `true` puts the overpass on interior ports 0 and 2, as the importer
reads a code. Under it `A` is `adjacentA`. -/
def overChoice : Fin 1 → Bool := fun _ => true

/-- The oriented source, including its checked disk-admissibility certificate. -/
def diagram : Tangle 1 2 where
  toTangleMap := map
  incoming := incoming
  incoming_edge := by decide
  incoming_opposite := by decide
/-- The original source as an unsmoothed tangle trace, under this fixture's over assignment. -/
def original : TangleTrace diagram := TangleTrace.root diagram overChoice
/-- The `A` smoothing at the original crossing, preserving all source decorations. -/
def smoothedA : TangleTrace diagram := original.smooth 0 (.a (overChoice 0)) rfl
/-- The `B` smoothing at the original crossing, with collisions retained. -/
def smoothedB : TangleTrace diagram := original.smooth 0 (.b (overChoice 0)) rfl
end Crossing

namespace Curl
/-- Original edge table in interior-then-CCW-boundary dart order. -/
def edge (d : TangleDart 1 1) : TangleDart 1 1 :=
  match d with
  | .inl (v, p) => match v.val, p.val with
    | 0, 0 => (Sum.inr 0)
    | 0, 1 => (Sum.inr 1)
    | 0, 2 => (Sum.inl (0, 3))
    | 0, 3 => (Sum.inl (0, 2))
    | _, _ => .inl (v, p)
  | .inr b => match b.val with
    | 0 => (Sum.inl (0, 0))
    | 1 => (Sum.inl (0, 1))
    | _ => .inr b
/-- Valid original edge wiring, allowing loops and boundary ends. -/
def map : TangleMap 1 1 where
  edge := { toFun := edge, invFun := edge, left_inv := by decide, right_inv := by decide }
  edge_involutive := by change ∀ d, edge (edge d) = d; decide
  edge_no_fixed := by decide
/-- Incoming-to-vertex arrows; incoming-to-disk boundary arrows are their negation. -/
def incoming (d : TangleDart 1 1) : Bool :=
  match d with
  | .inl (v, p) => match v.val, p.val with
    | 0, 0 => false
    | 0, 1 => true
    | 0, 2 => true
    | 0, 3 => false
    | _, _ => false
  | .inr b => match b.val with
    | 0 => true
    | 1 => false
    | _ => false
/-- The over assignment: `true` puts the overpass on interior ports 0 and 2.

Ports 0 and 1 run out to the boundary, so the kink is the `2`--`3` passage and it is the *over*pass:
this curl is `Ω1b`'s right-hand side, `[[aO1+U1+b]]`. Under this reading `A` is `adjacentA`, the
smoothing that closes the kink. -/
def overChoice : Fin 1 → Bool := fun _ => true

/-- The oriented source, including its checked disk-admissibility certificate. -/
def diagram : Tangle 1 1 where
  toTangleMap := map
  incoming := incoming
  incoming_edge := by decide
  incoming_opposite := by decide
/-- The original source as an unsmoothed tangle trace, under this fixture's over assignment. -/
def original : TangleTrace diagram := TangleTrace.root diagram overChoice
/-- The `A` smoothing at the original crossing: `adjacentA` here, and it closes the kink. -/
def smoothedA : TangleTrace diagram := original.smooth 0 (.a (overChoice 0)) rfl
/-- The `B` smoothing at the original crossing: `adjacentB`, which leaves the collided arc. -/
def smoothedB : TangleTrace diagram := original.smooth 0 (.b (overChoice 0)) rfl
end Curl

/-! ### The other curl, same ends and same arrows

The kink joins ports 1 and 2 rather than 2 and 3. The two curls read the same way round
the boundary, and the crossing sign differs: this one is positive where `Curl` is
negative. Written as a tangle code, `[aU1+O1+b]` against `Curl`'s `[aU1-O1-b]`. -/
namespace CurlB
/-- Original edge table in interior-then-CCW-boundary dart order. -/
def edge (d : TangleDart 1 1) : TangleDart 1 1 :=
  match d with
  | .inl (v, p) => match v.val, p.val with
    | 0, 0 => (Sum.inr 0)
    | 0, 1 => (Sum.inl (0, 2))
    | 0, 2 => (Sum.inl (0, 1))
    | 0, 3 => (Sum.inr 1)
    | _, _ => .inl (v, p)
  | .inr b => match b.val with
    | 0 => (Sum.inl (0, 0))
    | 1 => (Sum.inl (0, 3))
    | _ => .inr b
/-- Valid original edge wiring, allowing loops and boundary ends. -/
def map : TangleMap 1 1 where
  edge := { toFun := edge, invFun := edge, left_inv := by decide, right_inv := by decide }
  edge_involutive := by change ∀ d, edge (edge d) = d; decide
  edge_no_fixed := by decide
/-- Incoming-to-vertex arrows; incoming-to-disk boundary arrows are their negation. -/
def incoming (d : TangleDart 1 1) : Bool :=
  match d with
  | .inl (_, p) => match p.val with
    | 0 => true
    | 1 => true
    | 2 => false
    | _ => false
  | .inr b => match b.val with
    | 0 => false
    | _ => true
/-- The over assignment: `false` here, so the overpass is on interior ports 1 and 3.

The kink here is the `1`--`2` passage, which is the *under*pass under this reading, so this curl is
`Ω1a`'s right-hand side, `[[aO1-U1-b]]`. The letters come out crosswise: `A` is `adjacentB`, the
smoothing that closes the kink, and `B` is `adjacentA`. -/
def overChoice : Fin 1 → Bool := fun _ => false

/-- The oriented source, including its checked disk-admissibility certificate. -/
def diagram : Tangle 1 1 where
  toTangleMap := map
  incoming := incoming
  incoming_edge := by decide
  incoming_opposite := by decide
/-- The original source as an unsmoothed tangle trace, under this fixture's over assignment. -/
def original : TangleTrace diagram := TangleTrace.root diagram overChoice
/-- The `A` smoothing at the original crossing: `adjacentB` here, and it closes the kink. -/
def smoothedA : TangleTrace diagram := original.smooth 0 (.a (overChoice 0)) rfl
/-- The `B` smoothing at the original crossing: `adjacentA`, which leaves the collided arc. -/
def smoothedB : TangleTrace diagram := original.smooth 0 (.b (overChoice 0)) rfl
end CurlB

/-! ### Polyak's `Ω3a`, drawn as a three-strand tangle

Three strands, each pair crossing exactly once, so the three crossings form a
triangle rather than a braid. Boundary ends run counterclockwise from `a` at
9 o'clock: `a b c` along the top, `f e d` along the bottom, and the `Fin 6`
index order is `a, f, e, d, c, b`.

Strands, read in the direction of their arrows:

* `d → 2 → 1 → a`, over at both crossings;
* `b → 1 → 3 → e`, under at 1 and over at 3;
* `f → 3 → 2 → c`, under at both crossings.

Crossing signs are `+ - +`. They are carried as data here: the ports and arrows
already determine them, but that theorem is not proved yet, so the code keeps
the signs. -/
namespace R3aHigh
/-- Original edge table in interior-then-CCW-boundary dart order. -/
def edge (d : TangleDart 3 3) : TangleDart 3 3 :=
  match d with
  | .inl (v, p) => match v.val, p.val with
    | 0, 0 => (Sum.inl (1, 2))
    | 0, 1 => (Sum.inl (2, 2))
    | 0, 2 => (Sum.inr 0)
    | 0, 3 => (Sum.inr 5)
    | 1, 0 => (Sum.inr 3)
    | 1, 1 => (Sum.inl (2, 3))
    | 1, 2 => (Sum.inl (0, 0))
    | 1, 3 => (Sum.inr 4)
    | 2, 0 => (Sum.inr 2)
    | 2, 1 => (Sum.inr 1)
    | 2, 2 => (Sum.inl (0, 1))
    | 2, 3 => (Sum.inl (1, 1))
    | _, _ => .inl (v, p)
  | .inr b => match b.val with
    | 0 => (Sum.inl (0, 2))
    | 1 => (Sum.inl (2, 1))
    | 2 => (Sum.inl (2, 0))
    | 3 => (Sum.inl (1, 0))
    | 4 => (Sum.inl (1, 3))
    | 5 => (Sum.inl (0, 3))
    | _ => .inr b
/-- Valid original edge wiring, allowing loops and boundary ends. -/
def map : TangleMap 3 3 where
  edge := { toFun := edge, invFun := edge, left_inv := by decide, right_inv := by decide }
  edge_involutive := by change ∀ d, edge (edge d) = d; decide
  edge_no_fixed := by decide
/-- Incoming-to-vertex arrows; incoming-to-disk boundary arrows are their negation. -/
def incoming (d : TangleDart 3 3) : Bool :=
  match d with
  | .inl (v, p) => match v.val, p.val with
    | 0, 0 => true
    | 0, 1 => false
    | 0, 2 => false
    | 0, 3 => true
    | 1, 0 => true
    | 1, 1 => true
    | 1, 2 => false
    | 1, 3 => false
    | 2, 0 => false
    | 2, 1 => true
    | 2, 2 => true
    | 2, 3 => false
    | _, _ => false
  | .inr b => match b.val with
    | 0 => true
    | 1 => false
    | 2 => true
    | 3 => false
    | 4 => true
    | 5 => false
    | _ => false
/-- The over assignment: `true` puts the overpass on interior ports 0 and 2. -/
def overChoice : Fin 3 → Bool := fun _ => true

/-- The oriented source, including its checked disk-admissibility certificate. -/
def diagram : Tangle 3 3 where
  toTangleMap := map
  incoming := incoming
  incoming_edge := by decide
  incoming_opposite := by decide
/-- Crossing signs in crossing order, true for `+`. Data, not yet a theorem. -/
def signs : Fin 3 → Bool := fun i => match i.val with
  | 1 => false
  | _ => true
/-- The original source as an unsmoothed tangle trace. -/
def original : TangleTrace diagram := TangleTrace.root diagram
/-- The black smoothing at crossing 1.

Lean carries no checkerboard colouring, so the name records the convention rather than a
computed fact: with the face `a,1,b,a` taken as the black reference face, the black
smoothing at crossing 1 is `adjacentB`, the one that joins the two black faces. It splits
`d,a,b,e` into the sink strand `d → b` and the source strand `a → e`. -/
def blackAt1 : TangleTrace diagram := original.smooth 0 .adjacentB rfl
/-- Black at crossing 1, then white at crossings 2 and 3.

White at crossing 2 is `adjacentB` and white at crossing 3 is `adjacentA` under the same
reference face, because `blackPairs` is `(B, A, B)`. The strand `b → a` then holds all four
ports of crossing 1, so it turns there twice and carries both holes. -/
def blackAt1WhiteAt2WhiteAt3 : TangleTrace diagram :=
  ((original.smooth 0 .adjacentB rfl).smooth 1 .adjacentB (by decide)).smooth 2 .adjacentA
    (by decide)
end R3aHigh

/-! ### Polyak's `Ω3a`, low drawing

The same three-strand shape with the crossing labels permuted: `d → 2 → 3 → a` over
twice, `b → 1 → 2 → e` over then under, `f → 3 → 1 → c` under twice. Signs are `+ + -`.
Strand pairwise intersections are strand1–strand2 at crossing 2, strand2–strand3 at
crossing 1 and strand3–strand1 at crossing 3. -/
namespace R3aLow
/-- Original edge table in interior-then-CCW-boundary dart order. -/
def edge (d : TangleDart 3 3) : TangleDart 3 3 :=
  match d with
  | .inl (v, p) => match v.val, p.val with
    | 0, 0 => (Sum.inl (1, 2))
    | 0, 1 => (Sum.inl (2, 3))
    | 0, 2 => (Sum.inr 5)
    | 0, 3 => (Sum.inr 4)
    | 1, 0 => (Sum.inr 2)
    | 1, 1 => (Sum.inl (2, 0))
    | 1, 2 => (Sum.inl (0, 0))
    | 1, 3 => (Sum.inr 3)
    | 2, 0 => (Sum.inl (1, 1))
    | 2, 1 => (Sum.inr 1)
    | 2, 2 => (Sum.inr 0)
    | 2, 3 => (Sum.inl (0, 1))
    | _, _ => .inl (v, p)
  | .inr b => match b.val with
    | 0 => (Sum.inl (2, 2))
    | 1 => (Sum.inl (2, 1))
    | 2 => (Sum.inl (1, 0))
    | 3 => (Sum.inl (1, 3))
    | 4 => (Sum.inl (0, 3))
    | 5 => (Sum.inl (0, 2))
    | _ => .inr b
/-- Valid original edge wiring, allowing loops and boundary ends. -/
def map : TangleMap 3 3 where
  edge := { toFun := edge, invFun := edge, left_inv := by decide, right_inv := by decide }
  edge_involutive := by change ∀ d, edge (edge d) = d; decide
  edge_no_fixed := by decide
/-- Incoming-to-vertex arrows; incoming-to-disk boundary arrows are their negation. -/
def incoming (d : TangleDart 3 3) : Bool :=
  match d with
  | .inl (v, p) => match v.val, p.val with
    | 0, 0 => false
    | 0, 1 => true
    | 0, 2 => true
    | 0, 3 => false
    | 1, 0 => false
    | 1, 1 => false
    | 1, 2 => true
    | 1, 3 => true
    | 2, 0 => true
    | 2, 1 => true
    | 2, 2 => false
    | 2, 3 => false
    | _, _ => false
  | .inr b => match b.val with
    | 0 => true
    | 1 => false
    | 2 => true
    | 3 => false
    | 4 => true
    | 5 => false
    | _ => false
/-- The over assignment: `true` puts the overpass on interior ports 0 and 2. -/
def overChoice : Fin 3 → Bool := fun i => i.val != 1

/-- The oriented source, including its checked disk-admissibility certificate. -/
def diagram : Tangle 3 3 where
  toTangleMap := map
  incoming := incoming
  incoming_edge := by decide
  incoming_opposite := by decide
/-- Crossing signs in crossing order, true for `+`. Data, not yet a theorem. -/
def signs : Fin 3 → Bool := fun i => i.val != 2
/-- The original source as an unsmoothed tangle trace. -/
def original : TangleTrace diagram := TangleTrace.root diagram
/-- The Seifert state: every crossing smoothed so that no joint joins two equal arrows.

In marker terms this tangle's Seifert state is all black. -/
def seifert : TangleTrace diagram :=
  ((original.smooth 0 .adjacentA rfl).smooth 1 .adjacentB (by decide)).smooth 2 .adjacentB
    (by decide)
end R3aLow

end Examples.Tangles
