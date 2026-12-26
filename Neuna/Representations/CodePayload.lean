/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

/-!
# The payload a crossing visit carries

A diagram code and a tangle code write the same token at a crossing: over or under, the
crossing label, and the sign. Only the envelope differs -- a closed component for a link, an
open strand between boundary ends for a tangle -- so the token is one type, written once here
and read by both.

The tangle side spells the same three fields as plain `Bool`s, which is why `isOver`,
`isPositive` and `ofOver` exist: they are the conversion, not a second representation. The
`render` here is the single `O1+` spelling both printers emit.
-/

@[expose] public section

namespace Neuna.Representations

/--
The local overpass/underpass role of a visit to a crossing.
This records which arc is above the other, independently of the crossing sign.
-/
inductive Strand where
  /-- The arc passes above the other arc at this visit. -/
  | over
  /-- The arc passes below the other arc at this visit. -/
  | under
  deriving Repr, DecidableEq

/--
The oriented crossing sign, shared by both visits to a well-formed crossing.
It is independent of whether a particular visit is an overpass or an underpass,
and independent of where a component's traversal starts.

The convention: face along the oriented overpassing strand; the crossing is
positive when the oriented underpassing strand points to the left and negative
when it points to the right. Equivalently `det(over tangent, under tangent) > 0`
for tangents in the direction of travel. `GaussDart.crossingSign_det` proves the
port-level `crossingSign` agrees with that determinant, so this is a checked
convention and not an arbitrary label. See `docs/gauss-code.md`.
-/
inductive Sign where
  /-- The oriented underpassing strand points to the left of the overpassing one. -/
  | positive
  /-- The oriented underpassing strand points to the right of the overpassing one. -/
  | negative
  deriving Repr, DecidableEq

/--
One visit along an oriented component to a labeled, signed crossing.
The raw record permits zero labels and inconsistent mates; `WellFormed` supplies
the global constraints rather than enforcing them in the constructor.
-/
structure Encounter where
  /-- Crossing identity; well-formed diagrams require a positive label. -/
  crossing : Nat
  /-- Whether this visit passes over or under its mate. -/
  strand : Strand
  /-- Oriented crossing sign, equal at both visits in a well-formed diagram. -/
  sign : Sign
  deriving Repr, DecidableEq

/-- The integer reading of a sign: `+1` positive, `-1` negative. This is the only place a crossing
sign becomes a number, so the writhe and the linking numbers add the same `±1`. -/
def Sign.toInt : Sign → Int
  | .positive => 1
  | .negative => -1

/-- Whether the visit passes over, as the tangle side spells it. -/
def Strand.isOver : Strand → Bool
  | .over => true
  | .under => false

/-- Whether the sign is positive, as the tangle side spells it. -/
def Sign.isPositive : Sign → Bool
  | .positive => true
  | .negative => false

/-- The over bit of a visit. -/
def Encounter.over (e : Encounter) : Bool := e.strand.isOver

/-- Build a visit from the two bits the tangle side reads off a diagram. -/
def Encounter.ofOver (over : Bool) (crossing : Nat) (sign : Bool) : Encounter :=
  ⟨crossing, if over then .over else .under, if sign then .positive else .negative⟩

/-- One raw visit as `O`/`U`, its decimal label, and its sign.

This spelling permits invalid labels and does not check mate consistency; validation is the
caller's. -/
def Encounter.render (e : Encounter) : String :=
  (if e.strand.isOver then "O" else "U") ++ toString e.crossing ++
    (if e.sign.isPositive then "+" else "-")

end Neuna.Representations
