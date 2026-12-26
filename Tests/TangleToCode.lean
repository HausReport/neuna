/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.Tangle.ToCode
public import Neuna.Representations.Trace.ToGauss
public import Examples.Tangles
public meta import Neuna.Representations.Tangle.ToCode
public meta import Neuna.Representations.Trace.ToGauss
public meta import Examples.Tangles

/-!
# Codes read off the examples

`toCode` walks each strand of a tangle: `edge` from a boundary end, then `opposite` and
`edge` from an interior dart.  Primes come from `incoming`, over and under from the port
parity against `over`, signs from `signOf`.  These checks are computed, not typed, and
they agree with the prose in `Examples/Tangles.lean` up to reading direction: exactly for
the low drawing, and for the high one up to the cyclic shift of crossing labels noted in
the TODO.

They are evaluated by the interpreter rather than the kernel, since `decide +kernel` does
not get through the printing pipeline on these examples.  The general statement behind
them, that the two primes of an open word agree, is proved in
`Neuna/Representations/Tangle/ToCode.lean`.
-/

@[expose] public section

namespace Tests.TangleToCode

open Neuna
open Neuna.Clean
open Neuna.Representations

/-- The code of the high Polyak drawing. -/
abbrev r3aHighCode :=
  toCode Examples.Tangles.R3aHigh.diagram Examples.Tangles.R3aHigh.overChoice

/-- The code of the low Polyak drawing. -/
abbrev r3aLowCode :=
  toCode Examples.Tangles.R3aLow.diagram Examples.Tangles.R3aLow.overChoice

#guard printTangleCode r3aHighCode = "[[a'O1+O2-d'],[bU1+O3+e],[c'U2-U3+f']]"

#guard printTangleCode r3aLowCode = "[[a'O3-O2+d'],[bO1+U2+e],[c'U1+U3-f']]"

-- The printed code of an example parses again, so the two directions meet.
#guard (parseTangleCode (printTangleCode r3aHighCode)).isOk
#guard (parseTangleCode (printTangleCode r3aLowCode)).isOk

-- The other curl: kink between ports 1 and 2, positive where `Curl` is negative.
#guard printTangleCode
  (toCode Examples.Tangles.CurlB.diagram Examples.Tangles.CurlB.overChoice) = "[[aU1+O1+b]]"

/-! ### One code, two walks

`toCode` walks a `Tangle` and `TangleTrace.toGaussCode` walks a trace. On a tangle nothing is
smoothed, so the root trace *is* the tangle and the two must print the same string. They are
separate walks over the same data, so this is a check on both. -/

/-- The two walks agree on a tangle. -/
def agrees {n m : ℕ} (S : Tangle n m) (overChoice : Fin n → Bool) : Bool :=
  printTangleCode (toCode S overChoice) ==
    printTangleCode ((TangleTrace.root S).toGaussCode overChoice)

#guard agrees Examples.Tangles.Crossing.diagram Examples.Tangles.Crossing.overChoice
#guard agrees Examples.Tangles.Curl.diagram Examples.Tangles.Curl.overChoice
#guard agrees Examples.Tangles.CurlB.diagram Examples.Tangles.CurlB.overChoice
#guard agrees Examples.Tangles.R3aHigh.diagram Examples.Tangles.R3aHigh.overChoice
#guard agrees Examples.Tangles.R3aLow.diagram Examples.Tangles.R3aLow.overChoice

/-! ### Circle rotation

`kinkRotation` reads the direction of the circle a kink smooths to off the kink edge's
arrows alone: the strand travels from the end pointing away from the crossing to the end
pointing toward it, and ports are numbered clockwise.  Both curls have the lower kink port
pointing inward, so both give counterclockwise.
-/

#guard kinkRotation Examples.Tangles.Curl.diagram (0, 2) = some Circle.positive
#guard kinkRotation Examples.Tangles.CurlB.diagram (0, 1) = some Circle.positive

/-- A crossing-free handlebody: one arc across the disk, no crossings. -/
def arcEdge : TangleDart 0 1 → TangleDart 0 1
  | .inl v => v.1.elim0
  | .inr b => .inr (if b.val = 0 then 1 else 0)

/-- `Curl` with its crossing smoothed away: one arc and one free circle, whose recorded
direction is `kinkForward` of the original curl rather than a typed-in marker. -/
def smoothedCurl : Tangle 0 1 where
  edge := { toFun := arcEdge, invFun := arcEdge, left_inv := by decide, right_inv := by decide }
  edge_involutive := by change ∀ d, arcEdge (arcEdge d) = d; decide
  edge_no_fixed := by decide
  incoming := fun d => match d with
    | .inl v => v.1.elim0
    | .inr b => b.val = 0
  incoming_edge := by decide
  incoming_opposite := by decide
  circles := [{ label := none, sense := kinkSense Examples.Tangles.Curl.diagram (0, 2) }]

-- R1 at the level of codes: the smoothed curl is the arc it straightens to, plus a circle
-- whose marker came from the computation above.
-- The curl's kink closes at the smoothing that agrees with its arrows, so the circle is
-- directed counterclockwise instead of collided: the `+` above comes from a sense the arrows
-- support, not from a direction assumed in advance. The interpreter evaluates this, as with
-- the printing checks; the kernel-checked content is `kinkSense` together with
-- `TraceSmoothing.collisionPorts_card`.
#guard kinkSense Examples.Tangles.Curl.diagram (0, 2) == .directed true

#guard printTangleCode (toCode smoothedCurl (fun _ => true)) = "[[a'b'],[+]]"

-- A free circle with no sense supplied prints with no marker, which says that nothing was
-- recorded rather than guessing a direction.
#guard printTangleCode [.closed Circle.unoriented []] = "[[]]"

-- A circle whose arrows conflict writes `?`: it has no sense to write, and that is a
-- different statement from having none supplied.
#guard printTangleCode [.closed (Circle.collided []) []] = "[[?]]"

-- The two spellings are not interchangeable, and the parser keeps them apart.
#guard printTangleCode [.closed Circle.unoriented [], .closed (Circle.collided []) []]
  = "[[],[?]]"
#guard (match parseTangleCode "[[?]]" with
        | .ok [w] => w.circle.sense == Sense.collided []
        | _ => false)

-- A collided circle writes `?` and its count, so the count survives the round trip.
#guard printTangleCode [.closed (Circle.collided [.black, .white]) []] = "[[●○]]"
#guard Circle.spell (Circle.collided [.black, .white, .black, .white, .black, .white, .black])
  = "●○●○●○●"

end Tests.TangleToCode
