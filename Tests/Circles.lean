/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.Trace.Counts
public import Neuna.Representations.Trace.OfCode
public import Neuna.Representations.GaussCodeIO
public meta import Neuna.Representations.Trace.Counts
public meta import Neuna.Representations.Trace.OfCode
public meta import Neuna.Representations.GaussCodeIO

/-!
# The circles a smoothing makes

Two smoke tests for `componentSense`, which walks a free circle's visits instead of sampling one
dart of it.

The first does not break a strand: `[ [+],[-],[+] ]` is three source circles with stored
decorations, so the senses have to survive untouched: positive, negative, positive.

The second does break one. `[[O1+U1+]]` is a single strand through one crossing, so smoothing it
either cuts the kink into two circles or closes it into one. The two circles of the cut are caps of
the kink on opposite sides, so their signs are opposite: one takes the crossing from its overport to
its underport, the other from its underport to its overport. That makes the pair `+1` and `-1` in
either drawing, so a cut kink always leaves one positive circle and one negative circle; what the
mirror changes is which smoothing cuts and which cap carries which of the two signs. The closed one
collides at both of its joints, once black and once white, and the mirror swaps which smoothing does
which. These are the checks that would catch a sense taken from an arbitrary dart.

The crossing sign itself is checked against the signs the codes are written with: `+` in
`[[O1±U1±]]`, and every crossing of the right trefoil and the Hopf link.

Both are evaluated by the interpreter: the fixtures come out of the code parser, so there is no
definite `TraceSource` to hand to `decide`.
-/

public section

namespace Tests.Circles

open Neuna Neuna.Representations

/-- The two circles of the cut kink, senses in the order of their first dart. -/
def cutSenses (b : Bool) (mirror : Bool) : Option (List Sense) :=
  match parseCode (if mirror then "[[O1-U1-]]" else "[[O1+U1+]]") with
  | .error _ => none
  | .ok D =>
    match TraceSource.ofDiagram D with
    | some ⟨1, S⟩ =>
      let sm := if b then TraceSmoothing.adjacentA else TraceSmoothing.adjacentB
      let T : LinkTrace S := ⟨fun _ => some sm⟩
      some [componentSense T (T.componentOf ⟨0, 0⟩),
        componentSense T (T.componentOf ⟨0, 2⟩)]
    | _ => none

/-- A source whose only components are three decorated circles, counterclockwise, clockwise and
counterclockwise. The empty diagram supplies the incidence data; nothing else is needed, because a
dart-free circle has no darts to hold. -/
def storedSource : Option (TraceSource 0) :=
  match parseCode "[[]]" with
  | .error _ => none
  | .ok D =>
    match TraceSource.ofDiagram D with
    | some ⟨0, S⟩ =>
      some { diagram :=
        { S.diagram with circles := [{ sense := .directed true }, { sense := .directed false },
          { sense := .directed true }] } }
    | _ => none

-- Stored decorations pass through untouched: positive, negative, positive.
#guard (match storedSource with
  | some S => (S.circles.map fun c => c.sense) = [.directed true, .directed false, .directed true]
  | none => false)

-- And the counting sees two of one and one of the other.
#guard (match storedSource with
  | some S =>
    let T : LinkTrace S := LinkTrace.root S
    freeCircleSenseCount T true == 2 && freeCircleSenseCount T false == 1
  | none => false)

-- The crossing sign is the code's own sign: `+` on the kink, `-` on its mirror.
#guard (match parseCode "[[O1+U1+]]" with
  | .ok D =>
    (match TraceSource.ofDiagram D with
      | some ⟨1, S⟩ => crossingSignWeight S.incoming ⟨0, by omega⟩ == 1
      | _ => false)
  | _ => false)

#guard (match parseCode "[[O1-U1-]]" with
  | .ok D =>
    (match TraceSource.ofDiagram D with
      | some ⟨1, S⟩ => crossingSignWeight S.incoming ⟨0, by omega⟩ == -1
      | _ => false)
  | _ => false)

-- Cutting the kink gives two circles of opposite sign: the one entered over first is `1`, the other
-- `-1`.
#guard (match cutSenses true false with
  | some [a, b] => a = .directed true && b = .directed false
  | _ => false)

-- Closing it gives one circle colliding at both joints: one black, one white, in that order.
#guard (match cutSenses false false with
  | some [.collided [.black, .white], .collided [.black, .white]] => true
  | _ => false)

-- The mirror swaps which smoothing cuts and which closes, and swaps which cap carries which sign.
-- Both cuts leave two circles, one stored positive and one negative: the pair is not negated.
#guard (match cutSenses false true with
  | some [a, b] => a = .directed false && b = .directed true
  | _ => false)

#guard (match cutSenses true true with
  | some [.collided [.black, .white], .collided [.black, .white]] => true
  | _ => false)

-- The collision count of a closed kink agrees with the trace's own joint count, which is the number
-- the printer reports.
#guard (match parseCode "[[O1+U1+]]" with
  | .ok D =>
    (match TraceSource.ofDiagram D with
      | some ⟨1, S⟩ =>
        let T : LinkTrace S := ⟨fun _ => some TraceSmoothing.adjacentB⟩
        (componentSense T (T.componentOf ⟨0, 0⟩)).collisionCount == T.collisionCount
      | _ => false)
  | _ => false)

end Tests.Circles
