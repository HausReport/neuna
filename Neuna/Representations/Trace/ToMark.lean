/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.CodeMark
public import Neuna.Representations.Trace.ToGauss

/-!
# The hole word of a strand

Both trace layers walk a strand joint by joint. This module turns that walk into the two records the
specification asks for:

* `strandHoleWord` -- the collisions the walk meets, in traversal order, as `●` and `○` letters;
* the marked code -- the same walk written as a code, so a collision appears where it happens.

A closed strand writes its word as the circle's marker, because a crossing-free circle has no
payload left to write into; an open strand writes the letters inline, between its boundary ends.
That is the difference between `[[ab],[●○]]` and `[[a●○b]]`.

## Why the word comes from the walk

The joints a strand touches are a set, and a set has no order. The order is the traversal's, so it
can only come from walking: `Trace/Link.lean` and `Trace/Tangle.lean` own the walk, and this module
reads it. Counting joints (`collisionCountOn`) and ordering them are different operations on the
same data.
-/

@[expose] public section

namespace Neuna.Representations

open Neuna.CombinatorialMaps

namespace LinkTrace

variable {n : ℕ} {S : TraceSource n}

/-- The token this trace writes at one visit.

An unsmoothed crossing writes its encounter, exactly as the tangle code writes it. A smoothed joint
that collides writes its colour, and a smoothed joint that does not collide writes nothing, because
the strand simply continues there. -/
def visitMark (T : LinkTrace S) (d : Dart n) : Option Mark :=
  match T.visitEncounter d with
  | some e => some (.encounter e)
  | none => (T.visitHole d).map Mark.hole

/-- The marked payload of one strand, in traversal order. -/
def markWord (T : LinkTrace S) (start : Dart n) : List Mark :=
  (T.strandDarts start).filterMap (T.visitMark)

/-- The marked words of a link trace, one per strand, plus its free circles.

A closed word's collisions are its marker, not its payload: a circle that still carried crossings
would not be a circle, so a closed payload holds no encounters and its whole content is the word.
That is why the marker says `●○` rather than the word being repeated inside the brackets. -/
def markWords (T : LinkTrace S) (visited : List (Dart n)) : List (Dart n) → MarkCode
  | [] => []
  | d :: ds =>
    if d ∈ visited then T.markWords visited ds
    else
      let orbit := T.strandDarts d
      .closed ⟨none, T.sense orbit⟩ []
        :: T.markWords (visited ++ orbit ++ orbit.map (T.localPairing)) ds

/-- The marked code of a partial link. -/
def toMarkCode (T : LinkTrace S) : MarkCode :=
  T.markWords [] (interiorDarts n)
    ++ (List.finRange S.freeCircles).map fun i =>
      .closed (⟨(S.circles.get i).label, (S.circles.get i).sense⟩) []

end LinkTrace

namespace TangleTrace

variable {n m : ℕ} {S : Tangle n m}

/-- The token this trace writes at one interior visit. -/
def visitMark (T : TangleTrace S) (overChoice : Fin n → Bool) (d : Dart n) : Option Mark :=
  match T.visitEncounter overChoice d with
  | some e => some (.encounter e)
  | none => (T.visitHole d).map Mark.hole

/-- The marked payload of one interior dart list, in traversal order. -/
def walkMarkWord (T : TangleTrace S) (overChoice : Fin n → Bool) (ds : List (Dart n)) :
    List Mark :=
  ds.filterMap (T.visitMark overChoice)

/--
The open marked words, one per boundary-connected strand. When exactly one endpoint originally
enters the disk, report from that end. When both enter or both leave, report from the lower
boundary index. This retains entering-first traversal where possible without duplicating or
omitting strands after incompatible smoothing. The existing walk and endpoint constructors
retain the physical collision colours, crossing data and endpoint primes.
-/
def markArcWords (T : TangleTrace S) (overChoice : Fin n → Bool) : List MarkWord :=
  (List.finRange (2 * m)).filterMap fun b =>
    match (T.walkFrom (fuel n m) (.inr b)).2 with
    | .inr b' =>
      if (if S.strandEntersDisk b == S.strandEntersDisk b' then
            decide (b.val < b'.val)
          else S.strandEntersDisk b) then
        some (.arc (startEnd S b) (finishEnd S b')
          (T.walkMarkWord overChoice (T.walkFrom (fuel n m) (.inr b)).1))
      else none
    | .inl _ => none

/-- The closed marked words of the strands that do not meet the boundary. -/
def markClosedWords (T : TangleTrace S) (overChoice : Fin n → Bool) (visited : List (Dart n)) :
    List (Dart n) → MarkCode
  | [] => []
  | d :: ds =>
    if d ∈ visited then T.markClosedWords overChoice visited ds
    else
      match T.strandDarts d with
      | none => T.markClosedWords overChoice visited ds
      | some orbit =>
        .closed ⟨none, T.sense d orbit⟩ []
          :: T.markClosedWords overChoice (visited ++ orbit ++ orbit.map (T.localPairing)) ds

/-- The marked code of a partial tangle: open words, then closed strands, then free circles. -/
def toMarkCode (T : TangleTrace S) (overChoice : Fin n → Bool) : MarkCode :=
  T.markArcWords overChoice
    ++ T.markClosedWords overChoice T.arcDarts (interiorDarts n)
    ++ (List.finRange S.freeCircles).map fun i =>
      .closed (⟨(S.circles.get i).label, (S.circles.get i).sense⟩) []

end TangleTrace

end Neuna.Representations
