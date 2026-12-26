/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.Trace.Link
public import Neuna.Representations.Trace.Tangle
public import Neuna.Representations.Trace.ToCode
public import Neuna.Representations.Tangle.ToCode
public import Neuna.Representations.Tangle.Sign

/-!
# Reading a Gauss or tangle code off a partial trace

`toGaussCode` walks the strands of a `LinkTrace` or `TangleTrace` and reports the crossings that are
**still crossings**. A visit at an unsmoothed crossing writes its encounter — over or under, the
crossing's label, and its sign — exactly as the source code writes it. A visit at a smoothed
crossing writes nothing: the strand simply continues, so the two words on either side of it join.
A strand with no crossings left is a closed word, and its marker is its sense: `+`, `-`, `?`, or
nothing.

That is the code of the *state*: descend the tree and the encounters disappear one crossing at a
time, while the words merge. At the root nothing has been smoothed, so the printed code is the
source code itself. At a leaf every crossing is gone and only the words and the circle markers are
left.

## Senses

A closed word carries its sense as a marker: `+` counterclockwise, `-` clockwise, `?` when the
strand's arrows conflict, and nothing when no sense was measured. The sense comes from
`sense`, shared with `Trace/ToCode.lean`: the arrow at the dart the walk reports the strand
from, plus the collisions inside it, which is the convention `senseOf` records. A strand with
a collision has no sense to report, so a colliding circle reads `?`; a Seifert circle, having none,
reads its sign.

## What this is not

This is not `toTraceCode` (`Trace/ToCode.lean`), which writes the smoothing as a port pair
(`1:n0n1`) and marks collisions. Both are codes of the same state; this one keeps the crossing
labels and the signs and drops the ports, which is what a Gauss or tangle code is. It also does not
mark black and white holes: a colliding smoothed crossing prints as nothing here, and the collision
count is a statistic rather than part of the code.

## Brackets

Printing goes through `printTangleCode`, so a code is always `[[…],[…]]`: the outer brackets are the
code and the inner ones its components. A knot is a link with one component and is written the same
way, so nothing distinguishes the two — `printCode` uses that same rule, which is why the code of a
node here and the code the catalog prints for the same diagram agree character for character.

## What is not claimed

The walk is not proved to visit every visit once, nor is the printed code proved to agree with
`Neuna.Representations.toCode` on a complete state. `Tests/FRED.lean` checks the agreement on
concrete nodes, including that a complete state's code has no encounters left.
-/

set_option linter.missingDocs true

@[expose] public section

namespace Neuna.Representations

open Neuna.CombinatorialMaps

/-- The over bit a source carries; absent means under, matching the default polarity. -/
def TraceSource.overBit (S : TraceSource n) (v : Fin n) : Bool :=
  match S.«over» with
  | some f => f v
  | none => false

/-- Travel direction through the passage using ports `p` and `p + 2`, from the source's arrows. -/
def TraceSource.travelDir (S : TraceSource n) (v : Fin n) (p : ZMod 4) : Int × Int :=
  if S.incoming (v, p) then (-(portPos p).1, -(portPos p).2) else portPos p

/-- The oriented crossing sign of a source, computed exactly as `signOf` does for a tangle. -/
def TraceSource.crossingSign (S : TraceSource n) (v : Fin n) : Bool :=
  let q : ZMod 4 := if S.overBit v then 0 else 1
  let a := S.travelDir v q
  let b := S.travelDir v (q + 1)
  0 < a.1 * b.2 - a.2 * b.1

namespace LinkTrace

variable {n : ℕ} {S : TraceSource n}

/-- The encounter this trace writes at one visit, or nothing when the crossing is smoothed. -/
def visitEncounter (T : LinkTrace S) (d : Dart n) : Option Encounter :=
  match T.choice d.1 with
  | none =>
    some (Encounter.ofOver ((d.2.val % 2 == 0) == S.overBit d.1) (d.1.val + 1)
      (S.crossingSign d.1))
  | some _ => none

/-- The encounters along one strand, in walk order. -/
def gaussWord (T : LinkTrace S) (start : Dart n) : List Encounter :=
  (T.strandDarts start).filterMap (T.visitEncounter)

/-- One closed word per strand, in the order the strands' first darts appear. -/
def gaussWords (T : LinkTrace S) (visited : List (Dart n)) : List (Dart n) → Code Encounter
  | [] => []
  | d :: ds =>
    if d ∈ visited then T.gaussWords visited ds
    else
      let orbit := T.strandDarts d
      .closed (CodeWord.closedCircle (T.sense d orbit) (T.gaussWord d)) (T.gaussWord d)
        :: T.gaussWords (visited ++ orbit ++ orbit.map (T.localPairing)) ds

/-- The code of a partial link: one closed word per strand, plus the free circles.

Words come out in strand-discovery order; `printTangleCode` sorts them when printing. -/
def toGaussCode (T : LinkTrace S) : Code Encounter :=
  T.gaussWords [] (interiorDarts n)
    ++ (List.finRange S.freeCircles).map fun i =>
      .closed (⟨(S.circles.get i).label, (S.circles.get i).sense⟩) []

end LinkTrace

namespace TangleTrace

variable {n m : ℕ} {S : Tangle n m}

/-- The encounter this trace writes at one interior visit, or nothing when it is smoothed. -/
def visitEncounter (T : TangleTrace S) (d : Dart n) : Option Encounter :=
  match T.choice d.1 with
  | none =>
    some (Encounter.ofOver ((d.2.val % 2 == 0) == S.over d.1) (d.1.val + 1) (signOf S d.1))
  | some _ => none

/-- The open words: the encounters along each strand between two boundary ends. -/
def gaussArcWords (T : TangleTrace S) : List (CodeWord Encounter) :=
  (List.finRange (2 * m)).filterMap fun b =>
    match (T.walkFrom (fuel n m) (.inr b)).2 with
    | .inr b' =>
      if b.val < b'.val then
        some (.arc (startEnd S b) (finishEnd S b')
          (((T.walkFrom (fuel n m) (.inr b)).1.filterMap (T.visitEncounter))))
      else none
    | .inl _ => none

/-- The closed words of the strands that do not meet the boundary. -/
def gaussClosedWords (T : TangleTrace S) (visited : List (Dart n)) :
    List (Dart n) → List (CodeWord Encounter)
  | [] => []
  | d :: ds =>
    if d ∈ visited then T.gaussClosedWords visited ds
    else
      match T.strandDarts d with
      | none => T.gaussClosedWords visited ds
      | some orbit =>
        .closed (CodeWord.closedCircle (T.sense d orbit)
            (orbit.filterMap (T.visitEncounter))) (orbit.filterMap (T.visitEncounter))
          :: T.gaussClosedWords (visited ++ orbit ++ orbit.map (T.localPairing)) ds

/-- The code of a partial tangle: open words, then closed strands, then free circles.

Words come out in walk order; `printTangleCode` sorts them when printing. -/
def toGaussCode (T : TangleTrace S) : Code Encounter :=
  T.gaussArcWords
    ++ T.gaussClosedWords (T.arcDarts) (interiorDarts n)
    ++ (List.finRange S.freeCircles).map fun i =>
      .closed (⟨(S.circles.get i).label, (S.circles.get i).sense⟩) []

end TangleTrace

end Neuna.Representations
