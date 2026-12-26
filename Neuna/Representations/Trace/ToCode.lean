/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.PortBridge
public import Neuna.Representations.Trace.CodeIO
public import Neuna.Representations.Trace.Counts
public import Neuna.Representations.Trace.Link
public import Neuna.Representations.Trace.Tangle
public import Neuna.Representations.Tangle.ToCode

/-!
# Reading a trace code off a partial trace

`toTraceCode` walks the strands of a `LinkTrace` or `TangleTrace` and reports them as a trace code,
the direction opposite to `parseTraceCode`. A strand alternates between a joint at a crossing and
an original edge, so the walk is: record the joint the trace makes at this dart, cross the edge
from the paired port, repeat.

This is the joint code, not the encounter code. An encounter code says which strand passes over
which at each visit and needs the source's over bits; a trace code says which ports the smoothing
joins and whether that joint collides, which is what a *state* has. At an unsmoothed crossing the
trace passes straight through, so the pair printed there is an opposite pair: a passage, which
`Joint.adjacent` reports as `false`. That is not a defect of the printer, it is what the state is.

## Canonical form

Two choices are arbitrary and both are pinned here so that printing is deterministic. A closed
strand has no distinguished starting dart, so its word is rotated to the least rendering
(`canonicalRotation`). Words are then sorted by rendered form (`canonicalOrder`, from `CodeIO`), so
the whole code depends only on the state. An open strand needs no rotation: it is reported from its
lower boundary endpoint, as `Neuna.Representations.openWords` does.

## Parseable exactly when complete

A partial state still has unsmoothed crossings, and at one of those the trace passes straight
through, so its code carries an opposite pair. `parseTraceCode` rejects opposite pairs, because a
*joint* is adjacent by definition, so a printed partial state does not read back: the two directions
are inverse only on complete states. The printer still prints those pairs, since they are what the
state is; a consumer that wants joints only should filter by `Joint.adjacent`.

## What is not claimed

Nothing here proves that the walk visits every dart once, that the number of words is the strand
count, or that parsing the printed code returns the same code. Those are the natural obligations
and they are checked on concrete states in `Tests/FRED.lean`; the general statements are open.
-/

set_option linter.missingDocs true

@[expose] public section

namespace Neuna.Representations

open Neuna.Clean

open Neuna.CombinatorialMaps

/-- The joint a trace makes at one dart, from the two ports it joins there.

Ports are stored in printing order by `Joint.ofPorts`, so the walk's direction does not leak into
the spelling. -/
def jointOf (label : ℕ) (a b : ZMod 4) (collision : Bool) : Joint :=
  Joint.ofPorts label (PortName.ofZMod4 a) (PortName.ofZMod4 b) collision

/-- Every rotation of a joint list. -/
def wordRotations (js : List Joint) : List (List Joint) :=
  (List.range js.length).map fun k => js.drop k ++ js.take k

/-- The rotation of a closed word that renders least, so the word does not depend on where the
walk entered the strand. -/
def canonicalRotation (js : List Joint) : List Joint :=
  (wordRotations js).foldl
    (fun best cand =>
      if stringLt (TraceWord.render (.closed Circle.unoriented cand))
          (TraceWord.render (.closed Circle.unoriented best)) then cand else best)
    js

namespace LinkTrace

variable {n : ℕ} {S : TraceSource n}

/-- The joint this trace makes at one dart: the paired port, and whether the two arrows agree. -/
def jointAt (T : LinkTrace S) (d : Dart n) : Joint :=
  jointOf (d.1.val + 1) d.2 (T.localPairing d).2 (decide (d ∈ T.collisionDarts))

/-- One step along a strand: cross the joint, then the original edge. -/
def stepDart (T : LinkTrace S) (d : Dart n) : Dart n := S.map.edge (T.localPairing d)

/-- The darts of the strand through `start`, beginning at `start`, up to `fuel` steps.

The walk stops when it reaches either dart of the starting joint, because a joint, not a dart, is
what a strand visits: the pairing sends a dart to its partner, so the two are one visit. -/
def orbitFrom (T : LinkTrace S) (start : Dart n) : ℕ → Dart n → List (Dart n)
  | 0, _ => []
  | fuel + 1, d =>
    let next := T.stepDart d
    if next = start ∨ next = T.localPairing start then [d]
    else d :: T.orbitFrom start fuel next

/-- The whole strand through `start`: a strand uses at most `2 * n` darts. -/
def strandDarts (T : LinkTrace S) (start : Dart n) : List (Dart n) :=
  T.orbitFrom start (4 * n) start

/-- The sense of the closed strand whose visit darts are `orbit`: the sense of the circle they
make, walked from one of its arrivals. This is the function the free-circle counts use too, so a
circle is classified one way everywhere. -/
def sense (T : LinkTrace S) (orbit : List (Dart n)) : Sense :=
  componentSense T (orbit ++ orbit.map (T.localPairing)).toFinset

/-- One closed word per strand, in the order the strands' first darts appear.

Both darts of every visited joint are marked, so a strand is reported once rather than once per
direction: a joint is one visit, and its two darts lie in the two halves of the walk. -/
def strandWords (T : LinkTrace S) (visited : List (Dart n)) : List (Dart n) → List TraceWord
  | [] => []
  | d :: ds =>
    if d ∈ visited then T.strandWords visited ds
    else
      let orbit := T.strandDarts d
      .closed (CodeWord.closedCircle (T.sense orbit) (orbit.map (T.jointAt)))
          (canonicalRotation (orbit.map (T.jointAt)))
        :: T.strandWords (visited ++ orbit ++ orbit.map (T.localPairing)) ds

/-- The trace code of a partial link: one closed word per strand, plus the free circles. -/
def toTraceCode (T : LinkTrace S) : TraceCode :=
  canonicalOrder (T.strandWords [] (interiorDarts n)
    ++ (List.finRange S.freeCircles).map fun i =>
      .closed (⟨(S.circles.get i).label, (S.circles.get i).sense⟩) [])

end LinkTrace

namespace TangleTrace

variable {n m : ℕ} {S : Tangle n m}

/-- The joint this trace makes at one interior dart. -/
def jointAt (T : TangleTrace S) (d : Dart n) : Joint :=
  jointOf (d.1.val + 1) d.2 (T.localPairing d).2 (decide (d ∈ T.collisionDarts))

/-- Walk a strand from a dart, taking the edge and then the joint, and stop at the boundary. -/
def walkFrom (T : TangleTrace S) : ℕ → TangleDart n m → List (Dart n) × TangleDart n m
  | 0, d => ([], d)
  | fuel + 1, d =>
    match S.edge d with
    | .inr b => ([], .inr b)
    | .inl e =>
      let r := T.walkFrom fuel (.inl (T.localPairing e))
      (e :: r.1, r.2)

/-- Fuel enough for any strand: every interior dart once, plus the boundary walk. -/
def fuel (n m : ℕ) : ℕ := 4 * n + 2 * m + 1

/-- The open words, one per strand between two boundary ends, each reported from its lower end. -/
def arcWords (T : TangleTrace S) : List TraceWord :=
  (List.finRange (2 * m)).filterMap fun b =>
    match (T.walkFrom (fuel n m) (.inr b)).2 with
    | .inr b' =>
      if b.val < b'.val then
        some (.arc (startEnd S b) (finishEnd S b')
          ((T.walkFrom (fuel n m) (.inr b)).1.map (T.jointAt)))
      else none
    | .inl _ => none

/-- One step along a closed strand inside the disk: cross the joint, then the edge. -/
def stepDart (T : TangleTrace S) (d : Dart n) : TangleDart n m :=
  S.edge (.inl (T.localPairing d))

/-- The darts of the closed strand through `start`, or `none` when the walk reaches the boundary,
in which case the strand through `start` is an arc and not a circle at all. -/
def orbitFrom (T : TangleTrace S) (start : Dart n) : ℕ → Dart n → Option (List (Dart n))
  | 0, _ => none
  | fuel + 1, d =>
    match T.stepDart d with
    | .inr _ => none
    | .inl next =>
      if next = start ∨ next = T.localPairing start then some [d]
      else (T.orbitFrom start fuel next).map fun ds => d :: ds

/-- The whole closed strand through `start`, if it is one. -/
def strandDarts (T : TangleTrace S) (start : Dart n) : Option (List (Dart n)) :=
  T.orbitFrom start (4 * n) start

/-- The sense a closed strand of a tangle carries: the word its walk meets, plus the arrow at the
dart the walk starts from. A collided strand keeps the word, in traversal order. -/
def sense (T : TangleTrace S) (_start : Dart n) (orbit : List (Dart n)) : Sense :=
  let sign := (orbit.map fun d =>
    crossingSignWeight (fun e => S.incoming (.inl e)) d.1).sum
  TraceCore.senseOfWalk (T.walkWord orbit) sign

/-- The closed words of the strands that do not meet the boundary. -/
def closedWords (T : TangleTrace S) (visited : List (Dart n)) : List (Dart n) → List TraceWord
  | [] => []
  | d :: ds =>
    if d ∈ visited then T.closedWords visited ds
    else
      match T.strandDarts d with
      | none => T.closedWords visited ds
      | some orbit =>
        .closed (CodeWord.closedCircle (T.sense d orbit) (orbit.map (T.jointAt)))
            (canonicalRotation (orbit.map (T.jointAt)))
          :: T.closedWords (visited ++ orbit ++ orbit.map (T.localPairing)) ds

/-- The interior darts the open words already used. -/
def arcDarts (T : TangleTrace S) : List (Dart n) :=
  (List.finRange (2 * m)).flatMap fun b =>
    match (T.walkFrom (fuel n m) (.inr b)).2 with
    | .inr b' => if b.val < b'.val then (T.walkFrom (fuel n m) (.inr b)).1 else []
    | .inl _ => []

/-- The trace code of a partial tangle: open words first, then the closed strands, then the free
circles. -/
def toTraceCode (T : TangleTrace S) : TraceCode :=
  canonicalOrder (T.arcWords
    ++ T.closedWords (T.arcDarts) (interiorDarts n)
    ++ (List.finRange S.freeCircles).map fun i =>
      .closed (⟨(S.circles.get i).label, (S.circles.get i).sense⟩) [])

end TangleTrace

end Neuna.Representations
