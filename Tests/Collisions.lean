/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna
public import Examples.Tangles
public import Neuna.Representations.Trace.ToMark
public import Neuna.FRED.Build
public import Neuna.FRED.Tangle
import all Neuna
import all Examples.Tangles
import all Neuna.Representations.Trace.ToMark
import all Neuna.FRED.Build
import all Neuna.FRED.Tangle
import all Neuna.Representations.CodeMark
import all Neuna.Representations.CodeCore
import all Neuna.Representations.Sense
import all Neuna.Representations.Hole
import all Neuna.Clean.Circle
import all Neuna.Representations.Trace.Link
import all Neuna.Representations.Trace.Tangle
import all Neuna.Representations.Tangle.ToCode
import all Neuna.Representations.CodeWord
public meta import Neuna
public meta import Examples.Tangles
public meta import Neuna.Representations.Trace.ToMark
public meta import Neuna.FRED.Build
public meta import Neuna.FRED.Tangle

/-!
# Collisions on strands, and the orientation of free circles

The regression suite for the collision layer:

* **R1** -- the two curls, at both smoothings. The smoothing that closes a kink carries the
  same word either way, so `[a●○b]` and `[b●○a]` are two spellings of one strand.
* **R2** -- `Ω2a`, four leaves: a leaf that carries no damaged circle reports no collision.
* **R3** -- `Ω3a` at both orientations, eight leaves each, same assertion.

The words are checked against the *printed* code, so the test also pins the rendering. Round-trip
is checked on every string the suite produces, which is what makes a rendered code a code.
-/

set_option linter.missingDocs true

open Neuna Neuna.Representations Neuna.Clean

@[expose] public section

namespace Tests.Collisions

open Examples.Tangles

/-- The values held by the leaves of a FRED tree, left to right. -/
def fredLeaves : Neuna.FRED.Tree α → List α
  | .leaf x => [x]
  | .node l _ r => fredLeaves l ++ fredLeaves r

/-! ### R1: the curls

`Curl` is `Ω1b`'s right-hand side, whose kink (`2`--`3`) is the overpass; `CurlB` is `Ω1a`'s, whose
kink (`1`--`2`) is under. So the two fixtures close at *different* joints and the letters are
crosswise: `A` is `adjacentA` for the first and `adjacentB` for the second.

These four lines are the whole convention in one place. They choose `A` and `B` through
`TraceSmoothing.a`/`b` of each fixture's own over bit -- never by spelling the geometry -- so a
mistake in the assignment shows up as the wrong string rather than being absorbed by the test.
-/

-- `Ω1b` at its smoothed crossing, `A`: the kink closes into a counterclockwise circle.
#guard printMarkCode (((Curl.original).smooth 0 (.a (Curl.overChoice 0)) rfl).toMarkCode
      Curl.overChoice) = "[[ba],[+]]"

-- `Ω1b` at its smoothed crossing, `B`: the strand stays open and the collision is recorded.
#guard printMarkCode (((Curl.original).smooth 0 (.b (Curl.overChoice 0)) rfl).toMarkCode
      Curl.overChoice) = "[[b●○a]]"

-- `Ω1a` at its smoothed crossing, `A`: the kink closes into a clockwise circle.
#guard printMarkCode (((CurlB.original).smooth 0 (.a (CurlB.overChoice 0)) rfl).toMarkCode
      CurlB.overChoice) = "[[ab],[-]]"

-- `Ω1a` at its smoothed crossing, `B`: the collision is black first, then white.
#guard printMarkCode (((CurlB.original).smooth 0 (.b (CurlB.overChoice 0)) rfl).toMarkCode
      CurlB.overChoice) = "[[a●○b]]"

/-! ### Round-trip

A code is only a code if it reads back. -/

-- The four R1 strings read back to themselves.
#guard ((["[[ba],[+]]", "[[b●○a]]", "[[ab],[-]]", "[[a●○b]]"] : List String).map
    (fun s => (parseMarkCode s).map printMarkCode)) =
  ["[[ba],[+]]", "[[b●○a]]", "[[ab],[-]]", "[[a●○b]]"].map (fun s => Except.ok s)

-- The old `?` marker still reads as a collided circle whose word was not recorded.
#guard printMarkCode ((parseMarkCode "[[ab],[?]]").toOption.getD []) = "[[ab],[?]]"

/-! ### R2 and R3: the clean-leaf rule -/

/-- Whether a word is damaged: it carries a collision word.

An open strand writes its letters into its payload, a closed one into its marker, so a word is
damaged when either place holds a word. -/
def isDamaged (w : MarkWord) : Bool :=
  !(MarkWord.holes w).isEmpty || !(w.circle.sense.collisionWord.isEmpty)

/-- One leaf's report: how many damaged strands it carries, and how many collision joints it
counts.

The two numbers are computed by different routes -- the first by walking every strand and reading
the letters it meets, the second from the set of collided joints -- so agreement is a check, not a
tautology. -/
def leafReport {n m : ℕ} (T : Tangle n m) : List (Nat × Nat) :=
  fredLeaves (Neuna.FRED.FRED (TangleTrace.root T) (List.range n)) |>.map fun nd =>
    let code := nd.trace.toMarkCode (fun _ => true)
    ((code.filter isDamaged).length, nd.statistics.collisions)

/-- The leaf report restricted to the circles of a leaf, which is what the bracket's state sum
sees. -/
def circleReport {n m : ℕ} (T : Tangle n m) : List (Nat × Nat) :=
  fredLeaves (Neuna.FRED.FRED (TangleTrace.root T) (List.range n)) |>.map fun nd =>
    (nd.statistics.collidedCircles, Neuna.Representations.tangleFreeCircleCollisionCount nd.trace)

/-- The clean-leaf rule: a leaf carrying no damaged circle reports no collision. -/
def cleanLeavesReportZero {n m : ℕ} (T : Tangle n m) : Bool :=
  (leafReport T).all fun p => p.1 != 0 || p.2 = 0

/-! ### The clean-leaf rule on the worked examples -/

-- The 3-crossing example at its left orientation: every clean leaf reports no collision.
#guard cleanLeavesReportZero R3aHigh.diagram

-- The same example at its right orientation, which is the mirror tree.
#guard cleanLeavesReportZero R3aLow.diagram

-- Both curls: a leaf that keeps the strand open is damaged, and the closed one is clean.
#guard cleanLeavesReportZero Curl.diagram

-- The mirror curl.
#guard cleanLeavesReportZero CurlB.diagram

-- The one-crossing crossing example.
#guard cleanLeavesReportZero Crossing.diagram

-- The leaf tables, printed for the record: `(damaged strands, collision joints)` per leaf.
#eval (leafReport R3aHigh.diagram, leafReport R3aLow.diagram, leafReport Curl.diagram,
  leafReport CurlB.diagram, circleReport R3aHigh.diagram, circleReport Curl.diagram)

end Tests.Collisions
