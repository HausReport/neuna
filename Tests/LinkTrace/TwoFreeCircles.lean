/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.Trace.LinkComponents
public import Neuna.Representations.Trace.Counts
public import Neuna.Representations.Trace.ToGauss
public import Tests.FiniteFixtures
public meta import Neuna.Representations.Trace.Counts
public meta import Neuna.Representations.Trace.ToGauss
import all Tests.FiniteFixtures
import all Mathlib.Data.List.Defs
import all Mathlib.Data.List.Perm.Basic

/-! TwoFreeCircles trace checks. -/
public section
-- Well-founded recursion is irreducible by default; permit kernel reduction in checks.
attribute [local semireducible] Neuna.CombinatorialMaps.RotationMap.Search.close

namespace Tests.LinkTrace.TwoFreeCircles
open Neuna
open Neuna.Clean
open Neuna.CombinatorialMaps Neuna.Representations

def edge (d : Dart 0) : Dart 0 :=
  match d.1.val, d.2.val with
  | _, _ => d
def originalMap : Map4 0 where
  edge := { toFun := edge, invFun := edge, left_inv := by decide, right_inv := by decide }
  edge_involutive := by change forall d, edge (edge d) = d; decide
  edge_no_fixed := by decide
def incoming (d : Dart 0) : Bool :=
  match d.1.val, d.2.val with
  | _, _ => false
theorem orientation : IsOrientation originalMap incoming := by unfold IsOrientation; decide
def source : TraceSource 0 where
  diagram :=
    { toMap4 := originalMap
      incoming := incoming
      consistent := orientation
      circles := [{ label := some "outer", sense := .directed true },
        { label := some "inner", sense := .directed false }] }
/-- A source with three free circles: one counterclockwise, one whose arrows conflict, and one with
no sense at all. The three orientation counts have to see one each, and the unoriented circle is in
none of them. -/
def mixedSource : TraceSource 0 where
  diagram :=
    { toMap4 := originalMap
      incoming := incoming
      consistent := orientation
      circles := [{ label := some "ccw", sense := .directed true },
        { label := some "conflict", sense := .collided [.black, .white] },
        { label := some "bare", sense := .unoriented }] }

def state0 : LinkTrace source :=
  ⟨fun v => match v.val with
    | _ => none⟩
theorem collisions_0 : state0.collisionCount = 0 := by decide

-- The outer circle is counterclockwise and the inner one clockwise, so exactly one is positive.
#guard freeCircleSenseCount (LinkTrace.root source) true = 1

-- The code says the same: one `[+]` word and one `[-]` word among the free circles.
#guard ((LinkTrace.root source).toGaussCode).countP
  (fun w => w.circle.sense == Sense.directed true) = 1
#guard ((LinkTrace.root source).toGaussCode).countP
  (fun w => w.circle.sense == Sense.directed false) = 1

-- The same two circles the other way round, and every circle is directed, so the two counts cover
-- both of them.
#guard freeCircleSenseCount (LinkTrace.root source) false = 1
#guard freeCircleSenseCount (LinkTrace.root source) true
    + freeCircleSenseCount (LinkTrace.root source) false = source.freeCircles

-- Three circles, three different senses: one of each, and the unoriented one in none of them.
#guard freeCircleSenseCount (LinkTrace.root mixedSource) true = 1
#guard freeCircleSenseCount (LinkTrace.root mixedSource) false = 0
#guard freeCircleCollisionCount (LinkTrace.root mixedSource) = 1

-- The code agrees: `[+]`, `[?]`, and a bare `[]` for the circle with no sense.
#guard ((LinkTrace.root mixedSource).toGaussCode).countP
  (fun w => w.circle.sense == Sense.directed true) = 1
#guard ((LinkTrace.root mixedSource).toGaussCode).countP
  (fun w => 0 < w.circle.sense.collisionCount) = 1
#guard ((LinkTrace.root mixedSource).toGaussCode).countP
  (fun w => w.circle.sense == Sense.unoriented) = 1
theorem strands_0 : state0.strandComponentCount = 2 := by decide
theorem graphs_0 : state0.graphComponentCount = 2 := by decide
theorem collision_multiset_0 : state0.collisionMultiset =
    (([0, 0] : List Nat) : Multiset Nat) := by decide

/-- A source is its diagram wrapped, so reading it back and re-wrapping it changes nothing — the two
decorated circles above survive with their senses intact, where a rebuilt record would have dropped
them to `unoriented`. -/
theorem source_round_trip :
    TraceSource.ofOrientedDiagram source.toOrientedDiagram = source :=
  TraceSource.ofOrientedDiagram_toOrientedDiagram source

/-- The same claim read off the diagram rather than the source: the senses are the diagram's, so the
source's circle list and the diagram's are one list. -/
theorem senses_survive_the_wrapper :
    (source.toOrientedDiagram.circles.map fun c => c.sense)
      = [Sense.directed true, Sense.directed false] := by decide

/-- A circle recorded as collided carries no sense, so a code writes no marker for it. -/
theorem collided_circle_writes_nothing :
    ({ sense := .collided [.black] } : FreeCircleDecoration).sense.toOption
      = none := by decide

/-- A collided circle is not directed, so `IsDirected` is not what a bare print has to mean. -/
theorem collided_circle_not_directed :
    ¬ FreeCircleDecoration.IsDirected { sense := .collided [.black] } := by
  decide

/-- An unoriented circle and a collided one print the same and mean different things. -/
theorem unoriented_and_collided_print_alike :
    ({ sense := .unoriented } : FreeCircleDecoration).sense.toOption
      = ({ sense := .collided [.black] } : FreeCircleDecoration).sense.toOption := by
  decide

end Tests.LinkTrace.TwoFreeCircles
