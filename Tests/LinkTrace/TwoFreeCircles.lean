/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.Trace.LinkComponents
public import Tests.FiniteFixtures
import all Tests.FiniteFixtures
import all Mathlib.Data.List.Defs
import all Mathlib.Data.List.Perm.Basic

/-! TwoFreeCircles trace checks. -/
public section
-- Well-founded recursion is irreducible by default; permit kernel reduction in checks.
attribute [local semireducible] Neuna.CombinatorialMaps.RotationMap.Search.close

namespace Tests.LinkTrace.TwoFreeCircles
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
  map := originalMap
  incoming := incoming
  consistent := orientation
  freeCircles := 2
  circles := fun i => match i.val with
    | 0 => { label := some "outer", sense := .directed true }
    | 1 => { label := some "inner", sense := .directed false }
    | _ => {}
def state0 : LinkTrace source :=
  ⟨fun v => match v.val with
    | _ => none⟩
theorem collisions_0 : state0.collisionCount = 0 := by decide
theorem strands_0 : state0.strandComponentCount = 2 := by decide
theorem graphs_0 : state0.graphComponentCount = 2 := by decide
theorem collision_multiset_0 : state0.collisionMultiset =
    (([0, 0] : List Nat) : Multiset Nat) := by decide

/-- A circle recorded as collided carries no sense, so a code writes no marker for it. -/
theorem collided_circle_writes_nothing :
    ({ sense := .collided 3 } : FreeCircleDecoration).sense.toOption = none := by decide

/-- A collided circle is not directed, so `IsDirected` is not what a bare print has to mean. -/
theorem collided_circle_not_directed :
    ¬ FreeCircleDecoration.IsDirected { sense := .collided 3 } := by decide

/-- An unoriented circle and a collided one print the same and mean different things. -/
theorem unoriented_and_collided_print_alike :
    ({ sense := .unoriented } : FreeCircleDecoration).sense.toOption
      = ({ sense := .collided 3 } : FreeCircleDecoration).sense.toOption := by decide

end Tests.LinkTrace.TwoFreeCircles
