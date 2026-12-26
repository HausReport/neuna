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

/-! Empty trace checks. -/
public section
-- Well-founded recursion is irreducible by default; permit kernel reduction in checks.
attribute [local semireducible] Neuna.CombinatorialMaps.RotationMap.Search.close

namespace Tests.LinkTrace.Empty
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
      circles := Neuna.Clean.Circle.ofCount 0 }
def state0 : LinkTrace source :=
  ⟨fun v => match v.val with
    | _ => none⟩
theorem collisions_0 : state0.collisionCount = 0 := by decide
theorem strands_0 : state0.strandComponentCount = 0 := by decide
theorem graphs_0 : state0.graphComponentCount = 0 := by decide
theorem collision_multiset_0 : state0.collisionMultiset =
    (([] : List Nat) : Multiset Nat) := by decide

end Tests.LinkTrace.Empty
