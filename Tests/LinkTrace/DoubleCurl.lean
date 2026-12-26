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

/-! DoubleCurl trace checks. -/
public section
-- Well-founded recursion is irreducible by default; permit kernel reduction in checks.
attribute [local semireducible] Neuna.CombinatorialMaps.RotationMap.Search.close

namespace Tests.LinkTrace.DoubleCurl
open Neuna.CombinatorialMaps Neuna.Representations

def edge (d : Dart 2) : Dart 2 :=
  match d.1.val, d.2.val with
  | 0, 0 => (0, 1)
  | 0, 1 => (0, 0)
  | 0, 2 => (1, 0)
  | 0, 3 => (1, 1)
  | 1, 0 => (0, 2)
  | 1, 1 => (0, 3)
  | 1, 2 => (1, 3)
  | 1, 3 => (1, 2)
  | _, _ => d
def originalMap : Map4 2 where
  edge := { toFun := edge, invFun := edge, left_inv := by decide, right_inv := by decide }
  edge_involutive := by change forall d, edge (edge d) = d; decide
  edge_no_fixed := by decide
def incoming (d : Dart 2) : Bool :=
  match d.1.val, d.2.val with
  | 0, 0 => true
  | 0, 1 => false
  | 0, 2 => false
  | 0, 3 => true
  | 1, 0 => true
  | 1, 1 => false
  | 1, 2 => false
  | 1, 3 => true
  | _, _ => false
theorem orientation : IsOrientation originalMap incoming := by unfold IsOrientation; decide
def source : TraceSource 2 where
  diagram :=
    { toMap4 := originalMap
      incoming := incoming
      consistent := orientation
      circles := Neuna.Clean.Circle.ofCount 0 }
def state0 : LinkTrace source :=
  ⟨fun v => match v.val with
    | 0 => none
    | 1 => none
    | _ => none⟩
theorem pair_0_0 : state0.localPairing (0, 0) = (0, 2) := by decide
theorem pair_0_1 : state0.localPairing (0, 1) = (0, 3) := by decide
theorem pair_0_2 : state0.localPairing (0, 2) = (0, 0) := by decide
theorem pair_0_3 : state0.localPairing (0, 3) = (0, 1) := by decide
theorem pair_0_4 : state0.localPairing (1, 0) = (1, 2) := by decide
theorem pair_0_5 : state0.localPairing (1, 1) = (1, 3) := by decide
theorem pair_0_6 : state0.localPairing (1, 2) = (1, 0) := by decide
theorem pair_0_7 : state0.localPairing (1, 3) = (1, 1) := by decide
theorem collisions_0 : state0.collisionCount = 0 := by decide
theorem strands_0 : state0.strandComponentCount = 1 := by decide
theorem graphs_0 : state0.graphComponentCount = 1 := by decide
theorem collision_multiset_0 : state0.collisionMultiset =
    (([0] : List Nat) : Multiset Nat) := by decide
def state1 : LinkTrace source :=
  ⟨fun v => match v.val with
    | 0 => none
    | 1 => some .adjacentA
    | _ => none⟩
theorem pair_1_0 : state1.localPairing (0, 0) = (0, 2) := by decide
theorem pair_1_1 : state1.localPairing (0, 1) = (0, 3) := by decide
theorem pair_1_2 : state1.localPairing (0, 2) = (0, 0) := by decide
theorem pair_1_3 : state1.localPairing (0, 3) = (0, 1) := by decide
theorem pair_1_4 : state1.localPairing (1, 0) = (1, 1) := by decide
theorem pair_1_5 : state1.localPairing (1, 1) = (1, 0) := by decide
theorem pair_1_6 : state1.localPairing (1, 2) = (1, 3) := by decide
theorem pair_1_7 : state1.localPairing (1, 3) = (1, 2) := by decide
theorem collisions_1 : state1.collisionCount = 0 := by decide
theorem strands_1 : state1.strandComponentCount = 2 := by decide
theorem graphs_1 : state1.graphComponentCount = 2 := by decide
theorem collision_multiset_1 : state1.collisionMultiset =
    (([0, 0] : List Nat) : Multiset Nat) := by decide
def state2 : LinkTrace source :=
  ⟨fun v => match v.val with
    | 0 => none
    | 1 => some .adjacentB
    | _ => none⟩
theorem pair_2_0 : state2.localPairing (0, 0) = (0, 2) := by decide
theorem pair_2_1 : state2.localPairing (0, 1) = (0, 3) := by decide
theorem pair_2_2 : state2.localPairing (0, 2) = (0, 0) := by decide
theorem pair_2_3 : state2.localPairing (0, 3) = (0, 1) := by decide
theorem pair_2_4 : state2.localPairing (1, 0) = (1, 3) := by decide
theorem pair_2_5 : state2.localPairing (1, 1) = (1, 2) := by decide
theorem pair_2_6 : state2.localPairing (1, 2) = (1, 1) := by decide
theorem pair_2_7 : state2.localPairing (1, 3) = (1, 0) := by decide
theorem collisions_2 : state2.collisionCount = 2 := by decide
theorem strands_2 : state2.strandComponentCount = 1 := by decide
theorem graphs_2 : state2.graphComponentCount = 1 := by decide
theorem collision_multiset_2 : state2.collisionMultiset =
    (([2] : List Nat) : Multiset Nat) := by decide
theorem joint_2_4 : ({(1, 0), (1, 3)} : Finset (Dart 2)) ∈ state2.collisionJoints := by decide
theorem joint_2_5 : ({(1, 1), (1, 2)} : Finset (Dart 2)) ∈ state2.collisionJoints := by decide
def state3 : LinkTrace source :=
  ⟨fun v => match v.val with
    | 0 => some .adjacentA
    | 1 => none
    | _ => none⟩
theorem pair_3_0 : state3.localPairing (0, 0) = (0, 1) := by decide
theorem pair_3_1 : state3.localPairing (0, 1) = (0, 0) := by decide
theorem pair_3_2 : state3.localPairing (0, 2) = (0, 3) := by decide
theorem pair_3_3 : state3.localPairing (0, 3) = (0, 2) := by decide
theorem pair_3_4 : state3.localPairing (1, 0) = (1, 2) := by decide
theorem pair_3_5 : state3.localPairing (1, 1) = (1, 3) := by decide
theorem pair_3_6 : state3.localPairing (1, 2) = (1, 0) := by decide
theorem pair_3_7 : state3.localPairing (1, 3) = (1, 1) := by decide
theorem collisions_3 : state3.collisionCount = 0 := by decide
theorem strands_3 : state3.strandComponentCount = 2 := by decide
theorem graphs_3 : state3.graphComponentCount = 2 := by decide
theorem collision_multiset_3 : state3.collisionMultiset =
    (([0, 0] : List Nat) : Multiset Nat) := by decide
def state4 : LinkTrace source :=
  ⟨fun v => match v.val with
    | 0 => some .adjacentA
    | 1 => some .adjacentA
    | _ => none⟩
theorem pair_4_0 : state4.localPairing (0, 0) = (0, 1) := by decide
theorem pair_4_1 : state4.localPairing (0, 1) = (0, 0) := by decide
theorem pair_4_2 : state4.localPairing (0, 2) = (0, 3) := by decide
theorem pair_4_3 : state4.localPairing (0, 3) = (0, 2) := by decide
theorem pair_4_4 : state4.localPairing (1, 0) = (1, 1) := by decide
theorem pair_4_5 : state4.localPairing (1, 1) = (1, 0) := by decide
theorem pair_4_6 : state4.localPairing (1, 2) = (1, 3) := by decide
theorem pair_4_7 : state4.localPairing (1, 3) = (1, 2) := by decide
theorem collisions_4 : state4.collisionCount = 0 := by decide
theorem strands_4 : state4.strandComponentCount = 3 := by decide
theorem graphs_4 : state4.graphComponentCount = 3 := by decide
theorem collision_multiset_4 : state4.collisionMultiset =
    (([0, 0, 0] : List Nat) : Multiset Nat) := by decide
def state5 : LinkTrace source :=
  ⟨fun v => match v.val with
    | 0 => some .adjacentA
    | 1 => some .adjacentB
    | _ => none⟩
theorem pair_5_0 : state5.localPairing (0, 0) = (0, 1) := by decide
theorem pair_5_1 : state5.localPairing (0, 1) = (0, 0) := by decide
theorem pair_5_2 : state5.localPairing (0, 2) = (0, 3) := by decide
theorem pair_5_3 : state5.localPairing (0, 3) = (0, 2) := by decide
theorem pair_5_4 : state5.localPairing (1, 0) = (1, 3) := by decide
theorem pair_5_5 : state5.localPairing (1, 1) = (1, 2) := by decide
theorem pair_5_6 : state5.localPairing (1, 2) = (1, 1) := by decide
theorem pair_5_7 : state5.localPairing (1, 3) = (1, 0) := by decide
theorem collisions_5 : state5.collisionCount = 2 := by decide
theorem strands_5 : state5.strandComponentCount = 2 := by decide
theorem graphs_5 : state5.graphComponentCount = 2 := by decide
theorem collision_multiset_5 : state5.collisionMultiset =
    (([0, 2] : List Nat) : Multiset Nat) := by decide
theorem joint_5_4 : ({(1, 0), (1, 3)} : Finset (Dart 2)) ∈ state5.collisionJoints := by decide
theorem joint_5_5 : ({(1, 1), (1, 2)} : Finset (Dart 2)) ∈ state5.collisionJoints := by decide
def state6 : LinkTrace source :=
  ⟨fun v => match v.val with
    | 0 => some .adjacentB
    | 1 => none
    | _ => none⟩
theorem pair_6_0 : state6.localPairing (0, 0) = (0, 3) := by decide
theorem pair_6_1 : state6.localPairing (0, 1) = (0, 2) := by decide
theorem pair_6_2 : state6.localPairing (0, 2) = (0, 1) := by decide
theorem pair_6_3 : state6.localPairing (0, 3) = (0, 0) := by decide
theorem pair_6_4 : state6.localPairing (1, 0) = (1, 2) := by decide
theorem pair_6_5 : state6.localPairing (1, 1) = (1, 3) := by decide
theorem pair_6_6 : state6.localPairing (1, 2) = (1, 0) := by decide
theorem pair_6_7 : state6.localPairing (1, 3) = (1, 1) := by decide
theorem collisions_6 : state6.collisionCount = 2 := by decide
theorem strands_6 : state6.strandComponentCount = 1 := by decide
theorem graphs_6 : state6.graphComponentCount = 1 := by decide
theorem collision_multiset_6 : state6.collisionMultiset =
    (([2] : List Nat) : Multiset Nat) := by decide
theorem joint_6_0 : ({(0, 0), (0, 3)} : Finset (Dart 2)) ∈ state6.collisionJoints := by decide
theorem joint_6_1 : ({(0, 1), (0, 2)} : Finset (Dart 2)) ∈ state6.collisionJoints := by decide
def state7 : LinkTrace source :=
  ⟨fun v => match v.val with
    | 0 => some .adjacentB
    | 1 => some .adjacentA
    | _ => none⟩
theorem pair_7_0 : state7.localPairing (0, 0) = (0, 3) := by decide
theorem pair_7_1 : state7.localPairing (0, 1) = (0, 2) := by decide
theorem pair_7_2 : state7.localPairing (0, 2) = (0, 1) := by decide
theorem pair_7_3 : state7.localPairing (0, 3) = (0, 0) := by decide
theorem pair_7_4 : state7.localPairing (1, 0) = (1, 1) := by decide
theorem pair_7_5 : state7.localPairing (1, 1) = (1, 0) := by decide
theorem pair_7_6 : state7.localPairing (1, 2) = (1, 3) := by decide
theorem pair_7_7 : state7.localPairing (1, 3) = (1, 2) := by decide
theorem collisions_7 : state7.collisionCount = 2 := by decide
theorem strands_7 : state7.strandComponentCount = 2 := by decide
theorem graphs_7 : state7.graphComponentCount = 2 := by decide
theorem collision_multiset_7 : state7.collisionMultiset =
    (([0, 2] : List Nat) : Multiset Nat) := by decide
theorem joint_7_0 : ({(0, 0), (0, 3)} : Finset (Dart 2)) ∈ state7.collisionJoints := by decide
theorem joint_7_1 : ({(0, 1), (0, 2)} : Finset (Dart 2)) ∈ state7.collisionJoints := by decide
def state8 : LinkTrace source :=
  ⟨fun v => match v.val with
    | 0 => some .adjacentB
    | 1 => some .adjacentB
    | _ => none⟩
theorem pair_8_0 : state8.localPairing (0, 0) = (0, 3) := by decide
theorem pair_8_1 : state8.localPairing (0, 1) = (0, 2) := by decide
theorem pair_8_2 : state8.localPairing (0, 2) = (0, 1) := by decide
theorem pair_8_3 : state8.localPairing (0, 3) = (0, 0) := by decide
theorem pair_8_4 : state8.localPairing (1, 0) = (1, 3) := by decide
theorem pair_8_5 : state8.localPairing (1, 1) = (1, 2) := by decide
theorem pair_8_6 : state8.localPairing (1, 2) = (1, 1) := by decide
theorem pair_8_7 : state8.localPairing (1, 3) = (1, 0) := by decide
theorem collisions_8 : state8.collisionCount = 4 := by decide
theorem strands_8 : state8.strandComponentCount = 1 := by decide
theorem graphs_8 : state8.graphComponentCount = 1 := by decide
theorem collision_multiset_8 : state8.collisionMultiset =
    (([4] : List Nat) : Multiset Nat) := by decide
theorem joint_8_0 : ({(0, 0), (0, 3)} : Finset (Dart 2)) ∈ state8.collisionJoints := by decide
theorem joint_8_1 : ({(0, 1), (0, 2)} : Finset (Dart 2)) ∈ state8.collisionJoints := by decide
theorem joint_8_4 : ({(1, 0), (1, 3)} : Finset (Dart 2)) ∈ state8.collisionJoints := by decide
theorem joint_8_5 : ({(1, 1), (1, 2)} : Finset (Dart 2)) ∈ state8.collisionJoints := by decide

end Tests.LinkTrace.DoubleCurl
