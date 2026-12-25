/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.TraceComponents
public import Tests.FiniteFixtures
import all Tests.FiniteFixtures
import all Mathlib.Data.List.Defs
import all Mathlib.Data.List.Perm.Basic

/-! Generated kernel checks of Python partial-trace observations. -/
public section
-- Well-founded recursion is irreducible by default; permit kernel reduction in checks.
attribute [local semireducible] Neuna.CombinatorialMaps.RotationMap.Search.close
namespace Tests.DecoratedTrace
open Neuna.CombinatorialMaps Neuna.Representations

namespace Trefoil
abbrev originalMap := Tests.FiniteFixtures.Trefoil.map
abbrev incoming := Tests.FiniteFixtures.Trefoil.incoming
theorem orientation : IsOrientation originalMap incoming := Tests.FiniteFixtures.Trefoil.orientation
def source : TraceSource 3 where
  map := originalMap
  incoming := incoming
  consistent := orientation
  freeCircles := 0
def state0 : DecoratedTrace source :=
  ⟨fun v => match v.val with
    | 0 => none
    | 1 => none
    | 2 => none
    | _ => none⟩
theorem pair_0_0 : state0.localPairing (0, 0) = (0, 2) := by decide
theorem pair_0_1 : state0.localPairing (0, 1) = (0, 3) := by decide
theorem pair_0_2 : state0.localPairing (0, 2) = (0, 0) := by decide
theorem pair_0_3 : state0.localPairing (0, 3) = (0, 1) := by decide
theorem pair_0_4 : state0.localPairing (1, 0) = (1, 2) := by decide
theorem pair_0_5 : state0.localPairing (1, 1) = (1, 3) := by decide
theorem pair_0_6 : state0.localPairing (1, 2) = (1, 0) := by decide
theorem pair_0_7 : state0.localPairing (1, 3) = (1, 1) := by decide
theorem pair_0_8 : state0.localPairing (2, 0) = (2, 2) := by decide
theorem pair_0_9 : state0.localPairing (2, 1) = (2, 3) := by decide
theorem pair_0_10 : state0.localPairing (2, 2) = (2, 0) := by decide
theorem pair_0_11 : state0.localPairing (2, 3) = (2, 1) := by decide
theorem collisions_0 : state0.collisionCount = 0 := by decide
theorem strands_0 : state0.strandComponentCount = 1 := by decide
theorem graphs_0 : state0.graphComponentCount = 1 := by decide
theorem collision_multiset_0 : state0.collisionMultiset =
    (([0] : List Nat) : Multiset Nat) := by decide
def state1 : DecoratedTrace source :=
  ⟨fun v => match v.val with
    | 0 => none
    | 1 => none
    | 2 => some .adjacentA
    | _ => none⟩
theorem pair_1_0 : state1.localPairing (0, 0) = (0, 2) := by decide
theorem pair_1_1 : state1.localPairing (0, 1) = (0, 3) := by decide
theorem pair_1_2 : state1.localPairing (0, 2) = (0, 0) := by decide
theorem pair_1_3 : state1.localPairing (0, 3) = (0, 1) := by decide
theorem pair_1_4 : state1.localPairing (1, 0) = (1, 2) := by decide
theorem pair_1_5 : state1.localPairing (1, 1) = (1, 3) := by decide
theorem pair_1_6 : state1.localPairing (1, 2) = (1, 0) := by decide
theorem pair_1_7 : state1.localPairing (1, 3) = (1, 1) := by decide
theorem pair_1_8 : state1.localPairing (2, 0) = (2, 1) := by decide
theorem pair_1_9 : state1.localPairing (2, 1) = (2, 0) := by decide
theorem pair_1_10 : state1.localPairing (2, 2) = (2, 3) := by decide
theorem pair_1_11 : state1.localPairing (2, 3) = (2, 2) := by decide
theorem collisions_1 : state1.collisionCount = 2 := by decide
theorem strands_1 : state1.strandComponentCount = 1 := by decide
theorem graphs_1 : state1.graphComponentCount = 1 := by decide
theorem collision_multiset_1 : state1.collisionMultiset =
    (([2] : List Nat) : Multiset Nat) := by decide
theorem joint_1_8 : ({(2, 0), (2, 1)} : Finset (Dart 3)) ∈ state1.collisionJoints := by decide
theorem joint_1_10 : ({(2, 2), (2, 3)} : Finset (Dart 3)) ∈ state1.collisionJoints := by decide
def state2 : DecoratedTrace source :=
  ⟨fun v => match v.val with
    | 0 => none
    | 1 => none
    | 2 => some .adjacentB
    | _ => none⟩
theorem pair_2_0 : state2.localPairing (0, 0) = (0, 2) := by decide
theorem pair_2_1 : state2.localPairing (0, 1) = (0, 3) := by decide
theorem pair_2_2 : state2.localPairing (0, 2) = (0, 0) := by decide
theorem pair_2_3 : state2.localPairing (0, 3) = (0, 1) := by decide
theorem pair_2_4 : state2.localPairing (1, 0) = (1, 2) := by decide
theorem pair_2_5 : state2.localPairing (1, 1) = (1, 3) := by decide
theorem pair_2_6 : state2.localPairing (1, 2) = (1, 0) := by decide
theorem pair_2_7 : state2.localPairing (1, 3) = (1, 1) := by decide
theorem pair_2_8 : state2.localPairing (2, 0) = (2, 3) := by decide
theorem pair_2_9 : state2.localPairing (2, 1) = (2, 2) := by decide
theorem pair_2_10 : state2.localPairing (2, 2) = (2, 1) := by decide
theorem pair_2_11 : state2.localPairing (2, 3) = (2, 0) := by decide
theorem collisions_2 : state2.collisionCount = 0 := by decide
theorem strands_2 : state2.strandComponentCount = 2 := by decide
theorem graphs_2 : state2.graphComponentCount = 1 := by decide
theorem collision_multiset_2 : state2.collisionMultiset =
    (([0, 0] : List Nat) : Multiset Nat) := by decide
def state3 : DecoratedTrace source :=
  ⟨fun v => match v.val with
    | 0 => none
    | 1 => some .adjacentA
    | 2 => none
    | _ => none⟩
theorem pair_3_0 : state3.localPairing (0, 0) = (0, 2) := by decide
theorem pair_3_1 : state3.localPairing (0, 1) = (0, 3) := by decide
theorem pair_3_2 : state3.localPairing (0, 2) = (0, 0) := by decide
theorem pair_3_3 : state3.localPairing (0, 3) = (0, 1) := by decide
theorem pair_3_4 : state3.localPairing (1, 0) = (1, 1) := by decide
theorem pair_3_5 : state3.localPairing (1, 1) = (1, 0) := by decide
theorem pair_3_6 : state3.localPairing (1, 2) = (1, 3) := by decide
theorem pair_3_7 : state3.localPairing (1, 3) = (1, 2) := by decide
theorem pair_3_8 : state3.localPairing (2, 0) = (2, 2) := by decide
theorem pair_3_9 : state3.localPairing (2, 1) = (2, 3) := by decide
theorem pair_3_10 : state3.localPairing (2, 2) = (2, 0) := by decide
theorem pair_3_11 : state3.localPairing (2, 3) = (2, 1) := by decide
theorem collisions_3 : state3.collisionCount = 2 := by decide
theorem strands_3 : state3.strandComponentCount = 1 := by decide
theorem graphs_3 : state3.graphComponentCount = 1 := by decide
theorem collision_multiset_3 : state3.collisionMultiset =
    (([2] : List Nat) : Multiset Nat) := by decide
theorem joint_3_4 : ({(1, 0), (1, 1)} : Finset (Dart 3)) ∈ state3.collisionJoints := by decide
theorem joint_3_6 : ({(1, 2), (1, 3)} : Finset (Dart 3)) ∈ state3.collisionJoints := by decide
def state4 : DecoratedTrace source :=
  ⟨fun v => match v.val with
    | 0 => none
    | 1 => some .adjacentA
    | 2 => some .adjacentA
    | _ => none⟩
theorem pair_4_0 : state4.localPairing (0, 0) = (0, 2) := by decide
theorem pair_4_1 : state4.localPairing (0, 1) = (0, 3) := by decide
theorem pair_4_2 : state4.localPairing (0, 2) = (0, 0) := by decide
theorem pair_4_3 : state4.localPairing (0, 3) = (0, 1) := by decide
theorem pair_4_4 : state4.localPairing (1, 0) = (1, 1) := by decide
theorem pair_4_5 : state4.localPairing (1, 1) = (1, 0) := by decide
theorem pair_4_6 : state4.localPairing (1, 2) = (1, 3) := by decide
theorem pair_4_7 : state4.localPairing (1, 3) = (1, 2) := by decide
theorem pair_4_8 : state4.localPairing (2, 0) = (2, 1) := by decide
theorem pair_4_9 : state4.localPairing (2, 1) = (2, 0) := by decide
theorem pair_4_10 : state4.localPairing (2, 2) = (2, 3) := by decide
theorem pair_4_11 : state4.localPairing (2, 3) = (2, 2) := by decide
theorem collisions_4 : state4.collisionCount = 4 := by decide
theorem strands_4 : state4.strandComponentCount = 2 := by decide
theorem graphs_4 : state4.graphComponentCount = 2 := by decide
theorem collision_multiset_4 : state4.collisionMultiset =
    (([2, 2] : List Nat) : Multiset Nat) := by decide
theorem joint_4_4 : ({(1, 0), (1, 1)} : Finset (Dart 3)) ∈ state4.collisionJoints := by decide
theorem joint_4_6 : ({(1, 2), (1, 3)} : Finset (Dart 3)) ∈ state4.collisionJoints := by decide
theorem joint_4_8 : ({(2, 0), (2, 1)} : Finset (Dart 3)) ∈ state4.collisionJoints := by decide
theorem joint_4_10 : ({(2, 2), (2, 3)} : Finset (Dart 3)) ∈ state4.collisionJoints := by decide
def state5 : DecoratedTrace source :=
  ⟨fun v => match v.val with
    | 0 => none
    | 1 => some .adjacentA
    | 2 => some .adjacentB
    | _ => none⟩
theorem pair_5_0 : state5.localPairing (0, 0) = (0, 2) := by decide
theorem pair_5_1 : state5.localPairing (0, 1) = (0, 3) := by decide
theorem pair_5_2 : state5.localPairing (0, 2) = (0, 0) := by decide
theorem pair_5_3 : state5.localPairing (0, 3) = (0, 1) := by decide
theorem pair_5_4 : state5.localPairing (1, 0) = (1, 1) := by decide
theorem pair_5_5 : state5.localPairing (1, 1) = (1, 0) := by decide
theorem pair_5_6 : state5.localPairing (1, 2) = (1, 3) := by decide
theorem pair_5_7 : state5.localPairing (1, 3) = (1, 2) := by decide
theorem pair_5_8 : state5.localPairing (2, 0) = (2, 3) := by decide
theorem pair_5_9 : state5.localPairing (2, 1) = (2, 2) := by decide
theorem pair_5_10 : state5.localPairing (2, 2) = (2, 1) := by decide
theorem pair_5_11 : state5.localPairing (2, 3) = (2, 0) := by decide
theorem collisions_5 : state5.collisionCount = 2 := by decide
theorem strands_5 : state5.strandComponentCount = 1 := by decide
theorem graphs_5 : state5.graphComponentCount = 1 := by decide
theorem collision_multiset_5 : state5.collisionMultiset =
    (([2] : List Nat) : Multiset Nat) := by decide
theorem joint_5_4 : ({(1, 0), (1, 1)} : Finset (Dart 3)) ∈ state5.collisionJoints := by decide
theorem joint_5_6 : ({(1, 2), (1, 3)} : Finset (Dart 3)) ∈ state5.collisionJoints := by decide
def state6 : DecoratedTrace source :=
  ⟨fun v => match v.val with
    | 0 => none
    | 1 => some .adjacentB
    | 2 => none
    | _ => none⟩
theorem pair_6_0 : state6.localPairing (0, 0) = (0, 2) := by decide
theorem pair_6_1 : state6.localPairing (0, 1) = (0, 3) := by decide
theorem pair_6_2 : state6.localPairing (0, 2) = (0, 0) := by decide
theorem pair_6_3 : state6.localPairing (0, 3) = (0, 1) := by decide
theorem pair_6_4 : state6.localPairing (1, 0) = (1, 3) := by decide
theorem pair_6_5 : state6.localPairing (1, 1) = (1, 2) := by decide
theorem pair_6_6 : state6.localPairing (1, 2) = (1, 1) := by decide
theorem pair_6_7 : state6.localPairing (1, 3) = (1, 0) := by decide
theorem pair_6_8 : state6.localPairing (2, 0) = (2, 2) := by decide
theorem pair_6_9 : state6.localPairing (2, 1) = (2, 3) := by decide
theorem pair_6_10 : state6.localPairing (2, 2) = (2, 0) := by decide
theorem pair_6_11 : state6.localPairing (2, 3) = (2, 1) := by decide
theorem collisions_6 : state6.collisionCount = 0 := by decide
theorem strands_6 : state6.strandComponentCount = 2 := by decide
theorem graphs_6 : state6.graphComponentCount = 1 := by decide
theorem collision_multiset_6 : state6.collisionMultiset =
    (([0, 0] : List Nat) : Multiset Nat) := by decide
def state7 : DecoratedTrace source :=
  ⟨fun v => match v.val with
    | 0 => none
    | 1 => some .adjacentB
    | 2 => some .adjacentA
    | _ => none⟩
theorem pair_7_0 : state7.localPairing (0, 0) = (0, 2) := by decide
theorem pair_7_1 : state7.localPairing (0, 1) = (0, 3) := by decide
theorem pair_7_2 : state7.localPairing (0, 2) = (0, 0) := by decide
theorem pair_7_3 : state7.localPairing (0, 3) = (0, 1) := by decide
theorem pair_7_4 : state7.localPairing (1, 0) = (1, 3) := by decide
theorem pair_7_5 : state7.localPairing (1, 1) = (1, 2) := by decide
theorem pair_7_6 : state7.localPairing (1, 2) = (1, 1) := by decide
theorem pair_7_7 : state7.localPairing (1, 3) = (1, 0) := by decide
theorem pair_7_8 : state7.localPairing (2, 0) = (2, 1) := by decide
theorem pair_7_9 : state7.localPairing (2, 1) = (2, 0) := by decide
theorem pair_7_10 : state7.localPairing (2, 2) = (2, 3) := by decide
theorem pair_7_11 : state7.localPairing (2, 3) = (2, 2) := by decide
theorem collisions_7 : state7.collisionCount = 2 := by decide
theorem strands_7 : state7.strandComponentCount = 1 := by decide
theorem graphs_7 : state7.graphComponentCount = 1 := by decide
theorem collision_multiset_7 : state7.collisionMultiset =
    (([2] : List Nat) : Multiset Nat) := by decide
theorem joint_7_8 : ({(2, 0), (2, 1)} : Finset (Dart 3)) ∈ state7.collisionJoints := by decide
theorem joint_7_10 : ({(2, 2), (2, 3)} : Finset (Dart 3)) ∈ state7.collisionJoints := by decide
def state8 : DecoratedTrace source :=
  ⟨fun v => match v.val with
    | 0 => none
    | 1 => some .adjacentB
    | 2 => some .adjacentB
    | _ => none⟩
theorem pair_8_0 : state8.localPairing (0, 0) = (0, 2) := by decide
theorem pair_8_1 : state8.localPairing (0, 1) = (0, 3) := by decide
theorem pair_8_2 : state8.localPairing (0, 2) = (0, 0) := by decide
theorem pair_8_3 : state8.localPairing (0, 3) = (0, 1) := by decide
theorem pair_8_4 : state8.localPairing (1, 0) = (1, 3) := by decide
theorem pair_8_5 : state8.localPairing (1, 1) = (1, 2) := by decide
theorem pair_8_6 : state8.localPairing (1, 2) = (1, 1) := by decide
theorem pair_8_7 : state8.localPairing (1, 3) = (1, 0) := by decide
theorem pair_8_8 : state8.localPairing (2, 0) = (2, 3) := by decide
theorem pair_8_9 : state8.localPairing (2, 1) = (2, 2) := by decide
theorem pair_8_10 : state8.localPairing (2, 2) = (2, 1) := by decide
theorem pair_8_11 : state8.localPairing (2, 3) = (2, 0) := by decide
theorem collisions_8 : state8.collisionCount = 0 := by decide
theorem strands_8 : state8.strandComponentCount = 1 := by decide
theorem graphs_8 : state8.graphComponentCount = 1 := by decide
theorem collision_multiset_8 : state8.collisionMultiset =
    (([0] : List Nat) : Multiset Nat) := by decide
def state9 : DecoratedTrace source :=
  ⟨fun v => match v.val with
    | 0 => some .adjacentA
    | 1 => none
    | 2 => none
    | _ => none⟩
theorem pair_9_0 : state9.localPairing (0, 0) = (0, 1) := by decide
theorem pair_9_1 : state9.localPairing (0, 1) = (0, 0) := by decide
theorem pair_9_2 : state9.localPairing (0, 2) = (0, 3) := by decide
theorem pair_9_3 : state9.localPairing (0, 3) = (0, 2) := by decide
theorem pair_9_4 : state9.localPairing (1, 0) = (1, 2) := by decide
theorem pair_9_5 : state9.localPairing (1, 1) = (1, 3) := by decide
theorem pair_9_6 : state9.localPairing (1, 2) = (1, 0) := by decide
theorem pair_9_7 : state9.localPairing (1, 3) = (1, 1) := by decide
theorem pair_9_8 : state9.localPairing (2, 0) = (2, 2) := by decide
theorem pair_9_9 : state9.localPairing (2, 1) = (2, 3) := by decide
theorem pair_9_10 : state9.localPairing (2, 2) = (2, 0) := by decide
theorem pair_9_11 : state9.localPairing (2, 3) = (2, 1) := by decide
theorem collisions_9 : state9.collisionCount = 2 := by decide
theorem strands_9 : state9.strandComponentCount = 1 := by decide
theorem graphs_9 : state9.graphComponentCount = 1 := by decide
theorem collision_multiset_9 : state9.collisionMultiset =
    (([2] : List Nat) : Multiset Nat) := by decide
theorem joint_9_0 : ({(0, 0), (0, 1)} : Finset (Dart 3)) ∈ state9.collisionJoints := by decide
theorem joint_9_2 : ({(0, 2), (0, 3)} : Finset (Dart 3)) ∈ state9.collisionJoints := by decide
def state10 : DecoratedTrace source :=
  ⟨fun v => match v.val with
    | 0 => some .adjacentA
    | 1 => none
    | 2 => some .adjacentA
    | _ => none⟩
theorem pair_10_0 : state10.localPairing (0, 0) = (0, 1) := by decide
theorem pair_10_1 : state10.localPairing (0, 1) = (0, 0) := by decide
theorem pair_10_2 : state10.localPairing (0, 2) = (0, 3) := by decide
theorem pair_10_3 : state10.localPairing (0, 3) = (0, 2) := by decide
theorem pair_10_4 : state10.localPairing (1, 0) = (1, 2) := by decide
theorem pair_10_5 : state10.localPairing (1, 1) = (1, 3) := by decide
theorem pair_10_6 : state10.localPairing (1, 2) = (1, 0) := by decide
theorem pair_10_7 : state10.localPairing (1, 3) = (1, 1) := by decide
theorem pair_10_8 : state10.localPairing (2, 0) = (2, 1) := by decide
theorem pair_10_9 : state10.localPairing (2, 1) = (2, 0) := by decide
theorem pair_10_10 : state10.localPairing (2, 2) = (2, 3) := by decide
theorem pair_10_11 : state10.localPairing (2, 3) = (2, 2) := by decide
theorem collisions_10 : state10.collisionCount = 4 := by decide
theorem strands_10 : state10.strandComponentCount = 2 := by decide
theorem graphs_10 : state10.graphComponentCount = 2 := by decide
theorem collision_multiset_10 : state10.collisionMultiset =
    (([2, 2] : List Nat) : Multiset Nat) := by decide
theorem joint_10_0 : ({(0, 0), (0, 1)} : Finset (Dart 3)) ∈ state10.collisionJoints := by decide
theorem joint_10_2 : ({(0, 2), (0, 3)} : Finset (Dart 3)) ∈ state10.collisionJoints := by decide
theorem joint_10_8 : ({(2, 0), (2, 1)} : Finset (Dart 3)) ∈ state10.collisionJoints := by decide
theorem joint_10_10 : ({(2, 2), (2, 3)} : Finset (Dart 3)) ∈ state10.collisionJoints := by decide
def state11 : DecoratedTrace source :=
  ⟨fun v => match v.val with
    | 0 => some .adjacentA
    | 1 => none
    | 2 => some .adjacentB
    | _ => none⟩
theorem pair_11_0 : state11.localPairing (0, 0) = (0, 1) := by decide
theorem pair_11_1 : state11.localPairing (0, 1) = (0, 0) := by decide
theorem pair_11_2 : state11.localPairing (0, 2) = (0, 3) := by decide
theorem pair_11_3 : state11.localPairing (0, 3) = (0, 2) := by decide
theorem pair_11_4 : state11.localPairing (1, 0) = (1, 2) := by decide
theorem pair_11_5 : state11.localPairing (1, 1) = (1, 3) := by decide
theorem pair_11_6 : state11.localPairing (1, 2) = (1, 0) := by decide
theorem pair_11_7 : state11.localPairing (1, 3) = (1, 1) := by decide
theorem pair_11_8 : state11.localPairing (2, 0) = (2, 3) := by decide
theorem pair_11_9 : state11.localPairing (2, 1) = (2, 2) := by decide
theorem pair_11_10 : state11.localPairing (2, 2) = (2, 1) := by decide
theorem pair_11_11 : state11.localPairing (2, 3) = (2, 0) := by decide
theorem collisions_11 : state11.collisionCount = 2 := by decide
theorem strands_11 : state11.strandComponentCount = 1 := by decide
theorem graphs_11 : state11.graphComponentCount = 1 := by decide
theorem collision_multiset_11 : state11.collisionMultiset =
    (([2] : List Nat) : Multiset Nat) := by decide
theorem joint_11_0 : ({(0, 0), (0, 1)} : Finset (Dart 3)) ∈ state11.collisionJoints := by decide
theorem joint_11_2 : ({(0, 2), (0, 3)} : Finset (Dart 3)) ∈ state11.collisionJoints := by decide
def state12 : DecoratedTrace source :=
  ⟨fun v => match v.val with
    | 0 => some .adjacentA
    | 1 => some .adjacentA
    | 2 => none
    | _ => none⟩
theorem pair_12_0 : state12.localPairing (0, 0) = (0, 1) := by decide
theorem pair_12_1 : state12.localPairing (0, 1) = (0, 0) := by decide
theorem pair_12_2 : state12.localPairing (0, 2) = (0, 3) := by decide
theorem pair_12_3 : state12.localPairing (0, 3) = (0, 2) := by decide
theorem pair_12_4 : state12.localPairing (1, 0) = (1, 1) := by decide
theorem pair_12_5 : state12.localPairing (1, 1) = (1, 0) := by decide
theorem pair_12_6 : state12.localPairing (1, 2) = (1, 3) := by decide
theorem pair_12_7 : state12.localPairing (1, 3) = (1, 2) := by decide
theorem pair_12_8 : state12.localPairing (2, 0) = (2, 2) := by decide
theorem pair_12_9 : state12.localPairing (2, 1) = (2, 3) := by decide
theorem pair_12_10 : state12.localPairing (2, 2) = (2, 0) := by decide
theorem pair_12_11 : state12.localPairing (2, 3) = (2, 1) := by decide
theorem collisions_12 : state12.collisionCount = 4 := by decide
theorem strands_12 : state12.strandComponentCount = 2 := by decide
theorem graphs_12 : state12.graphComponentCount = 2 := by decide
theorem collision_multiset_12 : state12.collisionMultiset =
    (([2, 2] : List Nat) : Multiset Nat) := by decide
theorem joint_12_0 : ({(0, 0), (0, 1)} : Finset (Dart 3)) ∈ state12.collisionJoints := by decide
theorem joint_12_2 : ({(0, 2), (0, 3)} : Finset (Dart 3)) ∈ state12.collisionJoints := by decide
theorem joint_12_4 : ({(1, 0), (1, 1)} : Finset (Dart 3)) ∈ state12.collisionJoints := by decide
theorem joint_12_6 : ({(1, 2), (1, 3)} : Finset (Dart 3)) ∈ state12.collisionJoints := by decide
def state13 : DecoratedTrace source :=
  ⟨fun v => match v.val with
    | 0 => some .adjacentA
    | 1 => some .adjacentA
    | 2 => some .adjacentA
    | _ => none⟩
theorem pair_13_0 : state13.localPairing (0, 0) = (0, 1) := by decide
theorem pair_13_1 : state13.localPairing (0, 1) = (0, 0) := by decide
theorem pair_13_2 : state13.localPairing (0, 2) = (0, 3) := by decide
theorem pair_13_3 : state13.localPairing (0, 3) = (0, 2) := by decide
theorem pair_13_4 : state13.localPairing (1, 0) = (1, 1) := by decide
theorem pair_13_5 : state13.localPairing (1, 1) = (1, 0) := by decide
theorem pair_13_6 : state13.localPairing (1, 2) = (1, 3) := by decide
theorem pair_13_7 : state13.localPairing (1, 3) = (1, 2) := by decide
theorem pair_13_8 : state13.localPairing (2, 0) = (2, 1) := by decide
theorem pair_13_9 : state13.localPairing (2, 1) = (2, 0) := by decide
theorem pair_13_10 : state13.localPairing (2, 2) = (2, 3) := by decide
theorem pair_13_11 : state13.localPairing (2, 3) = (2, 2) := by decide
theorem collisions_13 : state13.collisionCount = 6 := by decide
theorem strands_13 : state13.strandComponentCount = 3 := by decide
theorem graphs_13 : state13.graphComponentCount = 3 := by decide
theorem collision_multiset_13 : state13.collisionMultiset =
    (([2, 2, 2] : List Nat) : Multiset Nat) := by decide
theorem joint_13_0 : ({(0, 0), (0, 1)} : Finset (Dart 3)) ∈ state13.collisionJoints := by decide
theorem joint_13_2 : ({(0, 2), (0, 3)} : Finset (Dart 3)) ∈ state13.collisionJoints := by decide
theorem joint_13_4 : ({(1, 0), (1, 1)} : Finset (Dart 3)) ∈ state13.collisionJoints := by decide
theorem joint_13_6 : ({(1, 2), (1, 3)} : Finset (Dart 3)) ∈ state13.collisionJoints := by decide
theorem joint_13_8 : ({(2, 0), (2, 1)} : Finset (Dart 3)) ∈ state13.collisionJoints := by decide
theorem joint_13_10 : ({(2, 2), (2, 3)} : Finset (Dart 3)) ∈ state13.collisionJoints := by decide
def state14 : DecoratedTrace source :=
  ⟨fun v => match v.val with
    | 0 => some .adjacentA
    | 1 => some .adjacentA
    | 2 => some .adjacentB
    | _ => none⟩
theorem pair_14_0 : state14.localPairing (0, 0) = (0, 1) := by decide
theorem pair_14_1 : state14.localPairing (0, 1) = (0, 0) := by decide
theorem pair_14_2 : state14.localPairing (0, 2) = (0, 3) := by decide
theorem pair_14_3 : state14.localPairing (0, 3) = (0, 2) := by decide
theorem pair_14_4 : state14.localPairing (1, 0) = (1, 1) := by decide
theorem pair_14_5 : state14.localPairing (1, 1) = (1, 0) := by decide
theorem pair_14_6 : state14.localPairing (1, 2) = (1, 3) := by decide
theorem pair_14_7 : state14.localPairing (1, 3) = (1, 2) := by decide
theorem pair_14_8 : state14.localPairing (2, 0) = (2, 3) := by decide
theorem pair_14_9 : state14.localPairing (2, 1) = (2, 2) := by decide
theorem pair_14_10 : state14.localPairing (2, 2) = (2, 1) := by decide
theorem pair_14_11 : state14.localPairing (2, 3) = (2, 0) := by decide
theorem collisions_14 : state14.collisionCount = 4 := by decide
theorem strands_14 : state14.strandComponentCount = 2 := by decide
theorem graphs_14 : state14.graphComponentCount = 2 := by decide
theorem collision_multiset_14 : state14.collisionMultiset =
    (([2, 2] : List Nat) : Multiset Nat) := by decide
theorem joint_14_0 : ({(0, 0), (0, 1)} : Finset (Dart 3)) ∈ state14.collisionJoints := by decide
theorem joint_14_2 : ({(0, 2), (0, 3)} : Finset (Dart 3)) ∈ state14.collisionJoints := by decide
theorem joint_14_4 : ({(1, 0), (1, 1)} : Finset (Dart 3)) ∈ state14.collisionJoints := by decide
theorem joint_14_6 : ({(1, 2), (1, 3)} : Finset (Dart 3)) ∈ state14.collisionJoints := by decide
def state15 : DecoratedTrace source :=
  ⟨fun v => match v.val with
    | 0 => some .adjacentA
    | 1 => some .adjacentB
    | 2 => none
    | _ => none⟩
theorem pair_15_0 : state15.localPairing (0, 0) = (0, 1) := by decide
theorem pair_15_1 : state15.localPairing (0, 1) = (0, 0) := by decide
theorem pair_15_2 : state15.localPairing (0, 2) = (0, 3) := by decide
theorem pair_15_3 : state15.localPairing (0, 3) = (0, 2) := by decide
theorem pair_15_4 : state15.localPairing (1, 0) = (1, 3) := by decide
theorem pair_15_5 : state15.localPairing (1, 1) = (1, 2) := by decide
theorem pair_15_6 : state15.localPairing (1, 2) = (1, 1) := by decide
theorem pair_15_7 : state15.localPairing (1, 3) = (1, 0) := by decide
theorem pair_15_8 : state15.localPairing (2, 0) = (2, 2) := by decide
theorem pair_15_9 : state15.localPairing (2, 1) = (2, 3) := by decide
theorem pair_15_10 : state15.localPairing (2, 2) = (2, 0) := by decide
theorem pair_15_11 : state15.localPairing (2, 3) = (2, 1) := by decide
theorem collisions_15 : state15.collisionCount = 2 := by decide
theorem strands_15 : state15.strandComponentCount = 1 := by decide
theorem graphs_15 : state15.graphComponentCount = 1 := by decide
theorem collision_multiset_15 : state15.collisionMultiset =
    (([2] : List Nat) : Multiset Nat) := by decide
theorem joint_15_0 : ({(0, 0), (0, 1)} : Finset (Dart 3)) ∈ state15.collisionJoints := by decide
theorem joint_15_2 : ({(0, 2), (0, 3)} : Finset (Dart 3)) ∈ state15.collisionJoints := by decide
def state16 : DecoratedTrace source :=
  ⟨fun v => match v.val with
    | 0 => some .adjacentA
    | 1 => some .adjacentB
    | 2 => some .adjacentA
    | _ => none⟩
theorem pair_16_0 : state16.localPairing (0, 0) = (0, 1) := by decide
theorem pair_16_1 : state16.localPairing (0, 1) = (0, 0) := by decide
theorem pair_16_2 : state16.localPairing (0, 2) = (0, 3) := by decide
theorem pair_16_3 : state16.localPairing (0, 3) = (0, 2) := by decide
theorem pair_16_4 : state16.localPairing (1, 0) = (1, 3) := by decide
theorem pair_16_5 : state16.localPairing (1, 1) = (1, 2) := by decide
theorem pair_16_6 : state16.localPairing (1, 2) = (1, 1) := by decide
theorem pair_16_7 : state16.localPairing (1, 3) = (1, 0) := by decide
theorem pair_16_8 : state16.localPairing (2, 0) = (2, 1) := by decide
theorem pair_16_9 : state16.localPairing (2, 1) = (2, 0) := by decide
theorem pair_16_10 : state16.localPairing (2, 2) = (2, 3) := by decide
theorem pair_16_11 : state16.localPairing (2, 3) = (2, 2) := by decide
theorem collisions_16 : state16.collisionCount = 4 := by decide
theorem strands_16 : state16.strandComponentCount = 2 := by decide
theorem graphs_16 : state16.graphComponentCount = 2 := by decide
theorem collision_multiset_16 : state16.collisionMultiset =
    (([2, 2] : List Nat) : Multiset Nat) := by decide
theorem joint_16_0 : ({(0, 0), (0, 1)} : Finset (Dart 3)) ∈ state16.collisionJoints := by decide
theorem joint_16_2 : ({(0, 2), (0, 3)} : Finset (Dart 3)) ∈ state16.collisionJoints := by decide
theorem joint_16_8 : ({(2, 0), (2, 1)} : Finset (Dart 3)) ∈ state16.collisionJoints := by decide
theorem joint_16_10 : ({(2, 2), (2, 3)} : Finset (Dart 3)) ∈ state16.collisionJoints := by decide
def state17 : DecoratedTrace source :=
  ⟨fun v => match v.val with
    | 0 => some .adjacentA
    | 1 => some .adjacentB
    | 2 => some .adjacentB
    | _ => none⟩
theorem pair_17_0 : state17.localPairing (0, 0) = (0, 1) := by decide
theorem pair_17_1 : state17.localPairing (0, 1) = (0, 0) := by decide
theorem pair_17_2 : state17.localPairing (0, 2) = (0, 3) := by decide
theorem pair_17_3 : state17.localPairing (0, 3) = (0, 2) := by decide
theorem pair_17_4 : state17.localPairing (1, 0) = (1, 3) := by decide
theorem pair_17_5 : state17.localPairing (1, 1) = (1, 2) := by decide
theorem pair_17_6 : state17.localPairing (1, 2) = (1, 1) := by decide
theorem pair_17_7 : state17.localPairing (1, 3) = (1, 0) := by decide
theorem pair_17_8 : state17.localPairing (2, 0) = (2, 3) := by decide
theorem pair_17_9 : state17.localPairing (2, 1) = (2, 2) := by decide
theorem pair_17_10 : state17.localPairing (2, 2) = (2, 1) := by decide
theorem pair_17_11 : state17.localPairing (2, 3) = (2, 0) := by decide
theorem collisions_17 : state17.collisionCount = 2 := by decide
theorem strands_17 : state17.strandComponentCount = 1 := by decide
theorem graphs_17 : state17.graphComponentCount = 1 := by decide
theorem collision_multiset_17 : state17.collisionMultiset =
    (([2] : List Nat) : Multiset Nat) := by decide
theorem joint_17_0 : ({(0, 0), (0, 1)} : Finset (Dart 3)) ∈ state17.collisionJoints := by decide
theorem joint_17_2 : ({(0, 2), (0, 3)} : Finset (Dart 3)) ∈ state17.collisionJoints := by decide
def state18 : DecoratedTrace source :=
  ⟨fun v => match v.val with
    | 0 => some .adjacentB
    | 1 => none
    | 2 => none
    | _ => none⟩
theorem pair_18_0 : state18.localPairing (0, 0) = (0, 3) := by decide
theorem pair_18_1 : state18.localPairing (0, 1) = (0, 2) := by decide
theorem pair_18_2 : state18.localPairing (0, 2) = (0, 1) := by decide
theorem pair_18_3 : state18.localPairing (0, 3) = (0, 0) := by decide
theorem pair_18_4 : state18.localPairing (1, 0) = (1, 2) := by decide
theorem pair_18_5 : state18.localPairing (1, 1) = (1, 3) := by decide
theorem pair_18_6 : state18.localPairing (1, 2) = (1, 0) := by decide
theorem pair_18_7 : state18.localPairing (1, 3) = (1, 1) := by decide
theorem pair_18_8 : state18.localPairing (2, 0) = (2, 2) := by decide
theorem pair_18_9 : state18.localPairing (2, 1) = (2, 3) := by decide
theorem pair_18_10 : state18.localPairing (2, 2) = (2, 0) := by decide
theorem pair_18_11 : state18.localPairing (2, 3) = (2, 1) := by decide
theorem collisions_18 : state18.collisionCount = 0 := by decide
theorem strands_18 : state18.strandComponentCount = 2 := by decide
theorem graphs_18 : state18.graphComponentCount = 1 := by decide
theorem collision_multiset_18 : state18.collisionMultiset =
    (([0, 0] : List Nat) : Multiset Nat) := by decide
def state19 : DecoratedTrace source :=
  ⟨fun v => match v.val with
    | 0 => some .adjacentB
    | 1 => none
    | 2 => some .adjacentA
    | _ => none⟩
theorem pair_19_0 : state19.localPairing (0, 0) = (0, 3) := by decide
theorem pair_19_1 : state19.localPairing (0, 1) = (0, 2) := by decide
theorem pair_19_2 : state19.localPairing (0, 2) = (0, 1) := by decide
theorem pair_19_3 : state19.localPairing (0, 3) = (0, 0) := by decide
theorem pair_19_4 : state19.localPairing (1, 0) = (1, 2) := by decide
theorem pair_19_5 : state19.localPairing (1, 1) = (1, 3) := by decide
theorem pair_19_6 : state19.localPairing (1, 2) = (1, 0) := by decide
theorem pair_19_7 : state19.localPairing (1, 3) = (1, 1) := by decide
theorem pair_19_8 : state19.localPairing (2, 0) = (2, 1) := by decide
theorem pair_19_9 : state19.localPairing (2, 1) = (2, 0) := by decide
theorem pair_19_10 : state19.localPairing (2, 2) = (2, 3) := by decide
theorem pair_19_11 : state19.localPairing (2, 3) = (2, 2) := by decide
theorem collisions_19 : state19.collisionCount = 2 := by decide
theorem strands_19 : state19.strandComponentCount = 1 := by decide
theorem graphs_19 : state19.graphComponentCount = 1 := by decide
theorem collision_multiset_19 : state19.collisionMultiset =
    (([2] : List Nat) : Multiset Nat) := by decide
theorem joint_19_8 : ({(2, 0), (2, 1)} : Finset (Dart 3)) ∈ state19.collisionJoints := by decide
theorem joint_19_10 : ({(2, 2), (2, 3)} : Finset (Dart 3)) ∈ state19.collisionJoints := by decide
def state20 : DecoratedTrace source :=
  ⟨fun v => match v.val with
    | 0 => some .adjacentB
    | 1 => none
    | 2 => some .adjacentB
    | _ => none⟩
theorem pair_20_0 : state20.localPairing (0, 0) = (0, 3) := by decide
theorem pair_20_1 : state20.localPairing (0, 1) = (0, 2) := by decide
theorem pair_20_2 : state20.localPairing (0, 2) = (0, 1) := by decide
theorem pair_20_3 : state20.localPairing (0, 3) = (0, 0) := by decide
theorem pair_20_4 : state20.localPairing (1, 0) = (1, 2) := by decide
theorem pair_20_5 : state20.localPairing (1, 1) = (1, 3) := by decide
theorem pair_20_6 : state20.localPairing (1, 2) = (1, 0) := by decide
theorem pair_20_7 : state20.localPairing (1, 3) = (1, 1) := by decide
theorem pair_20_8 : state20.localPairing (2, 0) = (2, 3) := by decide
theorem pair_20_9 : state20.localPairing (2, 1) = (2, 2) := by decide
theorem pair_20_10 : state20.localPairing (2, 2) = (2, 1) := by decide
theorem pair_20_11 : state20.localPairing (2, 3) = (2, 0) := by decide
theorem collisions_20 : state20.collisionCount = 0 := by decide
theorem strands_20 : state20.strandComponentCount = 1 := by decide
theorem graphs_20 : state20.graphComponentCount = 1 := by decide
theorem collision_multiset_20 : state20.collisionMultiset =
    (([0] : List Nat) : Multiset Nat) := by decide
def state21 : DecoratedTrace source :=
  ⟨fun v => match v.val with
    | 0 => some .adjacentB
    | 1 => some .adjacentA
    | 2 => none
    | _ => none⟩
theorem pair_21_0 : state21.localPairing (0, 0) = (0, 3) := by decide
theorem pair_21_1 : state21.localPairing (0, 1) = (0, 2) := by decide
theorem pair_21_2 : state21.localPairing (0, 2) = (0, 1) := by decide
theorem pair_21_3 : state21.localPairing (0, 3) = (0, 0) := by decide
theorem pair_21_4 : state21.localPairing (1, 0) = (1, 1) := by decide
theorem pair_21_5 : state21.localPairing (1, 1) = (1, 0) := by decide
theorem pair_21_6 : state21.localPairing (1, 2) = (1, 3) := by decide
theorem pair_21_7 : state21.localPairing (1, 3) = (1, 2) := by decide
theorem pair_21_8 : state21.localPairing (2, 0) = (2, 2) := by decide
theorem pair_21_9 : state21.localPairing (2, 1) = (2, 3) := by decide
theorem pair_21_10 : state21.localPairing (2, 2) = (2, 0) := by decide
theorem pair_21_11 : state21.localPairing (2, 3) = (2, 1) := by decide
theorem collisions_21 : state21.collisionCount = 2 := by decide
theorem strands_21 : state21.strandComponentCount = 1 := by decide
theorem graphs_21 : state21.graphComponentCount = 1 := by decide
theorem collision_multiset_21 : state21.collisionMultiset =
    (([2] : List Nat) : Multiset Nat) := by decide
theorem joint_21_4 : ({(1, 0), (1, 1)} : Finset (Dart 3)) ∈ state21.collisionJoints := by decide
theorem joint_21_6 : ({(1, 2), (1, 3)} : Finset (Dart 3)) ∈ state21.collisionJoints := by decide
def state22 : DecoratedTrace source :=
  ⟨fun v => match v.val with
    | 0 => some .adjacentB
    | 1 => some .adjacentA
    | 2 => some .adjacentA
    | _ => none⟩
theorem pair_22_0 : state22.localPairing (0, 0) = (0, 3) := by decide
theorem pair_22_1 : state22.localPairing (0, 1) = (0, 2) := by decide
theorem pair_22_2 : state22.localPairing (0, 2) = (0, 1) := by decide
theorem pair_22_3 : state22.localPairing (0, 3) = (0, 0) := by decide
theorem pair_22_4 : state22.localPairing (1, 0) = (1, 1) := by decide
theorem pair_22_5 : state22.localPairing (1, 1) = (1, 0) := by decide
theorem pair_22_6 : state22.localPairing (1, 2) = (1, 3) := by decide
theorem pair_22_7 : state22.localPairing (1, 3) = (1, 2) := by decide
theorem pair_22_8 : state22.localPairing (2, 0) = (2, 1) := by decide
theorem pair_22_9 : state22.localPairing (2, 1) = (2, 0) := by decide
theorem pair_22_10 : state22.localPairing (2, 2) = (2, 3) := by decide
theorem pair_22_11 : state22.localPairing (2, 3) = (2, 2) := by decide
theorem collisions_22 : state22.collisionCount = 4 := by decide
theorem strands_22 : state22.strandComponentCount = 2 := by decide
theorem graphs_22 : state22.graphComponentCount = 2 := by decide
theorem collision_multiset_22 : state22.collisionMultiset =
    (([2, 2] : List Nat) : Multiset Nat) := by decide
theorem joint_22_4 : ({(1, 0), (1, 1)} : Finset (Dart 3)) ∈ state22.collisionJoints := by decide
theorem joint_22_6 : ({(1, 2), (1, 3)} : Finset (Dart 3)) ∈ state22.collisionJoints := by decide
theorem joint_22_8 : ({(2, 0), (2, 1)} : Finset (Dart 3)) ∈ state22.collisionJoints := by decide
theorem joint_22_10 : ({(2, 2), (2, 3)} : Finset (Dart 3)) ∈ state22.collisionJoints := by decide
def state23 : DecoratedTrace source :=
  ⟨fun v => match v.val with
    | 0 => some .adjacentB
    | 1 => some .adjacentA
    | 2 => some .adjacentB
    | _ => none⟩
theorem pair_23_0 : state23.localPairing (0, 0) = (0, 3) := by decide
theorem pair_23_1 : state23.localPairing (0, 1) = (0, 2) := by decide
theorem pair_23_2 : state23.localPairing (0, 2) = (0, 1) := by decide
theorem pair_23_3 : state23.localPairing (0, 3) = (0, 0) := by decide
theorem pair_23_4 : state23.localPairing (1, 0) = (1, 1) := by decide
theorem pair_23_5 : state23.localPairing (1, 1) = (1, 0) := by decide
theorem pair_23_6 : state23.localPairing (1, 2) = (1, 3) := by decide
theorem pair_23_7 : state23.localPairing (1, 3) = (1, 2) := by decide
theorem pair_23_8 : state23.localPairing (2, 0) = (2, 3) := by decide
theorem pair_23_9 : state23.localPairing (2, 1) = (2, 2) := by decide
theorem pair_23_10 : state23.localPairing (2, 2) = (2, 1) := by decide
theorem pair_23_11 : state23.localPairing (2, 3) = (2, 0) := by decide
theorem collisions_23 : state23.collisionCount = 2 := by decide
theorem strands_23 : state23.strandComponentCount = 1 := by decide
theorem graphs_23 : state23.graphComponentCount = 1 := by decide
theorem collision_multiset_23 : state23.collisionMultiset =
    (([2] : List Nat) : Multiset Nat) := by decide
theorem joint_23_4 : ({(1, 0), (1, 1)} : Finset (Dart 3)) ∈ state23.collisionJoints := by decide
theorem joint_23_6 : ({(1, 2), (1, 3)} : Finset (Dart 3)) ∈ state23.collisionJoints := by decide
def state24 : DecoratedTrace source :=
  ⟨fun v => match v.val with
    | 0 => some .adjacentB
    | 1 => some .adjacentB
    | 2 => none
    | _ => none⟩
theorem pair_24_0 : state24.localPairing (0, 0) = (0, 3) := by decide
theorem pair_24_1 : state24.localPairing (0, 1) = (0, 2) := by decide
theorem pair_24_2 : state24.localPairing (0, 2) = (0, 1) := by decide
theorem pair_24_3 : state24.localPairing (0, 3) = (0, 0) := by decide
theorem pair_24_4 : state24.localPairing (1, 0) = (1, 3) := by decide
theorem pair_24_5 : state24.localPairing (1, 1) = (1, 2) := by decide
theorem pair_24_6 : state24.localPairing (1, 2) = (1, 1) := by decide
theorem pair_24_7 : state24.localPairing (1, 3) = (1, 0) := by decide
theorem pair_24_8 : state24.localPairing (2, 0) = (2, 2) := by decide
theorem pair_24_9 : state24.localPairing (2, 1) = (2, 3) := by decide
theorem pair_24_10 : state24.localPairing (2, 2) = (2, 0) := by decide
theorem pair_24_11 : state24.localPairing (2, 3) = (2, 1) := by decide
theorem collisions_24 : state24.collisionCount = 0 := by decide
theorem strands_24 : state24.strandComponentCount = 1 := by decide
theorem graphs_24 : state24.graphComponentCount = 1 := by decide
theorem collision_multiset_24 : state24.collisionMultiset =
    (([0] : List Nat) : Multiset Nat) := by decide
def state25 : DecoratedTrace source :=
  ⟨fun v => match v.val with
    | 0 => some .adjacentB
    | 1 => some .adjacentB
    | 2 => some .adjacentA
    | _ => none⟩
theorem pair_25_0 : state25.localPairing (0, 0) = (0, 3) := by decide
theorem pair_25_1 : state25.localPairing (0, 1) = (0, 2) := by decide
theorem pair_25_2 : state25.localPairing (0, 2) = (0, 1) := by decide
theorem pair_25_3 : state25.localPairing (0, 3) = (0, 0) := by decide
theorem pair_25_4 : state25.localPairing (1, 0) = (1, 3) := by decide
theorem pair_25_5 : state25.localPairing (1, 1) = (1, 2) := by decide
theorem pair_25_6 : state25.localPairing (1, 2) = (1, 1) := by decide
theorem pair_25_7 : state25.localPairing (1, 3) = (1, 0) := by decide
theorem pair_25_8 : state25.localPairing (2, 0) = (2, 1) := by decide
theorem pair_25_9 : state25.localPairing (2, 1) = (2, 0) := by decide
theorem pair_25_10 : state25.localPairing (2, 2) = (2, 3) := by decide
theorem pair_25_11 : state25.localPairing (2, 3) = (2, 2) := by decide
theorem collisions_25 : state25.collisionCount = 2 := by decide
theorem strands_25 : state25.strandComponentCount = 1 := by decide
theorem graphs_25 : state25.graphComponentCount = 1 := by decide
theorem collision_multiset_25 : state25.collisionMultiset =
    (([2] : List Nat) : Multiset Nat) := by decide
theorem joint_25_8 : ({(2, 0), (2, 1)} : Finset (Dart 3)) ∈ state25.collisionJoints := by decide
theorem joint_25_10 : ({(2, 2), (2, 3)} : Finset (Dart 3)) ∈ state25.collisionJoints := by decide
def state26 : DecoratedTrace source :=
  ⟨fun v => match v.val with
    | 0 => some .adjacentB
    | 1 => some .adjacentB
    | 2 => some .adjacentB
    | _ => none⟩
theorem pair_26_0 : state26.localPairing (0, 0) = (0, 3) := by decide
theorem pair_26_1 : state26.localPairing (0, 1) = (0, 2) := by decide
theorem pair_26_2 : state26.localPairing (0, 2) = (0, 1) := by decide
theorem pair_26_3 : state26.localPairing (0, 3) = (0, 0) := by decide
theorem pair_26_4 : state26.localPairing (1, 0) = (1, 3) := by decide
theorem pair_26_5 : state26.localPairing (1, 1) = (1, 2) := by decide
theorem pair_26_6 : state26.localPairing (1, 2) = (1, 1) := by decide
theorem pair_26_7 : state26.localPairing (1, 3) = (1, 0) := by decide
theorem pair_26_8 : state26.localPairing (2, 0) = (2, 3) := by decide
theorem pair_26_9 : state26.localPairing (2, 1) = (2, 2) := by decide
theorem pair_26_10 : state26.localPairing (2, 2) = (2, 1) := by decide
theorem pair_26_11 : state26.localPairing (2, 3) = (2, 0) := by decide
theorem collisions_26 : state26.collisionCount = 0 := by decide
theorem strands_26 : state26.strandComponentCount = 2 := by decide
theorem graphs_26 : state26.graphComponentCount = 2 := by decide
theorem collision_multiset_26 : state26.collisionMultiset =
    (([0, 0] : List Nat) : Multiset Nat) := by decide
/--
The strand of the two-collision state is reported as collided, with the count, rather than
as a direction its arrows contradict.
-/
theorem sense_1_collided : state1.strandSenseAt (2, 0) = .collided 2 := by decide

/-- A collided strand reads as zero orientation, and `collisionCount` says why. -/
theorem sense_1_toInt : (state1.strandSenseAt (2, 0)).toInt = 0 := by decide

/-- The collided strand carries no sense at all. -/
theorem sense_1_not_directed : ¬ (state1.strandSenseAt (2, 0)).IsDirected := by decide

/-- A strand with no collision joints is directed, reported from the dart whose arrow runs
against the traversal. -/
theorem sense_0_incoming : state0.strandSenseAt (0, 0) = .directed false := by decide

/-- The opposite dart of the same crossing reports the opposite sense. -/
theorem sense_0_outgoing : state0.strandSenseAt (0, 2) = .directed true := by decide

/-- The two reports of one strand differ by exactly the flip, not by anything about the
collisions. -/
theorem sense_0_flip : state0.strandSenseAt (0, 2) = (state0.strandSenseAt (0, 0)).flip := by
  decide

end Trefoil

namespace R1
abbrev originalMap := Tests.FiniteFixtures.R1.map
abbrev incoming := Tests.FiniteFixtures.R1.incoming
theorem orientation : IsOrientation originalMap incoming := Tests.FiniteFixtures.R1.orientation
def source : TraceSource 1 where
  map := originalMap
  incoming := incoming
  consistent := orientation
  freeCircles := 0
  «over» := some (fun v => match v.val with
    | 0 => true
    | _ => false)
def state0 : DecoratedTrace source :=
  ⟨fun v => match v.val with
    | 0 => none
    | _ => none⟩
theorem pair_0_0 : state0.localPairing (0, 0) = (0, 2) := by decide
theorem pair_0_1 : state0.localPairing (0, 1) = (0, 3) := by decide
theorem pair_0_2 : state0.localPairing (0, 2) = (0, 0) := by decide
theorem pair_0_3 : state0.localPairing (0, 3) = (0, 1) := by decide
theorem collisions_0 : state0.collisionCount = 0 := by decide
theorem strands_0 : state0.strandComponentCount = 1 := by decide
theorem graphs_0 : state0.graphComponentCount = 1 := by decide
theorem collision_multiset_0 : state0.collisionMultiset =
    (([0] : List Nat) : Multiset Nat) := by decide
def state1 : DecoratedTrace source :=
  ⟨fun v => match v.val with
    | 0 => some .adjacentA
    | _ => none⟩
theorem pair_1_0 : state1.localPairing (0, 0) = (0, 1) := by decide
theorem pair_1_1 : state1.localPairing (0, 1) = (0, 0) := by decide
theorem pair_1_2 : state1.localPairing (0, 2) = (0, 3) := by decide
theorem pair_1_3 : state1.localPairing (0, 3) = (0, 2) := by decide
theorem collisions_1 : state1.collisionCount = 0 := by decide
theorem strands_1 : state1.strandComponentCount = 2 := by decide
theorem graphs_1 : state1.graphComponentCount = 2 := by decide
theorem collision_multiset_1 : state1.collisionMultiset =
    (([0, 0] : List Nat) : Multiset Nat) := by decide
def state2 : DecoratedTrace source :=
  ⟨fun v => match v.val with
    | 0 => some .adjacentB
    | _ => none⟩
theorem pair_2_0 : state2.localPairing (0, 0) = (0, 3) := by decide
theorem pair_2_1 : state2.localPairing (0, 1) = (0, 2) := by decide
theorem pair_2_2 : state2.localPairing (0, 2) = (0, 1) := by decide
theorem pair_2_3 : state2.localPairing (0, 3) = (0, 0) := by decide
theorem collisions_2 : state2.collisionCount = 2 := by decide
theorem strands_2 : state2.strandComponentCount = 1 := by decide
theorem graphs_2 : state2.graphComponentCount = 1 := by decide
theorem collision_multiset_2 : state2.collisionMultiset =
    (([2] : List Nat) : Multiset Nat) := by decide
theorem joint_2_0 : ({(0, 0), (0, 3)} : Finset (Dart 1)) ∈ state2.collisionJoints := by decide
theorem joint_2_1 : ({(0, 1), (0, 2)} : Finset (Dart 1)) ∈ state2.collisionJoints := by decide
end R1

namespace Hopf
abbrev originalMap := Tests.FiniteFixtures.Hopf.map
abbrev incoming := Tests.FiniteFixtures.Hopf.incoming
theorem orientation : IsOrientation originalMap incoming := Tests.FiniteFixtures.Hopf.orientation
def source : TraceSource 2 where
  map := originalMap
  incoming := incoming
  consistent := orientation
  freeCircles := 0
  «over» := some (fun v => match v.val with
    | 0 => true
    | 1 => true
    | _ => false)
def state0 : DecoratedTrace source :=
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
theorem strands_0 : state0.strandComponentCount = 2 := by decide
theorem graphs_0 : state0.graphComponentCount = 1 := by decide
theorem collision_multiset_0 : state0.collisionMultiset =
    (([0, 0] : List Nat) : Multiset Nat) := by decide
def state1 : DecoratedTrace source :=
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
theorem collisions_1 : state1.collisionCount = 2 := by decide
theorem strands_1 : state1.strandComponentCount = 1 := by decide
theorem graphs_1 : state1.graphComponentCount = 1 := by decide
theorem collision_multiset_1 : state1.collisionMultiset =
    (([2] : List Nat) : Multiset Nat) := by decide
theorem joint_1_4 : ({(1, 0), (1, 1)} : Finset (Dart 2)) ∈ state1.collisionJoints := by decide
theorem joint_1_6 : ({(1, 2), (1, 3)} : Finset (Dart 2)) ∈ state1.collisionJoints := by decide
def state2 : DecoratedTrace source :=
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
theorem collisions_2 : state2.collisionCount = 0 := by decide
theorem strands_2 : state2.strandComponentCount = 1 := by decide
theorem graphs_2 : state2.graphComponentCount = 1 := by decide
theorem collision_multiset_2 : state2.collisionMultiset =
    (([0] : List Nat) : Multiset Nat) := by decide
def state3 : DecoratedTrace source :=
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
theorem collisions_3 : state3.collisionCount = 2 := by decide
theorem strands_3 : state3.strandComponentCount = 1 := by decide
theorem graphs_3 : state3.graphComponentCount = 1 := by decide
theorem collision_multiset_3 : state3.collisionMultiset =
    (([2] : List Nat) : Multiset Nat) := by decide
theorem joint_3_0 : ({(0, 0), (0, 1)} : Finset (Dart 2)) ∈ state3.collisionJoints := by decide
theorem joint_3_2 : ({(0, 2), (0, 3)} : Finset (Dart 2)) ∈ state3.collisionJoints := by decide
def state4 : DecoratedTrace source :=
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
theorem collisions_4 : state4.collisionCount = 4 := by decide
theorem strands_4 : state4.strandComponentCount = 2 := by decide
theorem graphs_4 : state4.graphComponentCount = 2 := by decide
theorem collision_multiset_4 : state4.collisionMultiset =
    (([2, 2] : List Nat) : Multiset Nat) := by decide
theorem joint_4_0 : ({(0, 0), (0, 1)} : Finset (Dart 2)) ∈ state4.collisionJoints := by decide
theorem joint_4_2 : ({(0, 2), (0, 3)} : Finset (Dart 2)) ∈ state4.collisionJoints := by decide
theorem joint_4_4 : ({(1, 0), (1, 1)} : Finset (Dart 2)) ∈ state4.collisionJoints := by decide
theorem joint_4_6 : ({(1, 2), (1, 3)} : Finset (Dart 2)) ∈ state4.collisionJoints := by decide
def state5 : DecoratedTrace source :=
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
theorem strands_5 : state5.strandComponentCount = 1 := by decide
theorem graphs_5 : state5.graphComponentCount = 1 := by decide
theorem collision_multiset_5 : state5.collisionMultiset =
    (([2] : List Nat) : Multiset Nat) := by decide
theorem joint_5_0 : ({(0, 0), (0, 1)} : Finset (Dart 2)) ∈ state5.collisionJoints := by decide
theorem joint_5_2 : ({(0, 2), (0, 3)} : Finset (Dart 2)) ∈ state5.collisionJoints := by decide
def state6 : DecoratedTrace source :=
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
theorem collisions_6 : state6.collisionCount = 0 := by decide
theorem strands_6 : state6.strandComponentCount = 1 := by decide
theorem graphs_6 : state6.graphComponentCount = 1 := by decide
theorem collision_multiset_6 : state6.collisionMultiset =
    (([0] : List Nat) : Multiset Nat) := by decide
def state7 : DecoratedTrace source :=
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
theorem strands_7 : state7.strandComponentCount = 1 := by decide
theorem graphs_7 : state7.graphComponentCount = 1 := by decide
theorem collision_multiset_7 : state7.collisionMultiset =
    (([2] : List Nat) : Multiset Nat) := by decide
theorem joint_7_4 : ({(1, 0), (1, 1)} : Finset (Dart 2)) ∈ state7.collisionJoints := by decide
theorem joint_7_6 : ({(1, 2), (1, 3)} : Finset (Dart 2)) ∈ state7.collisionJoints := by decide
def state8 : DecoratedTrace source :=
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
theorem collisions_8 : state8.collisionCount = 0 := by decide
theorem strands_8 : state8.strandComponentCount = 2 := by decide
theorem graphs_8 : state8.graphComponentCount = 2 := by decide
theorem collision_multiset_8 : state8.collisionMultiset =
    (([0, 0] : List Nat) : Multiset Nat) := by decide
end Hopf

namespace DoubleCurl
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
  map := originalMap
  incoming := incoming
  consistent := orientation
  freeCircles := 0
def state0 : DecoratedTrace source :=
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
def state1 : DecoratedTrace source :=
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
def state2 : DecoratedTrace source :=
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
def state3 : DecoratedTrace source :=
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
def state4 : DecoratedTrace source :=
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
def state5 : DecoratedTrace source :=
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
def state6 : DecoratedTrace source :=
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
def state7 : DecoratedTrace source :=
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
def state8 : DecoratedTrace source :=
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
end DoubleCurl

namespace Empty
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
  freeCircles := 0
def state0 : DecoratedTrace source :=
  ⟨fun v => match v.val with
    | _ => none⟩
theorem collisions_0 : state0.collisionCount = 0 := by decide
theorem strands_0 : state0.strandComponentCount = 0 := by decide
theorem graphs_0 : state0.graphComponentCount = 0 := by decide
theorem collision_multiset_0 : state0.collisionMultiset =
    (([] : List Nat) : Multiset Nat) := by decide
end Empty

namespace TwoFreeCircles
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
def state0 : DecoratedTrace source :=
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

end TwoFreeCircles

end Tests.DecoratedTrace
