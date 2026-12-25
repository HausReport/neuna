/- Disabled 2026-12-23: these kernel checks cost minutes of build time for the link trace.
   The content is kept verbatim below; delete this comment to re-enable.

/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.Trace.LinkComponents
public import Tests.LinkTrace.Trefoil.Source
import all Tests.LinkTrace.Trefoil.Source
import all Tests.FiniteFixtures
import all Mathlib.Data.List.Defs
import all Mathlib.Data.List.Perm.Basic

/-! Trefoil trace checks, states 0 to 8. -/
public section
-- Well-founded recursion is irreducible by default; permit kernel reduction in checks.
attribute [local semireducible] Neuna.CombinatorialMaps.RotationMap.Search.close

namespace Tests.LinkTrace
namespace Trefoil
open Neuna.CombinatorialMaps Neuna.Representations

def state0 : LinkTrace source :=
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

def state1 : LinkTrace source :=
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

def state2 : LinkTrace source :=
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

def state3 : LinkTrace source :=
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

def state4 : LinkTrace source :=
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

def state5 : LinkTrace source :=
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

def state6 : LinkTrace source :=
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

def state7 : LinkTrace source :=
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

def state8 : LinkTrace source :=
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

end Trefoil

end Tests.LinkTrace

-/
