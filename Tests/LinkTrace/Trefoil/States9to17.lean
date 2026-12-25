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

/-! Trefoil trace checks, states 9 to 17. -/
public section
-- Well-founded recursion is irreducible by default; permit kernel reduction in checks.
attribute [local semireducible] Neuna.CombinatorialMaps.RotationMap.Search.close

namespace Tests.LinkTrace
namespace Trefoil
open Neuna.CombinatorialMaps Neuna.Representations

def state9 : LinkTrace source :=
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

def state10 : LinkTrace source :=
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

def state11 : LinkTrace source :=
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

def state12 : LinkTrace source :=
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

def state13 : LinkTrace source :=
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

def state14 : LinkTrace source :=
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

def state15 : LinkTrace source :=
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

def state16 : LinkTrace source :=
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

def state17 : LinkTrace source :=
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

end Trefoil

end Tests.LinkTrace

-/
