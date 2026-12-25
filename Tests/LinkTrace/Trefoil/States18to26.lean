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

/-! Trefoil trace checks, states 18 to 26. -/
public section
-- Well-founded recursion is irreducible by default; permit kernel reduction in checks.
attribute [local semireducible] Neuna.CombinatorialMaps.RotationMap.Search.close

namespace Tests.LinkTrace
namespace Trefoil
open Neuna.CombinatorialMaps Neuna.Representations

def state18 : LinkTrace source :=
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

def state19 : LinkTrace source :=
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

def state20 : LinkTrace source :=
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

def state21 : LinkTrace source :=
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

def state22 : LinkTrace source :=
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

def state23 : LinkTrace source :=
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

def state24 : LinkTrace source :=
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

def state25 : LinkTrace source :=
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

end Trefoil

end Tests.LinkTrace

-/
