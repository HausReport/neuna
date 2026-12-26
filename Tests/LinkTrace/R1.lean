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

/-! R1 trace checks. -/
public section
-- Well-founded recursion is irreducible by default; permit kernel reduction in checks.
attribute [local semireducible] Neuna.CombinatorialMaps.RotationMap.Search.close

namespace Tests.LinkTrace.R1
open Neuna.CombinatorialMaps Neuna.Representations

abbrev originalMap := Tests.FiniteFixtures.R1.map
abbrev incoming := Tests.FiniteFixtures.R1.incoming
theorem orientation : IsOrientation originalMap incoming := Tests.FiniteFixtures.R1.orientation
def source : TraceSource 1 where
  map := originalMap
  incoming := incoming
  consistent := orientation
  circles := Neuna.Clean.Circle.ofCount 0
  «over» := some (fun v => match v.val with
    | 0 => true
    | _ => false)
def state0 : LinkTrace source :=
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
def state1 : LinkTrace source :=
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
def state2 : LinkTrace source :=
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

end Tests.LinkTrace.R1
