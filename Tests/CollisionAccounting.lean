/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.Trace.Counts
public import Neuna.Representations.Tangle.Closed
public import Tests.LinkTrace.R1
public import Examples.Tangles
import all Examples.Tangles
import all Tests.LinkTrace.R1
import all Tests.FiniteFixtures
import all Mathlib.Data.List.Defs
import all Mathlib.Data.List.Perm.Basic

/-! Generated joints and inherited source decorations are deliberately separate.
Finite checks include the empty collided-word sentinel and a three-letter inherited word:
no evenness condition on newly generated joints is imposed on inherited metadata. -/

@[expose] public section
attribute [local semireducible] Neuna.CombinatorialMaps.RotationMap.Search.close

namespace Tests.CollisionAccounting
open Neuna.Clean Neuna.Representations

/-- One collided circle, one directed circle, and the distinct zero-recorded-count sentinel. -/
def circles : List Neuna.Clean.Circle :=
  [Circle.collided [.black, .white, .black], Circle.positive, Circle.collided []]

/-- Original circles have no darts and introduce no generated smoothing joints. -/
def originalSource : TraceSource 0 := ⟨{ OrientedDiagram.unlink 0 with circles := circles }⟩

def original : LinkTrace originalSource := LinkTrace.root originalSource

def generated : LinkTrace Tests.LinkTrace.R1.source := Tests.LinkTrace.R1.state2

/-- The same occupied source and generated joints, with inherited circles added alongside. -/
def mixedSource : TraceSource 1 :=
  ⟨{ Tests.LinkTrace.R1.source.diagram with circles := circles }⟩

def mixed : LinkTrace mixedSource := ⟨generated.choice⟩

theorem original_counts :
    original.collisionCount = 0 ∧ original.inheritedCollisionCount = 3 ∧
      original.totalCollisionCount = 3 := by decide

theorem original_distributions :
    original.collisionMultiset = ([0, 0, 0] : Multiset Nat) ∧
      original.totalCollisionMultiset = ([3, 0, 0] : Multiset Nat) := by decide

theorem generated_counts :
    generated.collisionCount = 2 ∧ generated.inheritedCollisionCount = 0 ∧
      generated.totalCollisionCount = 2 ∧
      generated.totalCollisionMultiset = ([2] : Multiset Nat) := by decide

theorem mixed_counts :
    mixed.collisionCount = 2 ∧ mixed.inheritedCollisionCount = 3 ∧
      mixed.totalCollisionCount = 5 := by decide

theorem mixed_distributions :
    mixed.collisionMultiset = ([2, 0, 0, 0] : Multiset Nat) ∧
      mixed.totalCollisionMultiset = ([2, 3, 0, 0] : Multiset Nat) := by decide

-- Circle counts are not occurrence counts. The empty collided word contributes to neither.
theorem collided_circle_counts :
    freeCircleCollisionCount original = 1 ∧ freeCircleCollisionCount generated = 1 ∧
      freeCircleCollisionCount mixed = 2 := by decide

def originalTangle : Tangle 0 0 := Tangle.ofTraceSource originalSource
def generatedTangle : Tangle 1 0 := Tangle.ofTraceSource Tests.LinkTrace.R1.source
def mixedTangle : Tangle 1 0 := Tangle.ofTraceSource mixedSource

def originalT : TangleTrace originalTangle := TangleTrace.root originalTangle
def generatedT : TangleTrace generatedTangle := ⟨generated.choice, Tangle.importedOverChoice⟩
def mixedT : TangleTrace mixedTangle := ⟨mixed.choice, Tangle.importedOverChoice⟩

theorem tangle_original_counts :
    originalT.collisionCount = 0 ∧ originalT.inheritedCollisionCount = 3 ∧
      originalT.totalCollisionMultiset = ([3, 0, 0] : Multiset Nat) := by decide

theorem tangle_generated_counts :
    generatedT.collisionCount = 2 ∧ generatedT.inheritedCollisionCount = 0 ∧
      generatedT.totalCollisionMultiset = ([2] : Multiset Nat) := by decide

theorem tangle_mixed_counts :
    mixedT.collisionCount = 2 ∧ mixedT.inheritedCollisionCount = 3 ∧
      mixedT.totalCollisionCount = 5 ∧
      mixedT.totalCollisionMultiset = ([2, 3, 0, 0] : Multiset Nat) := by decide

/-- Two open strands with generated collisions, alongside the three original circles. -/
def openSource : Tangle 1 2 := { Examples.Tangles.Crossing.diagram with circles := circles }

def openMixed : TangleTrace openSource :=
  ⟨Examples.Tangles.Crossing.smoothedA.choice, Examples.Tangles.Crossing.overChoice⟩

theorem open_tangle_counts :
    openMixed.totalCollisionMultiset = ([1, 1, 3, 0, 0] : Multiset Nat) ∧
      openMixed.totalCollisionCount = 5 ∧ openMixed.strandComponentCount = 5 := by decide

-- General identities apply to these cases; their proofs are not finite evaluations.
theorem mixed_total_sum : mixed.totalCollisionMultiset.sum = mixed.totalCollisionCount :=
  mixed.total_collision_multiset_sum

theorem mixed_total_card : mixed.totalCollisionMultiset.card = mixed.strandComponentCount :=
  mixed.total_collision_multiset_card

theorem tangle_mixed_total_sum : mixedT.totalCollisionMultiset.sum = mixedT.totalCollisionCount :=
  mixedT.total_collision_multiset_sum

theorem tangle_mixed_total_card :
    mixedT.totalCollisionMultiset.card = mixedT.strandComponentCount :=
  mixedT.total_collision_multiset_card

theorem empty_collided_stays_distinct :
    (Sense.collided []).collisionCount = 0 ∧ Sense.collided [] ≠ Sense.unoriented ∧
      ¬ (Sense.collided []).IsDirected := by decide

end Tests.CollisionAccounting
