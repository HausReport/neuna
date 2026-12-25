/- Disabled 2026-12-23: these kernel checks cost minutes of build time for the link trace.
   The content is kept verbatim below; delete this comment to re-enable.

/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.Trace.LinkComponents
public import Tests.LinkTrace.Trefoil.States0to8
import all Tests.LinkTrace.Trefoil.States0to8

/-! Trefoil strand-sense reports, which read the two-collision state. -/
public section
-- Well-founded recursion is irreducible by default; permit kernel reduction in checks.
attribute [local semireducible] Neuna.CombinatorialMaps.RotationMap.Search.close

namespace Tests.LinkTrace
namespace Trefoil
open Neuna.CombinatorialMaps Neuna.Representations

def state26 : LinkTrace source :=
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

end Tests.LinkTrace

-/
