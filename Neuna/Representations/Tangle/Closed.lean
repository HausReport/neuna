/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.Tangle.Trace

/-!
# Zero-boundary compatibility

Empty-boundary tangle darts identify with the established `Dart n`. These
adapters retain edge wiring, arrows, over bits, state choices and original circle
decorations. Importing a closed source as a disk tangle requires an explicit
capped Euler certificate and a known over assignment: arbitrary-surface maps
and unknown crossing assignments are not silently declared plane diagrams.
No existing closed diagram or decorated trace API is replaced.
-/

@[expose] public section
namespace Neuna.Representations
open Neuna.CombinatorialMaps

/-- With no boundary, the original tangle dart set is exactly the interior dart set. -/
def closedTangleDartEquiv (n : ℕ) : TangleDart n 0 ≃ Dart n where
  toFun := Sum.elim id Fin.elim0
  invFun := Sum.inl
  left_inv := by intro d; cases d with
    | inl d => rfl
    | inr b => exact Fin.elim0 b
  right_inv := fun _ => rfl

namespace TangleMap
variable {n : ℕ}

/-- Embed an existing four-valent map as raw zero-boundary incidence data. -/
def ofMap4 (M : Map4 n) : TangleMap n 0 where
  edge := Equiv.sumCongr M.edge (Equiv.refl _)
  edge_involutive := by
    intro d
    cases d with
    | inl d => exact congrArg Sum.inl (M.edge_involutive d)
    | inr b => exact Fin.elim0 b
  edge_no_fixed := by
    intro d
    cases d with
    | inl d => exact fun h => M.edge_no_fixed d (Sum.inl.inj h)
    | inr b => exact Fin.elim0 b

/-- Recover the old Map4 incidence data without introducing or deleting any darts. -/
def toMap4 (M : TangleMap n 0) : Map4 n where
  edge := (closedTangleDartEquiv n).symm.trans M.edge |>.trans (closedTangleDartEquiv n)
  edge_involutive := by
    intro d
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [M.edge_involutive, Equiv.apply_symm_apply]
  edge_no_fixed := by
    intro d h
    apply M.edge_no_fixed (.inl d)
    apply (closedTangleDartEquiv n).injective
    exact h

/-- The recovered edge has precisely the same original interior incidence. -/
theorem to_map4_edge_inl (M : TangleMap n 0) (d : Dart n) :
    Sum.inl (M.toMap4.edge d) = M.edge (.inl d) :=
  (closedTangleDartEquiv n).symm_apply_apply _

/-- A round trip through the zero-boundary adapter leaves an existing map unchanged. -/
@[simp] theorem to_map4_of_map4 (M : Map4 n) : (ofMap4 M).toMap4 = M := by
  cases M
  rfl

end TangleMap

namespace Tangle
variable {n : ℕ}

/-- Forget only the disk certificate and empty-boundary type wrapper.
All source arrows, known over bits and circle metadata survive. -/
def toTraceSource (S : Tangle n 0) : TraceSource n where
  map := S.toTangleMap.toMap4
  incoming := fun d => S.incoming (.inl d)
  consistent := ⟨fun d => by
    change S.incoming (.inl (S.toTangleMap.toMap4.edge d)) = !S.incoming (.inl d)
    rw [S.toTangleMap.to_map4_edge_inl]
    exact S.incoming_edge (.inl d), S.incoming_opposite⟩
  «over» := some S.over
  freeCircles := S.freeCircles
  circles := S.circles

/-- Admit a closed decorated source only with known over data and a disk certificate. -/
def ofTraceSource (S : TraceSource n) (overChoice : Fin n → Bool)
    (_hOver : S.over = some overChoice) (hPlanar : (TangleMap.ofMap4 S.map).IsDiskPlanar) :
    Tangle n 0 where
  toTangleMap := TangleMap.ofMap4 S.map
  diskPlanar := hPlanar
  «over» := overChoice
  incoming := Sum.elim S.incoming Fin.elim0
  incoming_edge := by
    intro d
    cases d with
    | inl d => exact S.consistent.1 d
    | inr b => exact Fin.elim0 b
  incoming_opposite := S.consistent.2
  freeCircles := S.freeCircles
  circles := S.circles

/-- The closed-source adapter preserves the supplied known crossing assignment. -/
theorem of_trace_source_over (S : TraceSource n) (overChoice : Fin n → Bool)
    (hOver : S.over = some overChoice) (hPlanar : (TangleMap.ofMap4 S.map).IsDiskPlanar) :
    (ofTraceSource S overChoice hOver hPlanar).toTraceSource.over = S.over := hOver.symm

/-- Adapt an existing oriented diagram with an explicit capped disk certificate. -/
def ofOrientedDiagram (D : OrientedDiagram n)
    (hPlanar : (TangleMap.ofMap4 D.toMap4).IsDiskPlanar) : Tangle n 0 :=
  ofTraceSource (TraceSource.ofOrientedDiagram D) D.over rfl hPlanar

end Tangle

namespace TangleTrace
variable {n : ℕ} {S : Tangle n 0}

/-- View a zero-boundary tangle state through the established closed trace API. -/
def toClosedTrace (T : TangleTrace S) : DecoratedTrace S.toTraceSource := ⟨T.choice⟩

/-- Closed trace choices agree exactly, not just up to an equivalence relation. -/
@[simp] theorem to_closed_trace_choice (T : TangleTrace S) :
    T.toClosedTrace.choice = T.choice := rfl

/-- The original local pairing agrees with the existing closed-trace pairing. -/
@[simp] theorem to_closed_trace_local_pairing (T : TangleTrace S) (d : Dart n) :
    T.toClosedTrace.localPairing d = T.localInterior d := rfl

/-- Every original collision identity survives the closed-trace adapter unchanged. -/
@[simp] theorem to_closed_trace_collision_joints (T : TangleTrace S) :
    T.toClosedTrace.collisionJoints = T.collisionJoints := rfl

/-- The closed-trace adapter preserves total collision multiplicity literally. -/
@[simp] theorem to_closed_trace_collision_count (T : TangleTrace S) :
    T.toClosedTrace.collisionCount = T.collisionCount := rfl

end TangleTrace
end Neuna.Representations
