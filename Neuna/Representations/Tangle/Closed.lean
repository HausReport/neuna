/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.Trace.Tangle

/-!
# Zero-boundary compatibility

Empty-boundary tangle darts identify with the established `Dart n`. These
adapters retain edge wiring, arrows, over bits, state choices and free circle
decorations. Importing a closed source as a disk tangle requires an explicit
capped Euler certificate and a known over assignment: arbitrary-surface maps
and unknown crossing assignments are not silently declared plane diagrams.
No existing closed diagram or link trace API is replaced.
-/

@[expose] public section
namespace Neuna.Representations

open Neuna.Clean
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

/-- Forget the empty-boundary type wrapper. All source arrows and circle metadata survive. -/
def toTraceSource (S : Tangle n 0) : TraceSource n where
  diagram :=
    { toMap4 := S.toTangleMap.toMap4
      incoming := fun d => S.incoming (.inl d)
      consistent := ⟨fun d => by
        change S.incoming (.inl (S.toTangleMap.toMap4.edge d)) = !S.incoming (.inl d)
        rw [S.toTangleMap.to_map4_edge_inl]
        exact S.incoming_edge (.inl d), S.incoming_opposite⟩
      circles := S.circles }

/-- Admit a closed decorated source as a tangle. -/
def ofTraceSource (S : TraceSource n) : Tangle n 0 where
  toTangleMap := TangleMap.ofMap4 S.map
  incoming := Sum.elim S.incoming Fin.elim0
  incoming_edge := by
    intro d
    cases d with
    | inl d => exact S.consistent.1 d
    | inr b => exact Fin.elim0 b
  incoming_opposite := S.consistent.2
  circles := S.circles

/-- Adapt an existing oriented diagram to the zero-boundary tangle. -/
def ofOrientedDiagram (D : OrientedDiagram n) : Tangle n 0 :=
  ofTraceSource (TraceSource.ofOrientedDiagram D)

end Tangle

namespace TangleTrace
variable {n : ℕ} {S : Tangle n 0}

/-- View a zero-boundary tangle state through the established closed trace API. -/
def toClosedTrace (T : TangleTrace S) : LinkTrace S.toTraceSource := ⟨T.choice⟩

/-- Closed trace choices agree exactly, not just up to an equivalence relation. -/
@[simp] theorem to_closed_trace_choice (T : TangleTrace S) :
    T.toClosedTrace.choice = T.choice := rfl

/-- The original local pairing agrees with the existing closed-trace pairing. -/
@[simp] theorem to_closed_trace_local_pairing (T : TangleTrace S) (d : Dart n) :
    T.toClosedTrace.localPairing d = T.localPairing d := rfl

/-- Every original collision identity survives the closed-trace adapter unchanged. -/
@[simp] theorem to_closed_trace_collision_joints (T : TangleTrace S) :
    T.toClosedTrace.collisionJoints = T.collisionJoints := rfl

/-- The closed-trace adapter preserves total collision multiplicity literally. -/
@[simp] theorem to_closed_trace_collision_count (T : TangleTrace S) :
    T.toClosedTrace.collisionCount = T.collisionCount := rfl

/-- The signed turn at one visit: `+1` when the visit's departure port is one step up the port
rotation from its arrival port, `-1` one step down, and `0` when it is the opposite port, which is a
passage and turns nothing.

`incoming` locates the visit's arrival dart, so the sign does not depend on which of the two darts
of the visit it is read from. Summed over the visits of a circle it is that circle's turn total in
the port frame, which is a quantity of a disk (tangles); it is not a statement about a link, where
no side of the plane is given. -/
def turnSign (incoming : Dart n → Bool)
    (pair : Dart n → Dart n) (d : Dart n) : Int :=
  let i := if incoming d then d else pair d
  let o := pair i
  if o.2 = i.2 + 1 then 1
  else if o.2 = i.2 + 3 then -1
  else 0

end TangleTrace
end Neuna.Representations
