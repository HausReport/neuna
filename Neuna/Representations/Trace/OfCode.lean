/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.GaussDart
public import Neuna.Representations.Trace.Link

/-!
# Link trace sources from signed Gauss codes

The missing direction of `Neuna.Representations.GaussDart`: a signed Gauss code that the importer
accepts becomes a `TraceSource`, so trace-level work — collision counts, strand counts, and FRED's
smoothing trees — can start from a code instead of a hand-written dart table.

Nothing is re-derived here. `fromGaussCode` already certifies the two-element label fibers, the
local port assignment, the cyclic wiring, the arrow law on both original edges and opposite ports,
and the exact reconstruction of the code; `TraceSource.ofOrientedDiagram` already reads an
`OrientedDiagram` at the trace layer. This module composes the two and records when the composite
succeeds.

Failure behaviour is the importer's, not a new one: `none` means the code is not well formed. No
partial source is returned and no table is repaired silently. `ofDiagram_some_iff` states the two
notions coincide, so callers can prove success from `WellFormed` instead of computing.

The imported source's `«over»` bit is the importer's canonical `some (fun _ => true)`; the
per-encounter over/under information lives in the code and in the ports, not in this field.

## Convention: `A` and `B` are a global choice

The importer's canonical port assignment is not the one the hand-written trefoil fixture
(`Tests/LinkTrace/Trefoil`) uses. On the right trefoil, every node of the imported tree agrees with
that fixture's expectations after exchanging `A` and `B` at every crossing: 14 of the 15 nodes are
comparable, and the node the fixture omits is the collision-free state. So the two trees are
related by the same global colour swap that `docs/tangles.md` records for channel markers, not by
an identity, and comparing an imported tree against that fixture means exchanging `A` and `B`.
-/

set_option linter.missingDocs true

@[expose] public section

namespace Neuna.Representations

open Neuna.Clean

/-- The certified diagram behind an imported code, read at the trace layer. -/
def GaussDart.BasedDiagram.toTraceSource (B : GaussDart.BasedDiagram) : TraceSource B.n :=
  TraceSource.ofOrientedDiagram B.diagram

/-- Build a link trace source from a signed Gauss code, when the code is well formed. -/
def TraceSource.ofDiagram (D : Diagram) : Option (Σ n, TraceSource n) :=
  (GaussDart.fromGaussCode D).map fun B => ⟨B.n, B.toTraceSource⟩

/-- A successful import is a well-formed code. -/
theorem TraceSource.ofDiagram_sound {D : Diagram} {p : Σ n, TraceSource n}
    (h : TraceSource.ofDiagram D = some p) : WellFormed D := by
  cases hF : GaussDart.fromGaussCode D with
  | none => simp [TraceSource.ofDiagram, hF] at h
  | some B => exact (GaussDart.fromGaussCode_iff D).mp ⟨B, hF⟩

/-- Every well-formed code imports: success follows from `WellFormed` without computing. -/
theorem TraceSource.ofDiagram_exists_of_wellFormed {D : Diagram} (hw : WellFormed D) :
    ∃ p : Σ n, TraceSource n, TraceSource.ofDiagram D = some p := by
  obtain ⟨B, hB⟩ := (GaussDart.fromGaussCode_iff D).mpr hw
  exact ⟨⟨B.n, B.toTraceSource⟩, by simp [TraceSource.ofDiagram, hB]⟩

/-- The bridge succeeds exactly on the codes the importer accepts. -/
theorem TraceSource.ofDiagram_some_iff (D : Diagram) :
    (∃ p : Σ n, TraceSource n, TraceSource.ofDiagram D = some p) ↔ WellFormed D :=
  ⟨fun ⟨_p, h⟩ => TraceSource.ofDiagram_sound h,
    TraceSource.ofDiagram_exists_of_wellFormed⟩

end Neuna.Representations
