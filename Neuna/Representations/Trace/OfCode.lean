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

The source carries no over/under field: the importer puts the overpass on ports 0 and 2, so the
per-encounter over/under information lives in the code and in the port assignment.

## Convention: the imported over assignment

The importer puts every overpass on ports `0` and `2`. That fixes `Tangle.importedOverChoice` —
which port of each crossing is over — so `A` and `B` at an imported crossing are read off its over
strand, not chosen by a global letter convention. A tree built on another source can therefore be
compared with an imported one only after the two agree on their over ports; the letters alone do
not identify a smoothing.
-/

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
