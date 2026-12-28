/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.GaussCodeIO
public import Neuna.Representations.GaussDart
public import Neuna.CombinatorialMaps.Euler
public import Neuna.CombinatorialMaps.GraphSearch

/-!
# Constructing oriented dart diagrams from strings

Parsing is followed by the existing certified Gauss importer. The returned value contains a
`Map4`, compatible incoming arrows and the supplied free-circle decorations, rather than a raw
code or a traversal presentation. Crossing count is packaged because it is determined by input.
`parse` allows arbitrary orientable surfaces; `parsePlane` additionally checks componentwise
Euler equality using the executable graph search. Neither function records circle nesting.
The default exterior representative is the departing dart at the first written crossing
occurrence, skipping crossing-free components; its face orbit is on the directed edge's
left. A crossing-free input has no representative. Reassignment is diagram metadata and
does not introduce any new Gauss-code syntax.
-/

@[expose] public section
namespace Neuna.Clean.OrientedDiagram

open Neuna.Representations Neuna.CombinatorialMaps

/-- Parse and certify the edge pairing and source arrows, retaining free-circle decorations
and selecting the left face at the first written departure from a crossing.
Failure returns a diagnostic and no partial diagram. Planarity is checked by `parsePlane`. -/
def parse (text : String) : Except String (Σ n, OrientedDiagram n) := do
  let written ← Internal.parseDirectedCodeInOrder text
  let code := { written with diagram := normalize written.diagram }
  match GaussDart.DirectedDiagram.toOrientedDiagram? code with
  | none => throw "Gauss code did not determine consistent oriented dart wiring"
  | some based =>
    -- Keep the existing normalized map and crossing numbering, but locate the first
    -- written encounter by its retained original label before choosing its departure.
    let exterior := (encounters written.diagram).head?.bind fun e =>
      ((List.finRange based.n).find? fun v => based.label v == e.crossing).map fun v =>
        opposite (v, GaussDart.Gauss.port e)
    return ⟨based.n, { based.diagram with exteriorDart := exterior }⟩

/-- Construct a diagram only when its occupied ribbon graph has componentwise genus zero.
This tests the finite combinatorial embedding, not nesting of separate circles. -/
def parsePlane (text : String) : Except String (Σ n, OrientedDiagram n) :=
  match parse text with
  | .error error => .error error
  | .ok ⟨n, diagram⟩ =>
    if faceCount diagram.toMap4 = n + 2 * graphCount diagram.toMap4 then
      .ok ⟨n, diagram⟩
    else .error "Gauss code determines a nonplanar rotation map"

/-- A one-line description of a loaded diagram: its dimensions, not its code. -/
def summary {n : Nat} (D : OrientedDiagram n) : String :=
  s!"OrientedDiagram: {n} crossings, {4 * n} darts, {D.freeCircleTotal} free circles"

/-- Successful plane import supplies the mathematical componentwise Euler certificate, not just
an executable flag. This says nothing about geometric circle nesting. -/
theorem parsePlane_isPlanar {text : String} {p : Σ n, OrientedDiagram n}
    (h : parsePlane text = .ok p) : IsPlanar p.2.toMap4 := by
  cases hr : parse text with
  | error error => simp [parsePlane, hr] at h
  | ok data =>
    obtain ⟨n, diagram⟩ := data
    by_cases hp : faceCount diagram.toMap4 = n + 2 * graphCount diagram.toMap4
    · have he : (⟨n, diagram⟩ : Σ n, OrientedDiagram n) = p := by
        simpa [parsePlane, hr, hp] using h
      cases he
      rw [isPlanar_iff_faceCount]
      simpa only [graphCount_eq] using hp
    · simp [parsePlane, hr, hp] at h

end Neuna.Clean.OrientedDiagram
