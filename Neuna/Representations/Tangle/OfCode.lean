/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.Tangle.Basic
public import Neuna.Representations.TangleCodeIO
public import Neuna.Representations.GaussDart.Basic

/-!
# Constructing tangle dart maps from code

A string is parsed and structurally checked before edges are assembled. A crossing's incoming
overpass is port zero, exactly as in the Gauss importer; ports zero and two are therefore over
at every imported crossing. Pass `fun _ => true` to readers requiring an over assignment.
Boundary labels run clockwise while boundary indices run counterclockwise, using the existing
`boundaryIndex` bridge. Primed arc words are reversed for assembly, recovering the inherited
orientation rather than treating their printed direction as the strand orientation.

Every returned `Tangle` contains a certified fixed-point-free edge involution and compatible
arrows on original interior and boundary darts. `parseDisk` also checks the capped Euler
certificate. Free circles and their decorations are retained separately from the dart wiring.
Decorated markers on closed words WITH crossings cannot be stored by `Tangle`; such inputs are
rejected explicitly instead of silently losing them. Crossing labels are imported in first-visit
order and become `Fin n` vertices; original external numbers are presentation coordinates.
-/

set_option linter.missingDocs true

@[expose] public section
namespace Neuna.Internal.TangleImport

open Neuna.Clean Neuna.Representations Neuna.CombinatorialMaps

/-- Locate a visit using the existing sign and overpass convention. -/
def visit (labels : List Nat) (e : Encounter) : Except String (Dart labels.length) :=
  match GaussDart.Gauss.locate labels e with
  | some d => .ok d
  | none => .error s!"unknown crossing {e.crossing}"

/-- An endpoint's marked boundary dart, with the clockwise-to-counterclockwise bridge. -/
def boundary (n m : Nat) (e : End) : Except String (TangleDart n m) :=
  let i := TangleCodeIO.boundaryIndex m e.label
  if h : i < 2 * m then .ok (.inr ⟨i, h⟩)
  else .error "boundary endpoint outside the declared tangle boundary"

/-- Edge list and incoming darts for one strand, following its actual orientation. -/
def strand (labels : List Nat) (m : Nat) (word : TangleStrand) :
    Except String (List (TangleDart labels.length m × TangleDart labels.length m) ×
      List (TangleDart labels.length m)) := do
  match word with
  | .closed mark vs =>
    if !vs.isEmpty && mark != Circle.unoriented then
      throw "a marked closed strand with crossings needs metadata not represented by Tangle"
    let ds ← vs.mapM (visit labels)
    return ((GaussDart.Gauss.wires ds).map fun (a, b) => (.inl a, .inl b),
      ds.map Sum.inl)
  | .arc a b vs =>
    let (start, finish, visits) := if a.primed then (b, a, vs.reverse) else (a, b, vs)
    let first ← boundary labels.length m start
    let last ← boundary labels.length m finish
    let ds ← visits.mapM (visit labels)
    let entries := first :: ds.map (fun d => Sum.inl (opposite d))
    let exits := ds.map Sum.inl ++ [last]
    return (entries.zip exits, ds.map Sum.inl ++ [last])

/-- Read either direction of a candidate edge table. Missing incidences remain fixed and fail
certification in `assemble`; they are never accepted as repaired edges. -/
def edge {n m : Nat} (pairs : List (TangleDart n m × TangleDart n m))
    (d : TangleDart n m) : TangleDart n m :=
  ((pairs.lookup d).orElse fun _ => (pairs.map Prod.swap).lookup d).getD d

/-- Certify a candidate table before constructing any model value. -/
def assemble {n m : Nat} (pairs : List (TangleDart n m × TangleDart n m))
    (arrows : List (TangleDart n m)) (circles : List Neuna.Clean.Circle) :
    Except String (Tangle n m) :=
  let wiring := edge pairs
  let incoming := fun d => arrows.contains d
  if h : (∀ d, wiring (wiring d) = d) ∧ (∀ d, wiring d ≠ d) ∧
      (∀ d, incoming (wiring d) = !incoming d) ∧
      (∀ d : Dart n, incoming (.inl (opposite d)) = !incoming (.inl d)) then
    return {
      edge := Function.Involutive.toPerm wiring h.1
      edge_involutive := h.1
      edge_no_fixed := h.2.1
      incoming := incoming
      incoming_edge := h.2.2.1
      incoming_opposite := h.2.2.2
      circles := circles
    }
  else throw "code does not determine a fixed-point-free oriented edge pairing"

end Neuna.Internal.TangleImport

namespace Neuna.Representations.Tangle

open Neuna.Clean

/-- Parse code into an actual oriented dart tangle; `n` crossings and `2m` endpoints are
computed from the input. Surface genus is unrestricted; use `parseDisk` for disk tangles. -/
def parse (text : String) : Except String (Σ n, Σ m, Tangle n m) := do
  let code ← parseTangleCode text
  let labels := ((TangleCodeIO.visitsOf code).map Encounter.crossing).eraseDups
  let m := (TangleCodeIO.endsOf code).length / 2
  let parts ← code.mapM (Neuna.Internal.TangleImport.strand labels m)
  let circles := code.filterMap fun
    | .closed c [] => some c
    | _ => none
  let tangle ← Neuna.Internal.TangleImport.assemble
    (parts.flatMap Prod.fst) (parts.flatMap Prod.snd) circles
  return ⟨labels.length, m, tangle⟩

/-- Return an oriented dart tangle only after checking its capped disk-planarity certificate.
Interlaced crossing-free boundary arcs, for example, are rejected. -/
def parseDisk (text : String) : Except String (Σ n, Σ m, Tangle n m) :=
  match parse text with
  | .error error => .error error
  | .ok ⟨n, m, tangle⟩ =>
    if tangle.toTangleMap.IsDiskPlanar then .ok ⟨n, m, tangle⟩
    else .error "tangle code determines a nonplanar capped rotation map"

/-- The over assignment the importer installs: at every imported crossing the incoming overpass is
interior port zero, so ports zero and two are over. `Tangle` stores no over/under data, so readers
that need an assignment (`signOf`, `toCode`) take this one for an imported tangle. -/
def importedOverChoice {n : Nat} : Fin n → Bool := fun _ => true

/-- A one-line description of a loaded tangle: its dimensions, not its code. -/
def summary {n m : Nat} (T : Tangle n m) : String :=
  s!"Tangle: {n} crossings, {2 * m} boundary ends, " ++
    s!"{4 * n + 2 * m} darts, {T.freeCircles} free circles"

/-- Successful disk import supplies the source's capped Euler certificate. This is the existing
finite disk-admissibility predicate, not an analytic embedding or a nesting theorem. -/
theorem parseDisk_isDiskPlanar {text : String} {p : Σ n, Σ m, Tangle n m}
    (h : parseDisk text = .ok p) : p.2.2.toTangleMap.IsDiskPlanar := by
  cases hr : parse text with
  | error error => simp [parseDisk, hr] at h
  | ok data =>
    obtain ⟨n, m, tangle⟩ := data
    by_cases hp : tangle.toTangleMap.IsDiskPlanar
    · have he : (⟨n, m, tangle⟩ : Σ n, Σ m, Tangle n m) = p := by
        simpa [parseDisk, hr, hp] using h
      cases he
      exact hp
    · simp [parseDisk, hr, hp] at h

end Neuna.Representations.Tangle
