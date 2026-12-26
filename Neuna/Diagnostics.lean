/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.GaussDart.Basic
public import Neuna.CombinatorialMaps.GraphSearch
public import Neuna.Representations.GaussCodeIO
public import Neuna.Metrics.JonesPolynomial



/-!
# Diagnostic reports for oriented diagrams

The map supplies the combinatorics. Neuna computes the bracket once and
derives Jones by writhe normalization. Its printer rotates component starts.
No classical realizability test is imposed.
-/

open Neuna.Clean

@[expose] public section

namespace Neuna

open Neuna.CombinatorialMaps

open Neuna.Representations Neuna.Representations.GaussDart

structure Invariants where
  writhe : ℤ
  bracket : Neuna.Algebra.SparseLaurent
  jones : Neuna.Metrics.JonesPolynomial

def Invariants.compute (code : Neuna.Representations.Diagram) : Except String Invariants := do
  let w := Neuna.Metrics.writhe code
  let bracket ← Neuna.Metrics.kauffmanBracket? code
  let jones ← Neuna.Metrics.jonesFromNormalized? (Neuna.Metrics.normalizeBracket w bracket)
  return ⟨w, bracket, jones⟩

def Clean.OrientedDiagram.invariants (D : OrientedDiagram n) : Except String Invariants :=
  Invariants.compute (toGaussCode D)

def Diagnostics.fieldLine (name value : String) : String :=
  name ++ ":" ++ String.ofList (List.replicate (22 - name.length) ' ') ++ value

def Diagnostics.report (title : String) (D : OrientedDiagram n)
    (code : Neuna.Representations.Diagram) :
    Except String String := do
  let text ← Neuna.Representations.printCode code
  let inv ← Invariants.compute code
  let M := D.toMap4
  return String.intercalate "\n" [
    title, "----------------------------",
    fieldLine "Vertices" (toString n),
    fieldLine "Edges" (toString (edgeCount M)),
    fieldLine "Faces" (toString (faceCount M)),
    fieldLine "Face degrees" (toString (faceDegreesSorted M)),
    fieldLine "Link components" (toString D.componentCount),
    fieldLine "Graph components" (toString (graphCount M)),
    fieldLine "Euler characteristic" (toString (eulerChar M)),
    fieldLine "Genus" (toString (genus M)),
    fieldLine "Writhe" (toString inv.writhe),
    fieldLine "Gauss code" text,
    fieldLine "Kauffman bracket" inv.bracket.format,
    fieldLine "Jones polynomial" inv.jones.format]

def Representations.OrientedDiagram.diagnostics (D : OrientedDiagram n) (title : String) :
    Except String String :=
  Diagnostics.report title D (toGaussCode D)

/-- Retain input labels and component ordering when starting from a Gauss code. -/
def diagnosticsFromGaussCode (title : String) (code : Neuna.Representations.Diagram) :
    Except String String := do
  unless Neuna.Representations.wellFormedCheck code do throw "Malformed signed Gauss code"
  let some B := fromGaussCode code | throw "Dart construction or reconstruction failed"
  Diagnostics.report title B.diagram B.toGaussCode

end Neuna
