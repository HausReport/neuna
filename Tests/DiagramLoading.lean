/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.IO.DiagramCatalog
public import Neuna.Representations.OrientedDiagramIO
public import Neuna.Representations.Tangle.OfCode
public import Neuna.Representations.Tangle.ToCode
public meta import Neuna.IO.DiagramCatalog
public meta import Neuna.Representations.OrientedDiagramIO
public meta import Neuna.Representations.Tangle.OfCode
public meta import Neuna.Representations.Tangle.ToCode

/-! String-to-model regressions: certified wiring, arrows, markers and surface rejection. -/

@[expose] public section

-- These commands intentionally exercise parser and constructor execution.

namespace Tests.DiagramLoading
open Neuna.Clean Neuna.Representations Neuna.CombinatorialMaps

#guard match OrientedDiagram.parsePlane "[O1+U2+O3+U1+O2+U3+]" with
  | .ok ⟨n, d⟩ => n == 3 && d.freeCircleTotal == 0 && faceCount d.toMap4 == 5
  | .error _ => false

#guard match OrientedDiagram.parsePlane "[[+],[-]]" with
  | .ok ⟨n, d⟩ => n == 0 && d.circles == [Circle.positive, Circle.negative]
  | .error _ => false

#guard !(OrientedDiagram.parse "[O1+O1+]").isOk
#guard (OrientedDiagram.parse "[O1+O2+U1+U2+]").isOk
#guard !(OrientedDiagram.parsePlane "[O1+O2+U1+U2+]").isOk

/-! ## Default and reassigned local exterior faces -/

-- Skip the empty component. The first encounter is incoming under-port 3, so
-- departure is port 1. Clockwise rotation after edge traversal fixes that dart:
-- its singleton orbit is the left face, whereas departure at port 2 sees {0,2}.
#guard match OrientedDiagram.parse "[[],[U1+O1+]]" with
  | .ok ⟨1, d⟩ =>
    let reassigned := d.withExteriorDart (0, 2)
    d.incoming (0, 3) && !d.incoming (0, 1) &&
      d.exteriorDart == some (0, 1) &&
      d.exteriorFace == some ({(0, 1)} : Finset (Dart 1)) &&
      reassigned.exteriorDart == some (0, 2) &&
      reassigned.exteriorFace == some ({(0, 0), (0, 2)} : Finset (Dart 1)) &&
      reassigned.circles == [Circle.unoriented]
  | _ => false

-- Changing the written starting occurrence changes the default on the same curl.
#guard match OrientedDiagram.parse "[O1+U1+]" with
  | .ok ⟨1, d⟩ => d.exteriorDart == some (0, 2)
  | _ => false

-- A directly constructed diagram uses its deterministic departing port-0 passage.
#guard GaussDart.positiveCurl.exteriorDart == some (0, 2)

-- No original dart exists on a crossing-free diagram, even with decorated circles.
#guard match OrientedDiagram.parse "[[+],[-]]" with
  | .ok ⟨0, d⟩ => d.exteriorDart.isNone && d.exteriorFace.isNone
  | _ => false

#guard match Tangle.parseDisk "[[ab]]" with
  | .ok ⟨n, m, t⟩ => n == 0 && m == 1 && t.freeCircles == 0
  | .error _ => false

#guard match Tangle.parseDisk "[[ab],[+],[-]]" with
  | .ok ⟨n, m, t⟩ => n == 0 && m == 1 && t.circles == [Circle.positive, Circle.negative]
  | .error _ => false

/-- Endpoint directions and edge involution are present in the imported object itself. -/
def arcWiringCheck : Bool :=
  match Tangle.parse "[[ab]]" with
  | .ok ⟨0, 1, t⟩ =>
    t.edge (.inr 0) == .inr 1 && !t.incoming (.inr 0) && t.incoming (.inr 1)
  | _ => false

example : arcWiringCheck = true := by decide +kernel

/-- Reversing the arc's inherited orientation reverses the boundary arrows. -/
def reversedArcCheck : Bool :=
  match Tangle.parse "[[a'b']]" with
  | .ok ⟨0, 1, t⟩ => t.incoming (.inr 0) && !t.incoming (.inr 1)
  | _ => false

example : reversedArcCheck = true := by decide +kernel

/-- Re-export imported model data, never the input string, for a small round-trip check. -/
def exportsAs (input expected : String) : Bool :=
  match Tangle.parseDisk input with
  | .ok ⟨_, _, t⟩ => printTangleCode (toCode t (fun _ => true)) == expected
  | .error _ => false

#guard exportsAs "[[aO1+U1+b]]" "[[aO1+U1+b]]"
#guard exportsAs "[[a'O1+U1+b']]" "[[a'O1+U1+b']]"
#guard exportsAs "[[a'O1+O2-d'],[bU1+O3+e],[c'U2-U3+f']]"
  "[[a'O1+O2-d'],[bU1+O3+e],[c'U2-U3+f']]"
#guard exportsAs "[[ab],[+]]" "[[ab],[+]]"
#guard (Tangle.parse "[[ac],[bd]]").isOk
#guard !(Tangle.parseDisk "[[ac],[bd]]").isOk
#guard !(Tangle.parse "[[ab],[ac]]").isOk
#guard !(Tangle.parse "[[aO1+b]]").isOk
#guard !(Tangle.parse "[[+O1+U1+]]").isOk

/-! ## The shipped catalogs, loaded by name

A client names an entry and nothing else: the catalog path and its section are the library's
constants. These are the loader contract, so they are checked against the files the library ships.
Run from the repository root, as `lake test` does. -/

/-- The shipped tangle catalog exists and its `omega_3a_left` entry loads by name. -/
def checkTangleCatalog : IO Unit := do
  let path := Neuna.IO.DiagramCatalog.defaultTangleCatalog
  unless ← System.FilePath.pathExists path do
    throw (IO.userError s!"shipped tangle catalog missing: {path}")
  match ← Neuna.IO.DiagramCatalog.loadTangle "omega_3a_left" with
  | .ok ⟨n, m, _⟩ =>
    unless n == 3 && m == 3 do
      throw (IO.userError s!"omega_3a_left: expected 3 crossings and 3 arcs, got {n}, {m}")
  | .error error => throw (IO.userError error)

/-- The shipped link catalog exists and its `3at_1` entry loads by name. -/
def checkLinkCatalog : IO Unit := do
  let path := Neuna.IO.DiagramCatalog.defaultLinkCatalog
  unless ← System.FilePath.pathExists path do
    throw (IO.userError s!"shipped link catalog missing: {path}")
  match ← Neuna.IO.DiagramCatalog.loadLink "3at_1" with
  | .ok ⟨n, _⟩ =>
    unless n == 3 do
      throw (IO.userError s!"3at_1: expected 3 crossings, got {n}")
  | .error error => throw (IO.userError error)

/-- A name the catalog does not have is an error value that names what it does have. -/
def checkMissingName : IO Unit := do
  match ← Neuna.IO.DiagramCatalog.loadTangle "no_such_entry" with
  | .ok _ => throw (IO.userError "an absent tangle name was accepted")
  | .error error =>
    unless (error.splitOn "omega_3a_left").length > 1 do
      throw (IO.userError s!"not-found message does not list entries: {error}")

#eval checkTangleCatalog
#eval checkLinkCatalog
#eval checkMissingName

end Tests.DiagramLoading
