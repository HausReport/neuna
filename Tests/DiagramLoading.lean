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
public meta import Neuna.Representations.OrientedDiagramIO
public meta import Neuna.Representations.Tangle.OfCode
public meta import Neuna.Representations.Tangle.ToCode

/-! String-to-model regressions: certified wiring, arrows, markers and surface rejection. -/

@[expose] public section

-- These commands intentionally exercise parser and constructor execution.
set_option linter.hashCommand false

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

end Tests.DiagramLoading

-- A closing bracket on a crossed component must not invent a free circle.
#guard match Neuna.Representations.parseDirectedCode "[O1+U1+]" with
  | .ok d => d.dirs.isEmpty
  | .error _ => false
#guard !(Neuna.Representations.parseDirectedCode "[O1+U1++]").isOk
