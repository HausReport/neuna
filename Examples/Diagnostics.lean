/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Diagnostics
public import Neuna.Representations.GaussDart.Handedness
public import Neuna.Knots

meta import Neuna.Diagnostics
meta import Neuna.Representations.GaussDart.Handedness
meta import Neuna.Knots

/-!
# Diagnostics for independent curls and the Neuna catalog
-/

open Neuna.Clean

namespace Examples.Diagnostics

open Neuna.CombinatorialMaps

open Neuna Neuna.Representations Neuna.Representations.GaussDart

public def catalog : List (String × Diagram) :=
  [("Right-handed trefoil", trefoilRight), ("Left-handed trefoil", trefoilLeft),
   ("Hopf link", hopf), ("Unknot", unknot), ("Three-component unlink", unlink 3)]

private def values (D : OrientedDiagram n) : Option (ℤ × String × String) := do
  let inv ← D.invariants.toOption
  return (inv.writhe, inv.bracket.format, inv.jones.format)

-- Run concrete polynomial examples through Neuna's executable evaluator.
set_option linter.hashCommand false

#guard values positiveCurl == some (1, "-A^(3)", "1")
#guard values negativeCurl == some (-1, "-A^(-3)", "1")
#guard graphCount (adjacentAMap 2) == 2 && genus (adjacentAMap 2) == 0
#guard graphCount (oppositeMap 2) == 2 && genus (oppositeMap 2) == 2
#guard graphCount (oppositeMap 0) == 0 && genus (oppositeMap 0) == 0
#guard catalog.all (fun p => (diagnosticsFromGaussCode p.1 p.2).isOk)
#guard (diagnosticsFromGaussCode "Empty" []).isOk == false

/-- Compare the imported wiring and orientation directly with the hand-wired curl. -/
private def matchesCurl (s : Sign) (expected : OrientedDiagram 1) : Bool := Id.run do
  let some B := fromGaussCode [[⟨1, .over, s⟩, ⟨1, .under, s⟩]] | return false
  if h : B.n = 1 then
    let D : OrientedDiagram 1 := h ▸ B.diagram
    return decide (∀ d : Dart 1, D.edge d = expected.edge d ∧
      D.incoming d = expected.incoming d ∧ D.over d.1 = expected.over d.1)
  return false

#guard matchesCurl .positive positiveCurl
#guard matchesCurl .negative negativeCurl

end Examples.Diagnostics
