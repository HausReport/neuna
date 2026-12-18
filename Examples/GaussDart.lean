/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.GaussDart.Basic
public import Neuna.Knots
import Neuna.CombinatorialMaps.Face
meta import Neuna.Representations.GaussDart.Basic
meta import Neuna.Knots
meta import Neuna.CombinatorialMaps.Face

/-!
# Regression checks for Gauss code and dart conversion
-/

namespace Examples.GaussDart

open Neuna.CombinatorialMaps

open Neuna Neuna.Representations Neuna.Representations.GaussDart

/-- Check the based round trip, the number of crossings, strands and faces,
and structural validity after forgetting the original coordinates. -/
public def checkImport (D : Diagram) (vertices strands faces : ℕ) : Bool :=
  match fromGaussCode D with
  | none => false
  | some B =>
    B.toGaussCode == D && B.n == vertices && B.diagram.componentCount == strands &&
    faceCount B.diagram.toMap4 == faces && wellFormedCheck (toGaussCode B.diagram)

-- These executable checks use the interpreter to evaluate finite dart permutations.
set_option linter.hashCommand false
#guard checkImport trefoilRight 3 1 5
#guard checkImport trefoilLeft 3 1 5
#guard checkImport hopf 2 2 4
#guard checkImport unknot 0 1 0
#guard checkImport (unlink 3) 0 3 0

private def sparse : Diagram :=
  [[], [⟨42, .under, .negative⟩, ⟨42, .over, .negative⟩], []]

#guard checkImport sparse 1 3 3
#guard (fromGaussCode []).isNone
#guard (fromGaussCode [[⟨1, .over, .positive⟩]]).isNone
#guard (fromGaussCode [[⟨0, .over, .positive⟩, ⟨0, .under, .positive⟩]]).isNone
#guard (fromGaussCode [[⟨1, .over, .positive⟩, ⟨1, .under, .negative⟩]]).isNone


end Examples.GaussDart
