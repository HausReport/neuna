module

public import QuadDart.Representations.Neuna
public import Neuna.Knots
import Neuna.CombinatorialMaps.Face
meta import QuadDart.Representations.Neuna
meta import Neuna.Knots
meta import Neuna.CombinatorialMaps.Face

/-!
# Regression checks for the Neuna adapter
-/

namespace QuadDart.Examples

open Neuna.CombinatorialMaps

open Neuna Representations

/-- Check the based round trip, the number of crossings, strands and faces,
and structural validity after forgetting the original coordinates. -/
public def checkImport (D : Diagram) (vertices strands faces : ℕ) : Bool :=
  match fromNeuna D with
  | none => false
  | some B =>
    B.toNeuna == D && B.n == vertices && B.diagram.componentCount == strands &&
    faceCount B.diagram.toMap4 == faces && wellFormedCheck (toNeuna B.diagram)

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
#guard (fromNeuna []).isNone
#guard (fromNeuna [[⟨1, .over, .positive⟩]]).isNone
#guard (fromNeuna [[⟨0, .over, .positive⟩, ⟨0, .under, .positive⟩]]).isNone
#guard (fromNeuna [[⟨1, .over, .positive⟩, ⟨1, .under, .negative⟩]]).isNone


end QuadDart.Examples
