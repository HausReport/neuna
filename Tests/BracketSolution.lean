/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Bracket.BracketSolution
public import Neuna.Knots
public import Examples.BracketSolutions
public meta import Neuna.Bracket.BracketSolution
public meta import Neuna.Knots
public meta import Examples.BracketSolutions

/-! # Pedagogical trace regressions

These runtime checks compare every intermediate value with the existing exact
calculator. They are finite regressions, not general rewrite-soundness proofs.
-/

set_option linter.hashCommand false
@[expose] public section
namespace Tests.BracketSolution
open Neuna
open Neuna.Representations Neuna.Bracket Neuna.Metrics Neuna.Algebra

/-- All displayed rows preserve the independently calculated bracket value. -/
def rowsAgree (diagram : Diagram) : Bool :=
  match bracketSolution? diagram, kauffmanBracket? diagram with
  | .ok trace, .ok expected =>
    trace.polynomial == expected && trace.solution.rows.all fun row =>
      match row.expression.evaluate? (fun state => kauffmanBracket? state.diagram) with
      | .ok actual => actual == expected
      | .error _ => false
  | _, _ => false

#guard [unknot, unlink 3, hopf, trefoilRight, trefoilLeft,
  Examples.BracketSolutions.positiveCurl,
  [[⟨1, .over, .negative⟩, ⟨1, .under, .negative⟩]]].all rowsAgree

/-- Extract rule order independently of the displayed English descriptions. -/
def rules (diagram : Diagram) : List BracketSolutionRule :=
  match bracketSolution? diagram with
  | .ok trace => trace.solution.rows.map (·.reason.rule)
  | .error _ => []

#guard rules (unlink 3) == [.input, .removeCircle, .removeCircle, .unknot,
  .simplifyIdentities, .substituteDelta, .distribute, .collect]
#guard (rules Examples.BracketSolutions.positiveCurl).take 5 ==
  [.input, .smooth 1, .removeCircle, .unknot, .unknot]
#guard (bracketSolution? []).toOption.isNone
#guard (bracketSolution? [[⟨1, .over, .positive⟩]]).toOption.isNone
#guard (bracketStateSolution? ⟨Examples.BracketSolutions.positiveCurl, 0⟩).toOption.isNone
#guard (BracketExpression.bracket ⟨unknot, 0⟩).evaluate?.toOption.isNone
#guard (BracketExpression.bracket ⟨[], 0⟩).toLatex.toOption.isNone
#guard (BracketSolutionInternal.resolve? (.integer 1) 0 []).toOption.isNone

#guard (BracketExpression.power (.aPower 2) 3).toLatex.toOption ==
  some "\\left(A^{2}\\right)^{3}"
#guard (BracketExpression.neg (.integer (-2))).toLatex.toOption ==
  some "-\\left(-2\\right)"
#guard (BracketExpression.mul .delta (.add (.aPower 1) (.integer 2))).toLatex.toOption ==
  some "d \\cdot \\left(A + 2\\right)"

#guard (BracketExpression.mul (.aPower (-1)) .delta).toLatex.toOption ==
  some "A^{-1} \\cdot d"
#guard (BracketExpression.mul .delta (.integer 2)).toLatex.toOption ==
  some "d \\cdot 2"

/-- A non-knot solution checks generic reuse and Markdown cell escaping. -/
def generic : Solution String String := ⟨[⟨"a|b", "line1\nline2", ""⟩]⟩
#guard (generic.toMarkdown (fun _ x => .ok x) id).toOption ==
  some "| Current expression | Explanation |\n| --- | --- |\n| a\\|b | line1<br>line2 |"
#guard (generic.toMarkdown (fun _ _ => .error "cannot render") id).toOption.isNone

/-- The location metadata selects precisely one atom, preserving its context. -/
def oneSelected (before : BracketExpression)
    (row : SolutionRow BracketExpression BracketExplanation) : Bool :=
  let rec replaceAt (expression : BracketExpression) (path : List Nat) :
      Option BracketExpression := do
    match path, expression with
    | [], .bracket state =>
      return (← (BracketSolutionInternal.rewriteAtom? state).toOption).expression
    | 0 :: rest, .add a b => return .add (← replaceAt a rest) b
    | 1 :: rest, .add a b => return .add a (← replaceAt b rest)
    | 0 :: rest, .mul a b => return .mul (← replaceAt a rest) b
    | 1 :: rest, .mul a b => return .mul a (← replaceAt b rest)
    | 0 :: rest, .neg a => return .neg (← replaceAt a rest)
    | 0 :: rest, .power a n => return .power (← replaceAt a rest) n
    | _, _ => none
  match row.reason.rule with
  | .unknot | .removeCircle | .smooth _ =>
    replaceAt before row.reason.path == some row.expression
  | _ => true

/-- Check each consecutive row's recorded single-bracket location. -/
def locationsAgree (diagram : Diagram) : Bool :=
  match bracketSolution? diagram with
  | .error _ => false
  | .ok trace => (trace.solution.rows.zip trace.solution.rows.tail).all fun (a, b) =>
      oneSelected a.expression b

#guard [unknot, unlink 3, hopf, trefoilRight, trefoilLeft].all locationsAgree

/-- Sparse labels and a historical ceiling survive every bracket rewrite. -/
def historyPreserved : Bool :=
  let diagram : Diagram := [[⟨7, .over, .positive⟩, ⟨7, .under, .positive⟩]]
  match bracketStateSolution? ⟨diagram, 42⟩ with
  | .error _ => false
  | .ok trace =>
    let rec ceilings (expression : BracketExpression) : Bool :=
      match expression with
      | .bracket state => state.maxLabelUsed == 42
      | .add a b | .mul a b => ceilings a && ceilings b
      | .neg a | .power a _ => ceilings a
      | _ => true
    trace.solution.rows.all (fun row => ceilings row.expression) &&
      (trace.solution.rows[1]?).map (·.reason.rule) == some (.smooth 7)

#guard historyPreserved
#guard (BracketSolutionInternal.rewriteAtom? ⟨hopf, 2⟩).toOption.map
  (·.explanation.rule) == some (.smooth 1)

/-- Distribution and d substitution preserve value without prematurely collecting. -/
def algebraStagesAgree : Bool :=
  let expression := BracketExpression.power (.add .delta (.aPower (-1))) 3
  let expected := expression.evaluate?.toOption
  expression.substituteDelta.evaluate?.toOption == expected &&
    expression.substituteDelta.expand.evaluate?.toOption == expected &&
    !expression.substituteDelta.hasDelta

#guard algebraStagesAgree

#guard Examples.BracketSolutions.positiveCurlMarkdown.toOption.any fun markdown =>
  markdown.endsWith "| $= -A^{3}$ | Multiply powers of A and collect like terms |" &&
    (markdown.splitOn "\n").length == 11 &&
    (markdown.splitOn "Rule 3:").length == 2

end Tests.BracketSolution
