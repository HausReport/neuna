/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Solution
public import Neuna.Bracket.BracketExpression

/-!
# One-bracket-at-a-time pedagogical bracket solutions

Each bracket-rule row rewrites exactly the leftmost remaining bracket atom.
Within that bracket, evaluate a single empty circle (rule 1), remove one extra
empty component (rule 2), or smooth the smallest present label (rule 3), in that
priority order. Existing products and nested sums retain their grouping.

Once no brackets remain, identity simplification, substitution of d, distribution,
and Laurent collection are separately labelled whole-expression stages. The
input-derived rewrite budget bounds this exponential demonstration and fails
explicitly if exhausted; no partial trace is returned on failure.

Rows retain diagram states, including ceilings, and structured explanations.
They are teaching records, not machine-verified proofs of rewrite soundness or
geometric invariance. Markdown presentation is separate from trace generation.
-/

set_option linter.missingDocs true

@[expose] public section

namespace Neuna.Bracket
open Neuna.Representations Neuna.Metrics Neuna.Algebra

/-- Named teaching rules, with the chosen crossing recorded for smoothing. -/
inductive BracketSolutionRule where
  /-- Initial normalized input, before any bracket rule. -/
  | input
  /-- Replace one bracket of a single crossing-free circle with one. -/
  | unknot
  /-- Remove exactly one additional empty component, introducing one factor d. -/
  | removeCircle
  /--
  Expand exactly one bracket at the specified crossing as A times A-smoothing plus A^-1
  times B.
  -/
  | smooth (label : Nat)
  /-- Remove arithmetic zero/unit factors without distributing or collecting. -/
  | simplifyIdentities
  /-- Replace symbolic d everywhere by its defining Laurent expression. -/
  | substituteDelta
  /-- Distribute products and nonnegative powers over sums. -/
  | distribute
  /-- Multiply integer/A-power factors and collect equal Laurent exponents. -/
  | collect
  deriving Repr, DecidableEq

/-- A structured explanation independent of its English or Markdown rendering. -/
structure BracketExplanation where
  /-- Mathematical operation used for this row. -/
  rule : BracketSolutionRule
  /-- Selected bracket's one-based position before the step; zero for non-bracket stages. -/
  bracketNumber : Nat := 0
  /-- Path to the selected atom: 0/1 for left/right and 0 for a unary child. -/
  path : List Nat := []
  deriving Repr, DecidableEq

/-- Result of changing one selected bracket while retaining its surrounding syntax. -/
structure BracketRewrite where
  /-- Complete expression after the single bracket operation. -/
  expression : BracketExpression
  /-- Rule, location, and ordinal of the changed bracket. -/
  explanation : BracketExplanation
  deriving Repr, DecidableEq

namespace BracketSolutionInternal

/-- Delete only the first empty component, preserving every other component's order. -/
def removeFirstCircle : Diagram → Option Diagram
  | [] => none
  | [] :: rest => some rest
  | c :: rest => (removeFirstCircle rest).map (c :: ·)

/--
Rewrite a valid bracket atom once, preserving history even after its largest label
disappears.
-/
def rewriteAtom? (state : DiagramState) : Except String BracketRewrite := do
  unless stateWellFormedCheck state do throw "cannot demonstrate an invalid diagram state"
  if state.diagram == [[]] then
    return ⟨.integer 1, ⟨.unknot, 1, []⟩⟩
  if let some remaining := removeFirstCircle state.diagram then
    return ⟨.mul .delta (.bracket { state with diagram := remaining }),
      ⟨.removeCircle, 1, []⟩⟩
  let first :: rest := labels state.diagram |
    throw "nonterminal bracket unexpectedly has no crossing labels"
  let label := rest.foldl min first
  let some a := smoothState? state label .a |
    throw "A-smoothing failed during solution generation"
  let some b := smoothState? state label .b |
    throw "B-smoothing failed during solution generation"
  return ⟨.add (.mul (.aPower 1) (.bracket a)) (.mul (.aPower (-1)) (.bracket b)),
    ⟨.smooth label, 1, []⟩⟩

/-- Prefix a context path and count brackets skipped before the rewritten subtree. -/
def enter (rewrite : BracketRewrite) (direction skipped : Nat) : BracketExplanation :=
  { rewrite.explanation with
    path := direction :: rewrite.explanation.path
    bracketNumber := skipped + rewrite.explanation.bracketNumber }

/--
Depth-first, left-to-right search that rewrites one existing bracket only.
Fresh children produced by smoothing are not visited again within this call.
No algebraic distribution, d substitution, or term collection occurs here.
-/
def rewriteFirst? : BracketExpression → Except String (Option BracketRewrite)
  | .bracket state => do return some (← rewriteAtom? state)
  | .add a b => do
    if let some change ← rewriteFirst? a then
      return some ⟨.add change.expression b, enter change 0 0⟩
    if let some change ← rewriteFirst? b then
      return some ⟨.add a change.expression, enter change 1 a.bracketCount⟩
    return none
  | .mul a b => do
    if let some change ← rewriteFirst? a then
      return some ⟨.mul change.expression b, enter change 0 0⟩
    if let some change ← rewriteFirst? b then
      return some ⟨.mul a change.expression, enter change 1 a.bracketCount⟩
    return none
  | .neg a => do
    return (← rewriteFirst? a).map fun change =>
      ⟨.neg change.expression, enter change 0 0⟩
  | .power a n => do
    return (← rewriteFirst? a).map fun change =>
      ⟨.power change.expression n, enter change 0 0⟩
  | _ => .ok none

/--
Emit bracket-rule rows up to a finite input-derived budget. Budget exhaustion
is an error, never a silently truncated solution. The accumulated rows are
reversed for efficient construction and restored by the public generator.
-/
def resolve? (expression : BracketExpression) :
    Nat → List (SolutionRow BracketExpression BracketExplanation) →
      Except String (BracketExpression × List (SolutionRow BracketExpression BracketExplanation))
  | 0, _ => .error "bracket solution exceeded its input-derived rewrite budget"
  | fuel + 1, rows => do
    match ← rewriteFirst? expression with
    | none => return (expression, rows)
    | some change =>
      resolve? change.expression fuel (⟨change.expression, change.explanation, "="⟩ :: rows)

/--
Add a visible algebra row only when its expression differs structurally from the previous
row.
-/
def algebraRow (before after : BracketExpression) (rule : BracketSolutionRule)
    (rows : List (SolutionRow BracketExpression BracketExplanation)) :
    List (SolutionRow BracketExpression BracketExplanation) :=
  if before = after then rows else rows ++ [⟨after, ⟨rule, 0, []⟩, "="⟩]

end BracketSolutionInternal

/-- A displayed derivation together with its final exact Laurent polynomial. -/
structure BracketSolution where
  /-- Ordered teaching rows, initially a bracket and finally a collected polynomial expression. -/
  solution : Solution BracketExpression BracketExplanation
  /-- Final exact result, computed from the bracket-free expression. -/
  polynomial : SparseLaurent
  deriving Repr, DecidableEq

/--
Generate a complete teaching solution from a checked state, preserving its
ceiling. Initial cyclic starts are normalized for display. Every bracket-rule
row changes one bracket; subsequent algebra stages operate on the whole tree.
The conservative finite budget depends on crossing/component counts, not a
fixed arbitrary constant. Malformed input or any failed step returns an error.
-/
def bracketStateSolution? (state : DiagramState) : Except String BracketSolution := do
  unless stateWellFormedCheck state do throw "cannot demonstrate an invalid diagram state"
  let state := { state with diagram := normalize state.diagram }
  let n := (labels state.diagram).eraseDups.length
  let budget := 2 ^ (n + 1) * (n + state.diagram.length + 1) + 1
  let start := BracketExpression.bracket state
  let (resolved, reverseRows) ← BracketSolutionInternal.resolve? start budget
    [⟨start, ⟨.input, 0, []⟩, ""⟩]
  let rows := reverseRows.reverse
  let simplified := resolved.simplifyIdentities
  let rows := BracketSolutionInternal.algebraRow resolved simplified .simplifyIdentities rows
  let substituted := simplified.substituteDelta
  let rows := BracketSolutionInternal.algebraRow simplified substituted .substituteDelta rows
  let expanded := substituted.expand.simplifyIdentities
  let rows := BracketSolutionInternal.algebraRow substituted expanded .distribute rows
  let polynomial ← expanded.evaluate?
  let collected := BracketExpression.ofPolynomial polynomial
  let rows := BracketSolutionInternal.algebraRow expanded collected .collect rows
  return ⟨⟨rows⟩, polynomial⟩

/--
Generate a full solution for raw diagram input, initializing the ceiling from present
labels.
-/
def bracketSolution? (diagram : Diagram) : Except String BracketSolution :=
  bracketStateSolution? ⟨diagram, (labels diagram).foldl max 0⟩

/-- Convert a structured teaching reason to a concise human-readable explanation. -/
def BracketExplanation.format (reason : BracketExplanation) : String :=
  match reason.rule with
  | .input => "Input (cyclic starting points normalized)"
  | .unknot => "Rule 1: replace bracket " ++ toString reason.bracketNumber ++ " by 1"
  | .removeCircle => "Rule 2: remove one extra circle from bracket " ++
      toString reason.bracketNumber ++ "; multiply by d"
  | .smooth label => "Rule 3: smooth crossing " ++ toString label ++ " in bracket " ++
      toString reason.bracketNumber ++ "; coefficients A and A^(-1)"
  | .simplifyIdentities => "Simplify zero and unit factors"
  | .substituteDelta => "Substitute d = -A^2 - A^(-2)"
  | .distribute => "Distribute products and powers over sums"
  | .collect => "Multiply powers of A and collect like terms"

/--
Render a generated solution as a two-column Markdown table with inline LaTeX.
The renderer also accepts manually constructed solutions, returning an error
if an expression contains an invalid diagram state. It does not check steps.
-/
def BracketSolution.toMarkdown (trace : BracketSolution) : Except String String :=
  trace.solution.toMarkdown
    (fun relation expression => do
      let text ← expression.toLatex
      return "$" ++ (if relation.isEmpty then "" else relation ++ " ") ++ text ++ "$")
    BracketExplanation.format

end Neuna.Bracket
