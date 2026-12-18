/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Metrics.KauffmanBracket
public import Neuna.Representations.GaussCodeIO

/-!
# Small symbolic vocabulary for displayed bracket calculations

Expressions retain their tree structure, including nested sums and products.
Atoms are integers, signed powers of A, symbolic d, and brackets of diagram
states. Unary negation and nonnegative expression powers complete the vocabulary;
parentheses are supplied by the renderer. There is no text parser, division, or
negative power of an arbitrary symbolic expression.

Smoothing, substitution of d, distribution, identity simplification, and Laurent
collection are separate operations. This pedagogical syntax carries no claim of
formal rewrite soundness or geometric knot invariance.
-/

set_option linter.missingDocs true

@[expose] public section

namespace Neuna.Bracket
open Neuna.Representations Neuna.Metrics Neuna.Algebra

/-- Symbolic bracket algebra retaining the intermediate grouping needed for teaching. -/
inductive BracketExpression where
  /-- An exact integer coefficient or constant. -/
  | integer (value : Int)
  /-- An integer power of A, including negative powers. -/
  | aPower (exponent : Int)
  /-- The unevaluated additional-circle factor d. -/
  | delta
  /-- An unevaluated diagram bracket, retaining its allocation ceiling. -/
  | bracket (state : DiagramState)
  /-- Ordered addition, retaining both summands rather than collecting them. -/
  | add (left right : BracketExpression)
  /-- Ordered multiplication, retaining grouping rather than distributing. -/
  | mul (left right : BracketExpression)
  /-- Unary negation; subtraction is addition of a negated expression. -/
  | neg (body : BracketExpression)
  /-- A nonnegative power of a symbolic expression. -/
  | power (base : BracketExpression) (exponent : Nat)
  deriving Repr, DecidableEq

namespace BracketExpression

/--
Number of unevaluated bracket atoms, counting syntax occurrences rather than distinct
diagrams.
-/
def bracketCount : BracketExpression → Nat
  | .bracket _ => 1
  | .add a b | .mul a b => a.bracketCount + b.bracketCount
  | .neg a | .power a _ => a.bracketCount
  | _ => 0

/-- Whether symbolic d still occurs anywhere in the expression tree. -/
def hasDelta : BracketExpression → Bool
  | .delta => true
  | .add a b | .mul a b => a.hasDelta || b.hasDelta
  | .neg a | .power a _ => a.hasDelta
  | _ => false

/-- Assemble an ordered sum, using zero for an empty list without collecting coefficients. -/
def sum : List BracketExpression → BracketExpression
  | [] => .integer 0
  | [x] => x
  | x :: rest => .add x (sum rest)

/-- Convert one canonical Laurent term to a small symbolic expression with explicit sign. -/
def monomial (e c : Int) : BracketExpression :=
  let positive := if e = 0 then .integer (Int.ofNat c.natAbs) else
    if c.natAbs = 1 then .aPower e else .mul (.integer (Int.ofNat c.natAbs)) (.aPower e)
  if c < 0 then .neg positive else positive

/--
Display canonical Laurent terms in decreasing exponent order, with zero represented
explicitly.
-/
def ofPolynomial (p : SparseLaurent) : BracketExpression :=
  sum (p.terms.map fun (e, c) => monomial e c)

/--
Evaluate symbolic algebra using a caller-supplied value for diagram brackets.
By default, unresolved brackets are refused rather than silently evaluated.
Supplying a bracket calculator is useful for examples/tests, not a proof of
step validity. d is evaluated by the existing exact bracket circle factor.
-/
def evaluate? (expression : BracketExpression)
    (bracketValue : DiagramState → Except String SparseLaurent :=
      fun _ => .error "expression still contains an unevaluated diagram bracket") :
    Except String SparseLaurent :=
  match expression with
  | .integer c => .ok (SparseLaurent.monomial 0 c)
  | .aPower e => .ok (SparseLaurent.monomial e 1)
  | .delta => .ok bracketDelta
  | .bracket state => bracketValue state
  | .add a b => do
    return SparseLaurent.add (← a.evaluate? bracketValue) (← b.evaluate? bracketValue)
  | .mul a b => do
    return SparseLaurent.mul (← a.evaluate? bracketValue) (← b.evaluate? bracketValue)
  | .neg a => do return SparseLaurent.neg (← a.evaluate? bracketValue)
  | .power a n => do return SparseLaurent.pow (← a.evaluate? bracketValue) n

/-- Replace every d with its defining sum, without distributing or collecting powers of A. -/
def substituteDelta : BracketExpression → BracketExpression
  | .delta => .add (.neg (.aPower 2)) (.neg (.aPower (-2)))
  | .add a b => .add a.substituteDelta b.substituteDelta
  | .mul a b => .mul a.substituteDelta b.substituteDelta
  | .neg a => .neg a.substituteDelta
  | .power a n => .power a.substituteDelta n
  | a => a

/-- Distribute two already expanded term lists while retaining each product as syntax. -/
def products (left right : List BracketExpression) : List BracketExpression :=
  left.flatMap fun a => right.map fun b => .mul a b

/-- Expand a nonnegative power of an already expanded sum by finite products. -/
def powerTerms (terms : List BracketExpression) : Nat → List BracketExpression
  | 0 => [.integer 1]
  | n + 1 => products (powerTerms terms n) terms

/--
Return distributed summands, retaining brackets/d as atoms and leaving integer
and A-power multiplication for the later collection stage.
-/
def expandedTerms : BracketExpression → List BracketExpression
  | .add a b => a.expandedTerms ++ b.expandedTerms
  | .mul a b => products a.expandedTerms b.expandedTerms
  | .neg a => a.expandedTerms.map .neg
  | .power a n => powerTerms a.expandedTerms n
  | a => [a]

/-- Distribute sums/products/nonnegative powers explicitly, without collecting Laurent terms. -/
def expand (e : BracketExpression) : BracketExpression := sum e.expandedTerms

/-- Remove only zero/unit arithmetic identities, retaining nontrivial sums, products, and d. -/
def simplifyIdentities : BracketExpression → BracketExpression
  | .add a b =>
    let a := a.simplifyIdentities
    let b := b.simplifyIdentities
    match a, b with
    | .integer 0, x | x, .integer 0 => x
    | _, _ => .add a b
  | .mul a b =>
    let a := a.simplifyIdentities
    let b := b.simplifyIdentities
    match a, b with
    | .integer 0, _ | _, .integer 0 => .integer 0
    | .integer 1, x | x, .integer 1 => x
    | _, _ => .mul a b
  | .neg a => match a.simplifyIdentities with
    | .integer 0 => .integer 0
    | .neg b => b
    | b => .neg b
  | .power a n => match n with
    | 0 => .integer 1
    | 1 => a.simplifyIdentities
    | n => .power a.simplifyIdentities n
  | a => a

/-- Precedence used solely to preserve grouping in mathematical output. -/
def precedence : BracketExpression → Nat
  | .add _ _ => 0
  | .neg _ => 1
  | .integer c => if c < 0 then 1 else 4
  | .mul _ _ => 2
  | .power _ _ => 3
  | .aPower e => if e = 0 || e = 1 then 4 else 3
  | _ => 4

/--
Render a symbolic expression as LaTeX, adding parentheses precisely when its
context needs them. Diagram atoms use checked compact code printing and can
therefore fail on manually constructed invalid states. No rewrite is performed.
-/
def toLatex (expression : BracketExpression) (outerPrecedence : Nat := 0) :
    Except String String := do
  let renderBody (_ : Unit) : Except String String := do
    match expression with
    | .integer c => pure (toString c)
    | .aPower e => pure (if e = 0 then "1" else if e = 1 then "A" else
        "A^{" ++ toString e ++ "}")
    | .delta => pure "d"
    | .bracket state => do
      unless stateWellFormedCheck state do throw "cannot render an invalid bracket state"
      return "\\left\\langle\\mathtt{" ++ (← printCode state.diagram) ++ "}\\right\\rangle"
    | .add a (.neg c) => return (← a.toLatex 0) ++ " - " ++ (← c.toLatex 2)
    | .add a (.integer c) => do
      let left ← a.toLatex 0
      if c < 0 then return left ++ " - " ++ toString c.natAbs
      else return left ++ " + " ++ toString c
    | .add a b => return (← a.toLatex 0) ++ " + " ++ (← b.toLatex 0)
    | .mul a b => return (← a.toLatex 2) ++ " \\cdot " ++ (← b.toLatex 2)
    | .neg a => return "-" ++ (← a.toLatex 2)
    | .power a n => return (← a.toLatex 4) ++ "^{" ++ toString n ++ "}"
  let body ← renderBody ()
  return if expression.precedence < outerPrecedence then
    "\\left(" ++ body ++ "\\right)" else body
termination_by sizeOf expression
decreasing_by
  all_goals simp_all
  all_goals omega

end BracketExpression
end Neuna.Bracket
