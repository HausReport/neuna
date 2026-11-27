/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Mathlib.Data.List.Defs

/-!
# Reusable two-column pedagogical solutions

Rows pair an expression with a domain-specific explanation and a displayed
relation to the preceding row. The generic container knows nothing about knots,
algebra, or proof checking. Formatting is delegated to callbacks; the Markdown
renderer escapes table separators and keeps each logical row on one source line.
These are presentation records, not Lean equality proofs or proof certificates.
-/

set_option linter.missingDocs true

@[expose] public section

namespace Neuna

/-- One displayed expression with its explanation and optional preceding relation. -/
structure SolutionRow (Expression Reason : Type) where
  /-- Complete expression displayed in the left column. -/
  expression : Expression
  /-- Domain-specific reason displayed in the right column. -/
  reason : Reason
  /-- Presentation-only relation, normally `=`; use an empty string for the initial row. -/
  relation : String := "="
  deriving Repr, DecidableEq

/-- An ordered presentation of a solution, reusable across mathematical domains. -/
structure Solution (Expression Reason : Type) where
  /-- Rows in the exact order in which the solution should be read. -/
  rows : List (SolutionRow Expression Reason)
  deriving Repr, DecidableEq

namespace Solution

/-- Escape Markdown table delimiters and convert embedded line endings to inline breaks. -/
def escapeCell (text : String) : String :=
  ((text.replace "\r\n" "\n").replace "\r" "\n").replace "|" "\\|" |>.replace "\n" "<br>"

/--
Render exactly two Markdown columns using domain-specific expression/reason
formatters. The expression callback receives the displayed relation so it can
place it inside math delimiters. Formatting errors propagate without returning
a partially rendered table. No equality or rule validity is checked here.
-/
def toMarkdown {Expression Reason : Type} (solution : Solution Expression Reason)
    (renderExpression : String → Expression → Except String String)
    (renderReason : Reason → String)
    (expressionHeading : String := "Current expression")
    (reasonHeading : String := "Explanation") : Except String String := do
  let rows ← solution.rows.mapM fun row => do
    let expression ← renderExpression row.relation row.expression
    return "| " ++ escapeCell expression ++ " | " ++ escapeCell (renderReason row.reason) ++ " |"
  return String.intercalate "\n"
    (["| " ++ escapeCell expressionHeading ++ " | " ++ escapeCell reasonHeading ++ " |",
      "| --- | --- |"] ++ rows)

end Solution
end Neuna
