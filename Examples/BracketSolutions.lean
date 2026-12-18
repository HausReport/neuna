/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Bracket.BracketSolution

/-! # A one-crossing worked pedagogical solution

The positive curl displays the reduced bracket -A^3. The reusable value retains
structured expressions and reasons; Markdown is only one presentation.
-/

@[expose] public section
namespace Examples.BracketSolutions
open Neuna
open Neuna.Representations Neuna.Bracket Neuna.Metrics Neuna.Algebra

/-- Positive curl, retaining its crossing for the pedagogical expansion. -/
def positiveCurl : Diagram := [[⟨1, .over, .positive⟩, ⟨1, .under, .positive⟩]]

/-- Complete solution, with one selected bracket operation per teaching row. -/
def positiveCurlSolution : Except String BracketSolution := bracketSolution? positiveCurl

/-- Two-column Markdown, propagating either generation or rendering errors. -/
def positiveCurlMarkdown : Except String String := do
  (← positiveCurlSolution).toMarkdown

end Examples.BracketSolutions
