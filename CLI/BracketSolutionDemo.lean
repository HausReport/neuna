/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna
public import Neuna.Bracket.BracketSolution
meta import Neuna
meta import Neuna.Bracket.BracketSolution

/-!
# Bracket solution demo

Run from the repository root, after a build:

    lake env lean --run CLI/BracketSolutionDemo.lean

Prints the pedagogical bracket solution of `Neuna.trefoilRight` as Markdown. The solution is built by
`Neuna.Bracket.bracketSolution?`; this file prints it and nothing else.
-/

public section

/-- Print the trefoil's bracket solution as Markdown, failing on a refused diagram or render. -/
def main : IO Unit := do
  match Neuna.Bracket.bracketSolution? Neuna.trefoilRight with
  | .error message => throw (IO.userError message)
  | .ok solution =>
    match solution.toMarkdown with
    | .error message => throw (IO.userError message)
    | .ok markdown => IO.println markdown
