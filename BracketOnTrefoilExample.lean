module
import Neuna
meta import Neuna

public def main : IO Unit := do
  match Neuna.bracketSolution? Neuna.trefoilRight with
  | .error message => throw (IO.userError message)
  | .ok solution =>
    match solution.toMarkdown with
    | .error message => throw (IO.userError message)
    | .ok markdown => IO.println markdown
