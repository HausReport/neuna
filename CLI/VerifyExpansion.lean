/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Lean
public import Lean.Data.Json.Parser

/-! Compiled launcher for the native verification runner. -/

public section

private def failure (message : String) : IO UInt32 := do
  IO.println (Lean.Json.mkObj [("status",.str "verifier_error"),("accepted",.bool false),
    ("message",.str message),("mismatches",.arr #[])]).compress
  return 2

/-- Thin launcher for the API consumer. Using the pinned Lean interpreter avoids
native compilation of the project's broad Mathlib dependency graph. -/
def main (args : List String) : IO UInt32 := do
  try
    let exe ← IO.appPath
    let root := exe.parent.getD "." |>.parent.getD "." |>.parent.getD "." |>.parent.getD "."
    let script := root / "CLI" / "VerifyExpansionRun.lean"
    let caller ← IO.currentDir
    let args := args.map fun arg =>
      let path := System.FilePath.mk arg
      (if path.isAbsolute then path else caller / path).toString
    let child ← IO.Process.output { cmd := "lake", args := #["env","lean","--run",
        script.toString] ++ args.toArray, cwd := some root }
    match Lean.Json.parse child.stdout with
    | .error _ => failure s!"Lean runner failed: {child.stderr} {child.stdout}"
    | .ok result =>
      let expected := match (result.getObjVal? "status").bind Lean.Json.getStr? with
        | .ok "accepted" => 0 | .ok "rejected" => 1 | .ok "verifier_error" => 2 | _ => 3
      if expected > 2 || child.exitCode != expected then
        failure "Lean runner returned inconsistent result and process status"
      else
        IO.print child.stdout
        return expected
  catch e => failure s!"cannot execute Lean verifier: {e}"
