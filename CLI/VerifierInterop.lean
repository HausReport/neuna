/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Verifier
meta import Neuna.Verifier

/-! Verifier fixture bridge. -/

public section

open Lean Neuna
open Neuna.Representations Neuna.Bracket

private def cycle (D : Diagram) : Diagram := D.map fun c =>
  match c with | [] => [] | x::xs => xs ++ [x]

private def mutate (E : SmoothingExpansion) (mutation : String) : SmoothingExpansion :=
  if mutation == "missing" then { E with branches := [] }
  else if mutation == "duplicate" then { E with branches := E.branches ++ E.branches }
  else if mutation == "history" then
    { E with branches := E.branches.map fun b =>
        { b with state := { b.state with maxLabelUsed := b.state.maxLabelUsed + 1 } } }
  else if mutation == "cyclic" then
    { E with
      original := { E.original with diagram := cycle E.original.diagram }
      branches := E.branches.map fun b =>
        { b with state := { b.state with diagram := cycle b.state.diagram } } }
  else if mutation == "reorder" then { E with branches := E.branches.reverse }
  else E

def main (args : List String) : IO Unit := do
  let [input,output] := args | throw (IO.userError "expected input and output files")
  let requests ← match (Json.parse (← IO.FS.readFile input)).bind Json.getArr? with
    | .error e => throw (IO.userError e) | .ok a => pure a
  let mut responses := #[]
  for r in requests do
    let problemText := ((r.getObjVal? "problem").bind Json.getStr?).toOption.getD ""
    let answer := ((r.getObjVal? "submission").bind Json.getStr?).toOption.getD ""
    let mutation := ((r.getObjVal? "mutation").bind Json.getStr?).toOption.getD ""
    let pResult := problemFromJsonString problemText
    let (p, valid) := match pResult with
      | .ok p => (p,true) | .error _ => (⟨⟨[],0⟩,[]⟩,false)
    let jsonResult := verifyJson p answer
    let file : System.FilePath := output ++ ".submission.json"
    IO.FS.writeFile file answer
    let fileResult ← verifyFile p file
    unless decide (fileResult = jsonResult) do throw (IO.userError "file and JSON results differ")
    let native := match expansionFromJsonString answer with
      | .error _ => jsonResult
      | .ok E => verifyExpansion p (mutate E mutation)
    if mutation == "" then
      unless decide (native = jsonResult) do throw (IO.userError "native and JSON results differ")
    let missing ← verifyFile p (output ++ ".missing")
    unless missing.status == .verifierError do throw (IO.userError "missing-file classification")
    responses := responses.push (Json.mkObj [("result", native.toJson),("trustedValid",.bool
        valid)])
  IO.FS.writeFile output (Json.arr responses).compress
