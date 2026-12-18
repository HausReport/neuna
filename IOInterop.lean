/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Bracket.SmoothingExpansionIO
meta import Neuna.Bracket.SmoothingExpansionIO

/-! Executable fixture bridge used by check_io_python.py, not a submission verifier. -/

public section

open Lean Neuna
open Neuna.Representations Neuna.Bracket

private def result (request : Json) : Except String Json := do
  let kind ← (← request.getObjVal? "kind").getStr?
  let text ← (← request.getObjVal? "text").getStr?
  if kind == "scan" then
    validateIntegerTokens text
    return Json.null
  if kind == "code" then
    return (← stateToJson (← parseCodeState text))
  if kind == "state" then
    return (← stateToJson (← stateFromJsonString text))
  let submitted ← expansionFromJsonString text
  let E ← if kind == "compute" then
    match computeExpansion? submitted.original submitted.schedule with
    | some E => pure E
    | none => throw "computation failed"
    else pure submitted
  let output ← expansionToJson E
  return Json.mkObj [("expansion",output), ("metadata", .arr (E.branches.map
    (fun b => Json.arr #[toJson b.exponent,toJson b.index])).toArray)]

def main (args : List String) : IO Unit := do
  let [input, output] := args | throw (IO.userError "expected request and response paths")
  let requests ← match Json.parse (← IO.FS.readFile input) with
    | .error e => throw (IO.userError e)
    | .ok j => match j.getArr? with
      | .error e => throw (IO.userError e)
      | .ok a => pure a
  let mut responses : Array Json := #[]
  for request in requests do
    match result request with
    | .error e => responses := responses.push (Json.mkObj [("accepted",.bool false),("error",
        .str e)])
    | .ok value =>
      -- Exercise both filesystem wrappers with each accepted expansion.
      if let .ok E := expansionFromJsonString ((request.getObjVal? "text").bind Json.getStr?
          |>.toOption.getD "") then
        let file : System.FilePath := output ++ ".roundtrip.json"
        saveExpansionJson file E
        let restored ← loadExpansionJson file
        unless decide (E = restored) do throw (IO.userError
            "filesystem roundtrip changed expansion")
      responses := responses.push (Json.mkObj [("accepted",.bool true),("value",value)])
  -- Filesystem failures and strict loading of bad text must be surfaced.
  let missing : System.FilePath := output ++ ".missing.json"
  let failed ← try let _ ← loadExpansionJson missing; pure false catch _ => pure true
  unless failed do throw (IO.userError "missing file was accepted")
  let failed ← try
    saveExpansionJson ((System.FilePath.mk output).parent.getD ".") ⟨⟨[[]],0⟩,[],[⟨[],⟨[[]],0⟩⟩]⟩
    pure false
    catch _ => pure true
  unless failed do throw (IO.userError "writing to a directory was accepted")
  let invalid : System.FilePath := output ++ ".invalid.json"
  IO.FS.writeFile invalid "{\"version\":1e0}"
  let failed ← try let _ ← loadExpansionJson invalid; pure false catch _ => pure true
  unless failed do throw (IO.userError "invalid file was accepted")
  IO.FS.writeFile output (Json.arr responses).compress
