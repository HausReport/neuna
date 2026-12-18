/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Verifier
meta import Neuna.Verifier

/-! Command-line consumer of the Neuna verifier. -/

public section

open Neuna
open Neuna.Representations Neuna.Bracket

private def run (args : List String) : IO VerificationResult := do
  let [problemFile, submissionFile] := args |
    return ⟨.verifierError,"usage: verify-expansion PROBLEM.json SUBMISSION.json",[]⟩
  let text ← try IO.FS.readFile problemFile
    catch e => return ⟨.verifierError,s!"cannot read trusted problem {problemFile}: {e}",[]⟩
  match problemFromJsonString text with
  | .error e => return ⟨.verifierError,"invalid trusted problem: " ++ e,[]⟩
  | .ok p => verifyFile p submissionFile

def main (args : List String) : IO UInt32 := do
  let result ← try run args
    catch e => pure ⟨.verifierError,s!"verifier failure: {e}",[]⟩
  IO.println result.toJson.compress
  return result.exitCode
