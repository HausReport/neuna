/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.GaussCodeIO
public import Neuna.SmoothingExpansion

/-!
# Structural JSON interchange for smoothing expansions

Version 1 uses format `kt.smoothing-expansion` with `original`, `schedule`, and
`branches`. Each branch has only `path` and `code`; the original state's ceiling
is shared by all branches and is therefore checked before serialization.
Schedules remain in input order. Codes normalize cyclic starts, and rows sort
A-first by fixed-depth binary path index, without relabeling or component sorting.

The shared validator checks state validity, schedule admissibility, the exact
branch count, distinct full-depth paths, surviving label sets, and equal ceilings.
These are structural checks: they do not compute smoothing, verify signs beyond
mate consistency, repair connectivity, compare polynomials, or authorize moving
or discarding empty circles. A structurally valid incorrect expansion can load.
Use `Neuna.Verifier` to compare it against a trusted problem.

String/file decoders enforce lexical JSON restrictions; parsed-tree conversion
cannot reconstruct information already lost upstream. Pure conversions return
`Except String`; the thin filesystem wrappers raise IO errors. Runtime checks
exercise these operations without constituting general serialization proofs.
-/

set_option linter.missingDocs true

@[expose] public section

namespace Neuna
open Lean

/--
Encode an A/B path as uppercase ASCII letters in schedule order.
The root is the empty string; this does not enforce a schedule length.
-/
def printPath (path : SmoothingPath) : String :=
  String.ofList (path.map (fun c => if c == .a then 'A' else 'B'))

/--
Decode a string containing only uppercase `A` and `B`, preserving order.
The empty string is the root. Any other character, including whitespace or
lowercase letters, returns an error; path length is checked by the expansion validator.
-/
def parsePath (text : String) : Except String SmoothingPath :=
  text.toList.mapM (fun c => if c == 'A' then pure .a else if c == 'B' then pure .b
    else throw "path must contain only A and B")

/--
Check structural admissibility of a raw expansion without running smoothing.
Require a valid original state and distinct present schedule labels, exactly
`2 ^ schedule.length` branches, unique paths of that depth, valid branch states
with the original ceiling, and exactly the surviving label set in each branch.
Unique fixed-depth binary paths and the count imply full path coverage.
Errors identify the first failed check. Connectivity, sign assignments beyond
well-formedness, circle placement, and actual smoothing results remain unchecked;
even a structurally valid wrong empty-schedule root can pass.
-/
def validateExpansion (E : SmoothingExpansion) : Except String Unit := do
  unless stateWellFormedCheck E.original do throw "invalid original state or allocation ceiling"
  unless scheduleCheck E.original.diagram E.schedule do throw "invalid smoothing schedule"
  unless E.branches.length == 2^E.schedule.length do throw "incorrect branch count"
  let paths := E.branches.map SmoothingBranch.path
  unless decide paths.Nodup do throw "duplicate branch path"
  let remaining := (labels E.original.diagram).filter (fun k => !E.schedule.contains k)
  for b in E.branches do
    unless b.path.length == E.schedule.length do throw "incorrect branch path length"
    unless stateWellFormedCheck b.state do throw "invalid branch diagram or allocation ceiling"
    unless b.state.maxLabelUsed == E.original.maxLabelUsed do
      throw "branch allocation ceiling differs from original"
    let present := labels b.state.diagram
    unless remaining.all present.contains && present.all remaining.contains do
      throw "branch crossing-label set differs from surviving labels"

/--
Sort branches by their one-based path index using merge sort.
Canonical A-first order follows when paths have the same length; no depth,
uniqueness, or validity checks are performed by this helper.
-/
def Internal.ordered (bs : List SmoothingBranch) : List SmoothingBranch :=
  bs.mergeSort (fun a b => a.index ≤ b.index)

/--
Decode the exact version-1 `kt.smoothing-expansion` envelope from a JSON tree.
Require original/schedule/branch fields and exactly `{path, code}` per branch.
Branch ceilings are inherited from the original, code starts are normalized,
and validated rows are sorted A-first. Invalid schema or structural data
returns an error. No smoothing is computed, and lexical integer/duplicate-key
strictness requires the string decoder rather than an already-built tree.
-/
def expansionFromJson (j : Json) : Except String SmoothingExpansion := do
  requireFields j ["format", "version", "original", "schedule", "branches"]
  unless (← (← j.getObjVal? "format").getStr?) == "kt.smoothing-expansion" do
    throw "unsupported expansion format"
  unless (← jsonNat (← j.getObjVal? "version")) == 1 do throw "unsupported expansion version"
  let original ← stateFromJson (← j.getObjVal? "original")
  let schedule ← ((← (← j.getObjVal? "schedule").getArr?).toList).mapM jsonNat
  unless scheduleCheck original.diagram schedule do throw "invalid smoothing schedule"
  let rows ← (← j.getObjVal? "branches").getArr?
  unless rows.size == 2^schedule.length do throw "incorrect branch count"
  let branches ← rows.toList.mapM fun row => do
    requireFields row ["path", "code"]
    let path ← parsePath (← (← row.getObjVal? "path").getStr?)
    let text ← (← row.getObjVal? "code").getStr?
    let state ← parseCodeState text (some original.maxLabelUsed)
    return (⟨path, state⟩ : SmoothingBranch)
  let E : SmoothingExpansion := ⟨original, schedule, branches⟩
  validateExpansion E
  return { E with branches := Internal.ordered branches }

/--
Strict external-text decoder for an expansion. Combine `strictJson` with
`expansionFromJson`, propagating lexical, schema, and structural errors.
Normalize cyclic starts and row order only; do not repair a submitted result
or certify that its branches are the correct smoothing outcomes.
-/
def expansionFromJsonString (text : String) : Except String SmoothingExpansion := do
  expansionFromJson (← strictJson text)

/--
Validate an expansion and encode its version-1 envelope in canonical row order.
Branch JSON omits ceilings, so validation requires each branch ceiling to
equal the original before encoding. Invalid data returns an error. Code
starts are normalized, but submitted connectivity, orientations, signs,
component order, and explicit circles are not recomputed or repaired.
-/
def expansionToJson (E : SmoothingExpansion) : Except String Json := do
  validateExpansion E
  let original ← stateToJson E.original
  let branches ← (Internal.ordered E.branches).mapM fun b => do
    let code ← printCode b.state.diagram
    return Json.mkObj [("path", .str (printPath b.path)), ("code", .str code)]
  return Json.mkObj [("format", .str "kt.smoothing-expansion"), ("version", toJson (1 : Nat)),
    ("original", original), ("schedule", toJson E.schedule), ("branches", .arr branches.toArray)]

/--
Return compact JSON from the checked expansion encoder, propagating any
structural/serialization error. This pure conversion does not write files.
-/
def expansionToJsonString (E : SmoothingExpansion) : Except String String := do
  return (← expansionToJson E).compress

/--
Serialize a structurally admissible expansion, then write JSON plus a newline
to `path`, replacing existing contents on success. Serialization failures
raise `IO.userError` before the write; filesystem failures propagate as IO
errors. This is not an atomic-write or crash-recovery protocol.
-/
def saveExpansionJson (path : System.FilePath) (E : SmoothingExpansion) : IO Unit := do
  let text ← match expansionToJsonString E with
    | .ok s => pure s
    | .error e => throw (IO.userError s!"Cannot serialize {path}: {e}")
  IO.FS.writeFile path (text ++ "\n")

/--
Read a UTF-8 JSON file and apply the strict expansion string decoder.
Read failures propagate as IO errors; decode failures raise `IO.userError`
with the path. Success establishes structural admissibility only, not agreement
with a trusted smoothing problem.
-/
def loadExpansionJson (path : System.FilePath) : IO SmoothingExpansion := do
  let text ← IO.FS.readFile path
  match expansionFromJsonString text with
  | .ok E => return E
  | .error e => throw (IO.userError s!"Cannot load {path}: {e}")
end Neuna
