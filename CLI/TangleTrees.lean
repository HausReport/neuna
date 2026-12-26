/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.IO.DiagramCatalog
public import Neuna.FRED.Visitors.Print
meta import Neuna.IO.DiagramCatalog
meta import Neuna.FRED.Visitors.Print

/-!
# Print smoothing trees from the tangle catalog

Run from the repository root:

    lake env lean --run CLI/TangleTrees.lean
    lake env lean --run CLI/TangleTrees.lean --joints
    lake env lean --run CLI/TangleTrees.lean Neuna/data/Tangles.toml omega_3a_left omega_3a_right

Default entries are omega_3a_left and omega_3a_right in the catalog's [tangles] table.
Each entry is parsed into a disk-checked Tangle; its FRED tree is built once. The existing
visitNodes and renderFrom visitor functions print parent before children, A before B, with four
spaces per row. Lines contain only bracketed codes, without address prefixes. External crossing
labels are restored for display and crossings are resolved in increasing external-label order.
The default is the Gauss-like state code; --joints prints retained port pairs and collision stars.
-/

public section

open Neuna.Representations Neuna.FRED

/-- Preserve the envelope and decorations while transforming each word's payload. -/
private def mapWords {α β : Type} (f : α → β) (code : Code α) : Code β :=
  code.map fun
    | .arc a b payload => .arc a b (payload.map f)
    | .closed circle payload => .closed circle (payload.map f)

/-- Build and render one checked catalog tangle using the existing tree and print visitors. -/
private def renderEntry (table : Lake.Toml.Table) (name : String) (joints : Bool) :
    Except String String := do
  let text ← Neuna.IO.DiagramCatalog.codeField table "tangles" name "code"
  let code ← parseTangleCode text
  let labels := ((TangleCodeIO.visitsOf code).map Encounter.crossing).eraseDups
  let originalLabel := fun i => (labels[i - 1]?).getD i
  let ⟨n, _, source⟩ ← Tangle.parseDisk text
  let order := (List.range n).mergeSort (fun i j => originalLabel (i + 1) ≤ originalLabel (j + 1))
  let tree := FRED (TangleTrace.root source) order
  let printTrace := fun T : TangleTrace source =>
    if joints then
      printTraceCode (mapWords (fun j => { j with crossing := originalLabel j.crossing })
        T.toTraceCode)
    else
      printTangleCode (mapWords (relabelEncounter originalLabel)
        (T.toGaussCode (fun _ => true)))
  let lines := FRED.visitNodes (fun nd => printTrace nd.trace) tree
  return s!"== {name} ({n} crossings, {tree.size} traces) ==\n" ++
    Visitors.renderFrom 0 lines

/-- Print selected catalog trees, defaulting to both omega_3a sides.
All selected entries are validated before printing; invalid data exits with a diagnostic. -/
def main (args : List String) : IO UInt32 := do
  let (joints, rest) := match args with
    | "--joints" :: rest => (true, rest)
    | _ => (false, args)
  let defaults := ["omega_3a_left", "omega_3a_right"]
  let (path, entries) := match rest with
    | [] => ("Neuna/data/Tangles.toml", defaults)
    | path :: [] => (path, defaults)
    | path :: entries => (path, entries)
  match ← Neuna.IO.DiagramCatalog.read path with
  | .error error => IO.eprintln error; return 1
  | .ok table =>
    match entries.mapM (fun name =>
      (renderEntry table name joints).mapError (fun error => s!"{name}: {error}")) with
    | .error error => IO.eprintln error; return 1
    | .ok trees => IO.print (String.intercalate "\n" trees); return 0
