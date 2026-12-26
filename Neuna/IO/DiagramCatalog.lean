/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.OrientedDiagramIO
public import Neuna.Representations.Tangle.OfCode
public import Lake.Toml.Data.Value
import Lake.Toml

/-!
# Loading concrete diagrams from TOML catalogs

This opt-in IO module uses Lean's bundled TOML parser; the mathematical representation modules
remain independent of TOML and file access. Tables are indexed by literal group and entry names.
A knot entry supplies `gauss`, matching `Neuna/data/knots-3-12.toml`; a tangle entry supplies
`code`. Other metadata, including Regina signatures, is not treated as a mathematical certificate.

Loaders return the actual oriented map/tangle after construction and planar/disk checks. They
report file, TOML, lookup and diagram-validation errors and never substitute a raw string for a
failed model. Catalog lookup is lazy: only the selected entry's diagram is constructed.
-/

set_option linter.missingDocs true

public section
namespace Neuna.IO.DiagramCatalog

open Lean

/-- Read and elaborate standard TOML, retaining parser diagnostics. -/
def read (path : System.FilePath) : IO (Except String Lake.Toml.Table) := do
  try
    let text ← IO.FS.readFile path
    match ← (Lake.Toml.loadToml (Parser.mkInputContext text path.toString)).toBaseIO with
    | .ok table => return .ok table
    | .error messages =>
      let rendered ← messages.toList.mapM fun msg => msg.toString
      return .error (String.intercalate "\n" rendered)
  catch e => return .error s!"cannot read {path}: {e}"

/-- Find a string field under literal group and entry names; absent and mistyped fields fail. -/
def codeField (table : Lake.Toml.Table) (group entry field : String) : Except String String := do
  let some (.table _ entries) := table.find? (.str .anonymous group) |
    throw s!"missing or non-table catalog group [{group}]"
  let some (.table _ fields) := entries.find? (.str .anonymous entry) |
    throw s!"missing or non-table catalog entry [{group}].{entry}"
  let some (.string _ text) := fields.find? (.str .anonymous field) |
    throw s!"missing or non-string {field} in [{group}].{entry}"
  return text

/-- Load one knot/link as a concrete componentwise-planar oriented diagram, not a code. -/
def loadKnot (path : System.FilePath) (group entry : String) :
    IO (Except String (Σ n, Neuna.Clean.OrientedDiagram n)) := do
  let result := (← read path).bind fun table => do
    let text ← codeField table group entry "gauss"
    Neuna.Clean.OrientedDiagram.parsePlane text
  return result.mapError fun error => s!"{path} [{group}].{entry}: {error}"

/-- Load one tangle as concrete oriented boundary-aware dart wiring with a disk check. -/
def loadTangle (path : System.FilePath) (group entry : String) :
    IO (Except String (Σ n, Σ m, Neuna.Representations.Tangle n m)) := do
  let result := (← read path).bind fun table => do
    let text ← codeField table group entry "code"
    Neuna.Representations.Tangle.parseDisk text
  return result.mapError fun error => s!"{path} [{group}].{entry}: {error}"

end Neuna.IO.DiagramCatalog
