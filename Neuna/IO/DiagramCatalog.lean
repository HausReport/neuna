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

# Two levels, one implementation

`loadLink` and `loadTangle` take a name and nothing else: the shipped catalog and the section it
lives in are the library's constants, so a client says `loadTangle "omega_3a_left"` and never names
a path, a table or a field. `loadLinkEntry` and `loadTangleEntry` are the same loaders with those
three arguments exposed, for a caller pointing at another catalog. Errors are values: nothing here
prints, and a name the catalog does not have is reported with what the catalog does have.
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

/-! ## The shipped catalogs -/

/-- The link catalog the library ships: signed Gauss codes keyed by knot name, in groups named after
their source table. -/
def defaultLinkCatalog : System.FilePath := "Neuna/data/knots-3-12.toml"

/-- The tangle catalog the library ships: disk tangle codes keyed by name. -/
def defaultTangleCatalog : System.FilePath := "Neuna/data/Tangles.toml"

/-- The section of the shipped tangle catalog. -/
def defaultTangleGroup : String := "tangles"

/-! ## Reading a catalog -/

/-- A table key as the catalog writes it: dot-joined, with no identifier escaping.

`Name.toString` prints `10ah_001` as `«10ah_001»` because it is not a Lean identifier; catalog keys
are TOML, not identifiers, so they are joined plainly and a message can quote them back. -/
def keyString : Name → String
  | .anonymous => ""
  | .num parent n => (if parent.isAnonymous then "" else keyString parent ++ ".") ++ toString n
  | .str parent s => (if parent.isAnonymous then "" else keyString parent ++ ".") ++ s

/-- The catalog's groups in file order, with their entries. Non-table values are skipped. -/
def groups (table : Lake.Toml.Table) : List (String × Lake.Toml.Table) :=
  table.items.toList.filterMap fun (name, value) =>
    match value with
    | .table _ entries => some (keyString name, entries)
    | _ => none

/-- The names in one group of the entries that carry `field`, in file order. An entry whose field
is missing or mistyped is not listed. -/
def fieldEntries (entries : Lake.Toml.Table) (field : String) : List String :=
  entries.items.toList.filterMap fun (name, value) =>
    match value with
    | .table _ fields =>
      if (fields.find? (.str .anonymous field)).isSome then some (keyString name) else none
    | _ => none

/-- Every entry name in the catalog that carries `field`, groups in file order. -/
def names (table : Lake.Toml.Table) (field : String) : List String :=
  (groups table).flatMap fun (_, entries) => fieldEntries entries field

/-- A not-found message that says what the catalog does have, without printing thousands of names:
a count and a short preview. -/
def notFound (path : System.FilePath) (name : String) (available : List String) : String :=
  let preview := available.take 12
  s!"{path}: no entry named {name}; {available.length} available" ++
    (if preview.isEmpty then ""
      else s!" (first {preview.length}: {String.intercalate ", " preview})")

/-- The string field `field` of entry `name`, searched group by group. The first group holding an
entry of that name with that field wins. -/
def findField (table : Lake.Toml.Table) (name field : String) : Option String :=
  (groups table).findSome? fun (_, entries) =>
    match entries.find? (.str .anonymous name) with
    | some (.table _ fields) =>
      match fields.find? (.str .anonymous field) with
      | some (.string _ text) => some text
      | _ => none
    | _ => none

/-! ## Loading by name -/

/-- Load one knot or link by name, without naming a file, a group or a field. The wiring is checked
componentwise planar. -/
def loadLink (name : String) (path : System.FilePath := defaultLinkCatalog) :
    IO (Except String (Σ n, Neuna.Clean.OrientedDiagram n)) := do
  match ← read path with
  | .error error => return .error error
  | .ok table =>
    match findField table name "gauss" with
    | none => return .error (notFound path name (names table "gauss"))
    | some text =>
      return (Neuna.Clean.OrientedDiagram.parsePlane text).mapError
        fun error => s!"{path} [{name}]: {error}"

/-- Load one tangle by name, without naming a file, a group or a field. Disk-checked. -/
def loadTangle (name : String) (path : System.FilePath := defaultTangleCatalog)
    (group : String := defaultTangleGroup) :
    IO (Except String (Σ n, Σ m, Neuna.Representations.Tangle n m)) := do
  match ← read path with
  | .error error => return .error error
  | .ok table =>
    let some (.table _ entries) := table.find? (.str .anonymous group)
      | return .error s!"{path}: missing or non-table catalog group [{group}]"
    match entries.find? (.str .anonymous name) with
    | none => return .error (notFound path name (fieldEntries entries "code"))
    | some (.table _ fields) =>
      match fields.find? (.str .anonymous "code") with
      | some (.string _ text) =>
        return (Neuna.Representations.Tangle.parseDisk text).mapError
          fun error => s!"{path} [{group}].{name}: {error}"
      | _ => return .error s!"{path} [{group}].{name}: missing or non-string code"
    | _ => return .error s!"{path} [{group}].{name}: not a table"

/-! ## The same loaders with the catalog named -/

/-- Load one knot or link from a named catalog group: the explicit form of `loadLink`. -/
def loadLinkEntry (path : System.FilePath) (group entry : String) :
    IO (Except String (Σ n, Neuna.Clean.OrientedDiagram n)) := do
  let result := (← read path).bind fun table => do
    let text ← codeField table group entry "gauss"
    Neuna.Clean.OrientedDiagram.parsePlane text
  return result.mapError fun error => s!"{path} [{group}].{entry}: {error}"

/-- Load one tangle from a named catalog group: the explicit form of `loadTangle`. -/
def loadTangleEntry (path : System.FilePath) (group entry : String) :
    IO (Except String (Σ n, Σ m, Neuna.Representations.Tangle n m)) := do
  let result := (← read path).bind fun table => do
    let text ← codeField table group entry "code"
    Neuna.Representations.Tangle.parseDisk text
  return result.mapError fun error => s!"{path} [{group}].{entry}: {error}"

end Neuna.IO.DiagramCatalog
