/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna
public import Neuna.FRED.Visitors.Print
public import Neuna.IO.DiagramCatalog
meta import Neuna
meta import Neuna.FRED.Visitors.Print
meta import Neuna.IO.DiagramCatalog

/-!
# FRED demo: build one smoothing tree, then read it

Run from the repository root:

    lake env lean --run CLI/FREDDemo.lean
    lake env lean --run CLI/FREDDemo.lean omega_1a_left omega_1a_right

Every name is an entry of the library's tangle catalog; no path, section or field is named here.
Each line is one node of that tangle's smoothing tree: its address in the tree, the crossings it has
already resolved (`-` unsmoothed, `A`/`B` the local smoothing), then the strand, graph and collision
counts and the signed free-circle counts of that partial trace. The second block prints the trace
code at each node instead.

The work is in the library: `Neuna.IO.DiagramCatalog.loadTangle` reads and disk-checks the entry,
`Neuna.FRED.Visitors.reportTangle` and `reportTangleCodes` render the tree. This file loads, prints,
and picks an exit code — that is all a client should have to do.
-/

public section

open Neuna.Representations Neuna.FRED.Visitors

/-- The entries reported when the program is given no names. -/
def defaultNames : List String := ["omega_3a_left", "omega_3a_right"]

/-- Report one catalog tangle: its smoothing tree, then the codes of the same tree. -/
def reportTangleNamed (name : String) : IO UInt32 := do
  match ← Neuna.IO.DiagramCatalog.loadTangle name with
  | .ok ⟨_, _, source⟩ =>
    IO.print (reportTangle name source)
    IO.print (reportTangleCodes name source)
    return 0
  | .error error => IO.eprintln error; return 1

/-- Print the trees of the named tangles, `omega_3a_left` and `omega_3a_right` by default. -/
def main (args : List String) : IO UInt32 := do
  let names := if args.isEmpty then defaultNames else args
  let codes ← names.mapM reportTangleNamed
  return codes.foldl (fun acc code => if code == 0 then acc else code) 0
