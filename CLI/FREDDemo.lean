/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.FRED.Visitors.Print
public import Neuna.IO.DiagramCatalog
meta import Neuna.FRED.Visitors.Print
meta import Neuna.IO.DiagramCatalog

/-!
# FRED demo: build one smoothing tree, then read it

Run from the repository root:

    lake exe fred-demo
    lake exe fred-demo omega_1a_left omega_1a_right

Every name is an entry of the library's tangle catalog; no path, section or field is named here.
Each entry is reported twice over the same tree. The first report is one line per node: its address,
the crossings it has already resolved (`-` unsmoothed, `A`/`B` the weight `A` or `B` **of that
crossing**, which is not the same joint at every crossing), then the strand, graph and collision
counts and the signed free-circle counts of that partial trace. The second is one block per node
with each free circle's visits, their turn signs and crossing labels; no turn is summed and no sense
is recomputed, and a source circle with no darts has an empty turn list.

The work is in the library: `Neuna.IO.DiagramCatalog.loadTangle` reads and disk-checks the entry,
`Neuna.FRED.Visitors.reportTangle` and `reportTangleTurns` build the tree and render it. This
file loads, prints, and picks an exit code — that is all a client should have to do.
-/

public section

open Neuna Neuna.Representations Neuna.FRED Neuna.FRED.Visitors

/-- The entries reported when the program is given no names. -/
def defaultNames : List String := ["omega_3a_left", "omega_3a_right"]

/-- The crossing priority the demo builds its tree with: crossing `0` first, then `2`, then `1`,
then the least unsmoothed crossing. The tree has the same nodes for any priority, so this only fixes
the order the addresses are read in. -/
def crossingOrder : List Nat := [0, 2, 1]


def reportEntry (name : String) : IO UInt32 := do
  match ← Neuna.IO.DiagramCatalog.loadTangle name with
  | .ok ⟨_, _, source⟩ =>
    IO.print (reportTangle name source (order := crossingOrder))
    IO.print (reportTangleCodes name source (order := crossingOrder))
    IO.print (reportTangleTurns name source (order := crossingOrder))
    return 0
  | .error error => IO.eprintln error; return 1

/- Report one catalog entry: its tree's observations, then its free circles' turns. -/
/- def reportEntry (name : String) : IO UInt32 := do
  match ← Neuna.IO.DiagramCatalog.loadTangle name with
  | .ok ⟨_, _, source⟩ =>
    IO.print (reportTangle name source (order := crossingOrder))
    IO.print (reportTangleTurns name source (order := crossingOrder))
    return 0
  | .error error => IO.eprintln error; return 1 -/

/-- Print the tree and free-circle turns of the named tangles, `omega_3a_left` and `omega_3a_right`
by default. -/
def main (args : List String) : IO UInt32 := do
  let names := if args.isEmpty then defaultNames else args
  let codes ← names.mapM reportEntry
  return codes.foldl (fun acc code => if code == 0 then acc else code) 0
