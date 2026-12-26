/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.IO.DiagramCatalog
meta import Neuna.IO.DiagramCatalog

/-! Runnable catalog consumer: successful output is read from the constructed dart model. -/

public section

/-- Load one named catalog entry and report its model dimensions. Errors exit nonzero. -/
def main (args : List String) : IO UInt32 := do
  let [kind, path, group, entry] := args |
    IO.eprintln "usage: LoadDiagram.lean (knot|tangle) CATALOG.toml SECTION ENTRY"
    return 2
  match kind with
  | "knot" =>
    match ← Neuna.IO.DiagramCatalog.loadKnot path group entry with
    | .ok ⟨n, diagram⟩ =>
      IO.println (s!"OrientedDiagram: {n} crossings, {4 * n} darts, " ++
        s!"{diagram.freeCircleTotal} free circles; planar wiring checked")
      return 0
    | .error error => IO.eprintln error; return 1
  | "tangle" =>
    match ← Neuna.IO.DiagramCatalog.loadTangle path group entry with
    | .ok ⟨n, m, tangle⟩ =>
      IO.println (s!"Tangle: {n} crossings, {2 * m} boundary ends, " ++
        s!"{4 * n + 2 * m} darts, {tangle.freeCircles} free circles; disk wiring checked")
      return 0
    | .error error => IO.eprintln error; return 1
  | _ => IO.eprintln "kind must be knot or tangle"; return 2
