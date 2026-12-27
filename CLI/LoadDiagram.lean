/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.IO.DiagramCatalog
meta import Neuna.IO.DiagramCatalog

/-!
# Catalog dimensions

Run from the repository root, after a build:

    lake exe load-diagram knot 3at_1
    lake exe load-diagram tangle omega_3a_left

The report is read from the constructed dart model, not from the code. Every name is an entry of the
library's catalog; `Neuna.IO.DiagramCatalog` does the reading.
-/

public section

open Neuna.Clean Neuna.Representations

/-- Load one named catalog entry and report its model dimensions. Errors exit nonzero. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | "knot" :: name :: _ =>
    match ← Neuna.IO.DiagramCatalog.loadLink name with
    | .ok ⟨n, diagram⟩ => IO.println (OrientedDiagram.summary (n := n) diagram); return 0
    | .error error => IO.eprintln error; return 1
  | "tangle" :: name :: _ =>
    match ← Neuna.IO.DiagramCatalog.loadTangle name with
    | .ok ⟨n, m, tangle⟩ => IO.println (Tangle.summary (n := n) (m := m) tangle); return 0
    | .error error => IO.eprintln error; return 1
  | _ =>
    IO.eprintln "usage: LoadDiagram.lean (knot|tangle) NAME"
    return 2
