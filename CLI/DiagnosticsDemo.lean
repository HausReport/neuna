/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Examples.Diagnostics
meta import Examples.Diagnostics

/-!
# Diagnostics demo

Run from the repository root, after a build:

    lake env lean --run CLI/DiagnosticsDemo.lean

Reads every catalog entry once and prints the diagnostics the library derives from its code. The
work is in `Neuna` and `Examples.Diagnostics`; this file loops and prints.
-/

public section

/-- Print the diagnostics of every catalog entry. -/
def main : IO Unit := do
  for (title, code) in Examples.Diagnostics.catalog do
    IO.println (← IO.ofExcept (Neuna.diagnosticsFromGaussCode title code))
    IO.println ""
