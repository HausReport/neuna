import Examples.Diagnostics

/-- Run with lake env lean --run DiagnosticsDemo.lean after lake build. -/
def main : IO Unit := do
  for (title, code) in Examples.Diagnostics.catalog do
    IO.println (← IO.ofExcept (Neuna.diagnosticsFromGaussCode title code))
    IO.println ""
