import QuadDart.Examples.Diagnostics

/-- Run with lake env lean --run DiagnosticsDemo.lean after lake build. -/
def main : IO Unit := do
  for (title, code) in QuadDart.Examples.catalog do
    IO.println (← IO.ofExcept (QuadDart.diagnosticsFromNeuna title code))
    IO.println ""
