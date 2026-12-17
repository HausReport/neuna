import Lean

open System

/-- Execute a Git command and return its trimmed output. -/
def git (args : Array String) : IO String := do
  let result ← IO.Process.output {
    cmd := "git"
    args := args
  }
  if result.exitCode != 0 then
    throw <| IO.userError result.stderr
  return result.stdout.trimAscii.toString

/-- Execute an external command, displaying its output. -/
def runCommand (dir : System.FilePath) (cmd : String)
    (args : Array String) : IO Unit := do
  let child ← IO.Process.spawn {
    cmd := cmd
    args := args
    cwd := some dir
    stdin := .inherit
    stdout := .inherit
    stderr := .inherit
  }
  let code ← child.wait
  if code != 0 then
    throw <| IO.userError s!"{cmd} failed with exit code {code}"

/-- Generate the LaTeX version metadata for the book. -/
def main : IO Unit := do
  let root ← git #["rev-parse", "--show-toplevel"]

  let version ← git #[
    "describe", "--tags", "--match", "book-v*", "--always"
  ]

  let commit ← git #["rev-parse", "--short", "HEAD"]

  let commitDate ← git #[
    "show", "-s", "--format=%cs", "HEAD"
  ]

  let status ← git #["status", "--porcelain"]

  let version :=
    if status.isEmpty then version
    else version ++ "-dirty"

  let dir : FilePath :=
    FilePath.mk root / "book" / "generated"

  let file := dir / "version.tex"

  let contents :=
    "% Automatically generated. Do not edit.\n" ++
    "\\newcommand{\\BookVersion}{" ++ version ++ "}\n" ++
    "\\newcommand{\\BookCommit}{" ++ commit ++ "}\n" ++
    "\\newcommand{\\BookCommitDate}{" ++ commitDate ++ "}\n"

  IO.FS.createDirAll dir
  IO.FS.writeFile file contents

  IO.println s!"Generated {file}"
  IO.println s!"Book version: {version}"

    let bookDir := System.FilePath.mk root / "book"

  IO.println "Building book..."

  runCommand bookDir "latexmk" #[
    "-lualatex",
    "-interaction=nonstopmode",
    "-halt-on-error",
    "main.tex"
  ]

  IO.println "Book build complete."
