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

/-- Build the book.
The version stamp on the title page is not written here: `book/latexmkrc` runs
`book/scripts/write-version.pl` at the start of every latexmk build, so the
stamp has one implementation and every build path -- this one, a bare
`latexmk`, and CI -- produces the same title page. -/
def main : IO Unit := do
  let root ← git #["rev-parse", "--show-toplevel"]

  let bookDir : System.FilePath := System.FilePath.mk root / "book"

  IO.println "Building book..."

  runCommand bookDir "latexmk" #[
    "-lualatex",
    "-interaction=nonstopmode",
    "-halt-on-error",
    "main.tex"
  ]

  IO.println "Book build complete."
