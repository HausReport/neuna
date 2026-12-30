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

/-- Build the book, or a quick standalone research-notes draft when requested.
The version stamp on the title page is not written here: `book/latexmkrc` runs
`book/scripts/write-version.pl` at the start of every latexmk build, so the
stamp has one implementation and every build path -- this one, a bare
`latexmk`, and CI -- produces the same title page. -/
def main (args : List String) : IO Unit := do
  if args == ["--help"] then
    IO.println "Usage: lake exe book [research-notes]\n\nNo argument: build the full book.\nresearch-notes: quick standalone draft (two LuaLaTeX passes)."
    return
  unless args.isEmpty || args == ["research-notes"] do
    throw <| IO.userError "Usage: lake exe book [research-notes]"
  let root ← git #["rev-parse", "--show-toplevel"]

  let bookDir : System.FilePath := System.FilePath.mk root / "book"

  if args == ["research-notes"] then
    let outputDir := bookDir / ".preview" / "research-notes"
    IO.FS.createDirAll outputDir
    IO.println "Building standalone research notes (bibliography and external references may be incomplete)..."
    for _ in [0:2] do
      runCommand bookDir "lualatex" #[
        "-no-shell-escape", "-synctex=1", "-interaction=nonstopmode", "-halt-on-error",
        "-output-directory=.preview/research-notes", "research-notes-preview.tex"
      ]
    IO.println s!"Research notes preview: {outputDir / "research-notes-preview.pdf"}"
    return

  IO.println "Building book..."

  runCommand bookDir "latexmk" #[
    "-lualatex",
    "-interaction=nonstopmode",
    "-halt-on-error",
    "main.tex"
  ]

  IO.println "Book build complete."
