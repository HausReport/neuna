# Computational Knot Theory

T. J. Willis · *Combinatorial Representations, Algorithms, and Formal Proofs in Lean 4*

Open `main.tex` in TeXworks. Keep the repository layout. The example reads
`../Neuna/Knots/Trefoil.lean` as UTF-8 text. A native Windows checkout
works independently of WSL, Lean, Lake, Git, Python and shell escape.

## Windows setup

Update MiKTeX in MiKTeX Console. Enable installation of missing packages or
install the following groups and their dependencies through the Packages tab.

- LuaLaTeX, `luaotfload`, `fontspec`, `lm` (Latin Modern), `juliamono`.
- `amscls` (amsbook), `amsmath`, `amsfonts`, `mathtools`, `geometry`,
  `booktabs`, `graphics`, `xcolor` and `etoolbox`.
- `pgf` (TikZ), `tikz-cd`, `marginnote`, `fancyvrb` and `fvextra`.
- `hyperref`, `bookmark`, `cleveref`, `imakeidx` and MakeIndex.
- `biblatex` and Biber. Update both together.

JuliaMono is the additional typeface. LuaLaTeX loads `JuliaMono-Regular.ttf`
by filename from the TeX tree. No Windows font installation is needed.
Check `kpsewhich JuliaMono-Regular.ttf` if font loading fails. Install
`juliamono`, refresh the filename database and, if necessary, run
`luaotfload-tool --update --force`. On Linux use TeX Live with the corresponding
LaTeX recommended, extra, pictures, LuaTeX, fonts, BibLaTeX and Biber packages.
If JuliaMono is missing, put its upstream regular TTF in
`TEXMFHOME/fonts/truetype/public/juliamono/`. Find that root with
`kpsewhich -var-value=TEXMFHOME`.

## Building

In `main.tex` change `\providecommand{\BookMode}{draft}` to use `publication`
to omit the draft mark, temporary notes and task list. Rebuild through stable
references after switching. A single pass may still show old contents entries.
The optional `\BookEdition`, `\BookVersion` and `\BookRevision` accept plain text.

From PowerShell in `book/` run one of the following commands. Each build
overrides the source setting for that run and writes `main.pdf`.

```powershell
.\build.ps1 draft
.\build.ps1 publication
.\build.ps1 clean
```

From another directory use `& '.\My Projects\neuna\book\build.ps1' draft`
with your own path. Windows policy may block unsigned scripts on network shares.
Use a local checkout or manual commands in that case. Clean removes only named
main-job products including `main.pdf` and the three index jobs. It preserves
`figures/`, `generated/`, all sources and other PDFs.

### TeXworks

1. Save as UTF-8. Open `main.tex` and choose **LuaLaTeX** from the typesetting
   dropdown. In Preferences → Typesetting → Processing tools check that LuaLaTeX
   uses `-synctex=1` before the filename. Keep the built-in PDF viewer enabled.
   Use the context menu to jump between source and preview. Subfiles point to
   the root with `% !TeX root = ../main.tex`.
2. Typeset once to create `main.bcf` and the index files. Initial missing
   citations and indexes are expected. Ordinary editing only needs LuaLaTeX.
3. Run Biber on `main`, then typeset again. Run MakeIndex on each index and
   typeset twice more. TeXworks can use a processing tool with program `biber`
   and argument `main`, and three `makeindex` tools with one filename each.
   Alternatively run this sequence in a terminal in `book/`.

```text
lualatex -no-shell-escape -synctex=1 main.tex
biber main
lualatex -no-shell-escape -synctex=1 main.tex
makeindex main.idx
makeindex notation.idx
makeindex declarations.idx
lualatex -no-shell-escape -synctex=1 main.tex
lualatex -no-shell-escape -synctex=1 main.tex
```

If page numbers change, repeat indexing and LuaLaTeX until stable. Inspect
`main.log`, `main.blg` and the three `.ilg` files. Manual `imakeidx` mode
prints reminders even after successful processing. A disabled EPS converter
warning is harmless with PDF, PNG and TikZ. No shell escape is needed.

Optional automation uses `latexmk main.tex` from this directory with the
included `latexmkrc`. Only that route requires latexmk and a Perl interpreter.

### Standalone research notes

From the repository root, run:

```text
lake exe book research-notes
```

This builds only `appendices/research-notes.tex`, using the shared book preamble
and a standalone contents page. It runs LuaLaTeX twice, without Biber or
MakeIndex. References outside the notes and bibliography entries may remain
unresolved; this is a quick draft for organizing the material.

The PDF is `.preview/research-notes/research-notes-preview.pdf` under `book/`.
All preview build files stay in that ignored directory. The full-book command
`lake exe book` is unchanged.

## Authoring

`preamble.tex` centralizes the US Letter page block, margins, running style and
package order. The two-sided 11-point layout reserves a 39 mm annotation column
in a 51 mm outer margin. A blank verso before chapter 1 is intentional.
Add `\input{chapters/name}` in `main.tex`. Put `\appendix` before appendices.
The appendix `document-features.tex` is a compact reference for the
document's LaTeX, Lean-listing, and editorial features; it is not a
mathematical chapter.

### Statements and references

`styles/neuna-math.sty` assigns theorem, lemma, proposition, corollary,
conjecture, definition, example, problem, exercise and remark one continuous
sequence. Add a star for an unnumbered statement. Proof, hint and solution
are unnumbered. Put `\qedhere` in a final display. Use exercises for the
reader and problems for research questions or unfinished work.

Put `\label` immediately after a statement opens or after a float caption.
Use `\cref` mid-sentence, `\Cref` to begin, `\eqref` for a parenthesized
equation number and `\ref` for the number alone. Use the listing label key.
Each of equations, figures, tables and listings has its own global sequence.
Chapter 2 should have Lemma 11, equation (2), Figure 6, Table 2 and Listing 3.
Its opening should identify Definition 1, Lemma 2 and Theorem 3 separately.

### Lean

`styles/neuna-lean.sty` uses page-breakable, wrapping verbatim text. Put the
terminator alone on a line. Numbers can be `left`, `right` or `none` (default).
The optional `source` is printed as a filename. Omit both range keys for
a whole file. Line ranges are inclusive and start at 1. Recheck the selected
lines after library edits. Keep captions short for the list of listings.

```latex
\begin{leancode}[caption={Identity},label={lst:id},numbers=left]
def identity (n : ℕ) : ℕ := n
\end{leancode}
\begin{leanoutput}
42
\end{leanoutput}
\leaninput[caption={Trefoil},label={lst:trefoil},firstline=30,lastline=33,
  source={Neuna/Knots/Trefoil.lean}]{../Neuna/Knots/Trefoil.lean}
```

Use `\lean{Nat.add_comm}` inline and `\leanref{Neuna.trefoilRight_wellFormed}`
for an indexed declaration. Underscores are literal. Names are typeset
without checking Lean. Permanent markers are `\verified`, `\tested`,
`\classicalresult`, `\openformalization` and `\conjectural`. State what
each proof or computation covers.

### Editorial work

Use `\marginnote{...}` for a permanent mathematical aside. Draft tasks use
`\todo`, `\sectiontodo`, `\missingproof`, `\missingfigure`, `\checkcitation`
or `\formalize`. All accept `[author=TJW]` or `[inline,author=TJW]`.
Place them in the relevant passage. Editorial Tasks links back to each location.
Text wraps in the margin. Choose inline for long notes, crowded pages or a
paragraph near a permanent note. Use plain text or robust LaTeX suitable for
a contents entry. Avoid floats, footnotes, section titles and verbatim text.

### Illustrations and notation

Use a `figure` containing `\centering` and a `tikzpicture`, `tikzcd` or
`\includegraphics[width=.8\linewidth]{figures/name.pdf}`, then caption and
label. PNG works identically. Keep intentional assets in `figures/`. Convert
SVG separately. `generated/` is ignored scratch space.

`styles/neuna-diagrams.sty` defines `strand`, `crossing` (white `gap` preaction),
`vertex`, `dart`, `oriented=.75` (arrow position), `crossing label`, `face`,
`auxiliary`, `boundary point` and `highlight`. Draw faces first, then the
underpass and finally the overpass with `crossing`. Use parallel bends for
multiedges, a highlighted box for a Reidemeister disk, boundary points for
tangles, and matched oriented sides for fundamental polygons. See `figures/local.tex`.

`styles/neuna-notation.sty` centralizes `\Naturals`, `\Integers`, `\Rationals`,
`\Reals`, `\Darts{M}`, `\Perms{X}`, `\permcomp`, `\Edges{M}`, `\Faces{M}`,
`\Paths{M}`, `\crossingsign`, `\linkingnumber`, `\writhe`, `\Kbracket{D}`,
`\Jones{D}`, `\Quandle{K}` and `\diagramiso`. Composition acts right to left.
Ports increase clockwise from north. A southbound overpass and eastbound
underpass give positive determinant in the right/up frame. This follows
Neuna’s Handedness.lean and Basic.lean in Neuna/Representations/GaussDart/.
Neuna's `Smoothing.lean` preserves traversal for positive A and negative B.

### Bibliography and indexes

Use `references.bib` with BibLaTeX entries for books, articles, proceedings,
inproceedings, preprints (unpublished or online with eprint fields), software
(software or misc with version and URL) and online references. Cite with
`\cite{kauffman1987}` or add a locator such as `\cite[chap.~VI]{kauffman1987}`.
Page, section and exercise locators use the same postnote syntax. The publication
year and ISBN follow [Princeton University Press](https://press.princeton.edu/books/paperback/9780691084350/on-knots).

- `\index{crossing!sign}` writes the subject index, `main.idx`.
- `\index[notation]{S@$\Perms{X}$, permutations}` sorts on S in `notation.idx`.
- `\leanref{Neuna.trefoilRight}` writes `declarations.idx` automatically.

Use short ASCII sort keys for symbols. All three MakeIndex jobs are independent.
