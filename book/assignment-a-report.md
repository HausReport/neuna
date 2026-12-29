# Assignment A — book architecture completion

## Structure and scope

The book now has three automatically numbered parts:
I, Foundations (chapters I–III); II, Knots, Links and Their Representations
(chapters IV–VIII); III, The Algebra of Link Invariants (chapters IX–XIII).
Part and chapter numerals are automatic; no chapter number appears in a new label.

| Chapter | Title | Treatment |
| --- | --- | --- |
| I | Graphs | Existing chapter and sections unchanged |
| II | Combinatorial Maps | Existing chapter and sections unchanged |
| III | Knot Universes | Existing chapter and sections unchanged |
| IV | Knots and Links | Existing chapter and sections unchanged |
| V | Gauss Codes and Diagram Representations | New scaffold; 13 section files |
| VI | The Link as a Tree | Existing chapter and sections unchanged |
| VII | Decorated States and Reconstruction | New scaffold; 15 section files |
| VIII | Tangles, Traces and Locality | New scaffold; 13 section files |
| IX | The Algebra of Smoothing | New scaffold; 14 section files |
| X | Requirements for Link Invariants | Existing chapter and sections unchanged |
| XI | Framing, Writhe and Normalization | New scaffold; 12 section files |
| XII | State Sums and Classical Invariants | New scaffold; 9 section files |
| XIII | Information Loss and Distinguishing Power | New scaffold; 12 section files |

All 88 new sections have the specified titles, a separate `.tex` file, and a
chapter-qualified descriptive label such as
`sec:decorated-states-and-reconstruction-cyclic-joint-lists`.
Placeholders contain headings, labels and comments describing their intended
subject; they contain no mathematical exposition or visible TODO annotations.
Existing labels and section ordering were retained.

## Files

- Modified `main.tex`: new part/chapter input structure, stable part labels,
  and automatic Roman part numbering.
- Created seven wrappers, `chapters/<slug>.tex`, and 88 section files under
  the matching `chapters/<slug>/` directories. The complete titles and paths
  are recorded in `assignment-a-validation.json`.
- Updated `the-link-as-a-tree-preview.tex`: chapter counter 4 → 5, so its
  chapter is VI. This existing local wrapper was explicitly ignored and
  untracked; it is now included as a tracked source file so the correction
  survives the commit. `.gitignore` and the preview task are unchanged.
- Created this report and `assignment-a-validation.json`, a static validation
  record, not new build or indexing machinery.
- Moved no files. Changed no existing mathematical source files, chapter
  wrappers, appendix content, figures, tables, proofs, references, styles,
  licensing, Lean listings, Lean sources or publication scripts.

## Validation

Both baseline and subsequent builds used the established `latexmkrc` route:

```text
cd book
latexmk -g -lualatex -interaction=nonstopmode -halt-on-error main.tex
```

Both used the unchanged `BookMode=draft` default. Both completed successfully,
including Biber and all three MakeIndex jobs. The baseline PDF had 353 pages;
the result has 363: seven placeholder-chapter pages, one additional part page,
and two additional contents pages. Neither PDF has a text-empty page.

Preservation checks:

- All 181 protected tracked book files are byte-for-byte unchanged; `main.tex`
  is the only changed previously tracked book file. SHA-256 values are saved
  in the validation record. The preview counter is the separately authorized
  change to a previously untracked source.
- The original 150-file transitive `input` closure is retained in full; all
  95 new chapter/section files are reachable, making 245 input files.
- All 157 other repository source/asset inputs loaded by the baseline are
  unchanged, including the three Lean source files used by listings.
- Existing auxiliary label keys (2,123, including cleveref companion keys)
  remain present. No duplicate labels, missing inputs, unresolved references
  or unresolved citations were introduced.
- All 13 main chapters and all 88 new section titles and numbers occur in the
  generated contents. Every new title was also checked in the PDF contents;
  representative contents and placeholder pages were visually inspected.
- Bibliography `.bbl` content is byte-for-byte identical. Appendices A/B,
  bibliography, all three indices and the editorial task list remain present.

| Preserved source item | Before | After |
| --- | ---: | ---: |
| Theorem environments | 133 | 133 |
| Lemma environments | 22 | 22 |
| Proposition environments | 108 | 108 |
| Corollary environments | 136 | 136 |
| Definition environments | 154 | 154 |
| Proof environments | 345 | 345 |
| Figure environments | 78 | 78 |
| Table environments | 18 | 18 |
| `leancode` environments | 3 | 3 |
| `leaninput` commands | 3 | 3 |

Compiled caption/task entries are unchanged after allowing renumbering and
page movement: 78 figures, 18 tables, seven Lean listings and two editorial
tasks. Index keys are unchanged: the subject, notation and declaration jobs
accepted 160, 42 and 80 entries respectively, with zero rejections or warnings.

Existing warnings were retained rather than polished: one LaTeX command
warning, one fvextra/csquotes warning, two overfull boxes and three manual-index
reminders. Hyperref's existing part-title bookmark warnings increase from
six to nine because there are now three parts; the same three formatting
warnings occur for each part. Underfull-box warnings change from 31 to 30
with altered pagination/reference widths. There are no new warning categories.

## Issues for the later relocation matrix

- Chapter X intentionally retains its entire existing mixture of locality,
  tangle, algebra, normalization, state-sum and information-loss material.
  The new chapters are destinations, not a finished reading sequence; their
  temporary subject overlap with X is intentional.
- Keep both original and future section anchors visible in the relocation
  matrix. Existing labels are often short and global, whereas new placeholder
  labels are chapter-qualified; moving material must not duplicate or break
  the existing reference targets.
- The conditional reconstruction theorem in
  `chapters/the-link-as-a-tree/traces-and-smoothings.tex` remains unchanged.
  Its hypotheses retain original incidence, edge and orientation data. Later
  work must reconcile its scope with stronger joint-based reconstruction
  results and distinguish universes, oriented diagrams and plane placement.
- The tree chapter's introduction describes information forgotten by a leaf.
  Later reconciliation should specify which decorations that leaf retains;
  no wording or mathematical claim was changed here.
- Gauss representations, basepoints and crossing-free components already
  intersect earlier chapters' vocabulary. Record prerequisites and reference
  dependencies before redistributing or merging exposition.
- A/B convention corrections and mathematical consistency/duplication audits
  remain deferred. Before rewriting a theorem, identify its hypotheses and
  its proof status separately from executable checks or open questions.
- Normal part pages and `openany` were retained. No fourth part, new volume,
  open-problem index or publication-workflow changes were introduced.

Assignment B has not begun: no relocation matrix, redistribution or transition
rewriting was performed. This assignment is one book-only commit and is not pushed.
