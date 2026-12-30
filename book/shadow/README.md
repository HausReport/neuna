# Manuscript shadow tree

This is an editorial staging area, organized by the intended destination of
each passage. The paths under `chapters/` mirror `book/chapters/`; new `.tex`
files start empty. These files are **not manuscript inputs** and must not be
added to the book build. Figures and other assets are not copied here.
Empty mirrored directories receive a zero-byte `.gitkeep` so Git can retain
them. These markers are not staged manuscript material and are never removed
automatically when a directory later gains content.

## Commands

From the repository root:

```sh
python3 book/scripts/shadow_tree.py sync
python3 book/scripts/shadow_tree.py status
python3 book/scripts/shadow_tree.py check
```

The utility locates the book relative to its own script, independently of the
working directory. It uses only Python's standard library. `--book-dir PATH`
can select a temporary book directory for testing.

- **sync** creates missing directories and zero-byte `.tex` files, including
  `undecided.tex` and `retired.tex`. Existing files and contents are preserved.
  It reports orphans without deleting, renaming, moving or truncating anything.
  Structural conflicts block synchronization; they are never overwritten.
- **status** is read-only. It lists non-whitespace `.tex` files with paths
  relative to this directory, logical line counts and raw byte counts. A final
  line without a newline counts as a line. Comments count as staged content;
  whitespace-only files do not. Documentation such as this README is excluded.
  The summary distinguishes destination material, undecided material, retired
  material and staged text in orphaned files.
- **check** is read-only and returns nonzero for missing directories/files,
  orphaned `.tex` files or structural conflicts. Nonempty staged files are
  expected and do not make it fail. Symbolic links are reported rather than
  followed. Extra empty directories are left alone.

`sync` also returns nonzero if discrepancies remain, such as an orphan needing
an editorial decision. `status` is informational; use `check` when an exit code
for structural consistency is needed. File-access errors return nonzero.

## Editorial workflow

Append a passage to the shadow file for its intended destination, preserving
the original LaTeX verbatim. A short comment records where it came from and
why it belongs here:

```latex
% --------------------------------------------------
% From: VI.1 Local Smoothings
% Reason: Requires definition of orientation compatibility.
% --------------------------------------------------

<original LaTeX verbatim>
```

Research-note material can be staged in the same way:

```latex
% --------------------------------------------------
% From: Research Notes A.26.1
% Reason: Alternative proof of componentwise balance.
% --------------------------------------------------

<original LaTeX verbatim>
```

Use `undecided.tex` when a destination is not yet chosen. Use `retired.tex`
for material deliberately excluded from the manuscript; it is not counted as
awaiting integration. When revising a manuscript section, consult its shadow
file. Remove staged material once its disposition has been settled. Git keeps
the revision history. Resolve orphans manually after inspecting their contents.

No database, relocation register or additional identifiers are involved.

## Utility tests

```sh
python3 -B -m unittest discover -s book/scripts -p test_shadow_tree.py -v
```

These use temporary fixtures, never the actual manuscript or staged passages.
Initial verification is recorded in [verification.md](verification.md).
