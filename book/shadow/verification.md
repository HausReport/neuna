# Initial shadow-tree verification

The shadow tree was created without copying manuscript or research-note content.

| Item | Count |
| --- | ---: |
| Manuscript `.tex` files under `book/chapters/` | 210 |
| Matching shadow chapter `.tex` files | 210 |
| Empty staging buckets (`undecided.tex`, `retired.tex`) | 2 |
| Total new zero-byte shadow `.tex` files | 212 |
| Manuscript descendant directories | 14 |
| Shadow directories, including `shadow/` and `shadow/chapters/` | 16 |
| Missing files/directories, orphans, structural conflicts | 0 |
| Non-whitespace staged files | 0 |
| Empty-directory Git markers | 1 |

All 212 `.tex` files are independent regular files, not symbolic or hard links.
Directory and filename spelling matches the manuscript, including nested paths.
No figures or other assets were duplicated. The tree is staged in Git so its
empty files are tracked; no commit or push was performed.

## Commands verified

```sh
python3 book/scripts/shadow_tree.py sync
python3 book/scripts/shadow_tree.py status
python3 book/scripts/shadow_tree.py check
python3 -B -m unittest discover -s book/scripts -p test_shadow_tree.py -v
```

Two further real-tree sync runs created nothing. File/directory modification
times, inodes and file-content hashes were unchanged across repeated sync,
status and check. Commands also worked with `/tmp` as the working directory.

All eight temporary-fixture tests passed. They cover recursive and empty
directories, excluding assets, zero-byte creation without links, preservation
of existing content, idempotence, adding a new manuscript file, UTF-8 line/byte
counts, whitespace-only files, the undecided/retired distinction, nonempty files
passing check, missing files/buckets/directories, orphans surviving sync,
file/directory conflicts, symlink refusal, and a missing manuscript root.
Discrepancy checks returned nonzero without changing fixture contents.

All 583 pre-existing tracked paths were checked against their initial SHA-256
values or initial absence. None changed. Existing manuscript and Lean sources,
build configuration and unrelated working-tree changes were preserved.
No manuscript build was needed: the existing build inputs were not modified,
and nothing includes the shadow tree in compilation.

Git cannot track an empty directory by itself. The existing manuscript directory
`chapters/desired-qualities/` has no `.tex` descendants, so its shadow receives
a zero-byte `.gitkeep`. Synchronization also supplies such markers for future
empty mirrored directories without removing existing markers or contents.
