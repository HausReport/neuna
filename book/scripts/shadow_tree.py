#!/usr/bin/env python3
"""Maintain empty destination files for manuscript revision; never replace staged text."""

import argparse
import os
from pathlib import Path
import stat
import sys


def scan(root):
    """List real directories and regular .tex files without following symbolic links."""
    directories, files, conflicts = set(), set(), []
    if not os.path.lexists(root):
        return directories, files, conflicts
    if root.is_symlink() or not root.is_dir():
        return directories, files, [f"{root}: expected a real directory"]

    def failed(error):
        raise error

    for current, names, leaves in os.walk(root, followlinks=False, onerror=failed):
        current = Path(current)
        directories.add(current)
        for name in names[:]:
            path = current / name
            if path.is_symlink():
                conflicts.append(f"{path}: symbolic link instead of a real directory")
                names.remove(name)
        for name in leaves:
            path = current / name
            if path.suffix != ".tex":
                continue
            if path.is_symlink() or not stat.S_ISREG(path.lstat().st_mode):
                conflicts.append(f"{path}: expected a regular .tex file")
            else:
                files.add(path)
    return directories, files, conflicts


def inspect(book):
    """Compare manuscript structure with its shadow, including the two staging buckets."""
    source = book / "chapters"
    shadow = book / "shadow"
    source_dirs, source_files, conflicts = scan(source)
    if not os.path.lexists(source):
        conflicts.append(f"{source}: manuscript directory is missing")
    actual_dirs, actual_files, shadow_conflicts = scan(shadow)
    conflicts.extend(shadow_conflicts)
    expected_dirs = {shadow, shadow / "chapters"}
    expected_dirs.update(shadow / "chapters" / p.relative_to(source) for p in source_dirs)
    corresponding = {shadow / "chapters" / p.relative_to(source) for p in source_files}
    expected_files = corresponding | {shadow / "undecided.tex", shadow / "retired.tex"}
    for path in expected_dirs:
        if os.path.lexists(path) and (path.is_symlink() or not path.is_dir()):
            conflicts.append(f"{path}: expected a real directory")
    for path in expected_files:
        if os.path.lexists(path) and (path.is_symlink() or not path.is_file()):
            conflicts.append(f"{path}: expected a regular .tex file")
    return {
        "shadow": shadow,
        "source_files": source_files,
        "corresponding": corresponding & actual_files,
        "files": actual_files,
        "missing_files": expected_files - actual_files,
        "missing_dirs": expected_dirs - actual_dirs,
        "orphans": actual_files - expected_files,
        "conflicts": sorted(set(conflicts)),
    }


def discrepancies(state):
    """Nonempty files are material to integrate, not structural errors."""
    return any(state[key] for key in ("missing_files", "missing_dirs", "orphans", "conflicts"))


def report(state):
    """Print structure counts and the paths that need attention."""
    print(f"Total manuscript .tex files: {len(state['source_files'])}")
    print(f"Total corresponding shadow .tex files: {len(state['corresponding'])}")
    for key, title in (("missing_files", "Missing shadow files"),
                       ("missing_dirs", "Missing shadow directories"),
                       ("orphans", "Orphaned shadow files")):
        print(f"{title}: {len(state[key])}")
        for path in sorted(state[key]):
            print(f"  {path.relative_to(state['shadow']).as_posix() or '.'}")
    print(f"Structural conflicts: {len(state['conflicts'])}")
    for conflict in state["conflicts"]:
        print(f"  {conflict}")


def status(state):
    """Report non-whitespace staged LaTeX, counting bytes and logical text lines."""
    categories = {"destination": 0, "undecided": 0, "retired": 0, "orphaned": 0}
    print("Staged material (path | lines | bytes | category):")
    for path in sorted(state["files"]):
        data = path.read_bytes()
        text = data.decode("utf-8", errors="replace")
        if not text.strip():
            continue
        relative = path.relative_to(state["shadow"])
        if path in state["orphans"]:
            category = "orphaned"
        elif relative.as_posix() in ("undecided.tex", "retired.tex"):
            category = relative.stem
        else:
            category = "destination"
        categories[category] += 1
        print(f"  {relative.as_posix()} | {len(text.splitlines())} | {len(data)} | {category}")
    print(f"Nonempty shadow files: {sum(categories.values())}")
    print(f"Destination files awaiting integration: {categories['destination']}")
    print(f"Undecided files awaiting a destination: {categories['undecided']}")
    print(f"Retired files (excluded from integration): {categories['retired']}")
    print(f"Orphaned files containing staged material: {categories['orphaned']}")


def main(argv=None):
    """Run sync, status or read-only check against this book or a temporary fixture."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("operation", choices=("sync", "status", "check"))
    parser.add_argument("--book-dir", type=Path, default=Path(__file__).resolve().parents[1],
                        help="book directory (default: the book containing this script)")
    args = parser.parse_args(argv)
    try:
        state = inspect(args.book_dir.resolve())
        if args.operation == "sync" and not state["conflicts"]:
            for path in sorted(state["missing_dirs"], key=lambda p: (len(p.parts), p)):
                path.mkdir(exist_ok=True)
            created = 0
            for path in sorted(state["missing_files"]):
                try:
                    with path.open("xb"):
                        pass
                    created += 1
                except FileExistsError:
                    pass  # Never replace a file that appeared after inspection.
            markers = 0
            for path in sorted(scan(state["shadow"] / "chapters")[0]):
                if not any(path.iterdir()):
                    try:
                        with (path / ".gitkeep").open("xb"):
                            pass
                        markers += 1
                    except FileExistsError:
                        pass
            print(f"Created directories: {len(state['missing_dirs'])}; empty files: {created}; "
                  f"empty-directory markers: {markers}")
            state = inspect(args.book_dir.resolve())
        report(state)
        if args.operation == "status":
            status(state)
            return 0
        return int(discrepancies(state))
    except OSError as error:
        print(f"shadow_tree: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
