"""Temporary-fixture regressions for the manuscript shadow utility."""

from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


SCRIPT = Path(__file__).with_name("shadow_tree.py")


class ShadowTreeTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.book = Path(self.temporary.name) / "book with spaces"
        self.source = self.book / "chapters"
        (self.source / "one/two/three").mkdir(parents=True)
        (self.source / "empty").mkdir()
        (self.source / "chapter.tex").write_text("manuscript\n")
        (self.source / "one/two/three/section.tex").write_text("section\n")
        (self.source / "one/image.png").write_bytes(b"asset")
        self.shadow = self.book / "shadow"

    def run_command(self, operation):
        return subprocess.run([sys.executable, "-B", str(SCRIPT), operation,
                               "--book-dir", str(self.book)],
                              cwd=self.temporary.name, capture_output=True, text=True)

    def sync(self):
        result = self.run_command("sync")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        return result

    def snapshot(self):
        return {p.relative_to(self.book): (p.read_bytes(), p.stat().st_mtime_ns,
                                          p.stat().st_ino)
                for p in self.book.rglob("*") if p.is_file()}

    def test_empty_recursive_mirror_without_assets_or_links(self):
        self.sync()
        self.assertTrue((self.shadow / "chapters/empty").is_dir())
        self.assertEqual((self.shadow / "chapters/empty/.gitkeep").read_bytes(), b"")
        for relative in ("chapters/chapter.tex", "chapters/one/two/three/section.tex",
                         "undecided.tex", "retired.tex"):
            path = self.shadow / relative
            self.assertEqual(path.read_bytes(), b"")
            self.assertFalse(path.is_symlink())
            self.assertEqual(path.stat().st_nlink, 1)
        self.assertFalse((self.shadow / "chapters/one/image.png").exists())
        self.assertEqual(self.run_command("check").returncode, 0)

    def test_sync_is_idempotent_and_preserves_staged_contents(self):
        self.sync()
        for relative in ("chapters/chapter.tex", "undecided.tex", "retired.tex"):
            (self.shadow / relative).write_text("% staged\ntext\n")
        before = self.snapshot()
        self.sync()
        self.assertEqual(self.snapshot(), before)
        (self.source / "new.tex").write_text("new manuscript")
        self.sync()
        for relative, attributes in before.items():
            path = self.book / relative
            self.assertEqual((path.read_bytes(), path.stat().st_mtime_ns,
                              path.stat().st_ino), attributes)
        self.assertEqual((self.shadow / "chapters/new.tex").read_bytes(), b"")
        self.assertEqual(self.run_command("check").returncode, 0)

    def test_status_counts_lines_bytes_and_categories(self):
        self.sync()
        (self.shadow / "chapters/chapter.tex").write_bytes("α\nbody".encode())
        (self.shadow / "undecided.tex").write_text("undecided\n")
        (self.shadow / "retired.tex").write_text("retired\n")
        (self.shadow / "chapters/one/two/three/section.tex").write_text(" \t\n\u2003")
        (self.shadow / "README.md").write_text("Documentation is not staged LaTeX.")
        result = self.run_command("status")
        self.assertEqual(result.returncode, 0)
        self.assertIn("chapters/chapter.tex | 2 | 7 | destination", result.stdout)
        self.assertIn("Nonempty shadow files: 3", result.stdout)
        self.assertIn("Destination files awaiting integration: 1", result.stdout)
        self.assertIn("Undecided files awaiting a destination: 1", result.stdout)
        self.assertIn("Retired files (excluded from integration): 1", result.stdout)
        self.assertEqual(self.run_command("check").returncode, 0)

    def test_missing_orphaned_and_read_only_check(self):
        self.sync()
        (self.shadow / "chapters/chapter.tex").unlink()
        (self.shadow / "chapters/old.tex").write_text("keep orphan")
        before = self.snapshot()
        result = self.run_command("check")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("Missing shadow files: 1", result.stdout)
        self.assertIn("Orphaned shadow files: 1", result.stdout)
        self.assertEqual(self.snapshot(), before)
        result = self.run_command("sync")
        self.assertNotEqual(result.returncode, 0)  # The orphan still needs a decision.
        self.assertEqual((self.shadow / "chapters/old.tex").read_text(), "keep orphan")
        self.assertEqual((self.shadow / "chapters/chapter.tex").read_bytes(), b"")

    def test_file_directory_conflicts_block_sync(self):
        self.sync()
        (self.shadow / "chapters/chapter.tex").unlink()
        (self.shadow / "chapters/chapter.tex").mkdir()
        (self.source / "blocked").mkdir()
        (self.source / "blocked/note.tex").write_text("source")
        (self.shadow / "chapters/blocked").write_text("do not replace")
        before = self.snapshot()
        for operation in ("check", "sync"):
            result = self.run_command(operation)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("expected a real directory", result.stdout)
            self.assertIn("expected a regular .tex file", result.stdout)
        self.assertEqual(self.snapshot(), before)

    def test_symlink_directory_is_not_followed(self):
        self.sync()
        outside = Path(self.temporary.name) / "outside"
        outside.mkdir()
        (self.source / "linked").mkdir()
        (self.source / "linked/note.tex").write_text("source")
        (self.shadow / "chapters/linked").symlink_to(outside, target_is_directory=True)
        result = self.run_command("sync")
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(list(outside.iterdir()), [])

    def test_missing_bucket_and_missing_empty_directory(self):
        self.sync()
        (self.shadow / "retired.tex").unlink()
        (self.shadow / "chapters/empty/.gitkeep").unlink()
        (self.shadow / "chapters/empty").rmdir()
        result = self.run_command("check")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("retired.tex", result.stdout)
        self.assertIn("chapters/empty", result.stdout)
        self.sync()

    def test_missing_source_is_error_without_creating_shadow(self):
        result = subprocess.run([sys.executable, "-B", str(SCRIPT), "sync",
                                 "--book-dir", str(self.book / "absent")],
                                capture_output=True, text=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertFalse((self.book / "absent/shadow").exists())


if __name__ == "__main__":
    unittest.main()
