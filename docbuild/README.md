# Lean API documentation

This nested Lake project adds doc-gen4 without making it a dependency of the
ordinary Neuna build. It shares the parent project's downloaded packages and
pins doc-gen4 to the same Lean release, `v4.37.0-rc1`.

From the repository root in WSL:

```bash
./docbuild/build.sh
```

The equivalent command from this directory is:

```bash
DOCGEN_SRC=file lake build Neuna:docs
```

`neuna` is the package name used in `[[require]]`; `Neuna` is the library name
used in the documentation target. Plain `lake build` here has no default target.
Run the usual `lake build` from the parent directory to check the Lean project.

The first documentation build compiles doc-gen4 and processes imported libraries,
including the selected Mathlib modules and Lean's core libraries, so it is much larger than a normal
Neuna rebuild. Later builds reuse cached output. Generated files stay under
`.lake/` and are ignored by Git.

To view the generated site, run from this directory:

```bash
python3 -m http.server 8000 --bind 127.0.0.1 --directory .lake/build/doc
```

Then open <http://localhost:8000/Neuna.html> for the library, or
<http://localhost:8000/> for the index. Serve it over HTTP so its search and
navigation can load their data; opening `index.html` directly is insufficient.
The build script uses local source links because this checkout has no Git remote.

When the parent project's dependencies change, refresh the nested manifest:

```bash
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update neuna
```

When changing Lean versions, update both toolchain files and doc-gen4's `rev`,
then refresh its pinned dependencies with:

```bash
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update doc-gen4
```

Keep `lake-manifest.json` with the configuration; it pins the generator's
transitive dependencies. The setup follows the
[doc-gen4 instructions](https://github.com/leanprover/doc-gen4#usage).
