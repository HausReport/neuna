#!/usr/bin/env bash
# Quick Chapter II draft. Run from any directory; requires LuaLaTeX.
# Bibliography, indices and references to other chapters may be incomplete.
set -euo pipefail

book_dir="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$book_dir"
output_dir=.preview/chapter-2
mkdir -p "$output_dir"

cat > "$output_dir/chapter-2-preview.tex" <<'TEX'
\documentclass[11pt,twoside,openany]{amsbook}
\newcommand{\BookMode}{draft}
\newcommand{\BookEdition}{}
\input{preamble}
\begin{document}
\mainmatter
\setcounter{chapter}{1}
\input{chapters/combinatorial-maps}
\end{document}
TEX

for pass in 1 2; do
    echo "Chapter II preview: LuaLaTeX pass $pass/2"
    if ! lualatex -no-shell-escape -interaction=nonstopmode -halt-on-error \
        -output-directory="$output_dir" "$output_dir/chapter-2-preview.tex" \
        > "$output_dir/build-output.txt" 2>&1; then
        tail -n 60 "$output_dir/build-output.txt"
        exit 1
    fi
done

printf 'Preview: %s/%s/chapter-2-preview.pdf\n' "$book_dir" "$output_dir"
