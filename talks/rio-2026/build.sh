#!/bin/sh
# Build the RiO 2026 deck: two pdfLaTeX passes in a scratch directory, PDF beside the source.
#   ./build.sh            writes rio-2026.pdf
# Needs TeX Live with beamer, the metropolis theme, pgfplots, tcolorbox, fancyvrb, qrcode,
# microtype, appendixnumberbeamer, booktabs, and the Fira Sans, Fira Mono and newtxsf fonts
# (texlive-fonts-extra).
set -eu
here=$(cd "$(dirname "$0")" && pwd)
out=${TALK_BUILD_DIR:-"$here/.build"}
mkdir -p "$out"
cd "$here"
for pass in 1 2; do
  pdflatex -interaction=nonstopmode -halt-on-error -output-directory="$out" rio-2026.tex \
    > "$out/pass$pass.log" 2>&1 || { grep -n -A8 '^!' "$out/rio-2026.log" | head -60; exit 1; }
done
cp "$out/rio-2026.pdf" "$here/rio-2026.pdf"
grep -c 'Overfull' "$out/rio-2026.log" | sed 's/^/overfull boxes: /'
echo "wrote $here/rio-2026.pdf"
