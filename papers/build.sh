#!/bin/sh
# Build each PDF exclusively from its upload archive, with no local style search path.
set -eu
cd "$(dirname "$0")"
mkdir -p dist
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
unset TEXINPUTS
export SOURCE_DATE_EPOCH=1797724800 FORCE_SOURCE_DATE=1
for p in ftap ito library; do
    mkdir "$work/$p"
    tar --sort=name --mtime="@$SOURCE_DATE_EPOCH" --owner=0 --group=0 --numeric-owner \
        -czf "$work/$p-arxiv.tar.gz" -C "$p" "$p.tex" -C ../common mathfin-paper.sty
    (
        cd "$work/$p"
        tar -xzf "../$p-arxiv.tar.gz"
        for _ in 1 2 3; do
            pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error "$p.tex" >/dev/null \
                || { tail -30 "$p.log"; exit 1; }
        done
        if grep -E 'Overfull|Missing character|undefined (references|citations)|LaTeX Warning:|multiply defined|Rerun to get' "$p.log"; then
            exit 1
        fi
        pdfinfo "$p.pdf" | grep '^Pages:'
    )
    cp "$work/$p/$p.pdf" "$p/$p.pdf"
    cp "$work/$p-arxiv.tar.gz" dist/
done
python3 make_notes.py
(cd dist && sha256sum *-arxiv.tar.gz > SHA256SUMS)
