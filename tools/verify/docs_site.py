"""The library's documentation site, generated from the declaration index.

docs/specs/2026-11-05-library-practices-design.md §7. Everything on it comes from the library's
own records, so the site cannot drift from the library:

* ``decl-index.json`` (the Lean environment's account: every public declaration, its statement,
  docstring, attributes and the library declarations it uses);
* the module docstrings and import lists (``tools/verify/library.py``, ``doc_standard.py``);
* the corpus (``benchmarks/*.json``: each entry's status, description and the module it imports);
* the blueprint (``docs/blueprint_nodes.json``, ``docs/blueprint_frontier.toml``);
* the bibliography and the subject vocabulary (``docs/references.bib``, ``docs/subjects.toml``).

Pages: a home page with the headline theorems (docs/landmarks.toml), the worked applications and the
areas of the library; a page per application (MathFinLibExamples/Applications); a page per area and
per module (docstring, imports and importers, corpus entries, every declaration with its statement,
docstring, source and used-by); the blueprint by area and as the program tree (tree.html, with the
corpus placed on it by program_tree.py); the corpus by area and status; the subjects; the references;
a 404 page and a ranked client-side search. The pages live in ``tools/verify/docsite/``.

    python3 -m tools.verify.docs_site decl-index.json --out site

Pure stdlib; the pages load KaTeX (mathematics) and d3 (the tree) from cdnjs, only where used.
CI (`docs-site.yml`) builds it from main's `decl-index` artifact and publishes it to GitHub Pages.
"""

from __future__ import annotations

import argparse
import json
import shutil
import tomllib
from collections import defaultdict
from pathlib import Path

from . import chain_reach
from .decl_index import DeclIndex, IndexedDecl
from .docsite import applications, builder
from .docsite.blueprint import build_blueprint
from .docsite.browse import (AREA_NAMES, build_contracts, build_corpus, build_llms,
                             build_references, build_subjects)
from .docsite.home import build_home
from .docsite.landmarks import (PROBLEMS, TALKS, build_landmarks, build_talks, landmark_card,
                                landmark_path, load_talks)
from .docsite.model import Site, decl_url, section_of
from .docsite.modules import (build_module, build_section, decl_html, worked_examples)
from .docsite.shell import NAV, SITE_PATH, page
from .docsite.statements import Linker, layout
from .docsite.text import _inline, first_sentence, markdown, math_text
from .docsite.tree import build_joints, build_tree
from .downstream import proofs_by_theorem
from .landmarks import LANDMARK_KEYS, load_landmarks

__all__ = ["AREA_NAMES", "DeclIndex", "IndexedDecl", "LANDMARK_KEYS", "Linker", "NAV", "PROBLEMS",
           "SITE_PATH", "Site", "TALKS", "_inline", "applications", "build", "decl_html",
           "first_sentence", "landmark_card", "landmark_path", "layout", "load_landmarks",
           "load_talks", "markdown", "math_text", "proofs_by_theorem", "worked_examples"]

ASSETS = Path(__file__).with_name("site_assets")
BLUEPRINT_NODES = Path("docs/blueprint_nodes.json")
FRONTIER = Path("docs/blueprint_frontier.toml")


def build_404(out: Path) -> None:
    """Pages serves this file for any missing address, at any depth, so its links are from the root."""
    body = f"""<h1>Page not found</h1>
<p class="lede ink2">There is no page at this address. A module may have been renamed or removed.</p>
<p>Search above, or go to the <a href="{SITE_PATH}index.html">home page</a>, the
<a href="{SITE_PATH}applications.html">worked applications</a>, the
<a href="{SITE_PATH}landmarks.html">headline theorems</a> or the
<a href="{SITE_PATH}index.html#areas">areas of the library</a>.</p>"""
    (out / "404.html").write_text(page("Page not found — MathFinLib", body, SITE_PATH, path="404.html"),
                                  encoding="utf-8")


def build(index_path: str | Path, out: str | Path, issues_path: str | Path | None = None,
          frontier_index: str | Path | None = None, examples_index: str | Path | None = None, *,
          revision: str | None = None, require_landmarks: bool = False) -> int:
    site = Site.load(index_path)
    if revision:
        site.idx.require_revision(revision)
    examples = DeclIndex.load(examples_index) if examples_index else None
    if examples:
        site.examples = proofs_by_theorem(site.idx, examples)
    site.applications = applications.load(site.idx, examples)
    if revision and frontier_index:
        DeclIndex.load(frontier_index).require_revision(revision)
    landmarks = load_landmarks(required=require_landmarks)
    if require_landmarks:
        missing = [e["decl"] for e in landmarks if e["decl"] not in site.examples]
        if missing:
            raise ValueError(f"headline results missing worked proofs: {', '.join(missing)}")
    out = Path(out)
    if out.exists():
        shutil.rmtree(out)
    for sub in ("m", "s", "assets"):
        (out / sub).mkdir(parents=True, exist_ok=True)
    for a in ASSETS.iterdir():
        shutil.copy(a, out / "assets" / a.name)
    nodes_json = json.loads(BLUEPRINT_NODES.read_text(encoding="utf-8")) \
        if BLUEPRINT_NODES.exists() else []
    frontier = tomllib.loads(FRONTIER.read_text(encoding="utf-8")).get("node", []) \
        if FRONTIER.exists() else []
    blueprint = nodes_json + [dict(f, leanOk=False) for f in frontier]

    public = {d.name: d for ds in site.decls.values() for d in ds}
    link = Linker(site.idx, "../", public)
    search = []
    mods = site.modules()
    for m in mods:
        build_module(site, out, m, link)
        for d in site.decls.get(m, ()):
            search.append({"n": d.name, "u": decl_url(d), "k": d.kind, "m": m,
                           "d": first_sentence(d.doc, 140),
                           "h": f"{(d.doc or '')[:400]} {d.type[:160]}".lower()})
    (out / "search.json").write_text(json.dumps(search, ensure_ascii=False, separators=(",", ":")), encoding="utf-8")
    by_sec: dict[str, list[str]] = defaultdict(list)
    for m in mods:
        if section_of(m):
            by_sec[section_of(m)].append(m)
    for sec, ms in by_sec.items():
        build_section(site, out, sec, ms)
    build_home(site, out, blueprint, landmarks)
    applications.build(site, out, Linker(site.idx, "", public), examples)
    builder.build_builder(out, page, {n: decl_url(d) for n, d in public.items()})
    build_blueprint(site, out, nodes_json, frontier)
    issues = ([json.loads(line) for line in Path(issues_path).read_text(encoding="utf-8").splitlines()
               if line.strip()] if issues_path else None)
    connectors = (chain_reach.load(frontier_index)
                  if frontier_index and Path(frontier_index).exists() else [])
    build_tree(site, out, nodes_json, frontier, issues, connectors)
    build_joints(site, out, nodes_json, frontier)
    build_landmarks(site, out, landmarks, nodes_json, Linker(site.idx, "", public))
    build_contracts(site, out, nodes_json, Linker(site.idx, "", public))
    build_talks(site, out, landmarks, nodes_json, Linker(site.idx, "", public))
    build_corpus(site, out)
    build_subjects(site, out)
    build_references(site, out)
    build_llms(site, out, blueprint, len(search))
    build_404(out)
    (out / ".nojekyll").write_text("", encoding="utf-8")
    return len(mods)


def main() -> int:
    ap = argparse.ArgumentParser(prog="python3 -m tools.verify.docs_site")
    ap.add_argument("index")
    ap.add_argument("--out", default="site")
    ap.add_argument("--issues", help="issues and pull requests, one JSON object per line "
                    "(gh api …/issues --jq '.[] | {number,title,state,body,labels,is_pr}')")
    ap.add_argument("--frontier", help="the connector library's index (frontier-index.json); "
                    "its theorems are drawn as phantoms on the tree")
    ap.add_argument("--examples", help="index of worked applications from the same build")
    ap.add_argument("--revision", help="require the indexes to record this source revision")
    ap.add_argument("--require-landmarks", action="store_true")
    args = ap.parse_args()
    try:
        n = build(args.index, args.out, args.issues, args.frontier, args.examples,
                  revision=args.revision, require_landmarks=args.require_landmarks)
    except (OSError, ValueError) as e:
        ap.exit(1, f"{e}\n")
    print(f"docs site: {n} module pages in {args.out}/")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
