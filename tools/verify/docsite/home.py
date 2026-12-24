"""The home page: what the library is, its headline theorems, the applications and its areas."""

from __future__ import annotations

from collections import defaultdict
from pathlib import Path

from .. import taxonomy
from .model import LAYER_NAMES, LAYER_VAR, Site, section_info, section_of, section_url, status_counts
from .shell import REPO_URL, page
from .text import esc, math_text, plain


def area_map(site: Site) -> str:
    """The library in its three layers, drawn as boxes: the questions on top, what they are asked
    of in the middle, the tools below."""
    by_sec: dict[str, list[str]] = defaultdict(list)
    for m in site.modules():
        if section_of(m):
            by_sec[section_of(m)].append(m)

    def tile(cell: str) -> str:
        ms = by_sec[cell]
        blurb = section_info(cell)[2]
        return (f'<a class="card area" href="{section_url(cell)}"><h4>{esc(taxonomy.cells()[cell]["title"])}</h4>'
                f'<div class="sub">{esc(blurb)}</div><div class="nums">{len(ms)} modules · '
                f'{sum(len(site.decls.get(m, ())) for m in ms):,} declarations</div></a>')

    def tiles(cells: list[str]) -> str:
        return f'<div class="cards">{"".join(map(tile, cells))}</div>'

    layers: dict[str, list[dict]] = defaultdict(list)
    for part in taxonomy.parts():
        layers[{"root": "roots", "trunk": "trunk", "limb": "limbs"}[part["kind"]]].append(part)
    out = []
    notes = {"limbs": "Questions asked of a position: what is it worth, whether to hold it, how "
                      "dangerous it is.",
             "trunk": "What the questions are asked about.",
             "roots": "The tools everything above uses."}
    for layer in ("limbs", "trunk", "roots"):
        inner = []
        for part in layers[layer]:
            keys = ([f'{part["key"]}/{b["key"]}' for b in part["branches"]]
                    if part["branches"] else [part["key"]])
            keys = [k for k in keys if k in by_sec]
            if not keys:
                continue
            head = f'<h4 class="part">{esc(part["title"])}</h4>' if layer == "limbs" else ""
            inner.append(head + tiles(keys))
        out.append(f'<div class="layer" style="border-left-color:var({LAYER_VAR[layer]})">'
                   f'<h3>{LAYER_NAMES[layer]}</h3><p class="muted">{notes[layer]}</p>{"".join(inner)}</div>')
    return "".join(out)


def build_home(site: Site, out: Path, blueprint: list[dict], landmarks: list[dict]) -> None:
    mods = site.modules()
    n_decl = sum(len(site.decls.get(m, ())) for m in mods)
    n_thm = sum(1 for m in mods for d in site.decls.get(m, ()) if d.kind in ("theorem", "lemma"))
    st = status_counts(site.all_entries)
    ready = st["full"] + st["library_wrapper"]
    proved = sum(1 for n in blueprint if n.get("leanOk"))

    headline = "".join(
        f'<a class="card headline" href="landmarks.html#{esc(e["decl"])}"><h3>{esc(e["title"])}</h3>'
        f'<div class="stmt">{math_text(e["summary"])}</div></a>'
        for e in landmarks if e["decl"] in site.idx.decls)

    apps = "".join(f'<li><a href="{a.url}">{esc(plain(a.title))}</a></li>'
                   for a in sorted(site.applications, key=lambda a: a.title))

    body = f"""
<section class="hero"><h1>Mathematical finance, machine-checked.</h1>
<p class="lede">A Lean&nbsp;4 library on Mathlib and Rémy Degenne's BrownianMotion: stochastic
calculus, arbitrage and pricing, term structure and credit, portfolios and risk, each statement
checked by Lean's kernel. There is no <code>sorry</code>, and every theorem the corpus cites is pinned,
by the build, to Lean's three standard axioms (<code>propext</code>, <code>Classical.choice</code>,
<code>Quot.sound</code>).</p>
<div class="cards paths">
<div class="card"><h3>Learn</h3><div class="sub">Start from the <a href="applications.html">worked
applications</a>, then the <a href="landmarks.html">headline theorems</a>. The
<a href="{REPO_URL}/blob/main/docs/beginners-manual.md">beginners' manual</a> teaches Lean through
the library.</div></div>
<div class="card"><h3>Use it</h3><div class="sub">Depend on it from a Lean project: the
<a href="{REPO_URL}#using-the-library-in-a-project">README</a> has the <code>[[require]]</code> lines
and pins a release tag. To add a theorem, read
<a href="{REPO_URL}/blob/main/CONTRIBUTING.md">CONTRIBUTING</a> and the
<a href="{REPO_URL}/blob/main/docs/onboarding.md">onboarding guide</a>.</div></div>
<div class="card"><h3>Research</h3><div class="sub">The <a href="blueprint.html">blueprint</a> lists what is
proved and what is stated and not yet proved; the <a href="tree.html">program tree</a> draws it. The
<a href="{REPO_URL}/tree/main/docs/research-problems">open-problem catalogue</a> lists questions in
the field.</div></div>
</div>
<div class="tiles">
<div class="tile"><div class="v">{len(mods):,}</div><div class="k">modules</div></div>
<div class="tile"><div class="v">{n_decl:,}</div><div class="k">public declarations <small>· {n_thm:,} theorems</small></div></div>
<div class="tile"><div class="v">{len(site.all_entries):,}</div><div class="k">corpus entries <small>· {ready:,} full statements or library wrappers</small></div></div>
<div class="tile"><div class="v">{proved}</div><div class="k">blueprint results proved <small>· {sum(1 for n in blueprint if not n.get("leanOk"))} stated, not yet proved</small></div></div>
</div></section>

<h2>Headline theorems</h2>
<p class="ink2">Each card opens the exact Lean statement and the scope of the result.</p>
<div class="cards wide">{headline}</div>

<h2>Worked applications</h2>
<p class="ink2"><a href="applications.html">{len(site.applications)} questions</a>, answered and
proved in Lean using only the public library.</p>
<ul class="toc apps">{apps}</ul>

<h2 id="areas">Areas of the library</h2>
{area_map(site)}
"""
    (out / "index.html").write_text(
        page("MathFinLib — mathematical finance in Lean", body, "", "index.html",
             "A Lean 4 library of formally verified mathematical finance."), encoding="utf-8")
