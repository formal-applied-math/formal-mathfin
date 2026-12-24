"""The program tree, its numbers, and the page on markets and links between limbs."""

from __future__ import annotations

import json
from pathlib import Path

from .. import chain_reach, taxonomy
from ..program_tree import tree_data
from .model import Site, decl_url
from .shell import KATEX, REPO_URL, legend, page
from .text import esc, first_sentence

TREE_SCRIPTS = ("https://cdnjs.cloudflare.com/ajax/libs/d3/7.9.0/d3.min.js", "assets/tree.js")


TREE_KINDS = (("rests-on-node", "rests on a node", "--tr-leaf-2"),
              ("feeds-node", "feeds a node", "--tr-leaf-3"),
              ("upstream-only", "upstream only", "--tr-soil-2"),
              ("off-map", "off the map", "--tr-fallen"))


def build_tree(site: Site, out: Path, nodes_json: list[dict], frontier: list[dict],
               issues: list[dict] | None, connectors: list[dict] = ()) -> None:
    """The program tree: the blueprint as a tree, with the corpus as its leaves
    (tools/verify/program_tree.py places every entry)."""
    data = tree_data(site.idx, nodes_json, frontier, issues, connectors)
    data["repo"] = REPO_URL
    data["first"] = taxonomy.load().get("tree", {}).get("first_labels", [])
    m = data["metrics"]
    strip = (
        '<div class="tiles t-metrics">'
        f'<div class="tile"><div class="v">{m["R3"]:g}%</div><div class="k">near the market objects '
        f'<small>· of the {m["theorems"]:,} finance theorems, the share whose statement is '
        f'at most three steps from a market object</small></div></div>'
        f'<div class="tile"><div class="v">{len(m["sockets"])}/{m["families"]}</div><div class="k">'
        f'model families with a priced model <small>· at least one model of the family is proved to '
        f'be a market with a pricing measure; this says nothing of the other models in it</small></div></div>'
        f'<div class="tile"><div class="v">{m["span"]}</div><div class="k">join two limbs '
        f'<small>· theorems whose statements mention objects of two limbs</small></div></div>'
        f'<div class="tile"><div class="v">{m["islands"]}</div><div class="k">groups not yet connected '
        f'<small>· proved groups no proof ties to the rest; {m["unreached"]} with no stated '
        f'link and no stated reason</small></div></div></div>')
    for n in data["nodes"]:
        d = site.idx.decls.get(n.get("d") or "")
        if d and not d.private:
            n["h"] = decl_url(d)
    areas, total = data["areas"], data["corpus"]
    off = sum(c.get("off-map", 0) for c in areas.values())
    on = sum(c.get("rests-on-node", 0) + c.get("feeds-node", 0) for c in areas.values())
    names = data["cellName"]
    bars = []
    for a in sorted(areas, key=lambda a: -sum(areas[a].values())):
        c, t = areas[a], sum(areas[a].values())
        segs = "".join(f'<span title="{label}: {c[k]}" style="width:{100 * c[k] / t:.2f}%;'
                       f'background:var({var})"></span>'
                       for k, label, var in TREE_KINDS if c.get(k))
        bars.append(f'<div class="t-bar"><span>{esc(names.get(a, a))}</span><div class="t-track">{segs}</div>'
                    f'<span class="ink2">{t - c.get("off-map", 0)} / {t}</span></div>')
    plots = "".join(
        f'<div class="t-plot"><p><b>{esc(names.get(a, a))}</b> <span class="ink2">{len(es)} not on the tree</span></p>'
        f'<div class="t-seeds">' + "".join(f'<i title="{esc(e)} — {esc(nm)}"></i>' for e, nm in es)
        + "</div></div>"
        for a, es in sorted(data["off"].items(), key=lambda kv: -len(kv[1])))
    partial = [n for n in data["nodes"] if n.get("core")]
    partial_rows = "".join(
        f'<tr><td>{esc(n["t"])}</td><td>{", ".join(f"<code>{esc(c)}</code>" for c in n["core"])}'
        f"</td></tr>" for n in partial)
    payload = json.dumps(data, ensure_ascii=False).replace("</", "<\\/")
    literature = literature_section(data.get("literature"), names)
    public = sum(1 for d in site.idx.decls.values() if d.kind == "theorem" and not d.private)
    proved = sum(1 for n in nodes_json if n.get("leanOk", True))
    body = f"""<h1>The program tree</h1>
<p class="lede ink2">Probability at the roots, markets and prices in the trunk, and one limb each for
valuation, choice and risk. Each dark dot is a result proved in Lean, and the wood beneath it is what
its proof uses. Click one.</p>
<div class="t-box" id="tree-box"><div class="t-tools">
<input id="t-q" type="search" placeholder="Find a result: Itô, VaR, Heston…" aria-label="Find a result" autocomplete="off">
<button type="button" data-layer="future" aria-pressed="false" title="results stated and not yet proved, each carried by an open issue">Not yet proved</button>
<button type="button" data-layer="open" aria-pressed="false" title="open problems of the field">Open problems</button>
<button type="button" data-layer="leaves" aria-pressed="false" title="the corpus entries, hung on the result their proof rests on">Corpus entries</button>
<button type="button" data-layer="gaps" aria-pressed="false" title="theorems stated to join parts of the tree, not yet proved">Missing links</button>
{'<button type="button" data-layer="problems" aria-pressed="false" title="the catalogue of research problems, each beside its result">Research problems</button>' if data.get("problems") else ""}
{'<button type="button" data-layer="literature" aria-pressed="false" title="the published field, area by area">Literature</button>' if data.get("literature") else ""}
<button type="button" id="t-grow">Grow it again</button>
<span class="t-zoom"><button type="button" id="t-zin" aria-label="Zoom in">+</button><button type="button" id="t-zout" aria-label="Zoom out">−</button></span>
<button type="button" id="t-reset">Reset view</button></div>
<div class="t-stage"><svg id="tree" role="group" aria-label="The MathFinLib results as a tree. The same results are listed on the blueprint page."></svg>
<aside class="t-panel" id="tree-panel" aria-live="polite"></aside></div>
<div id="tree-tip" hidden></div></div>
<p class="ink2">{proved} results on the tree, {public:,} public theorems in the library, {total:,}
corpus entries. <a href="tree-numbers.html">The tree in numbers</a>.</p>
<script type="application/json" id="tree-data">{payload}</script>"""
    (out / "tree.html").write_text(page("Program tree — MathFinLib", body, "", "tree.html",
                                        "The MathFinLib blueprint as a tree, with the corpus as "
                                        "its leaves.", scripts=(KATEX + "katex.min.js", *TREE_SCRIPTS)),
                                   encoding="utf-8")
    numbers = f"""<h1>The tree in numbers</h1>
<p class="lede ink2">Counts for the <a href="tree.html">program tree</a>. The project's checks
do not let them get worse.</p>
<p class="ink2">The library proves {public:,} public theorems. {m["theorems"]:,} of them are
finance theorems on the limbs; the rest are probability tools in the roots, statements about the
market itself, and lemmas. The tree draws {proved} of them: landmarks, the theorems that join two
parts, and the shared definitions they rest on. The corpus is {total:,} benchmark entries, each a
statement of its own proved by citing the library.</p>
{strip}
<h2>Where the corpus sits</h2>
<p class="ink2">{on} of the {total} corpus entries rest on a result of the tree, or a result of the
tree uses what they cite. The other {off} are proved, but the tree does not show how they connect.</p>
<div class="t-bars">{"".join(bars)}</div>
{legend([(v, label, "") for _, label, v in TREE_KINDS])}
<h2>Not on the tree, by area</h2><p class="ink2">One dot per entry; hover for its id.</p>
<div class="t-bed">{plots}</div>
{literature}
<h2>Next results with a proved core</h2>
<p class="ink2">Stated results that corpus entries already prove in part. They stay stated until
the whole statement is proved.</p>
<div class="scroll-x"><table class="t-table"><tbody>{partial_rows}</tbody></table></div>"""
    (out / "tree-numbers.html").write_text(page("The tree in numbers — MathFinLib", numbers, "",
                                                "tree-numbers.html",
                                                "The program tree's counts: corpus placement, "
                                                "reach and the literature beside it."),
                                           encoding="utf-8")


def _founding(f: dict) -> str:
    who = ", ".join(a for a in (f.get("authors") or [])[:2] if a)
    head = esc(f.get("title") or "untitled")
    if f.get("doi"):
        head = f'<a href="{esc(f["doi"])}">{head}</a>'
    return (f"<li>{head} <span class=\"ink2\">{esc(who)}{' et al.' if len(f.get('authors') or []) > 2 else ''}"
            f"{', ' + str(f['year']) if f.get('year') else ''} · cited by {f['cited_by_cell']} of the "
            f"area's papers</span></li>")


def literature_section(lit: dict | None, names: dict) -> str:
    """The field beside the library, cell by cell (tools/verify/atlas.py, docs/atlas.json)."""
    if not lit:
        return ""
    cells, corpus, clf = lit["cells"], lit["corpus"], lit["classifier"]
    rows, cards = [], []
    for k in sorted(cells, key=lambda k: -cells[k]["gap"]):
        c = cells[k]
        growth = f'{c["growth"]:g}×' if c.get("growth") else "–"
        agree = (f'{100 * c["recall"]:.0f}%' if c.get("recall") is not None else "–") + (
            ' <b class="warn" title="under the 70% bar: read this area\'s numbers with care">'
            "low</b>" if c["warn"] else "")
        rows.append(f'<tr><td>{esc(names.get(k, k))}</td><td>{c["papers"]:,}</td><td>{growth}</td>'
                    f'<td>{c["field"]:g}%</td><td>{c["library"]:g}%</td><td><b>{c["gap"]:+g}</b></td>'
                    f'<td>{c["proved"]}</td><td>{c["entries"]}</td><td>{agree}</td></tr>')
        if c["founding"]:
            cards.append(f'<details><summary><b>{esc(names.get(k, k))}</b> '
                         f'<span class="ink2">{c["papers"]:,} papers</span></summary><ol>'
                         + "".join(_founding(f) for f in c["founding"]) + "</ol></details>")
    h = clf["heldout"]
    return f"""<h2 id="literature">The field beside the library</h2>
<p class="ink2">A second view, from the literature. {corpus["papers"]:,} papers ({esc(corpus["sources"])})
were placed in the library's areas by a classifier trained on agent labels; {corpus["outside_every_cell"]:,}
fall outside every area. Checked against {h["papers"]} held-out papers that two independent
labellers placed, its first area is theirs for {100 * h["top1"]:.0f}% of them and one of its first
two for {100 * h["top2"]:.0f}%. An area's <b>field</b> share is its share of the placed papers; its
<b>library</b> share is its share of the corpus entries; the <b>gap</b> is the difference, in
points. A large gap marks a roadmap candidate, not a verdict: some areas are dense with empirical
work the library does not set out to formalise. <b>Agreement</b> is how often the classifier finds
the area's labelled papers; an area under 70% is marked. Growth is papers a year over the last five
years against the five before. Generated {esc(lit["generated"])}; {"; ".join(esc(x) for x in lit["limits"])}.</p>
<div class="scroll-x"><table class="t-table"><thead><tr><th>Area</th><th>Papers</th><th>Growth</th><th>Field</th>
<th>Library</th><th>Gap</th><th>Proved nodes</th><th>Entries</th><th>Agreement</th></tr></thead>
<tbody>{"".join(rows)}</tbody></table></div>
<h3>What each area rests on</h3>
<p class="ink2">The ten works the area's papers cite most, counted inside the corpus.</p>
<div class="t-founding">{"".join(cards)}</div>"""


LIMB_TITLES = {"valuation": "Valuation", "choice": "Choice", "risk": "Risk"}


def build_joints(site: Site, out: Path, nodes_json: list[dict], frontier: list[dict]) -> None:
    """Sockets and joints, as the statements have them (``chain_reach``): for each model family
    the theorems stating that a measure prices its market; for each pair of limbs the theorems
    whose statements mention objects of both; and the joints the taxonomy names, proved or not."""
    r = chain_reach.compute(chain_reach.records(site.idx))
    by_label = {n["label"]: n for n in nodes_json} | {f["label"]: dict(f, frontier=True)
                                                       for f in frontier}

    def thm(name: str) -> str:
        d = site.idx.decls.get(name)
        if d is None or d.private:
            return f"<code>{esc(name)}</code>"
        gist = first_sentence(d.doc, 160)
        return (f'<li><a class="mono" href="{decl_url(d)}">{esc(name.removeprefix("MathFinLib."))}'
                f'</a>{" — " + esc(gist) if gist else ""}</li>')

    socket_rows = []
    for key, fam in taxonomy.families().items():
        names = sorted(r.socket_theorems.get(key, ()))
        waiting = [f for f in frontier if f.get("family") == key and f.get("lean")]
        if names:
            state = f'<span class="badge">{len(names)} pricing theorem{"s" * (len(names) != 1)}</span>'
            inner = "<ul>" + "".join(thm(n) for n in names) + "</ul>"
        else:
            state = '<span class="badge muted">no priced model yet</span>'
            inner = ""
        if waiting:
            inner += ('<p class="muted">stated, not yet proved: ' + ", ".join(
                f'<code>{esc(f["lean"].removeprefix("MathFinLibFrontier."))}</code> '
                f'({esc(f.get("title", f["label"]))})' for f in waiting) + "</p>")
        socket_rows.append(f'<details{" open" if not names else ""}><summary><b>{esc(fam["title"])}'
                           f'</b> {state}</summary>{inner}</details>')

    declared = []
    for j in taxonomy.joints():
        n = by_label.get(j["node"], {})
        limbs = " × ".join(LIMB_TITLES.get(x, x) for x in j["limbs"])
        if n.get("frontier"):
            what = ('<span class="badge muted">not yet proved</span> '
                    + (f'<code>{esc(n["lean"])}</code>' if n.get("lean") else ""))
        elif n:
            d = site.idx.decls.get(n.get("name", ""))
            what = (f'<a class="mono" href="{decl_url(d)}">{esc(d.name.removeprefix("MathFinLib."))}'
                    f'</a>' if d and not d.private else f'<code>{esc(n.get("name", ""))}</code>')
        else:
            what = '<span class="badge muted">not on the blueprint yet</span>'
        declared.append(f'<tr><td>{esc(limbs)}</td><td>{esc(j["title"])}</td><td>{what}</td></tr>')

    measured = []
    for (a, b), names in sorted(r.joint_theorems.items(), key=lambda kv: -len(kv[1])):
        measured.append(f'<details><summary><b>{esc(LIMB_TITLES.get(a, a))} × '
                        f'{esc(LIMB_TITLES.get(b, b))}</b> <span class="muted">{len(names)} '
                        f'theorems</span></summary><ul>'
                        + "".join(thm(n) for n in sorted(names)) + "</ul></details>")

    body = f"""<h1>Markets and bridges</h1>
<p class="lede ink2">Two questions about how the library hangs together: which models are proved to be
markets with prices, and which theorems join valuation, choice and risk. Both are read from what the
theorems state.</p>
<h2>Model families with a priced model <span class="muted">{len(r.sockets)} of
{len(taxonomy.families())}</span></h2>
<p class="ink2">A family is counted when a theorem in one of its modules states that a measure prices a
<code>Market</code> (<code>Market.IsPricingMeasure</code>). The theorem covers the model it names, not
every model of the family: the list under each family says which.</p>
{"".join(socket_rows)}
<h2>Named links between limbs</h2>
<p class="ink2">From <code>docs/taxonomy.toml</code>: the results meant to join two limbs. Some are stated
and not yet proved.</p>
<div class="scroll-x"><table class="data"><thead><tr><th>limbs</th><th>result</th><th>declaration</th></tr></thead>
<tbody>{"".join(declared)}</tbody></table></div>
<h2>Theorems that join two limbs</h2>
<p class="ink2">Every public theorem whose statement mentions objects of two limbs (the
"join two limbs" count of <a href="tree-numbers.html">the tree in numbers</a>), by pair.</p>
{"".join(measured)}"""
    (out / "joints.html").write_text(page("Markets and bridges — MathFinLib", body, "", "joints.html",
                                          "Which model families are markets, and which theorems "
                                          "join two limbs."), encoding="utf-8")
