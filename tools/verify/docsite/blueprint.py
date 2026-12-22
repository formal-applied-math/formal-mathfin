"""The blueprint page: every node with its statement, what it uses and what uses it."""

from __future__ import annotations

from collections import defaultdict
from pathlib import Path

from .. import taxonomy
from ..blueprint_issues import issues_url
from .model import Site, decl_url, section_info
from .shell import page, term
from .text import breakable, esc, markdown, plain


def reach(users: dict[str, set[str]], label: str) -> int:
    """How many results build on ``label``, directly or through others."""
    seen: set[str] = set()
    stack = list(users.get(label, ()))
    while stack:
        x = stack.pop()
        if x not in seen:
            seen.add(x)
            stack.extend(users.get(x, ()))
    return len(seen)


def build_blueprint(site: Site, out: Path, nodes_json: list[dict], frontier: list[dict]) -> None:
    nodes = {n["label"]: n for n in nodes_json} | {f["label"]: dict(f, frontier=True) for f in frontier}
    users: dict[str, set[str]] = defaultdict(set)
    for n in nodes.values():
        for u in n.get("uses", ()):
            users[u].add(n["label"])

    def upstream(n: dict) -> bool:
        return "upstream" in n.get("title", "").lower()

    def links(label: str, labels) -> str:
        items = [f'<a href="#bp-{esc(u)}">{esc(plain(nodes[u]["title"]))}</a>'
                 for u in sorted(labels, key=lambda u: nodes[u]["title"] if u in nodes else u)
                 if u in nodes]
        return f'<p><strong>{label}</strong> {" · ".join(items)}</p>' if items else ""

    def entry(n: dict) -> str:
        label = n["label"]
        if n.get("frontier"):
            state = '<span class="badge">not yet proved</span>'
            text = n.get("statement", "")
            stmt = markdown(text, "")
            lean = (f'<p><strong>Draws on</strong> {esc(n["ground"])}</p>' if n.get("ground") else "")
            issues = f'<a href="{issues_url(label)}">open issues</a>'
        else:
            state = ('<span class="badge">upstream</span>' if upstream(n)
                     else '<span class="badge ok">proved</span>' if n.get("leanOk")
                     else '<span class="badge">not yet proved</span>')
            text = n.get("text", "")
            stmt = markdown(text, "")
            d = site.idx.decls.get(n.get("name", ""))
            name = breakable(n.get("name", ""))
            lean = (f'<p><strong>Lean</strong> <a class="mono" href="{decl_url(d)}">{name}</a></p>'
                    if d and not d.private else
                    f'<p><strong>Lean</strong> <code>{name}</code></p>' if name else "")
            issues = f'<a href="{issues_url(label)}">issues and pull requests</a>'
        math = " data-math" if "$" in text else ""
        search = esc(f'{n["title"]} {label} {n.get("name", "")}'.lower())
        return (f'<details class="bp" id="bp-{esc(label)}" data-text="{search}">'
                f'<summary><span>{esc(plain(n["title"]))}</span> {state}</summary>'
                f'<div{math}>{stmt}</div>{lean}{links("Uses", n.get("uses", ()))}'
                f'{links("Used by", users.get(label, ()))}<p>{issues}</p></details>')

    groups: dict[str, list[dict]] = defaultdict(list)
    for n in nodes.values():
        if n.get("frontier"):
            area = n.get("area", "")
        else:
            area = taxonomy.cell_of(n.get("module", "")) or ""
        groups[area if area in taxonomy.cells() else ""].append(n)
    order = [c for c in taxonomy.cells() if c in groups] + ([""] if "" in groups else [])
    toc, blocks = [], []
    for i, area in enumerate(order):
        title = section_info(area)[0] if area else "Upstream and other"
        toc.append(f'<li><a href="#a{i}">{esc(title)}</a> <span class="muted">{len(groups[area])}</span></li>')
        entries = "".join(entry(n) for n in sorted(groups[area], key=lambda n: n["title"]))
        blocks.append(f'<section><h2 id="a{i}">{esc(title)}</h2>{entries}</section>')

    proved_thms = [n for n in nodes_json if n.get("latexEnv") == "theorem" and n.get("leanOk")]
    most = "".join(
        f'<li><a href="#bp-{esc(n["label"])}">{esc(plain(n["title"]))}</a> '
        f'<span class="muted">{reach(users, n["label"])} results build on it</span></li>'
        for n in sorted(proved_thms, key=lambda n: -reach(users, n["label"]))[:12])
    proved = sum(1 for n in nodes_json if n.get("leanOk"))
    body = f"""<h1>Blueprint</h1>
<p class="lede ink2">The main results of the library: {proved} proved in Lean, with what each uses read
from the proofs, and {len(frontier)} stated and {term("frontier", "not yet proved")}. Open a result for its
statement, its Lean name and its neighbours. The <a href="tree.html">program tree</a> draws the same
results as a picture.</p>
<h2>Used by the most other results</h2><ol class="most">{most}</ol>
<h2>All results by area</h2>
<ul class="toc">{"".join(toc)}</ul>
<input class="filter js" type="search" placeholder="Filter results" aria-label="Filter results" data-filter="#bp">
<div id="bp">{"".join(blocks)}</div>"""
    (out / "blueprint.html").write_text(
        page("Blueprint — MathFinLib", body, "", "blueprint.html",
             "The main results of MathFinLib, what each uses and what builds on it."),
        encoding="utf-8")
