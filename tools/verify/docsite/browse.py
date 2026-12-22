"""The pages one browses: contracts, corpus, subjects, references; and ``llms.txt``."""

from __future__ import annotations

import json
from collections import defaultdict
from pathlib import Path

from .. import contract_atlas, doc_standard, library
from .model import STATUS, STATUS_VAR, Site, decl_url, module_url, status_counts
from .shell import DATASET_URL, REPO_URL, SITE_URL, legend, page
from .statements import Linker
from .text import _inline, breakable, esc, plain

# What a reader calls each benchmark file (tests/test_docs_site.py: every file has a name).
AREA_NAMES = {
    "actuarial": "Actuarial mathematics",
    "american_options": "American options",
    "binomial": "Binomial and lattice models",
    "black_scholes": "Black–Scholes",
    "brownian_motion": "Brownian motion",
    "commodities": "Commodities",
    "conditional_expectation": "Conditional expectation",
    "continuous_martingales": "Continuous-time martingales",
    "contracts": "Contracts",
    "credit": "Credit",
    "cross_validated": "Cross-domain sample",
    "dcf": "Discounted cash flow",
    "defi": "Decentralised finance",
    "distributions": "Distributions",
    "exotic_options": "Exotic options",
    "girsanov_finance": "Girsanov and change of measure",
    "interest_rates": "Interest rates",
    "jumps_and_variance_swaps": "Jumps and variance swaps",
    "market_microstructure": "Market microstructure",
    "markov_chains": "Markov chains",
    "martingales": "Martingales",
    "no_arbitrage": "No-arbitrage and pricing",
    "poisson_processes": "Poisson processes",
    "portfolio_and_performance": "Portfolios and performance",
    "quantitative_risk_management": "Quantitative risk management",
    "risk_measures": "Risk measures",
    "stochastic_calculus": "Stochastic calculus",
    "stochastic_foundations": "Stochastic foundations",
    "volatility_smile": "The volatility smile",
}


def area_name(stem: str) -> str:
    return AREA_NAMES.get(stem) or stem.replace("_", " ").capitalize()


def subject_url(code: str) -> str:
    return f"subjects/{code.replace(' ', '-')}.html"


def build_contracts(site: Site, out: Path, nodes_json: list[dict], link: Linker) -> None:
    """The contract atlas (docs/contracts.toml) as the contract × family matrix: for each of the
    hundred contracts, what the language writes and where the library prices it."""
    atlas = contract_atlas.load()
    mat = contract_atlas.matrix(site.idx, atlas)
    cols = contract_atlas.columns()
    used = [(k, t) for k, t in cols if any(k in mat[r["n"]] for r in atlas["contracts"])]
    decl_of = {n["label"]: n.get("name") for n in nodes_json if n.get("label")}
    summ = contract_atlas.summary(atlas, mat)

    def cell(names: list[str]) -> str:
        if not names:
            return '<td class="n muted">·</td>'
        d = link.public.get(names[0])
        tip = esc("\n".join(link.short(n) for n in names))
        inner = (f'<a href="{decl_url(d)}" title="{tip}">{len(names)}</a>' if d
                 else f'<span title="{tip}">{len(names)}</span>')
        return f'<td class="n">{inner}</td>'

    def node(label: str) -> str:
        kind, bare = (label.split(":", 1) if label.startswith(("new:", "frontier:"))
                      else ("", label))
        d = link.public.get(decl_of.get(bare) or "")
        tag = f'<a href="{decl_url(d)}">{esc(bare)}</a>' if d else esc(bare)
        return f'<code>{tag}</code>' + (f' <span class="muted">({kind})</span>' if kind else "")

    def chip(s: str) -> str:
        return f'<span class="chip" title="{esc(contract_atlas.STATUSES[s])}">{s}</span>'

    sections = []
    for c in atlas["classes"]:
        rows = []
        for r in (r for r in atlas["contracts"] if r["class"] == c["key"]):
            lean = ", ".join(
                f'<a href="{decl_url(link.public[n])}"><code>{esc(link.short(n))}</code></a>'
                if n in link.public else f"<code>{esc(link.short(n))}</code>"
                for n in r.get("lean", []))
            rows.append(
                f'<tr id="c{r["n"]}" data-text="{esc((r["name"] + " " + r["pays"]).lower())}">'
                f'<td class="n">{r["n"]}</td><td><b>{esc(r["name"])}</b>'
                f'<div class="muted">{esc(r["pays"])}</div></td>'
                f'<td>{"".join(chip(s) for s in r["status"])}'
                f'{"<div>" + lean + "</div>" if lean else ""}</td>'
                + "".join(cell(mat[r["n"]].get(k, [])) for k, _ in used)
                + f'<td class="small">{_inline(esc(r["targets"]))}'
                f'<div>{" ".join(node(n) for n in r.get("nodes", []))}</div></td></tr>')
        sections.append(
            f'<section id="{esc(c["key"])}"><h2>{esc(c["letter"])}. {esc(c["title"])}</h2>'
            f'<p class="ink2">{esc(c["blurb"])}</p><div class="scroll-x"><table class="data">'
            f'<thead><tr><th>#</th><th>Contract</th><th>Language</th>'
            + "".join(f"<th>{esc(t)}</th>" for _, t in used)
            + f'<th>Targets and results</th></tr></thead><tbody>{"".join(rows)}</tbody></table></div>'
            f'</section>')
    legend_html = "".join(f"<li>{chip(k)} {esc(v)}</li>"
                          for k, v in contract_atlas.STATUSES.items())
    body = f"""<h1>Contracts</h1>
<p class="lede ink2">The hundred contracts the formalization is organized around, in eleven classes by
the structure of what they pay (<code>docs/contracts.toml</code>). A number in a family's column counts
the theorems that state the contract's price — <code>Market.price</code>, <code>Contract.value</code>,
<code>priceAt</code> or <code>americanPrice</code> — in a module of that family; <i>every market</i>
counts the model-free ones. Hover a number for the theorems, click it for the first.</p>
<div class="tiles"><div class="tile"><div class="v">{summ["W"]}</div><div class="k">written as a contract</div></div>
<div class="tile"><div class="v">{summ["priced"]}</div><div class="k">priced in some family</div></div>
<div class="tile"><div class="v">{summ["cells"]}</div><div class="k">cells filled</div></div></div>
<details><summary>What the language column says</summary><ul class="toc">{legend_html}</ul></details>
<input class="filter js" type="search" placeholder="Filter contracts" aria-label="Filter contracts" data-filter="#atlas">
<div id="atlas">{"".join(sections)}</div>"""
    (out / "contracts.html").write_text(
        page("Contracts — MathFinLib", body, "", "contracts.html",
             "The contract atlas: a hundred contracts, what the language writes and where the "
             "library prices each."),
        encoding="utf-8")


def _entry(site: Site, f: Path, e: dict, base: str) -> str:
    mods = [m for m in library.library_imports(e["code"]["lean"]) if m in site.imports]
    where = " · ".join(f'<a href="{base}{module_url(m)}">{esc(m.rsplit(".", 1)[-1])}</a>'
                       for m in mods[:3])
    s = e.get("metadata", {}).get("formalization_status", "full")
    return (f'<div class="entry" id="{esc(e["id"])}" style="border-left-color:var({STATUS_VAR[s]})" '
            f'data-text="{esc((e["id"] + " " + e["name"] + " " + e.get("description", "")).lower())}">'
            f'<div class="eid">{breakable(e["id"])} · {STATUS[s]}{" · " + where if where else ""}</div>'
            f'<div class="ename">{esc(e["name"])}</div>'
            f'<p>{esc(e.get("description", ""))}</p></div>')


def build_corpus(site: Site, out: Path) -> None:
    """The overview, one page per area, and ``corpus.json`` for filtering across all areas."""
    (out / "corpus").mkdir(exist_ok=True)
    by_file: dict[str, list[tuple[Path, dict]]] = defaultdict(list)
    for f, e in site.all_entries:
        by_file[Path(f).stem].append((f, e))
    order = sorted(by_file, key=area_name)
    rows, data = [], []
    used = [s for s in STATUS if status_counts(site.all_entries).get(s)]
    for k in order:
        st = status_counts(by_file[k])
        total = len(by_file[k])
        segs = "".join(f'<span title="{st[s]} {STATUS[s]}" style="width:{100 * st[s] / total:.2f}%;'
                       f'background:var({STATUS_VAR[s]})"></span>' for s in STATUS if st.get(s))
        counts = "".join(f'<td class="n">{st[s]}</td>' for s in used)
        rows.append(f'<tr id="{k}"><td><a href="corpus/{k}.html">{esc(area_name(k))}</a>'
                    f'<div class="t-track" aria-hidden="true">{segs}</div></td>'
                    f'<td class="n"><b>{total}</b></td>{counts}</tr>')
        chips = "".join(f'<span class="chip">{st[s]} {STATUS[s]}</span>' for s in STATUS if st.get(s))
        body = f"""<nav class="crumbs" aria-label="Breadcrumb"><a href="../index.html">Home</a> /
<a href="../corpus.html">Corpus</a></nav>
<h1>{esc(area_name(k))}</h1><div class="chips">{chips}</div>
<input class="filter js" type="search" placeholder="Filter these entries" aria-label="Filter these entries" data-filter="#entries">
<div id="entries"><section>{"".join(_entry(site, f, e, "../") for f, e in by_file[k])}</section></div>"""
        (out / "corpus" / f"{k}.html").write_text(
            page(f"{area_name(k)}: corpus — MathFinLib", body, "../", "corpus.html",
                 f"The {total} corpus entries on {area_name(k)}, each with what it proves.",
                 path=f"corpus/{k}.html"), encoding="utf-8")
        for f, e in by_file[k]:
            data.append({"i": e["id"], "n": e["name"], "a": k,
                         "s": e.get("metadata", {}).get("formalization_status", "full"),
                         "d": e.get("description", ""),
                         "m": [m for m in library.library_imports(e["code"]["lean"])
                               if m in site.imports][:3]})
    (out / "corpus.json").write_text(json.dumps(data, ensure_ascii=False, separators=(",", ":")),
                                     encoding="utf-8")
    st = status_counts(site.all_entries)
    areas = "".join(f'<option value="{k}">{esc(area_name(k))}</option>' for k in order)
    statuses = "".join(f'<option value="{s}">{STATUS[s]}</option>' for s in STATUS if st.get(s))
    body = f"""<h1>Corpus</h1>
<p class="lede ink2">{len(site.all_entries):,} theorem statements, each a Lean snippet that restates a
result and checks it against the library. The status says how faithful the statement is to its
source: a <b>full statement</b> is the theorem itself, a <b>library wrapper</b> restates a Mathlib
result, a <b>reduced core</b> proves less than the source and its description says what.</p>
<form class="filters js" id="corpus-filter" role="search">
<label>Area <select name="a"><option value="">All areas</option>{areas}</select></label>
<label>Status <select name="s"><option value="">Any status</option>{statuses}</select></label>
<label>Text <input type="search" name="q" placeholder="parity, Sharpe, swap…"></label>
</form>
<div id="corpus-results" aria-live="polite"></div>
<div id="corpus-areas">
<h2>By area</h2>
<noscript><p class="muted">Open an area to read its entries.</p></noscript>
{legend([(STATUS_VAR[s], STATUS[s], "sq") for s in STATUS if st[s]])}
<div class="scroll-x"><table class="data"><thead><tr><th>Area</th><th class="n">Entries</th>
{"".join(f'<th class="n">{STATUS[s]}</th>' for s in used)}</tr></thead><tbody>{"".join(rows)}</tbody></table></div>
</div>"""
    (out / "corpus.html").write_text(
        page("Corpus — MathFinLib", body, "", "corpus.html",
             "The MathFinLib corpus of formally verified theorem statements, by area and status."),
        encoding="utf-8")


def build_subjects(site: Site, out: Path) -> None:
    """The codes with their counts, and one page per code listing its modules."""
    (out / "subjects").mkdir(exist_ok=True)
    by_subject: dict[str, list[str]] = defaultdict(list)
    for m, d in site.docs.items():
        if m in site.imports:
            for c in d.subjects:
                by_subject[c].append(m)

    def chart(prefix: str) -> str:
        codes = sorted((c for c in by_subject if c.startswith(prefix)),
                       key=lambda c: (-len(by_subject[c]), c))
        if not codes:
            return ""
        top = len(by_subject[codes[0]])
        return '<ul class="subjects">' + "".join(
            f'<li id="{esc(c.replace(" ", "-"))}" data-text="{esc((c + " " + site.subjects.get(c, "")).lower())}">'
            f'<a href="{subject_url(c)}"><b>{esc(c)}</b> {esc(site.subjects.get(c, ""))}</a>'
            f'<span class="muted">{len(by_subject[c])}</span>'
            f'<i style="width:{100 * len(by_subject[c]) / top:.1f}%"></i></li>' for c in codes) + "</ul>"

    for code, mods in by_subject.items():
        name = site.subjects.get(code, "")
        items = "".join(f'<li data-text="{esc((site.title(m) + " " + m).lower())}">'
                        f'<a href="../{module_url(m)}">{esc(plain(site.title(m)))}</a> '
                        f'<span class="muted mono small">{breakable(m.removeprefix("MathFinLib."))}</span></li>'
                        for m in sorted(mods, key=site.title))
        body = f"""<nav class="crumbs" aria-label="Breadcrumb"><a href="../index.html">Home</a> /
<a href="../subjects.html">Subjects</a></nav>
<h1>{esc(code)}: {esc(name)}</h1><p class="muted">{len(mods)} modules carry this code.</p>
<input class="filter js" type="search" placeholder="Filter modules" aria-label="Filter modules" data-filter="#codes">
<div id="codes"><section><ul>{items}</ul></section></div>"""
        (out / subject_url(code)).write_text(
            page(f"{code}: {name} — MathFinLib", body, "../", "subjects.html",
                 f"MathFinLib modules on {name} ({code}).", path=subject_url(code)), encoding="utf-8")
    body = f"""<h1>Subjects</h1>
<p class="lede ink2">Where the library sits in economics and mathematics: the JEL and MSC2020 codes its
modules carry, with the number of modules for each.</p>
<input class="filter js" type="search" placeholder="Filter codes" aria-label="Filter codes" data-filter="#subjects">
<div id="subjects" class="grid2"><section><h2>Economics (JEL)</h2>{chart("JEL")}</section>
<section><h2>Mathematics (MSC2020)</h2>{chart("MSC")}</section></div>"""
    (out / "subjects.html").write_text(page("Subjects — MathFinLib", body, "", "subjects.html",
                                            "MathFinLib by JEL and MSC subject."), encoding="utf-8")


def build_references(site: Site, out: Path) -> None:
    cited: dict[str, list[str]] = defaultdict(list)
    for m, d in site.docs.items():
        if m in site.imports:
            for k in d.citations:
                cited[k].append(m)
    items = []
    for key, clean in doc_standard.bib_entries().items():
        bits = [esc(clean.get("author", "")), f"<em>{esc(clean.get('title', ''))}</em>",
                esc(clean.get("journal", "") or clean.get("publisher", "")
                    or clean.get("institution", "")), esc(clean.get("year", ""))]
        by = sorted(m for m in cited.get(key, ()) if (out / module_url(m)).exists())
        users = (" · cited in " + ", ".join(f'<a href="{module_url(m)}">{esc(site.title(m))}</a>'
                                            for m in by[:8])
                 + (f" and {len(by) - 8} more" if len(by) > 8 else "")) if by else ""
        items.append(f'<div class="entry" id="{esc(key)}"><div class="eid">{esc(key)}</div>'
                     f'<p>{", ".join(b for b in bits if b and b != "<em></em>")}'
                     f'<span class="muted" style="font-size:.84rem">{users}</span></p></div>')
    body = (f'<h1>References</h1><p class="lede ink2">One bibliography for the library and the '
            f'corpus, with the modules that cite each work.</p>{"".join(items)}')
    (out / "references.html").write_text(page("References — MathFinLib", body, "",
                                              "references.html",
                                              "The bibliography of MathFinLib, with the modules that cite each work."), encoding="utf-8")


def build_llms(site: Site, out: Path, blueprint: list[dict], n_search: int) -> None:
    """``llms.txt`` (the llms.txt convention): what the library is, how to read a corpus entry's
    status, and where the machine-readable pieces are. Counts come from the site's own data."""
    mods = site.modules()
    n_thm = sum(1 for m in mods for d in site.decls.get(m, ()) if d.kind in ("theorem", "lemma"))
    st = status_counts(site.all_entries)
    proved = sum(1 for n in blueprint if n.get("leanOk"))
    gh = f"{REPO_URL}/blob/main"
    text = f"""# MathFinLib

> A Lean 4 library of formally verified mathematical finance, built on Mathlib and the BrownianMotion
> package. {len(mods)} modules, {n_thm:,} public theorems and lemmas, a corpus of {len(site.all_entries)}
> theorem statements. `MathFinLib` contains no `sorry`; every theorem the corpus cites is pinned by
> the build to `propext`, `Classical.choice` and `Quot.sound`.

The library covers stochastic calculus, arbitrage and pricing, term structure and credit, portfolios
and risk, choice and insurance. It is organized around one object, a price system (positions in a
market and the pricing measures that price them), and three questions about it: valuation, risk and
choice. This site is generated from the Lean environment's declaration index.

## Pins and dependency

- [lean-toolchain]({gh}/lean-toolchain): the Lean version.
- [lake-manifest.json]({gh}/lake-manifest.json): the Mathlib and BrownianMotion revisions.
- [README, Using the library in a project]({REPO_URL}#using-the-library-in-a-project): add a
  `[[require]]` entry named `MathFinLib` with `git = "{REPO_URL}"` and `rev` set to a release tag,
  then `lake update`, `lake exe cache get`, `lake build`, and `import MathFinLib`.

## Reading a corpus entry

Each corpus entry carries a status in `metadata.formalization_status`:

- `full`: the theorem as stated.
- `library_wrapper`: restates a Mathlib or BrownianMotion lemma.
- `reduced_core`: proves less than the result it is named after.

Cite only `full` and `library_wrapper` entries as the named theorem. Read the entry's `description`
and `metadata.formalization_scope` for what it proves and what it leaves out. The corpus has
{st["full"]} `full`, {st["library_wrapper"]} `library_wrapper` and {st["reduced_core"]} `reduced_core` entries.

## Machine-readable resources

- [search.json]({SITE_URL}search.json): {n_search:,} public declarations as `n` (name), `u` (page
  URL, relative to the site root), `k` (kind), `m` (module), `d` (first sentence of the docstring) and
  `h` (lowercased docstring and statement text, cut short).
- [Hugging Face dataset]({DATASET_URL}): the corpus, one row per entry with `lean_code`, status,
  description, `formalization_scope`, `cell`, `family` and `subjects`.
- Declaration index: `decl-index.json`, produced by `lake exe mathfinlib_index`; query it with
  `python3 -m tools.verify.find`. It is the `decl-index` artifact of the latest `build` workflow run
  on `main`.

## Pages

- [Worked applications]({SITE_URL}applications.html): concrete questions answered in Lean with the public library.
- [Headline theorems]({SITE_URL}landmarks.html): their exact Lean statements and what they leave out.
- [Blueprint]({SITE_URL}blueprint.html): {proved} results proved in Lean and the stated results not yet
  proved, with dependencies read from proof terms.
- [Program tree]({SITE_URL}tree.html): the library as roots, trunk and limbs.
- [Markets and bridges]({SITE_URL}joints.html): which model families are priced in a market.
- [Corpus]({SITE_URL}corpus.html): the theorem statements by status and area.
- [Subjects]({SITE_URL}subjects.html), [References]({SITE_URL}references.html).

## Repository documentation

- [Organization]({gh}/docs/organization.md): how the library is arranged.
- [Glossary]({gh}/docs/glossary.md): the terms used on this site.
- [CONTRIBUTING]({gh}/CONTRIBUTING.md) and [onboarding]({gh}/docs/onboarding.md): adding a theorem.
- [Research problems]({gh}/docs/research-problems/README.md): the open-problem catalogue.
- [AGENTS.md]({gh}/AGENTS.md): notes for agents that read, cite or change the repository.
"""
    (out / "llms.txt").write_text(text, encoding="utf-8")

