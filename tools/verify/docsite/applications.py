"""The worked applications: the files of ``MathFinLibExamples/Applications``, each a question with
numbers, answered in Lean using only the public library."""

from __future__ import annotations

import re
import textwrap
from collections import Counter, defaultdict
from dataclasses import dataclass, field
from pathlib import Path

from .. import taxonomy
from ..decl_index import DeclIndex, IndexedDecl
from ..downstream import applications as compiled_uses
from .model import LAYER_NAMES, LAYER_OF_KIND, Site, decl_url, section_info, section_url
from .shell import REPO_URL, page
from .statements import Linker
from .text import breakable, esc, markdown, plain

APPLICATIONS = Path("MathFinLibExamples/Applications")
ROOT_MODULE = Path("MathFinLibExamples.lean")
_DECL = re.compile(r"(?m)^(?:@\[[^\]]*\]\s*)?(?:(?:noncomputable|protected)\s+)*theorem\s+([\w'.]+)")
_DOC = re.compile(r"/--((?:(?!-/).)*)-/\s*(?:@\[[^\]]*\]\s*)?(?:(?:noncomputable|protected)\s+)*$", re.S)


@dataclass
class Theorem:
    name: str
    line: int
    signature: str
    doc: str


@dataclass
class Application:
    module: str
    path: str
    title: str
    doc: str                        # the module docstring without its title
    summary: str                    # its line in MathFinLibExamples.lean, or the first paragraph
    theorems: list[Theorem]
    cell: str = ""                  # the area most of the library results it uses come from
    uses: set[str] = field(default_factory=set)    # public library declarations
    compiled: bool = False          # `uses` read from the proofs rather than from the text

    @property
    def slug(self) -> str:
        return self.module.rsplit(".", 1)[-1]

    @property
    def url(self) -> str:
        return f"applications/{self.slug}.html"


def _signature(code: str, start: int) -> str:
    """The source text of a theorem up to its ``:=``."""
    depth = 0
    for i in range(start, len(code)):
        c = code[i]
        if c in "([{⟨":
            depth += 1
        elif c in ")]}⟩":
            depth -= 1
        elif depth == 0 and code.startswith(":=", i) and not re.search(r"\blet\s[^\n:]*$", code[start:i]):
            return code[start:i].rstrip()
    return code[start:].split("\n", 1)[0]


def parse(path: Path, module: str, summary: str = "") -> Application | None:
    """An application from its source; None for a file with no theorem (the shared records)."""
    code = path.read_text(encoding="utf-8")
    head = re.search(r"/-!(.*?)-/", code, re.S)
    doc = textwrap.dedent(head.group(1)).strip() if head else ""
    title = module.rsplit(".", 1)[-1]
    if doc.startswith("# "):
        first, _, doc = doc.partition("\n")
        title = re.sub(r"^Using the library:\s*", "", first[2:].strip())
        title = title[:1].upper() + title[1:]
    theorems = []
    for m in _DECL.finditer(code):
        before = _DOC.search(code[:m.start()])
        theorems.append(Theorem(m.group(1), code.count("\n", 0, m.start()) + 1,
                                _signature(code, m.start()),
                                textwrap.dedent(before.group(1)).strip() if before else ""))
    if not theorems:
        return None
    if not summary:
        summary = " ".join(doc.strip().split("\n\n")[0].split())
    summary = summary[:1].upper() + summary[1:]
    return Application(module, path.as_posix(), title, doc.strip(), summary, theorems)


def summaries(root_module: Path = ROOT_MODULE) -> dict[str, str]:
    """The one-paragraph answer per application that ``MathFinLibExamples.lean`` lists."""
    if not root_module.is_file():
        return {}
    text = root_module.read_text(encoding="utf-8")
    found = re.findall(r"(?ms)^\* `Applications\.(\w+)`:\s*(.*?)(?=^\* |^-/|^[ \t]*$)", text)
    return {name: " ".join(body.split()) for name, body in found}


def _named(text: str, decls: dict[str, IndexedDecl], short: dict[str, str]) -> set[str]:
    out = set()
    for token in re.findall(r"`([^`\s]+)`", text):
        for name in (token, "MathFinLib." + token):
            if name in decls:
                out.add(name)
                break
        else:
            if token in short:
                out.add(short[token])
    return out


def load(idx: DeclIndex, examples: DeclIndex | None = None, directory: Path = APPLICATIONS,
         root_module: Path = ROOT_MODULE) -> list[Application]:
    """Every application, with the library declarations it uses: from its compiled proofs when
    ``examples`` is given, else the declarations its own text names."""
    lines = summaries(root_module)
    apps = []
    for path in sorted(directory.glob("*.lean")):
        app = parse(path, f"MathFinLibExamples.Applications.{path.stem}", lines.get(path.stem, ""))
        if app:
            apps.append(app)
    public = {n: d for n, d in idx.decls.items() if not d.private}
    # a last name that only one declaration has, and long enough not to be an ordinary word
    last = Counter(n.rsplit(".", 1)[-1] for n in public)
    short = {n.rsplit(".", 1)[-1]: n for n in public
             if last[n.rsplit(".", 1)[-1]] == 1 and "_" in n.rsplit(".", 1)[-1]}
    used = compiled_uses(idx, examples) if examples else {}
    for app in apps:
        app.compiled = bool(used.get(app.module))
        app.uses = used[app.module] if app.compiled else _named(app.doc + " " + app.summary,
                                                               public, short)
        words = set(re.findall(r"[\w']+", Path(app.path).read_text(encoding="utf-8")))
        basis = app.uses or {short[w] for w in words if w in short}
        cells = Counter(c for n in sorted(basis)
                        if (c := taxonomy.cell_of(public[n].module)) and c in taxonomy.cells())
        limbs = Counter({c: k for c, k in cells.items()
                         if taxonomy.cells()[taxonomy.part_of(c)]["kind"] == "limb"})
        best = limbs or cells       # the finance it is about, before the tools it uses
        app.cell = max(best, key=lambda c: (best[c], c)) if best else ""
    return apps


def _part(app: Application) -> str:
    """The heading an application is listed under: the taxonomy part of its area."""
    if not app.cell:
        return "Other"
    part = taxonomy.cells()[taxonomy.part_of(app.cell)]
    return part["title"] if part["kind"] == "limb" else LAYER_NAMES[LAYER_OF_KIND[part["kind"]]]


def build(site: Site, out: Path, link: Linker, examples: DeclIndex | None) -> None:
    (out / "applications").mkdir(exist_ok=True)
    groups: dict[str, list[Application]] = defaultdict(list)
    for app in site.applications:
        groups[_part(app)].append(app)
    order = sorted(groups, key=lambda g: (g == "Other", -len(groups[g]), g))
    blocks = []
    for i, name in enumerate(order):
        cards = "".join(
            f'<li data-text="{esc((a.title + " " + a.summary).lower())}">'
            f'<a class="m-title" href="{a.url}">{esc(plain(a.title))}</a>'
            + (f'<span class="m-name">{esc(section_info(a.cell)[0])}</span>' if a.cell else "")
            + f'<div class="m-lede">{markdown(a.summary, "")}</div></li>'
            for a in sorted(groups[name], key=lambda a: a.title))
        blocks.append(f'<section><h2 id="g{i}">{esc(name)}</h2><ul class="modlist">{cards}</ul></section>')
    toc = "".join(f'<a class="chip" href="#g{i}">{esc(n)} · {len(groups[n])}</a>'
                  for i, n in enumerate(order))
    body = f"""<h1>Worked applications</h1>
<p class="lede ink2">{len(site.applications)} concrete questions, each answered and proved in Lean,
many with numbers. Every file imports only the public library, as your own project would. Start here
to see what the theorems are for.</p>
<div class="chips">{toc}</div>
<input class="filter js" type="search" placeholder="Filter applications" aria-label="Filter applications" data-filter="#apps">
<div id="apps">{"".join(blocks)}</div>"""
    (out / "applications.html").write_text(
        page("Worked applications — MathFinLib", body, "", "applications.html",
             "Concrete questions in mathematical finance, answered and proved in Lean."),
        encoding="utf-8")
    for app in site.applications:
        _build_one(site, out, app, Linker(link.idx, "../", link.public), examples)


def _build_one(site: Site, out: Path, app: Application, link: Linker,
               examples: DeclIndex | None) -> None:
    source = f'{REPO_URL}/blob/{site.idx.revision or "main"}/{app.path}'
    named = set(re.findall(r"`(?:[\w']+\.)*([\w']+)`", app.doc))
    head = [t for t in app.theorems if t.name.rsplit(".", 1)[-1] in named]
    head = head or [t for t in app.theorems if t.doc] or app.theorems
    compiled = {d.name.rsplit(".", 1)[-1]: d for d in (examples.decls.values() if examples else ())
                if d.module == app.module and not d.private}

    def theorem(t: Theorem) -> str:
        d = compiled.get(t.name.rsplit(".", 1)[-1])
        stmt = (link.block(d.type) if d and d.type else
                f'<pre class="stmt-pre">{esc(t.signature)}</pre>')
        math = " data-math" if "$" in t.doc else ""
        doc = f'<div class="doc"{math}>{markdown(t.doc, "../")}</div>' if t.doc else ""
        return (f'<article class="decl" id="{esc(t.name)}"><div class="decl-h">'
                f'<h3 class="dname">{breakable(t.name)}</h3>'
                f'<a class="src" href="{source}#L{t.line}">proof</a></div>{doc}{stmt}</article>')

    others = [t for t in app.theorems if t not in head]
    rest = ""
    if others:
        items = "".join(f'<li><a href="{source}#L{t.line}">{breakable(t.name)}</a></li>' for t in others)
        rest = (f"<details><summary>More theorems in the file: {len(others)}</summary>"
                f'<ul class="toc lean">{items}</ul></details>')
    uses = ""
    if app.uses:
        decls = sorted((site.idx.decls[n] for n in app.uses), key=lambda d: (d.module, d.line))
        items = "".join(f'<li><a class="mono" href="../{decl_url(d)}">'
                        f'{breakable(d.name.removeprefix("MathFinLib."))}</a></li>' for d in decls)
        label = ("Library theorems its proofs use" if app.compiled
                 else "Library declarations its description names")
        uses = f'<h2>{label}</h2><ul class="uses">{items}</ul>'
    area = (f'<a class="chip" href="../{section_url(app.cell)}">{esc(section_info(app.cell)[0])}</a>'
            if app.cell else "")
    doc = markdown(app.doc, "../")
    math = " data-math" if "$" in doc else ""
    body = f"""<nav class="crumbs" aria-label="Breadcrumb"><a href="../index.html">Home</a> /
<a href="../applications.html">Applications</a></nav>
<h1>{esc(plain(app.title))}</h1>
<div class="chips">{area}<a class="chip" href="{source}">source file</a></div>
<div class="doc narrow"{math}>{doc}</div>
<h2>Theorems</h2>{"".join(map(theorem, head))}{rest}{uses}"""
    (out / app.url).write_text(
        page(f"{app.title} — MathFinLib", body, "../", "applications.html", app.summary,
             path=app.url), encoding="utf-8")
