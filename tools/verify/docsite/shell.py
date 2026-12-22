"""The page around every page: head, menu, search, footer."""

from __future__ import annotations

from .text import esc, plain

REPO_URL = "https://github.com/formal-applied-math/mathfinlib"
SITE_URL = "https://formal-applied-math.github.io/mathfinlib/"
SITE_PATH = "/mathfinlib/"          # where Pages serves the site; only the 404 page needs it
DATASET_URL = "https://huggingface.co/datasets/formal-applied-math/mathfinlib-theorems"
GLOSSARY = f"{REPO_URL}/blob/main/docs/glossary.md"
MANUAL = f"{REPO_URL}/blob/main/docs/beginners-manual.md"

FONTS = ("https://fonts.googleapis.com/css2?family=JetBrains+Mono:wght@400;600"
         "&family=Source+Serif+4:opsz,wght@8..60,500;8..60,600;8..60,700&display=swap")
KATEX = "https://cdnjs.cloudflare.com/ajax/libs/KaTeX/0.16.9/"
ABOUT = ("MathFinLib is a Lean 4 library of formally verified mathematical finance, "
         "built on Mathlib and BrownianMotion.")

# The menu: a link, or a group of links. Every top-level page of the site is reached from here.
NAV: list[tuple[str, str | list[tuple[str, str]]]] = [
    ("Applications", "applications.html"),
    ("Build", "build.html"),
    ("Theorems", [("landmarks.html", "Headline theorems"), ("blueprint.html", "Blueprint"),
                  ("tree.html", "Program tree")]),
    ("Library", [("index.html#areas", "Areas"), ("contracts.html", "Contracts"),
                 ("joints.html", "Markets and bridges"), ("corpus.html", "Corpus"),
                 ("subjects.html", "Subjects")]),
    ("Reference", [("references.html", "References"), (GLOSSARY, "Glossary"),
                   (MANUAL, "Lean for mathematicians"), (REPO_URL, "Source on GitHub")]),
]


def term(word: str, text: str = "") -> str:
    """A link to ``word``'s entry in the glossary (anchor: lowercase, spaces as hyphens)."""
    return f'<a href="{GLOSSARY}#{word.lower().replace(" ", "-")}">{text or word}</a>'


def _menu(base: str, current: str) -> str:
    def link(url: str, text: str) -> str:
        href = url if url.startswith("http") else base + url
        here = " aria-current=page" if url == current else ""
        return f'<a href="{href}"{here}>{text}</a>'

    out = []
    for label, target in NAV:
        if isinstance(target, str):
            out.append(link(target, label))
            continue
        inside = " here" if current in [u for u, _ in target] else ""
        out.append(f'<details class="menu{inside}" name="menu"><summary>{label}</summary>'
                   f'<div>{"".join(link(u, t) for u, t in target)}</div></details>')
    return "".join(out)


def page(title: str, body: str, base: str, current: str = "", desc: str = "",
         path: str | None = None, scripts: tuple[str, ...] = ()) -> str:
    """``path`` is the page's address under the site root, for the canonical and preview tags.
    KaTeX is loaded only by a page that has mathematics to typeset."""
    desc = " ".join(plain(desc).split()) or ABOUT
    where = path if path is not None else current
    url = SITE_URL + ("" if where == "index.html" else where)
    extra = ""
    if "data-math" in body and "$" in body:
        extra = (f'<link rel="stylesheet" href="{KATEX}katex.min.css">'
                 f'<script src="{KATEX}katex.min.js" defer></script>'
                 f'<script src="{KATEX}contrib/auto-render.min.js" defer></script>')
    extra += "".join(f'<script src="{s if s.startswith("http") else base + s}" defer></script>'
                     for s in scripts)
    return f"""<!doctype html><html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{esc(plain(title))}</title><meta name="description" content="{esc(desc)}">
<link rel="canonical" href="{esc(url)}"><link rel="icon" href="{base}assets/icon.svg" type="image/svg+xml">
<meta property="og:type" content="website"><meta property="og:site_name" content="MathFinLib">
<meta property="og:title" content="{esc(plain(title))}"><meta property="og:description" content="{esc(desc)}">
<meta property="og:url" content="{esc(url)}"><meta property="og:image" content="{SITE_URL}assets/card.png">
<meta name="twitter:card" content="summary_large_image">
<link rel="preconnect" href="https://fonts.googleapis.com">
<link rel="preconnect" href="https://fonts.gstatic.com" crossorigin><link rel="stylesheet" href="{FONTS}">
<link rel="stylesheet" href="{base}assets/site.css">
<script>document.documentElement.classList.add("has-js");try{{const t=localStorage.getItem("mf-theme");if(t)document.documentElement.dataset.theme=t}}catch(e){{}}</script>
{extra}<script src="{base}assets/site.js" defer></script></head>
<body data-base="{base}"><a class="skip" href="#content">Skip to content</a>
<header class="top"><div class="top-in">
<a class="brand" href="{base}index.html">MathFin<span>Lib</span></a>
<nav class="nav" aria-label="Main">{_menu(base, current)}</nav>
<div class="search" role="search"><input id="q" type="search" autocomplete="off" spellcheck="false"
 placeholder="Search theorems and definitions" aria-label="Search theorems and definitions"><kbd aria-hidden="true">/</kbd>
<div class="results" id="results"></div><span class="sr" id="q-status" role="status"></span></div>
<button class="theme" id="theme" type="button" title="Switch light and dark" aria-label="Switch light and dark">◐</button>
</div></header><main id="content" tabindex="-1">{body}</main>
<footer><div>MathFinLib · Lean 4 · built on Mathlib and BrownianMotion ·
<a href="{REPO_URL}">source</a> · generated from the library's declaration index</div></footer>
</body></html>"""


def legend(items: list[tuple[str, str, str]]) -> str:
    """(css colour var, label, extra class) per item."""
    return '<div class="legend">' + "".join(
        f'<span><i class="{c}" style="background:var({v})"></i>{esc(t)}</span>'
        for v, t, c in items) + "</div>"
