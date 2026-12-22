"""The builder page of the documentation site (build.html): contracts, pictures, hedges, theorems
and block proofs, assembled in the browser from blocks that mirror ``MathFinLib/Contracts``.

The model is ``site_assets/builder-core.js`` and the page ``site_assets/builder.js``; this module
writes the shell and the links from each theorem the page can name to its module page.
``MathFinLibTest/Builder.lean`` holds what the same code writes, so each build compiles it.
"""

from __future__ import annotations

import json
import re
from collections.abc import Callable, Mapping
from pathlib import Path

CORE = Path(__file__).parents[1] / "site_assets" / "builder-core.js"
_CITED = re.compile(r'"((?:Contracts|Market)\.[A-Za-z_][\w.\']*[\w\'])"')


def cited_names() -> list[str]:
    """The library declarations the page can name, read off its script."""
    text = CORE.read_text(encoding="utf-8")
    names = {f"MathFinLib.{n}" for n in _CITED.findall(text)}
    # the Black-Scholes theorems are named by a prefix and a table
    names |= {f"MathFinLib.Contracts.BlackScholes.{n}"
              for n in re.findall(r'\w+: "(value_\w+)"', text)}
    names.discard("MathFinLib.Contracts.BlackScholes")
    return sorted(names)


def build_builder(out: str | Path, page: Callable[..., str], urls: Mapping[str, str]) -> None:
    """Write ``build.html``. ``page`` is the site's page shell; ``urls`` maps a declaration's full
    name to its address on the site, and a name without one is shown unlinked."""
    links = {n: urls[n] for n in cited_names() if n in urls}
    data = json.dumps(links, ensure_ascii=False).replace("</", "<\\/")
    body = f"""<link rel="stylesheet" href="assets/builder.css">
<h1>Build</h1>
<p class="lede ink2">A contract made of blocks: what it pays, how to hedge it, the library theorems
that apply, and a Lean file to check them.</p>
<div id="mfb"><noscript><p>This page needs JavaScript.</p></noscript></div>
<script type="application/json" id="mfb-decls">{data}</script>
<script src="assets/builder-core.js" defer></script>
<script src="assets/builder.js" defer></script>"""
    (Path(out) / "build.html").write_text(
        page("Build a contract — MathFinLib", body, "", "build.html",
             "Build a financial contract from blocks: term sheet, payoff, static hedge, library "
             "theorems and a Lean file."),
        encoding="utf-8")
