"""The builder page (tools/verify/site_builder.py). What the page's Lean writer produces is kept in
``MathFinLibTest/Builder.lean``, which every build compiles; these tests keep the two equal, hold
the JavaScript hedge compiler to the payoff it claims to replicate, and check that untrusted links
cannot put anything into the generated Lean."""

import re
import shutil
import subprocess
from pathlib import Path

import pytest

from tools.verify import site_builder

ROOT = Path(__file__).resolve().parents[1]
GENERATOR = ROOT / "tests" / "fixtures" / "builder_gen.js"
CHECKS = ROOT / "tests" / "fixtures" / "builder_check.js"


def _node(*args):
    node = shutil.which("node")
    if node is None:
        pytest.skip("node is not installed, so the builder's JavaScript cannot be run")
    return subprocess.run([node, *map(str, args)], cwd=ROOT, capture_output=True, text=True,
                          timeout=120)


def test_lean_file_is_what_the_builder_writes():
    run = _node("-e", f"process.stdout.write(require({str(GENERATOR)!r}).leanTestFile())")
    assert run.returncode == 0, run.stderr
    committed = (ROOT / "MathFinLibTest" / "Builder.lean").read_bytes()
    assert run.stdout.encode() == committed, "run: node tests/fixtures/builder_gen.js"


def test_lean_file_covers_the_products_and_puzzles():
    text = (ROOT / "MathFinLibTest" / "Builder.lean").read_text(encoding="utf-8")
    assert len(re.findall(r"^noncomputable def product ", text, re.M)) >= 25
    assert len(re.findall(r"^namespace BuilderTest\.Puzzle", text, re.M)) == 5
    assert len(re.findall(r"^theorem compiled_hedge ", text, re.M)) >= 12
    assert not re.search(r"\b(sorry|admit|native_decide)\b", text)
    umbrella = (ROOT / "MathFinLibTest.lean").read_text(encoding="utf-8")
    assert "public import MathFinLibTest.Builder\n" in umbrella


def test_model_checks_in_node():
    """Hedge equals payoff at rational prices on random payoffs; links are validated."""
    run = _node(CHECKS)
    assert run.returncode == 0, run.stdout + run.stderr


def test_every_cited_theorem_is_declared():
    sources = "\n".join(p.read_text(encoding="utf-8") for p in (ROOT / "MathFinLib").rglob("*.lean"))
    names = site_builder.cited_names()
    assert len(names) > 25
    for name in names:
        last = name.rsplit(".", 1)[1]
        assert re.search(rf"\b(theorem|lemma|def|instance|abbrev)\s+([\w.']+\.)?{re.escape(last)}\b"
                         rf"|\bPayoff\.{re.escape(last)}\b", sources), name


def test_scripts_build_no_html_from_data():
    for name in ("builder-core.js", "builder.js"):
        text = (ROOT / "tools/verify/site_assets" / name).read_text(encoding="utf-8")
        assert not re.search(r"innerHTML|outerHTML|insertAdjacentHTML|document\.write|\beval\(|new Function",
                             text), name


def test_page_links_and_wording(tmp_path):
    def page(title, body, base, current="", desc=""):
        return body

    site_builder.build_builder(tmp_path, page, {"MathFinLib.Contracts.boxSpread_equiv": "m/x.html#y",
                                                "Not.cited": "m/z.html"})
    html = (tmp_path / "build.html").read_text(encoding="utf-8")
    assert '"MathFinLib.Contracts.boxSpread_equiv": "m/x.html#y"' in html and "Not.cited" not in html
    assert 'src="assets/builder-core.js"' in html
    page_text = (ROOT / "tools/verify/site_assets/builder.js").read_text(encoding="utf-8")
    assert "has not run it" in page_text and "To check it, run it with Lean" in page_text
    assert not re.search(r"your (product|contract|proof) (is|has been) (verified|proved|checked)",
                         page_text, re.I)
