"""The docs site generator (tools/verify/docs_site.py) builds from a small index, and its
statement and prose renderers keep names linked and math whole."""

import json
import posixpath
from dataclasses import replace
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import unquote, urlsplit

import pytest

from tools.verify import docs_site
from tools.verify.decl_index import DeclIndex

MODULE = "MathFinLib.Models.BlackScholes.Call"


def _index(path):
    decls = [
        {"name": "MathFinLib.bsCall", "kind": "def", "module": MODULE, "line": 10, "doc": "The call.",
         "type": "ℝ → ℝ", "type_hash": "1", "uses": []},
        {"name": "MathFinLib.bsCall_pos", "kind": "theorem", "module": MODULE, "line": 20,
         "doc": "It is *positive*: $C > 0$.", "type": "∀ (x : ℝ), 0 < MathFinLib.bsCall x",
         "type_hash": "2", "uses": ["MathFinLib.bsCall"]},
    ]
    path.write_text(json.dumps({"toolchain": "test", "decls": decls}), encoding="utf-8")
    return path


def test_site_builds(tmp_path):
    out = tmp_path / "site"
    docs_site.build(_index(tmp_path / "idx.json"), out)
    for page in ("index.html", "blueprint.html", "joints.html", "corpus.html", "subjects.html",
                 "contracts.html",
                 "references.html", "search.json", "assets/site.css", "assets/site.js",
                 f"m/{MODULE}.html", "s/valuation-diffusions.html"):
        assert (out / page).is_file(), page
    joints = (out / "joints.html").read_text(encoding="utf-8")
    assert "Markets and bridges" in joints and "no priced model yet" in joints  # the fixture prices no market
    mod = (out / f"m/{MODULE}.html").read_text(encoding="utf-8")
    assert 'id="MathFinLib.bsCall_pos"' in mod
    assert 'class="mf" href="../m/MathFinLib.Models.BlackScholes.Call.html#MathFinLib.bsCall"' in mod
    assert "used by 1" in mod
    llms = (out / "llms.txt").read_text(encoding="utf-8")
    assert llms.startswith("# MathFinLib\n\n> ") and "\n## " in llms
    for word in ("full", "library_wrapper", "reduced_core", "lean-toolchain", "lake-manifest.json",
                 "formalization_scope", "search.json"):
        assert word in llms, word
    idx = (out / "index.html").read_text(encoding="utf-8")
    assert "<h3>Learn</h3>" in idx and "<h3>Use it</h3>" in idx and "<h3>Research</h3>" in idx
    assert "docs/glossary.md" in idx  # the nav links the glossary
    rows = json.loads((out / "search.json").read_text(encoding="utf-8"))
    assert {r["n"] for r in rows} == {"MathFinLib.bsCall", "MathFinLib.bsCall_pos"}


def test_statement_links_and_short_names(tmp_path):
    idx = DeclIndex.load(_index(tmp_path / "idx.json"))
    link = docs_site.Linker(idx, "../", dict(idx.decls))
    html = link.statement("∀ [inst : MeasurableSpace Ω] (T : ℝ), MeasureTheory.Integrable "
                          "(MathFinLib.bsCall T.toNNReal)")
    assert "[MeasurableSpace" in html and "inst :" not in html
    assert '>Integrable</a>' in html and "mathlib4_docs" in html
    assert '>bsCall</a>' in html
    assert "T.toNNReal" in html  # a local variable, not a name to link


def test_prose_keeps_math_whole():
    s = docs_site.first_sentence("The formula $f(B_T) = \\int_0^T f'(B_s)\\,dB_s$ holds. Next.", 30)
    assert s.count("$") % 2 == 0 and s.endswith("…")
    assert docs_site.first_sentence("A $x.y$ dot. B.") == "A $x.y$ dot."
    inline = docs_site._inline("**bold across `code`** and $a*b*c$")
    assert "<strong>bold across <code>code</code></strong>" in inline
    assert "$a*b*c$" in inline


# ---- the Landmarks page: curated headline results, each with its exact statement

def test_landmarks_toml_has_the_required_keys():
    landmarks = docs_site.load_landmarks()         # raises on a malformed entry
    assert landmarks
    for e in landmarks:
        assert all(e[k].strip() for k in docs_site.LANDMARK_KEYS), e["decl"]
    assert {"MathFinLib.IsFilteredPreBrownian.isLocalMartingale_ito", "MathFinLib.Contracts.BlackScholes.europeanCall_isSelfFinancing"} \
        <= {e["decl"] for e in landmarks}


def test_talk_pages_select_only_what_exists():
    talks = docs_site.load_talks()                 # raises on a name that selects nothing
    assert {t["slug"] for t in talks} >= {"rio-2026"}
    for t in talks:
        assert len(set(t.get("landmarks", []))) == len(t.get("landmarks", [])), t["slug"]
        assert len(set(t.get("problems", []))) == len(t.get("problems", [])), t["slug"]


def test_talk_with_an_unknown_landmark_fails_loudly(tmp_path):
    (tmp_path / "t.toml").write_text(
        'slug = "t"\ntitle = "T"\nevent = "E"\nintro = "I"\nlandmarks = ["MathFinLib.nope"]\n',
        encoding="utf-8")
    try:
        docs_site.load_talks(tmp_path)
    except ValueError:
        return
    raise AssertionError("a talk selecting an unknown landmark was accepted")


def test_malformed_landmark_fails_loudly(tmp_path):
    bad = tmp_path / "landmarks.toml"
    bad.write_text('[[landmark]]\ndecl = "MathFinLib.x"\ntitle = "X"\nsummary = "s"\n',
                   encoding="utf-8")
    try:
        docs_site.load_landmarks(bad)
    except ValueError as err:
        assert "scope" in str(err)
    else:
        raise AssertionError("a landmark without `scope` was accepted")


def test_landmarks_page_shows_statements_and_placeholders(tmp_path):
    landmarks = docs_site.load_landmarks()
    gone = "MathFinLib.Contracts.BlackScholes.europeanCall_isSelfFinancing"          # not in this index: a card, not a crash
    present = [e["decl"] for e in landmarks if e["decl"] != gone]
    decls = [{"name": n, "kind": "theorem", "module": MODULE, "line": i + 1, "doc": None,
              "type": f"STATEMENT_{i} (x : ℝ)", "type_hash": str(i), "uses": []}
             for i, n in enumerate(present)]
    path = tmp_path / "idx.json"
    path.write_text(json.dumps({"toolchain": "test", "decls": decls}), encoding="utf-8")
    site = docs_site.Site.load(path)
    link = docs_site.Linker(site.idx, "", {d.name: d for ds in site.decls.values() for d in ds})
    for e in landmarks:
        html = docs_site.landmark_card(site, link, e, {})
        if e["decl"] == gone:
            assert "Not in this build" in html and "STATEMENT_" not in html
        else:
            assert f"STATEMENT_{present.index(e['decl'])} (x : ℝ)" in html, e["decl"]
            assert "Scope." in html


def test_landmark_path_is_restricted_to_anchors():
    def mk(n, uses):
        return docs_site.IndexedDecl(
            name=n, kind="theorem", module=MODULE, line=1, private=False, doc=None, type="",
            type_hash=n, type_uses_mathfin=True, uses=tuple(uses), attrs=())
    idx = DeclIndex("test")
    for d in (mk("top", ["helper", "mid"]), mk("helper", ["base"]), mk("mid", ["base"]),
              mk("base", [])):
        idx.decls[d.name] = d
    path = docs_site.landmark_path(idx, "top", {"top": "Top", "mid": "Mid", "base": "Base"})
    assert [a for a, _ in path] == ["mid", "base"]       # `helper` is not an anchor
    assert dict(path)["mid"] == "Base"


# ---- the tree's exceptions (tools/verify/tree_map.toml): a drawing aid, so only its shape is checked

def test_tree_map_places_name_real_cells():
    from tools.verify import program_tree, taxonomy
    exceptions = program_tree.load_map()
    assert exceptions
    for label, cell in exceptions.items():
        assert cell in taxonomy.cells(), (label, cell)
    # a proved node sits in the cell of its module unless the map says otherwise
    node = {"s": "proved", "l": "thm:x", "m": "MathFinLib.Models.BlackScholes.Call"}
    assert program_tree.place_node(node, {}) == ("valuation/diffusions", "diffusions")
    assert program_tree.place_node(node, {"thm:x": "probability/laws"})[0] == "probability/laws"
    front = {"s": "frontier", "l": "thm:y", "area": "risk/credit", "family": "default"}
    assert program_tree.place_node(front, {}) == ("risk/credit", "default")
    parts = program_tree.crown_order(taxonomy.parts())
    assert [p["key"] for p in parts if p["kind"] == "limb"] == ["choice", "valuation", "risk"]


def test_worked_proof_link_on_both_theorem_and_landmark(tmp_path):
    path = tmp_path / "idx.json"
    _index(path)
    site = docs_site.Site.load(path)
    name = "MathFinLib.bsCall_pos"
    d = site.idx.decls[name]
    client = docs_site.IndexedDecl(
        name="covered", kind="theorem", module="MathFinLibExamples.Applications.Call", line=17,
        private=False, doc=None, type="A", type_hash="3", type_uses_mathfin=True, uses=(name,),
        type_uses=(name,), attrs=(), value_uses=(name,), axioms=())
    site.idx.revision = "fixture-revision"
    site.examples = docs_site.proofs_by_theorem(
        site.idx, DeclIndex("test", {"covered": client}, revision=site.idx.revision))
    link = docs_site.Linker(site.idx, "", site.idx.decls)
    entry = {"decl": name, "title": "Value", "summary": "Positive", "scope": "Finite"}
    for html in (docs_site.decl_html(site, d, link), docs_site.landmark_card(site, link, entry, {})):
        assert "Worked applications" in html
        assert "/blob/fixture-revision/MathFinLibExamples/Applications/Call.lean#L17" in html
    site.examples = docs_site.proofs_by_theorem(
        site.idx, DeclIndex("test", {"covered": replace(client, value_uses=())},
                            revision=site.idx.revision))
    assert not docs_site.worked_examples(site, name)


def test_site_requires_matching_compiled_revision_and_landmarks(tmp_path):
    out = tmp_path / "site"
    path = _index(tmp_path / "idx.json")
    with pytest.raises(ValueError, match="no recorded revision"):
        docs_site.build(path, out, revision="this-run")
    with pytest.raises(ValueError, match="headline results missing worked proofs"):
        docs_site.build(path, out, require_landmarks=True)
    assert not out.exists()


@pytest.mark.parametrize("examples_revision", [None, "older-run"])
def test_site_rejects_partly_stamped_or_mixed_revision_artifacts(tmp_path, examples_revision):
    path = _index(tmp_path / "lib.json")
    library = json.loads(path.read_text())
    library["revision"] = "this-run"
    path.write_text(json.dumps(library))
    examples = tmp_path / "examples.json"
    examples.write_text(json.dumps({"toolchain": "test", "revision": examples_revision, "decls": []}))
    with pytest.raises(ValueError, match="same revision"):
        docs_site.build(path, tmp_path / "site", examples_index=examples, revision="this-run")


def test_site_requires_proof_fields_from_legacy_client_index(tmp_path):
    path = _index(tmp_path / "lib.json")
    examples = tmp_path / "examples.json"
    examples.write_text(json.dumps({"toolchain": "test", "decls": [
        {"name": "old", "kind": "theorem", "module": "MathFinLibExamples.Applications.Call",
         "type_hash": "3", "type_uses": [], "uses": ["MathFinLib.bsCall_pos"]},
    ]}))
    with pytest.raises(ValueError, match="missing compiled value_uses or axioms"):
        docs_site.build(path, tmp_path / "site", examples_index=examples)


# ---- menu, statements, applications, filters, links

def _layout_parts(stmt):
    parts = docs_site.layout(stmt)
    assert "".join(t for _, t in parts) == stmt          # nothing lost, nothing added
    return [(k, t.strip()) for k, t in parts]


def test_statement_layout_splits_at_top_level_only():
    assert _layout_parts("∀ {Ω : Type} [inst : Foo Ω] (f : ℝ → ℝ), (∀ x, 0 ≤ f x) → Bar f → Baz (f 0 → 1)") == [
        ("v", "∀ {Ω : Type}"), ("v", "[inst : Foo Ω]"), ("v", "(f : ℝ → ℝ),"),
        ("h", "(∀ x, 0 ≤ f x) →"), ("h", "Bar f →"), ("c", "Baz (f 0 → 1)")]


@pytest.mark.parametrize("stmt", [
    "∑ i, f i → g i = 0 → h",                     # a binder notation would capture the arrow
    "P ↔ ∀ x, Q x → R x",                        # the arrow is under the equivalence
    "A ) → B",                                     # unbalanced
])
def test_statement_layout_falls_back_when_the_split_is_not_certain(stmt):
    assert [k for k, _ in _layout_parts(stmt)] in ([], ["c"])


def test_statement_layout_of_every_shape_keeps_the_text():
    for stmt in ("", "a = b", "∀ x, x = x", "fun x => x → y", "∀ (a b : ℕ),\n a → b"):
        assert "".join(t for _, t in docs_site.layout(stmt)) in (stmt, "")


def test_math_text_drops_only_markup():
    s = docs_site.math_text("f_xx and e^{-rt} S_t < K, in pathAssets_strong_solution")
    assert "f<sub>xx</sub>" in s and "e<sup>-rt</sup>" in s and "S<sub>t</sub> &lt; K" in s
    assert "pathAssets_strong_solution" in s


class _Page(HTMLParser):
    def __init__(self, text):
        super().__init__()
        self.links, self.ids = [], []
        self.feed(text)

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        self.ids += [a["id"]] if "id" in a else []
        if tag in ("a", "link", "script", "img"):
            self.links += [a[k] for k in ("href", "src") if k in a]


def _broken_links(out):
    pages = {p.relative_to(out).as_posix(): _Page(p.read_text(encoding="utf-8"))
             for p in out.rglob("*.html")}
    bad = []
    for name, page in pages.items():
        assert len(page.ids) == len(set(page.ids)), f"duplicate id in {name}"
        for link in page.links:
            url = urlsplit(link)
            if url.scheme or link.startswith("//"):
                continue
            if url.path.startswith(docs_site.SITE_PATH):
                target = url.path[len(docs_site.SITE_PATH):]
            elif url.path:
                target = posixpath.normpath(posixpath.join(posixpath.dirname(name), url.path))
            else:
                target = name
            if not (out / target).exists():
                bad.append((name, link))
            elif url.fragment and target in pages and unquote(url.fragment) not in pages[target].ids:
                bad.append((name, link))
    return bad


@pytest.fixture(scope="module")
def built(tmp_path_factory):
    tmp = tmp_path_factory.mktemp("site")
    docs_site.build(_index(tmp / "idx.json"), tmp / "out")
    return tmp / "out"


def test_menu_reaches_every_top_level_page(built):
    menu = [u for _, t in docs_site.NAV for u, _ in ([(t, "")] if isinstance(t, str) else t)]
    targets = {u.split("#")[0] for u in menu if not u.startswith("http")}
    for url in targets:
        assert (built / url).is_file(), url
    home = (built / "index.html").read_text(encoding="utf-8")
    for url in menu:
        assert f'href="{url}"' in home, url
    # pages reached from another page rather than from the menu
    linked = {urlsplit(l).path for p in targets for l in _Page((built / p).read_text("utf-8")).links}
    talks = {f'{t["slug"]}.html' for t in docs_site.load_talks()}
    for page in built.glob("*.html"):
        assert page.name in targets | linked | talks | {"404.html"}, page.name


def test_no_internal_link_is_broken(built):
    # names of other modules in docstrings and the curated TOML files are absent from the fixture
    assert not [b for b in _broken_links(built) if "MathFinLib" not in b[1]]


def test_filters_have_their_data(built):
    rows = json.loads((built / "corpus.json").read_text(encoding="utf-8"))
    stems = {p.stem for p in Path("benchmarks").glob("*.json")}
    assert {r["a"] for r in rows} <= stems
    assert stems <= set(docs_site.AREA_NAMES), "give the new benchmark file an area name"
    assert all(r["i"] and r["n"] and r["s"] for r in rows)
    corpus = (built / "corpus.html").read_text(encoding="utf-8")
    for area in {r["a"] for r in rows}:
        assert f'value="{area}"' in corpus and f'href="corpus/{area}.html"' in corpus
        assert (built / "corpus" / f"{area}.html").is_file()      # readable without JavaScript


def test_every_named_first_label_is_on_the_blueprint():
    from tools.verify import taxonomy
    nodes = json.loads(Path("docs/blueprint_nodes.json").read_text(encoding="utf-8"))
    nodes = nodes.get("nodes", []) if isinstance(nodes, dict) else nodes
    labels = {n.get("latexLabel") or n.get("label") for n in nodes}
    first = taxonomy.load()["tree"]["first_labels"]
    assert first and not [x for x in first if x not in labels]


@pytest.mark.parametrize("compiled", [False, True])
def test_applications_page(tmp_path, compiled):
    lib = _index(tmp_path / "lib.json")
    data = json.loads(lib.read_text())
    data["revision"] = "r"
    lib.write_text(json.dumps(data))
    source = tmp_path / "apps"
    source.mkdir()
    (source / "Call.lean").write_text(
        "/-!\n# Using the library: is the call positive?\n\n`claim` says yes, by `bsCall_pos`.\n-/\n"
        "/-- The answer. -/\ntheorem claim : 0 < 1 := by norm_num\n")
    (source / "Records.lean").write_text("/-! # Records -/\ndef x := 1\n")
    examples = None
    if compiled:
        claim = {"name": "claim", "kind": "theorem", "module": "MathFinLibExamples.Applications.Call",
                 "line": 7, "type": "0 < 1", "type_hash": "9", "type_uses": [],
                 "uses": ["MathFinLib.bsCall_pos"], "value_uses": ["MathFinLib.bsCall_pos"], "axioms": []}
        path = tmp_path / "examples.json"
        path.write_text(json.dumps({"toolchain": "test", "revision": "r", "decls": [claim]}))
        examples = DeclIndex.load(path)
    idx = DeclIndex.load(lib)
    apps = docs_site.applications.load(idx, examples, source, tmp_path / "none.lean")
    assert [a.slug for a in apps] == ["Call"]                     # no theorem, no page
    assert apps[0].title == "Is the call positive?"
    assert apps[0].compiled == compiled and apps[0].uses == {"MathFinLib.bsCall_pos"}
    site = docs_site.Site.load(lib)
    site.applications = apps
    out = tmp_path / "out"
    out.mkdir()
    link = docs_site.Linker(site.idx, "", site.idx.decls)
    docs_site.applications.build(site, out, link, examples)
    assert 'href="applications/Call.html"' in (out / "applications.html").read_text("utf-8")
    page = (out / "applications/Call.html").read_text("utf-8")
    assert "The answer." in page and "0 &lt; 1" in page
    assert f'href="../m/{MODULE}.html#MathFinLib.bsCall_pos"' in page   # to the library ...
    assert "applications/Call.html" in docs_site.worked_examples(site, "MathFinLib.bsCall_pos", "")  # ... and back


def test_every_real_application_gets_a_title_and_a_question(tmp_path):
    idx = DeclIndex.load(_index(tmp_path / "idx.json"))
    apps = docs_site.applications.load(idx)
    assert len(apps) > 30
    for a in apps:
        assert a.title != a.slug and a.summary and a.theorems, a.slug
