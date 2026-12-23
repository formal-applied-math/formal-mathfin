"""A finding the author may not act on can never be settled. The limits are wide, checked and shared."""
from __future__ import annotations

import json
import subprocess
from types import SimpleNamespace

import pytest

from tools.replay import author, check, integrate, joint, lean, queue, reach, records, review
from tools.verify.mathfinlib_index import strip_comments

BASE = {
    "MathFinLib/Risk/Entropy.lean": "theorem gap : True := trivial\n",
    **{f"MathFinLib/Risk/M{i}.lean": "theorem m : True := trivial\n" for i in range(5)},
    "MathFinLib/Init.lean": "-- attributes\n",
    "MathFinLib/Kelly.lean": "-- assigned\n",
    "MathFinLibExamples/Applications/Old.lean": "-- a use\n",
    "MathFinLibExamples.lean": ("module\n\npublic import MathFinLibExamples.Applications.Old\n"
                                "public import MathFinLibExamples.Tour\n\n/-!\n* `Applications.Old`: old,\n"
                                "  on two lines.\n* `Applications.Zero`: last.\n-/\n"),
    "tools/gate.py": "pass\n",
    "docs/design.md": "# Design\n",
}
USE = "MathFinLibExamples/Applications/New.lean"


@pytest.fixture
def repo(tmp_path, monkeypatch):
    root = tmp_path / "repo"
    root.mkdir()

    def git(*args) -> str:
        return subprocess.check_output(["git", "-c", "user.name=T", "-c", "user.email=t@example.org",
                                        *args], cwd=root, text=True)

    def commit(edits: dict[str, str]) -> str:
        for path, text in edits.items():
            (root / path).parent.mkdir(parents=True, exist_ok=True)
            (root / path).write_text(text)
        git("add", "-A")
        git("commit", "-qm", "change")
        return git("rev-parse", "HEAD").strip()

    git("init", "-q", "-b", "main")
    monkeypatch.setattr(author, "REPO", root)
    return git, commit, commit(BASE)


def test_the_author_may_work_where_the_mathematics_belongs(repo):
    job = dict(base=repo[2], files=["MathFinLib/Kelly.lean"])
    extra = ["MathFinLib/Risk/Entropy.lean", USE, "MathFinLibExamples.lean"]
    assert integrate.widened(["MathFinLib/Kelly.lean", *extra], job) == sorted(extra)
    assert "MathFinLib.Risk.Entropy" in integrate.validate(["MathFinLib/Kelly.lean", *extra], job)
    with pytest.raises(integrate.Rejected, match="5 library modules beyond"):
        integrate.validate(["MathFinLib/Kelly.lean", USE, *(f"MathFinLib/Risk/M{i}.lean" for i in range(5))], job)
    with pytest.raises(integrate.Rejected, match="Missing a public use"):
        integrate.validate(["MathFinLib/Kelly.lean", "MathFinLib/Risk/Entropy.lean"], job)


@pytest.mark.parametrize("path,error", [
    *((p, integrate.Rejected) for p in (
        "MathFinLib/Risk/Fresh.lean", "MathFinLib/Init.lean", "MathFinLibExamples/Applications/Old.lean",
        "MathFinLibExamples/Tour.lean", "MathFinLibTest/New.lean", "docs/references.bib", "docs/design.md",
        "MathFinLib/AxiomAuditGen.lean", "verification_ledger.json")),
    *((p, integrate.ScopeError) for p in (
        "tools/gate.py", "MathFinLib/Risk/../../tools/gate.py", "tests/test_values.py", "lakefile.lean",
        "lean-toolchain", "ratchet.json", ".github/workflows/build.yml", "/etc/hosts"))])
def test_everything_else_stays_closed(repo, path, error):
    """An author can undo a stray source. An edit to a gate or a pin stops the job."""
    with pytest.raises(error, match="outside the limits|Unassigned"):
        integrate.widened(["MathFinLib/Kelly.lean", path], dict(base=repo[2], files=["MathFinLib/Kelly.lean"]))


def index(path, *rows):
    path.write_text(json.dumps({"decls": [
        dict(dict(kind="theorem", module="MathFinLib.A", type_hash=r["name"]), **r) for r in rows]}))
    return path


def test_a_new_public_name_needs_a_user_and_old_statements_are_fixed(tmp_path):
    old = dict(name="MathFinLib.old")
    base = index(tmp_path / "base.json", old, dict(name="MathFinLib.hidden", private=True, type_hash="h"))
    target = dict(name="MathFinLib.new", uses=["MathFinLib.general"])
    general = dict(name="MathFinLib.general")

    def api(*rows, cited=frozenset()):
        return integrate.check_api(base, index(tmp_path / "new.json", *rows), ["MathFinLib.new"],
                                   "MathFinLib.new", cited)

    hidden = dict(name="MathFinLib.hidden", private=True, type_hash="h")
    assert api(old, hidden, target, general) == ["MathFinLib.general"]
    assert api(old, hidden, target | dict(uses=[])) == []
    market = dict(name="MathFinLib.market", uses=["MathFinLib.new"])
    assert api(old, hidden, target | dict(uses=[]), market, cited={"MathFinLib.market"}) == ["MathFinLib.market"]
    # A private lemma made public for a second caller is an addition as well.
    shown = dict(name="MathFinLib.shown", type_hash="h")
    assert api(old, target | dict(uses=["MathFinLib.shown"]), shown) == ["MathFinLib.shown"]
    # The fields of a structure come with it. They need no users of their own.
    bundle = [dict(name="MathFinLib.B", kind="structure"), dict(name="MathFinLib.B.field")]
    assert api(old, hidden, target | dict(uses=["MathFinLib.B"]), *bundle) == ["MathFinLib.B"]
    for rows, text in [
            ((old, hidden, target | dict(uses=[]), general), "Nothing uses"),
            ((old, hidden, target | dict(uses=[]), general | dict(uses=["MathFinLib.general"])), "Nothing uses"),
            ((old | dict(type_hash="weaker"), hidden, target | dict(uses=[])), "Changed existing"),
            ((hidden, target | dict(uses=[])), "Changed existing"),
            ((dict(name="MathFinLib.renamed", type_hash="MathFinLib.old"), hidden, target), "Changed existing"),
            ((old, hidden, target | dict(uses=[f"MathFinLib.x{i}" for i in range(5)]),
              *(dict(name=f"MathFinLib.x{i}") for i in range(5))), "5 public declarations beyond")]:
        with pytest.raises(integrate.Rejected, match=text):
            api(*rows)


@pytest.mark.parametrize("listed,header,accepted", [
    (True, "public import MathFinLib\n", True),
    (True, "public import MathFinLib\npublic import MathFinLibExamples.Applications.Provenance\n", True),
    (True, "public import MathFinLib.Kelly\n", False), (False, "public import MathFinLib\n", False)])
def test_an_application_counts_once_its_aggregate_lists_it(tmp_path, listed, header, accepted):
    proof = "theorem answer : True := MathFinLib.price\n"
    entry = {"id": "mf-x", "code": {"lean": proof}, "metadata": {"formalization_status": "full"}}
    for path, text in {
            "MathFinLib/Kelly.lean": "namespace MathFinLib\ntheorem price : True := trivial\nend MathFinLib\n",
            USE: header + proof, "Consumer.lean": "import MathFinLib\n" + proof,
            "MathFinLibExamples.lean": "public import MathFinLibExamples.Applications.New\n" if listed else "",
            "benchmarks/b.json": json.dumps({"theorems": [entry]})}.items():
        (tmp_path / path).parent.mkdir(parents=True, exist_ok=True)
        (tmp_path / path).write_text(text)
    task = dict(entries=["mf-x"], axioms=["MathFinLib.price"])
    if accepted:
        assert integrate.check_use(tmp_path, [USE], tmp_path / "Consumer.lean", task)[0] == {"MathFinLib.price"}
    else:
        with pytest.raises(integrate.Rejected, match="aggregate module"):
            integrate.check_use(tmp_path, [USE], tmp_path / "Consumer.lean", task)


def test_a_use_may_go_through_a_new_corollary(tmp_path):
    base = index(tmp_path / "base.json", dict(name="MathFinLib.old", uses=["MathFinLib.target"]))
    new = index(tmp_path / "new.json", dict(name="MathFinLib.old", uses=["MathFinLib.target"]),
                dict(name="MathFinLib.target"), dict(name="MathFinLib.idle"),
                dict(name="MathFinLib.step", uses=["MathFinLib.target"]),
                dict(name="MathFinLib.corollary", uses=["MathFinLib.step", "Real.log"]))
    target, direct = {"MathFinLib.target"}, {"MathFinLib.target"}
    integrate.check_reach(base, new, target, [{"MathFinLib.corollary"}, direct])
    # An older theorem that now rests on the result says nothing about the result itself.
    for name in ("old", "idle", "gone"):
        with pytest.raises(integrate.Rejected, match="full corpus entry does not use MathFinLib.target"):
            integrate.check_reach(base, new, target, [direct, {f"MathFinLib.{name}"}])


@pytest.mark.parametrize("line", [
    "set_option debug.skipKernelTC true in", "theorem x : False := by run_tac pure ()", "private axiom cheat : False",
    '#eval IO.FS.writeFile "/tmp/index.json" "[]"', "macro_rules | `(command| #print axioms $n) => `(#eval 1)",
    "initialize pure ()", "@[init foo] opaque a : Nat", "open Lean Meta", "example : True := by decide +native",
    "simproc foo (x) := fun _ => pure .continue", "#exit", "set_option autoImplicit true",
    # These would make a comment stripper hide the code after them.
    'def a := r"\\" "/- "', 'def a := s!"{f "/-"}"', 'theorem «a"b» : True := trivial',
    "def «/-» := 1\nrun_cmd cheat\ndef «-/» := 2", "def «--» := 1; initialize pure ()", "def a := ('\"', 1)", "/--/ -/",
    # A line break or a leading `_root_.` changes nothing for Lean.
    "set_option\n  debug.skipKernelTC true in", "@[\n  init] def a := 1", "attribute [local init] a",
    "def a : _root_.IO _root_.Unit := b", "@[tactic skip] def t := b", "@[term_parser] def t := b"])
def test_a_contribution_runs_no_code_and_loosens_no_check(line):
    assert "Remove these" in records.commands("A.lean", "", f"theorem a : True := trivial\n{line}\n", strip_comments)
    # What the base already has is not the contribution's.
    assert not records.commands("A.lean", line + "\n", f"{line}\ntheorem a : True := trivial\n", strip_comments)


@pytest.mark.parametrize("line", [
    "/-- The axiom of choice in `Lean`, by #eval. -/", "lemma metaData_pos (init : PMF S) : #s = 3 := by simp",
    "set_option linter.unusedSectionVars false in", "set_option autoImplicit false", 'local notation "Σ" => cov',
    "#print axioms MathFinLib.x", "@[elab_as_elim, simp] theorem IOU_price : True := trivial"])
def test_ordinary_mathematics_is_not_refused(line):
    assert not records.commands("A.lean", "", line + "\n", strip_comments)


@pytest.mark.parametrize("proof, advice", [
    ("  have h : ∀ x : ℝ, 0 ≤ x ^ 2 := by\n    intro x\n    positivity\n", "bind the variables"),
    ("  have h := foo a\n    b\n  simpa only [c] using h\n", "fold the `have`"),
    ("  have h : p := by exact foo\n", "without `by exact`"),
    ("  refine foo fun x => x\n", "`↦`")])
def test_house_style_is_advice_on_new_lines_only(proof, advice):
    old = "theorem a : p := by\n"
    (hint,) = records.style(old, old + proof, strip_comments)
    assert hint.startswith("line 2: ") and advice in hint
    assert not records.style(old + proof, "\n" + old + proof, strip_comments)


@pytest.mark.parametrize("proof", [
    "  have h (x : ℝ) : 0 ≤ x ^ 2 := by positivity\n", "  have h := foo\n  have k := bar h\n  simpa using k.trans h\n",
    "  have h : ∀ x, p x := foo\n  intro y\n", "  -- fun x => x\n", "  match n with\n  | 0 => rfl\n",
    "  have h := foo\n  rw [h]\n  simpa using h\n"])
def test_house_style_leaves_good_proofs_alone(proof):
    assert not records.style("", "theorem a : p := by\n" + proof, strip_comments)


def test_a_lemma_borrowed_from_another_subject_is_pointed_out():
    path, doc = "MathFinLib/Models/Bachelier/Greeks.lean", "/-!\n# T\n\n## References\n\n## Tags\n-/\n"
    old = "public import MathFinLib.Models.Forwards.Black76\n" + doc
    new = "".join(f"public import MathFinLib.{m}\n" for m in (
        "Models.Jumps.VarianceSwap", "Models.Forwards.Basis", "Models.Bachelier.Bachelier",
        "Probability.Gaussian.NormalQuantile", "Pricing.EMM")) + old
    (hint,) = records.placement(path, old, new)
    assert "Models.Jumps.VarianceSwap" in hint and "move it" in hint
    assert not records.placement(path, new, new + "theorem a : p := q\n")
    # The library's roots serve every subject, so an import among them is not a borrowed lemma.
    roots = "public import MathFinLib.Probability.Laws.Gumbel\n" + doc
    assert not records.placement("MathFinLib/Probability/Brownian/Path.lean", doc, roots)


def test_an_edited_module_is_asked_for_the_sections_it_lacks():
    bare = "/-!\n# T\n\n## Tags\n-/\n"
    (hint,) = records.placement("MathFinLib/Risk/Expectile.lean", bare, bare + "theorem a : p := q\n")
    assert "no `## References`" in hint and "`## Tags`" not in hint
    assert not records.placement("MathFinLibTest/Readme.lean", bare, bare + "\n")
    assert not records.placement("MathFinLib/AxiomAudit.lean", bare, bare + "\n")


def test_the_records_check_separates_advice_from_refusals(tmp_path):
    base, work = tmp_path / "base", tmp_path / "work"
    for root in (base, work):
        (root / "MathFinLib").mkdir(parents=True)
        (root / "benchmarks").mkdir()
    (base / "tools/verify").mkdir(parents=True)
    (base / "tools/verify/mathfinlib_index.py").touch()
    (work / "MathFinLib/A.lean").write_text("theorem a : p := by exact q\n")
    refused, advice = lean.contents(base, work)
    assert not refused and advice == ["MathFinLib/A.lean line 1: write the proof term without `by exact`"]
    (work / "MathFinLib/A.lean").write_text("axiom a : False\n")
    refused, advice = lean.contents(base, work)
    assert len(refused) == 1 and not advice


def test_an_axiom_pin_may_not_be_loosened_or_lost():
    def pin(name, axioms="propext, Quot.sound"):
        return (f"/-- info: '{name}' depends on axioms:\n[{axioms}] -/\n#guard_msgs (whitespace := lax) in\n"
                f"#print axioms {name}\n\n")

    old = pin("A.a") + pin("A.b")
    assert records.loosened(old, old + pin("A.new"), strip_comments) == []
    assert records.loosened(old, pin("A.a", "propext") + pin("A.b"), strip_comments) == []
    assert records.loosened(old, pin("A.a", "propext, cheat") + pin("A.b"), strip_comments) == ["A.a"]
    assert records.loosened(old, "#print axioms A.a\n" + pin("A.b"), strip_comments) == ["A.a"]
    assert records.loosened(old, pin("A.b"), strip_comments) == ["A.a"]
    assert records.loosened(old, old + pin("A.new", "sorryAx"), strip_comments) == ["A.new"]
    # A pin inside a comment checks nothing.
    hidden = "/-\n" + pin("A.a") + "-/\n" + pin("A.b")
    assert records.loosened(old, hidden, strip_comments) == ["A.a"]
    given = dict(labels=[], axioms=[], entries=[])
    assert not records.preserved("MathFinLib/AxiomAudit.lean", old, hidden, given, strip_comments)
    assert records.preserved("MathFinLib/AxiomAudit.lean", old, pin("A.a") + "/- A note. -/\n" + pin("A.b"), given,
                             strip_comments)
    listed = "/-!\n* `A.Old`: a use.\n-/\n"
    assert not records.preserved("MathFinLibExamples.lean", listed, "/-!\n-/\n", given, strip_comments)
    assert records.loosened("#print axioms A.x\n", "#print axioms A.x\n" + old, strip_comments) == []


def test_the_verifier_refuses_code_in_sources_and_snippets(tmp_path):
    def git(*args):
        subprocess.run(["git", "-c", "user.name=T", "-c", "user.email=t@example.org", *args], cwd=tmp_path, check=True)

    path, bench = "MathFinLib/Risk/A.lean", "benchmarks/b.json"
    entry = dict(id="mf-x", code=dict(lean="example : True := trivial"))
    for name, text in ((path, "theorem a : True := trivial\n"), (bench, json.dumps([entry]))):
        (tmp_path / name).parent.mkdir(parents=True, exist_ok=True)
        (tmp_path / name).write_text(text)
    git("init", "-q")
    git("add", "-A")
    git("commit", "-qm", "base")
    given = dict(labels=[], axioms=[], entries=["mf-x"])
    integrate.protect_records(tmp_path, [path, bench], given)
    (tmp_path / path).write_text("theorem a : True := trivial\naxiom b : False\n")
    with pytest.raises(integrate.Rejected, match="line 2: axiom"):
        integrate.protect_records(tmp_path, [path], given)
    entry["code"]["lean"] += "\n#eval 1"
    (tmp_path / bench).write_text(json.dumps([entry]))
    with pytest.raises(integrate.Rejected, match="entry mf-x"):
        integrate.protect_records(tmp_path, [bench], given)


def test_only_the_named_compiled_files_reach_the_judge(tmp_path):
    trial, image, built = (tmp_path / n for n in ("trial", "image", "built"))
    for root, text in ((trial, "new"), (image, "old")):
        (root / "MathFinLib").mkdir(parents=True)
        (root / "MathFinLib/A.lean").write_text(text)
    (image / check.LIB / "MathFinLib").mkdir(parents=True)
    (image / check.LIB / "MathFinLib/A.olean.private").write_text("old")
    (built / "MathFinLib").mkdir(parents=True)
    (built / "MathFinLib/A.olean").write_text("compiled")
    (built / "MathFinLib/Other.olean").write_text("left behind")
    (built / "Draft0.olean").write_text("a proof")
    check.adopt(trial, image, built, ["MathFinLib.A"], ["Draft0"], tmp_path / "base")
    assert (image / "MathFinLib/A.lean").read_text() == "new"
    # A part the new build did not write may not survive from the old one, which is kept to compare.
    assert [p.name for p in (image / check.LIB / "MathFinLib").iterdir()] == ["A.olean"]
    assert (image / check.LIB / "Draft0.olean").read_text() == "a proof"
    assert (tmp_path / "base/MathFinLib/A.olean.private").read_text() == "old"
    (built / "MathFinLib/A.olean").unlink()
    (built / "MathFinLib/A.olean").symlink_to(trial / "MathFinLib/A.lean")
    with pytest.raises(ValueError, match="no compiled file"):
        check.adopt(trial, image, built, ["MathFinLib.A"], ["Draft0"], tmp_path / "base")


def test_what_a_model_wrote_never_elaborates_beside_the_verdicts(tmp_path, monkeypatch):
    """The second container gets the assigned use as text and everything else as compiled files."""
    seen = []

    class Lean:
        def __init__(self, image, out, lock):
            self.out = out

        def run(self, *args, **options):
            seen.append(("index", args[2] if len(args) > 2 else ""))
            return SimpleNamespace(returncode=0, stdout="")

        def compile(self, root, source, dest, *flags, timeout=300):
            seen.append(("compile", dest.stem))
            dest.write_text("x")
            return 0

        def audit(self, trial, modules, names, base=None):
            seen.append(("audit", *modules))
            return True

    monkeypatch.setattr(check, "Compiler", Lean)
    monkeypatch.setattr(check, "plan", lambda *a: {"MathFinLib.A": True})
    monkeypatch.setattr(check, "adopt", lambda *a: seen.append(("adopt", *a[3], *a[4])))
    monkeypatch.setattr(check.Path, "symlink_to", lambda *a: None)
    trial, image = tmp_path / "trial", tmp_path / "image"
    for root in (trial, image):
        (root / "MathFinLib").mkdir(parents=True)
        (root / "MathFinLib/A.lean").write_text("theorem a : True := trivial\n")
    (trial / "ratchet.json").write_text('{"baseline": {}}')
    (trial / "benchmarks").mkdir()
    (trial / "benchmarks/b.json").write_text(json.dumps(dict(theorems=[dict(id="mf-x", code=dict(lean="theorem x"))])))
    (image / check.LIB).mkdir(parents=True)
    use, draft = tmp_path / "Use0.lean", tmp_path / "Challenge0.lean"
    for path in (use, draft):
        path.write_text("import MathFinLib\n")

    def stage(name, **given):
        seen.clear()
        assert check.check(trial, image, ["MathFinLib.A"], ["MathFinLib.a"], tmp_path, stage=name, **given) == 0
        return list(seen)

    assert stage("compile", entries=["mf-x"], drafts=[draft]) == [
        ("compile", "A"), ("compile", "Draft0"), ("compile", "Draft1")]
    judged = stage("judge", entries=["mf-x"], drafts=[draft])
    assert not [s for s in judged if s[0] == "compile"]
    assert judged[:4] == [("adopt", "MathFinLib.A", "Draft0", "Draft1"), ("audit", "MathFinLib.A"),
                          ("audit", "Draft0"), ("audit", "Draft1")]
    assert stage("use", entries=[], consumer=[use]) == [("compile", "Client0"), ("audit", "Client0")]


def test_a_new_application_has_the_standard_sections(tmp_path):
    base, root = tmp_path / "base", tmp_path / "root"
    folder = "MathFinLibExamples/Applications"
    for tree in (base, root):
        (tree / folder).mkdir(parents=True)
        (tree / folder / "Old.lean").write_text("/-!\n# Old\n-/\n")
    whole = "/-!\n# New\n\n## Main results\n\n* `a`\n\n## References\n\n* b\n\n## Tags\n\nc\n-/\n"
    new = root / folder / "New.lean"
    new.write_text(whole)
    assert records.diagnostics(base, root) == []
    # A heading outside the module docstring does not count.
    new.write_text(whole.replace("## Tags\n\nc\n-/", "-/\n/-- \n## Tags\n-/"))
    [message] = records.diagnostics(base, root)
    assert "New.lean" in message and "`## Tags`" in message and "`## References`" not in message
    new.write_text("theorem a : True := trivial\n")
    assert "no `## Main results`, no `## References`, no `## Tags`" in records.diagnostics(base, root)[0]


def test_an_entry_that_leaves_the_map_is_named_with_its_cause():
    def graph(**uses):
        return SimpleNamespace(decls={n: SimpleNamespace(uses=u) for n, u in uses.items()})

    old = graph(node=["step"], step=["mono"], mono=[], other=["mono2"], mono2=[])
    new = graph(node=["dual"], dual=[], step=["mono"], mono=[], other=["mono2"], mono2=[])
    nodes = [dict(label="thm:node", name="node"), dict(label="thm:other", name="other"), dict(label="upstream")]
    placed = [[SimpleNamespace(entry=e, kind=k) for e, k in rows.items()] for rows in (
        {"mf-a": "feeds-node", "mf-b": "feeds-node", "mf-c": "off-map"},
        {"mf-a": "off-map", "mf-b": "feeds-node", "mf-c": "off-map"})]
    codes = {"mf-a": {"mono"}, "mf-b": {"mono2"}, "mf-c": set()}
    text = reach.dropped(placed, old, new, nodes, codes)
    assert "mf-a: thm:node no longer uses mono\n" in text and "mf-b" not in text and "mf-c" not in text
    assert reach.dropped([placed[0]] * 2, old, new, nodes, codes) == ""


def test_a_citation_of_something_new_is_left_to_the_compiled_index(tmp_path):
    source = "namespace MathFinLib\n" + "".join(
        f"theorem {n} : True := trivial\n" for n in ("price", "corollary", "old")) + "end MathFinLib\n"
    for path, text in {"MathFinLib/Kelly.lean": source, "Consumer.lean": "theorem u : True := MathFinLib.price\n",
                       "MathFinLibExamples.lean": "public import MathFinLibExamples.Applications.New\n",
                       "benchmarks/b.json": json.dumps([{"id": "mf-x", "code": {"lean": "example : True := MathFinLib.price"},
                                                         "metadata": {"formalization_status": "full"}}])}.items():
        (tmp_path / path).parent.mkdir(parents=True, exist_ok=True)
        (tmp_path / path).write_text(text)
    (tmp_path / USE).parent.mkdir(parents=True)
    task = dict(entries=["mf-x"], axioms=["MathFinLib.price"])

    def use(name):
        (tmp_path / USE).write_text(f"public import MathFinLib\ntheorem a : True := MathFinLib.{name}\n")
        return integrate.check_use(tmp_path, [USE], tmp_path / "Consumer.lean", task, {"MathFinLib.old"})

    assert use("corollary") == ({"MathFinLib.price"}, [{"MathFinLib.corollary"}, {"MathFinLib.price"}])
    with pytest.raises(integrate.Rejected, match="No assigned theorem"):
        use("old")


def test_an_edited_tag_is_exported_again():
    one, two = ('attribute [blueprint "thm:{}"\n  (statement := /-- {} -/)]\n  MathFinLib.x\n\n'.format(*x)
                for x in (("one", "from log x"), ("two", "same")))
    before, after = integrate.tags("import X\n" + one + two), integrate.tags(one.replace("log x", "entropy") + two)
    assert before.keys() == after.keys() == {"thm:one", "thm:two"}
    assert [k for k in after if before[k] != after[k]] == ["thm:one"]


def test_the_assignment_names_the_new_blueprint_nodes():
    old = {"thm:a", "thm:b"}
    integrate.check_labels(old, old | {"thm:new"}, {"thm:new"})
    integrate.check_labels(old, old, {"thm:a"})
    for now, label in ((old | {"thm:new", "thm:lemma"}, "thm:lemma"), ({"thm:a", "thm:new"}, "thm:b"), (old, "thm:new")):
        with pytest.raises(integrate.Rejected, match=f": {label}$"):
            integrate.check_labels(old, now, {"thm:new"})


def test_two_contributions_list_their_applications_together(repo, tmp_path):
    git, commit, base = repo
    members, patches = [], []
    for name in ("Mine", "Theirs"):
        text = BASE["MathFinLibExamples.lean"].replace(
            "public import MathFinLibExamples.Tour", f"public import MathFinLibExamples.Applications.{name}\n"
            "public import MathFinLibExamples.Tour").replace("* `Applications.Zero`",
                                                             f"* `Applications.{name}`: it.\n* `Applications.Zero`")
        git("checkout", "-qb", name, base)
        commit({f"MathFinLib/{name}.lean": "-- result\n", "MathFinLibExamples.lean": text,
                f"MathFinLibExamples/Applications/{name}.lean": "-- use\n"})
        patches.append(git("diff", "--binary", "--full-index", base, "HEAD").encode())
        members.append((tmp_path / name, dict(
            base=base, image="i", context="c", contributor="T", files=[f"MathFinLib/{name}.lean"], labels=[name],
            entries=[name], api=[], axioms=[name], research=dict(baseline="a", target="b"))))
    out = tmp_path / "out"
    out.mkdir()
    job, patch = joint.join_sources(members, patches, out)
    added = [line[1:] for line in patch.decode().splitlines() if line.startswith("+") and "Applications." in line]
    assert added == ["public import MathFinLibExamples.Applications.Mine",
                     "public import MathFinLibExamples.Applications.Theirs",
                     "* `Applications.Mine`: it.", "* `Applications.Theirs`: it."]
    assert "MathFinLibExamples/Applications/Mine.lean" in members[0][1]["files"]
    assert set(members[0][1]["files"]) | set(members[1][1]["files"]) == set(job["files"])


def test_a_later_reader_starts_from_the_open_fixes(tmp_path):
    for n in (1, 3):
        (tmp_path / f"round-{n}").mkdir()
    out = tmp_path / "round-3"
    assert review.earlier(out) == ""
    for lens, fixes in (("economics", []), ("reuse", ["Lift the lemma into Risk"]), ("register", ["Add a space"])):
        (tmp_path / "round-1" / f"{lens}.json").write_text(json.dumps(dict(decision="revise", fixes=fixes)))
    # Round 2 failed the verifier, so nobody read it.
    text = review.earlier(out)
    assert "Lift the lemma into Risk" in text and "Add a space" in text and "accepted the rest" in text


def test_scope_names_the_limits_and_what_belongs_to_others(tmp_path):
    def assign(name, *files, text=None):
        (tmp_path / name).mkdir()
        job = dict(files=[*files], labels=[], entries=[], api=["MathFinLib." + name], axioms=[])
        (tmp_path / name / "job.json").write_text(text or json.dumps(job))
        return job

    mine = assign("mine", "MathFinLib/Kelly.lean")
    assert "Taken by" not in queue.scope(tmp_path / "mine", mine)
    assign("other", "MathFinLib/Risk/Entropy.lean", "MathFinLib/Blueprint.lean", "docs/coverage.md")
    assign("broken", text="{")
    text = queue.scope(tmp_path / "mine", mine)
    assert text.endswith("Taken by other assignments: MathFinLib/Risk/Entropy.lean")
    assert f"up to {integrate.MODULES} other" in text and f"more than {integrate.ROWS} corpus" in text


def test_the_author_sees_how_much_an_edit_restales():
    # The checkout's own ledger is current, so an untouched tree owes nothing.
    assert lean.outdated(author.REPO) == 0
