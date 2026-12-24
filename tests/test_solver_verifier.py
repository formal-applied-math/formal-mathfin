"""The verifier refuses what no contribution may do, and nothing else. No Lean, Docker or network."""
from __future__ import annotations

import fcntl
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import threading
import time
from types import SimpleNamespace

import pytest

from tools.solver import check, records, slot, verifier, workspace
from tools.verify.mathfinlib_index import strip_comments

USE = "MathFinLibExamples/Applications/New.lean"
JOB = dict(labels=[], results=[], entries=[])


def fill(root, files):
    for path, text in files.items():
        (root / path).parent.mkdir(parents=True, exist_ok=True)
        (root / path).write_text(text)


def index(path, *rows):
    path.write_text(json.dumps({"decls": [
        dict(dict(kind="theorem", module="MathFinLib.A", type_hash=r["name"]), **r) for r in rows]}))
    return path


@pytest.mark.parametrize("path", [
    "tools/gate.py", "MathFinLib/Risk/../../tools/gate.py", "tests/test_values.py", "lakefile.lean", "lean-toolchain",
    "ratchet.json", ".github/workflows/build.yml", "/etc/hosts", "scripts/build.sh", "tools/verify/trunk.toml",
    "docs/blueprint.md", "docs/references.bib", "MathFinLibTools/Blueprint.lean", "MathFinLibFrontier/A.lean",
    "MathFinLib/AxiomAuditGen.lean", "verification_ledger.json", "CLAUDE.md"])
def test_no_contribution_reaches_a_gate_a_pin_or_a_generated_file(path):
    good = ["MathFinLib/Risk/A.lean", USE, "MathFinLibExamples.lean", "benchmarks/risk.json", "docs/coverage.md"]
    assert "MathFinLib.Risk.A" in verifier.scope(good)
    with pytest.raises(verifier.Rejected, match="No contribution changes"):
        verifier.scope([*good, path])


def test_a_contribution_has_a_theorem_and_a_use():
    with pytest.raises(verifier.Rejected, match="public use"):
        verifier.scope(["MathFinLib/Risk/A.lean"])
    with pytest.raises(verifier.Rejected, match="library theorem"):
        verifier.scope(["MathFinLib/Blueprint.lean", "MathFinLib.lean", USE])


def test_a_new_public_name_needs_a_user_and_old_statements_are_fixed(tmp_path):
    old = dict(name="MathFinLib.old")
    base = index(tmp_path / "base.json", old, dict(name="MathFinLib.hidden", private=True, type_hash="h"))
    target = dict(name="MathFinLib.new", uses=["MathFinLib.general"])
    general = dict(name="MathFinLib.general")

    def api(*rows, cited=frozenset()):
        verifier.check_api(base, index(tmp_path / "new.json", *rows), {"MathFinLib.new"}, set(cited))

    hidden = dict(name="MathFinLib.hidden", private=True, type_hash="h")
    api(old, hidden, target, general)
    api(old, hidden, target | dict(uses=[]))
    market = dict(name="MathFinLib.market", uses=["MathFinLib.new"])
    api(old, hidden, target | dict(uses=[]), market, cited={"MathFinLib.market"})
    # A private lemma made public for a second caller is an addition as well.
    shown = dict(name="MathFinLib.shown", type_hash="h")
    api(old, target | dict(uses=["MathFinLib.shown"]), shown)
    # The fields of a structure come with it. They need no users of their own.
    bundle = [dict(name="MathFinLib.B", kind="structure"), dict(name="MathFinLib.B.field")]
    api(old, hidden, target | dict(uses=["MathFinLib.B"]), *bundle)
    for rows, text in [
            ((old, hidden, target | dict(uses=[]), general), "Nothing uses"),
            ((old, hidden, target | dict(uses=[]), general | dict(uses=["MathFinLib.general"])), "Nothing uses"),
            ((old | dict(type_hash="weaker"), hidden, target | dict(uses=[])), "Changed existing"),
            ((hidden, target | dict(uses=[])), "Changed existing"),
            ((dict(name="MathFinLib.renamed", type_hash="MathFinLib.old"), hidden, target), "Changed existing")]:
        with pytest.raises(verifier.Rejected, match=text):
            api(*rows)


@pytest.mark.parametrize("listed,header,accepted", [
    (True, "public import MathFinLib\n", True),
    (True, "public import MathFinLib\npublic import MathFinLibExamples.Applications.Provenance\n", True),
    (True, "public import MathFinLib.Kelly\n", False), (False, "public import MathFinLib\n", False)])
def test_an_application_counts_once_its_aggregate_lists_it(tmp_path, listed, header, accepted):
    proof = "theorem answer : True := MathFinLib.price\n"
    entry = {"id": "mf-x", "code": {"lean": proof}, "metadata": {"formalization_status": "full"}}
    fill(tmp_path, {
            "MathFinLib/Kelly.lean": "namespace MathFinLib\ntheorem price : True := trivial\nend MathFinLib\n",
            USE: header + proof, "MathFinLibTest.lean": "",
            "MathFinLibExamples.lean": "public import MathFinLibExamples.Applications.New\n" if listed else "",
            "benchmarks/b.json": json.dumps({"theorems": [entry]})})
    task = dict(entries=["mf-x"], results=["MathFinLib.price"])
    if accepted:
        assert verifier.check_use(tmp_path, [USE], task, set()) == [{"MathFinLib.price"}] * 2
    else:
        with pytest.raises(verifier.Rejected, match="aggregate module"):
            verifier.check_use(tmp_path, [USE], task, set())


def test_a_use_may_go_through_a_new_corollary(tmp_path):
    base = index(tmp_path / "base.json", dict(name="MathFinLib.old", uses=["MathFinLib.target"]))
    new = index(tmp_path / "new.json", dict(name="MathFinLib.old", uses=["MathFinLib.target"]),
                dict(name="MathFinLib.target"), dict(name="MathFinLib.idle"),
                dict(name="MathFinLib.step", uses=["MathFinLib.target"]),
                dict(name="MathFinLib.corollary", uses=["MathFinLib.step", "Real.log"]))
    target, direct = {"MathFinLib.target"}, {"MathFinLib.target"}
    verifier.check_reach(base, new, target, [{"MathFinLib.corollary"}, direct])
    # An older theorem that now rests on the result says nothing about the result itself.
    for name in ("old", "idle", "gone"):
        with pytest.raises(verifier.Rejected, match="full corpus entry does not use MathFinLib.target"):
            verifier.check_reach(base, new, target, [direct, {f"MathFinLib.{name}"}])


def test_a_citation_of_something_new_is_left_to_the_compiled_index(tmp_path):
    source = "namespace MathFinLib\n" + "".join(
        f"theorem {n} : True := trivial\n" for n in ("price", "corollary", "old")) + "end MathFinLib\n"
    entry = dict(id="mf-x", code=dict(lean="example : True := MathFinLib.price"), metadata=dict(formalization_status="full"))
    fill(tmp_path, {"MathFinLibTest.lean": "", "MathFinLib/Kelly.lean": source, "benchmarks/b.json": json.dumps([entry]),
                    "MathFinLibExamples.lean": "public import MathFinLibExamples.Applications.New\n"})
    task = dict(entries=["mf-x"], results=["MathFinLib.price"])

    def use(name):
        fill(tmp_path, {USE: f"public import MathFinLib\ntheorem a : True := MathFinLib.{name}\n"})
        return verifier.check_use(tmp_path, [USE], task, {"MathFinLib.old"})

    assert use("corollary") == [{"MathFinLib.corollary"}, {"MathFinLib.price"}]
    with pytest.raises(verifier.Rejected, match="No public client"):
        use("old")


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
    assert not records.preserved("MathFinLib/AxiomAudit.lean", old, hidden, JOB, strip_comments)
    assert records.preserved("MathFinLib/AxiomAudit.lean", old, pin("A.a") + "/- A note. -/\n" + pin("A.b"), JOB,
                             strip_comments)
    listed = "/-!\n* `A.Old`: a use.\n-/\n"
    assert not records.preserved("MathFinLibExamples.lean", listed, "/-!\n-/\n", JOB, strip_comments)
    assert records.loosened("#print axioms A.x\n", "#print axioms A.x\n" + old, strip_comments) == []


def test_the_verifier_reads_the_base_from_its_own_history(tmp_path):
    def git(*args):
        subprocess.run(["git", "-c", "user.name=T", "-c", "user.email=t@example.org", *args], cwd=tmp_path, check=True)

    path, bench = "MathFinLib/Risk/A.lean", "benchmarks/b.json"
    credit = "/-\nCopyright (c) 2025 A. Silva. All rights reserved.\nAuthors: A. Silva, Raphael Coelho\n-/\n"
    rows = [dict(id=x, code=dict(lean="example : True := trivial")) for x in ("mf-old", "mf-x")]
    fill(tmp_path, {path: credit + "theorem a : True := trivial\n", bench: json.dumps(rows)})
    git("init", "-q")
    git("add", "-A")
    git("commit", "-qm", "base")
    given = JOB | dict(entries=["mf-x"])
    verifier.protect(tmp_path, [path, bench], given)
    (tmp_path / path).write_text(credit + "theorem a : True := trivial\naxiom b : False\n")
    with pytest.raises(verifier.Rejected, match="line 6: axiom"):
        verifier.protect(tmp_path, [path], given)
    rows[1]["code"]["lean"] += "\n#eval 1"
    (tmp_path / bench).write_text(json.dumps(rows))
    with pytest.raises(verifier.Rejected, match="entry mf-x"):
        verifier.protect(tmp_path, [bench], given)
    (tmp_path / bench).write_text(json.dumps(rows[1:]))
    with pytest.raises(verifier.Rejected, match="not yours are missing.*b.json"):
        verifier.protect(tmp_path, [bench], given)


def test_shared_files_keep_every_record_in_its_order():
    job = JOB | dict(labels=["thm:test"], results=["MathFinLib.test"], entries=["mf-test"])
    for name, form in (("MathFinLib/AxiomAudit.lean", "#print axioms MathFinLib.{}"),
                       ("MathFinLib/Blueprint.lean", 'attribute [blueprint "thm:{}"'),
                       ("MathFinLibTest.lean", "import MathFinLibTest.{}"),
                       ("MathFinLibExamples.lean", "* `Applications.{}`: a use"), ("docs/coverage.md", "### {}")):
        a, b, c = (form.format(key) + "\n" for key in ("old", "other", "test"))
        assert records.preserved(name, a + b, a + c + b, job)
        assert not records.preserved(name, a + b, c + b, job) and not records.preserved(name, a + b, b + a + c, job)


def test_an_entry_may_be_reworded_but_not_redirected():
    row = dict(id="old", domain="d", code=dict(lean="x"), description="not proved",
               metadata=dict(formalization_status="full"))
    job = JOB | dict(reworded=["old"])

    def kept(**changes):
        return records.preserved("benchmarks/x.json", json.dumps([row]), json.dumps([row | changes]), job)
    assert kept(description="proved in new")
    assert not kept(code=dict(lean="y")) and not kept(metadata=dict(formalization_status="library_wrapper"))
    assert not records.preserved("benchmarks/x.json", json.dumps([row]), "[]", job)
    assert not records.preserved("benchmarks/x.json", json.dumps([row]), "[{", job)


def test_credit_stays_with_whoever_has_it_and_a_new_file_names_the_maintainer():
    new = "/-\nCopyright (c) 2026 Raphael Coelho. All rights reserved.\nAuthors: Raphael Coelho\n-/\n"
    old = "/-\nCopyright (c) 2025 A. Silva. All rights reserved.\nAuthors: A. Silva, B. Lima\n-/\n"
    both = old.replace("B. Lima", "B. Lima, Raphael Coelho")
    imports = ("MathFinLib.lean", "import A\n", "import A\nimport B\n")  # it only imports, and names no author
    for change in (("A.lean", None, new), ("A.lean", old, both), ("A.lean", both, both), imports):
        assert not records.credit(*change)
    for before, after in ((None, old), (None, ""), (old, old), (old, both.replace("2025", "2026")),
                          (old, both.replace("A. Silva, ", "")), (old, both.replace("Lima", "Other")),
                          ("module\n", "module\n")):
        assert "A.lean" in records.credit("A.lean", before, after)


def test_every_file_the_formalization_generator_writes_counts_as_generated():
    """A corpus entry moves the counts in each registry entry's file too, and the agent may not write those."""
    from tools import formalization_yaml
    written = formalization_yaml.documents(formalization_yaml.ROOT)
    assert len(written) > 1 and all(map(records.derived, written))
    assert not records.derived("Palomar/FTAP/Solution.lean") and not records.derived("docs/coverage.md")


def test_only_warnings_on_changed_lines_count():
    changes = "+++ b/MathFinLib/A.lean\n@@ -3,0 +4,2 @@\n+x\n+y\n"
    verifier.check_warnings(changes, "/app/MathFinLib/A.lean:3:0: warning: old\nMathFinLib/B.lean:4:0: warning: other")
    with pytest.raises(verifier.Rejected, match="unused"):
        verifier.check_warnings(changes, "/app/MathFinLib/A.lean:5:2: warning: unused")


def test_each_blueprint_tag_is_read_with_its_text():
    one, two = ('attribute [blueprint "thm:{}"\n  (statement := /-- {} -/)]\n  MathFinLib.x\n\n'.format(*x)
                for x in (("one", "from log x"), ("two", "same")))
    before, after = verifier.tags("import X\n" + one + two), verifier.tags(one.replace("log x", "entropy") + two)
    assert before.keys() == after.keys() == {"thm:one", "thm:two"}
    assert [k for k in after if before[k] != after[k]] == ["thm:one"]


def test_the_map_loses_no_node_and_gains_only_the_issues_own():
    old = {"thm:a", "thm:b"}
    verifier.check_labels(old, old | {"thm:new"}, {"thm:new"})
    for now, label in ((old | {"thm:new", "thm:lemma"}, "thm:lemma"), ({"thm:a", "thm:new"}, "thm:b")):
        with pytest.raises(verifier.Rejected, match=f": {label}$"):
            verifier.check_labels(old, now, {"thm:new"})


def node(name, uses=(), label=None, **kw):
    return dict(name=name, label=label or "thm:" + name, uses=list(uses), leanOk=True) | kw


def test_a_blueprint_link_has_to_be_a_dependency_of_the_proof(tmp_path):
    idx = index(tmp_path / "index.json", dict(name="new", uses=["helper"]), dict(name="helper", uses=["old"], private=True),
                dict(name="old"), dict(name="topic"))
    rest = [node("old"), node("topic"), node("Upstream.IsBM", label="def:bm")]
    job = dict(labels=["thm:new"], results=["new"])
    # The index lists only the library's names, so it never shows a use of an upstream definition.
    verifier.check_nodes(rest, [node("new", ["thm:old", "def:bm"]), *rest], job, idx)
    for uses, text in ((["thm:topic"], "does not depend on topic"), (["thm:unknown"], "does not depend on None")):
        with pytest.raises(verifier.Rejected, match=text):
            verifier.check_nodes(rest, [node("new", uses), *rest], job, idx)
        verifier.check_nodes([node("new", uses)], [node("new", uses), *rest], job, idx)  # as on the base
    with pytest.raises(verifier.Rejected, match="another declaration"):
        verifier.check_nodes(rest, [node("old", label="thm:new"), *rest], job, idx)
    with pytest.raises(verifier.Rejected, match="rest on a `sorry`: thm:new"):
        verifier.check_nodes(rest, [node("new", leanOk=False), *rest], job, idx)


def test_an_export_keeps_the_place_and_the_text_of_an_unchanged_node():
    one, two = ('{"uses": [],\n  "text": "t",\n  "label": "thm:%s",\n  "file": "%sMathFinLib/A.lean"}' % x for x in (
        ("one", "/home/runner/work/mathfinlib/mathfinlib/"), ("two", "/home/runner/work/mathfinlib/mathfinlib/")))
    base = f"[{one},\n {two}]\n"
    here = [x.replace("/home/runner/work/mathfinlib/mathfinlib/", "/app/") for x in (two, one)]
    assert verifier.exported(f"[{here[0]},\n {here[1]}]", base) == base
    new = verifier.exported("[%s,\n %s,\n %s]" % (here[0].replace("two", "new"), here[0].replace('"t"', '"u"'), here[1]), base)
    assert [n["label"] for n in json.loads(new)] == ["thm:one", "thm:two", "thm:new"] and one in new and "/app/" not in new
    assert json.loads(new)[1]["text"] == "u"


def test_the_node_file_of_this_checkout_can_be_split_and_joined():
    raw = (workspace.REPO / verifier.bi.NODES_JSON).read_text()
    assert json.loads(verifier.exported(raw, raw)) == json.loads(raw)


def test_the_issue_check_counts_what_the_change_adds_and_not_what_the_base_already_had():
    """Issues move on after the base. On 2026-12-23 two changes were refused over nodes neither had touched."""
    last = "blueprint ↔ issues: 588 nodes (81 frontier), 395 issues/PRs naming nodes, {} problem(s)"
    before = "\n".join(["note (relabelled from main at merge): #1: x", "#910 names `thm:far`, which is not a node", last.format(1)])
    after = "\n".join(["#910 names `thm:far`, which is not a node", "#5 names `thm:typo`", last.format(2)])
    assert verifier.problems(after) - verifier.problems(before) == {"#5 names `thm:typo`"}
    for broken in ("", "Traceback (most recent call last):\nKeyError: 'state'"):
        with pytest.raises(RuntimeError, match="did not finish"):
            verifier.problems(broken)


def test_the_two_lines_of_a_pull_request_are_read_by_the_issue_check():
    text = verifier.links(7, dict(labels=["thm:a"], advances=["thm:a", "thm:b"]), True)
    assert verifier.bi.named_nodes(text) == ["thm:a"] and "closes #7" in text
    assert "part of #7" in verifier.links(7, dict(labels=[], advances=["thm:b"]), False)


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


def test_what_a_model_wrote_never_compiles_beside_the_verdicts(tmp_path):
    """The second container compiles one thing, the verifier's own client."""
    seen = []

    class Lean(check.Compiler):
        def __init__(self):
            self.out = tmp_path / "image" / check.LIB

        def run(self, *args, **options):
            seen.append("index")

        def compile(self, root, source, dest, *flags):
            seen.append(f"compile {dest.stem}")
            dest.write_text("x")
            return True

        def audit(self, trial, modules, names, base=None):
            seen.append(f"audit {' '.join(modules)}")
            return True

    trial, image = tmp_path / "trial", tmp_path / "image"
    for root in (trial, image):
        fill(root, {"MathFinLib/A.lean": "theorem a : True := trivial\n"})
    fill(trial, {"benchmarks/b.json": json.dumps(dict(theorems=[dict(id="mf-x", code=dict(lean="theorem x"))]))})
    (image / check.LIB).mkdir(parents=True)
    entries = dict(Entry0="mf-x")
    assert check.compile_stage(Lean(), trial, image, ["MathFinLib.A"], entries) and seen == ["compile A", "compile Entry0"]
    seen.clear()
    with pytest.MonkeyPatch.context() as patch:
        patch.setattr(check, "adopt", lambda *a: seen.append("adopt"))
        assert check.judge_stage(Lean(), trial, image, ["MathFinLib.A", "MathFinLibFrontier.B"], entries, ["MathFinLib.a"])
    assert seen == ["adopt", "audit MathFinLib.A", "audit Entry0", "index", "index"]
    seen.clear()
    assert check.use_stage(Lean(), trial, verifier.client(["MathFinLib.a"])) and seen == ["compile Client", "audit Client"]
    with pytest.raises(ValueError, match="public"):
        check.use_stage(Lean(), trial, "import MathFinLib\nimport MathFinLibFrontier\n")


def test_pins_and_transitive_rebuilds(tmp_path):
    base, trial = tmp_path / "image", tmp_path / "trial"
    (base / "MathFin").mkdir(parents=True)
    (base / check.LIB / "MathFin").mkdir(parents=True)
    for pin in ["lean-toolchain", "lake-manifest.json"]:
        (base / pin).write_text("fixed")
    for name, src in [("A", ""), ("B", "public import MathFin.A"),
                      ("C", "import MathFin.B\nimport MathFin.D"), ("D", "")]:
        (base / "MathFin" / f"{name}.lean").write_text(src)
        (base / check.LIB / "MathFin" / f"{name}.olean").touch()
    shutil.copytree(base, trial)
    (trial / "MathFin/A.lean").write_text("def n := 0")
    assert check.plan(trial, base, ["MathFin.C"]) == {
        "MathFin.A": True, "MathFin.B": True, "MathFin.D": False, "MathFin.C": True}
    (trial / "MathFin/B.lean").write_text("import MathFin.C")
    with pytest.raises(ValueError, match="cyclic"):
        check.plan(trial, base, ["MathFin.C"])
    (trial / "lean-toolchain").write_text("drift")
    with pytest.raises(ValueError, match="pin mismatch"):
        check.plan(trial, base, ["MathFin.C"])


def test_incomplete_or_dirty_axiom_probes_fail():
    clean = "'A' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n"
    assert check.axioms_clean(clean, ["A"])
    assert not check.axioms_clean(clean, ["A", "B"])
    assert not check.axioms_clean(clean.replace("propext", "sorryAx"), ["A"])
    assert not check.axioms_clean(clean.replace("propext", "myAxiom"), ["A"])


def test_a_patch_reproduces_every_changed_file(tmp_path):
    before = tmp_path / "before"
    before.mkdir()
    (before / "One.lean").write_text("def n := 2\n")
    (before / "Old.lean").write_text("def old := 1\n")
    src = tmp_path / "src"
    src.mkdir()
    (src / "One.lean").write_text("def n := 3\n")
    (src / "New.lean").write_text("def new := 1\n")
    names, patch = workspace.difference(before, src)
    assert names == ["New.lean", "Old.lean", "One.lean"]
    restored = tmp_path / "restore"
    shutil.copytree(before, restored)
    workspace.apply_patch(restored, patch)
    assert workspace.files(restored) == workspace.files(src)
    (src / "link").symlink_to(before)
    with pytest.raises(ValueError, match="Unsafe"):
        workspace.difference(before, src)


@pytest.fixture
def desk(tmp_path):
    """The agent's workspace, with the base's own tools beside it."""
    base, src = tmp_path / "tools/original", tmp_path / "src"
    fill(base, {"tools/verify/mathfinlib_index.py": "def strip_comments(text, keep_columns=False):\n    return text\n",
                "tools/verify/ledger.py": "InputHasher = load_ledger = lambda: None\nclassify = lambda *a: ([], [1], [2])\n",
                "gate.py": "from pathlib import Path\ndef claim(): return Path('docs/claim.md').read_text()\n",
                "docs/coverage.md": "## History\n## Older\n"})
    for path, names in records.TESTS.items():
        fill(base, {f"tests/{path}": "from gate import claim\n" + "".join(
            f"def {n}():\n    assert claim() == 'ok', '{n} says no'\n" for n in names)})
    fill(base, {"docs/claim.md": "ok", "docs/subjects.toml": "", "benchmarks/x.json": "[]"})
    shutil.copytree(base, src)
    shutil.copyfile(records.__file__, tmp_path / "tools/records.py")

    def ask():
        return subprocess.run([sys.executable, "-I", "-B", tmp_path / "tools/records.py"], cwd=src, text=True, capture_output=True)
    return src, ask


def test_the_agents_own_check_runs_the_bases_tests_and_none_of_the_change(desk):
    src, ask = desk
    fill(src, {"docs/coverage.md": "## History\n## New\n## Older\n"})
    done = ask()
    assert (done.returncode, done.stderr) == (0, "") and "2 corpus entries need a new check" in done.stdout
    hostile = "raise RuntimeError('the change ran')\n"
    fill(src, {"docs/claim.md": "broken", "docs/coverage.md": "## History\n", "MathFinLib/A.lean": "axiom a : False\n",
               "gate.py": hostile, "tools/verify/ledger.py": hostile, "tests/test_values.py": hostile})
    done = ask()
    assert done.returncode == 1 and not done.stderr
    for problem in ("test_benchmark_citations_resolve says no", "test_source_metrics_do_not_rise says no", "Restore from",
                    "Remove these from MathFinLib/A.lean", "gate.py, tests/test_values.py, tools/verify/ledger.py"):
        assert problem in done.stdout


def test_the_agents_own_check_finds_what_cost_1002_three_long_checks(desk):
    """On 2026-12-24 a closed file, a missing author and long lines were each found by the verifier alone."""
    src, ask = desk
    base = src.parent / "tools/original"
    theirs = "/-\nCopyright (c) 2025 A. Silva. All rights reserved.\nAuthors: A. Silva\n-/\n"
    mine = theirs.replace("A. Silva\n", "A. Silva, Raphael Coelho\n")
    fill(base, {"MathFinLib/A.lean": theirs + "x" * 120 + "\n"})
    fill(src, {"MathFinLib/A.lean": theirs + "x" * 120 + "\n" + "y" * 101 + "\n", "docs/subjects.toml": "new\n",
               "REPORT.md": "ready\n", "scratch/t.lean": "axiom\n", "verification_ledger.json": "{}"})
    done = ask()
    assert done.returncode == 1 and not done.stderr
    for problem in ("docs/subjects.toml", "Authors: A. Silva, Raphael Coelho", "A.lean has lines of more than 100 characters: 6\n"):
        assert problem in done.stdout
    assert "REPORT.md" not in done.stdout and "scratch" not in done.stdout and "ledger.json" not in done.stdout
    fill(src, {"MathFinLib/A.lean": mine + "x" * 120 + "\n-- https://example.org/" + "y" * 100 + "\n", "docs/subjects.toml": ""})
    assert ask().returncode == 0


def test_the_agents_own_check_separates_advice_from_refusals(desk):
    src, ask = desk
    credit = "/-\nCopyright (c) 2026 Raphael Coelho. All rights reserved.\nAuthors: Raphael Coelho\n-/\n"
    fill(src, {"MathFinLib/A.lean": credit + "theorem a : p := by exact q\n"})
    done = ask()
    assert done.returncode == 0 and "MathFinLib/A.lean line 5: write the proof term without `by exact`" in done.stdout
    fill(src, {"MathFinLib/A.lean": "theorem a : p := q\n", "benchmarks/x.json": "[{"})
    done = ask()
    assert done.returncode == 1 and "does not load" in done.stderr and "Traceback" not in done.stderr


def test_the_verifier_writes_the_counts_of_the_readme(tmp_path):
    """#1002 was refused on 2026-12-24 for three proved results that the README did not count."""
    readme = Path("README.md").read_text()
    shutil.copytree("benchmarks", tmp_path / "benchmarks")
    for text in (readme, re.sub(r"(records |these, |full, |and )\d+(?= )", r"\g<1>7", readme)):
        fill(tmp_path, {"README.md": text})
        verifier.recount(tmp_path)
        assert (tmp_path / "README.md").read_text() == readme
    fill(tmp_path, {"README.md": "The corpus records many results.\n"})
    with pytest.raises(RuntimeError, match="Verifier unavailable"):
        verifier.recount(tmp_path)


def test_one_build_answers_with_every_refusal():
    found = []
    for reason in ("idle", "unused", ""):
        with verifier.noted(found):
            if reason:
                raise verifier.Rejected(reason)
    assert found == ["idle", "unused"]
    with pytest.raises(RuntimeError), verifier.noted(found):  # a broken verifier is no finding
        raise RuntimeError("Verifier unavailable")


def test_a_new_name_without_a_user_is_pointed_out_before_the_build():
    old = {"MathFinLib/A.lean": "theorem old_idle : p := q\n"}
    new = {"MathFinLib/A.lean": "theorem old_idle : p := q\n/-- See `idle`. -/\ntheorem X.idle : p := q\nlemma step : p := q\n"
                                "@[simp] theorem X.main : p := step\ntheorem tagged (x : ℝ) : p := q\nprivate theorem mine : p := q\n",
           "MathFinLib/Blueprint.lean": 'attribute [blueprint "thm:t" (title := "T")]\n  MathFinLib.tagged\n',
           "MathFinLib/AxiomAudit.lean": "#print axioms MathFinLib.X.idle\n",
           "MathFinLibExamples/Applications/New.lean": "theorem answer : p := MathFinLib.X.main\n"}
    (hint,) = records.unused(old, new, strip_comments)
    assert hint.startswith("MathFinLib/A.lean: nothing seems to use X.idle.")


def test_the_agent_sees_how_much_an_edit_restales():
    from tools.verify import ledger
    before = ledger.REPO, ledger.BENCH_DIR, ledger.LEDGER_PATH
    _, stale, missing = ledger.classify(ledger.InputHasher(), ledger.load_ledger())
    try:
        assert records.outdated(workspace.REPO) == len(stale) + len(missing)
    finally:
        ledger.REPO, ledger.BENCH_DIR, ledger.LEDGER_PATH = before


def test_a_new_application_has_the_standard_sections(tmp_path):
    base, root = tmp_path / "base", tmp_path / "root"
    folder = "MathFinLibExamples/Applications"
    for tree in (base, root):
        (tree / folder).mkdir(parents=True)
        (tree / folder / "Old.lean").write_text("/-!\n# Old\n-/\n")
    whole = "/-!\n# New\n\n## Main results\n\n* `a`\n\n## References\n\n* b\n\n## Tags\n\nc\n-/\n"
    new = root / folder / "New.lean"
    new.write_text(whole)
    assert records.shared(base, root) == []
    # A heading outside the module docstring does not count.
    new.write_text(whole.replace("## Tags\n\nc\n-/", "-/\n/-- \n## Tags\n-/"))
    [message] = records.shared(base, root)
    assert "New.lean" in message and "`## Tags`" in message and "`## References`" not in message
    new.write_text("theorem a : True := trivial\n")
    assert "no `## Main results`, no `## References`, no `## Tags`" in records.shared(base, root)[0]


def test_a_dead_lean_process_does_not_occupy_the_slot(tmp_path):
    lean = tmp_path / "lean"
    lean.write_text('#!/bin/sh\n[ "$1" = stay ] && read -r _\nexit 0\n')
    lean.chmod(0o755)
    with (subprocess.Popen([lean, "stay"], stdin=subprocess.PIPE) as running,
          subprocess.Popen([lean]) as dead):
        # Nothing has collected the second child yet, so it stays listed as a zombie.
        for _ in range(100):
            if Path(f"/proc/{dead.pid}/stat").read_text().rpartition(")")[2].split()[0] == "Z":
                break
            time.sleep(0.05)
        listed = slot.running()
        running.stdin.close()
    assert running.pid in listed and dead.pid not in listed


def test_the_verifier_releases_the_slot_between_lean_processes(tmp_path):
    lock = tmp_path / "slot"
    lock.touch()
    for _ in range(2):
        with check.one_lean(lock), lock.open() as other, pytest.raises(BlockingIOError):
            fcntl.flock(other, fcntl.LOCK_EX | fcntl.LOCK_NB)
        with lock.open() as other:
            fcntl.flock(other, fcntl.LOCK_EX | fcntl.LOCK_NB)


def test_the_slot_waits_for_its_turn_and_for_a_process_without_the_lock(monkeypatch):
    lock, there = slot.lock_file(), iter([[1], [1], [], []])
    monkeypatch.setattr(slot, "running", lambda: next(there))
    monkeypatch.setattr(slot, "SETTLE", 0)
    paused = []
    monkeypatch.setattr(slot.time, "sleep", paused.append)
    with lock.open("a") as other:
        fcntl.flock(other, fcntl.LOCK_EX)
        timer = threading.Timer(0.2, fcntl.flock, args=(other, fcntl.LOCK_UN))
        timer.start()
        with slot.lean_slot(), lock.open("a") as late, pytest.raises(BlockingIOError):
            fcntl.flock(late, fcntl.LOCK_EX | fcntl.LOCK_NB)
        timer.join()
    assert paused == [slot.PAUSE] * 2
