"""`scripts/catedra-deliver.sh`, run as the runner runs it, against a local `origin` and a
stand-in `gh` that records its calls. The foundry's longest outage was a crash in shell that no
test executed (its 2026-09-27 postmortem); this runs the runner's shell on every build."""
from __future__ import annotations

import json
import os
import shutil
import subprocess
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
RUN = "https://github.com/formal-applied-math/mathfinlib/actions/runs/77"
GH = """#!/usr/bin/env bash
if [ "$1 $2" = "issue list" ]; then
  printf '[{"number":101,"labels":["chair:%s"],"title":"work","body":"Blueprint: thm:goal"}]\\n' "$CHAIR"
  exit 0
elif [ "$1 $2" = "api graphql" ]; then
  echo "${OPEN_PULLS:-}"
  exit 0
elif [ "$1" = api ]; then
  echo "${LATEST_MAIN:-base}"
  exit 0
fi
echo "$*" >> "$GH_LOG"
case "$1 $2" in
  "pr create") echo "https://github.com/formal-applied-math/mathfinlib/pull/9" ;;
  "issue comment") echo "https://github.com/formal-applied-math/mathfinlib/issues/$3#issuecomment-1" ;;
esac
"""

pytestmark = pytest.mark.skipif(not (shutil.which("jq") and shutil.which("git")),
                                reason="needs jq and git")


def git(cwd: Path, *args: str) -> str:
    return subprocess.run(["git", *args], cwd=cwd, check=True, capture_output=True,
                          text=True).stdout


@pytest.fixture
def tree(tmp_path):
    """A repository holding what the script runs (the catedra tools, the catalogue, the log)
    and a bare `origin` with its main."""
    repo, origin, bin_ = tmp_path / "repo", tmp_path / "origin.git", tmp_path / "bin"
    shutil.copytree(ROOT / "tools", repo / "tools",
                    ignore=shutil.ignore_patterns("__pycache__"))
    shutil.copytree(ROOT / "docs/research-problems", repo / "docs/research-problems")
    (repo / "docs/blueprint_nodes.json").write_text("[]")
    (repo / "ratchet.json").write_text(json.dumps(
        {"baseline": {"chain_beyond_r3_indexed_permille": 264}}))
    shutil.copy(ROOT / "scripts/catedra-deliver.sh", repo / "deliver.sh")
    (repo / "scripts").mkdir()
    shutil.copy(ROOT / "scripts/catedra-verify.sh", repo / "scripts")
    for file in ("docs/blueprint.md", "verification_ledger.json", "formalization.yaml",
                 "MathFinLib/AxiomAuditGen.lean", "Palomar/FTAP/formalization.yaml"):
        (repo / file).parent.mkdir(exist_ok=True, parents=True)
        (repo / file).touch()
    shutil.copy(ROOT / ".gitignore", repo / ".gitignore")
    (repo / "notes.md").write_text("main\n")
    git(tmp_path, "init", "-q", "--bare", "-b", "main", str(origin))
    git(tmp_path, "init", "-q", "-b", "main", str(repo))
    for k, v in (("user.name", "t"), ("user.email", "t@t"), ("commit.gpgsign", "false")):
        git(repo, "config", k, v)
    git(repo, "add", "-A")
    git(repo, "commit", "-q", "-m", "main")
    git(repo, "remote", "add", "origin", str(origin))
    git(repo, "push", "-q", "origin", "main")
    bin_.mkdir()
    (bin_ / "gh").write_text(GH)
    (bin_ / "gh").chmod(0o755)
    (bin_ / "lake").write_text('#!/bin/sh\necho "$*" >> "$LAKE_LOG"\n'
                              'if [ "$1" = env ]; then cat > /dev/null; fi\n'
                              'exit "${LAKE_RC:-0}"\n')
    (bin_ / "lake").chmod(0o755)
    # Exercise the real gate order. Only the expensive verifiers and the network are
    # simulated. Running pytest recursively here would run this test again.
    (bin_ / "python3").write_text("""#!/usr/bin/env bash
case "$*" in
  *tools.verify.catedra*|*tools.verify.draft_gates*|*tools/replay/records.py*) exec "$REAL_PYTHON" "$@" ;;
esac
echo "$*" >> "$T/gates"
if [[ "$*" == *proof_obligation* ]]; then echo 'Blueprint: thm:goal' > "$T/links.md"; fi
if [[ -n "$REJECT" && "$*" == *"$REJECT"* ]]; then exit 41; fi
""")
    (bin_ / "python3").chmod(0o755)
    shutil.copytree(repo, tmp_path / "t/chair-base", ignore=shutil.ignore_patterns(".git"))
    base = tmp_path / "t/chair-base"
    (base / "MathFinLibFrontier").mkdir()
    (base / "MathFinLibFrontier/Goal.lean").write_text(
        "theorem MathFinLibFrontier.goal : True := by sorry\n")
    (base / "docs/blueprint_frontier.toml").write_text(
        '[[node]]\nlabel="thm:goal"\ntitle="Goal"\nlean="MathFinLibFrontier.goal"\n')
    return tmp_path


def deliver(tmp: Path, result: dict | None, report: dict | None = None, *, edit: bool = False,
            chair="formalizer"):
    repo, t = tmp / "repo", tmp / "t"
    (t / "result.json").write_text(json.dumps(result) if result is not None else "")
    if report is not None:
        (repo / "catedra-report.json").write_text(json.dumps(report))
    if edit:
        (repo / "docs/notes.md").write_text("the chair's edit\n")
    env = {**os.environ, "PATH": f"{tmp / 'bin'}:{os.environ['PATH']}", "GH_LOG": str(tmp / "gh.log"),
           "CHAIR": chair, "TARGET": "#101", "ISSUE": "101", "REAL_PYTHON": shutil.which("python3"),
           "GITHUB_EVENT_NAME": "schedule", "GITHUB_REPOSITORY": "owner/repo", "GITHUB_SHA": "base",
           "MODEL": "claude-sonnet-5-5", "RUN_URL": RUN, "T": str(t),
           "LAKE_LOG": str(tmp / "lake.log")}
    checked = subprocess.run(["bash", "deliver.sh", "--check"], cwd=repo, env=env,
                             capture_output=True, text=True)
    if checked.returncode:
        return checked
    return subprocess.run(["bash", "deliver.sh"], cwd=repo, env=env, capture_output=True,
                          text=True)


def gh_calls(tmp: Path) -> list[str]:
    log = tmp / "gh.log"
    return log.read_text().splitlines() if log.exists() else []


def row_on(tmp: Path, branch: str) -> list[dict]:
    text = git(tmp / "origin.git", "show", f"{branch}:docs/research-problems/attempts.jsonl")
    main = git(tmp / "origin.git", "show", "main:docs/research-problems/attempts.jsonl")
    return [json.loads(line) for line in text.splitlines() if line not in main.splitlines()]


DONE = {"subtype": "success", "is_error": False, "usage": {"input_tokens": 5}}


def test_a_reported_run_with_edits_is_a_pull_request(tree):
    (tree / "repo/MathFinLibFrontier").mkdir()
    (tree / "repo/MathFinLibFrontier/Test.lean").write_text("theorem test : True := by sorry\n")
    # Only the gate CLI is simulated. Its actual Lean probes have a separate selftest.
    (tree / "t/chair-base/tools/verify/draft_gates.py").write_text("raise SystemExit(0)")
    p = deliver(tree, DONE, {"outcome": "statement", "note": "stated it"}, edit=True)
    assert p.returncode == 0, p.stderr
    branch = "catedra/formalizer-101-77"
    assert git(tree / "origin.git", "show", f"{branch}:docs/notes.md") == "the chair's edit\n"
    assert (tree / "lake.log").read_text() == "build\n"
    [row] = row_on(tree, branch)
    assert row["outcome"] == "statement" and row["link"].endswith("/pull/9")
    assert row["tokens"] == 5
    calls = gh_calls(tree)
    assert calls[0].startswith("pr create --head " + branch) and calls[1].startswith(
        "issue comment 101")


def test_a_reported_run_without_edits_goes_on_the_log_branch(tree):
    p = deliver(tree, DONE, {"outcome": "verdict", "note": "no statement needed"})
    assert p.returncode == 0, p.stderr
    [row] = row_on(tree, "catedra/log")
    assert row["outcome"] == "verdict" and "issuecomment" in row["link"]
    calls = gh_calls(tree)
    assert calls[0].startswith("issue comment 101") and any(
        c.startswith('pr create --head catedra/log') for c in calls)


def test_a_run_out_of_turns_is_logged_and_its_edits_dropped(tree):
    assert deliver(tree, DONE, {"outcome": "verdict", "note": "first"}).returncode == 0
    p = deliver(tree, {"subtype": "error_max_turns", "is_error": True, "num_turns": 300},
                edit=True)
    assert p.returncode == 0, p.stderr
    rows = row_on(tree, "catedra/log")                      # the earlier row is carried over
    assert [r["outcome"] for r in rows] == ["verdict", "nothing"] and rows[1]["link"] == RUN
    assert git(tree / "origin.git", "show", "catedra/log:notes.md") == "main\n"
    assert sum(c.startswith("issue comment") for c in gh_calls(tree)) == 1


def test_partial_keeps_a_note_but_never_publishes_the_source(tree):
    p = deliver(tree, DONE, {"outcome": "partial", "note": "missing bridge"}, edit=True)
    assert p.returncode == 0, p.stderr
    [row] = row_on(tree, "catedra/log")
    assert row["outcome"] == "partial" and row["note"] == "missing bridge"
    assert "docs/notes.md" not in git(tree / "origin.git", "ls-tree", "-r", "catedra/log")
    assert not any("pr create --head catedra/formalizer" in c for c in gh_calls(tree))
    assert any("issue comment 101" in c for c in gh_calls(tree))


@pytest.mark.parametrize("failure", ["no-proof", "no-statement", "build", "overlap", "scope", "stale"])
def test_unchecked_edits_are_not_delivered(tree, monkeypatch, failure):
    repo = tree / "repo"
    if failure == "build":
        monkeypatch.setenv("LAKE_RC", "1")
    elif failure == "stale":
        monkeypatch.setenv("LATEST_MAIN", "advanced")
    elif failure == "overlap":
        monkeypatch.setenv("OPEN_PULLS", json.dumps({
            "title": "work", "body": "Fixes #101", "headRefName": "some-branch",
            "closingIssuesReferences": {"pageInfo": {"hasNextPage": False}, "nodes": []}}))
    elif failure == "scope":
        (repo / "tools/new.py").write_text("unexpected")
    if failure != "no-proof":
        (repo / "MathFinLib/Test.lean").write_text("theorem test : True := by trivial\n")
    (repo / "MathFinLibTest").mkdir()
    (repo / "MathFinLibTest/Test.lean").write_text("import MathFinLib\n")
    outcome = "statement" if failure == "no-statement" else "proof"
    p = deliver(tree, DONE, {"outcome": outcome, "note": "claimed done"}, edit=True, chair="prover")
    assert p.returncode != 0 and gh_calls(tree) == []


@pytest.mark.parametrize("reject", ["proof_obligation", "ratchet", "decl_index", "check-frontier",
                                    "ledger verify",
                                    "-m pytest", "ledger status", "formalization_yaml --check",
                                    "blueprint_issues", ""])
def test_every_proof_gate_precedes_publication(tree, monkeypatch, reject):
    repo = tree / "repo"
    (repo / "MathFinLib/Test.lean").write_text("theorem test : True := by trivial\n")
    (repo / "MathFinLibTest").mkdir()
    (repo / "MathFinLibTest/Use.lean").write_text("import MathFinLib\n")
    monkeypatch.setenv("REJECT", reject)
    p = deliver(tree, DONE, {"outcome": "proof", "note": "claimed done"}, chair="prover")
    if reject:
        assert p.returncode == 41, p.stderr
        assert gh_calls(tree) == []
        assert not (tree / "t/checked-tree").exists()
    else:
        assert p.returncode == 0, p.stderr
        assert gh_calls(tree)[0].startswith("pr create --head catedra/prover")
        assert "--draft" in gh_calls(tree)[0]
        assert "Blueprint: thm:goal" in (tree / "t/pr.md").read_text()
        assert "kernel-replay.sh" in (tree / "lake.log").read_text()
        checks = (tree / "t/gates").read_text()
        assert checks.index("proof_obligation") < checks.index("ledger verify") < checks.index("-m pytest")


def test_delivery_refuses_a_truncated_shared_file_before_building(tree):
    repo = tree / "repo"
    (tree / "t/chair-base/MathFinLib/AxiomAudit.lean").write_text(
        "#print axioms MathFinLib.old\n#print axioms MathFinLib.keep\n")
    (repo / "MathFinLib/AxiomAudit.lean").write_text("#print axioms MathFinLib.keep\n")
    (repo / "MathFinLibTest").mkdir()
    (repo / "MathFinLibTest/Use.lean").write_text("import MathFinLib\n")
    p = deliver(tree, DONE, {"outcome": "proof", "note": "claimed done"}, chair="prover")
    assert p.returncode != 0 and "records are missing" in p.stderr
    assert not gh_calls(tree) and not (tree / "lake.log").exists()
    assert not (tree / "t/checked-tree").exists()


@pytest.mark.parametrize("outcome", ["verdict", "statement", "counterexample", "proof"])
def test_reporting_something_else_cannot_smuggle_a_helper_into_the_library(tree, outcome):
    (tree / "repo/MathFinLib/Test.lean").write_text("theorem test : True := by trivial\n")
    p = deliver(tree, DONE, {"outcome": outcome, "note": "claimed done"})
    assert p.returncode != 0 and not gh_calls(tree)
    assert not (tree / "lake.log").exists()


@pytest.mark.parametrize("result,report", [(None, None),
                                           (None, {"outcome": "statement", "note": "x"}),
                                           ({"subtype": "success", "is_error": True},
                                            {"outcome": "statement", "note": "x"}),
                                           ({"subtype": "success", "is_error": False}, None),
                                           (DONE, {"outcome": "solved", "note": "x"})])
def test_a_broken_run_delivers_nothing_and_fails(tree, result, report):
    p = deliver(tree, result, report, edit=True)
    assert p.returncode != 0 and "not delivered" in p.stdout + p.stderr
    assert gh_calls(tree) == []
    assert git(tree / "origin.git", "for-each-ref", "--format=%(refname:short)",
               "refs/heads").split() == ["main"]


@pytest.mark.parametrize("rc", [1, 2])
def test_rejected_or_indeterminate_gate_blocks_publication(tree, rc):
    (tree / "repo/MathFinLibFrontier").mkdir()
    (tree / "repo/MathFinLibFrontier/Call.lean").write_text("theorem test : True := by sorry\n")
    (tree / "t/chair-base/tools/verify/draft_gates.py").write_text(f"raise SystemExit({rc})")
    p = deliver(tree, DONE, {"outcome": "statement", "note": "ready"})
    assert p.returncode == rc and gh_calls(tree) == []
    assert not (tree / "lake.log").exists()


@pytest.mark.parametrize("file,command", [
    ("MathFinLib/Risk/Case.lean", "build MathFinLib.Risk.Case"),
    ("./MathFinLibFrontier/Case.lean", "build MathFinLibFrontier.Case"),
    ("Scratch.lean", "env lean "),
])
def test_headless_lean_check_builds_only_named_project_modules(tree, file, command):
    repo = tree / "repo"
    (repo / file).parent.mkdir(parents=True, exist_ok=True)
    (repo / file).write_text("import Mathlib\n")
    log = tree / "lake.log"
    env = {**os.environ, "PATH": f"{tree / 'bin'}:{os.environ['PATH']}",
           "MATHFINLIB_LEAN_DIRECT": "1", "GITHUB_ACTIONS": "true", "LAKE_LOG": str(log),
           "LEAN_CHECK_LOCK": str(tree / "lock")}
    subprocess.run(["bash", ROOT / "scripts/lean-check-shared.sh", file],
                   cwd=repo, env=env, check=True)
    assert log.read_text().startswith(command)
