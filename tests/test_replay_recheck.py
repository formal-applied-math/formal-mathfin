"""Main moves while a private run works. A recheck keeps both insertions and stops on real overlap."""
from __future__ import annotations

import subprocess

import pytest

from tools.replay import author, integrate, recheck

AUDIT = "/-- info: '{0}' depends on axioms: [propext] -/\n#guard_msgs in\n#print axioms {0}\n"
FILES = {
    "MathFinLib/AxiomAudit.lean": "\n".join(AUDIT.format(n) for n in ("A.old", "A.last")),
    "MathFinLibTest.lean": "module\n\npublic import MathFinLibTest.B\npublic import MathFinLibTest.Z\n",
    "MathFinLib/Proof.lean": "theorem one : True := trivial\n",
    "docs/coverage.md": "# Coverage\n\n## Hedge\n\nOne result.\n",
}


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
    base = commit(FILES)
    monkeypatch.setattr(author, "REPO", root)
    out = tmp_path / "out"
    out.mkdir()

    def move(contribution: dict[str, str], main: dict[str, str]) -> bytes:
        # Every contribution carries a library source and a public test of its own.
        contribution = {"MathFinLib/New.lean": "-- result\n", "MathFinLibTest/C.lean": "-- use\n",
                        **contribution}
        git("checkout", "-qb", "work")
        commit(contribution)
        patch = git("diff", "--binary", "--full-index", base, "HEAD").encode()
        git("checkout", "-q", "main")
        job = dict(base=commit(main), files=sorted({*contribution}), labels=["thm:new"],
                   axioms=["A.new"], entries=["mf-x"])
        return recheck.transplant(job, patch, out)

    return move


def insert(path: str, before: str, text: str) -> dict[str, str]:
    assert FILES[path].count(before) == 1
    return {path: FILES[path].replace(before, text + before)}


def audits(*names: str) -> dict[str, str]:
    return {"MathFinLib/AxiomAudit.lean": "\n".join(AUDIT.format(n) for n in ("A.old", *names, "A.last"))}


def test_records_inserted_at_one_place_are_both_kept(repo, capsys):
    test = "MathFinLibTest.lean"
    patch = repo({**audits("A.new"), "MathFinLib/Proof.lean": FILES["MathFinLib/Proof.lean"] + "-- new\n",
                  **insert(test, "public import MathFinLibTest.Z", "public import MathFinLibTest.C\n")},
                 {**audits("A.main"),
                  **insert(test, "public import MathFinLibTest.Z", "public import MathFinLibTest.D\n")}).decode()
    added = [line[1:] for line in patch.splitlines() if line.startswith("+") and not line.startswith("+++")]
    removed = [line for line in patch.splitlines() if line.startswith("-") and not line.startswith("---")]
    # Against the new main the contribution is still only its own insertions.
    assert not removed and "#print axioms A.new" in added and "#print axioms A.main" not in added
    assert "public import MathFinLibTest.C" in added and "public import MathFinLibTest.D" not in added
    imports = [line[1:] for line in patch.splitlines() if "import MathFinLibTest." in line]
    assert imports == sorted(imports)
    assert capsys.readouterr().out.count("Kept both insertions") == 2


def test_two_versions_of_one_line_need_a_person(repo):
    path = "docs/coverage.md"
    with pytest.raises(integrate.ScopeError, match="same lines of docs/coverage.md"):
        repo({path: FILES[path].replace("One result.", "One result and mine.")},
             {path: FILES[path].replace("One result.", "One result, reworded.")})


def test_a_proof_changed_on_both_sides_is_never_merged(repo):
    path = "MathFinLib/Proof.lean"
    with pytest.raises(integrate.ScopeError, match="same lines of MathFinLib/Proof.lean"):
        repo({path: FILES[path] + "theorem mine : True := trivial\n"},
             {path: FILES[path] + "theorem theirs : True := trivial\n"})


def test_an_untouched_base_needs_no_merge(repo, capsys):
    patch = repo(audits("A.new"), {"docs/coverage.md": FILES["docs/coverage.md"] + "\n## More\n"})
    assert b"+#print axioms A.new" in patch and not capsys.readouterr().out
