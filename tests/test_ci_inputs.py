"""CI skips a job only when its inputs were already accepted, so the hashes must see every input."""

from __future__ import annotations

import json
import os
import re
import subprocess
from pathlib import Path

import pytest

from tools.verify import ci_inputs

THEOREM = "module\n\npublic import {}\n\n/-- {} -/\ntheorem t : {} := {}\n"


def _repo(root: Path) -> Path:
    files = {
        "lean-toolchain": "leanprover/lean4:v4.36.0\n", "lakefile.lean": "package p\n",
        "lake-manifest.json": json.dumps({"packages": [{"name": "mathlib", "rev": "a"}]}),
        ".github/workflows/comparator.yml": "name: comparator\n",
        "MathFinLib/Base.lean": THEOREM.format("Mathlib", "Base.", "True", "trivial"),
        "MathFinLib/Main.lean": THEOREM.format("MathFinLib.Base", "Main.", "True", "trivial"),
        "MathFinLib/Other.lean": THEOREM.format("Mathlib", "Other.", "True", "trivial"),
        "MathFinLibFrontier/Open.lean": THEOREM.format("Mathlib", "Open.", "True", "sorry"),
        "Catedra/X/Challenge.lean": THEOREM.format("Mathlib", "X.", "True", "sorry"),
        "Catedra/X/Solution.lean": THEOREM.format("MathFinLib.Main", "X.", "True", "t"),
    }
    for name in ("X", "Open"):
        files[f"comparator/{name}.json"] = json.dumps({
            "challenge_module": "MathFinLibFrontier.Open" if name == "Open" else f"Catedra.{name}.Challenge",
            "solution_module": f"Catedra.{name}.Solution"})
    for name, text in files.items():
        (root / name).parent.mkdir(parents=True, exist_ok=True)
        (root / name).write_text(text)
    return root


def test_a_missing_archived_solution_cannot_be_skipped(tmp_path: Path) -> None:
    root = _repo(tmp_path)
    (root / "Catedra/X/Solution.lean").unlink()
    with pytest.raises(FileNotFoundError, match="Catedra.X.Solution"):
        ci_inputs.comparator_entries(root)


def test_comparator_key_sees_every_input(tmp_path: Path) -> None:
    root = _repo(tmp_path)

    def key() -> str:
        (entry,) = ci_inputs.comparator_entries(root)  # `Open` has no solution
        assert (entry["id"], entry["config"]) == ("X", "comparator/X.json")
        return entry["key"]

    seen = {key()}
    for name, old, new in [
            ("MathFinLib/Base.lean", "trivial", "by trivial"),  # reached through Main
            ("Catedra/X/Challenge.lean", "True", "1 = 1"),
            ("Catedra/X/Solution.lean", ":= t", ":= (t)"),
            ("comparator/X.json", "{", '{"permitted_axioms": [], '),
            ("lean-toolchain", "36", "37"), ("lake-manifest.json", '"a"', '"b"'),
            ("lakefile.lean", "package p", "package q"),
            (".github/workflows/comparator.yml", "name", "title")]:
        path = root / name
        path.write_text(path.read_text().replace(old, new, 1))
        assert key() not in seen, name
        seen.add(key())


def test_comparator_key_ignores_what_no_kernel_reads(tmp_path: Path) -> None:
    root = _repo(tmp_path)
    before = ci_inputs.comparator_entries(root)
    for name, old, new in [("MathFinLib/Other.lean", "trivial", "by trivial"),
                           ("MathFinLib/Main.lean", "Main.", "Another docstring.")]:
        path = root / name
        path.write_text(path.read_text().replace(old, new, 1))
    assert ci_inputs.comparator_entries(root) == before


def test_tree_key_leaves_out_only_the_ledger() -> None:
    lines = ["100644 blob aa\tMathFinLib.lean", "100644 blob bb\tverification_ledger.json"]
    key = ci_inputs.tree_key(lines)
    assert ci_inputs.tree_key([lines[0], lines[1].replace("bb", "cc")]) == key
    assert ci_inputs.tree_key([lines[0].replace("aa", "dd"), lines[1]]) != key
    assert ci_inputs.tree_key([*lines, "100644 blob ee\tsub/verification_ledger.json"]) != key


def test_image_paths_cover_what_the_dockerfile_copies() -> None:
    text = Path("docker/Dockerfile.verify").read_text().replace("\\\n", " ")
    copied = {src.rstrip("/") for line in re.findall(r"^COPY (?!--)(.+)$", text, re.M)
              for src in line.split()[:-1]}
    assert copied | {"docker/Dockerfile.verify", ".dockerignore"} <= set(ci_inputs.IMAGE_PATHS)


@pytest.mark.parametrize("event", ["workflow_run", "workflow_dispatch"])
@pytest.mark.parametrize("conclusion", ["success", "failure", "", None])
def test_publication_requires_the_exact_main_push_build(tmp_path, monkeypatch, event, conclusion):
    root = Path(__file__).resolve().parents[1]
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip()
    gh = tmp_path / "gh"
    gh.write_text('#!/usr/bin/env bash\nprintf "%s\\n" "$@" > "$QUERY"\njq -r "${!#}" <<< "$RUNS"\n')
    gh.chmod(0o755)
    rows = [] if conclusion is None else [{"conclusion": conclusion, "databaseId": 123}]
    outputs, query = tmp_path / "out", tmp_path / "query"
    outputs.touch()
    monkeypatch.setenv("PATH", str(tmp_path) + os.pathsep + os.environ["PATH"])
    env = dict(os.environ, GITHUB_EVENT_NAME=event, GITHUB_REPOSITORY="owner/repo",
               GITHUB_OUTPUT=str(outputs), QUERY=str(query), RUNS=json.dumps(rows))
    result = subprocess.run(["bash", ".github/actions/verified-main/check.sh"], cwd=root, env=env)
    args = query.read_text().splitlines()
    for option, value in {"--workflow": "build.yml", "--branch": "main", "--event": "push",
                          "--commit": revision, "--repo": "owner/repo"}.items():
        assert args[args.index(option) + 1] == value
    if conclusion == "success":
        assert result.returncode == 0
        assert outputs.read_text().splitlines() == [f"revision={revision}", "run_id=123"]
    else:
        assert result.returncode == (1 if event == "workflow_dispatch" else 0)
        assert not outputs.read_text()
