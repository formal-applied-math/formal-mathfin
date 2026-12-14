"""The replay driver must visit later files and fail the job if one proof fails."""
import os
from pathlib import Path
import subprocess


SCRIPT = Path(__file__).resolve().parents[1] / "scripts" / "kernel-replay.sh"


def test_replay_keeps_checking_after_a_failure(tmp_path):
    checker = tmp_path / "lean"
    checker.write_text(
        '#!/bin/sh\necho "$MATHFIN_REPLAY_MODULE" >> "$CALLS"\n'
        'test "$MATHFIN_REPLAY_MODULE" != MathFin.Stalled || exit 124\n'
        'echo "Kernel accepted $MATHFIN_REPLAY_MODULE"\n'
    )
    checker.chmod(0o755)
    calls = tmp_path / "calls"
    env = {**os.environ, "PATH": f"{tmp_path}:{os.environ['PATH']}", "CALLS": str(calls),
           "SHARDS": "2", "SHARD": "1"}
    paths = ["MathFin/Stalled.lean", "MathFin/Examples.lean", "MathFin/Second.lean",
             "MathFin/AxiomAuditGen.lean", "MathFin/Last.lean"]
    result = subprocess.run(["bash", str(SCRIPT)], env=env, input="\0".join(paths) + "\0",
                            text=True, capture_output=True)
    assert calls.read_text().splitlines() == ["MathFin.Stalled", "MathFin.Last"]
    assert result.returncode == 1
    assert "MathFin.Stalled failed kernel replay (exit 124" in result.stdout
    assert "MathFin.Last ok" in result.stdout


def test_parent_module_requires_its_own_acceptance(tmp_path):
    checker = tmp_path / "lean"
    checker.write_text('#!/bin/sh\necho "Kernel accepted MathFin.Parent.Child"\n')
    checker.chmod(0o755)
    result = subprocess.run(
        ["bash", str(SCRIPT)],
        env={**os.environ, "PATH": f"{tmp_path}:{os.environ['PATH']}", "SHARDS": "1", "SHARD": "0"},
        input="MathFin/Parent.lean\0MathFin/Parent/Child.lean\0", text=True, capture_output=True,
    )
    assert result.returncode == 1
    assert "MathFin.Parent failed kernel replay" in result.stdout
    assert "MathFin.Parent.Child ok" in result.stdout
