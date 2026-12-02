"""The replay driver must visit later files and fail the job if one proof fails."""
import os
from pathlib import Path
import subprocess


SCRIPT = Path(__file__).resolve().parents[1] / "scripts" / "kernel-replay.sh"


def test_replay_keeps_checking_after_a_failure(tmp_path):
    checker = tmp_path / "leanchecker"
    checker.write_text('#!/bin/sh\necho "$1" >> "$CALLS"\ntest "$1" != MathFin.Stalled || exit 124\n')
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
