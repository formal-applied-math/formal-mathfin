"""Shared by every test module."""
from __future__ import annotations

import pytest


@pytest.fixture(autouse=True)
def own_lean_slot(tmp_path_factory, monkeypatch):
    """A test never queues for the machine's real Lean slot, nor holds it from other work."""
    monkeypatch.setenv("LEAN_CHECK_LOCK", str(tmp_path_factory.mktemp("slot") / "lean.lock"))
