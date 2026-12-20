"""Candidate premises for private helpers with different hypotheses or notation.

This is a search hint. Even an exact match of the symbols below proves nothing about
the binders or the applicability of a lemma. Keep Lean and review responsible for that.
"""
from __future__ import annotations

from collections import defaultdict
from pathlib import Path
import re

from tools.verify import draft_gates
from tools.verify.decl_index import DeclIndex
from tools.verify.mathfinlib_index import strip_comments


def symbols(statement: str) -> tuple[str, ...]:
    """Ignore the initial binders and implications, preserving nested operators."""
    depth = start = 0
    binder = statement.lstrip().startswith("∀")
    for i, c in enumerate(statement):
        if c in "([{⦃":
            depth += 1
        elif c in ")]}⦄":
            depth -= 1
        elif depth == 0 and (c == "→" or (c == "," and binder)):
            start = i + 1
            binder = statement[start:].lstrip().startswith("∀")
    tokens = re.findall(r"[\w']+(?:\.[\w']+)*|[^\s(){}\[\],:]", statement[start:])
    ops = []
    for token in tokens:
        name = token.split(".")[-1]
        if name == "sqrt":
            name = "√"
        if len(name) > 2 or name.isnumeric() or not name.isidentifier():
            ops.append(name)
    return tuple(ops)


def suggestions(index: Path, source: str) -> str:
    """Look up scratch or candidate lemma conclusions in the exact base index."""
    old = defaultdict(list)
    for d in DeclIndex.load(index).theorems():
        if d.private:
            continue
        key = symbols(d.type)
        if len(key) >= 6 and len(set(key)) >= 4:
            old[key].append(d)
    text = strip_comments(source)
    matches = []
    for m in draft_gates._DECL.finditer(text):
        try:
            sep, end = draft_gates._header(text, m.end())
        except draft_gates.Unparsed:
            continue
        for d in old.get(symbols(text[sep + 1:end]), [])[:3]:
            if d.name.split(".")[-1] == m.group(1).split(".")[-1]:
                continue
            matches.append(f"{m.group(1)}: compare {d.name} in {d.module}, line {d.line}")
    if not matches:
        return ""
    return ("\nPossible reuse from conclusion symbols. Compare the precise premises and test "
            "instantiation in Lean. Discard irrelevant matches. Explain any necessary difference.\n"
            + "\n".join(dict.fromkeys(matches))[:2400])


def diagnostics(index: Path, paths: list[str]) -> str:
    """Turn the ratchet's aggregate counts into actionable information for the next turn."""
    idx = DeclIndex.load(index)
    details = [f"Private theorem with no MathFinLib constant in its statement: "
               f"{d.short_name} ({d.path}:{d.line})"
               for d in idx.mathlib_shaped_private() if d.path in paths]
    for group in idx.duplicate_statements():
        if any(d.path in paths for d in group):
            details.append("Same compiled statement: " + ", ".join(
                f"{d.short_name} ({d.path}:{d.line})" for d in group))
    return "\n".join(details)[:3000]
