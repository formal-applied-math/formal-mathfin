"""Lean statements as readers see them: short linked names, one binder or hypothesis per line."""

from __future__ import annotations

import html
import re
from dataclasses import dataclass, field

from ..decl_index import DeclIndex, IndexedDecl
from .model import decl_url
from .text import esc


MATHLIB_FIND = "https://leanprover-community.github.io/mathlib4_docs/find/?pattern={}#doc"


_NAME = re.compile(r"(?<![\w.'])((?:[A-Z][\w']*\.)+[\w'?!]+(?:\.[\w'?!]+)*)")


_STRIP_NS = ("MeasureTheory.", "ProbabilityTheory.")


@dataclass
class Linker:
    """Statements in the index are fully qualified; show them the way doc-gen4 does: short names,
    each linked (library names to their page, upstream ones to Mathlib's docs), the full name on
    hover, and instance binders without their `inst` names."""
    idx: DeclIndex
    base: str
    public: dict[str, IndexedDecl] = field(default_factory=dict)

    def short(self, name: str) -> str:
        if name.startswith("MathFinLib."):
            head, _, last = name.rpartition(".")
            return f"{head.rpartition('.')[2]}.{last}" if head in self.public else last
        for ns in _STRIP_NS:
            if name.startswith(ns):
                return name[len(ns):]
        return name

    def statement(self, stmt: str) -> str:
        """Escaped, with names shortened and linked."""
        stmt = strip_inst(stmt)
        out, last = [], 0
        for m in _NAME.finditer(stmt):
            name = m.group(1)
            root = name.split(".", 1)[0]
            if len(root) < 3:                                   # `T.toNNReal`: a local variable
                continue
            out.append(html.escape(stmt[last:m.start()]))
            d = self.public.get(name)
            if d is not None:
                out.append(f'<a class="mf" href="{self.base}{decl_url(d)}" title="{esc(name)}">'
                           f"{esc(self.short(name))}</a>")
            elif name.startswith("MathFinLib."):
                out.append(f'<span title="{esc(name)}">{esc(self.short(name))}</span>')
            else:
                out.append(f'<a href="{MATHLIB_FIND.format(esc(name))}" title="{esc(name)}">'
                           f"{esc(self.short(name))}</a>")
            last = m.end()
        out.append(html.escape(stmt[last:]))
        return "".join(out)

    def block(self, stmt: str) -> str:
        """The statement as a ``<pre>``: variables, hypotheses and conclusion on lines of their
        own, each name linked. Falls back to the text as it is when the split is not certain."""
        stmt = strip_inst(stmt)
        parts = layout(stmt)
        if len(parts) < 2:
            return f'<pre class="stmt-pre">{self.statement(stmt)}</pre>'
        spans = "\n".join(f'<span class="st-{kind}">{self.statement(text.strip())}</span>'
                          for kind, text in parts)
        return f'<pre class="stmt-pre laid">{spans}</pre>'


def strip_inst(stmt: str) -> str:
    """Instance binders without their ``inst`` names."""
    return re.sub(r"\[inst(?:_\d+)? : ", "[", stmt)


_OPEN, _CLOSE = "([{⟨⦃⟪⌊⌈⟦", ")]}⟩⦄⟫⌋⌉⟧"
# Notations whose body runs as far to the right as it can: a comma or an arrow after one of these
# may belong to it, so nothing is split there.
_BINDER = re.compile(r"[∀∃∫∮∑∏λΣ⨆⨅⋃⋂⨁⨂]|(?<![\w.'])(?:fun|if|let|match|have)(?![\w'])")


def _top_level(s: str) -> list[int] | None:
    """The positions of ``s`` outside every bracket; None when the brackets do not match."""
    stack: list[str] = []
    top = []
    for i, c in enumerate(s):
        if c in _OPEN:
            stack.append(_CLOSE[_OPEN.index(c)])
        elif c in _CLOSE:
            if not stack or stack.pop() != c:
                return None
        elif not stack:
            top.append(i)
    return None if stack else top


def _groups(binders: str) -> list[str] | None:
    """``(x y : T) [MeasurableSpace Ω]`` as its bracket groups; None if anything else is there."""
    top = _top_level(binders)
    if top is None or any(not binders[i].isspace() for i in top):
        return None
    out, start, depth = [], 0, 0
    for i, c in enumerate(binders):
        depth += (c in _OPEN) - (c in _CLOSE)
        if depth == 0 and c in _CLOSE:
            out.append(binders[start:i + 1])
            start = i + 1
    if out:
        out[-1] += binders[start:]
    return out


def layout(stmt: str) -> list[tuple[str, str]]:
    """``stmt`` cut into (kind, text) parts, kind ``v`` (variables), ``h`` (a hypothesis) or ``c``
    (the conclusion). The texts joined are ``stmt``, character for character. Only the leading
    ``∀ …,`` blocks and ``… →`` premises are cut; anything uncertain stays in the conclusion, and a
    statement with unmatched brackets comes back whole."""
    whole = [("c", stmt)]
    if _top_level(stmt) is None:
        return whole
    parts: list[tuple[str, str]] = []
    rest = stmt
    while True:
        top = _top_level(rest)
        assert top is not None
        start = len(rest) - len(rest.lstrip())
        if rest.startswith("∀ ", start):
            comma = next((i for i in top if rest[i] == ","), None)
            if comma is None or any(m.start() + start + 1 in top
                                    for m in _BINDER.finditer(rest[start + 1:comma])):
                break
            head, binders = rest[:start + 2], rest[start + 2:comma]
            groups = _groups(binders)
            if groups:
                groups[0] = head + groups[0]
                groups[-1] += ","
                parts += [("v", g) for g in groups]
            else:
                parts.append(("v", rest[:comma + 1]))
            rest = rest[comma + 1:]
            continue
        arrow = next((i for i in top if rest.startswith(" → ", i)), None)
        if arrow is None:
            break
        premise, after = rest[:arrow], rest[arrow + 3:]
        outer = set(_top_level(premise) or ())
        if any(m.start() in outer for m in _BINDER.finditer(premise)):
            break
        # `↔` binds looser than `→`: `a → b ↔ c` is `(a → b) ↔ c`.
        binder = next((m.start() for m in _BINDER.finditer(after)
                       if m.start() in set(_top_level(after) or ())), len(after))
        if any(after[i] == "↔" for i in _top_level(after) or () if i < binder):
            break
        parts.append(("h", rest[:arrow + 2]))
        rest = rest[arrow + 2:]
    return parts + [("c", rest)] if parts else whole
