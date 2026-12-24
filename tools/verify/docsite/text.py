"""Text rendering: escaping, the docstrings' Markdown, sentences and the mathematics of plain-text
summaries."""

from __future__ import annotations

import html
import re


def esc(s: object) -> str:
    return html.escape(str(s), quote=True)


def _inline(text: str) -> str:
    """Escape, then render `code`, **bold**, *italic*, [text][key] and [text](url). Code spans and
    `$math$` are set aside first, so emphasis may run across them and never reaches inside them."""
    kept: list[str] = []

    def keep(rendered: str) -> str:
        kept.append(rendered)
        return f"\x00{len(kept) - 1}\x00"

    text = re.sub(r"`([^`]*)`", lambda m: keep(f"<code>{html.escape(m.group(1))}</code>"), text)
    text = re.sub(r"\$[^$\n]+\$", lambda m: keep(html.escape(m.group(0), quote=False)), text)
    p = html.escape(text, quote=False)
    p = re.sub(r"\*\*(.+?)\*\*", r"<strong>\1</strong>", p)
    p = re.sub(r"(?<![\w*])\*(?!\s)(.+?)(?<!\s)\*(?![\w*])", r"<em>\1</em>", p)
    p = re.sub(r"\[([^\]]+)\]\[([^\]\s]+)\]",
               r'\1 <a href="{base}references.html#\2">[\2]</a>', p)
    p = re.sub(r"\[([^\]]+)\]\((https?://[^)\s]+)\)", r'<a href="\2">\1</a>', p)
    return re.sub("\x00(\\d+)\x00", lambda m: kept[int(m.group(1))], p)


def markdown(src: str, base: str) -> str:
    """The subset of Markdown the docstrings use: headings, bullets, fences, paragraphs."""
    lines = src.strip("\n").splitlines()
    out: list[str] = []
    para: list[str] = []
    items: list[str] = []
    ordered = [False]                       # whether the open list is numbered

    def flush() -> None:
        if para:
            out.append(f"<p>{_inline(' '.join(s.strip() for s in para))}</p>")
            para.clear()
        if items:
            tag = "ol" if ordered[0] else "ul"
            out.append(f"<{tag}>" + "".join(f"<li>{_inline(i)}</li>" for i in items) + f"</{tag}>")
            items.clear()

    i = 0
    while i < len(lines):
        ln = lines[i]
        if ln.strip().startswith("```"):
            flush()
            j = i + 1
            while j < len(lines) and not lines[j].strip().startswith("```"):
                j += 1
            out.append("<pre>" + html.escape("\n".join(lines[i + 1:j])) + "</pre>")
            i = j + 1
            continue
        m = re.match(r"^(#{1,6})\s+(.*)$", ln)
        if m:
            flush()
            level = min(len(m.group(1)) + 1, 6)
            out.append(f"<h{level}>{_inline(m.group(2))}</h{level}>")
        elif (mark := re.match(r"^\s*([*-]|\d+\.)\s+", ln)) and (mark.group(1) in "*-" or not para
                                                                or mark.group(1) == "1."):
            numbered = mark.group(1) not in "*-"
            if para or (items and numbered != ordered[0]):
                flush()
            ordered[0] = numbered
            items.append(ln[mark.end():])
        elif not ln.strip():
            flush()
        elif items and ln.startswith("  "):
            items[-1] += " " + ln.strip()
        else:
            if items:
                flush()
            para.append(ln)
        i += 1
    flush()
    return "\n".join(out).replace("{base}", base)


def first_sentence(text: str | None, limit: int = 200) -> str:
    """The opening sentence of a docstring paragraph, Markdown markers stripped; a sentence end or
    a cut never falls inside `$math$`."""
    if not text:
        return ""
    para = " ".join(text.strip().split("\n\n")[0].split())
    para = re.sub(r"\*\*|__|`", "", para)
    para = re.sub(r"(?<![\w*$\\])\*(\S[^*$]*?)\*(?![\w*])", r"\1", para)
    inside, end = False, len(para)
    for i, c in enumerate(para):
        if c == "$":
            inside = not inside
        elif c in ".!?" and not inside and (i + 1 == len(para) or para[i + 1] == " "):
            end = i + 1
            break
    s = para[:end]
    if len(s) <= limit:
        return s
    s = s[:limit - 1].rsplit(" ", 1)[0]
    if s.count("$") % 2:
        s = s[:s.rindex("$")].rstrip()
    return s + "…"


def plain(text: str | None) -> str:
    """Plain words from a docstring title or lede: code ticks dropped."""
    return (text or "").replace("`", "")


# A letter that is not the end of a word, followed by sub- and superscripts: `f_xx`, `S₀`, `e^{-rt}`,
# `F^B_T`. A longer word such as `pathAssets_strong_solution` is a Lean name and is left alone.
_ARG = r"(?:\{(?:[^{}]|\{[^{}]*\})*\}|\((?:[^()]|\([^()]*\))*\)|[^\W_]{1,3}(?![^\W_]))"
_SCRIPT = re.compile(r"(?<![A-Za-z_])([^\W\d_]|[)\]∫Σ])((?:[_^]" + _ARG + r")+)")
_PART = re.compile(r"([_^])(" + _ARG + ")")


def _scripts(text: str) -> str:
    def one(m: re.Match) -> str:
        arg = m.group(2)
        if arg.startswith("{"):
            arg = arg[1:-1]
        tag = "sub" if m.group(1) == "_" else "sup"
        return f"<{tag}>{_scripts(arg)}</{tag}>"

    return _SCRIPT.sub(lambda m: m.group(1) + _PART.sub(one, m.group(2)), text)


def math_text(text: str) -> str:
    """Escaped plain text with TeX-like sub- and superscripts typeset. Only the markup characters
    (``_``, ``^`` and grouping braces) disappear; the words are those of the source."""
    return _scripts(html.escape(text, quote=False))


def breakable(name: str) -> str:
    """A dotted Lean name, escaped, that may wrap after a dot or an underscore."""
    return re.sub(r"([._])", r"\1<wbr>", html.escape(name, quote=True))
