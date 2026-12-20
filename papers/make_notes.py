"""Write arxiv-submission-notes.md: each paper's abstract as arXiv-ready text, and its Comments field."""
import re
import subprocess
from pathlib import Path

BASE = Path(__file__).resolve().parent
ABSTRACT_LIMIT = 1920

PAPERS = [
    ("ftap", "2606.28990", "v3", "The Fundamental Theorem of Asset Pricing, Formalized in Lean 4"),
    ("ito", "2606.15089", "v3", "A Machine-Checked It\\^o Calculus for Brownian Motion"),
    ("library", "2606.01356", "v5", "A Formally Verified Library of Mathematical Finance in Lean 4"),
]

ARTIFACT = (
    " Lean code at https://github.com/formal-applied-math/mathfinlib/tree/"
    "809b8315048416e2fa4ecfe20c8eea21188ad055. Earlier software release v3.0.0, doi:10.5281/zenodo.25434956."
)

COMMENTS = {
    "ftap": (
        "{pages} pages. Adds the full discrete-time Dalang-Morton-Willinger theorem for finitely many "
        "assets and a general probability space, its conditional density construction, and an "
        "application to the shared market valuation interface."
    ),
    "ito": (
        "{pages} pages. Adds It\\^o formulae for processes, martingale representation, L\\'evy's "
        "characterisation, the terminal Novikov change of measure and Lipschitz SDEs in predictable L2."
    ),
    "library": (
        "{pages} pages. Updates the MathFinLib overview to 1,173 corpus entries, the shared pricing "
        "architecture, and the checked discrete-time and stochastic-calculus results."
    ),
}

def to_plain(tex: str) -> str:
    """Expand local macros and retain arXiv's ASCII TeX accents."""
    tex = tex.replace(r"\noindent", "")
    tex = re.sub(r"\\E(?![A-Za-z])", r"\\mathbb{E}", tex)
    tex = re.sub(r"\\F(?![A-Za-z])", r"\\mathcal{F}", tex)
    tex = re.sub(r"\\texttt\{([^}]*)\}", r"\1", tex)
    tex = tex.replace("~", " ").replace("---", " - ").replace("--", "-")
    return re.sub(r"\s+", " ", tex).strip()


def page_count(pdf: Path) -> str:
    try:
        info = subprocess.run(["pdfinfo", str(pdf)], capture_output=True, text=True, check=True).stdout
        return re.search(r"Pages:\s+(\d+)", info).group(1)
    except (OSError, subprocess.CalledProcessError, AttributeError):
        raise SystemExit(f"Cannot verify the page count of {pdf}")


out = ["# arXiv replacement notes", "",
       "Use Replace for each existing record. Upload only its own tarball. Keep the existing license and check the compiled preview. The DOI in Comments identifies the software, not a journal publication.", ""]
for key, arxiv_id, ver, title in PAPERS:
    src = (BASE / key / f"{key}.tex").read_text(encoding="utf-8")
    abstract = to_plain(re.search(r"\\begin\{abstract\}(.*?)\\end\{abstract\}", src, re.S).group(1))
    comments = COMMENTS[key].format(pages=page_count(BASE / key / f"{key}.pdf")) + ARTIFACT
    if not all(field.isascii() for field in (title, abstract, comments)):
        raise SystemExit(f"{key}: arXiv metadata must use ASCII and TeX accents")
    if len(abstract) > ABSTRACT_LIMIT:
        raise SystemExit(f"{key}: abstract is {len(abstract)} characters, over arXiv's {ABSTRACT_LIMIT}")
    out += [
        f"## arXiv:{arxiv_id} → {ver}",
        "",
        f"**Upload:** `dist/{key}-arxiv.tar.gz` (`{key}.tex` + `mathfin-paper.sty`; pdflatex).",
        "",
        "**Title**",
        "",
        "```",
        title,
        "```",
        "",
        "Author: Raphael Coelho. Primary category: q-fin.MF." +
        {"ito": " Cross-list: math.PR.", "library": " Cross-list: q-fin.CP."}.get(key, ""),
        "",
        f"**Abstract** ({len(abstract)} characters; arXiv limit {ABSTRACT_LIMIT}):",
        "",
        "```",
        abstract,
        "```",
        "",
        "**Comments:**",
        "",
        "```",
        comments,
        "```",
        "",
    ]
(BASE / "arxiv-submission-notes.md").write_text("\n".join(out), encoding="utf-8")
print("wrote arxiv-submission-notes.md")
