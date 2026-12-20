"""Check how clients use the public API, and stage the same clients in a fresh project.

    python3 -m tools.verify.downstream stage /path/to/new/project
    python3 -m tools.verify.downstream check decl-index.json examples-index.json

A proof in a worked application must call a public theorem. Follow the application's
own helpers, stopping at the library boundary. Published results cannot claim examples
just because their names are in documentation, their statements were copied into an
API test, or another theorem in the library uses them internally.
"""

from __future__ import annotations

import argparse
import re
from collections import defaultdict
from pathlib import Path

from . import library, taxonomy
from .decl_index import DeclIndex, IndexedDecl
from .landmarks import LANDMARKS, load_landmarks
from .mathfinlib_index import strip_comments

ROOTS = ("MathFinLibExamples", "MathFinLibTest")
APPLICATIONS = "MathFinLibExamples.Applications."
PROVENANCE = APPLICATIONS + "Provenance"
IMPORT_LINE = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\b[^\n]*", re.M)


def clients(root: Path = Path(".")) -> list[Path]:
    return sorted(p.relative_to(root) for folder in ROOTS
                  for p in (root / folder).rglob("*.lean") if not p.name.startswith("."))


def is_application(name: str) -> bool:
    return name.startswith(APPLICATIONS) and name != PROVENANCE


def source_problems(root: Path = Path(".")) -> list[str]:
    """The provenance record belongs to the client. All mathematics comes from the umbrella."""
    problems = []
    files = clients(root)
    for name in ROOTS:
        wanted = {library.module_name(f) for f in files if f.parts[0] == name}
        contents = (root / (name + ".lean")).read_text(encoding="utf-8")
        actual = set(library.imports(strip_comments(contents)))
        if actual != wanted:
            problems.append(f"{name}.lean: missing {sorted(wanted - actual)}, "
                            f"unexpected {sorted(actual - wanted)}")
    for f in files:
        code = strip_comments((root / f).read_text(encoding="utf-8"))
        allowed = {"import MathFinLib", "public import MathFinLib"}
        if is_application(library.module_name(f)):
            allowed.add("public import " + PROVENANCE)
        lines = {" ".join(m.group().split()) for m in IMPORT_LINE.finditer(code)}
        if not ({"import MathFinLib", "public import MathFinLib"} & lines) or lines - allowed:
            problems.append(f"{f}: use the public umbrella only, found {sorted(lines)}")
    return problems


def stage(out: Path, root: Path = Path(".")) -> None:
    """Copy all client sources under a different Lake root, including the local data record."""
    problems = source_problems(root)
    if problems:
        raise ValueError("\n".join(problems))
    modules = []
    for f in clients(root):
        dest = out / "Downstream" / f
        dest.parent.mkdir(parents=True, exist_ok=True)
        code = (root / f).read_text(encoding="utf-8")
        # Resolve the one client-side metadata import locally. No MathFinLib imports change.
        code = re.sub(r"(?m)^(public\s+import\s+)" + re.escape(PROVENANCE) + r"\b",
                      r"\g<1>Downstream." + PROVENANCE, code)
        dest.write_text(code, encoding="utf-8")
        modules.append("import Downstream." + library.module_name(f))
    (out / "Downstream.lean").write_text("module\n\n" + "\n".join(modules) + "\n",
                                         encoding="utf-8")


def proofs_by_theorem(lib: DeclIndex, examples: DeclIndex) -> dict[str, list[IndexedDecl]]:
    """First public proof in each application that consumes each library theorem."""
    if not lib.toolchain or examples.toolchain != lib.toolchain:
        raise ValueError("expected library and application indexes from the same toolchain")
    proofs: dict[str, dict[str, IndexedDecl]] = defaultdict(dict)
    for claim in sorted(examples.theorems(), key=lambda d: (d.module, d.line, d.name)):
        if claim.private or not is_application(claim.module):
            continue
        todo = [claim.name]
        seen = set()
        while todo:
            n = todo.pop()
            if n in seen:
                continue
            seen.add(n)
            d = examples.decls[n]
            if d.type_uses is None:
                raise ValueError(f"missing compiled type_uses for {n}")
            for k in set(d.uses).difference(d.type_uses):
                if k in examples.decls and examples.decls[k].module == claim.module:
                    todo.append(k)
                elif k in lib.decls:
                    theorem = lib.decls[k]
                    if (theorem.kind == "theorem" and not theorem.private
                            and theorem.type_hash != claim.type_hash):
                        proofs[k].setdefault(claim.module, claim)
    return {k: list(v.values()) for k, v in proofs.items()}


def applications(lib: DeclIndex, examples: DeclIndex) -> dict[str, set[str]]:
    """Application module to public library theorems used by a named proof."""
    used: dict[str, set[str]] = defaultdict(set)
    for name, proofs in proofs_by_theorem(lib, examples).items():
        for claim in proofs:
            used[claim.module].add(name)
    return dict(used)


def coverage(lib: DeclIndex, used: dict[str, set[str]]) -> dict[str, set[str]]:
    """Use the home of the theorem, never the name of the example or a hand-entered label."""
    areas = {k: set() for k, c in taxonomy.cells().items() if c.get("modules")}
    for client, calls in used.items():
        for name in calls:
            cell = taxonomy.cell_of(lib.decls[name].module)
            if cell in areas:
                areas[cell].add(client)
    return areas


def check(lib: DeclIndex, examples: DeclIndex, root: Path = Path(".")) -> list[str]:
    used = applications(lib, examples)
    expected = {library.module_name(f) for f in clients(root)
                if is_application(library.module_name(f))}
    errors = source_problems(root)
    for name in sorted(expected):
        if not used.get(name):
            errors.append(f"{name}: no public library theorem used in a worked proof")
    for name in sorted(used.keys() - expected):
        errors.append(f"{name}: compiled application missing from source")
    areas = coverage(lib, used)
    print("## Public applications\n\n| Area | Worked clients |\n|---|---|")
    for cell, witnesses in areas.items():
        print(f"| {cell} | {', '.join(sorted(w.removeprefix(APPLICATIONS) for w in witnesses))} |")
        if not witnesses:
            errors.append(f"{cell}: needs a worked public application")
    print("\n| Headline result | Worked clients |\n|---|---|")
    for entry in load_landmarks(root / LANDMARKS):
        name = entry["decl"]
        clients_for_result = sorted(m.removeprefix(APPLICATIONS) for m in used if name in used[m])
        print(f"| `{name}` | {', '.join(clients_for_result)} |")
        if not clients_for_result:
            errors.append(f"{name}: needs a worked public application of this theorem")
    return errors


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="cmd", required=True)
    sub.add_parser("stage").add_argument("out", type=Path)
    validate = sub.add_parser("check")
    validate.add_argument("index", type=Path)
    validate.add_argument("examples", type=Path)
    args = parser.parse_args()
    if args.cmd == "stage":
        stage(args.out)
        return 0
    errors = check(DeclIndex.load(args.index), DeclIndex.load(args.examples))
    for error in errors:
        print(error)
    return int(bool(errors))


if __name__ == "__main__":
    raise SystemExit(main())
