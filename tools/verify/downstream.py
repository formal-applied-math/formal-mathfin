"""Check how clients use the public API, and stage the same clients in a fresh project.

    python3 -m tools.verify.downstream stage /path/to/new/project [--source checkout]
    python3 -m tools.verify.downstream check decl-index.json examples-index.json

Worked applications call public theorems in compiled proof terms. The check follows
same-module helpers, tests the axioms reported by Lean, and stops at the library boundary.
Use indexes generated from the same build.
"""

from __future__ import annotations

import argparse
import re
from collections import defaultdict
from pathlib import Path

from tools.formalization_yaml import AXIOMS

from . import library, taxonomy
from .decl_index import DeclIndex, IndexedDecl
from .landmarks import LANDMARKS, load_landmarks
from .mathfinlib_index import strip_comments

PACKAGE = "MathFinLib"
APPLICATIONS = "MathFinLibExamples.Applications."
PROVENANCE = APPLICATIONS + "Provenance"
# Modules the applications share. They hold inputs, never a worked result, so they count for none.
SHARED = ("FairCoin", "Provenance")
MODULE_HEADER = re.compile(r"\s*(?:module\b\s*)?(?:prelude\b\s*)?")
IMPORT = re.compile(r"\s*(?:public\b\s*)?(?:meta\b\s*)?import\b\s*"
                    r"(?:all\b\s*)?(?P<name>\S+)")
PACKAGE_DECL = re.compile(r"(?m)^\s*package\s+(MathFinLib|MathFin)\b")


def package_name(root: Path) -> str:
    lakefile = root / "lakefile.lean"
    names = PACKAGE_DECL.findall(strip_comments(lakefile.read_text(encoding="utf-8")))
    if len(names) != 1:
        raise ValueError(f"{lakefile}: expected a MathFinLib or MathFin package declaration")
    return names[0]


def client_roots(package: str) -> tuple[str, str]:
    return package + "Examples", package + "Test"


def clients(root: Path = Path("."), package: str = PACKAGE) -> list[Path]:
    return sorted(p.relative_to(root) for folder in client_roots(package)
                  for p in (root / folder).rglob("*.lean") if not p.name.startswith("."))


def is_application(name: str, package: str = PACKAGE) -> bool:
    prefix = package + "Examples.Applications."
    return name.startswith(prefix) and name.removeprefix(prefix) not in SHARED


def header_imports(code: str) -> list[re.Match[str]]:
    """Read the contiguous import header and keep spans for relocation."""
    stripped = strip_comments(code, keep_columns=True)
    pos = MODULE_HEADER.match(stripped).end()
    imports = []
    while m := IMPORT.match(stripped, pos):
        imports.append(m)
        pos = m.end()
    return imports


def source_problems(root: Path = Path("."), package: str = PACKAGE, *,
                    historical: bool = False) -> list[str]:
    """Check both sides of the import boundary and the current aggregate module lists."""
    problems = []
    files = clients(root, package)
    if not files:
        problems.append(f"{root}: no public client sources found for {package}")
    roots = client_roots(package)
    for name in roots:
        wanted = {library.module_name(f) for f in files if f.parts[0] == name}
        path = root / (name + ".lean")
        if not historical and not path.is_file():
            problems.append(f"{name}.lean: missing aggregate module")
            continue
        actual = ({m["name"] for m in header_imports(path.read_text(encoding="utf-8"))}
                  if path.is_file() else set())
        missing = set() if historical else wanted - actual
        if missing or actual - wanted:
            problems.append(f"{name}.lean: missing {sorted(missing)}, "
                            f"unexpected {sorted(actual - wanted)}")
    shared = {f"public import {package}Examples.Applications.{name}" for name in SHARED}
    for f in files:
        umbrella = {"import " + package, "public import " + package}
        allowed = umbrella | (shared if is_application(library.module_name(f), package) else set())
        directives = {" ".join(m.group().split())
                      for m in header_imports((root / f).read_text(encoding="utf-8"))}
        if not (umbrella & directives) or directives - allowed:
            problems.append(f"{f}: use the public umbrella only, found {sorted(directives)}")
    umbrella_path = root / (package + ".lean")
    library_sources = sorted((root / package).rglob("*.lean"))
    if umbrella_path.is_file():
        library_sources.insert(0, umbrella_path)
    for f in library_sources:
        for m in header_imports(f.read_text(encoding="utf-8")):
            if m["name"].split(".")[0].strip("«»") in roots:
                problems.append(f"{f.relative_to(root)}: library imports client {m['name']}")
    return problems


def stage(out: Path, root: Path = Path("."), *, historical: bool = False) -> str:
    """Copy all client sources under a different Lake root, including the local data record."""
    package = package_name(root)
    historical = historical and not (root / "tools/verify/downstream.py").exists()
    problems = source_problems(root, package, historical=historical)
    if problems:
        raise ValueError("\n".join(problems))
    shared = {f"{package}Examples.Applications.{name}" for name in SHARED}
    modules = []
    for f in clients(root, package):
        dest = out / "Downstream" / f
        dest.parent.mkdir(parents=True, exist_ok=True)
        code = (root / f).read_text(encoding="utf-8")
        for m in reversed(header_imports(code)):
            if m["name"] in shared:
                start = m.start("name")
                code = code[:start] + "Downstream." + code[start:]
        dest.write_text(code, encoding="utf-8")
        modules.append("import Downstream." + library.module_name(f))
    (out / "Downstream.lean").write_text("module\n\n" + "\n".join(modules) + "\n",
                                         encoding="utf-8")
    return package


def proofs_by_theorem(lib: DeclIndex, examples: DeclIndex) -> dict[str, list[IndexedDecl]]:
    """First public proof in each application that consumes each library theorem."""
    if not lib.toolchain or examples.toolchain != lib.toolchain:
        raise ValueError("expected library and application indexes from the same toolchain")
    if lib.revision != examples.revision:
        raise ValueError("expected library and application indexes from the same revision")
    errors = []
    for d in sorted(examples.decls.values(), key=lambda d: d.name):
        if d.value_uses is None or d.axioms is None:
            errors.append(f"{d.name}: missing compiled value_uses or axioms")
        elif extra := sorted(set(d.axioms) - set(AXIOMS)):
            errors.append(f"{d.name}: unpermitted axioms {extra}")
    if errors:
        raise ValueError("\n".join(errors))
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
            assert d.value_uses is not None
            for k in d.value_uses:
                if k in examples.decls:
                    if examples.decls[k].module == claim.module:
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


def check(lib: DeclIndex, examples: DeclIndex, root: Path = Path("."), *,
          require_landmarks: bool = False) -> list[str]:
    errors = source_problems(root)
    try:
        used = applications(lib, examples)
    except ValueError as e:
        return errors + str(e).splitlines()
    expected = {library.module_name(f) for f in clients(root)
                if is_application(library.module_name(f))}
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
    try:
        landmarks = load_landmarks(root / LANDMARKS, required=require_landmarks)
    except ValueError as e:
        return errors + [str(e)]
    for entry in landmarks:
        name = entry["decl"]
        clients_for_result = sorted(m.removeprefix(APPLICATIONS) for m in used if name in used[m])
        print(f"| `{name}` | {', '.join(clients_for_result)} |")
        if not clients_for_result:
            errors.append(f"{name}: needs a worked public application of this theorem")
    return errors


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="cmd", required=True)
    staging = sub.add_parser("stage")
    staging.add_argument("out", type=Path)
    staging.add_argument("--source", type=Path, default=Path("."))
    staging.add_argument("--historical", action="store_true",
                         help="allow older aggregate files to omit client modules")
    validate = sub.add_parser("check")
    validate.add_argument("index", type=Path)
    validate.add_argument("examples", type=Path)
    validate.add_argument("--require-landmarks", action="store_true")
    validate.add_argument("--revision", help="require both indexes to record this source revision")
    args = parser.parse_args()
    if args.cmd == "stage":
        try:
            print(stage(args.out, args.source, historical=args.historical))
        except (OSError, ValueError) as e:
            parser.exit(1, f"{e}\n")
        return 0
    try:
        lib, examples = DeclIndex.load(args.index), DeclIndex.load(args.examples)
        if args.revision:
            lib.require_revision(args.revision)
            examples.require_revision(args.revision)
        errors = check(lib, examples, require_landmarks=args.require_landmarks)
    except (OSError, ValueError) as e:
        parser.exit(1, f"{e}\n")
    for error in errors:
        print(error)
    return int(bool(errors))


if __name__ == "__main__":
    raise SystemExit(main())
