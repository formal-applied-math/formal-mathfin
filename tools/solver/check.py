"""Compile and judge a contribution inside disposable containers of the verify image.

``compile`` builds the changed modules and the new corpus entries in a container of their own, because compiling can run
their code. ``judge`` runs in a second container that receives nothing but the compiled files, and reads them as data.
``use`` then compiles, in that second container, a client that the verifier wrote. Every verdict comes from there.

The candidate's sources are mounted read-only at /trial. This script, Axioms.lean and tools/verify/library.py lie next to
one another in /helper. No Lake file of the candidate runs.
"""
from __future__ import annotations

import argparse
from contextlib import contextmanager
import fcntl
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tarfile

if __package__:
    from tools.verify.library import imports, module_path
else:
    from library import imports, module_path

LIB = Path(".lake/build/lib/lean")
HELPER = Path(__file__).resolve().parent
PARTS = (".olean", ".olean.server", ".olean.private")  # what Lean writes for one module
# They restate the library (pins, tags, imports) and prove nothing.
AGGREGATORS = {"MathFinLib", "MathFinLib.AxiomAudit", "MathFinLib.AxiomAuditGen", "MathFinLib.Blueprint",
               "MathFinLibTest", "MathFinLibExamples"}
FRONTIER = "MathFinLibFrontier"  # states what nobody has proved yet, so its modules may contain `sorry`


def plan(trial: Path, image: Path, targets: list[str]) -> dict[str, bool]:
    """The import closure in order. True means compile. Reuse needs the entire closure below to agree."""
    for name in ("lean-toolchain", "lake-manifest.json"):
        if (trial / name).read_bytes() != (image / name).read_bytes():
            raise ValueError(f"pin mismatch: {name}")
    order: dict[str, bool] = {}
    active = set()

    def visit(mod: str) -> bool:
        if mod in active:
            raise ValueError(f"cyclic import: {mod}")
        if mod in order:
            return order[mod]
        if not all(s.isidentifier() for s in mod.split(".")) or not mod.startswith("MathFin"):
            raise ValueError(f"invalid module: {mod}")
        active.add(mod)
        source = module_path(mod, trial).read_bytes()
        deps = [visit(m) for m in imports(source.decode()) if m.startswith("MathFin")]
        cached = module_path(mod, image)
        order[mod] = (mod in targets or any(deps) or not cached.is_file() or cached.read_bytes() != source
                      or not module_path(mod, image / LIB).with_suffix(".olean").is_file())
        active.remove(mod)
        return order[mod]

    for target in targets:
        visit(target)
    return order


@contextmanager
def one_lean(lock: Path):
    """Take the machine's one Lean slot for a single process, then let other work have it."""
    with lock.open() as fd:
        fcntl.flock(fd, fcntl.LOCK_EX)
        yield


class Compiler:
    """The image's pinned Lean over the image's compiled library, one process at a time."""

    def __init__(self, image: Path, lock: Path):
        toolchain = (image / "lean-toolchain").read_text().strip().replace("/", "--").replace(":", "---")
        packages = sorted((image / ".lake/packages").glob("*/" + str(LIB)))
        self.lean, self.out, self.lock = Path("/root/.elan/toolchains") / toolchain / "bin/lean", image / LIB, lock
        self.env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [self.out, *packages])))

    def run(self, *args, **options) -> subprocess.CompletedProcess:
        with one_lean(self.lock):
            return subprocess.run([str(self.lean), "-j1", *map(str, args)], env=self.env | options.pop("env", {}),
                                  **options)

    def compile(self, root: Path, source: Path, dest: Path, *flags: str) -> bool:
        return self.run("-DautoImplicit=false", "-DrelaxedAutoImplicit=false", *flags, "-R", root, "-o", dest, source,
                        cwd=root, timeout=360).returncode == 0

    def client(self, name: str, source: str) -> bool:
        """Compile a file that uses the library. A warning counts as an error."""
        path = self.out / f"{name}.lean"
        path.write_text(source)
        return self.compile(self.out, path, path.with_suffix(".olean"), "-DwarningAsError=true")

    def audit(self, trial: Path, modules: list[str], names: list[str], base: Path | None = None) -> bool:
        """Judge compiled files as data. The kernel checks each proof again, then a separate
        program lists the axioms and refuses a module that would run code when it is imported, unless
        its version under ``base`` did too. Neither runs any code from the modules."""
        replayed = [m for m in modules if m not in AGGREGATORS]
        for mod in replayed:
            done = self.run(trial / "scripts/replay-module.lean", env={"MATHFINLIB_REPLAY_MODULE": mod},
                            stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, text=True, timeout=300)
            if done.returncode or done.stdout.strip() != f"Kernel accepted {mod}":
                print(f"The kernel does not accept {mod}\n{done.stdout}")
                return False
        done = self.run("--run", HELPER / "Axioms.lean", base or "/nonexistent", *replayed, "--bare",
                        *(m for m in modules if m in AGGREGATORS), "--", *names, stdout=subprocess.PIPE,
                        text=True, timeout=600)
        print(done.stdout, end="", flush=True)
        if done.returncode or not axioms_clean(done.stdout, names):
            print("Missing axiom report or nonstandard axioms")
            return False
        print(f"the kernel accepts {len(replayed)} modules", flush=True)
        return True


def axioms_clean(output: str, names: list[str]) -> bool:
    """Require one report for each requested declaration, including axiom-free proofs."""
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for name in names:
        reports = re.findall(r"^'" + re.escape(name) +
                             r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
                             output, re.M)
        if len(reports) != 1 or not {x.strip() for x in reports[0].split(",") if x.strip()} <= allowed:
            return False
    return True


def install(trial: Path, image: Path, mod: str) -> Path:
    source = module_path(mod, image)
    source.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(module_path(mod, trial), source)
    return source


def adopt(trial: Path, image: Path, built: Path, modules: list[str], entries: list[str], base: Path) -> None:
    """Take the compiled files of exactly these modules, and nothing else the build left behind.
    The image's own files for them move to ``base``."""
    for mod in [*modules, *entries]:
        if mod not in entries:
            install(trial, image, mod)
        dest, kept = module_path(mod, image / LIB), module_path(mod, base)
        dest.parent.mkdir(parents=True, exist_ok=True)
        kept.parent.mkdir(parents=True, exist_ok=True)
        for suffix in PARTS:
            if dest.with_suffix(suffix).exists():
                shutil.move(dest.with_suffix(suffix), kept.with_suffix(suffix))
            part = module_path(mod, built).with_suffix(suffix)
            if part.is_symlink() or (suffix == ".olean" and not part.is_file()):
                raise ValueError(f"no compiled file for {mod}")
            if part.is_file():
                shutil.copyfile(part, dest.with_suffix(suffix))


def snippet(trial: Path, entry: str) -> str:
    found = [e["code"]["lean"] for f in sorted((trial / "benchmarks").glob("*.json"))
             for e in json.loads(f.read_text()).get("theorems", []) if e["id"] == entry]
    if len(found) != 1:
        raise ValueError(f"expected a single corpus entry {entry}")
    return found[0]


def compile_stage(lean: Compiler, trial: Path, image: Path, changed: list[str], entries: dict[str, str]) -> bool:
    for mod in changed:
        print("compiling", mod, flush=True)
        dest = module_path(mod, lean.out).with_suffix(".olean")
        dest.parent.mkdir(exist_ok=True, parents=True)
        if not lean.compile(image, install(trial, image, mod), dest, "-Dweak.linter.mathlibStandardSet=true"):
            return False
    for name, entry in entries.items():
        print("compiling entry", entry, flush=True)
        if not lean.client(name, snippet(trial, entry)):
            return False
    with tarfile.open("/tmp/built.tar", "w") as archive:
        for path in (module_path(m, lean.out).with_suffix(s) for m in (*changed, *entries) for s in PARTS):
            if path.is_file():
                archive.add(path, path.relative_to(lean.out))
    return True


def judge_stage(lean: Compiler, trial: Path, image: Path, changed: list[str], entries: dict[str, str],
                names: list[str]) -> bool:
    base = Path("/tmp/base")
    adopt(trial, image, Path("/built"), changed, list(entries), base)
    # The ledger's own `lake env lean` runs see exactly this build.
    (image / "MathFinLib/.ledger-exec-check.lean").symlink_to(trial / "MathFinLib/.ledger-exec-check.lean")
    if not lean.audit(trial, [m for m in changed if m.split(".")[0] != FRONTIER], names, base):
        return False
    for name, entry in entries.items():
        print("judging entry", entry, flush=True)
        if not lean.audit(trial, [name], []):
            return False
    for path, roots in (("/tmp/index.json", []), ("/tmp/frontier.json", [FRONTIER])):
        lean.run("--run", trial / "MathFinLibTools/Index.lean", path, "1", *roots, cwd=image, check=True, timeout=600)
    return True


def use_stage(lean: Compiler, trial: Path, source: str) -> bool:
    if imports(source) != ["MathFinLib"]:
        raise ValueError("The client must use only the public MathFinLib import")
    return lean.client("Client", source) and lean.audit(trial, ["Client"], [])


def main() -> int:
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("stage", choices=("compile", "judge", "use"))
    cli.add_argument("--modules", nargs="*", default=[])
    cli.add_argument("--entries", nargs="*", default=[])
    cli.add_argument("--axioms", nargs="*", default=[])
    args = cli.parse_args()
    trial, image = Path("/trial"), Path("/app")
    lean = Compiler(image, Path("/slot"))
    if args.stage == "use":
        return not use_stage(lean, trial, Path("/client/Client.lean").read_text())
    order = plan(trial, image, [*args.modules, FRONTIER])
    changed = [m for m in order if order[m]]
    print(f"{len(order)} modules in the closure, {len(changed)} to compile", flush=True)
    entries = {f"Entry{i}": e for i, e in enumerate(args.entries)}
    if args.stage == "compile":
        return not compile_stage(lean, trial, image, changed, entries)
    return not judge_stage(lean, trial, image, changed, entries, args.axioms)


if __name__ == "__main__":
    raise SystemExit(main())
