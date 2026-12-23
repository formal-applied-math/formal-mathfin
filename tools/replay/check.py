"""Focused, sequential Lean check inside a disposable verify image.

Mount only the candidate source tree at /trial (read only) and this script, Axioms.lean and
tools/verify/library.py next to one another in a trusted directory. Never run
a candidate lakefile. This does not check the aggregate library or the ledger.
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
import tempfile

if __package__:
    from tools.verify.library import imports, module_path
else:
    from library import imports, module_path

LIB = Path(".lake/build/lib/lean")
HELPER = Path(__file__).resolve().parent
# What Lean writes for one module.
PARTS = (".olean", ".olean.server", ".olean.private")
# They restate the library (pins, tags, imports) and prove nothing.
AGGREGATORS = {"MathFinLib", "MathFinLib.AxiomAudit", "MathFinLib.AxiomAuditGen", "MathFinLib.Blueprint",
               "MathFinLibTest", "MathFinLibExamples"}


def plan(trial: Path, image: Path, targets: list[str]) -> dict[str, bool]:
    """True means recompile. Reuse requires the entire import closure to agree."""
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
        order[mod] = (mod in targets or any(deps) or not cached.is_file()
                      or cached.read_bytes() != source
                      or not module_path(mod, image / LIB).with_suffix(".olean").is_file())
        active.remove(mod)
        return order[mod]

    for target in targets:
        visit(target)
    return order


@contextmanager
def one_lean(lock: Path | None):
    """Take the machine's one Lean slot for a single process, then let other work have it."""
    if lock is None:
        yield
        return
    with lock.open() as fd:
        fcntl.flock(fd, fcntl.LOCK_EX)
        yield


class Compiler:
    """The image's pinned Lean, its search path and the machine's one slot."""

    def __init__(self, image: Path, out: Path, lock: Path | None):
        toolchain = (image / "lean-toolchain").read_text().strip().replace("/", "--").replace(":", "---")
        toolchains = Path("/toolchains") if Path("/toolchains").exists() else Path("/root/.elan/toolchains")
        external = sorted((image / ".lake/packages").glob("*/" + str(LIB)))
        self.lean, self.out, self.lock = toolchains / toolchain / "bin/lean", out, lock
        self.env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [out, *external])))

    def run(self, *args, **options) -> subprocess.CompletedProcess:
        with one_lean(self.lock):
            return subprocess.run([str(self.lean), "-j1", *map(str, args)], env=self.env | options.pop("env", {}),
                                  **options)

    def compile(self, root: Path, source: Path, dest: Path, *flags: str, timeout: int = 300) -> int:
        return self.run("-DautoImplicit=false", "-DrelaxedAutoImplicit=false", *flags, "-R", root, "-o", dest,
                        source, cwd=root, timeout=timeout).returncode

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


def build(lean: Compiler, trial: Path, image: Path, order: dict[str, bool], *, lint: bool, place: bool) -> int:
    """Compile the changed modules. With ``place`` they replace the image's own."""
    for mod, rebuild in order.items():
        dest = module_path(mod, lean.out).with_suffix(".olean")
        dest.parent.mkdir(exist_ok=True, parents=True)
        if not rebuild:
            if place:
                continue
            original = module_path(mod, image / LIB)
            for path in original.parent.glob(original.stem + ".*"):
                if path.is_file():
                    (dest.parent / path.name).symlink_to(path)
            continue
        print("checking", mod, flush=True)
        if place:
            install(trial, image, mod)
        root = image if place else trial
        if rc := lean.compile(root, module_path(mod, root), dest,
                              *(["-Dweak.linter.mathlibStandardSet=true"] if lint else [])):
            return rc
    print("selected modules compiled", flush=True)
    return 0


def install(trial: Path, image: Path, mod: str) -> None:
    source = module_path(mod, image)
    source.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(module_path(mod, trial), source)


def adopt(trial: Path, image: Path, built: Path, modules: list[str], drafts: list[str], base: Path) -> None:
    """Take the compiled files of exactly these modules, and nothing else the build left behind.
    The image's own files for them move to ``base``."""
    for mod in [*modules, *drafts]:
        if mod not in drafts:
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


def client(lean: Compiler, name: str, source: str) -> bool:
    """Compile a client of the compiled library. A warning counts as an error."""
    path = lean.out / f"{name}.lean"
    path.write_text(source)
    return lean.compile(lean.out, path, path.with_suffix(".olean"), "-DwarningAsError=true", timeout=360) == 0


def snippet(trial: Path, entry: str) -> str:
    found = [e["code"]["lean"] for f in sorted((trial / "benchmarks").glob("*.json"))
             for e in json.loads(f.read_text()).get("theorems", []) if e["id"] == entry]
    if len(found) != 1:
        raise ValueError(f"expected a single benchmark for {entry}")
    return found[0]


def uses(lean: Compiler, trial: Path, consumers: list[Path]) -> int:
    for i, path in enumerate(consumers):
        print("checking independent downstream use", flush=True)
        if not client(lean, f"Client{i}", path.read_text()) or not lean.audit(trial, [f"Client{i}"], []):
            return 1
        print("independent downstream use passed", flush=True)
    return 0


def check(trial: Path, image: Path, targets: list[str], names: list[str], out: Path,
          entries: list[str], *, lint: bool = False, consumer: Path | list[Path] | None = None,
          stage: str | None = None, lock: Path | None = None, drafts: list[Path] | None = None) -> int:
    """Without a stage, compile the modules aside, audit the names and try the clients.

    A contribution goes through three stages. ``compile`` builds it in a container of its own, where
    its code may run, with everything else a model wrote: the drafts and the corpus entries. ``judge``
    and then ``use`` run in a second container that receives nothing but the compiled files. All
    verdicts come from there, and ``use`` elaborates only what the operator wrote."""
    consumers = [consumer] if isinstance(consumer, Path) else consumer or []
    drafts = drafts or []
    for path in (*consumers, *drafts):
        if imports(path.read_text()) != ["MathFinLib"]:
            raise ValueError("consumer must use only the public MathFinLib import")
    if stage == "use":
        if not consumers:
            raise ValueError("integration needs an independent use")
        return uses(Compiler(image, image / LIB, lock), trial, consumers)
    if stage and not entries:
        raise ValueError("integration needs corpus ids")
    if consumers:
        targets = list(dict.fromkeys([*targets, "MathFinLib"]))
    if stage and "chain_beyond_r3_indexed_permille" in json.loads(
            (trial / "ratchet.json").read_text())["baseline"]:
        targets = list(dict.fromkeys([*targets, "MathFinLibFrontier"]))
    order = plan(trial, image, targets)
    changed = [m for m in order if order[m]]
    print(f"closure {len(order)}, rebuild {len(changed)}", flush=True)
    lean = Compiler(image, image / LIB if stage else out, lock)
    written = {f"Draft{i}": source for i, source in enumerate(
        [*((p.name, p.read_text()) for p in drafts), *((e, snippet(trial, e)) for e in entries)])}
    if stage != "judge":
        if rc := build(lean, trial, image, order, lint=lint, place=bool(stage)):
            return rc
        if not stage and names and not lean.audit(trial, targets, names, image / LIB):
            return 1
        for name, (label, source) in written.items():
            print("checking snippet", label, flush=True)
            if not client(lean, name, source) or (not stage and not lean.audit(trial, [name], [])):
                return 1
        if not stage:
            return uses(lean, trial, consumers)
        with tarfile.open("/tmp/built.tar", "w") as archive:
            for path in (module_path(m, image / LIB).with_suffix(s) for m in (*changed, *written) for s in PARTS):
                if path.is_file():
                    archive.add(path, path.relative_to(image / LIB))
        return 0
    if not names:
        raise ValueError("integration needs declarations")
    base = Path("/tmp/base")
    adopt(trial, image, Path("/built"), changed, list(written), base)
    # The stock ledger's separate `lake env lean` runs see exactly this build.
    (image / "MathFinLib/.ledger-exec-check.lean").symlink_to(trial / "MathFinLib/.ledger-exec-check.lean")
    # The frontier states what nobody has proved yet, so its modules may contain `sorry`.
    if not lean.audit(trial, [m for m in changed if m.split(".")[0] != "MathFinLibFrontier"], names, base):
        return 1
    for name, (label, _) in written.items():
        print("judging snippet", label, flush=True)
        if not lean.audit(trial, [name], []):
            return 1
    for path, roots in (("/tmp/index.json", []), ("/tmp/frontier.json", ["MathFinLibFrontier"])):
        if not roots or roots[0] in targets:
            lean.run("--run", trial / "MathFinLibTools/Index.lean", path, "1", *roots, cwd=image, check=True,
                     timeout=600)
    Path("/tmp/rebuilt.json").write_text(json.dumps([m for m in changed if m.startswith("MathFinLib.")]))
    return 0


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


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modules", nargs="*")
    parser.add_argument("--lint", action="store_true")
    parser.add_argument("--stage", choices=("compile", "judge", "use"), help="use a disposable image's build")
    parser.add_argument("--consumer", type=Path, action="append",
                        help="independent file importing only MathFinLib, repeat for a batch")
    parser.add_argument("--draft", type=Path, action="append",
                        help="the same, written by a model")
    parser.add_argument("--axioms", nargs="+", default=[])
    parser.add_argument("--entry", action="append", default=[])
    parser.add_argument("--slot", type=Path, help="lock file shared with the machine's other Lean work")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        raise SystemExit(check(Path("/trial"), Path("/app"), args.modules, args.axioms,
                               Path(tmp), args.entry, lint=args.lint, consumer=args.consumer,
                               stage=args.stage, lock=args.slot, drafts=args.draft))
