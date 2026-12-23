"""Focused, sequential Lean check inside a disposable verify image.

Mount only the candidate source tree at /trial (read only) and this script and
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
import tempfile

if __package__:
    from tools.verify.library import imports, module_path
else:
    from library import imports, module_path

LIB = Path(".lake/build/lib/lean")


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


def check(trial: Path, image: Path, targets: list[str], names: list[str], out: Path,
          entries: list[str], *, lint: bool = False, consumer: Path | list[Path] | None = None,
          integrate: bool = False, lock: Path | None = None) -> int:
    def lean_run(command, **options):
        with one_lean(lock):
            return subprocess.run(command, **options)

    consumers = [consumer] if isinstance(consumer, Path) else consumer or []
    for path in consumers:
        if imports(path.read_text()) != ["MathFinLib"]:
            raise ValueError("consumer must use only the public MathFinLib import")
    if consumers:
        targets = list(dict.fromkeys([*targets, "MathFinLib"]))
    if integrate and "chain_beyond_r3_indexed_permille" in json.loads(
            (trial / "ratchet.json").read_text())["baseline"]:
        targets = list(dict.fromkeys([*targets, "MathFinLibFrontier"]))
    order = plan(trial, image, targets)
    print(f"closure {len(order)}, rebuild {sum(order.values())}", flush=True)
    if integrate:
        # Only inside the supervisor's fresh, named, disposable container. This lets the
        # stock ledger's separate lake env lean invocations see exactly this build.
        if not consumer or not names or not entries:
            raise ValueError("integration needs an independent use, declarations and corpus ids")
        out = image / LIB
        (image / "MathFinLib/.ledger-exec-check.lean").symlink_to(
            trial / "MathFinLib/.ledger-exec-check.lean")
    toolchain = (image / "lean-toolchain").read_text().strip().replace("/", "--").replace(":", "---")
    toolchains = Path("/toolchains") if Path("/toolchains").exists() else Path("/root/.elan/toolchains")
    lean = toolchains / toolchain / "bin/lean"
    external = sorted((image / ".lake/packages").glob("*/" + str(LIB)))
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [out, *external])))
    cmd = [str(lean), "-j1", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]
    build = cmd + (["-Dweak.linter.mathlibStandardSet=true"] if lint else [])
    for mod, rebuild in order.items():
        dest = module_path(mod, out).with_suffix(".olean")
        dest.parent.mkdir(exist_ok=True, parents=True)
        if not rebuild:
            if integrate:
                continue
            original = module_path(mod, image / LIB)
            for path in original.parent.glob(original.stem + ".*"):
                if path.is_file():
                    (dest.parent / path.name).symlink_to(path)
            continue
        print("checking", mod, flush=True)
        root = image if integrate else trial
        if integrate:
            src = module_path(mod, image)
            src.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(module_path(mod, trial), src)
        result = lean_run([*build, "-R", str(root), "-o", str(dest),
                           str(module_path(mod, root))], cwd=root, env=env, timeout=300)
        if result.returncode:
            return result.returncode
    print("selected modules compiled", flush=True)
    for path in consumers:
        print("checking independent downstream use", flush=True)
        result = lean_run([*cmd, "-DwarningAsError=true", str(path)],
                          cwd=out, env=env, timeout=360)
        if result.returncode:
            return result.returncode
        print("independent downstream use passed", flush=True)
    if names:
        probe = out / "Probe.lean"
        probe.write_text("".join(f"import {m}\n" for m in targets if m != "MathFinLibFrontier")
                         + "".join(f"#print axioms {name}\n" for name in names))
        r = lean_run([*cmd, str(probe)], cwd=out, env=env, timeout=360,
                     stdout=subprocess.PIPE, text=True)
        print(r.stdout, end="")
        if r.returncode:
            return r.returncode
        if not axioms_clean(r.stdout, names):
            print("Missing axiom report or nonstandard axioms")
            return 1
    for entry in entries:
        snippets = [e["code"]["lean"] for f in sorted((trial / "benchmarks").glob("*.json"))
                    for e in json.loads(f.read_text()).get("theorems", []) if e["id"] == entry]
        if len(snippets) != 1:
            raise ValueError(f"expected a single benchmark for {entry}")
        print("checking snippet", entry, flush=True)
        probe = out / "Snippet.lean"
        probe.write_text(snippets[0])
        result = lean_run([*cmd, "-DwarningAsError=true", str(probe)],
                          cwd=out, env=env, timeout=180)
        if result.returncode:
            return result.returncode
    if integrate:
        env["PATH"] = str(lean.parent) + os.pathsep + env["PATH"]
        (image / "scripts").mkdir(exist_ok=True)
        shutil.copyfile(trial / "scripts/replay-module.lean", image / "scripts/replay-module.lean")
        modules = [m for m in order if m.startswith("MathFinLib.") and order[m]]
        paths = b"".join((str(module_path(m)) + "\0").encode() for m in modules)
        lean_run(["bash", str(trial / "scripts/kernel-replay.sh")], cwd=image, env=env,
                 input=paths, check=True, timeout=900)
        lean_run([str(lean), "-j1", "--run", str(trial / "MathFinLibTools/Index.lean"),
                  "/tmp/index.json", "1"], cwd=image, env=env, check=True, timeout=600)
        if "MathFinLibFrontier" in targets:
            lean_run([str(lean), "-j1", "--run", str(trial / "MathFinLibTools/Index.lean"),
                      "/tmp/frontier.json", "1", "MathFinLibFrontier"],
                     cwd=image, env=env, check=True, timeout=600)
        Path("/tmp/rebuilt.json").write_text(json.dumps(modules))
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
    parser.add_argument("modules", nargs="+")
    parser.add_argument("--lint", action="store_true")
    parser.add_argument("--integrate", action="store_true", help="use a disposable image's build")
    parser.add_argument("--consumer", type=Path, action="append",
                        help="independent file importing only MathFinLib, repeat for a batch")
    parser.add_argument("--axioms", nargs="+", default=[])
    parser.add_argument("--entry", action="append", default=[])
    parser.add_argument("--slot", type=Path, help="lock file shared with the machine's other Lean work")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        raise SystemExit(check(Path("/trial"), Path("/app"), args.modules, args.axioms,
                               Path(tmp), args.entry, lint=args.lint, consumer=args.consumer,
                               integrate=args.integrate, lock=args.slot))
