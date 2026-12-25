"""Hold a change to everything CI will ask of it, and to the rules in ``verifier.py``, and name every fault at once.

This is no judge. It runs over the library the agent compiled, so that it takes minutes. The pull request's own build
decides: it starts from main's compiled files, on another machine, under a workflow no contribution can change.
"""
from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time
import uuid

from tools.verify import blueprint_issues as bi
from tools.verify.decl_index import DeclIndex
from . import workspace
from .records import derived
from .verifier import (PULL, REVIEW, Rejected, blocks, check_api, check_extra, check_labels, check_nodes, check_reach, check_use,
                       check_warnings, exported, links, noted, problems, protect, recount, scope, snippets, tags)

BOX = "mathfin-box"  # Python, Git and pytest. Lean and the library are mounted into it
TARGETS = ("MathFinLib", "MathFinLibExamples", "MathFinLibTest", "mathfinlib_index", "blueprint_export")
# What to do about a count that rose. The ratchet itself only gives its name and two numbers.
ADVICE = {
    "private_mathlib_shaped": "a private lemma speaks of Mathlib's objects alone. Cite the lemma of Mathlib that states it, write "
                              "its step or two where it is used, or give a real fact a public name in the general module it belongs "
                              "to, with a user",
    "duplicate_statements": "two theorems state the same thing. Keep the one in the more general module and use it",
    "blueprint_islands": "a tagged node has no link to the rest of the map. Use a tagged object in it, or prove and tag one theorem "
                         "that ties it to one and is worth knowing for itself",
    "corpus_off_blueprint": "nothing tagged is under the proof of a corpus entry. Let the entry cite the tagged declaration. If it "
                            "cannot, as a counterexample cannot, tag the definition that it shares with the issue's own node",
    "pricing_names_unclassified": "a public definition has Price, Premium, Quote or Value in its name, and only the maintainer lists "
                                  "such names. Choose another name, or state the price through what the library has",
    "price_entries_off_trunk": "a corpus entry uses a price formula and never reaches Market.price. Tie it with the theorem that "
                               "identifies the formula with the price",
    "chain_beyond_r3_permille": "new statements mention only new objects. State them with the library's own definitions",
    "chain_beyond_r3_indexed_permille": "new statements mention only new objects. State them with the library's own definitions",
    "underscore_binders": "a public theorem has a hypothesis its proof never uses. Drop the hypothesis",
    "long_files": "a module has more than 1500 lines. Split it by subject",
    "layer_violations": "a module imports against the order of the layers in tools/verify/layers.py. Move the shared part down",
}
ROWS = "tests/test_ledger.py::test_every_benchmark_entry_has_a_ledger_row"  # the pull request's build writes them


def lean_home() -> Path:
    """The pinned toolchain itself. elan would want to write beside it."""
    pin = (workspace.REPO / "lean-toolchain").read_text().strip().replace("/", "--").replace(":", "---")
    return Path.home() / ".elan/toolchains" / pin


def box(name: str, *mounts: str) -> None:
    """A container with no network and no credentials, over the library this machine has compiled."""
    subprocess.run(["docker", "run", "-d", "--init", "--name", name, "--pull=never", "--network=none", "--cap-drop=ALL",
                    "--cap-add=DAC_OVERRIDE", "--cap-add=FOWNER", "--security-opt=no-new-privileges", "--memory=14g",
                    "--pids-limit=1024", "--entrypoint=sleep",
                    *(x for m in (*mounts, f"{lean_home()}:/lean:ro", f"{workspace.REPO}/.lake:/app/.lake")
                      for x in ("-v", m)), BOX, "infinity"], check=True, stdout=subprocess.DEVNULL, timeout=300)
    subprocess.run(["docker", "exec", name, "git", "config", "--global", "--add", "safe.directory", "*"], check=True,
                   timeout=60)


def warnings(log: str) -> str:
    """Lake puts the word before the place, and Lean after it."""
    return re.sub(r"(?m)^warning: (\S+\.lean:\d+:\d+): ", r"\1: warning: ", log)


def each(found: list[str], tasks) -> None:
    """Side by side, and the refusals of all of them."""
    def one(task):
        mine = []
        with noted(mine):
            task()
        return mine
    with ThreadPoolExecutor() as pool:
        found.extend(m for part in pool.map(one, tasks) for m in part)


def counted(gate, fresh: Path) -> None:
    """The ratchet, with the names behind each count that rose and what to do about it."""
    try:
        gate("tools.verify.ratchet", "check", "--index", fresh)
    except Rejected as e:
        rose = re.findall(r"(?m)^ratchet: (\w+): (\d+ > baseline \d+)", str(e))
        if not rose:
            raise
        listed = gate("tools.verify.decl_index", "report", fresh).decode() + gate(
            "tools.verify.trunk_reach", fresh, "--list").decode()
        raise Rejected("Counts that may only fall have risen: " + ", ".join(k for k, _ in rose) + "\n" + "\n".join(
            f"- {k}, {n}: {ADVICE.get(k, 'see tools/verify/ratchet.py')}" for k, n in rose) + f"\n\n{listed[-5000:]}") from e


def compiled(job: dict, index: Path, fresh: Path, before: str, after: str, sides: list[set[str]], codes: dict[str, str],
             folder: str, lean, gate) -> list:
    """The rules that need the compiled library. The agent holds its change to the same ones, with ``preview.py``."""
    def entries():
        for i, entry in enumerate(codes):
            lean("lake", "env", "lean", "-DwarningAsError=true", f"{folder}/Entry{i}.lean",
                 says=f"The corpus entry {entry} does not compile without a warning")
    return [lambda: check_api(index, fresh, set(job["results"]), set().union(*sides)),
            lambda: check_reach(index, fresh, set(job["results"]), sides),
            lambda: check_nodes(json.loads(before), json.loads(after), job, fresh),
            lambda: check_extra(json.loads(before), json.loads(after), job, fresh, gate),
            lambda: gate("tools.verify.decl_index", "check", fresh), lambda: counted(gate, fresh), entries,
            lambda: lean("lake", "lint", says="Lean's linter objects", timeout=1200)]


def written(tree: Path, files: list[str], job: dict) -> dict[str, str]:
    """The Lean text of the corpus entries this change adds or proves again."""
    return {k: v for p in files if p.startswith("benchmarks/") for k, v in snippets((tree / p).read_text()).items()
            if k in job["entries"]}


def assemble(job: dict, issues: Path, out: Path, patch: bytes) -> bytes:
    """The change with every generated file, as one patch against the base."""
    index, fresh = Path(job["context"]) / "decl-index.json", out / "candidate-index.json"
    log, found = out / "checks.log", []
    name = "mathfin-gates-" + uuid.uuid4().hex[:10]
    with tempfile.TemporaryDirectory(dir=out, ignore_cleanup_errors=True) as tmp, log.open("ab", buffering=0) as stream:
        tree, made = Path(tmp) / "tree", Path(tmp) / "made"
        made.mkdir()
        made.chmod(0o777)

        def run(*cmd, data=None, timeout=900, cwd=tree, ok=(0,), says=""):
            began = time.time()
            done = subprocess.run([str(x) for x in cmd], cwd=cwd, input=data, capture_output=True, timeout=timeout)
            with (out / "steps.log").open("a") as steps:
                words = cmd[cmd.index("-") + 1:] if cmd[0] == "docker" else cmd[1:]
                steps.write(f"{time.time() - began:6.0f} s  {' '.join(map(str, words))[:90]}\n")
            if done.returncode not in ok:
                said = (done.stdout + done.stderr).decode(errors="replace").strip()
                stream.write(f"+ {' '.join(map(str, cmd[:9]))}\n{said}\n".encode())
                raise Rejected(f"{says or 'Failed: ' + ' '.join(map(str, cmd[:6]))}\n{said[-3500:]}")
            return done.stdout

        def gate(tool, *args, **kw):
            return run(sys.executable, "-B", "-m", tool, *args, **kw)

        def git(*args):
            return subprocess.run(["git", *args], cwd=tree, check=True, capture_output=True, timeout=300).stdout.decode()

        def lean(*args, says, **kw):
            return run("docker", "exec", "-w", "/app", name, "bash", "-c", 'umask 0; PATH=/lean/bin:$PATH exec "$@"', "-",
                       *args, says=says, **kw)

        def disagree(*args, cwd=tree):
            return problems(gate("tools.verify.blueprint_issues", "check", "--branch", *args, ok=(0, 1), cwd=cwd).decode())

        # The text. Without these, nothing of the change is run.
        subprocess.run(["git", "clone", "--quiet", "--shared", "--no-checkout", workspace.REPO, tree], check=True, timeout=300)
        git("checkout", "--quiet", "--detach", job["base"])
        run("git", "apply", "--index", "--whitespace=error", "-", data=patch)
        files = git("diff", "--cached", "--no-renames", "--name-only", "-z").split("\0")[:-1]
        scope(files)
        if odd := [f for f in files if (tree / f).is_symlink() or not (tree / f).is_file()]:
            raise Rejected(f"A contribution only adds and edits regular files. Restore {', '.join(odd)}")
        protect(tree, files, job)
        changes = git("diff", "--cached", "--no-renames", "--unified=0", "--", "*.lean")
        submitted = git("write-tree").strip()
        nodes = tree / bi.NODES_JSON
        before, sides = nodes.read_text(), []
        with noted(found):
            sides += check_use(tree, files, job, set(DeclIndex.load(index).decls))
        with noted(found):
            check_labels(set(blocks(before)), set(tags((tree / "MathFinLib/Blueprint.lean").read_text())),
                         set(job["labels"]))
        gate("tools.verify.axiom_audit_gen", "--write")
        gate("tools.formalization_yaml", "--write")
        recount(tree)

        # The compiled library.
        (tree / ".lake").mkdir()
        codes = written(tree, files, job)
        for i, code in enumerate(codes.values()):
            (made / f"Entry{i}.lean").write_text(code)
        box(name, f"{tree}:/app:ro", f"{made}:/made")
        try:
            said = lean("bash", "-c", f"lake build {' '.join(TARGETS)} 2>&1", says="The library does not build with this change", timeout=2400).decode()
            stream.write(said.encode())
            with noted(found):
                check_warnings(changes, warnings(said))
            raw = []
            each(found, [lambda: lean("lake", "env", "/app/.lake/build/bin/mathfinlib_index", "/made/index.json", "2",
                                      says="The declaration index cannot be read"),
                         lambda: raw.append(lean("lake", "env", "/app/.lake/build/bin/blueprint_export", "MathFinLib.Blueprint",
                                                 says="The blueprint cannot be read").decode())])
            if not raw or not (made / "index.json").is_file():
                raise Rejected("\n\n".join(found))
            shutil.copyfile(made / "index.json", fresh)
            raw = exported(raw[0], before)
            nodes.write_text(raw)
            run(sys.executable, "-B", "tools/blueprint_render.py")

            def agree():
                linked = Path(tmp) / "issues.json"
                pull = dict(number=PULL, title="", state="open", is_pr=True, body=links(job["issue"], job, True))
                linked.write_text(json.dumps([*json.loads(issues.read_text()), pull]))
                if new := disagree("--pr", PULL, "--issues", linked):
                    workspace.snapshot(job["base"], Path(tmp) / "untouched")
                    if added := new - disagree("--issues", issues, cwd=Path(tmp) / "untouched"):
                        raise Rejected("The blueprint and the issues disagree:\n" + "\n".join(sorted(added)))

            each(found, [*compiled(job, index, fresh, before, raw, sides, codes, "/made", lean, gate), agree,
                         lambda: gate("pytest", "tests/", "-q", "--tb=short", "-p", "no:cacheprovider", "--deselect", REVIEW,
                                      "--deselect", ROWS, says="The library's own tests fail")])
        finally:
            subprocess.run(["docker", "rm", "-f", name], capture_output=True, timeout=120)
        gate("tools.formalization_yaml", "--check")
        # Whether the library is due for a values review is the maintainer's to settle. CI still holds the merge to it.
        if b"1 failed" in gate("pytest", REVIEW, "-q", "--tb=line", "-p", "no:cacheprovider", ok=(0, 1)):
            workspace.write(out / "review-due", b"")
        if found:
            raise Rejected("\n\n".join(found))
        git("add", "-u")
        run("git", "diff", "--cached", "--check")
        moved = git("diff", "--cached", "--no-renames", "--name-only", "-z", submitted).split("\0")[:-1]
        if source := [p for p in moved if not derived(p) and p != "README.md"]:
            raise RuntimeError(f"A gate changed {', '.join(source)}")
        return subprocess.run(["git", "diff", "--cached", "--binary", "--full-index"], cwd=tree, check=True,
                              capture_output=True, timeout=300).stdout
