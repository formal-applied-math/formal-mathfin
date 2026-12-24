"""Rebuild a contribution from its patch, in a clean clone and in pinned offline containers, and run CI's gates on it.

Nothing the agent touched takes part: not its checkout, its container or its compiled files. No model credential and no
GitHub write is involved, and no script of the contribution runs on this machine.
"""
from __future__ import annotations

import importlib.util
import io
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import tempfile
import uuid

from tools.verify import blueprint_issues as bi
from tools.verify.decl_diff import diff
from tools.verify.decl_index import DeclIndex
from tools.verify.downstream import PROVENANCE
from tools.verify.library import imports, module_name
from tools.verify.mathfinlib_index import cited_constants, declaration_index, strip_comments
from tools.verify.trunk_reach import Reach
from . import workspace
from .records import APPLICATIONS, SHARED, commands, loosened, preserved, untitled
from .slot import lean_slot, lock_file

HERE = Path(__file__).resolve().parent
# CLAUDE.md, Contributor attribution. The history-based test cannot see a new, uncommitted file.
MAINTAINER = "Raphael Coelho"
FRONTIER = "docs/blueprint_frontier.toml"
# The verifier writes these from the sources, the agent never. Each registry entry carries the corpus counts.
DERIVED = re.compile(r"verification_ledger\.json|MathFinLib/AxiomAuditGen\.lean|docs/blueprint(?:\.md|_nodes\.json)"
                     r"|docs/taxonomy\.toml|(?:Palomar/\w+/)?formalization\.yaml")
# The bibliography is closed. Without a network, an agent can only write a new entry from memory.
SOURCE = re.compile(r"MathFinLib(?:Test|Examples)?(?:/\w+)*\.lean|benchmarks/\w+\.json|README\.md|docs/[\w-]+\.md|"
                    + re.escape(FRONTIER))
CLIENTS = {APPLICATIONS: "MathFinLibExamples.lean", "MathFinLibTest/": "MathFinLibTest.lean"}
LEDGERS = ("MathFinLib.Blueprint", "MathFinLib.AxiomAudit")  # modules a result is recorded in, not proved in
PULL = 10**9  # the number of the pull request that does not exist yet
# The base's own ledger, held to the entries named on the command line.
ROWS = """
import sys
sys.path.insert(0, ".")
from tools.verify import ledger
names, sys.argv = set(sys.argv[1:]), ["ledger", "verify", "--stale", "--exec", "--timeout", "480"]
everything = ledger.classify
ledger.classify = lambda *a: [[r for r in rows if r[1] in names] for rows in everything(*a)]
sys.exit(ledger.main())
"""


class Rejected(ValueError):
    """The contribution failed a check. The reason and the log go back to the agent."""


def derived(path: str) -> bool:
    return bool(DERIVED.fullmatch(path))


def equipped() -> None:
    """Refuse to start under a Python that cannot run the last gate. The agent has no answer to that refusal."""
    if importlib.util.find_spec("pytest") is None:
        raise RuntimeError(f"Verifier unavailable: {sys.executable} has no pytest")


def scope(files: list[str]) -> list[str]:
    """The modules a contribution touches, if every file is one a contribution may change."""
    if foreign := [p for p in files if derived(p) or not SOURCE.fullmatch(p)]:
        raise Rejected("No contribution changes these files. Put them back as they are on the base, or delete them if "
                       "you added them: " + ", ".join(foreign))
    if not any(p.startswith(tuple(CLIENTS)) for p in files):
        raise Rejected(f"Missing a public use in {APPLICATIONS}")
    modules = [module_name(Path(p)) for p in files if p.endswith(".lean")]
    if not any(m.startswith("MathFinLib.") and m not in LEDGERS for m in modules):
        raise Rejected("Missing a library theorem")
    return modules


def snippets(text: str) -> dict[str, str]:
    data = json.loads(text)
    return {row["id"]: row["code"]["lean"] for row in (data["theorems"] if isinstance(data, dict) else data)}


def check_credit(path: str, before: str | None, after: str) -> None:
    """A new file names the maintainer on both header lines. An edited one keeps its lines and may gain that name."""
    def credit(text):
        header = text.partition("-/")[0] if text.lstrip().startswith("/-") else ""
        return re.findall(r"^(?:Copyright \(c\)|Authors?:).*", header, re.M)

    old, new = credit(before or ""), credit(after)
    if before is None:
        if len(new) != 2 or new[1] != "Authors: " + MAINTAINER or not re.fullmatch(
                rf"Copyright \(c\) [0-9]{{4}} {re.escape(MAINTAINER)}\. All rights reserved\.", new[0]):
            raise Rejected(f"Name {MAINTAINER} on both header lines of {path}. Do not copy the credit of a neighbour.")
    elif path == "MathFinLib.lean" and not old and not new:
        return  # it only imports, and names no author
    elif len(old) != 2 or not re.match(r"Authors: *\S", old[1]):
        raise Rejected(f"The credit of {path} is unclear on the base. The maintainer has to settle it first.")
    else:
        if MAINTAINER not in [name.strip() for name in old[1].removeprefix("Authors:").split(",")]:
            old[1] += ", " + MAINTAINER
        if new != old:
            raise Rejected(f"Keep the copyright line of {path} as it is, with this line below it: {old[1]}")


def protect(tree: Path, files: list[str], job: dict) -> None:
    """What the text of the change may not do, compared with the base in ``tree``'s history."""
    def base(path):
        done = subprocess.run(["git", "show", f"HEAD:{path}"], cwd=tree, capture_output=True, timeout=30)
        return done.stdout.decode() if done.returncode == 0 else None

    texts = {path: (base(path), (tree / path).read_text()) for path in files}
    if damaged := [p for p, (before, after) in texts.items() if before is not None
                   and (p in SHARED or p.startswith("benchmarks/"))
                   and not preserved(p, before, after, job, strip_comments)]:
        raise Rejected("Records that are not yours are missing, reordered or altered in " + ", ".join(damaged)
                       + ". Restore these files from the base and make only your own edits again.")
    for path, (before, after) in texts.items():
        if path.endswith(".lean"):
            check_credit(path, before, after)
            if before is None and path.startswith(APPLICATIONS) and (message := untitled(path, after)):
                raise Rejected(message)
            if message := commands(path, before or "", after, strip_comments):
                raise Rejected(message)
            if path == "MathFinLib/AxiomAudit.lean" and (names := loosened(before or "", after, strip_comments)):
                raise Rejected("Restore these axiom pins. Each allows the three standard axioms and no other: "
                               + ", ".join(names))
        elif path.startswith("benchmarks/"):
            old = snippets(before) if before is not None else {}
            for entry, text in snippets(after).items():
                if text != old.get(entry) and (
                        message := commands(f"entry {entry}", old.get(entry, ""), text, strip_comments)):
                    raise Rejected(message)


def check_warnings(changes: str, log: str) -> None:
    """Lean's warnings on lines of the contribution. Those of the base are not its fault."""
    path, added = None, {}
    for line in changes.splitlines():
        if line.startswith("+++ b/"):
            path = line[6:]
        elif path and (hunk := re.match(r"@@ -\S+ \+(\d+)(?:,(\d+))? @@", line)):
            start = int(hunk[1])
            added.setdefault(path, []).append(range(start, start + int(hunk[2] or "1")))
    found = [line for line in log.splitlines()
             if (m := re.match(r"(?:/app/|/trial/)?([^:]+\.lean):(\d+):\d+: warning(?:\([^)]*\))?:", line))
             and any(int(m[2]) in block for block in added.get(m[1], ()))]
    if found:
        raise Rejected("Resolve Lean warnings on changed lines:\n" + "\n".join(found[:12]))


def check_use(tree: Path, files: list[str], job: dict, known: set[str]) -> list[set[str]]:
    """What the public clients and the full entries cite. Each side cites a result, or else something new, and then
    ``check_reach`` settles it on the compiled index."""
    cwd = Path.cwd()
    try:  # the textual index reads the current folder, and remembers it
        os.chdir(tree)
        declaration_index.cache_clear()
        index = declaration_index()
    finally:
        declaration_index.cache_clear()
        os.chdir(cwd)
    clients, corpus = set(), set()
    for folder, aggregate in CLIENTS.items():
        listed = imports(strip_comments((tree / aggregate).read_text()))
        for path in (p for p in files if p.startswith(folder)):
            code = strip_comments((tree / path).read_text())
            if module_name(path) in listed and {"MathFinLib"} <= set(imports(code)) <= {"MathFinLib", PROVENANCE}:
                clients |= cited_constants(code, index)
    for path in (tree / "benchmarks").glob("*.json"):
        data = json.loads(path.read_text())
        for entry in data["theorems"] if isinstance(data, dict) else data:
            if entry["id"] in job["entries"] and entry["metadata"]["formalization_status"] == "full":
                corpus |= cited_constants(entry["code"]["lean"], index)
    for side, name in ((clients, "public client that its aggregate module lists"), (corpus, "`full` corpus entry")):
        if not side & set(job["results"]) and side <= known:
            raise Rejected(f"No {name} uses {', '.join(job['results'])}")
    return [clients, corpus]


def check_api(base: Path, candidate: Path, results: set[str], cited: set[str]) -> None:
    """Existing statements stay as they are. A new public declaration needs a user."""
    new = DeclIndex.load(candidate)
    added, removed, renamed, changed = diff(DeclIndex.load(base), new)
    # A private lemma made public is an addition. A public one renamed is a change to its callers.
    added = added + [n for o, n in renamed if o.private]
    moved = {d.name for d in removed if not d.private} | {n.name for _, n in changed if not n.private}
    moved.update(d.name for o, n in renamed if not o.private for d in (o, n))
    if moved - results:
        raise Rejected(f"Changed existing public declarations: {sorted(moved - results)}")
    names = {d.name for d in added if not d.private}
    users = new.used_by
    # A structure's fields come with the structure.
    if idle := sorted(n for n in names - results - cited if n.rpartition(".")[0] not in names
                      and not users.get(n, frozenset()) - {n}):
        raise Rejected(f"Nothing uses these new public declarations: {idle}. Use them, make them private or remove them")


def check_reach(base: Path, candidate: Path, results: set[str], sides: list[set[str]]) -> None:
    """A use may go through a new declaration, such as a corollary, whose proof uses the result."""
    old, new = DeclIndex.load(base).decls, DeclIndex.load(candidate).decls
    for side, name in zip(sides, ("worked application", "full corpus entry")):
        seen, todo = set(), set(side)
        while todo and not seen & results:
            seen.add(n := todo.pop())
            if n in new and n not in old:
                todo |= set(new[n].uses) - seen
        if not seen & results:
            raise Rejected(f"The {name} does not use {', '.join(sorted(results))}, directly or through a "
                           "new declaration proved from it")


def tags(source: str) -> dict[str, str]:
    """Each blueprint tag with its text."""
    blocks = re.split(r'(?m)^(?=attribute \[blueprint ")', source)[1:]
    return {re.match(r'attribute \[blueprint "([^"]+)"', b)[1]: b for b in blocks}


def check_labels(old: set[str], now: set[str], own: set[str]) -> None:
    """The issue names the new nodes. More landmarks on the map are the maintainer's choice."""
    for found, rule in ((old - now, "Put these blueprint nodes back"),
                        (now - old - own, "Remove these blueprint tags, which the issue does not name, and "
                         "name their results in the text of a node it does")):
        if found:
            raise Rejected(f"{rule}: {', '.join(sorted(found))}")


def check_nodes(before: list[dict], after: list[dict], job: dict, index: Path) -> None:
    """Hold the exported blueprint to Lean: the nodes name the results, and each new link is a real dependency."""
    old, nodes, decls = {n["label"]: n for n in before}, {n["label"]: n for n in after}, DeclIndex.load(index)
    reach = Reach(decls)
    if wrong := [k for k in job["labels"] if nodes[k]["name"] not in job["results"]]:
        raise Rejected(f"Lean reads another declaration behind these blueprint nodes: {', '.join(wrong)}")
    if unproved := [k for k, n in nodes.items() if not n["leanOk"] and old.get(k, n | dict(leanOk=True))["leanOk"]]:
        raise Rejected(f"These blueprint nodes rest on a `sorry`: {', '.join(unproved)}")
    for label, node in nodes.items():
        kept = old.get(label, {})
        for dep in sorted(set(node["uses"]) - set(kept.get("uses", ()) if kept.get("name") == node["name"] else ())):
            target = nodes.get(dep, {}).get("name")
            if target and target not in decls.decls:
                continue  # Upstream. The index holds only the library, and the exporter read the proof itself.
            if not target or target == node["name"] or target not in reach.closure(node["name"]):
                raise Rejected(f"The blueprint says {label} uses {dep}, but {node['name']} does not depend on {target}. "
                               "Remove the link. Do not add a step to the proof for its sake.")


def blocks(raw: str) -> dict[str, tuple[dict, str]]:
    """Each node of an export with its own text."""
    read, gap, found, at = json.JSONDecoder().raw_decode, re.compile(r"[\s,]*"), {}, raw.index("[") + 1
    while raw[at := gap.match(raw, at).end()] != "]":
        node, end = read(raw, at)
        found[node["label"]], at = (node, raw[at:end]), end
    return found


def exported(raw: str, before: str) -> str:
    """Lean's export with the paths of CI's own checkout. An unchanged node keeps its place and its text."""
    raw = re.sub(r'"file":\s*"/app/', '"file":\n  "/home/runner/work/mathfinlib/mathfinlib/', raw)
    old, new = blocks(before), blocks(raw)
    order = [k for k in old if k in new] + [k for k in new if k not in old]
    return "[" + ",\n ".join(old[k][1] if k in old and old[k][0] == new[k][0] else new[k][1] for k in order) + "]\n"


def links(issue: int, job: dict, whole: bool) -> str:
    """The two lines that connect a pull request to its nodes and its issue."""
    return f"Blueprint: {', '.join(job['labels'] or job['advances'])}\n\n{'closes' if whole else 'part of'} #{issue}\n"


def problems(report: str) -> set[str]:
    """What ``blueprint_issues check`` holds against a tree. A run without its last line has judged nothing."""
    lines = report.splitlines()
    if not lines or not lines[-1].startswith("blueprint ↔ issues:"):
        raise RuntimeError("Verifier unavailable: the check of the blueprint against the issues did not finish")
    return {x for x in lines[:-1] if not x.startswith("note (")}


def client(names: list[str]) -> str:
    """A use of each result from outside the library. Only the ``alias`` leaves a constant for the audit to read."""
    return "import MathFinLib\n\nnoncomputable section\n\n" + "".join(
        f"alias use{i} := {n}\nexample := @{n}\n" for i, n in enumerate(names))


def assemble(job: dict, issues: Path, out: Path, patch: bytes) -> bytes:
    """The verified change with every generated file, as one patch against the base. ``out`` keeps the log and the
    index of the candidate."""
    equipped()
    index, fresh = Path(job["context"]) / "decl-index.json", out / "candidate-index.json"
    log = out / "checks.log"
    with tempfile.TemporaryDirectory(dir=out) as tmp, log.open("wb") as stream:
        tree, built, used = (Path(tmp) / x for x in ("tree", "built", "client"))
        used.mkdir()
        (used / "Client.lean").write_text(client(job["results"]))

        def run(*cmd, capture=False, data=None, timeout=120, setup=False, ok=(0,), cwd=tree, env=None):
            """Into the log, or back to the caller. A captured output reaches the log only when the command fails."""
            stream.write(("+ " + " ".join(map(str, cmd)) + "\n").encode())
            stream.flush()
            done = subprocess.run([str(x) for x in cmd], cwd=cwd, input=data, env=env, stderr=stream,
                                  stdout=subprocess.PIPE if capture else stream, timeout=timeout)
            if done.returncode not in ok:
                stream.write(done.stdout or b"")
                if setup or done.returncode in (125, 126, 127, 137, 143):  # Docker's own, killed, out of memory
                    raise RuntimeError(f"Verifier unavailable: {' '.join(map(str, cmd[:3]))} ({done.returncode})")
                raise Rejected(f"Failed: {' '.join(map(str, cmd[:5]))}")
            return done.stdout

        def gate(tool, *args, **kw):
            return run(sys.executable, "-B", "-m", tool, *args, **kw)

        def git(*args):
            return run("git", *args, capture=True).decode()

        def disagree(*args, **kw):
            said = gate("tools.verify.blueprint_issues", "check", "--branch", *args, capture=True, ok=(0, 1), **kw)
            stream.write(said)
            return problems(said.decode())

        run("git", "clone", "--quiet", "--shared", "--no-checkout", workspace.REPO, tree, cwd=tmp, setup=True)
        run("git", "checkout", "--quiet", "--detach", job["base"], setup=True)
        run("git", "apply", "--index", "--whitespace=error", "-", data=patch)
        files = git("diff", "--cached", "--no-renames", "--name-only", "-z").split("\0")[:-1]
        modules = scope(files)
        if odd := [f for f in files if (tree / f).is_symlink() or not (tree / f).is_file()]:
            raise Rejected(f"A contribution only adds and edits regular files. Restore {', '.join(odd)}")
        protect(tree, files, job)
        changes = git("diff", "--cached", "--no-renames", "--unified=0", "--", "*.lean")
        submitted = git("write-tree").strip()
        sides = check_use(tree, files, job, set(DeclIndex.load(index).decls))
        nodes = tree / bi.NODES_JSON
        before = nodes.read_text()
        check_labels(set(blocks(before)), set(tags((tree / "MathFinLib/Blueprint.lean").read_text())),
                     set(job["labels"]))
        gate("tools.verify.axiom_audit_gen", "--write")
        gate("tools.formalization_yaml", "--write")
        said = gate("tools.verify.ledger", "status", capture=True, ok=(0, 1)).decode()
        stale = re.findall(r"^\s+(?:STALE|MISSING)\s+\S+\s+(\S+)$", said, re.M)
        if len(stale) != sum(int(n) for n in re.findall(r"\b(?:stale|missing): (\d+)", said)):
            raise RuntimeError("Verifier unavailable: the ledger's list of stale entries is not readable")

        name = "mathfin-proof-" + uuid.uuid4().hex[:14]
        judge = ["docker", "exec", name]

        def container(name, *mounts):
            helpers = ((HERE / "check.py", "/helper/check.py"), (HERE / "Axioms.lean", "/helper/Axioms.lean"),
                       (HERE.parent / "verify/library.py", "/helper/library.py"), (lock_file(), "/slot"), (tree, "/trial"))
            run("docker", "run", "--rm", "-d", "--name", name, "--pull=never", "--network=none", "--cap-drop=ALL",
                "--security-opt=no-new-privileges", "--cpus=2", "--memory=6g", "--pids-limit=256", "--entrypoint=sleep",
                *(x for source, dest in (*helpers, *mounts) for x in ("-v", f"{source}:{dest}:ro")),
                workspace.image(job["base"]), "5h", setup=True)

        def check(name, stage, *args):
            run("docker", "exec", name, "python3", "/helper/check.py", stage, *args, timeout=9000)

        # Every application imports the umbrella. Rebuilding the unchanged ones is left to CI.
        targets = ["--modules", *dict.fromkeys([*(m for m in modules if m != "MathFinLibExamples"), "MathFinLib",
                                                "MathFinLibTest", *LEDGERS, "MathFinLib.AxiomAuditGen"]),
                   "--entries", *job["entries"]]
        container(name + "-build")
        try:
            check(name + "-build", "compile", *targets)
            archive = run("docker", "exec", name + "-build", "cat", "/tmp/built.tar", capture=True)
        finally:
            run("docker", "stop", "--timeout", "2", name + "-build", setup=True)
        with tarfile.open(fileobj=io.BytesIO(archive)) as files_built:
            files_built.extractall(built, filter="data")
        stream.flush()
        check_warnings(changes, log.read_text(errors="replace"))
        container(name, (used, "/client"), (built, "/built"))
        try:
            check(name, "judge", *targets, "--axioms", *job["results"])
            fresh.write_bytes(run(*judge, "cat", "/tmp/index.json", capture=True))
            (Path(tmp) / "frontier.json").write_bytes(run(*judge, "cat", "/tmp/frontier.json", capture=True))
            gate("tools.verify.decl_index", "check-frontier", Path(tmp) / "frontier.json")
            gate("tools.verify.decl_diff", index, fresh)
            check_api(index, fresh, set(job["results"]), set().union(*sides))
            check_reach(index, fresh, set(job["results"]), sides)
            with lean_slot():
                raw = run(*judge, "lake", "env", "lean", "-j1", "--run", "/trial/MathFinLibTools/Blueprint.lean",
                          "MathFinLib.Blueprint", capture=True, timeout=900).decode()
            check(name, "use")
            raw = exported(raw, before)
            check_nodes(json.loads(before), json.loads(raw), job, fresh)
            nodes.write_text(raw)
            run(sys.executable, "-B", "tools/blueprint_render.py")
            gate("tools.verify.decl_index", "check", fresh)
            try:
                gate("tools.verify.ratchet", "check", "--index", fresh)
            except Rejected:
                gate("tools.verify.decl_index", "report", fresh)  # names what the counts only count
                raise
            env = {k: v for k, v in os.environ.items() if k != "LEDGER_EXEC_LOCAL"} | dict(LEDGER_EXEC_CONTAINER=name)
            # The entries the agent wrote elaborate last, after every other verdict has left the container.
            for part in (sorted(set(stale) - set(job["entries"])), sorted(set(stale) & set(job["entries"]))):
                for i in range(0, len(part), 3):  # a few for each turn with the Lean slot
                    with lean_slot():
                        run(sys.executable, "-B", "-c", ROWS, *part[i:i + 3], timeout=1500, env=env)
            gate("tools.verify.ledger", "status")
        finally:
            run("docker", "stop", "--timeout", "2", name, setup=True)
        gate("tools.formalization_yaml", "--check")
        gate("pytest", "tests/", "-q", "--tb=short", timeout=600)

        # The issues are today's and the base is older, so the base alone may already disagree with them.
        listed = json.loads(issues.read_text())
        linked = Path(tmp) / "issues.json"
        pull = dict(number=PULL, title="", state="open", is_pr=True, body=links(job["issue"], job, True))
        linked.write_text(json.dumps([*listed, pull]))
        if found := disagree("--pr", PULL, "--issues", linked):
            workspace.snapshot(job["base"], Path(tmp) / "untouched")
            if added := found - disagree("--issues", issues, cwd=Path(tmp) / "untouched"):
                raise Rejected("The blueprint and the issues disagree:\n" + "\n".join(sorted(added)))
        run("git", "add", "-u")
        run("git", "diff", "--cached", "--check")
        written = git("diff", "--cached", "--no-renames", "--name-only", "-z", submitted).split("\0")[:-1]
        if source := [p for p in written if not derived(p)]:
            raise RuntimeError(f"Verifier unavailable: a gate changed {', '.join(source)}")
        return run("git", "diff", "--cached", "--binary", "--full-index", capture=True)
