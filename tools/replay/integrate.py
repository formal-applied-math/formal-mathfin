"""Independently assemble a source patch in a disposable clone and a pinned offline image."""
from __future__ import annotations

import io
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import tempfile
import tomllib
import uuid

from . import author, interactive, reach, research, reuse
from .records import APPLICATIONS, SHARED, commands, loosened, preserved, untitled
from tools.verify import blueprint_issues as bi
from tools.verify.decl_diff import diff
from tools.verify.decl_index import DeclIndex
from tools.verify.library import imports, module_name
from tools.verify.downstream import PROVENANCE
from tools.verify.mathfinlib_index import cited_theorems, declaration_index, strip_comments
from tools.verify.proof_obligation import check_edges

PY = [sys.executable, "-B", "-m"]
# CLAUDE.md, Contributor attribution. Keep aligned with tests/test_attribution.py.
MAINTAINER = "Raphael Coelho"
DERIVED = {"verification_ledger.json", "MathFinLib/AxiomAuditGen.lean",
           "docs/blueprint.md", "docs/blueprint_nodes.json", "formalization.yaml",
           "docs/taxonomy.toml"}
PALOMAR = r"Palomar/\w+/formalization\.yaml"  # one for each registry entry, and each carries the corpus counts
# A review can ask for the general lemma in the module where it belongs, for its older instances
# and for a worked application. A fixed list of files would make such a finding impossible to meet.
# The bibliography stays closed. Without a network, an author can only write a new entry from memory.
SOURCE = (r"MathFinLib(?:Test|Examples)?(?:/\w+)*\.lean|benchmarks/\w+\.json|README\.md"
          r"|docs/[\w-]+\.md|docs/references\.bib")
LIBRARY = r"MathFinLib/(?:\w+/)+\w+\.lean"
APPLICATION = r"MathFinLibExamples/Applications/\w+\.lean"
INDEX = "MathFinLibExamples.lean"
HEADLESS = {"MathFinLib.lean"}  # it only imports, and names no author
CLIENTS = {"MathFinLibExamples/Applications/": INDEX,
           "MathFinLibTest/": "MathFinLibTest.lean"}
MODULES = 4  # library modules beyond the assignment
NAMES = 4    # public declarations beyond the assignment
ROWS = 40    # corpus entries one private check verifies again
# The base's own ledger, held to the entries named on the command line.
ROWS_ONLY = """
import sys
sys.path.insert(0, ".")
from tools.verify import ledger
names, sys.argv = set(sys.argv[1:]), ["ledger", "verify", "--stale", "--exec", "--timeout", "480"]
everything = ledger.classify
ledger.classify = lambda *a: [[r for r in rows if r[1] in names] for rows in everything(*a)]
sys.exit(ledger.main())
"""


class Rejected(ValueError):
    """A proposed source tree failed a check."""


def check_warnings(diff_text: str, log: str) -> None:
    """Fail on diagnostics on authored Lean lines without inheriting baseline warnings."""
    path = None
    added = {}
    for line in diff_text.splitlines():
        if line.startswith("+++ b/"):
            path = line[6:]
        hunk = re.match(r"^@@ -\d+(?:,\d+)? \+(\d+)(?:,(\d+))? @@", line)
        if path and hunk:
            start, size = int(hunk[1]), int(hunk[2] or "1")
            added.setdefault(path, []).append(range(start, start + size))
    found = []
    for line in log.splitlines():
        match = re.match(r"^(?:/app/|/trial/)?([^:]+\.lean):(\d+):\d+: warning(?:\([^)]*\))?:", line)
        if match and any(int(match[2]) in block for block in added.get(match[1], ())):
            found.append(line)
    if found:
        raise Rejected("Resolve Lean warnings on changed lines:\n" + "\n".join(found[:12]))


class Damaged(Rejected):
    """Preserve the submission, but start any repair with intact shared files."""

    def __init__(self, paths: list[str], retained: bytes):
        self.retained = retained
        super().__init__("Missing, reordered or altered unrelated records. Restored the base "
                         "copies of " + ", ".join(paths) + ". Reapply only the assigned edits "
                         "to these files. Preserve every unrelated record and its order.")


def check_credit(path: str, before: str | None, after: str, contributor: str | None) -> None:
    """The history-based attribution test cannot yet see a new, uncommitted file."""
    def credit(text):
        header = text.partition("-/")[0] if text.lstrip().startswith("/-") else ""
        return re.findall(r"^(?:Copyright \(c\)|Authors?:).*", header, re.M)

    actual = credit(after)
    if path in HEADLESS and not credit(before or "") and not actual:
        return
    if before is not None:
        expected = credit(before)
        if contributor == MAINTAINER:
            if (len(expected) != 2 or not expected[0].startswith("Copyright (c) ")
                    or not expected[1].startswith("Authors: ") or not expected[1].removeprefix("Authors: ").strip()):
                raise Rejected(f"Ambiguous existing credit in {path}. Refer it to the maintainer.")
            if MAINTAINER not in [name.strip() for name in expected[1].removeprefix("Authors: ").split(",")]:
                expected[1] += ", " + MAINTAINER
                if expected != actual:
                    raise Rejected(f"Keep the original copyright in {path} and append only the "
                                   f"maintainer to Authors. Expected {expected[1]}")
        if expected != actual:
            raise Rejected(f"Restore the original credit in {path}. Refer changes to the maintainer.")
    elif contributor:
        if (len(actual) != 2 or actual[1] != "Authors: " + contributor or not re.fullmatch(
                r"Copyright \(c\) [0-9]{4} " + re.escape(contributor) + r"\. All rights reserved\.",
                actual[0])):
            raise Rejected(f"Use the declared contributor on both header lines of {path}: "
                           f"{contributor}. Do not infer credit from a neighbouring module.")


def snippets(text: str) -> dict[str, str]:
    data = json.loads(text)
    return {row["id"]: row["code"]["lean"] for row in (data["theorems"] if isinstance(data, dict) else data)}


def protect_records(tree: Path, files: list[str], job: dict) -> None:
    """Operate on the disposable clone's index, never on a user or author worktree."""
    def git(*args):
        return subprocess.check_output(["git", *args], cwd=tree, timeout=30)

    damaged = []
    tracked = set(git("ls-tree", "-r", "--name-only", "HEAD", "--", *files).decode().splitlines())
    for path in files:
        if path not in tracked or (path not in SHARED and not path.startswith("benchmarks/")):
            continue
        if not preserved(path, git("show", "HEAD:" + path).decode(), (tree / path).read_text(), job,
                         strip_comments):
            damaged.append(path)
    if damaged:
        keep = [p for p in files if p not in damaged]
        patch = git("diff", "--cached", "--binary", "--full-index", "--", *keep) if keep else b""
        raise Damaged(damaged, patch)
    for path in files:
        if path.endswith(".lean"):
            before = git("show", "HEAD:" + path).decode() if path in tracked else None
            after = (tree / path).read_text()
            check_credit(path, before, after, job.get("contributor"))
            if before is None and path.startswith(APPLICATIONS) and (message := untitled(path, after)):
                raise Rejected(message)
            if message := commands(path, before or "", after, strip_comments):
                raise Rejected(message)
            if path == "MathFinLib/AxiomAudit.lean" and (names := loosened(before or "", after,
                                                                                    strip_comments)):
                raise Rejected("Restore these axiom pins. Each allows the three standard axioms and no "
                               "other: " + ", ".join(names))
        elif path.startswith("benchmarks/"):
            old = snippets(git("show", "HEAD:" + path).decode()) if path in tracked else {}
            for entry, text in snippets((tree / path).read_text()).items():
                if text != old.get(entry) and (message := commands(f"entry {entry}", old.get(entry, ""), text,
                                                                   strip_comments)):
                    raise Rejected(message)


class Busy(RuntimeError):
    """Another local Lean job is using the only slot."""


class ScopeError(ValueError):
    """An edit no contribution makes, to a tool, a gate or a pin. It stops the job for the operator."""


def derived(path: str) -> bool:
    """Generated from the sources. The verifier writes these, never the author."""
    return path in DERIVED or bool(re.fullmatch(PALOMAR, path))


def widened(files: list[str], job: dict) -> list[str]:
    """Edits beyond the assigned files: existing library modules, new applications and their index."""
    extra = sorted(set(files) - set(job["files"]))
    if foreign := [p for p in extra if not derived(p) and not re.fullmatch(SOURCE, p)]:
        raise ScopeError(f"Unassigned edits: {foreign}")
    known = set(subprocess.check_output(
        ["git", "ls-tree", "-r", "--name-only", job["base"], "--", *extra], cwd=author.REPO,
        text=True, timeout=30).splitlines()) if extra else set()
    stray = [p for p in extra if p != INDEX
             and not (re.fullmatch(LIBRARY, p) and p in known)
             and not (re.fullmatch(APPLICATION, p) and p not in known)]
    if stray:
        raise Rejected("Edits outside the limits. Put these files back as they are on the base, or "
                       "delete them if you added them: " + ", ".join(stray))
    return extra


def validate(files: list[str], job: dict) -> list[str]:
    if not files:
        raise ScopeError("No edits")
    extra = [p for p in widened(files, job) if p.startswith("MathFinLib/")]
    if len(extra) > MODULES:
        raise Rejected(f"Edits to {len(extra)} library modules beyond the assignment, at most {MODULES}: "
                       + ", ".join(extra))
    modules = []
    for path in files:
        if derived(path) or not (re.fullmatch(SOURCE, path) or path in job.get("records", ())):
            raise ScopeError(f"Not a contribution source: {path}")
        if path.endswith(".lean"):
            modules.append(module_name(Path(path)))
    if not any(p.startswith(tuple(CLIENTS)) for p in files):
        raise Rejected("Missing a public use in MathFinLibExamples/Applications/")
    if not any(m.startswith("MathFinLib.") and m not in
               {"MathFinLib.Blueprint", "MathFinLib.AxiomAudit"} for m in modules):
        raise Rejected("Missing library theorem")
    return modules


def check_api(base: Path, candidate: Path, allowed: list[str], target: str | None = None,
              cited: set[str] = frozenset(), limit: int = NAMES) -> list[str]:
    """Existing statements stay as they are. A new public declaration needs a user, not a permit."""
    new = DeclIndex.load(candidate)
    added, removed, renamed, changed = diff(DeclIndex.load(base), new)
    # A private lemma made public is an addition. A public one renamed is a change to its callers.
    added = added + [n for o, n in renamed if o.private]
    moved = {d.name for d in removed if not d.private}
    moved.update(d.name for o, n in renamed if not o.private for d in (o, n))
    moved.update(n.name for _, n in changed if not n.private)
    if moved - set(allowed):
        raise Rejected(f"Changed existing public declarations: {sorted(moved - set(allowed))}")
    names = {d.name for d in added if not d.private}
    # A structure's fields come with the structure.
    extra = sorted(n for n in names - set(allowed) if n.rpartition(".")[0] not in names)
    users = new.used_by
    idle = [n for n in extra if n not in cited and not users.get(n, frozenset()) - {n}]
    if idle:
        raise Rejected(f"Nothing uses these new public declarations: {idle}. Use them, make them "
                       "private or remove them")
    if len(extra) > limit:
        raise Rejected(f"{len(extra)} public declarations beyond the assignment, at most {limit}: {extra}")
    if target and target not in ({d.name for d in added if not d.private} |
                                  {d.name for _, d in changed if not d.private}):
        raise Rejected(f"No new or strengthened statement for {target}")
    return extra


def check_use(tree: Path, files: list[str], consumer: Path, job: dict,
              known: set[str] | None = None) -> tuple[set[str], list[set[str]]]:
    """The theorems the frozen consumer tests, and what the clients and the full entries cite.

    Both must cite a tested theorem. With the base's ``known`` names, a citation of something new is
    enough here, and ``check_reach`` settles it on the compiled index.
    """
    # The repository's textual resolver caches the current checkout. Use one index per tree.
    cwd = Path.cwd()
    try:
        os.chdir(tree)
        declaration_index.cache_clear()
        index = declaration_index()
    finally:
        declaration_index.cache_clear()
        os.chdir(cwd)
    clients, corpus = set(), set()
    for folder, aggregate in CLIENTS.items():
        for f in (f for f in files if f.startswith(folder)):
            suite = imports(strip_comments((tree / aggregate).read_text()))
            code = strip_comments((tree / f).read_text())
            if module_name(f) in suite and {"MathFinLib"} <= set(imports(code)) <= {"MathFinLib", PROVENANCE}:
                clients.update(cited_theorems(code, index))
    for path in (tree / "benchmarks").glob("*.json"):
        data = json.loads(path.read_text())
        for entry in data["theorems"] if isinstance(data, dict) else data:
            if entry["id"] in job["entries"] and entry["metadata"]["formalization_status"] == "full":
                corpus.update(cited_theorems(entry["code"]["lean"], index))
    code = re.sub(r"(?m)^\s*#.*$", "", consumer.read_text())
    tested = cited_theorems(code, index) & set(job["axioms"])
    if "research" in job:
        tested &= {job["research"]["target"]}
    direct = tested & clients & corpus
    if not direct and (known is None or not tested or any(
            not side & tested and side <= known for side in (clients, corpus))):
        raise Rejected("No assigned theorem is used by the consumer, a public client listed in its "
                       "aggregate module and a full entry")
    return direct or tested, [clients, corpus]


def check_reach(base: Path, candidate: Path, tested: set[str], sides: list[set[str]]) -> None:
    """A use may go through a new declaration, such as a corollary, whose proof uses the result."""
    old, new = DeclIndex.load(base).decls, DeclIndex.load(candidate).decls
    for side, name in zip(sides, ("worked application", "full corpus entry")):
        seen, todo = set(), set(side)
        while todo and not seen & tested:
            seen.add(n := todo.pop())
            if n in new and n not in old:
                todo |= set(new[n].uses) - seen
        if not seen & tested:
            raise Rejected(f"The {name} does not use {', '.join(sorted(tested))}, directly or through a "
                           "new declaration proved from it")


def tags(source: str) -> dict[str, str]:
    """Each blueprint tag with its text, so that an edited one is exported again."""
    blocks = re.split(r'(?m)^(?=attribute \[blueprint ")', source)[1:]
    return {re.match(r'attribute \[blueprint "([^"]+)"', b)[1]: b for b in blocks}


def node_records(raw: str) -> dict[str, str]:
    """Preserve Lean's serialization of untouched nodes."""
    rows = {}
    decoder = json.JSONDecoder()
    for match in re.finditer(r'(?m)^(?:\[| )(\{)', raw):
        start = match.start(1)
        node, end = decoder.raw_decode(raw, start)
        rows[node["label"]] = raw[start:end]
    if len(rows) != len(json.loads(raw)):
        raise Rejected("Duplicate or unreadable blueprint export")
    return rows


def check_labels(old: set[str], now: set[str], assigned: set[str]) -> None:
    """The assignment names the new nodes. More landmarks on the map are the maintainer's choice."""
    for found, rule in ((old - now, "Put these blueprint nodes back"),
                        (assigned - now, "Tag the assigned blueprint nodes"),
                        (now - old - assigned, "Remove these blueprint tags, which nobody assigned, and "
                         "name their results in the text of an assigned node")):
        if found:
            raise Rejected(f"{rule}: {', '.join(sorted(found))}")


def merge_nodes(base: str, export: str, required: set[str]) -> str:
    rows, changes = node_records(base), node_records(export)
    if set(changes) != required:
        raise Rejected("Fresh export does not cover the assigned labels")
    # The direct interpreter can omit the source path. Use the canonical checkout
    # prefix only for the actual module reported by the exporter.
    for label, raw in changes.items():
        node = json.loads(raw)
        if not node["leanOk"] or not node["module"].startswith("MathFinLib."):
            raise Rejected(f"Not a proved library label: {label}")
        path = "/home/runner/work/mathfinlib/mathfinlib/" + node["module"].replace(".", "/")
        rows[label] = raw[:raw.index('"file":')] + '"file":\n  ' + json.dumps(path + ".lean") + "}"
    return "[" + ",\n ".join(rows.values()) + "]\n"


def landmarks(text: str, before: list[dict], after: list[dict], jobs: list[dict]) -> str:
    """Follow a verified replacement of the same landmark in the same module.

    Only the assigned baseline-to-target transition can move a name. Require
    one literal occurrence and compare the entire parsed taxonomy afterwards.
    """
    old = {n["label"]: n for n in before}
    new = {n["label"]: n for n in after}
    names = {n["name"] for n in after}
    expected = tomllib.loads(text)
    cells = [cell["landmarks"] for cell in expected.get("cell", []) if "landmarks" in cell]
    for job in jobs:
        mode = job.get("research")
        if not mode:
            continue
        source, target = mode["baseline"], mode["target"]
        if source in names:
            continue
        locations = [c for c in cells if source in c]
        if not locations:
            continue
        labels = [k for k, n in old.items() if n["name"] == source]
        if (len(labels) != 1 or len(locations) != 1 or text.count(json.dumps(source)) != 1
                or any(target in c for c in cells)):
            raise Rejected("Ambiguous taxonomy landmark. Refer to the maintainer")
        label = labels[0]
        node = new.get(label, {})
        if (label not in job["labels"] or node.get("name") != target or not node.get("leanOk")
                or node["module"] != old[label]["module"] or target not in job["axioms"]
                or target not in job["api"]):
            raise Rejected("Taxonomy movement exceeds the verified assignment")
        cell = locations[0]
        cell[cell.index(source)] = target
        text = text.replace(json.dumps(source), json.dumps(target, ensure_ascii=False))
    if tomllib.loads(text) != expected:
        raise Rejected("Unexpected structural change to the taxonomy")
    return text


def problems(report: str) -> set[str]:
    """What ``blueprint_issues check`` holds against a tree. A run without its last line has judged nothing."""
    lines = report.splitlines()
    if not lines or not lines[-1].startswith("blueprint ↔ issues:"):
        raise RuntimeError("Verifier unavailable: the check of the blueprint against the issues did not finish")
    return {x for x in lines[:-1] if not x.startswith(("note (", "Preview with proposed PR links"))}


def equipped() -> None:
    """Refuse to start under a Python that cannot run the last gate. The author has no answer to that refusal."""
    if importlib.util.find_spec("pytest") is None:
        raise RuntimeError(f"Verifier unavailable: {sys.executable} has no pytest")


def assemble(job: dict, root: Path, out: Path, patch: bytes, *,
             members: list[tuple[Path, dict]] | None = None) -> bytes:
    """No model credentials, GitHub writes, or candidate-supplied build scripts."""
    equipped()
    context = Path(job["context"])
    index = context / "decl-index.json"
    log = out / "checks.log"
    image = job["image"]
    with tempfile.TemporaryDirectory(dir=out) as tmp, log.open("wb") as stream:
        tree = Path(tmp) / "tree"

        def run(cmd, *, data=None, timeout=120, capture=False, env=None, setup=False, ok=(0,), cwd=None):
            stream.write(("+ " + " ".join(map(str, cmd)) + "\n").encode())
            stream.flush()
            p = subprocess.run(cmd, cwd=cwd or (tree if tree.exists() else tmp), input=data, env=env,
                               stdout=subprocess.PIPE if capture else stream, stderr=stream,
                               timeout=timeout)
            if p.returncode not in ok:
                if setup or p.returncode in (125, 126, 127, 137, 143):
                    raise RuntimeError(f"Verifier unavailable: {cmd[:3]} ({p.returncode})")
                raise Rejected(f"Failed: {' '.join(map(str,cmd[:5]))}")
            return p.stdout

        def gate(tool, *args, **kw):
            return run([*PY, "tools." + tool, *args], **kw)

        def lean(cmd, **kw):
            """Hold the machine's Lean slot for this step alone. A long queue defers the job."""
            try:
                with (interactive.WaitBudget(interactive.SLOT_WAIT, lambda: False).active(),
                      interactive.lean_slot()):
                    return run(cmd, **kw)
            except interactive.SlotBusy as e:
                raise Busy(str(e)) from e

        run(["git", "clone", "--quiet", "--shared", "--no-checkout", author.REPO, tree], setup=True)
        run(["git", "checkout", "--quiet", "--detach", job["base"]], setup=True)
        paths = run(["git", "apply", "--numstat", "-z", "-"], data=patch, capture=True)
        files = [x.split("\t", 2)[2] for x in paths.decode().split("\0") if x]
        targets = validate(files, job)
        run(["git", "apply", "--index", "--whitespace=error", "-"], data=patch)
        staged = run(["git", "diff", "--cached", "--no-renames", "--name-only", "-z"], capture=True)
        if set(staged.decode().split("\0")[:-1]) != set(files) or any(
                (tree / f).is_symlink() or not (tree / f).is_file() for f in files):
            raise ScopeError("Only additions and modifications of regular source files are allowed")
        protect_records(tree, files, job)
        changed = run(["git", "diff", "--cached", "--no-renames", "--unified=0", "--", "*.lean"],
                      capture=True).decode()
        submitted = run(["git", "write-tree"], capture=True).decode().strip()
        # Keep scopes, notation and even accidental helper declarations in one
        # client's proof from reaching another. Each file gets its own Lean run.
        clients, written = Path(tmp) / "clients", Path(tmp) / "drafts"
        clients.mkdir()
        written.mkdir()
        tasks = members or [(root, job)]
        required, cited, known = [], set(), set(DeclIndex.load(index).decls)
        for i, (source, item) in enumerate(tasks):
            if item["base"] != job["base"] or item["image"] != image:
                raise Rejected("Inconsistent verification pins")
            original = source / "Consumer.lean"
            own = [p for p in files if not members or p in item["files"]]
            tested, sides = check_use(tree, own, original, item, known)
            required.append((set(item["labels"]), tested, sides))
            cited.update(*sides)
            mode = item.get("research", {})
            target = mode.get("target")
            code = (research.audited_consumer(original, target, same_inputs=mode.get("same_inputs", False))
                    if target else original.read_text())
            (clients / f"Use{i}.lean").write_text(code)
            if members and item.get("research", {}).get("challenge"):
                challenge = (source / "challenge/proof.lean").read_text()
                (written / f"Challenge{i}.lean").write_text(
                    challenge + research.proof_audit(research.LEMMA, target))
        gate("verify.axiom_audit_gen", "--write")
        gate("formalization_yaml", "--write")
        raw = (tree / bi.NODES_JSON).read_text()
        old = node_records(raw)
        before = tags(run(["git", "show", "HEAD:MathFinLib/Blueprint.lean"], capture=True).decode())
        now = tags((tree / "MathFinLib/Blueprint.lean").read_text())
        labels = set(job["labels"])
        check_labels(set(old), set(now), labels)
        labels.update(k for k, text in now.items() if before.get(k) != text)
        counts = gate("verify.ledger", "status", capture=True, ok=(0, 1)).decode()
        rows = sum(int(n) for n in re.findall(r"\b(?:stale|missing): (\d+)", counts))
        limit = job.get("rows", ROWS) * len(tasks)
        if rows > limit:
            raise Rejected(f"{rows} corpus entries would have to be verified again, more than the {limit} a "
                           "private check covers. Put the change in a module that less depends on")
        try:
            with interactive.lean_slot():
                pass
        except interactive.SlotBusy as e:
            raise Busy(str(e)) from e
        name = "mathfin-proof-" + uuid.uuid4().hex[:14]
        # What a model wrote compiles where nothing is judged. What only the operator or the base wrote
        # may elaborate next to the verdicts.
        drafts = [x for f in sorted(written.iterdir()) for x in ("--draft", "/drafts/" + f.name)]
        drafts += [x for e in job["entries"] for x in ("--entry", e)]
        waiting = re.findall(r"^\s+(?:STALE|MISSING)\s+\S+\s+(\S+)$", counts, re.M)
        if len(waiting) != rows:
            raise RuntimeError("The ledger's list of stale entries is not readable")
        corpus = [f for f in files if f.startswith("benchmarks/")]
        tracked = set(run(["git", "ls-tree", "-r", "--name-only", "HEAD"], capture=True).decode().splitlines())
        previous = {k: v for f in corpus if f in tracked for k, v in
                    snippets(run(["git", "show", "HEAD:" + f], capture=True).decode()).items()}
        authored = {e for f in corpus for e, text in snippets((tree / f).read_text()).items()
                    if text != previous.get(e)}

        def container(name, *mounts):
            run(["docker", "run", "--rm", "-d", "--name", name, "--pull=never", "--network=none",
                 "--cap-drop=ALL", "--security-opt=no-new-privileges", "--cpus=2", "--memory=6g",
                 "--pids-limit=256", "--entrypoint=sleep", "-v", f"{tree}:/trial:ro",
                 *(x for source, dest in (*interactive.helpers(), *mounts) for x in ("-v", f"{source}:{dest}:ro")),
                 "-v", f"{interactive.lock_file()}:/slot:ro", image, "5h"], setup=True)

        def checker(name, stage, *args):
            run(["docker", "exec", name, "python3", "/helper/check.py", "--slot", "/slot", "--stage", stage,
                 *args], timeout=9000)

        # Every application imports the umbrella. Rebuilding the unchanged ones is left to CI.
        mods = list(dict.fromkeys([*(m for m in targets if m != "MathFinLibExamples"),
                                   "MathFinLib", "MathFinLibTest",
                                   "MathFinLib.Blueprint", "MathFinLib.AxiomAudit",
                                   "MathFinLib.AxiomAuditGen"]))
        # Compiling a module can run its code. That happens in a container that judges nothing and
        # does not hold the assigned use. Only its compiled files go on, to a fresh container.
        built = Path(tmp) / "built"
        container(name + "-build", (written, "/drafts"))
        try:
            checker(name + "-build", "compile", "--lint", *mods, *drafts)
            archive = run(["docker", "exec", name + "-build", "cat", "/tmp/built.tar"], capture=True)
        finally:
            run(["docker", "stop", "--timeout", "2", name + "-build"], timeout=30, setup=True)
        with tarfile.open(fileobj=io.BytesIO(archive)) as files_built:
            files_built.extractall(built, filter="data")
        del archive
        stream.flush()
        check_warnings(changed, log.read_text(errors="replace"))
        docker = ["docker", "exec", name]
        container(name, (clients, "/clients"), (written, "/drafts"), (built, "/built"),
                  (author.REPO / "MathFinLibTools/Blueprint.lean", "/helper/Blueprint.lean"))
        try:
            checker(name, "judge", *mods, *drafts, "--axioms", *job["axioms"])
            fresh = out / "candidate-index.json"
            fresh.write_bytes(run([*docker, "cat", "/tmp/index.json"], capture=True))
            if "chain_beyond_r3_indexed_permille" in json.loads(
                    (tree / "ratchet.json").read_text())["baseline"]:
                frontier = out / "frontier-index.json"
                frontier.write_bytes(run([*docker, "cat", "/tmp/frontier.json"], capture=True))
                gate("verify.decl_index", "check-frontier", frontier)
            gate("verify.decl_diff", index, fresh)
            for _, item in tasks:
                public = check_api(index, fresh, job["api"], item.get("research", {}).get("target"),
                                   cited, job.get("names", NAMES) * len(tasks))
            for _, tested, sides in required:
                check_reach(index, fresh, tested, sides)
            rebuilt = set(json.loads(run([*docker, "cat", "/tmp/rebuilt.json"], capture=True)))
            labels.update(k for k, v in old.items() if json.loads(v)["module"] in rebuilt)
            result = lean([*docker, "lake", "env", "lean", "-j1", "--run", "/helper/Blueprint.lean",
                           "MathFinLib.Blueprint", *sorted(labels)], capture=True, timeout=900)
            (out / "nodes.json").write_bytes(result)
            checker(name, "use", *(x for f in sorted(clients.iterdir()) for x in ("--consumer", "/clients/" + f.name)))
            for assigned, tested, _ in required:
                if assigned and not any(n["label"] in assigned and n["name"] in tested
                           for n in json.loads(result)):
                    raise Rejected("The assigned blueprint does not name the tested result")
            merged = merge_nodes(raw, result.decode(), labels)
            try:
                check_edges(json.loads(raw), json.loads(merged), labels, fresh)
            except ValueError as e:
                raise Rejected(str(e)) from e
            (tree / bi.NODES_JSON).write_text(merged)
            taxonomy = tree / "docs/taxonomy.toml"
            if taxonomy.exists():
                original = taxonomy.read_text()
                updated = landmarks(original, json.loads(raw), json.loads(merged),
                                    [item for _, item in tasks])
                if updated != original:
                    taxonomy.write_text(updated)
            run([sys.executable, "-B", "tools/blueprint_render.py"])
            gate("verify.decl_index", "check", fresh)
            try:
                gate("verify.ratchet", "check", "--index", fresh)
            except Rejected:
                stream.write((reuse.diagnostics(fresh, files) + "\n").encode())
                stream.write((reach.explain(tree, job, fresh) + "\n").encode())
                raise
            env = dict(os.environ, LEDGER_EXEC_CONTAINER=name)
            env.pop("LEDGER_EXEC_LOCAL", None)
            # The entries the author wrote elaborate last, after every other verdict has left the container.
            for part in (sorted(set(waiting) - authored), sorted(set(waiting) & authored)):
                for i in range(0, len(part), 3):  # a few entries for each turn with the Lean slot
                    lean([sys.executable, "-B", "-c", ROWS_ONLY, *part[i:i + 3]], timeout=1500, env=env)
            gate("verify.ledger", "status")
        finally:
            run(["docker", "stop", "--timeout", "2", name], timeout=30, setup=True)
        gate("formalization_yaml", "--check")
        run([*PY, "pytest", "tests/", "-q", "--tb=short"], timeout=600)
        body = "Blueprint: " + ", ".join(sorted(job.get("advances", job["labels"]))) + "\n"
        (out / "proposal.md").write_text(body)
        # The trusted controller supplies preview mode even when the base predates it.
        env = dict(os.environ, PYTHONPATH=str(author.REPO))
        links = [sys.executable, "-P", "-B", "-m", "tools.verify.blueprint_issues", "check", "--branch",
                 "--issues", root / "issues.json"]
        found = run([*links, "--proposed-pr", out / "proposal.md"], env=env, capture=True, ok=(0, 1)).decode()
        stream.write(found.encode())
        if problems(found):
            # The issues are today's and the base is older, so the base alone may already disagree with them.
            author.snapshot(job["base"], Path(tmp) / "untouched")
            before = run(links, env=env, capture=True, ok=(0, 1), cwd=Path(tmp) / "untouched").decode()
            if added := problems(found) - problems(before):
                raise Rejected("The blueprint and the issues disagree:\n" + "\n".join(sorted(added)))
        run(["git", "add", "-u"])
        run(["git", "diff", "--cached", "--check"])
        regenerated = run(["git", "diff", "--cached", "--no-renames", "--name-only", "-z",
                           submitted], capture=True).decode().split("\0")[:-1]
        if source := [p for p in regenerated if not derived(p)]:
            raise ScopeError(f"Verification changed a source file: {', '.join(source)}")
        assembled = run(["git", "diff", "--cached", "--binary", "--full-index"], capture=True)
        provenance = dict(authored=sorted(files), regenerated=sorted(regenerated),
                          widened=widened(files, job), public=public,
                          source_sha256=author.sha(patch), assembled_sha256=author.sha(assembled))
        (out / "provenance.json").write_text(json.dumps(provenance, indent=2) + "\n")
        return assembled
