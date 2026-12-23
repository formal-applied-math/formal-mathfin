"""Independently assemble a source patch in a disposable clone and a pinned offline image."""
from __future__ import annotations

import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import tomllib
import uuid

from . import author, interactive, reach, research, reuse
from .records import SHARED, preserved
from tools.verify import blueprint_issues as bi
from tools.verify.decl_diff import diff
from tools.verify.decl_index import DeclIndex
from tools.verify.library import imports, module_name
from tools.verify.mathfinlib_index import cited_theorems, declaration_index, strip_comments
from tools.verify.proof_obligation import check_edges

PY = [sys.executable, "-B", "-m"]
# CLAUDE.md, Contributor attribution. Keep aligned with tests/test_attribution.py.
MAINTAINER = "Raphael Coelho"
DERIVED = {"verification_ledger.json", "MathFinLib/AxiomAuditGen.lean",
           "docs/blueprint.md", "docs/blueprint_nodes.json", "formalization.yaml",
           "docs/taxonomy.toml"}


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


def protect_records(tree: Path, files: list[str], job: dict) -> None:
    """Operate on the disposable clone's index, never on a user or author worktree."""
    def git(*args):
        return subprocess.check_output(["git", *args], cwd=tree, timeout=30)

    damaged = []
    tracked = set(git("ls-tree", "-r", "--name-only", "HEAD", "--", *files).decode().splitlines())
    for path in files:
        if path not in tracked or (path not in SHARED and not path.startswith("benchmarks/")):
            continue
        if not preserved(path, git("show", "HEAD:" + path).decode(), (tree / path).read_text(), job):
            damaged.append(path)
    if damaged:
        keep = [p for p in files if p not in damaged]
        patch = git("diff", "--cached", "--binary", "--full-index", "--", *keep) if keep else b""
        raise Damaged(damaged, patch)
    for path in files:
        if path.endswith(".lean"):
            before = git("show", "HEAD:" + path).decode() if path in tracked else None
            check_credit(path, before, (tree / path).read_text(), job.get("contributor"))


class Busy(RuntimeError):
    """Another local Lean job is using the only slot."""


class ScopeError(ValueError):
    """An unexpected edit must not be fed back as a repair starting point."""


def validate(files: list[str], allowed: list[str]) -> list[str]:
    if not files or set(files) - set(allowed):
        raise ScopeError(f"Unassigned edits: {sorted(set(files) - set(allowed))}")
    modules = []
    for path in files:
        p = Path(path)
        if (path in DERIVED or p.is_absolute() or '..' in p.parts
                or not re.fullmatch(r"(?:MathFinLib(?:Test|Examples)?(?:/\w+)*\.lean"
                                    r"|benchmarks/\w+\.json|README\.md|docs/[\w-]+\.md)", path)):
            raise ScopeError(f"Not a contribution source: {path}")
        if p.suffix == ".lean":
            modules.append(module_name(p))
    if not any(m.startswith("MathFinLibTest.") for m in modules):
        raise Rejected("Missing a downstream API test")
    if not any(m.startswith("MathFinLib.") and m not in
               {"MathFinLib.Blueprint", "MathFinLib.AxiomAudit"} for m in modules):
        raise Rejected("Missing library theorem")
    return modules


def check_api(base: Path, candidate: Path, allowed: list[str], target: str | None = None) -> None:
    added, removed, renamed, changed = diff(DeclIndex.load(base), DeclIndex.load(candidate))
    public = {d.name for d in added + removed if not d.private}
    public.update(d.name for pair in renamed + changed for d in pair if not d.private)
    if public - set(allowed):
        raise Rejected(f"Unassigned public API changes: {sorted(public - set(allowed))}")
    if target and target not in ({d.name for d in added if not d.private} |
                                  {d.name for _, d in changed if not d.private}):
        raise Rejected(f"No new or strengthened statement for {target}")


def check_use(tree: Path, files: list[str], consumer: Path, job: dict) -> set[str]:
    """A common theorem must reach the frozen consumer, changed test and a full entry."""
    # The repository's textual resolver caches the current checkout. Use one index per tree.
    cwd = Path.cwd()
    try:
        os.chdir(tree)
        declaration_index.cache_clear()
        index = declaration_index()
    finally:
        declaration_index.cache_clear()
        os.chdir(cwd)
    suite = imports(strip_comments((tree / "MathFinLibTest.lean").read_text()))
    tests, corpus = set(), set()
    for f in files:
        if f.startswith("MathFinLibTest/") and module_name(f) in suite:
            code = strip_comments((tree / f).read_text())
            if imports(code) == ["MathFinLib"]:
                tests.update(cited_theorems(code, index))
    for path in (tree / "benchmarks").glob("*.json"):
        data = json.loads(path.read_text())
        for entry in data["theorems"] if isinstance(data, dict) else data:
            if entry["id"] in job["entries"] and entry["metadata"]["formalization_status"] == "full":
                corpus.update(cited_theorems(entry["code"]["lean"], index))
    code = re.sub(r"(?m)^\s*#.*$", "", consumer.read_text())
    used = tests & corpus & cited_theorems(code, index) & set(job["axioms"])
    if "research" in job:
        used &= {job["research"]["target"]}
    if not used:
        raise Rejected("No assigned theorem is used by the consumer, a wired test and a full entry")
    return used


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


def assemble(job: dict, root: Path, out: Path, patch: bytes, *,
             members: list[tuple[Path, dict]] | None = None) -> bytes:
    """No model credentials, GitHub writes, or candidate-supplied build scripts."""
    context = Path(job["context"])
    index = context / "decl-index.json"
    log = out / "checks.log"
    image = job["image"]
    with tempfile.TemporaryDirectory(dir=out) as tmp, log.open("wb") as stream:
        tree = Path(tmp) / "tree"

        def run(cmd, *, data=None, timeout=120, capture=False, env=None, setup=False):
            stream.write(("+ " + " ".join(map(str, cmd)) + "\n").encode())
            stream.flush()
            p = subprocess.run(cmd, cwd=tree if tree.exists() else tmp, input=data, env=env,
                               stdout=subprocess.PIPE if capture else stream, stderr=stream,
                               timeout=timeout)
            if p.returncode:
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
        targets = validate(files, job["files"])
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
        clients = Path(tmp) / "clients"
        clients.mkdir()
        tasks = members or [(root, job)]
        required = []
        for i, (source, item) in enumerate(tasks):
            if item["base"] != job["base"] or item["image"] != image:
                raise Rejected("Inconsistent verification pins")
            original = source / "Consumer.lean"
            used = check_use(tree, [p for p in files if p in item["files"]], original, item)
            required.append((set(item["labels"]), used))
            mode = item.get("research", {})
            target = mode.get("target")
            code = (research.audited_consumer(original, target, same_inputs=mode.get("same_inputs", False))
                    if target else original.read_text())
            (clients / f"Use{i}.lean").write_text(code)
            if members and item.get("research", {}).get("challenge"):
                challenge = (source / "challenge/proof.lean").read_text()
                (clients / f"Challenge{i}.lean").write_text(
                    challenge + research.proof_audit(research.LEMMA, target))
        gate("verify.axiom_audit_gen", "--write")
        gate("formalization_yaml", "--write")
        raw = (tree / bi.NODES_JSON).read_text()
        old = node_records(raw)
        tags = set(re.findall(r'^attribute \[blueprint "([^"]+)"',
                              (tree / "MathFinLib/Blueprint.lean").read_text(), re.M))
        labels = set(job["labels"])
        if set(old) - tags or tags - set(old) - labels or labels - tags:
            raise Rejected("Unexpected blueprint addition or removal")
        try:
            with interactive.lean_slot():
                pass
        except interactive.SlotBusy as e:
            raise Busy(str(e)) from e
        name = "mathfin-proof-" + uuid.uuid4().hex[:14]
        docker = ["docker", "exec", name]
        run(["docker", "run", "--rm", "-d", "--name", name, "--pull=never", "--network=none",
             "--cap-drop=ALL", "--security-opt=no-new-privileges", "--cpus=2", "--memory=6g",
             "--pids-limit=256", "--entrypoint=sleep", "-v", f"{tree}:/trial:ro",
             "-v", f"{clients}:/clients:ro",
             "-v", f"{author.HERE / 'check.py'}:/helper/check.py:ro",
             "-v", f"{author.HERE.parent / 'verify/library.py'}:/helper/library.py:ro",
             "-v", f"{author.REPO / 'MathFinLibTools/Blueprint.lean'}:/helper/Blueprint.lean:ro",
             "-v", f"{interactive.lock_file()}:/slot:ro", image, "5h"], setup=True)
        try:
            mods = list(dict.fromkeys([*targets, "MathFinLib", "MathFinLibTest",
                                       "MathFinLib.Blueprint", "MathFinLib.AxiomAudit",
                                       "MathFinLib.AxiomAuditGen"]))
            run([*docker, "python3", "/helper/check.py", "--lint", "--integrate", "--slot", "/slot", *mods,
                 *(x for f in sorted(clients.iterdir()) for x in ("--consumer", "/clients/" + f.name)),
                 "--axioms", *job["axioms"],
                 *(x for e in job["entries"] for x in ("--entry", e))], timeout=9000)
            stream.flush()
            check_warnings(changed, log.read_text(errors="replace"))
            fresh = out / "candidate-index.json"
            fresh.write_bytes(run([*docker, "cat", "/tmp/index.json"], capture=True))
            if "chain_beyond_r3_indexed_permille" in json.loads(
                    (tree / "ratchet.json").read_text())["baseline"]:
                frontier = out / "frontier-index.json"
                frontier.write_bytes(run([*docker, "cat", "/tmp/frontier.json"], capture=True))
                gate("verify.decl_index", "check-frontier", frontier)
            gate("verify.decl_diff", index, fresh)
            for _, item in tasks:
                check_api(index, fresh, job["api"], item.get("research", {}).get("target"))
            rebuilt = set(json.loads(run([*docker, "cat", "/tmp/rebuilt.json"], capture=True)))
            labels.update(k for k, v in old.items() if json.loads(v)["module"] in rebuilt)
            result = lean([*docker, "lake", "env", "lean", "-j1", "--run", "/helper/Blueprint.lean",
                           "MathFinLib.Blueprint", *sorted(labels)], capture=True, timeout=900)
            (out / "nodes.json").write_bytes(result)
            for assigned, targets_used in required:
                if not any(n["label"] in assigned and n["name"] in targets_used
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
                if "research" in job:
                    stream.write((reach.explain(tree, job, fresh) + "\n").encode())
                raise
            env = dict(os.environ, LEDGER_EXEC_CONTAINER=name)
            env.pop("LEDGER_EXEC_LOCAL", None)
            lean([*PY, "tools.verify.ledger", "verify", "--stale", "--limit", str(3 * len(tasks)),
                  "--exec", "--timeout", "480"], timeout=1500, env=env)
            gate("verify.ledger", "status")
        finally:
            run(["docker", "stop", "--timeout", "2", name], timeout=30, setup=True)
        gate("formalization_yaml", "--check")
        run([*PY, "pytest", "tests/", "-q", "--tb=short"], timeout=600)
        body = "Blueprint: " + ", ".join(sorted(job["labels"])) + "\n"
        (out / "proposal.md").write_text(body)
        # The trusted controller supplies preview mode even when the base predates it.
        env = dict(os.environ, PYTHONPATH=str(author.REPO))
        run([sys.executable, "-P", "-B", "-m", "tools.verify.blueprint_issues", "check", "--branch",
             "--issues", root / "issues.json", "--proposed-pr", out / "proposal.md"], env=env)
        run(["git", "add", "-u"])
        run(["git", "diff", "--cached", "--check"])
        regenerated = run(["git", "diff", "--cached", "--no-renames", "--name-only", "-z",
                           submitted], capture=True).decode().split("\0")[:-1]
        if set(regenerated) - DERIVED:
            raise ScopeError("Verification changed a source file")
        assembled = run(["git", "diff", "--cached", "--binary", "--full-index"], capture=True)
        provenance = dict(authored=sorted(files), regenerated=sorted(regenerated),
                          source_sha256=author.sha(patch), assembled_sha256=author.sha(assembled))
        (out / "provenance.json").write_text(json.dumps(provenance, indent=2) + "\n")
        return assembled
