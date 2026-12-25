"""Bring a finished result onto today's main, and make its commit and the pull request's text. Publishes nothing."""
from __future__ import annotations

import json
from pathlib import Path
import shutil
import subprocess

from tools.verify import blueprint_issues as bi
from . import solve, verifier, workspace

ROOM = 4.0  # USD an accepted result may still spend on a conflict, whatever its limit was


def newest() -> str:
    """The last commit of main whose build passed."""
    sha = json.loads(subprocess.check_output([
        "gh", "run", "list", "--repo", bi.REPO, "--workflow", "build.yml", "--branch", "main", "--event", "push",
        "--status", "success", "--limit", "1", "--json", "headSha"], timeout=300))[0]["headSha"]
    subprocess.run(["git", "fetch", "--quiet", f"https://github.com/{bi.REPO}.git", sha], cwd=workspace.REPO, check=True,
                   timeout=600)
    return sha


def transplant(src: Path, patch: bytes) -> list[str] | None:
    """Merge the change into a newer checkout. The files with conflict markers, or None if nothing could be applied."""
    def git(*cmd, **kw):
        return subprocess.run(["git", *cmd], cwd=src, capture_output=True, timeout=300, **kw)
    git("apply", "--3way", "-p1", "--whitespace=nowarn", "-", input=patch)
    clashes = git("diff", "--name-only", "--diff-filter=U").stdout.decode().splitlines()
    applied = git("status", "--porcelain").stdout
    git("reset", "--quiet")  # the agent reads its change with git diff
    return clashes if applied else None


def move(root: Path, state: dict, base: str) -> None:
    """Everything is made again from the accepted change, so a stop halfway costs only this step."""
    old, last = state["base"], root / f"checks/{state['checks']}"
    context = workspace.references(root.parent / "refs", base)
    patch = (last / "source.patch").read_bytes()
    past = root / f"was/{old[:12]}"
    past.parent.mkdir(exist_ok=True)
    if (root / "src").exists():
        shutil.rmtree(root / "src") if past.exists() else shutil.move(root / "src", past)
    solve.checkout(root, base)
    text, _ = solve.assignment(state["issue"], root / "tools/original")
    solve.write(root / "tools/issue.md", text)
    solve.write(root / "tools/change.patch", patch.decode())
    (root / "issues.json").write_bytes(workspace.tracker())
    for name in solve.LETTERS:
        if (root / name).is_file():
            shutil.copyfile(root / name, root / "src" / name)
    clashes = transplant(root / "src", patch)
    where = ("Git merged it without a conflict." if clashes == [] else
             "Git could not merge it, so the checkout is main alone. Bring your change over by hand from "
             f"{root}/tools/change.patch." if clashes is None else
             "These files hold conflict markers, because main changed the same lines:\n" + "\n".join(clashes) +
             "\nResolve each so that what main gained and what you added both stand. A count in a text counts the whole.")
    solve.save(root, state, base=base, context=str(context), container=solve.fresh(state["issue"]),
               moves=state.get("moves", 0) + 1, before=dict(checks=state["checks"], readings=state["readings"]),
               limit_usd=max(state["limit_usd"], state["usd"] + ROOM), phase="check" if clashes == [] else "work",
               note=f"main moved to {base[:8]}, " + (
                   "no conflict" if clashes == [] else "conflicts in " + (", ".join(clashes or []) or "every file")),
               news=(f"Your change was accepted on {old[:12]}. Main has moved to {base[:12]} since, and this checkout is now that "
                     f"commit with your change on top, in a new container. `git log --stat {old[:12]}..HEAD` shows what main "
                     "gained. If it holds something your change repeats or should use, use it.\n\n"),
               pending=f"{where}\n\nThen check your work as before and bring REPORT.md and PULL.md up to date.\n\n{solve.PULL}")


def words(root: Path, state: dict) -> tuple[str, str]:
    """Title and body. The two lines that connect a pull request to its issue and node are not left to an agent."""
    title, _, body = (root / "PULL.md").read_text().strip().partition("\n")
    job = json.loads((root / f"checks/{state['checks']}/job.json").read_text())
    return title.strip("# ").strip(), f"{body.strip()}\n\n{verifier.links(state['issue'], job, state['phase'] == 'ready')}"


def commit(root: Path, state: dict) -> None:
    """One commit on the verified base, under the operator's own name. It stays in this folder."""
    tree, branch = root / "pull", f"solver/{state['issue']}"
    shutil.rmtree(tree, ignore_errors=True)
    subprocess.run(["git", "clone", "--quiet", "--no-checkout", workspace.REPO, tree], check=True, timeout=300)
    title, body = words(root, state)

    def git(*cmd, **kw):
        subprocess.run(["git", *cmd], cwd=tree, check=True, timeout=300, **kw)
    git("remote", "remove", "origin")
    git("checkout", "--quiet", "-B", branch, state["base"])
    git("apply", "--index", "-p1", "--whitespace=nowarn", "-", input=(root / "contribution.patch").read_bytes())
    git("commit", "--quiet", "--file=-", input=f"{title}\n\n{body}".encode())
    solve.save(root, state, branch=branch, note=f"{state['note']}, committed on {branch}")
