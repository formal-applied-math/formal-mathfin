"""Bring a finished result onto today's main, then leave a commit and the pull request's text.

Only ``--open`` publishes, and nothing in this package passes it."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys

from tools.autopilot import desk
from tools.replay import author, integrate, prepare
from tools.verify import blueprint_issues as bi
from . import solve

DONE = ("ready", "partial")
MOVES = 3   # main can move faster than a check runs
ROOM = 4.0  # USD an accepted result may still spend on a conflict, whatever its limit was
FREE_GB = 60


class Idle(Exception):
    """Nothing can be done now. The reason is printed, and the next call looks again."""


def newest() -> str:
    """The last commit of main whose build passed."""
    sha = json.loads(subprocess.check_output([
        "gh", "run", "list", "--repo", bi.REPO, "--workflow", "build.yml", "--branch", "main", "--event", "push",
        "--status", "success", "--limit", "1", "--json", "headSha"], timeout=300))[0]["headSha"]
    subprocess.run(["git", "fetch", "--quiet", f"https://github.com/{bi.REPO}.git", sha], cwd=author.REPO, check=True,
                   timeout=600)
    return sha


def sweep(home: Path, base: str) -> list[str]:
    """Delete the images and references fetched here that no issue needs. It never touches any other."""
    ours = home / "images.json"
    pulled = json.loads(ours.read_text()) if ours.is_file() else []
    keep = []
    for old in pulled:
        gone = old != base and subprocess.run(["docker", "image", "rm", solve.image(old)], capture_output=True,
                                              timeout=600).returncode == 0
        if gone:
            shutil.rmtree(home / "refs" / old, ignore_errors=True)
        else:
            keep.append(old)
    return keep


def make_room(home: Path, base: str) -> None:
    """Before an image of main is fetched: delete the old ones, look at the disk, and note the new one as ours."""
    pulled = sweep(home, base)
    if not desk.has_image(solve.image(base)):
        if (free := shutil.disk_usage(home).free // 10**9) < FREE_GB:
            raise Idle(f"Only {free} GB of disk is free, and main's image needs room. The limit is {FREE_GB} GB")
        pulled.append(base)
    author.write(home / "images.json", json.dumps(sorted(set(pulled))).encode())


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
    context = prepare.references(root.parent / "refs", base)
    patch = (last / "source.patch").read_bytes()
    past = root / f"was/{old[:12]}"
    past.parent.mkdir(exist_ok=True)
    if (root / "src").exists():
        shutil.rmtree(root / "src") if past.exists() else shutil.move(root / "src", past)
    solve.checkout(root, base)
    text, _ = solve.assignment(state["issue"], root / "tools/original")
    solve.write(root / "tools/issue.md", text)
    solve.write(root / "tools/change.patch", patch.decode())
    (root / "issues.json").write_bytes(prepare.tracker())
    for name in solve.LETTERS:
        if (root / name).is_file():
            shutil.copyfile(root / name, root / "src" / name)
    clashes = transplant(root / "src", patch)
    where = ("Git merged it without a conflict." if clashes == [] else
             "Git could not merge it, so the checkout is main alone. Bring your change over by hand from "
             f"{root}/tools/change.patch." if clashes is None else
             "These files hold conflict markers, because main changed the same lines:\n" + "\n".join(clashes) +
             "\nResolve each so that what main gained and what you added both stand. A count in a text counts the whole.")
    solve.save(root, state, base=base, context=str(context), image=solve.image(base), container=solve.fresh(state["issue"]),
               moves=state.get("moves", 0) + 1, before=dict(checks=state["checks"], readings=state["readings"]),
               limit_usd=max(state["limit_usd"], state["usd"] + ROOM), phase="check" if clashes == [] else "work",
               note=f"main moved to {base[:8]}, " + ("no conflict" if clashes == [] else "conflicts in " + (", ".join(clashes or []) or "every file")),
               news=(f"Your change was accepted on {old[:12]}. Main has moved to {base[:12]} since, and this checkout is now that "
                     f"commit with your change on top, in a new container. `git log --stat {old[:12]}..HEAD` shows what main "
                     "gained. If it holds something your change repeats or should use, use it.\n\n"),
               pending=f"{where}\n\nThen check your work as before and bring REPORT.md and PULL.md up to date.\n\n{solve.PULL}")


def words(root: Path, state: dict) -> tuple[str, str]:
    """Title and body. The two lines that connect a pull request to its issue and node are not left to an agent."""
    title, _, body = (root / "PULL.md").read_text().strip().partition("\n")
    link = "closes" if state["phase"] == "ready" else "part of"
    job = json.loads((root / f"checks/{state['checks']}/job.json").read_text())
    nodes = ", ".join(job["labels"] or job["advances"])
    return title.strip("# ").strip(), f"{body.strip()}\n\nBlueprint: {nodes}\n\n{link} #{state['issue']}\n"


def commit(root: Path, state: dict) -> None:
    """One commit on the verified base, under the operator's own name. It stays in this folder."""
    tree, branch = root / "pull", f"solver/{state['issue']}"
    shutil.rmtree(tree, ignore_errors=True)
    subprocess.run(["git", "clone", "--quiet", "--no-checkout", author.REPO, tree], check=True, timeout=300)
    title, body = words(root, state)

    def git(*cmd, **kw):
        subprocess.run(["git", *cmd], cwd=tree, check=True, timeout=300, **kw)
    git("remote", "remove", "origin")
    git("checkout", "--quiet", "-B", branch, state["base"])
    git("apply", "--index", "-p1", "--whitespace=nowarn", "-", input=(root / "contribution.patch").read_bytes())
    git("commit", "--quiet", "--file=-", input=f"{title}\n\n{body}".encode())
    solve.save(root, state, branch=branch, note=f"{state['note']}, committed on {branch}")


def carry(root: Path) -> str:
    """Solve, move and commit, from wherever the issue stands."""
    while True:
        outcome = solve.carry(root)
        with solve.held(root) as state:
            if outcome not in DONE or state.get("branch"):
                return outcome
            try:
                base = newest()
                stay = base == state["base"] or state.get("moves", 0) >= MOVES
                if not stay:
                    make_room(root.parent, base)
                    prepare.references(root.parent / "refs", base)
            except (OSError, RuntimeError, ValueError, LookupError, subprocess.SubprocessError) as e:
                raise Idle(f"#{state['issue']} is {outcome}, and today's main cannot be fetched yet. {type(e).__name__}: {e}") from e
            if stay:
                commit(root, state)
                return outcome
            move(root, state, base)


def publish(root: Path, state: dict) -> str:
    """Push the commit and open a draft. A person runs this after reading the text."""
    if taken := solve.settled(state["issue"]):
        raise integrate.Rejected(f"#{state['issue']} is not free any more: {taken}")
    title, body = words(root, state)
    subprocess.run(["git", "-c", "credential.helper=!gh auth git-credential", "push", f"https://github.com/{bi.REPO}.git", f"HEAD:refs/heads/{state['branch']}"],
                   cwd=root / "pull", check=True, timeout=600)
    url = subprocess.check_output(["gh", "pr", "create", "--draft", "--repo", bi.REPO, "--base", "main", "--head", state["branch"],
                                   "--title", title, "--body-file", "-"], input=body.encode(), timeout=300).decode().strip()
    solve.save(root, state, pull=url, note=f"draft pull request {url}")
    return url


def main() -> int:
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("issue", type=int)
    cli.add_argument("home", type=Path)
    cli.add_argument("--open", action="store_true", help="push the branch and open a draft pull request from your account")
    args = cli.parse_args()
    root = args.home.resolve() / str(args.issue)
    with solve.held(root) as state:
        if not state.get("branch"):
            cli.error(f"#{args.issue} has no commit yet. Its phase is {state['phase']}")
        if state.get("pull"):
            cli.error(f"The pull request is already open: {state['pull']}")
        print(*words(root, state), sep="\n\n")
        subprocess.run(["git", "show", "--stat", "--format=%h %an%n", "HEAD"], cwd=root / "pull", check=True, timeout=60)
        if args.open:
            print(publish(root, state))
    return 0


if __name__ == "__main__":
    sys.exit(main())
