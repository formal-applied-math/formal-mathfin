"""The parts of one issue's session: its workspace, its turns, what it claims to deliver, and the reader."""
from __future__ import annotations

import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time
import tomllib
import uuid

from tools.verify import blueprint_issues as bi
from tools.verify.decl_diff import diff
from tools.verify.decl_index import DeclIndex
from tools.verify.mathfinlib_index import strip_comments
from . import client, gates, pick, verifier, workspace
from .records import CACHES, FRONTIER, LETTERS, MAINTAINER, OWN, derived
from .verifier import Rejected

HERE = Path(__file__).resolve().parent
ENDINGS = ("ready", "partial", "blocked")
MODEL = "claude-sonnet-5-6"
HANDOVER = 1.5  # USD kept back, so that a session that runs out still says where it stands
PULL = """PULL.md is the pull request as the maintainer will post it from their own account, in their own voice. Its first line
is the title. Then at most 150 words: what is proved, with its exact hypotheses, what is not, and what else the change
touches. Lowercase, short plain sentences, no headings, no commands you ran, no mention of an AI or of this brief.
Formulas and Lean names keep their own capitals. A condition that suffices is not called necessary. The lines that
name the blueprint node and close the issue are added for you."""
TAG = re.compile(r"\)\]\s+(\S+)")
VERDICT = {"type": "object", "additionalProperties": False,
           "properties": {"claim": {"type": "string"},
                          "delivers": {"type": "string", "enum": ["all", "part", "none"]},
                          "gaps": {"type": "array", "items": {"type": "string"}},
                          "overstated": {"type": "array", "items": {"type": "string"}}},
           "required": ["claim", "delivers", "gaps", "overstated"]}


def save(root: Path, state: dict, **changes) -> None:
    state.update(changes)
    workspace.write(root / "state.json", (json.dumps(state, indent=2, ensure_ascii=False) + "\n").encode())
    print(time.strftime("%H:%M"), state["phase"], state.get("note", ""), flush=True)


def write(path: Path, text: str, mode: int = 0o644) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)
    path.chmod(mode)


def frontier(text: str) -> dict[str, dict]:
    return {n["label"]: n for n in tomllib.loads(text).get("node", [])}


def assignment(number: int, tree: Path) -> tuple[str, list[str]]:
    """The issue as its people wrote it, with the nodes it names."""
    raw = json.loads(subprocess.check_output(
        ["gh", "issue", "view", str(number), "--repo", bi.REPO, "--json", "title,body,state,comments"], timeout=120))
    nodes = frontier((tree / FRONTIER).read_text())
    labels = [x for line in re.findall(r"(?m)^Blueprint:(.*)$", raw["body"]) for x in re.findall(r"\w+:[\w-]+", line)]
    if raw["state"] != "OPEN" or not labels or set(labels) - set(nodes):
        raise ValueError(f"#{number} is closed, or its blueprint nodes are not on this base's frontier: {labels}")
    said = [f"\n## Comment by {c['author']['login']}\n\n{c['body']}" for c in raw["comments"]
            if not c["author"]["login"].startswith("github-actions")]
    nodes = "\n".join(json.dumps(nodes[label], ensure_ascii=False, indent=1) for label in labels)
    return f"# {raw['title']}\n\n{raw['body']}\n{''.join(said)}\n\n## On the blueprint\n\n{nodes}\n", labels


def fresh(number: int) -> str:
    return f"mathfin-solver-{number}-{uuid.uuid4().hex[:6]}"


def checkout(root: Path, base: str) -> None:
    """The agent's clone, and beside it the untouched base that its change is compared with."""
    src, original = root / "src", root / "tools/original"
    subprocess.run(["git", "clone", "--quiet", "--no-checkout", workspace.REPO, src], check=True, timeout=300)
    subprocess.run(["git", "checkout", "--quiet", "--detach", base], cwd=src, check=True, timeout=300)
    subprocess.run(["git", "remote", "remove", "origin"], cwd=src, check=True, timeout=30)
    (src / ".lake").symlink_to("/app/.lake")  # the image's compiled library, inside the container
    write(src / ".git/info/exclude", "".join(f"/{x}\n" for x in (".lake", *LETTERS, "scratch/"))
          + "".join(f"{x}/\n" for x in CACHES))
    shutil.rmtree(original, ignore_errors=True)
    original.parent.mkdir(exist_ok=True)
    workspace.snapshot(base, original)


def start(root: Path, number: int, base: str, cfg: dict) -> dict:
    """The whole workspace. The agent edits ``src`` and nothing else in it."""
    root.mkdir(mode=0o700, parents=True)
    context = workspace.references(root.parent / "refs", base)
    tools = root / "tools"
    checkout(root, base)
    text, labels = assignment(number, tools / "original")
    write(tools / "issue.md", text)
    (root / "issues.json").write_bytes(workspace.tracker())
    state = dict(cfg, issue=number, labels=labels, base=base, context=str(context), container=fresh(number),
                 session=str(uuid.uuid4()), opened=False, turns=0, usd=0.0, reader_usd=0.0,
                 checks=0, readings=0, started=time.time())
    save(root, state, phase="work", pending=brief(root, state), note=f"#{number} on {base[:8]}")
    return state


def remaining_usd(state: dict) -> float:
    """Unspent estimate across the resumed author session and the separate readers."""
    return max(0.0, state["limit_usd"] - state["usd"] - state["reader_usd"])


def command(root: Path, state: dict, limit: float) -> list[str]:
    """File tools on the checkout and the container's shell."""
    src = root / "src"
    shell = dict(command=sys.executable, args=["-I", "-B", str(HERE / "shell.py"), state["container"], str(src)],
                 env=dict(SHELL_LOG=str(root / "shell.log")))
    return [*client.command(state["author"], [src, root / "tools", Path(state["context"])], edit=src,
                            closed=(".git", ".claude", "tools", "tests", ".github"), server=dict(box=shell)),
            "--max-budget-usd", str(limit), "--resume" if state["opened"] else "--session-id", state["session"]]


def turn(root: Path, state: dict, limit: float, seconds: float) -> None:
    """Continue the one session. It keeps everything it has read and tried."""
    prompt, n = state.get("news", "") + state["pending"], state["turns"] + 1
    unfinished = root / f"turns/{n}.events"
    if unfinished.is_file():  # the provider or this machine stopped the same turn earlier
        cut = len(list(root.glob(f"turns/{n}.cut*.events"))) + 1
        if '"subtype":"init"' in unfinished.read_text():
            state["opened"] = True
            prompt = f"Your last turn was cut off. Continue from where you stopped. Its message was:\n\n{prompt}"
        unfinished.rename(root / f"turns/{n}.cut{cut}.events")
    write(root / f"turns/{n}.prompt", prompt)
    with (root / f"turns/{n}.events").open("wb") as out, (root / f"turns/{n}.log").open("wb") as log:
        r = subprocess.run(["timeout", "--kill-after=20s", f"{seconds:.0f}s", *command(root, state, limit)],
                           cwd=root / "src", env=client.environment(), input=prompt.encode(), stdout=out, stderr=log)
    receipt = client.receipt((root / f"turns/{n}.events").read_text(), r.returncode)
    write(root / f"turns/{n}.json", json.dumps(receipt, indent=2, ensure_ascii=False))
    state.pop("news", None)
    # The client reports the cost of the whole session, not of this turn.
    if receipt["cost_usd"] is None or receipt["cost_usd"] < state["usd"]:
        raise RuntimeError("No reliable cumulative author cost. Stopping before another paid call.")
    save(root, state, turns=n, opened=True, usd=receipt["cost_usd"],
         note=f"turn {n}: {receipt['state']}, {receipt['commands']} commands")


def ending(root: Path) -> str:
    path = root / "src/REPORT.md"
    word = re.match(r"\W*(\w+)", path.read_text()) if path.is_file() and not path.is_symlink() else None
    return word[1].lower() if word and word[1].lower() in ENDINGS else ""


def letter(root: Path) -> str:
    """What is wrong with the text of the pull request, if anything. It goes out under a person's name."""
    path = root / "src/PULL.md"
    text = path.read_text().strip() if path.is_file() and not path.is_symlink() else ""
    title, _, body = text.partition("\n")
    if not body.strip() or len(title) > 100:
        return "PULL.md is missing, or it is not a title of at most 100 characters with a text below it."
    if credit := re.search(r"(?i)\b(claude|anthropic|codex|openai|chatgpt|co-authored-by|an ai)\b", text):
        return f"PULL.md mentions {credit[0]!r}. It speaks for the maintainer."
    return ""


def untouched(before: Path, after: Path, labels: list[str]) -> None:
    """Only the issue's own nodes leave the frontier or change there."""
    old, new = (frontier((t / FRONTIER).read_text()) for t in (before, after))
    if moved := [k for k in old.keys() | new.keys() if old.get(k) != new.get(k) and k not in labels]:
        raise Rejected(f"Put these nodes of {FRONTIER} back: {', '.join(sorted(moved))}")


def collect(root: Path, state: dict, out: Path) -> tuple[list[str], bytes]:
    """Compare files. The agent could have changed the checkout's own Git configuration."""
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        clean, mine = Path(tmp) / "base", Path(tmp) / "mine"
        workspace.snapshot(state["base"], clean)
        shutil.copytree(root / "src", mine, symlinks=True, ignore=lambda p, names: [
            n for n in names if n in CACHES or Path(p) == root / "src" and n in OWN])
        workspace.files(mine)  # refuses a link before anything is written through it
        for path in filter(derived, workspace.files(clean)):
            shutil.copyfile(clean / path, mine / path)
        files, patch = workspace.difference(clean, mine)
        workspace.write(out / "source.patch", patch)
        untouched(clean, mine, state["labels"])
        return files, patch


def records_of(path: Path) -> dict[str, dict]:
    data = json.loads(path.read_text()) if path.is_file() else []
    return {row["id"]: row for row in (data["theorems"] if isinstance(data, dict) else data)}


def job(root: Path, state: dict, files: list[str], known: set[str], word: str) -> dict:
    """Read the contribution's own claims off its sources. The verifier then holds it to them."""
    src = root / "src"
    blocks = verifier.tags((src / "MathFinLib/Blueprint.lean").read_text())
    done = [x for x in state["labels"] if x in blocks]
    old = verifier.tags((root / "tools/original/MathFinLib/Blueprint.lean").read_text())
    bridge = sorted(blocks.keys() - old.keys() - set(done))  # the gates decide whether it may stay
    names = [m[1] for label in done
             if (m := TAG.search(strip_comments(blocks[label])))]  # a statement's text can hold ")] ="
    entries, reworded = [], []
    for path in (p for p in files if p.startswith("benchmarks/")):
        before = root / "tools/original" / path
        old, new = records_of(before), records_of(src / path)
        entries += [k for k, row in new.items() if old.get(k, {}).get("code") != row["code"]]
        reworded += [k for k, row in new.items() if k in old and old[k] != row and old[k]["code"] == row["code"]]
    if word == "ready" and len(names) != len(state["labels"]):
        raise Rejected("The report says ready, but these nodes are not tagged in MathFinLib/Blueprint.lean: "
                                 + ", ".join(x for x in state["labels"] if x not in blocks))
    if word == "partial" and len(done) == len(state["labels"]):
        raise Rejected("The report says partial, but every node of the issue is tagged. Leave each one that is "
                                 "not fully delivered untagged and on the frontier")
    if word == "partial" and not done:
        text = "\n".join(strip_comments((src / p).read_text()) for p in files if p.startswith("MathFinLib/"))
        code = "\n".join(v for p in files if p.startswith("benchmarks/")
                         for k, v in verifier.snippets((src / p).read_text()).items() if k in entries)
        fresh = re.findall(r"(?m)^(?:@\[[^\]]*\]\s*)?(?:theorem|lemma)\s+([\w.'₀-₉]+)", text)
        names = ["MathFinLib." + n.removeprefix("MathFinLib.") for n in fresh if re.search(rf"\b{re.escape(n)}\b", code)
                 and "MathFinLib." + n not in known]
    if not names or not entries:
        raise Rejected("A delivered result needs a `full` entry under benchmarks/ whose proof cites it")
    return dict(issue=state["issue"], base=state["base"], context=state["context"], labels=done, advances=state["labels"],
                bridge=bridge, entries=entries, reworded=reworded, results=names)


def check(root: Path, state: dict, word: str) -> tuple[bool, str]:
    """Hold what the session left to the gates. What they refuse, or nothing."""
    out = root / f"checks/{state['checks'] + 1}"
    shutil.rmtree(out, ignore_errors=True)
    out.mkdir(parents=True)
    index = Path(state["context"]) / "decl-index.json"
    try:
        files, patch = collect(root, state, out)
        item = job(root, state, files, set(DeclIndex.load(index).decls), word)
        write(out / "job.json", json.dumps(item, indent=2))
        (out / "verified.patch").write_bytes(gates.assemble(item, root / "issues.json", out, patch))
        return True, ""
    except (ValueError, KeyError) as e:  # Rejected is a ValueError, and so is a file that does not parse
        log = (out / "checks.log").read_text(errors="replace") if (out / "checks.log").is_file() else ""
        tail = "\n".join(x for x in log.splitlines() if not x.startswith("::") and " ok in " not in x)[-6000:]
        write(out / "refused.txt", f"{e}\n\n{tail}")
        return False, f"{e}\n\n{tail}"


def repeated(root: Path, n: int) -> bool:
    """Whether the verifier refused the very same change before."""
    now, before = (root / f"checks/{i}/source.patch" for i in (n, n - 1))
    return now.is_file() and before.is_file() and now.read_bytes() == before.read_bytes()


def statements(old: Path, new: Path) -> str:
    """What Lean says was proved, without a word of prose."""
    added, _, _, changed = diff(DeclIndex.load(old), DeclIndex.load(new))
    rows = [d for d in [*added, *(b for _, b in changed)] if not d.private]
    return "\n\n".join(f"{d.kind} {d.name} ({d.module})\n{d.type}" for d in rows)


def consult(root: Path, state: dict, out: Path, patch: bytes, question: str) -> dict:
    """A second agent with no shell looks at one checkout and answers in the form of ``VERDICT``."""
    budget = remaining_usd(state)
    if budget <= 0:
        raise RuntimeError("No budget remains for the reader.")
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        src = Path(tmp) / "src"
        workspace.snapshot(state["base"], src)
        if patch:
            workspace.apply_patch(src, patch)
        prompt = f"""You have no shell. You can read this checkout and, under {state['context']}, the sources of Mathlib and
BrownianMotion.

{question}"""
        with (out / "reading.events").open("wb") as events, (out / "reading.log").open("wb") as log:
            r = subprocess.run(["timeout", "--kill-after=10s", "1800s",
                                *client.command(state["reader"], [src, Path(state["context"])]),
                                "--max-budget-usd", str(budget), "--no-session-persistence",
                                "--json-schema", json.dumps(VERDICT)],
                               cwd=src, env=client.environment(), input=prompt.encode(), stdout=events, stderr=log)
    receipt = client.receipt((out / "reading.events").read_text(), r.returncode)
    if receipt["cost_usd"] is None:
        raise RuntimeError("No reader cost receipt. Stopping before another paid call.")
    save(root, state, reader_usd=state["reader_usd"] + receipt["cost_usd"])
    if receipt["state"] != "turn_completed":
        raise RuntimeError(f"The reading did not finish, see {out}/reading.events")
    verdict = json.loads(receipt["report"])
    write(out / "reading.json", json.dumps(verdict, indent=2, ensure_ascii=False))
    save(root, state, readings=state["readings"] + 1,
         note=f"delivers {verdict['delivers']}, {len(verdict['gaps'])} gaps, {len(verdict['overstated'])} overstated")
    return verdict


def reading(root: Path, state: dict) -> dict:
    """One reader, one question. It judges the statement and the prose, never the style."""
    out = root / f"checks/{state['checks']}"
    return consult(root, state, out, (out / "verified.patch").read_bytes(), f"""An agent says this checkout resolves an issue of MathFinLib. The proofs are already checked
by Lean. Decide one thing: whether the theorems say what the issue asks. Work from the elaborated statements below
and from the definitions they use, which you can read in the sources. Do not rely on a docstring or a
name, and do not review proofs, style or placement.

Reconstruct each claim in words with every hypothesis. Look for an added assumption, a narrower range, a
conclusion that holds trivially, a definition that does not mean what its name says, an "almost surely" or an
"exists" where the issue asks for more, and a requested item that is missing. Then compare the prose with the
statements: docstrings, the blueprint text, the corpus description and scope, and the coverage text.

claim: what is proved, in your words. delivers: all, part or none of what the issue asks. gaps: each requested item
that is missing or weaker, with what would close it. A natural formalization of an informal phrase is no gap.
overstated: each sentence that says more than is proved, with its file. Leave out what is only imprecise in style.

The issue:
{(root / 'tools/issue.md').read_text()}

The text of the pull request, PULL.md, to be held to the statements like the rest of the prose:
{(root / 'src/PULL.md').read_text() if (root / 'src/PULL.md').is_file() else 'not written yet'}

Existing corpus entries whose text was changed, to be held to their own unchanged code:
{', '.join(json.loads((out / 'job.json').read_text()).get('reworded', [])) or 'none'}

New and changed public declarations, as Lean elaborated them:
{statements(Path(state['context']) / 'decl-index.json', out / 'candidate-index.json')[:60000]}""")


def brief(root: Path, state: dict) -> str:
    text = (HERE / "brief.txt").read_text()
    for key, value in dict(NUMBER=state["issue"], ISSUE=root / "tools/issue.md", TOOLS=root / "tools",
                           CONTEXT=state["context"], MAINTAINER=MAINTAINER).items():
        text = re.sub(rf"\b{key}\b", str(value), text)
    return f"{text}\n{PULL}\n"


def settled(number: int) -> str:
    """Why nobody should work on this issue now, if so. Others may have solved it meanwhile."""
    def ask(*cmd):
        return json.loads(subprocess.check_output(["gh", *cmd, "--repo", bi.REPO], timeout=120))
    issue = ask("issue", "view", str(number), "--json", "state,assignees,author")
    if issue["state"] != "OPEN":
        return "the issue is closed"
    if (issue.get("author") or {}).get("login") != pick.MAINTAINER or issue["assignees"]:
        return "the issue must be unassigned and opened by the maintainer"
    raw = ask("pr", "list", "--state", "open", "--limit", "500", "--json", "number,body")
    rivals = sorted(p["number"] for p in raw if number in pick.closes(p["body"]))
    return "closed by " + ", ".join(f"#{n}" for n in rivals) if rivals else ""
