"""Separate the intended result, an independent use, and the public author's input."""
from __future__ import annotations

import json
from pathlib import Path
import re
import subprocess

from tools.replay import author, queue, research
from tools.verify import draft_gates
from tools.verify.decl_index import DeclIndex
from tools.verify.mathfinlib_index import strip_comments
from .agenda import fields, target_ok
from .session import Changed, Notebook, Unusable, encoded, read

DRAFT = fields("target", "opens", "interface", "consumer", "assignment", "label", "application")
RECONSTRUCT = fields("plain_claim", "quantifiers", "unproved_readings", "degeneracy", "comparison")
ASSESS = fields("correspondence", "attack", "repair",
                decision={"type": "string", "enum": ["proceed", "revise", "decline"]})


def specification(selected: dict, option: dict) -> str:
    return f"""Design a demanding, falsifiable Lean 4 interface for this research question.
Read the module, benchmark, uses, definitions, blueprint and neighbouring public tests.
Return data only. No proof of the target itself is requested.
Chosen problem and assessment: {encoded(selected).decode()}
Permitted module and landmarks: {encoded(option).decode()}

target is a fresh fully qualified MathFinLib theorem in this module.
opens contains only open, open scoped and universe commands. The supervisor imports MathFinLib.
For polymorphic results declare universe names here. Use the same named levels in the
interface and caller. Keep every general universe in the original problem.
interface is the entire Lean proposition. Include ALL binders and instances under ∀, including
the type and ambient model. Do not use variable commands. Preserve the old argument order where
possible. Keep lines under 95 columns and use the pinned version's idioms.
consumer is exactly one top-level theorem with proof, named ResearchUse, with no imports or
sections. Call the fully qualified new target exactly once in the proof, never the statement.
It should deduce an independently meaningful economic consequence, not merely restate the
conjecture, supply an unused proof or add an irrelevant conjunct. Replacing the call with the
baseline in the identical proof must break a genuine inference. Use no extra declarations,
macros, commands, options, holes, axiom shortcuts, native evaluation or automated search.
assignment is a plain-language brief to an independent mathematician. Include the EXACT
fully qualified target name in this brief. Specify all conventions,
quantifiers, binder order, name, and exact conclusions precisely enough to reproduce the type.
Do not give the proof, the held-out use or its name. Require a nondegenerate public example.
label can be the baseline's own landmark only if the new theorem strengthens it and retains the
previous result as a corollary. Otherwise choose a fresh thm:lower-kebab label with an honest dependency
on existing results. No invented uses. application is a fresh short PascalCase basename for the worked use.
Keep the existing API, models and full examples. Do not weaken the chosen mathematical question."""


def shared_levels(draft: dict) -> dict:
    """Give the hypothesis, full-type check and caller the same Lean universe scope."""
    opens, claim, use = draft["opens"].strip(), draft["interface"], draft["consumer"].strip()
    match = re.match(r"theorem ResearchUse\.\{([a-zA-Z]\w*(?:,\s*[a-zA-Z]\w*)*)\}", use)
    if match:
        levels = " ".join(x.strip() for x in match[1].split(","))
        opens += "\nuniverse " + levels
        use = "theorem ResearchUse" + use[match.end():]
    # Repeating a polymorphic type with Type* allocates a distinct level at
    # each declaration. Name just the one shared carrier. Never identify
    # several independent levels by guessing their order.
    if "Type*" in claim:
        if (claim.count("Type*") != 1 or use.count("Type*") != 1
                or "Type*" not in strip_comments(claim) or "Type*" not in strip_comments(use)
                or "uMathFin" in opens + claim + use):
            raise ValueError("Give each Type* an explicit shared universe name in opens")
        opens += "\nuniverse uMathFin"
        claim = claim.replace("Type*", "Type uMathFin")
        use = use.replace("Type*", "Type uMathFin")
    return dict(draft, opens=opens.strip(), interface=claim, consumer=use)


def check_code(draft: dict) -> str:
    """Model output is data for the offline Lean container, never host code."""
    if set(draft) != set(DRAFT["required"]) or not all(isinstance(x, str) and len(x) < 12000
                                                        for x in draft.values()):
        raise ValueError("Malformed draft fields")
    if not re.fullmatch(r"[A-Z][A-Za-z0-9]{2,65}", draft["application"]):
        raise ValueError("Use a PascalCase basename for the application")
    if not re.fullmatch(r"thm:[a-z0-9]+(-[a-z0-9]+)*", draft["label"]):
        raise ValueError("Invalid theorem label")
    opens = draft["opens"].strip()
    if not all(re.fullmatch(r"open (?:scoped )?[\w.]+(?: +[\w.]+)*|universe(?: +[a-zA-Z]\w*)+", ln)
               for ln in opens.splitlines()):
        raise ValueError("Provide only open commands and explicit universe declarations")
    target, use = draft["target"], draft["consumer"].strip()
    code = strip_comments(use)
    if (not re.match(r"theorem ResearchUse\b", code) or code.count(target) != 1
            or target not in code.partition(":= by")[2] or "ResearchUse" in draft["assignment"]
            or target not in draft["assignment"] or len(draft["assignment"]) < 110):
        raise ValueError("Need a precise brief and a separate ResearchUse proof calling the target")
    for source in (draft["interface"], code[len("theorem "):]):
        if re.search(r"(?m)^\s*(?:#|@|import\b|open\b|section\b|variable\b|namespace\b|end\b)"
                     r"|\b(?:sorry|admit|axiom|unsafe|run_cmd|native_decide|set_option|initialize|"
                     r"syntax|macro|elab|example|theorem|lemma|def|opaque|attribute)\b", source):
            raise ValueError("Only a proposition and one independent proof are allowed")
    return "import MathFinLib\n\n" + (opens + "\n\n" if opens else "") + use + "\n"


def prepare(book: Notebook, draft: dict, selected: dict, option: dict, root: Path) -> dict:
    use = check_code(draft)
    idx = DeclIndex.load(book.index)
    target, proposal = draft["target"], selected["proposal"]
    if not target_ok(target, idx):
        raise ValueError("The target must be fresh and fully qualified")
    application = f"MathFinLibExamples/Applications/{draft['application']}.lean"
    base = book.job["base"]
    files = subprocess.check_output(["git", "ls-tree", "-r", "--name-only", base, "--", application],
                                    cwd=author.REPO, timeout=30)
    if files:
        raise ValueError("Choose a fresh name for the application")
    nodes = json.loads(subprocess.check_output(["git", "show", f"{base}:docs/blueprint_nodes.json"],
                                               cwd=author.REPO, timeout=30))
    label = draft["label"]
    if any(n["label"] == label and n["name"] != proposal["baseline"] for n in nodes):
        raise ValueError("Other landmarks are outside this assignment")
    job = dict(book.job, contributor=book.data["contributor"], attempts=4,
               files=[idx.decls[proposal["baseline"]].path, application, "MathFinLibExamples.lean",
                      "MathFinLib/AxiomAudit.lean", "MathFinLib/Blueprint.lean",
                      "benchmarks/" + option["benchmark"], "docs/coverage.md"],
               entries=[option["entry"]], labels=[label], api=[target], axioms=[target],
               research=dict(baseline=proposal["baseline"], target=target, searches=2,
                             classify=True, challenge=True))
    brief = draft["assignment"].strip() + f"""

Implement the following independently reviewed formal specification exactly, including
the order of its implicit arguments. You may use different names for bound variables.
{draft['opens']}
{draft['interface']}

Respect the existing model and API. Extend {option['entry']} and its coverage, retain each
prior example and exact assumptions in the public text. Use the assigned label {label}
for the new result. Infer links in Lean. Include a curated axiom guard and a worked use in
{application}, listed in MathFinLibExamples. It answers a second financial question.
Avoid a degenerate illustration. Preserve credits
and leave generated files to the supervisor. Report a counterexample if the statement fails.
"""
    root.mkdir(mode=0o700, exist_ok=True)
    for name, data in {"Consumer.lean": use.encode(), "interface.txt": draft["interface"].strip().encode(),
                       "job.json": encoded(job), "task.txt": brief.encode(),
                       "issues.json": (book.root / "issues.json").read_bytes()}.items():
        guard = root / name
        if guard.exists() and guard.read_bytes() != data:
            raise ValueError(f"Changed draft input {name}")
        queue.write(guard, data)
    return queue.read_job(root)


def probes(draft: dict) -> str:
    """A failed closer sweep is inconclusive. A success stops the proposed statement."""
    goal = draft["interface"].strip()
    closers = "first | " + " | ".join(draft_gates.CLOSERS)
    parts = ["import MathFinLib", draft["opens"].strip()]
    for name, statement, tactic in [
            ("trivial", goal, "intros\n      first | rfl | (simp_all; done)"),
            ("vacuous", goal, "intros\n      exfalso\n      " + closers),
            ("refuted", f"¬ ({goal})", closers)]:
        parts.append(f"""example : True := by
  first
  | have _check : ({statement}) := by
      {tactic}
    trace "reject-draft-{name}"
    exact True.intro
  | exact True.intro""")
    return "\n\n".join(parts) + "\n"


def closed_probes(log: str) -> list[str]:
    """Lean's unused-tactic warning can quote a trace that never ran."""
    return [name for name in ("trivial", "vacuous", "refuted")
            if f"reject-draft-{name}" in log.splitlines()]


def heartbeat_only(log: str) -> bool:
    errors = draft_gates.parse_lean_output(log)["errors"]
    return bool(errors) and all(e.startswith("(deterministic) timeout") and "heartbeats" in e
                                for e in errors)


def retry_probes(source: str) -> str:
    """Give only the supervisor's standalone diagnostics a second finite budget."""
    return source.replace("example : True := by", "set_option maxHeartbeats 1000000 in\n"
                          "example : True := by")


def sweep_evidence(path: Path) -> list[Path]:
    files = []
    for name in ("sweep", "retry"):
        src, log, stamp = (path / (name + ext) for ext in (".lean", ".log", ".json"))
        files.extend([src, log, stamp])
        record = read(stamp)
        text = log.read_text()
        if record["log"] != queue.digest(log) or closed_probes(text):
            raise ValueError("The verified draft sweep changed or found a closure")
        if name == "retry" and src.read_text() != retry_probes((path / "sweep.lean").read_text()):
            raise ValueError("Retry changed the draft checks")
        if record["result"] == 0:
            return files
        if not heartbeat_only(text):
            break
    raise ValueError("The closer sweep gave no verdict, so nothing shows that the statement is not trivial. "
                     "State the same claim in terms that elaborate faster. " + text[-1500:])


def controls(path: Path, job: dict) -> None:
    """Keep completed Lean work when the shared slot is occupied between checks."""
    fingerprint = queue.inputs(path, job) | {"draft": queue.digest(path / "draft.json")}

    def checked(name, run):
        file = path / name
        receipt = file.with_suffix(".json")
        if receipt.exists():
            record = read(receipt)
            if record["inputs"] != fingerprint or record["log"] != queue.digest(file):
                raise Changed("Changed verification evidence")
            return record["result"], file.read_text()
        result, log = run()
        queue.write(file, log.encode())
        queue.write(receipt, encoded(dict(inputs=fingerprint, log=queue.digest(file), result=result)))
        return result, log

    ok, log = checked("controls.log", lambda: research.discriminate(path, job))
    if not ok:
        raise ValueError("The paired use failed, warned, or the baseline sufficed. " + log[-3600:])
    source = probes(read(path / "draft.json"))
    queue.write(path / "sweep.lean", source.encode())
    rc, log = checked("sweep.log", lambda: research.compile_probe(job, path, source, audit=False))
    if rc and heartbeat_only(log) and not closed_probes(log):
        retry = retry_probes(source)
        queue.write(path / "retry.lean", retry.encode())
        _, log = checked("retry.log", lambda: research.compile_probe(job, path, retry, audit=False))
    closed = closed_probes(log)
    if closed:
        raise ValueError("Lean closed these probes: " + ", ".join(closed) +
                         ". Correct the formalization without narrowing the question.")
    sweep_evidence(path)


def assess(book: Notebook, selected: dict, turns: int = 3) -> Path | None:
    """Generate a private use. A new blind reading and adverse review follow every revision."""
    proposal = selected["proposal"]
    option = next(o for o in read(book.root / "agenda.json")["options"]
                  if o["module"] == proposal["module"] and o["entry"] == proposal["entry"])
    prompt = specification(selected, option)
    if book.data["source"]:
        prompt += ("\nDo not narrow or reinterpret this operative source, including its "
                   "model assumptions, parameter range and conclusions.\n" + book.data["source"])
    repair = ""
    for i in range(1, turns + 1):
        book.check()
        raw = book.ask(f"draft-{i}", prompt + repair, DRAFT)
        path = book.root / f"design-{i}"
        path.mkdir(mode=0o700, exist_ok=True)
        queue.write(path / "submitted.json", encoded(raw))
        repair = "\nPrevious draft as data:\n" + encoded(raw).decode()
        try:
            draft = shared_levels(raw)
            queue.write(path / "draft.json", encoded(draft))
            job = prepare(book, draft, selected, option, path)
            controls(path, job)
        except ValueError as error:
            repair += "\nFix the formalization without narrowing the question. " + str(error)
            queue.write(path / "reason.txt", str(error).encode())
            continue
        blind = book.ask(f"reconstruct-{i}", f"""Read only the following Lean proposition and the
base library. Reconstruct the exact mathematical statement in plain language. Look for
vacuity, degenerate parameters, hidden assumptions, wrong conventions and an existing
result that would make this redundant. List what a tempting stronger reading would add.
{draft['opens']}
{draft['interface']}""", RECONSTRUCT)
        decision = book.ask(f"assess-{i}", f"""Independently compare the original remit and
proposal, the complete draft, and the blind reconstruction. Check definitions in source.
Try to find a counterexample, an unsupported assumption or different order of quantifiers.
Examine whether the caller genuinely distinguishes the intended result from weaker mathematics.
Reject a mere argument-count trick, a duplicate, a vacuous strengthening, hidden answer hints
or an exaggerated claim. Decline a false or uninteresting conjecture. Revise a mistranslation.
Proceed only when the semantics and economic use are convincing.
Remit: {book.data['topic']}
Where present, check every assumption and conclusion against the original source.
Reject loss of scope or a surrogate result. Source: {book.data['source']}
{encoded(dict(selected=selected, draft=draft, reconstruction=blind)).decode()}""", ASSESS)
        if decision["decision"] == "proceed":
            return path
        if decision["decision"] == "decline":
            break
        if decision["decision"] != "revise":
            raise Unusable("Invalid fidelity decision")
        repair += "\nAddress this independent review: " + encoded(decision).decode()
    return None
