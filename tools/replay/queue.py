"""Bounded, resumable private contributions. Never publishes, merges or changes the checkout."""
from __future__ import annotations

import argparse
import fcntl
import json
import os
from pathlib import Path
import re
import subprocess
import time

from . import author, engine, integrate, interactive, premises, reach, research, review
from tools.verify.decl_index import DeclIndex
from tools.verify.library import imports

INPUTS = ("job.json", "task.txt", "Consumer.lean", "issues.json")
REPAIRS = 2  # rounds lost to a failed check that do not count as attempts


write = author.write


def save(root: Path, state: dict, phase: str, note: str = "") -> None:
    state.update(phase=phase, note=note, time=int(time.time()))
    write(root / "state.json", (json.dumps(state, indent=2, ensure_ascii=False) + "\n").encode())


def load(root: Path) -> dict:
    path = root / "state.json"
    return json.loads(path.read_text()) if path.exists() else {"phase": "new", "round": 0, "calls": 0}


def digest(path: Path) -> str:
    return author.sha(path.read_bytes())


def controller() -> str:
    """Don't resume a partially judged patch under a different set of checks or instructions."""
    files = [*author.HERE.glob("*.py"), author.HERE / "interactive.txt", author.HERE / "explore.txt",
             author.HERE / "Axioms.lean",
             author.REPO / "MathFinLibTools/Blueprint.lean"]
    files.extend(author.HERE.parent / "verify" / f"{name}.py" for name in
                 ("library", "decl_index", "decl_diff", "mathfinlib_index", "blueprint_issues",
                  "draft_gates", "trunk_reach", "proof_obligation"))
    return author.sha("".join(digest(p) for p in sorted(files)).encode())


def inputs(root: Path, job: dict) -> dict:
    index = Path(job["context"]) / "decl-index.json"
    names = list(INPUTS) + [p for p in ("source.patch", "feedback.txt", "interface.txt")
                            if (root / p).exists()]
    return {p: digest(root / p) for p in names} | {
        "decl-index.json": digest(index), "controller": controller()}


def claims(job: dict) -> set[str]:
    # Aggregate files are common to most contributions. Library modules and named
    # obligations, by contrast, should have only one owner in an unattended batch.
    return set(job["labels"] + job["entries"] + job["api"] + job["axioms"]) | {
        f for f in job["files"] if f.startswith("MathFinLib/")
        and f not in {"MathFinLib/Blueprint.lean", "MathFinLib/AxiomAudit.lean"}}


def reserved(root: Path) -> set[str]:
    """Library modules that belong to the other assignments of the same batch."""
    owned = set()
    for path in root.parent.glob("*/job.json"):
        if path.parent != root:
            try:
                owned |= claims(json.loads(path.read_text()))
            except (OSError, ValueError, KeyError, TypeError):
                continue  # an unreadable assignment never runs, so it owns nothing
    return {f for f in owned if f.startswith("MathFinLib/")}


def scope(root: Path, job: dict) -> str:
    """What the author may do. The readers get the same text, so they ask only for possible fixes."""
    text = f"""
Assigned files: {", ".join(job["files"])}
Assigned public names: {json.dumps(job["api"])}
Beyond these the author may edit up to {integrate.MODULES} other existing library modules and add
applications in MathFinLibExamples/Applications/ with their line in {integrate.INDEX}.
Up to {integrate.NAMES} more public declarations are accepted if something in the library, the
application or the corpus entry uses them. Existing public statements, names and credits stay as they
are. The assignment names the new blueprint nodes, so a supporting lemma gets no tag of its own.
New library modules, tools, tests and generated files are closed. So is docs/references.bib,
unless it is assigned, because nobody here can check a new citation against its source. The author
cites existing keys and names a missing source in the report. A missing citation is not a fix.
The verifier refuses a change after which more than {integrate.ROWS} corpus entries need a new check."""
    others = reserved(root)
    return text + ("\nTaken by other assignments: " + ", ".join(sorted(others)) if others else "")


def read_job(root: Path) -> dict:
    job = json.loads((root / "job.json").read_text())
    if "contributor" in job:
        name = job["contributor"]
        if not isinstance(name, str) or not name.strip() or name.strip() != name or not name.isprintable():
            raise ValueError("Supply the contributor's name on one line")
    base = job["base"]
    if not re.fullmatch("[0-9a-f]{40}", base) or job["image"] != (
            "ghcr.io/formal-applied-math/mathfinlib-verify:" + base):
        raise ValueError("Require the full base and matching published image")
    for role in engine.ROLES:
        engine.chosen(job, role)
    if job["ref"] not in {"HEAD", "origin/main", "pinned"} or type(job["attempts"]) is not int or not (
            1 <= job["attempts"] <= 4):
        raise ValueError("Use HEAD, origin/main or pinned, and 1 to 4 attempts")
    if "live" in job and (type(job["live"]) is not bool or job["live"] and job["ref"] != "origin/main"):
        raise ValueError("Live assignments must follow origin/main")
    for key in ("files", "entries", "labels", "api", "axioms"):
        values = job[key]
        if not isinstance(values, list) or (not values and key != "api") or not all(
                isinstance(v, str) and re.fullmatch(r"[\w./:'-]+", v)
                and not v.startswith("-") for v in values):
            raise ValueError(f"Invalid assignment field {key}")
    integrate.validate(job["files"], job)
    if not (root / "task.txt").read_text().strip() or imports(
            (root / "Consumer.lean").read_text()) != ["MathFinLib"]:
        raise ValueError("Require a task and an independent MathFinLib consumer")
    context = Path(job["context"])
    if (not context.is_absolute() or not (context / "decl-index.json").is_file()
            or not all((context / p).is_dir() for p in
            ("BrownianMotion/BrownianMotion", "mathlib/Mathlib"))
            or root.is_relative_to(context.resolve()) or context.resolve().is_relative_to(root)):
        raise ValueError("Keep the pinned references separate from job data")
    if "research" in job:
        research.validate(job, root)
    elif (root / "interface.txt").exists():
        raise ValueError("Only research jobs test a hypothetical interface")
    return job


def current(job: dict) -> bool:
    if job["ref"] == "pinned":
        # Main moves several times a day. The base must stay one of its commits, and the source
        # is rechecked on the newest one (recheck.py) before anyone is asked to merge it.
        code = subprocess.run(["git", "merge-base", "--is-ancestor", job["base"], "origin/main"],
                              cwd=author.REPO, timeout=20).returncode
        if code not in (0, 1):
            raise RuntimeError("Git cannot compare the base with main")
        return code == 0
    ref = subprocess.check_output(["git", "rev-parse", "--verify", job["ref"]], cwd=author.REPO,
                                  text=True, timeout=20).strip()
    if job["base"] != ref:
        return False
    if job.get("live", False):
        upstream = subprocess.check_output(["git", "ls-remote", "origin", "refs/heads/main"],
                                           cwd=author.REPO, text=True, timeout=45).split()
        return upstream[:1] == [ref]
    return True


def check_state(root: Path, job: dict, state: dict) -> None:
    if inputs(root, job) != state.get("inputs") or not current(job):
        raise ValueError("Assignment, controller, index or base changed. Start a new job")
    for name, sha in state.get("artifacts", {}).items():
        if not (root / name).is_file() or digest(root / name) != sha:
            raise ValueError(f"Evidence changed: {name}")
    out = root / f"round-{state['round']}"
    panel = state.get("panel", {})
    for lens, answer in panel.items():
        if lens not in review.LENSES or answer != json.loads((out / f"{lens}.json").read_text()):
            raise ValueError("Review checkpoint disagrees with the saved verdict")
        path = out / f"{lens}.receipt.json"
        receipt = json.loads(path.read_text())
        if (str(path.relative_to(root)) not in state["artifacts"]
                or receipt["state"] != "turn_completed" or receipt["lens"] != lens
                or receipt["patch_sha256"] != digest(out / "verified.patch")
                or json.loads(receipt["report"]) != answer):
            raise ValueError("Review does not match the checked patch and reader")
    if state["phase"] in {"challenge", "challenge_check", "maintainer_review"}:
        verified = str((out / "verified.patch").relative_to(root))
        if (panel.keys() != review.LENSES.keys() or verified not in state["artifacts"]
                or any(review.decision(review.verdict(v)) != "advance" for v in panel.values())):
            raise ValueError("Incomplete review checkpoint")
        if state["phase"] == "maintainer_review":
            if state["note"] != verified:
                raise ValueError("Wrong reviewed patch")
            if job.get("research", {}).get("challenge") and not all(
                    f"challenge/{p}" in state["artifacts"]
                    for p in ("proof.lean", "proof.log", "receipt.json", "finding.txt")):
                raise ValueError("Missing post-review experiment")


def record(root: Path, state: dict, path: Path, data: bytes) -> None:
    write(path, data)
    state["artifacts"][str(path.relative_to(root))] = author.sha(data)


def retry(root: Path, job: dict, state: dict, feedback: str, *, failed: bool = False) -> None:
    """``failed`` marks a source the verifier refused. No reader has judged that round."""
    state["repairs"] = state.get("repairs", 0) + failed
    if state["round"] - min(state["repairs"], REPAIRS) >= job["attempts"]:
        save(root, state, "exhausted", feedback[:500])
        return
    state["feedback"] = feedback[-6000:]
    save(root, state, "author", "Rework the last source using the saved evidence")


def object_to(root: Path, job: dict, state: dict, report: str, before: dict) -> None:
    """An author who changes nothing may be right: a false statement, or a fix that cannot be made.
    A second author tests the reasons. If that one changes nothing either, the maintainer decides."""
    reasons = report.strip() or "No reason was given."
    if "objection" in state:
        save(root, state, "blocked", "Two authors in turn changed nothing. The second one says:\n" + reasons[:3000])
        return
    state["objection"] = reasons
    fixes = {k: r["fixes"] or [r["evidence"]] for k, r in before.get("panel", {}).items()
             if review.decision(r) == "revise"}
    asked = json.dumps(fixes, ensure_ascii=False) if fixes else before.get("feedback", "")
    retry(root, job, state, "An earlier author changed nothing and gave the reasons below. Test each one against "
          "the sources and in Lean. Where one fails, do the work. If all of them hold, change nothing and confirm "
          f"them in your report.\n{reasons[:2400]}\n\nWhat had been asked:\n{asked[:3200]}", failed=True)


def repair_log(path: Path) -> str:
    """Give the author diagnostics without the held-out proof, goal or declaration name."""
    log = path.read_text(errors="replace")
    before, started, tail = log.partition("checking independent downstream use\n")
    if started:
        _, passed, after = tail.partition("independent downstream use passed\n")
        if not passed:
            if "verified downstream proof " in tail:
                return ("The economic use of your theorem elaborated, but the theorem does not "
                        "imply the full assigned statement. The supervisor applies it to the "
                        "assigned hypotheses, in any argument order. Compare each hypothesis and "
                        "conclusion with the assignment: an added assumption, a narrower range or a "
                        "missing conclusion fails. If the task requires the same inputs as an "
                        "existing theorem, preserve its fully elaborated binder order. Report a "
                        "conflict. Do not weaken the conclusion or discard existing uses.")
            return ("The independent downstream use failed. Recheck the full assigned statement "
                    "and its assumptions from an umbrella-only import.")
        log = before + after
    return "\n".join(line for line in log.splitlines() if "Consumer.lean" not in line)[-5000:]


def investigate(root: Path, job: dict, state: dict, budget: int) -> int:
    """The control and each scratch check resume without repeating model calls."""
    phase = state["phase"]
    if phase == "control":
        ok, log = research.discriminate(root, job)
        record(root, state, root / "control.log", log.encode())
        if ok:
            if (root / "interface.txt").is_file():
                advice = reach.forecast(root, job)
                if advice:
                    record(root, state, root / "architecture.txt", advice.encode())
            save(root, state, "explore")
        else:
            save(root, state, "blocked", "The proposed use failed, already works or is inconclusive. See control.log")
        return 0
    challenge = phase in {"challenge", "challenge_check"}
    names = ("challenge",) if challenge else research.routes(job, state["artifacts"])
    prior = b""
    if challenge:
        verified = f"round-{state['round']}/verified.patch"
        prior = (root / verified).read_bytes()
        if not prior or author.sha(prior) != state["artifacts"][verified]:
            raise ValueError("Missing or altered reviewed solution")
    pending_checks = [name for name in names if f"{name}/proof.log" not in state["artifacts"]]
    if not pending_checks:
        raise ValueError("All research results already recorded")
    lab = root / pending_checks[0]
    if phase in {"probe", "challenge_check"}:
        ok, log = research.verify(job, lab, (lab / "proof.lean").read_text(), prior=prior)
        record(root, state, lab / "proof.log", log.encode())
        if ok:
            receipt = json.loads((lab / "receipt.json").read_text())
            record(root, state, lab / "finding.txt",
                   (receipt["report"][:6000] or "The turn ran out of time before its report.").encode())
            if not challenge and job["research"].get("classify"):
                role = research.classification((lab / "proof.lean").read_text(), log)
                record(root, state, lab / "scope.txt", role.encode())
                if role == "refutation":
                    save(root, state, "blocked", "Lean accepted the negation of the entire "
                         f"specified claim in {lab.name}/proof.lean. Preserve the counterexample.")
                    return 0
        if challenge:
            if ok:
                save(root, state, "maintainer_review", verified)
            else:
                save(root, state, "blocked", "Post-review experiment failed independent verification")
        elif len(pending_checks) > 1:
            save(root, state, "explore", "Independent second search pending")
        elif "synthesis" not in names and "synthesis" in research.routes(job, state["artifacts"]):
            save(root, state, "explore", "Verified fragments leave a gap. Try a new decomposition")
        elif any(f"{name}/finding.txt" in state["artifacts"] for name in names):
            save(root, state, "author", "Independent scratch check completed")
        else:
            save(root, state, "blocked", "Scratch result failed independent verification")
        return 0
    if not budget:
        return 0
    task = (root / "task.txt").read_text()
    if challenge:
        task = research.challenge_task(job, task, state["panel"]["economics"])
    elif lab.name == "research":
        task += premises.suggestions(Path(job["context"]) / "decl-index.json",
                                     job["research"]["baseline"])
        if "architecture.txt" in state["artifacts"]:
            task += "\n" + (root / "architecture.txt").read_text()
    if lab.name == "alternative":
        task += ("\nWork backwards from the claimed financial use. Try to falsify it at the "
                 "boundary of the hypotheses. Seek a structural argument via a general law "
                 "already available to the caller. Identify the weakest link and prove it. "
                 "If the claim is false, prove a counterexample under its actual assumptions.")
    if lab.name == "synthesis":
        task += ("\nTwo different searches have left a genuine gap. Inspect the verified "
                 "fragments below. Work backwards from the full type, list the missing "
                 "implications and isolate the one neither approach resolves. Split that "
                 "step into independently checkable lemmas using existing financial "
                 "objects. Try a different decomposition if the first one fails. Rebuild "
                 "the complete argument in one scratch file, without assuming any intermediate "
                 "claim. If you can only make partial progress, prove a new missing link. "
                 "Identify any residual mathematical obstruction precisely.")
        task += research.guidance(root, job, state["artifacts"])
    if not challenge and job["research"].get("classify"):
        task += ("\nThe supervisor separately tests the exact type of @MathFinProbe.result. "
                 "If the proposed theorem is false, state and prove its complete negation, "
                 "with the quantifiers inside the negation. Otherwise aim to prove the full "
                 "type. A verified, reusable intermediate result is preferable to a gap.")
    pending = state.copy()
    state["calls"] += 1
    save(root, state, "calling", "explore " + lab.name)
    try:
        receipt = interactive.run(job["base"], job["image"], Path(job["context"]),
                                  task, lab, explore=True, prior=prior,
                                  spec=engine.chosen(job, "author"))
    except interactive.SlotBusy as e:
        save(root, pending, phase, str(e))
        raise integrate.Busy(str(e)) from e
    except engine.Refused as e:
        save(root, pending, phase, str(e))
        raise
    if receipt["state"] not in engine.CHECKABLE or not receipt["checks"]:
        raise RuntimeError(f"No completed mathematical experiment. Inspect {lab.name}/receipt.json")
    if receipt["changed"] or (lab / "candidate.patch").read_bytes():
        save(root, state, "blocked", "Research changed sources beyond the scratch file")
        return 1
    record(root, state, lab / "proof.lean", research.scratch(lab).encode())
    state["artifacts"][f"{lab.name}/receipt.json"] = digest(lab / "receipt.json")
    save(root, state, "challenge_check" if challenge else "probe")
    return 1


def step(root: Path, job: dict, state: dict, budget: int) -> int:
    """A checkpoint precedes every billable operation. A lost response is never billed again."""
    phase = state["phase"]
    if phase == "new":
        state.update(inputs=inputs(root, job), artifacts={})
        if (root / "source.patch").exists():
            state.update(source="source.patch", round=1)
            if (root / "feedback.txt").exists():
                notes = (root / "feedback.txt").read_text().strip()
                if not notes:
                    raise ValueError("A resubmission needs a concrete review")
                retry(root, job, state, notes)
            else:
                save(root, state, "check")
        else:
            if (root / "feedback.txt").exists():
                raise ValueError("Review supplied without the source it concerns")
            save(root, state, "control" if "research" in job else "author")
        return 0
    if phase in {"blocked", "exhausted", "stale", "interrupted"}:
        return 0
    try:
        check_state(root, job, state)
    except ValueError as e:
        save(root, state, "stale", str(e))
        return 0
    if phase == "maintainer_review":
        return 0
    if phase == "calling":
        save(root, state, "interrupted", "Uncertain model exit. Inspect the saved turn before retrying")
        return 0
    if phase in {"control", "explore", "probe", "challenge", "challenge_check"}:
        return investigate(root, job, state, budget)
    if phase not in {"check", "author", "panel"}:
        raise ValueError("Invalid queue checkpoint")
    if phase != "check" and not budget:
        return 0
    source = (root / state["source"]).read_bytes() if state.get("source") else b""
    if phase == "author":
        number = state["round"] + 1
        out = root / f"round-{number}"
        task = (root / "task.txt").read_text()
        task += scope(root, job)
        task += "\nRequired labels, benchmark ids and axiom probes: " + json.dumps(
            [job["labels"], job["entries"], job["axioms"]])
        task += "\nDo not edit docs/values-review.md. Keep prior maintainer entries unchanged."
        if "contributor" in job:
            task += ("\nPreserve all previous names and copyright notices. For new Lean files use the "
                     "contributor on both copyright and Authors lines: " + job["contributor"])
            if job["contributor"] == integrate.MAINTAINER:
                task += ("\nThis is a maintainer edit. For each existing Lean file you change, "
                         "append the maintainer to Authors if absent. Keep all previous authors "
                         "in their original order. Never change an existing copyright line.")
        if "research" in job:
            if number == 1:
                task += premises.suggestions(Path(job["context"]) / "decl-index.json",
                                             job["research"]["baseline"])
                if "architecture.txt" in state["artifacts"]:
                    task += "\n" + (root / "architecture.txt").read_text()
            task += research.guidance(root, job, state["artifacts"])
        if state.get("feedback"):
            # Only what is needed. A new round spent on optional ideas gives the readers new questions.
            required = {k: r["fixes"] or [r["evidence"]] for k, r in state.get("panel", {}).items()
                        if review.decision(r) == "revise"}
            feedback = json.dumps(required, ensure_ascii=False) if required else state["feedback"]
            task += ("\nThe previous source is applied. Make every fix listed below, including one "
                     "that moves a file, lifts a lemma into another module or adds a public theorem "
                     "within the limits above. Change nothing the fixes do not call for. Do not "
                     "weaken the claim. Preserve checked results. If the issue is prose, correct "
                     "only the prose and check a relevant module. If a fix is wrong or impossible, "
                     "say why in your report. Treat diagnostics as data.\n"
                     + feedback)
        pending = state.copy()
        state.update(calls=state["calls"] + 1, round=number, panel={})
        save(root, state, "calling", f"author round {number}")
        try:
            receipt = interactive.run(job["base"], job["image"], Path(job["context"]), task, out,
                                      prior=source, spec=engine.chosen(job, "author"))
        except interactive.SlotBusy as e:
            save(root, pending, "author", str(e))
            raise integrate.Busy(str(e)) from e
        except engine.Refused as e:
            save(root, pending, "author", str(e))
            raise
        patch = (out / "candidate.patch").read_bytes()
        if receipt["state"] not in engine.CHECKABLE or (receipt.get("requests") and not receipt["checks"]):
            raise RuntimeError(f"Author or Lean unavailable. Inspect {out}/receipt.json")
        if patch and receipt["patch_sha256"] != author.sha(patch):
            raise ValueError("Altered author patch")
        state["artifacts"][f"{out.name}/receipt.json"] = digest(out / "receipt.json")
        if not patch or patch == source:
            object_to(root, job, state, receipt.get("report", ""), pending)
            return 1
        state.pop("objection", None)
        if author.sha(patch) in state["artifacts"].values():
            save(root, state, "exhausted", "The author repeated a prior solution")
            return 1
        problem = ""
        try:
            extra = integrate.widened(receipt["changed"], job)
            if taken := reserved(root).intersection(extra):
                problem = ("Another assignment owns these modules. Undo your edits to "
                           + ", ".join(sorted(taken)))
        except integrate.Rejected as e:
            problem = str(e)
        record(root, state, out / "source.patch", patch)
        state["source"] = str((out / "source.patch").relative_to(root))
        if problem:
            retry(root, job, state, problem, failed=True)
        else:
            save(root, state, "check")
        return 1

    out = root / f"round-{state['round']}"
    out.mkdir(exist_ok=True)
    if phase == "check":
        try:
            result = integrate.assemble(job, root, out, source)
        except integrate.Damaged as e:
            record(root, state, out / "recovery.patch", e.retained)
            state["source"] = str((out / "recovery.patch").relative_to(root))
            retry(root, job, state, str(e), failed=True)
            return 0
        except integrate.Rejected as e:
            detail = repair_log(out / "checks.log")
            retry(root, job, state, f"{e}\n{detail}", failed=True)
            return 0
        record(root, state, out / "verified.patch", result)
        for name in ("checks.log", "nodes.json", "candidate-index.json", "proposal.md",
                     "provenance.json"):
            state["artifacts"][str((out / name).relative_to(root))] = digest(out / name)
        if (out / "frontier-index.json").exists():
            state["artifacts"][f"{out.name}/frontier-index.json"] = digest(out / "frontier-index.json")
        state["panel"] = {}
        save(root, state, "panel")
        return 0

    lens = next(k for k in review.LENSES if k not in state["panel"])
    pending = state.copy()
    state["calls"] += 1
    save(root, state, "calling", lens)
    verified = out / "verified.patch"
    try:
        answer = review.verdict(review.evaluate(job, root, out, verified.read_bytes(), lens,
                                                scope=scope(root, job)))
    except engine.Refused as e:
        save(root, pending, "panel", str(e))
        raise
    state["panel"][lens] = answer
    state["artifacts"][f"{out.name}/{lens}.receipt.json"] = digest(out / f"{lens}.receipt.json")
    record(root, state, out / f"{lens}.json", json.dumps(answer, indent=2).encode())
    try:
        check_state(root, job, state)
    except ValueError as e:
        save(root, state, "stale", str(e))
        return 1
    if answer["decision"] == "stop":
        save(root, state, "blocked", "A reviewer questions the assignment or its economic meaning")
    elif state["panel"].keys() != review.LENSES.keys():
        save(root, state, "panel")
    else:
        decisions = {review.decision(v) for v in state["panel"].values()}
        if "revise" in decisions:
            retry(root, job, state, json.dumps(state["panel"], ensure_ascii=False))
        elif job.get("research", {}).get("challenge"):
            save(root, state, "challenge", "Testing the reviewed result in a separate use")
        else:
            save(root, state, "maintainer_review", str(verified.relative_to(root)))
    return 1


def freeze(queue: Path, limit: int) -> None:
    """Fix the assignments and a lifetime model budget before the first turn."""
    if not queue.is_dir() or queue.resolve().is_relative_to(author.REPO) or not 1 <= limit <= 32:
        raise ValueError("Use a private queue and a call limit from 1 to 32")
    with (queue / ".lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        plan = queue / "batch.json"
        if plan.exists() or any(queue.glob("*/state.json")):
            raise ValueError("Freeze a fresh queue once, before any execution")
        assignments = {}
        jobs = []
        owned = set()
        base = index = None
        for path in sorted(queue.glob("*/job.json")):
            root = path.parent
            job = read_job(root)
            if ("research" not in job or not (root / "interface.txt").is_file()
                    or any(p.is_dir() for p in root.iterdir()) or not current(job)):
                raise ValueError(f"Require fresh, current research with a proposed interface: {root}")
            if claims(job) & owned:
                raise ValueError(f"Overlapping assignment: {root}")
            owned.update(claims(job))
            fingerprints = inputs(root, job)
            if base is None:
                base, index = job["base"], DeclIndex.load(Path(job["context"]) / "decl-index.json")
                index_hash = fingerprints["decl-index.json"]
            if base != job["base"] or index_hash != fingerprints["decl-index.json"]:
                raise ValueError("Freeze one base and index together")
            baseline = index.decls[job["research"]["baseline"]]
            if baseline.private or baseline.kind not in {"theorem", "lemma"}:
                raise ValueError("Use a public baseline")
            nodes = reach.proved(base)
            if nodes and not reach.ground(index, nodes, baseline.module, (root / "interface.txt").read_text()):
                raise ValueError(f"Nothing in {baseline.module} or in the statement of {root.name} rests on the "
                                 "blueprint, so its new landmark would stand alone. Choose another module or make "
                                 "the link to a proved landmark part of the question")
            assignments[root.name] = dict(inputs=fingerprints, module=baseline.module,
                                          target=job["research"]["target"])
            jobs.append(job)
        if not assignments:
            raise ValueError("No assignments to freeze")
        data = dict(base=base, limit=limit, assignments=assignments)
        if len(jobs) > 1:
            data["joint_warning"] = reach.forecast(queue, dict(
                base=base, context=jobs[0]["context"], cohort=jobs))
        write(plan, (json.dumps(data, indent=2, sort_keys=True) + "\n").encode())
        for name in assignments:
            save(queue / name, dict(batch=digest(plan), calls=0, round=0), "new")


def batch_budget(queue: Path) -> tuple[dict, int]:
    """Check the denominator, including jobs that have failed or have yet to start."""
    plan = queue / "batch.json"
    if not plan.exists():
        if any(re.search(r'^  "batch":', p.read_text(), re.M) for p in queue.glob("*/state.json")):
            raise ValueError("Missing batch plan")
        return {}, 32
    data = json.loads(plan.read_text())
    if set(data["assignments"]) != {p.parent.name for p in queue.glob("*/job.json")}:
        raise ValueError("Frozen job list changed")
    remaining = data["limit"]
    for name, item in data["assignments"].items():
        root = queue / name
        state = load(root)
        if (state.get("batch") != digest(plan)
                or inputs(root, read_job(root)) != item["inputs"]):
            raise ValueError(f"Changed frozen inputs or missing checkpoint: {name}")
        # Count receipts from earlier rounds as well. A call in flight may have
        # reserved its slot without having written the response.
        completed = sum(1 for _ in root.glob("*/*receipt.json"))
        calls = state["calls"]
        if type(calls) is not int or not 0 <= calls - completed <= int(
                state["phase"] in {"calling", "interrupted"}):
            raise ValueError(f"Inconsistent model call count: {name}")
        remaining -= calls
    if remaining < 0:
        raise ValueError("Batch call limit exceeded")
    return data, remaining


# ``drain`` returns 0 when every job awaits the maintainer, 2 after a refusal or a fault of the machine,
# 3 when nothing more can be done now and this when another Lean run held the compiler throughout.
WAITING = 4


def drain(queue: Path, budget: int, wait_lean: int = 0, *, stop: Path | None = None) -> int:
    """Run one step per job at a time. Failed tasks do not displace unrelated work."""
    if not 0 <= budget <= 32:
        raise ValueError("Use a finite call budget between zero and 32")
    if not 0 <= wait_lean <= interactive.MAX_WAIT:
        raise ValueError(f"Use a Lean wait budget of at most {interactive.MAX_WAIT} seconds")
    if not queue.is_dir() or queue.resolve().is_relative_to(author.REPO):
        raise ValueError("Use a private directory outside the checkout")
    def paused():
        return (queue / "STOP").exists() or (stop is not None and stop.exists())

    idle = interactive.WaitBudget(wait_lean, paused)
    spent = 0
    sleeping = set()
    waiting = set()
    with (queue / ".lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        try:
            plan, remaining = batch_budget(queue)
        except (ValueError, KeyError, TypeError, OSError) as e:
            print("Invalid batch", e, flush=True)
            return 3
        budget = min(budget, remaining)
        jobs = [p.parent for p in sorted(queue.glob("*/job.json"))]
        # Existing reservations take precedence over newly added job folders.
        reserved = set()
        for root in sorted(jobs, key=lambda p: not (p / "state.json").exists()):
            try:
                state = load(root)
                if state["phase"] in {"blocked", "stale", "exhausted"}:
                    continue
                job = read_job(root)
                if not current(job) or ("inputs" in state and inputs(root, job) != state["inputs"]):
                    save(root, state, "stale", "Changed assignment, controller or base")
                    continue
                owned = claims(job)
                if owned & reserved:
                    save(root, state, "blocked", "Overlapping assignment: " +
                         ", ".join(sorted(owned & reserved)))
                else:
                    reserved.update(owned)
            except (OSError, TypeError, KeyError, ValueError) as e:
                print(root.name, "invalid job", e, flush=True)
                sleeping.add(root)
            except subprocess.SubprocessError as e:
                print(root.name, "cannot verify the base", e, flush=True)
                return 2
        while not paused():
            changed = False
            for root in jobs:
                if root in sleeping or root in waiting or paused():
                    continue
                if plan:
                    try:
                        if batch_budget(queue) != (plan, remaining - spent):
                            raise ValueError("Batch changed during execution")
                    except (ValueError, KeyError, TypeError, OSError) as e:
                        print("Invalid batch", e, flush=True)
                        return 3
                state = load(root)
                previous = state["phase"]
                try:
                    job = read_job(root)
                    with idle.active():
                        charged = step(root, job, state, budget - spent)
                    spent += charged
                    changed |= bool(charged) or state["phase"] != previous
                except (integrate.Busy, interactive.SlotBusy):
                    waiting.add(root)
                    print(root.name, "waiting for the Lean slot", flush=True)
                    continue
                except engine.Refused as e:
                    # The checkpoint before the call is already back in place.
                    print(root.name, "paused,", e, flush=True)
                    return 2
                except (ValueError, KeyError, TypeError, OSError) as e:
                    if state["phase"] == "calling":
                        save(root, state, "interrupted", str(e))
                        return 2
                    if author.machine(e):
                        save(root, state, state["phase"], str(e))
                        print(root.name, "paused", e, flush=True)
                        return 2
                    save(root, state, "blocked", str(e))
                    sleeping.add(root)
                except (subprocess.SubprocessError, RuntimeError) as e:
                    # Authentication, resource or process failures can affect the whole queue.
                    phase = "interrupted" if state["phase"] == "calling" else state["phase"]
                    save(root, state, phase, str(e))
                    print(root.name, "paused", e, flush=True)
                    return 2
                if state["phase"] != previous:
                    print(root.name, state["phase"], state["note"][:160], flush=True)
            if not changed and waiting and idle.seconds and not paused():
                pause = min(10, idle.seconds)
                time.sleep(pause)
                idle.seconds -= pause
                if interactive.slot_ready():
                    waiting.clear()
                continue
            if not changed:
                break
        code = status(queue)
        return WAITING if waiting and not paused() else code


def status(queue: Path) -> int:
    try:
        plan, remaining = batch_budget(queue)
    except (ValueError, KeyError, TypeError, OSError) as e:
        print(json.dumps({"invalid_batch": str(e)}))
        return 3
    rows = []
    for path in sorted(queue.glob("*/job.json")):
        root = path.parent
        try:
            state = load(root)
            if "inputs" in state or state["phase"] == "maintainer_review":
                check_state(root, read_job(root), state)
            rows.append(dict(job=root.name, phase=state["phase"], calls=state["calls"],
                             round=state["round"], note=state.get("note", "")[:300]))
        except (KeyError, ValueError, TypeError, OSError, subprocess.SubprocessError) as e:
            rows.append(dict(job=root.name, phase="stale", note=str(e)))
    if plan:
        for row in rows:
            row["module"] = plan["assignments"][row["job"]]["module"]
        ready = [r for r in rows if r["phase"] == "maintainer_review"]
        print(json.dumps(dict(base=plan["base"], assigned=len(rows), remaining=remaining,
                              joint_warning=plan.get("joint_warning", ""),
                              first_round=sum(r["round"] == 1 for r in ready),
                              maintainer_review=len(ready), jobs=rows), ensure_ascii=False, indent=2))
    else:
        print(json.dumps(rows, ensure_ascii=False, indent=2))
    return 0 if rows and all(r["phase"] == "maintainer_review" for r in rows) else 3


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("run", "status", "freeze"))
    parser.add_argument("queue", type=Path)
    parser.add_argument("--max-calls", type=int, default=4)
    parser.add_argument("--wait-lean", type=interactive.wait_seconds, default=300, metavar="SECONDS",
                        help="Total idle time to wait for the compiler between steps, at most 12 hours")
    args = parser.parse_args()
    queue = args.queue.resolve()
    if args.command == "freeze":
        freeze(queue, args.max_calls)
        print(digest(queue / "batch.json"), queue / "batch.json")
        return 0
    return status(queue) if args.command == "status" else drain(queue, args.max_calls, args.wait_lean)


if __name__ == "__main__":
    raise SystemExit(main())
