"""What the maintainer reads. Built from the saved records alone, with no model call."""
from __future__ import annotations

import json
from pathlib import Path

from tools.replay import author, queue

HEADLINES = {
    "ready": "Verified on current main and advanced by all three readers. Your review is next",
    "merge by hand": "Verified and advanced on its own base. Main changed the same lines since",
    "fails on main": "Verified and advanced on its own base, but it no longer passes on main",
    "not rechecked": "Verified and advanced on its own base. It could not be checked on main",
    "declined": "No question worth pursuing was found",
    "design rejected": "The question was chosen, but no formal statement passed its controls and readings",
    "exhausted": "The statement was accepted. No submission passed within the budget",
    "blocked": "Stopped by an objection to the assignment or by a conflict",
    "stale": "The base, the inputs or the code changed under the investigation",
    "interrupted": "A paid model call was lost. The runner never repeats such a call by itself",
    "stuck": "The same step failed three times without progress",
}


def _json(path: Path) -> dict:
    return json.loads(path.read_text()) if path.is_file() else {}


def costs(book: Path) -> dict:
    receipts = [json.loads(p.read_text()) for p in book.rglob("*receipt.json")]
    return dict(calls=len(receipts), usd=round(sum(r.get("cost_usd") or 0 for r in receipts), 2))


def readings(book: Path) -> list[tuple[str, dict]]:
    job = book / "jobs/investigation"
    rounds = sorted(job.glob("round-*"), key=lambda p: int(p.name.split("-")[1]))
    found = [(lens, _json(rounds[-1] / f"{lens}.json")) for lens in ("economics", "reuse", "register")
             ] if rounds else []
    return [(lens, v) for lens, v in found if v]


def render(name: str, record: dict, book: Path) -> str:
    chosen = _json(book / "selected.json").get("proposal", {})
    design = book / _json(book / "jobs/handoff.json").get("selected", "design-1")
    draft, state = _json(design / "draft.json"), _json(book / "jobs/investigation/state.json")
    spent = costs(book)
    lines = [f"# {name}", "", f"**{HEADLINES[record['outcome']]}.**", ""]
    reason = record.get("reason", "").strip()
    if reason.startswith("{"):
        # The queue keeps the readers' answers as its note. They are printed in full below.
        reason = "The last submission still had open findings from its readers."
    if reason:
        lines += [reason[:1500], ""]
    lines += [f"- Base: `{record.get('base', 'none')[:12]}`"]
    if record.get("head"):
        lines += [f"- Main at the last check: `{record['head'][:12]}`"]
    lines += [f"- Model calls: {spent['calls']}, reported cost ${spent['usd']}",
              f"- Submissions: {state.get('round', 0)}", f"- Evidence: `{book}`", ""]
    if chosen:
        lines += ["## Question", "", chosen["question"], "", f"Closest existing result: `{chosen['baseline']}`", "",
                  "**Assumptions proposed.** " + chosen["hypotheses"], "",
                  "**Why it matters.** " + chosen["economic_use"], ""]
        if chosen.get("scope_losses"):
            lines += ["**What the encoding loses from the source.** " + chosen["scope_losses"], ""]
    if draft:
        lines += ["## Statement", "", f"`{draft['target']}`", "", "```lean", draft["interface"].strip(), "```", ""]
    final = book / "jobs/investigation" / f"round-{state.get('round', 0)}" / "provenance.json"
    wider = _json(final)
    if wider.get("widened") or wider.get("public"):
        lines += ["## Beyond the assignment", "",
                  *(f"- edited `{p}`" for p in wider.get("widened", [])),
                  *(f"- new public name `{n}`" for n in wider.get("public", [])), ""]
    declined = _json(book / "declined.json")
    if declined:
        lines += ["## Why it was declined", "", declined["assessment"], ""]
    for lens, v in readings(book):
        lines += [f"## Reader: {lens} ({v['decision']})", "", "**Claim.** " + v["claim"], "",
                  "**Evidence.** " + v["evidence"], ""]
        lines += ["**Still needed.**", "", *("- " + fix for fix in v["fixes"]), ""] if v["fixes"] else []
        lines += ["**Next improvement.** " + v["upgrade"], ""]
    if record.get("patch"):
        where = record.get("head") or record["base"]
        lines += ["## To take it", "", "Read the statement and its prose first. In a clean checkout:", "", "```bash",
                  f"git switch -c {name} {where[:12]}", f"git apply --index {record['patch']}", "```", "",
                  "Then full CI. The readers judged the patch on its own base. Their verdicts are advice and do "
                  "not replace yours.", ""]
    return "\n".join(lines)


def deliver(home: Path, name: str, record: dict, book: Path, patch: bytes | None) -> None:
    out = home / "outbox" / name
    out.mkdir(mode=0o700, parents=True, exist_ok=True)
    if patch:
        queue.write(out / "contribution.patch", patch)
        record.update(patch=str(out / "contribution.patch"), patch_sha256=author.sha(patch))
    queue.write(out / "REPORT.md", render(name, record, book).encode())
