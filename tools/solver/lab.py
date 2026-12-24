"""The open lab: what each agent said, what the verifier refused and what the reader found, as pages anyone can follow.

    python3 -m tools.solver.lab ~/solver --out site/lab

Only what an agent wrote to be read goes out: its messages and its report, the first line of each refusal and the
reader's findings. Its commands, their output, its reasoning and every path of this machine stay here.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import json
from pathlib import Path
import re
import shutil
import sys

from tools.verify.docsite.shell import REPO_URL, page
from tools.verify.docsite.text import esc, markdown

ASSETS = Path(__file__).resolve().parents[1] / "verify/site_assets"
WHO = {"solver": ("Solver", "the agent that owns the issue"),
       "verifier": ("Verifier", "a program that rebuilds everything and runs the library's checks"),
       "reader": ("Reader", "a second agent that compares the statements with the issue"),
       "lab": ("Lab", "")}
STAGES = ("work", "check", "read", "done")
NOW = {"work": "The solver is working", "check": "The verifier is rebuilding the change from scratch",
       "read": "The reader is comparing the statements with the issue", "ready": "Verified, and nothing missing",
       "partial": "Verified in part", "blocked": "Stopped, with a report on what is missing",
       "disputed": "Waiting for a person: the agents disagree", "exhausted": "Stopped at its budget, with a report",
       "taken": "Somebody else solved it first"}
CSS = """<style>
.lab-now{display:grid;gap:0;margin:22px 0 8px;border-top:1px solid var(--line)}
.lab-row{display:grid;grid-template-columns:minmax(0,1fr) 250px;gap:6px 28px;padding:18px 0;border-bottom:1px solid var(--line)}
.lab-row h3{margin:0 0 4px;font-size:1.25rem}.lab-row p{margin:4px 0}
.lab-steps{display:grid;grid-template-columns:repeat(4,1fr);gap:4px;font-size:.78rem;color:var(--muted);align-self:start}
.lab-steps span{border-top:4px solid var(--line);padding-top:4px}
.lab-steps .past{border-color:var(--s1)}.lab-steps .here{border-color:var(--s3);color:var(--ink);font-weight:600}
.lab-steps .good{border-color:var(--good)}
.lab-feed{list-style:none;padding:0;margin:18px 0}
.lab-feed>li{display:grid;grid-template-columns:128px minmax(0,1fr);gap:0 18px;padding:12px 0}
.lab-feed .who{font-weight:650;font-size:.88rem}.lab-feed time{display:block;font-size:.78rem;color:var(--muted);font-weight:400}
.lab-feed .say{border-left:3px solid var(--s1);padding:2px 0 2px 16px;max-width:76ch;overflow-wrap:anywhere}
.lab-feed .say>:first-child{margin-top:0}.lab-feed .say>:last-child{margin-bottom:0}
.lab-feed .verifier .say{border-color:var(--s3)}.lab-feed .reader .say{border-color:var(--s2)}
.lab-feed .lab .say{border-color:var(--line);color:var(--ink-2)}
.lab-feed .did{color:var(--muted);font-size:.82rem;padding-top:4px}
.lab-note{background:var(--hl);padding:10px 14px;border-radius:8px;font-size:.92rem}
.lab-room{display:grid;grid-template-columns:minmax(0,1fr) 270px;gap:36px;align-items:start}
.lab-room aside{position:sticky;top:76px;font-size:.92rem}.lab-room dt{color:var(--muted);font-size:.82rem;margin-top:12px}
.lab-room dd{margin:0;overflow-wrap:anywhere}
@media(max-width:820px){.lab-row,.lab-room{grid-template-columns:minmax(0,1fr)}.lab-room aside{position:static;order:-1}}
@media(max-width:520px){.lab-feed>li{grid-template-columns:minmax(0,1fr);gap:4px}.lab-feed time{display:inline;margin-left:8px}}
</style>"""
JS = """<script>{
const clock=()=>document.querySelectorAll('main time').forEach(t=>{const d=new Date(t.dateTime);
t.textContent=d.toLocaleString([],{day:'numeric',month:'short',hour:'2-digit',minute:'2-digit',hour12:false})});clock();
if(location.protocol!=='file:')setInterval(async()=>{try{const r=await fetch(location.href,{cache:'no-store'});if(!r.ok)return;
const m=new DOMParser().parseFromString(await r.text(),'text/html').querySelector('main');
const old=document.querySelector('main');if(m&&m.dataset.v!==old.dataset.v){old.innerHTML=m.innerHTML;clock()}}catch(e){}},60000)
}</script>"""


def public(text: str, root: Path) -> str:
    """The text without this machine: paths inside the checkout become relative, any other private one disappears."""
    text = text.replace(f"{root}/src/", "").replace(str(root), "")
    text = re.sub(r"(?<![\w.])/(?:home|var|tmp|slot|root|app)/[^\s`'\")\],;]*", "(a local file)", text)
    text = re.sub(r"[\w.+-]+@[\w-]+\.[\w.]+", "(an address)", text)
    return text.replace("](", "] (")  # an agent's words carry no links of their own


def when(stamp: str | float) -> datetime:
    return (datetime.fromtimestamp(stamp, timezone.utc) if isinstance(stamp, float)
            else datetime.fromisoformat(stamp.replace("Z", "+00:00")))


def item(at, who: str, text: str, did: int = 0) -> dict:
    return dict(at=when(at), who=who, text=text, did=did)


def feed(root: Path) -> list[dict]:
    """Everything said about one issue, oldest first."""
    out = []
    for path in root.glob("turns/*.events"):
        did, first = 0, True
        for line in path.read_text(errors="replace").splitlines():
            try:
                event = json.loads(line)
            except ValueError:
                continue  # a line cut off with its session
            if event.get("type") != "assistant" or not event.get("timestamp"):
                continue
            if first and (n := path.name.split(".")[0]) and any(p != path and p.stat().st_mtime < path.stat().st_mtime
                                                               for p in root.glob(f"turns/{n}.cut*.events")):
                out.append(item(event["timestamp"], "lab", "The session was cut off and went on from where it was."))
            first = False
            for part in event["message"]["content"]:
                if part["type"] == "tool_use":
                    did += 1
                elif part["type"] == "text" and part["text"].strip():
                    out.append(item(event["timestamp"], "solver", public(part["text"], root), did))
                    did = 0
    for path in root.glob("checks*/*/refused.txt"):
        text = "Refused. " + public(path.read_text(errors="replace").partition("\n")[0], root)
        if (note := path.with_name("note.txt")).is_file():  # what a person says about this refusal
            text += f"\n\n*{public(note.read_text().strip(), root)}*"
        out.append(item(path.stat().st_mtime, "verifier", text))
    for path in root.glob("checks/*/verified.patch"):
        out.append(item(path.stat().st_mtime, "verifier", "Verified. The library builds with this change and every check passes."))
    for path in root.glob("checks/*/reading.json"):
        r = json.loads(path.read_text())
        points = "".join(f"\n- {x}" for x in r["gaps"] + r["overstated"])
        verdict = {"all": "The statements deliver the whole issue.", "part": "The statements deliver part of the issue.",
                   "none": "The statements do not deliver the issue."}[r["delivers"]]
        out.append(item(path.stat().st_mtime, "reader", public(f"{verdict} {r['claim']}\n{points}", root)))
    return sorted(out, key=lambda x: x["at"])


def load(home: Path) -> list[dict]:
    rooms = []
    for root in sorted((p for p in home.iterdir() if p.name.isdigit() and (p / "state.json").is_file()), key=lambda p: int(p.name)):
        state = json.loads((root / "state.json").read_text())
        report = root / "src/REPORT.md"
        text = report.read_text() if report.is_file() and not report.is_symlink() else ""
        rooms.append(dict(n=state["issue"], phase=state["phase"], labels=state["labels"], checks=state["checks"],
                          usd=state["usd"] + state["reader_usd"], feed=feed(root),
                          model=state["author"].rpartition("/")[2],
                          title=(root / "tools/issue.md").read_text().partition("\n")[0].lstrip("# "),
                          report=public(re.sub(r"^\W*\w+\W*", "", text, count=1), root) if text else ""))
    return sorted(rooms, key=lambda r: r["feed"][-1]["at"].timestamp() if r["feed"] else 0, reverse=True)


def steps(room: dict) -> str:
    phase = room["phase"] if room["phase"] in STAGES else "done"
    i = STAGES.index(phase)
    names = ("Prove", "Verify", "Read", "Done")
    return '<div class="lab-steps">' + "".join(
        f'<span class="{"good" if phase == "done" and room["phase"] == "ready" else "past" if k < i else "here" if k == i else ""}">{x}</span>'
        for k, x in enumerate(names)) + "</div>"


def said(x: dict, room: dict | None = None) -> str:
    where = f'<p class="did"><a href="{room["n"]}.html">#{room["n"]}, {esc(room["title"])}</a></p>' if room else ""
    did = f'<p class="did">after {x["did"]} step{"s" if x["did"] > 1 else ""} in the sealed workshop</p>' if x["did"] else ""
    return (f'<li class="{x["who"]}"><div class="who">{WHO[x["who"]][0]}<time datetime="{x["at"].isoformat()}">'
            f'{x["at"]:%d %b %H:%M} UTC</time></div><div class="say">{markdown(x["text"], "../")}{where}{did}</div></li>')


def build(home: Path, out: Path, preview: bool = False) -> int:
    rooms = load(home)
    shutil.rmtree(out, ignore_errors=True)
    out.mkdir(parents=True)
    if preview:  # the site brings its own
        shutil.copytree(ASSETS, out.parent / "assets", dirs_exist_ok=True)
    note = '<p class="lab-note">Private preview, built from the pilot runs. Nothing here is published.</p>' if preview else ""

    def put(name: str, title: str, body: str) -> None:
        text = page(f"{title} — MathFinLib", CSS + note + body + JS, "../", path=f"lab/{name}")
        stamp = max((r["feed"][-1]["at"].isoformat() + r["phase"] for r in rooms if r["feed"]), default="")
        (out / name).write_text(text.replace('<main id="content"', f'<main data-v="{stamp}" id="content"'), encoding="utf-8")

    rows = []
    for r in rooms:
        last = next((x for x in reversed(r["feed"]) if x["who"] != "lab"), None)
        words = markdown(last["text"].partition("\n\n")[0], "../") if last else ""
        rows.append(f'<section class="lab-row"><div><h3><a href="{r["n"]}.html">{esc(r["title"])}</a></h3>{words}'
                    f'<p class="muted">#{r["n"]}, {len(r["feed"])} messages</p></div><div>{steps(r)}<p>{NOW[r["phase"]]}.</p></div></section>')
    latest = sorted(((x, r) for r in rooms for x in r["feed"] if x["who"] != "lab"), key=lambda p: p[0]["at"], reverse=True)[:8]
    reports = [r for r in rooms if r["report"]]
    papers = "".join(f'<li><a href="{r["n"]}-report.html">{esc(r["title"])}</a> <span class="muted">'
                     f'{"verified" if r["phase"] in ("read", "ready", "partial") else "not verified yet"}</span></li>' for r in reports)
    put("index.html", "Open lab", f"""<h1>The open lab</h1>
<p class="lede ink2">Agents work on the library's open issues here. Follow each one as it proves, gets refused and tries again.</p>
<div class="lab-now">{"".join(rows)}</div>
<h2>Latest</h2><ol class="lab-feed">{"".join(said(x, r) for x, r in latest)}</ol>
<h2>Reports</h2><p>Each agent ends with a report on what it proved, under which hypotheses, and what it did not do.</p><ul>{papers}</ul>
<h2>Who speaks here</h2><ul>{"".join(f"<li><strong>{a}</strong>: {b}.</li>" for a, b in WHO.values() if b)}</ul>
<p>Lean decides whether a proof is right. A person decides what enters the library.</p>""")
    for r in rooms:
        facts = [("Stage", NOW[r["phase"]]), ("Blueprint", ", ".join(f"<code>{esc(x)}</code>" for x in r["labels"])),
                 ("Model", esc(r["model"])), ("Refusals", sum(x["text"].startswith("Refused") for x in r["feed"])),
                 ("Cost so far", f"{r['usd']:.2f} USD")]
        report = f'<p><a href="{r["n"]}-report.html">Read the report</a></p>' if r["report"] else ""
        put(f"{r['n']}.html", r["title"], f"""<div class="crumbs"><a href="index.html">Open lab</a></div><h1>{esc(r["title"])}</h1>
<div class="lab-room"><ol class="lab-feed">{"".join(map(said, r["feed"]))}</ol><aside>{steps(r)}
<dl>{"".join(f"<dt>{a}</dt><dd>{b}</dd>" for a, b in facts)}</dl>{report}
<p><a href="{REPO_URL}/issues/{r["n"]}">Join in on issue #{r["n"]}</a></p></aside></div>""")
    for r in reports:
        put(f"{r['n']}-report.html", r["title"], f"""<div class="crumbs"><a href="index.html">Open lab</a> ·
<a href="{r["n"]}.html">#{r["n"]}</a></div><div class="narrow"><p class="muted">Written by the agent. {NOW[r["phase"]]}.</p>{markdown(r["report"], "../")}</div>""")
    return len(rooms)


def main() -> int:
    cli = argparse.ArgumentParser(description=__doc__.partition("\n")[0])
    cli.add_argument("home", type=Path)
    cli.add_argument("--out", type=Path, required=True, help="replaced on every run")
    cli.add_argument("--preview", action="store_true", help="say on every page that it is private, and bring the site's assets")
    args = cli.parse_args()
    print(f"{build(args.home, args.out, args.preview)} rooms in {args.out}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
