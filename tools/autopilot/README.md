# Research that runs without an operator

A timer calls `tick`. Each tick continues the open investigation or starts the next one, one at a time.
The [notebook](../discovery/README.md) designs and proves, and the [queue](../replay/README.md) verifies.
This folder only decides what runs next, when to wait, when to give up and what to put in front of you.

**Nothing is published.** There is no pull request, issue, label or push. A finished investigation is a
report and a patch in a private folder. You decide what enters the library.

## Set it up

You need a full clone, Docker, `gh` signed in, the model's command line signed in, and
[uv](https://docs.astral.sh/uv/). Use a separate checkout that nobody edits.

```bash
root=~/.local/share/mathfin-autopilot
mkdir -p -m 700 "$root/home"
git clone https://github.com/formal-applied-math/mathfinlib "$root/code"
uv venv --python 3.12 "$root/venv"
uv pip install --python "$root/venv/bin/python" pytest pytest-asyncio
cat > "$root/home/config.json" <<'JSON'
{"contributor": "Your Name", "author": "claude/claude-sonnet-5-6", "reader": "claude/claude-sonnet-5-6"}
JSON
cp "$root"/code/tools/autopilot/mathfin-autopilot.{service,timer} ~/.config/systemd/user/
systemctl --user daemon-reload
systemctl --user enable --now mathfin-autopilot.timer
```

`loginctl enable-linger` keeps it running after you log out.

| Setting | Default | Meaning |
| --- | --- | --- |
| `contributor` | none | The name on new files. |
| `author`, `reader` | `codex` | `codex` or `claude/<model id>`, for writing and for judging. |
| `calls` | 32 | Model calls for one investigation, 13 to 32. |
| `weekly_calls`, `weekly_usd` | 96, 50 | No new investigation starts past either limit. A lost or cut call whose cost nobody reported is charged $2. Codex reports no cost. |
| `free_gb` | 10 | Disk to keep free. The image of a new main needs 30 GB on top of it. |
| `wait_lean` | 21600 | Seconds one tick may wait for the machine's Lean slot. |
| `standing` | true | With an empty inbox, ask an open question in the area rested longest. |

## Ask for something

Make a folder in `home/inbox` with a `remit.txt`. Add `source.txt` to have one result of a paper
translated, with its assumptions, notation and reference. Add `exclude.json`, a list of modules, to
keep some out. Folders run in name order, before any standing question. A request that cannot be used, or
that reuses the name of an earlier one, gets a `problem.txt` and does not hold up the others.

## Read what came out

`home/outbox/<name>/REPORT.md` gives the question, the exact Lean statement, the three readings, the
cost and the command that applies `contribution.patch`. Create a file named `reviewed` beside it to clear it
from the list in `status`.

| Ending | What it means |
| --- | --- |
| `ready` | Verified on the newest main with a finished build, and advanced by three readers. |
| `merge by hand` | Verified on its own base. Main has since changed the same lines, and the report names them. |
| `fails on main`, `not rechecked` | Verified on its own base only. |
| `declined`, `design rejected` | No question, or no faithful statement, survived the readings. |
| `exhausted`, `blocked` | The statement was accepted and the proof or its integration was not. |
| `stale` | The code, the base or the evidence changed under it. Nothing is handed over. |
| `interrupted`, `stuck` | The machine or the provider failed. This says nothing about the mathematics. |

A `ready` result still needs you. The readers can share the author's blind spots, and none of
them can tell you that the theorem is worth having.

## Stop, resume, upgrade

```bash
cd ~/.local/share/mathfin-autopilot/code
auto() { ../venv/bin/python -m tools.autopilot "$1" ~/.local/share/mathfin-autopilot/home; }
auto status        # what is open, what it waits for and since when, what waits for you, this week's use
auto stop          # pause at the next step boundary
auto drain         # finish the open investigation and start nothing new
auto go            # resume
auto acknowledge   # after three machine faults in a row, once you have read their reports
```

Use `auto stop` and not `systemctl stop`, which can kill a paid call in flight. Such a call is never
repeated, and its investigation ends as `interrupted`.

An open investigation is tied to the exact code that started it. To upgrade, run `auto drain` and wait until
`status` shows nothing open. Then pull and run `auto go`. After any other upgrade the open one ends as `stale`.

A call refused at the door (quota, sign-in, overload) is not charged. The next attempt waits 15 minutes,
then twice as long each time, up to six hours. A call cut off after it began work is charged, and the third
one ends its investigation. So does a step that fails three times without progress. Time spent waiting for
Lean, for Docker, for an image or for disk space never counts as a failure.
Three machine faults (`interrupted`, `stuck` or `stale`) in a row stop the runner, and `systemctl --user --failed` shows it.

The runner deletes only the source references it unpacked, the Docker images it pulled itself and, in a
closed investigation, the copies of the repository its patches can rebuild. The newest main's image stays
until main moves, unless disk runs short. Records, patches, transcripts and declaration indexes stay.
