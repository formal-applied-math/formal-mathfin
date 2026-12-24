# One agent, one issue

**On GitHub, once a week.** `.github/workflows/solver.yml` takes one issue every Monday, the best one that is free and that
it has not tried. Name one yourself with `gh workflow run solver.yml -f issue=608`. The run (`cloud.py`) goes like this:

1. **Statement.** The agent writes the Lean statement first, and a second agent compares it with the issue. A wrong or
   false statement is found before its proof is paid for.
2. **Work.** The same session proves it and finishes the change, over the library main has already compiled.
3. **Gates.** `gates.py` holds the change to CI's rules and this package's own, and names every fault at once.
4. **Draft.** The pull request goes up. Its own build judges it on another machine, under a workflow the agent cannot
   change, while the reader compares the result with the issue. What either finds goes back to the session.

The run's page gives the outcome, the cost and where the time went. It keeps no transcript, because it is public. It spends
at most 10 USD, on Claude Sonnet only: a session that ran on another model stops the run. You merge, or nobody does.

The rest of this page describes the older way, on a machine of your own.

`solve` gives one open issue to one long session, checks what it leaves apart from it, and carries each
finding back to the same session. `land` brings the result onto today's main. **Neither publishes anything.** A
finished issue is a commit, the text of its pull request and a reader's verdict in a private folder.

```bash
python3 -m tools.solver.pick ~/solver                      # issues that can be taken now, best first
python3 -m tools.solver.solve 891 ~/solver --base <commit> # a commit of main with a finished build and image
```

Run the second command again to continue after a stop, a restart or a spent quota. The session, its container
and its compiled files are still there.

## Leave it running

```bash
printf '604\n606\n' >> ~/solver/next.txt    # the issues it may take, in this order
python3 -m tools.solver.run ~/solver           # continue the open issue, or start the next one
```

Each call works on one issue to its ending. `mathfin-solver.timer` makes that call 3 minutes after a start of
the machine and 15 minutes after each call ends, so a restart costs at most the turn or the check it cut. Installing the
timer is a person's decision, because it spends money unattended.

```bash
S=~/.local/share/mathfin-solver && mkdir -p $S/home ~/.config/systemd/user
git clone <this checkout> $S/code                          # the copy that runs. `git pull` there updates it
python3 -m venv $S/venv && $S/venv/bin/pip install pytest pytest-asyncio
cp tools/solver/mathfin-solver.{service,timer} ~/.config/systemd/user/
systemctl --user daemon-reload && systemctl --user enable --now mathfin-solver.timer
journalctl --user -u mathfin-solver -f                     # what it does now
```

- **It takes only what `next.txt` names.** `--auto` lets the picker choose when the list is used up, and then only
  among issues the maintainer opened. Anybody can open an issue, and its text goes to an agent.
- **`--claim`** posts one comment from your account when it starts an issue, so that nobody does the work twice. If the
  issue then ends without a result, write there again yourself.
- **It waits** after the provider refuses a call, when main has no finished build, when 100 USD were spent within a
  week, or when less than 60 GB of disk is free.
- **It stops** after three faults without progress, because the cause is then this machine or the verifier. Read the
  note in the issue's `state.json`, fix the cause and set `faults` to 0.
- `touch ~/solver/STOP` holds everything at the end of the current issue.
- It deletes the images of main it fetched itself once no issue needs them, and no other image.

## What happens

1. **Work.** The agent reads `CLAUDE.md` and the issue, writes the statement, proves it and finishes the change:
   blueprint tag, axiom guard, corpus entry, worked application. It ends with `ready`, `partial` or `blocked`.
2. **Check.** `verifier.py` rebuilds the change from its patch and runs CI's gates and an axiom audit on it. A refusal
   goes back to the session with its log.
3. **Read.** A second agent sees the issue and the statements as Lean elaborated them. It says what is
   missing, and which sentence claims more than is proved. It does not review style or proofs.
4. **Land.** Main moves while the agent works. `run` puts the accepted change on the newest main whose build passed.
   Where both sides touched the same lines, the session resolves it, with up to 4 USD more if its limit is spent. The
   verifier and the reader then see the result again, because a merge can break either. After three such moves it
   stays on the base it has. What is left is one commit on the branch `solver/<issue>` in the issue's folder `pull`.

Then it waits for a person:

```bash
python3 -m tools.solver.land 604 ~/solver          # the title, the text and the files. Changes nothing
python3 -m tools.solver.land 604 ~/solver --open   # push the branch and open a draft from your account
```

The agent writes the text in `PULL.md`, the reader holds it to the statements, and the lines that name the blueprint
node and close the issue are added by `land`.

Nobody sees a private run, so somebody else may take the issue meanwhile. The solver asks before it starts and
between turns whether the issue is closed or an open pull request will close it. Say on the issue that you are on it.

The agent stops after 8 refusals, 3 readings or its spending limit, and leaves a report for whoever continues.

| Ending | What it means |
| --- | --- |
| `ready` | Verified, and the reader found the whole issue in the statements. |
| `partial` | Verified and worth merging. The issue stays open. |
| `blocked` | Nothing to merge. `REPORT.md` says what is false or missing. |
| `disputed` | Verified, but the reader and the agent still disagree. Read `reading.json` beside `REPORT.md`. |
| `taken` | The issue is closed, or somebody's open pull request closes it. `--compare` goes on anyway. |
| `exhausted` | The budget ended first. `REPORT.md` says where the work stands. |

## Why a verified change can be trusted

The verifier takes the agent's patch and nothing else: not its checkout, its container or its compiled files.

- Compiling Lean can run code, so what the agent wrote compiles in one container and is judged in another, which gets
  only the compiled files. There Lean's kernel checks every proof again, `Axioms.lean` lists the axioms, and
  a client written by the verifier uses each result through `import MathFinLib`.
- A contribution adds library modules, corpus entries, applications and their texts. A change to a tool, a test, a pin,
  a ratchet or a generated file is refused, and so is an existing public statement that changed, a public
  declaration nobody uses, a lost record or a lost credit.
- The generated files are written here from the sources, so the ledger rows and the blueprint come from this build.
- All containers run offline. No model and no GitHub credential takes part.

It says that the statements are proved and that CI should pass. Whether they are the right statements is for the reader
and then for you.

## What the agent can reach

Its client has file tools on its own clone and one `shell` tool. The shell is a container with the compiled
library, no network, no credentials and none of your files. The clone's `.git` is read-only there. The client's
own process has your model login and nothing else of your environment. It cannot open a pull request,
comment, push or change the verifier.

The issue's text is public input. The agent is told to treat it as data, and the limits above hold if it does not.

## The open lab

```bash
python3 -m tools.solver.lab ~/solver --out preview/lab --preview   # then open preview/lab/index.html
```

One room for each issue, with what the agent said, what the verifier refused and what the reader found, and the
agent's report. Its commands, their output, its reasoning and this machine's paths are never written there. A
`note.txt` beside a refusal is shown under it, for example when the verifier was wrong. **The command publishes
nothing.**

## Files

| File | What it does |
| --- | --- |
| `pick.py`, `run.py`, `mathfin-solver.*` | which issue is next, and the call a timer makes |
| `solve.py`, `brief.txt` | the session, from the issue to an ending |
| `client.py`, `shell.py` | how a model is called, and the one tool that runs commands in the container |
| `verifier.py` | the check, on this machine |
| `check.py`, `Axioms.lean` | its part inside the containers |
| `records.py` | the rules about a change's text. The agent runs the same file before it asks for a check |
| `land.py` | the move to today's main, the commit and the draft |
| `lab.py` | the pages of the open lab |
| `workspace.py`, `slot.py` | snapshots and patches, and the machine's one place for Lean |
