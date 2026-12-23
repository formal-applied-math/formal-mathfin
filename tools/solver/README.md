# One agent, one issue

`solve` gives one open issue to one long session, checks what it leaves apart from it, and carries each
finding back to the same session. **It publishes nothing.** A finished issue is a patch, the text of a pull
request and a reader's verdict in a private folder.

```bash
python3 -m tools.solver.pick ~/solver                      # issues that can be taken now, best first
python3 -m tools.solver.solve 891 ~/solver --base <commit> # a commit of main with a finished build and image
```

Run the second command again to continue after a stop, a restart or a spent quota. The session, its container
and its compiled files are still there.

## What happens

1. **Work.** The agent reads `CLAUDE.md` and the issue, writes the statement, proves it and finishes the change:
   blueprint tag, axiom guard, corpus entry, worked application. It ends with `ready`, `partial` or `blocked`.
2. **Check.** The verifier of [`tools/replay`](../replay/README.md) rebuilds the sources in fresh containers and
   runs CI's gates and the sealed axiom audit. A refusal goes back to the session with its log.
3. **Read.** A second agent sees the issue and the statements as Lean elaborated them. It says what is
   missing, and which sentence claims more than is proved. It does not review style or proofs.

Nobody sees a private run, so somebody else may take the issue meanwhile. The solver looks for an open pull
request that closes it before it starts and between turns. Say on the issue that you are on it.

The agent stops after 8 refusals, 3 readings or its spending limit, and leaves a report for whoever continues.

| Ending | What it means |
| --- | --- |
| `ready` | Verified, and the reader found the whole issue in the statements. |
| `partial` | Verified and worth merging. The issue stays open. |
| `blocked` | Nothing to merge. `REPORT.md` says what is false or missing. |
| `disputed` | Verified, but the reader and the agent still disagree. Read `reading.json` beside `REPORT.md`. |
| `taken` | Somebody's open pull request closes the issue. Review that one. `--compare` goes on anyway. |
| `exhausted` | The budget ended first. `REPORT.md` says where the work stands. |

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
