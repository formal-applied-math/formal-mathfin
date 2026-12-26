# One agent, one issue

**On GitHub, once a week.** `.github/workflows/solver.yml` takes one issue every Monday, the best one that is free and that
it has not tried. Name one yourself with `gh workflow run solver.yml -f issue=608`. The run (`cloud.py`) goes like this:

1. **Statement.** The agent writes the Lean statement first, and a second agent compares it with the issue. A wrong or
   false statement is found before its proof is paid for.
2. **Work.** The same session proves it and finishes the change, over the library main has already compiled. Before it stops
   it runs `gates` itself (`preview.py`), which applies the rules of the next step.
3. **Gates.** `gates.py` holds the change to CI's rules and this package's own, and names every fault at once.
4. **Draft.** The pull request goes up. Its own build judges it on another machine, under a workflow the agent cannot
   change, while the reader compares the result with the issue. What either finds goes back to the session.

Each draft links to the workflow run with its outcome, estimated cost and elapsed time. The default budget
is 10 USD across the author and readers. Each call receives the remaining allowance for its work.
The CLI checks estimated spend between responses, so the last response can exceed the allowance.
Only the maintainer merges a draft. [CLI budget and resume behavior](https://code.claude.com/docs/en/cli-reference)

```bash
python3 -m tools.solver.pick        # the issues it could take now, best first
```

It takes only issues the maintainer opened, because anybody can open one and its text goes to an agent. It posts one comment
when it starts, and passes over an issue that carries that comment already. Name such an issue yourself to try it again.

| Ending | What it means |
| --- | --- |
| `ready` | The draft's build is green, and the reader found the whole issue in the statements. |
| `partial` | Green and worth merging. The issue stays open. |
| `blocked` | Nothing to merge. The report says what is false or missing. |
| `disputed` | The agent answered a refusal, or the reader, without a change. A person has to look. |
| `exhausted` | The money, the time, 8 passes of the gates or 5 readings were used up. The report says where the work stands. |

When main moves and the two sides clash, the change goes onto the newest main whose build passed, the session resolves what Git
could not, and every check runs again.

## Why a draft can be trusted

- The gates take the agent's patch and compare it with the base. A change to a tool, a test, a pin, a ratchet or a generated
  file is refused. So is a changed public statement, a public declaration nobody uses, a lost record and a lost credit.
- The gates write the generated files from the sources. They run over the library the agent compiled, so they are no judge.
- The judge is the pull request's build, which starts from main's compiled files and never sees the agent's. There Lean checks
  the proofs, and the audit lists their axioms.
- The issue names the new blueprint nodes. One more tag is taken, when the issue's own node would stand apart from the map
  without it.

That says the statements are proved. Whether they are the right statements is for the reader and then for you.

## What the agent can reach

Its client has file tools on its own checkout and one `shell` tool. The shell is a container with the compiled library, no
network and no credentials. The checkout's `.git` is read-only there. The operator's token is used for the comment, the branch
and the draft, by this package and never by the agent. The issue's text is public input: the agent is told to treat it as
data, and the limits above hold if it does not.

## When a change comes back

A refusal the agent could not foresee is a fault of this package. Look first at whether the rule is in `brief.txt`, whether
`gates` shows it, and whether the message says what to do. `ADVICE` in `gates.py` holds that for each count.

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
| `cloud.py` | the whole way of one issue, on GitHub's machine |
| `pick.py` | which issue is next |
| `solve.py`, `brief.txt` | the session: its workspace, its turns, what it claims to deliver, and the reader |
| `client.py`, `shell.py` | how a model is called, and the one tool that runs commands in the container |
| `gates.py`, `verifier.py` | the order of the checks, and the rules |
| `preview.py` | the same rules, run by the agent before it stops |
| `records.py` | the rules about a change's text. The agent runs the same file before it stops |
| `land.py` | the move to today's main, the commit and the text of the draft |
| `lab.py` | the pages of the open lab |
| `workspace.py` | snapshots, patches and what main offers to read |
