# The research program: one loop from the literature to the kernel

Status: adopted 2026-12-09, with every recommended option of §8. It places the cátedra
(`2026-11-20-catedra-design.md`), the literature atlas (`2026-11-25-literature-atlas-design.md`),
the autoformalization foundry and the private lab work in one design, and says what each becomes.
Where this spec and an earlier one disagree, this one holds once adopted.

## 1. Why one design

The AI-for-math work grew in pieces after 2026-11-20. Each piece is sound on its own, but nothing
said how they feed each other, and on 2026-12-09 they overlap:

- **Four ways to prove.**
  - The foundry's prover (a CI cron over library issues).
  - The cátedra's Prover chair (a Claude Code sub-agent over catalogue records).
  - The bench's T3 runner and grader.
  - The prover pilot.

  The foundry and the bench each grade a proof with their own code.
- **Three ways to state and to judge.**
  - The foundry drafts statements and judges them with its own prompt.
  - The cátedra has the Formalizer and the Referee.
  - The bench's T1 and T2 measure the same two skills on other items.
- **Three queues.** Issues with `status:` labels (the foundry), `problems.json` with its
  `attempts` (the cátedra), and experiment folders in a private repo (discovery).
- **Results outside the library.** The MF-OP-013 argument and the MF-OP-016/018 numerics live in
  a private repo, and the catalogue cites the first as a known result.
- **A pipeline nobody watched.**
  - The foundry has contributed 5 of the library's 1,025 entries since July.
  - It has three postmortems, for runs of five weeks, two months and three and a half months
    without output.
  - The longest outage came partly from copies of the library's layout, which the 2026-11-08
    reorganisation broke.
  - It failed on every tick from 2026-11-19 to 2026-12-07 without anyone noticing (fixed in
    foundry #24).
- **No measure of the agents.**
  - Nothing says whether the chairs get better, what a solved problem costs, or which model
    should sit in which chair.
  - The bench measures models, but on library tasks, not on the cátedra's work.

## 2. What the program is

A research program in mathematical finance, run by agents and people together. Every result in
it is checked by Lean's kernel, and the program measures itself.

- The library is the ground truth.
- The map says where to go.
- The cátedra does the work.
- The record of the work measures the agents and trains the next ones.

```
SOURCES ──────────▶ MAP ─────────────────▶ WORK (the cátedra) ──────────▶ LIBRARY
papers, text,       cells, nodes,          Scout → Formalizer ⇄ Referee      kernel-checked
LaTeX, index        problems, entries      → pin → Prover / Disprover        results
     ▲                    ▲                  / Builder                          │
     │                    │                       │                             │
     │                    └──── new nodes, ◀──────┼─────────────────────────────┘
     │                          new entries       ▼
     └── trails ◀──────────────────────── THE ATTEMPT LOG ──▶ LEARNING (the lab):
                                                               exams per chair, traces,
                                                               models chosen for the chairs
```

Four layers, each with one owner, and data that flows one way through them.

The program produces four things, and every piece of work should serve at least one of them:

1. **Results in the library.** Theorems and definitions, kernel-checked, on the map.
2. **Solved problems.** Open questions of the field settled with a machine-checked proof or a
   counterexample, each a candidate for a paper.
3. **Measured agents.** Which model does each research job how well, at what cost. These are the
   bench, the attempt log and the trained provers, each one a dataset or a paper once released.
4. **A map of the field.** What the literature works on beside what the library has proved, and
   where the two diverge. It serves the choice of work, teaching, and anyone entering the area.

## 3. The layers

### 3.1 Sources (private)

**What it holds:**
- the papers: arXiv q-fin and OpenAlex open access;
- their plain text and Marker's LaTeX;
- the full-text index;
- the OpenAlex metadata;
- each paper's placement on the taxonomy cells.

**Where it lives:** the corpus code and the local data directories. Nothing from it is committed
or redistributed.

**Who runs it:** two resumable user services.
- `corpus-refresh`: new arXiv papers, OpenAlex direct and cached downloads, text, index.
- `marker`: PDF to LaTeX, tier by tier, holding the GPU.

**What it gives the map:**
- the atlas (per-cell counts and founding works, published as bibliographic metadata);
- the trails on proved nodes.

**What it gives the work:**
- passages to the Scout;
- the paper itself to any chair that cites one. A chair reads its source here, not from a
  summary.

### 3.2 The map (public, in the library)

The map is one graph, and most of it exists already:
- the taxonomy cells (the atlas);
- the blueprint nodes, proved and frontier;
- the catalogue records, attached through `blueprint` and `needs`;
- the entries, resting on nodes;
- the papers, placed on cells, and on proved nodes through the trails.

The program tree draws it. What changes:

- **A record becomes a node kind of its own on the tree.** Today a record shows only through the
  label of an open issue.
- **The trails** (atlas milestone 4) attach papers to proved nodes.
- **Every work item names a node.** This is the existing blueprint–issue rule, extended to
  chairs.

The map is what makes the work choosable:
- the Scout fills thin cells first;
- the Builder ranks `needs` by how many records each one blocks;
- the Prover sees what a node `uses`.

### 3.3 The work: one cátedra

The cátedra has one set of chairs, one queue, two ways to run, one path to the library and one
log.

- **The chairs.** Scout, Formalizer, Referee, Prover, Disprover and Builder, in
  `.claude/agents/`, as now.
  - The foundry's drafting becomes the Formalizer and its proving becomes the Prover, run on
    library issues.
  - These are the same agents, not a second implementation.
- **One queue: GitHub issues.**
  - Every unit of work is an issue. It names its node (`Blueprint:`) and, for an open problem,
    its record.
  - A `chair:<name>` label says who works it next.
  - The `status:ready` + `type:proof` issues are the queue for library growth: the Formalizer
    states each one, then the Prover proves it.
  - A `type:research` issue gets its chair by label: it may be a question worked on paper or a
    Lean upgrade, and the type does not say which.
  - The records' issues are the queue for open problems.
  - `catedra.py next` reads both.
- **Two ways to run.**
  - *Interactively:* `/catedra <id>` in a session.
  - *On a schedule:* a runner workflow runs the same chair headless in the verify image, with
    the Claude Code token the foundry uses today. The workflow is thin: check out, start the
    daemon, run one chair on one issue, open the PR or post the comment.
  - The runner holds no copy of a library rule. The gates it needs are library tools under
    `tools/verify/`, which it calls. The foundry's depth, map, trunk, vacuity and triviality
    checks move there. The map, trunk and `rfl` checks mirror library ratchets already; the
    vacuity and depth probes become library tools too, so every chair can call them.
- **One path to the library.** A pull request, built by `build.yml`, with the comparator for a
  pinned statement. Nothing reaches main another way.
- **One attempt log:** `docs/research-problems/attempts.jsonl`, public.
  - One row per chair run: date, issue, record or node, chair, model, tokens, outcome, link.
  - The outcome is one of: statement, verdict, plan, proof, partial (a conditional theorem or a
    reduction), numerics, counterexample, gap (found in a claimed proof), nothing.
  - The full transcript goes to the lab, private.
  - The log backfills from what exists: the chairs' issue comments, the foundry's run
    telemetry, and the discovery experiments. It replaces the records' `attempts` counts, which
    carried no dates or links.
- **Discovery is chair work.**
  - Numerics are the Disprover's.
  - Paper proofs are the Prover's: the MF-OP-013 argument, the MF-OP-018 certificates.
  - Their code lives in the lab, and their findings go on the issue and in the log.

### 3.4 Learning: the lab (private until a release)

The lab is one private repo with four packages: `corpus`, `bench`, `experiments` and `prover`.
Today they are four repos.

- **The bench is the chairs' exams.**
  - T1 measures the Formalizer, T2 the Referee and T3 the Prover.
  - T4 is new and measures the Scout: is this passage a genuine, unresolved problem? Its labels
    come from the Scout's adversarial passes and resolution searches.
  - New items come from the cátedra's own output:
    - every refereed statement is a T1 and a T2 item;
    - every Referee rejection is a T2 negative;
    - every proved entry is a T3 item.
  - So the bench grows with the program instead of staying frozen at a pin.
- **The exams pick the models.** A chair's model is the one that scores best on its exam within
  the budget. That is measured, not assumed.
- **Traces train.**
  - The data is the log's transcripts. The reward comes from the bench's grader.
  - These feed the lemma-value work: a proposed lemma is rewarded by the uplift it gives its
    target, which is the Builder's job made learnable.
  - The oracle-uplift pilot measures the ceiling of that reward first.
- **One grader.** The bench's Lean grader is the only Lean grading path in the lab. It runs on
  runners against the verify image, and the prover and experiments packages call it.

## 4. What is retired

- **The foundry's drafting and proving code, prompts, gate copies and queue state.** The repo is
  archived read-only, with a note pointing here. Its postmortems stay as history. Its econometrics
  pack goes with it; that library gets the chairs the same way, when it wants them.
- **Four private repos.** They become one, with history kept by subtree merges.
- **Partial results as catalogue content** (§5).

## 5. Rules

- **Solved** means three things:
  1. the Referee found the statement faithful;
  2. a kernel-checked proof of the pinned statement exists;
  3. the comparator passed it.

  **Disproved** is the same for the negation.
- **Resolution reported** is only for a claim in the literature, read by the Referee.
- **No partial results in a record.**
  - A record's status and its `known_results` change only on a complete result, ours or the
    literature's.
  - A conditional theorem, a reduction or numerics is an attempt. It goes on the issue and in the
    log, not in the record.
  - The MF-OP-013 known-result entry of 2026-11-27 moves to its issue.
  - MF-OP-014 is `resolution_reported` on our own argument (2026-11-26), which is neither
    kernel-checked nor in the literature. Under this rule it returns to `open`, with the argument
    on its issue, until the argument is formalised or published.
- **Failures count.** They are logged as carefully as successes.
- **The runner reports only what happened** (2026-12-10). The foundry's three postmortems
  (2026-09-01, 2026-09-27, 2026-11-12) found the same failure each time: the machinery broke and
  its record read as a result. Fourteen of its fifteen `max_rounds` were crashes. It had weeks of
  green runs that did nothing, and an alarm that could not ring. Over five months it opened ten
  pull requests and three were merged. So:
  - A run the machinery broke (a missing secret, a crash, no result, a malformed report) is
    delivered nowhere: no log row, no comment, no pull request. The run fails.
  - A run with nothing to do fails too. An empty queue is a state someone must act on.
  - A chair that used its turn budget before reporting made a real attempt: the log records it
    as `nothing`, and its edits are dropped.
  - A failed run comments on the one open issue "cátedra runner is failing", and the next green
    run closes it. The `drill` input fails a run on purpose, to show that the alarm rings.
  - The runner's shell is tested: `tests/test_catedra_deliver.py` runs the delivery script
    against a local repository on every build.
  - Nothing is added to the runner until the P1 exit is met, except fixes of this kind.
- **Credit.**
  - Records and entries credit human authors only.
  - A chair's comment names the chair and its model on its first line (decision 5).
  - The program page says the chairs are AI agents and publishes the attempt log. The use of AI
    is disclosed once, exactly, at the level of the program.
- **Publication.** Anything from the lab (a dataset, a paper, a leaderboard) is the maintainer's
  release decision, item by item. The sources are never published.

## 6. Measures

One page on the docs site, generated from the log, the catalogue and the corpus counts:

- **The funnel, per month:**
  1. passages scanned;
  2. records admitted;
  3. statable;
  4. stated;
  5. refereed faithful;
  6. pinned;
  7. attacked;
  8. solved, disproved, or a gap found in a claimed proof.
- **Cost:** tokens per chair run, and per solved problem.
- **Coverage:**
  - papers listed, downloaded, in text and in LaTeX;
  - the atlas gaps: cells where the literature runs ahead of the library, and the reverse.
- **The chairs' exam scores:** only once the bench is released.

The counts that can only fall become ratchets, like the build's. This adds no new pass/fail gate.

## 7. The plan

Each phase ends at an exit that can be checked. This list replaces the cátedra's phases 2–5,
the atlas milestones 4–5 and the lab's three phases.

**P0 Join (one session).**
- This spec merged.
- The attempt log, with its backfill.
- `chair:` labels, and `catedra.py next` over both issues and records.
- Records as nodes on the tree.
- The MF-OP-013 partial result moved to its issue.

Exit: `catedra.py next` names the next chair for every open record and every ready issue.

**P1 The scheduled chair.**
- The runner workflow.
- The foundry's gates moved into `tools/verify/`.
- The foundry archived.

Exit: a scheduled Prover run on a ready library issue opens a PR that `build.yml` passes, using
no foundry code.

The foundry's scheduled workflows (the pipeline and its assembly canary) were disabled on
2026-12-10. Its last run had proved and been refused the same target (cal-bk-72) a second time.
The archive waits for this exit.

The chair's own schedule ended on 2026-12-24. The issue solver (`tools/solver/`) does this work faster
and is the one scheduled agent. The runner still runs a chair that somebody starts.

**P2 Problems** (in parallel with P1).
- MF-OP-017 delivered. The exit is the cátedra's Phase 1 exit, unchanged.
- MF-OP-013 attacked to a complete answer. For n = 2 that means one of three outcomes:
  - the optimal local control on the free boundary determined without assuming the value
    function is C¹;
  - C¹ regularity and the boundary geometry proved under the model's own hypotheses;
  - a counterexample to the conjectured picture.

  Parked 2026-12-09 after two rounds on paper, each checked (#549). They reduce the question to
  the conjectured slide and lump under three hypotheses the model does not yet give: optimal
  paths avoid the axes, the boundary is a C¹ curve the drift crosses, and loss above it is
  strict. It reopens when a route to one of them, or a counterexample, appears.
- The Scout at scale to 100 records over the corpus. The exit is the cátedra's Phase 2 exit,
  unchanged.
- MF-OP-014 is parked (2026-12-09): its next step is correspondence with the model's authors.
- A parked record carries `parked` (date, reason, the comment that parks it), and `catedra next`
  gives it no chair.

**P3 The lab.**
- The repos merged.
- The pilot graded.
- The bench reading the live library and the cátedra's output.
- T4.

Exit: every chair has an exam, with at least two models scored on it.

**P4 Trails and LaTeX.**
- Marker finishes the cells the atlas ranks first.
- Trails on the proved nodes.

Exit: the atlas spec's milestone 4 exit.

**P5 Steady state.** A monthly report, read from the program page.

## 8. Decisions (2026-12-09: the recommended option of each was taken)

1. **The foundry.**
   - Fold it into the cátedra: one implementation of each chair, and the runner calls them
     (recommended).
   - Or keep it as a separate pipeline that calls the chairs.
2. **The private repos.**
   - Merge the four into one lab (recommended).
   - Or keep them separate under one README.
3. **Partial results.** The rule of §5 (recommended). It moves MF-OP-013's conditional entry to
   the issue, and returns MF-OP-014 to `open` until its argument is formalised or published.
4. **The program page before the bench is public.**
   - It shows only public counts: the funnel, cost and coverage (recommended).
   - Or it also shows the private exam scores.
5. **How the agents' work is shown.** Records, entries, commits and PR bodies credit people only
   (2026-12-09). For agent output:
   - The attempt log and each chair's issue comment name the chair and its model. That is a label
     on a measurement, not credit, and the measures of §6 need it (recommended).
   - Or the log keeps the model column privately in the lab, and the public side says only
     "a cátedra chair".
