# Private model contributions

Use the queue for scoped improvements to the existing library. It stops at a private patch for
the maintainer. A maintainer chooses the question and fixes a downstream use before generation.
The author can search the pinned sources, edit a history-free snapshot and ask for Lean checks.
The three readers work independently on the assembled patch. No command in this queue pushes,
opens a PR, deploys a workflow or changes the checkout.

## Prepare and run

Use a full local clone on Linux, the project's Python test environment (Python 3.12 or newer),
Git, Docker, GNU timeout, a logged-in Codex or Claude Code CLI and read access to the project's GitHub artifacts
through `gh`. Run from the same checkout on each invocation. CI must have published the main
build index and image. Preparation downloads them. Running the queue spends model calls.

Put each assignment in its own named directory outside the repository. Include three files.

* `task.txt` gives the financial question, the assumptions a caller can supply, the model and
  the limits of the change.
* `Consumer.lean` imports only `MathFinLib`. Write a downstream proof that actually fails for a
  plausible weaker answer. Check it against the old solution first. Keep it outside the author
  snapshot and separate from the application the author writes.
* `job.json` names the assigned source paths and public names, public declarations to check for
  axioms, full benchmark entries, blueprint labels and maximum number of rounds. The example
  below illustrates the shape. Use real declarations and paths for the task.

```json
{
  "files": ["MathFinLib/Models/Rates/LiborMartingale.lean",
            "MathFinLibExamples/Applications/PaymentMeasure.lean", "MathFinLibExamples.lean",
            "MathFinLib/Blueprint.lean", "MathFinLib/AxiomAudit.lean",
            "benchmarks/interest_rates.json", "docs/coverage.md"],
  "api": ["MathFinLib.Contracts.martingale_forwardLibor"],
  "axioms": ["MathFinLib.Contracts.martingale_forwardLibor"],
  "entries": ["mf-libor-payment-martingale"],
  "labels": ["thm:lmm-forward-martingale"],
  "attempts": 2
}
```

The list is where the work starts. A review can rightly ask for the general lemma in the module that
owns the concept, or for a theorem the assignment did not name, so the author has some room beyond it.

| Beyond the assignment | Limit |
| --- | --- |
| Existing library modules | 4, none of them owned by another job of the batch |
| New applications and their aggregate | open |
| New blueprint nodes | none |
| New public declarations | 4, each used by the library, the application or the corpus entry |
| Corpus entries that need a new check | 40 |
| Existing public statements, names, credits and unrelated records | unchanged |
| New library modules, tools, tests, policies, generated files | closed |
| `docs/references.bib` | closed unless assigned, since no one in the pipeline can check a citation |

The verifier enforces the limits, the author and the readers see the same text, and
`provenance.json` lists what went beyond the assignment.

An optional `source.patch` starts at verification and counts as round one. Include `feedback.txt`
with it to start with a specific repair. Supply source edits only, without generated files or
ledger rows. If carrying work to another base, first inspect any overlaps and apply the source
in a clean checkout of the new base. Preserve contributor credit. Never copy a previous verdict.

```bash
workspace="$HOME/mathfin-jobs"
python3 -m tools.replay.prepare "$workspace" "$HOME/assignments/rates"
python3 -m tools.replay.queue run "$workspace/jobs" --max-calls 8
python3 -m tools.replay.queue status "$workspace/jobs"
```

The workspace is private. It includes raw model events and compiler logs. Keep it off GitHub.
Preparation verifies local `origin/main` against remote main. It sets `live` so the runner also
checks the remote head between steps. The tracker snapshot is fixed at preparation. Check it
again before publishing. In an offline historical trial use a detached checkout, its exact
commit as `base`, `ref` set to `HEAD`, the matching `image`, a `context` directory containing the
base index and both pinned source packages, and `issues.json` from that date. Such an evaluation
cannot establish readiness against a later main.

## Choose the engine

A job runs on Codex unless `job.json` names another engine. The author runs searches, submissions
and the challenge. The reader judges them. The two can differ, which gives a second provider's view
of the patch.

```json
{"engines": {"author": "claude/claude-sonnet-5-6", "reader": "codex"}}
```

Codex gets a shell inside its permission profile. Claude gets no shell. It has file tools confined
to the snapshot and the pinned references, and the controller's own server (`desk.py`) for index
search, Lean, the records check and a diff. That server runs outside the confinement, so it reads
the snapshot as data and never imports from it. Neither engine sees the network, the operator's
settings, tokens for other services, the live checkout or another job.

When a provider refuses a call over quota, sign-in or load, nothing was judged. The queue restores
the checkpoint before the call, keeps the refusal under `refused-N-…`, prints `paused` and exits
with 2. The same command continues later, and the refused call is not counted. Any other lost
response still becomes `interrupted`. A full disk or a missing program also exits with 2 and changes
nothing. Exit 4 means that other Lean work held the compiler throughout, so the same command may work later.

## Work while main moves

By default a job goes stale when main moves. For a run of several hours use `--pin` with `prepare`
or with the notebook's `start`. The job then keeps its base as long as that commit is still an
ancestor of `origin/main`. A pinned result says nothing about the newer main. Run `recheck` on the
current main before anyone is asked to merge it.

## Asking a model to find the mathematics

Use research mode when the operator knows the financial question and a required downstream
consequence, but has no implementation. Add a `research` object to the job. For example, the
Asian trial used the following pair.

```json
{
  "research": {
    "baseline": "MathFinLib.Contracts.BlackScholes.averageStrike_price_bounds",
    "target": "MathFinLib.Contracts.BlackScholes.averageStrike_price_error"
  }
}
```

List the target in both `api` and `axioms`. Give `Consumer.lean` one named downstream theorem.
Its proof must call the fully qualified target directly. Use a baseline with the same argument
order. For an in-place strengthening both names can be the same. Keep the intended consequence
hidden from the author. Check the proof against the proposed interface in isolation first.
Neither a source patch nor previous feedback is accepted in this mode.

For a paired check, put the full proposed Lean type in `interface.txt`. Write it as a
proposition in the scope of the consumer's single top-level `theorem` or `lemma`. Include
all the remaining binders with `∀`. Omit the declaration name and proof. The consumer
should import only `MathFinLib`, open the relevant namespaces and declare the ambient
model variables before its theorem. The supervisor first checks the use with a local
hypothesis of the proposed type. A compiler error or warning stops that job before it
can spend a call. On the candidate it checks that the actual result supplies the entire
type, even when the use specializes an argument. It also checks the proof term of the
original use. Neither hidden file is part of an author's workspace.

The submitted theorem has to imply the proposed type. The supervisor accepts the exact term, or
applies the theorem to the proposed hypotheses and closes each premise with one of them. Another
order of arguments, fewer hypotheses or a more general statement with the same conclusion passes.
An added assumption, a narrower range or a different conclusion does not. A conjunction with extra
parts also fails, since `apply` has to match the whole conclusion. The log records which of the two
succeeded.

When a conclusion must change under **exactly the same inputs**, set
`research.same_inputs` to `true`. Lean compares the full sequence of binders
of the proposed type with the baseline before any model call, then with the
submitted theorem. It checks implicit and instance positions and definitional
equality of the argument types. It treats all outer dependent products and
implications as inputs. Leave this option off for a different sequence of
hypotheses or a new universally quantified conclusion.

Check the fully elaborated order in the index. For instance, a class argument
following an explicit parameter belongs inside the proposed type at that
position. Moving it to the ambient context can let an application elaborate
while excluding a theorem with the requested signature. Record such a conflict
as a protocol defect. Keep a corrected comparison separate from the original score.

Before generation, the supervisor estimates the effect of new public statements on
the repository's chain-reach limits. It assumes they have the same distance as their
baselines. A warning in `architecture.txt` suggests existing theorems in scope that
may have simpler proofs using the new result. The compiled graph can change in either
direction. Only the repository's actual ratchet decides. Where the base checks both
the legacy and Lean-indexed graphs, the two use their own baselines.
For paired assignments the same file lists public definitions in the baseline statement
that have blueprint labels or appear in other tagged statements. Shared definitions can
explain a mathematical connection. They do not justify an edge between two theorems.
Every new label for a library definition also needs an axiom guard. If either addition
falls outside the frozen assignment, report the missing scope and preserve the evidence.

1. The supervisor substitutes the baseline into the frozen use and compiles it on the base.
   Success means the existing API already suffices. A missing name, bad import or an
   unrecognized failure gives no evidence of a stronger result. Both cases block spending.
   A type or proof mismatch only distinguishes these interfaces. It cannot prove novelty.
2. A separate turn compares routes, looks for counterexamples and tests intermediate
   arguments. Only `MathFinProbe.lean` may contain work. The supervisor rebuilds this single
   file in a fresh base snapshot, replays it through the kernel and checks the axioms of
   `MathFinProbe.result`.
3. The author gets the tested argument and a separate, unverified report. It must evaluate
   the reasoning, adapt the proof and propagate the result through the library. The scratch
   theorem can prove a smaller step. It never counts as a library solution.
4. The compiled API must add or change the target. The downstream proof term must directly use
   that target and pass an axiom check. The same target must reach the application, full corpus
   entry and fresh blueprint. All three readers still assess the financial meaning.

For a difficult problem set `"searches": 2` inside `research`. This buys a second search
even if the first proves its goal. It runs separately, with no access to the first argument,
and starts by trying to falsify the claim and working back from the financial use. Each
search has its own compiler budget. Check `research/` and `alternative/` for the two records.
The author sees only independently verified arguments. It must reconcile any disagreement
and select a proof that fits the library. A failed mathematical check can leave one usable
route. Two failed checks block integration. A lost call or an out-of-scope edit still stops
the run. Separate searches can converge on the same idea or share the same mistake.

Set `"challenge": true` inside `research` to require an additional downstream experiment
after all three readers would forward the patch. A fresh caller gets the assembled library,
the original question and the economics reader's suggested upgrade. It tries to separate the
result from a tempting overstatement. Only the scratch file may change. The verifier reapplies
the reviewed patch to pristine sources, compiles the experiment with only `import MathFinLib`,
and checks the proof term for direct use of the target and for axioms. The patch stays fixed.
Read `challenge/proof.lean` to judge what the example really distinguishes. A failed experiment
blocks handoff but does not disprove the theorem. This option costs one further call.

The author and the reuse reader also get suggestions from the pinned declaration index.
The search compares symbols in conclusions so it can find a lemma with different assumptions
or binder names. It can miss an equivalent reformulation or suggest an unrelated result.
Only a Lean instantiation establishes that a suggested lemma applies. The compiled
duplicate-statement check remains in force.

The first research turn and the initial author also get public theorem locations from
the assigned baseline's statement. The search scores shared symbols, gives some preference
to the same module and uses proof references of similar results to rerank the last three
of eight suggestions. It appends additional matches from plain statement similarity.
The optional second research turn searches independently. No part of this procedure
uses the hidden interface or downstream example to look for lemmas.

To evaluate retrieval, use a checkout matching a compiled index with `type_uses`.
The command hides each query proof and restricts references to earlier declarations
and imported public theorems. Use a private output directory for the detailed rankings.

```bash
python3 -m tools.replay.evaluate_premises "$index" development --results "$workspace/dev.jsonl"
python3 -m tools.replay.evaluate_premises "$index" reserved --results "$workspace/reserved.jsonl"
```

The [cross-domain report](../../docs/autoformalization-generalization-2026-12-20.md)
gives denominators, exclusions and limitations. Both splits have now been examined.

Each search adds one model call. Five calls fund one search, one author and three readings.
An author may answer that the statement is false or that a fix cannot be made, and change nothing. A second
author then tests those reasons. If that one changes nothing either, the job ends as `blocked` with the
reasons, for the maintainer to settle.
After a reading the author gets only the fixes the readers require. Their optional ideas stay in the
record, because a round spent on them raises new questions.
Up to two rounds that fail the verifier do not count as attempts, since no reader saw them. They do
count as calls. For two possible author rounds, use `attempts` of 2 and `--max-calls 9` with one search
or `--max-calls 10` with both. With both searches and the post-review experiment, allow 11.
To inspect the experiment first, run with one call and read `control.log`, `research/proof.lean`,
`research/proof.log` and `research/finding.txt`. The next invocation resumes from the
recorded phase. The independent checks run even with zero call budget.

## Freeze a prospective trial

Prepare the entire batch in a new private workspace first. Use unseeded research jobs,
each with `interface.txt`, on a common base and index. Choose the questions and a total
call limit before seeing any outcomes. Here 27 pays for three jobs with one search,
two possible rounds and three readers per round. Freezing itself makes no model call.

```bash
python3 -m tools.replay.queue freeze "$workspace/jobs" --max-calls 27
python3 -m tools.replay.queue run "$workspace/jobs" --max-calls 0
python3 -m tools.replay.queue run "$workspace/jobs" --max-calls 27
python3 -m tools.replay.queue status "$workspace/jobs"
```

The zero-call run checks the controls. Exit 3 is expected while work remains. Inspect
each `control.log`. Frozen batches keep their assignment list and total budget across
restarts. The invocation limit can reduce spending further. Keep the printed digest of
`batch.json` with the protocol. Changed inputs, lost checkpoints, missing receipts or
changes in membership invalidate the batch. The status counts all assignments, reports
the module of each baseline and separates first-round handoffs from later repairs.
It also reports a joint warning when the same estimate across the whole batch would
exceed a limit. Always check the combined tree separately before accepting several
patches on the same revision.
Never pool repaired submissions or a changed controller into the first-pass result.
The hashes detect changes to local evidence. They do not authenticate an external party.

## When you come back

The queue processes the batch present at startup. It rotates among jobs, holds one lock on
the queue and shares the single local Lean lock. Overlapping named obligations or library
modules stay separate. Each invocation has a total model-call ceiling. A fresh round costs
at most four calls, one author and three readers. Token and dollar costs can vary widely.
The search and author turns each have 30 minutes of working time and up to 40 compiler
invocations. Waiting for the machine's Lean slot is not charged to the turn, and a busy reply does
not count as an invocation. When the time runs out, the supervisor checks what the turn left behind
like any other submission. Each reader has 15 minutes. The Lean slot is taken for one process at a
time, so other Lean work on the machine can run between two checks. Between steps the queue waits
up to five minutes in total for the slot. Use `--wait-lean 0` to defer immediately, or a larger
value, up to 12 hours, for a run that shares the machine overnight. Other jobs can progress during
contention.
Use `--max-calls 0` to run pending deterministic checks only. A `STOP` file in the jobs directory
prevents starting another step. Remove it to continue with the same command.

| Status | Interpretation |
| --- | --- |
| `control`, `explore`, `probe` | Testing the prior theorem, searching for an argument or independently checking it. |
| `author`, `check`, `panel` | Pending or in progress. A repeat invocation resumes completed checkpoints. |
| `challenge`, `challenge_check` | Testing an economic distinction on the reviewed patch or rechecking the new proof. |
| `calling` | A paid turn was reserved. A lost response becomes `interrupted` on restart. |
| `maintainer_review` | Inspect the indicated patch, its checks, three reviews and proposed blueprint links. Acceptance, full CI and publication are outstanding. |
| `stale` | Inputs, evidence or the base changed. Stage a new assignment against fresh data. |
| `exhausted` | The same patch recurred or the attempt budget ran out. The prior result remains available. |
| `blocked`, `interrupted` | Inspect the conflicting assignment, failed call or reviewer objection. Keep the old evidence when preparing a replacement. |

A nonzero status matters. Exit 3 means at least one job is unfinished or there is no work.
Exit 2 from the runner indicates an infrastructure or model interruption. Invalid input and
lock errors can also exit nonzero. Inspect `state.json`, then `round-N/checks.log`, the author
receipt and the review JSON files. Checkpoint hashes cover the task, independent consumer,
source, tracker, index, controller, assembled patches, verification logs, proposed links and
completed judgments. A busy Lean slot defers work without using a round or a model call.
A read-only copy of the base lets an author recover files without git access. Before a
build, the verifier checks shared imports, audit names, blueprint labels, coverage headings
and unrelated corpus entries. If an edit loses those records, the original submission stays
in `source.patch`. A separate `recovery.patch` retains edits outside the affected files.
Only a new author round within the original budget can submit a repair. Preserving the
record order alone cannot establish that the prose or financial meaning is correct.

The verifier checks each new blueprint edge against the transitive dependencies in the
compiled index. Reviewers get the assembled patch and a breakdown of authorship from
the staged trees before and after verification. Only the verifier can write derived
files. Each receipt binds a reader and its verdict to the assembled patch digest.
Each reader lists the fixes needed before acceptance and, apart from them, one improvement that is
not needed. Any open fix forces a new source round and new reviews, even next to an `advance`. The
readers of the next round get the open fixes and check them first. They may ask for something the last
panel passed over only by naming the error or the broken rule. A stop blocks the job.
An indeterminate paid call never silently consumes a second call. A stale job releases its
claim on a module. Its failed status remains visible even after a replacement succeeds.

## Recheck after main advances

Prepare the same paired assignment in a fresh workspace at the new revision. Preserve
the question, scope and held-out use. Supply the earlier **source** patch, without any
generated files. Choose a new output directory outside the checkout.

```bash
python3 -m tools.replay.recheck "$new/jobs/trading" \
  "$old/jobs/trading/round-1/source.patch" "$new/checks/trading"
```

This command makes no model calls. Like the joint check below, it waits 15 minutes for the Lean slot
unless `--wait-lean` says otherwise. It attempts a three-way application in a disposable
clone. Where main and the contribution both inserted records at one place in the axiom audit, the
blueprint, the coverage document or an import list, it keeps both. It stops when either side changed
an existing line, or on a changed path set. Otherwise it reruns both controls and rebuilds the
contribution. It writes `rechecked.patch` only after verification on the new base.
Keep both runs. Prior reviews do not transfer. This is an assisted recheck and never
counts as a fresh solution. The result still needs review against the new main.

## Scope of the evidence

Three readers who advance do not settle quality. On 23 December 2026 a proof that three readers had
advanced was read again by three new ones after its example gained a list of references. They sent it back with ten
requests, none about the truth of the theorem, and some of them right. A fresh reader nearly always finds more, so
inside one job later readers check the earlier requests and add only an error they can name. The rules a
program can see are told to the author before anyone reads. The rest is for the maintainer.

The controller accepts library, application, public test, benchmark and documentation sources within
the limits above. It assembles in a disposable Git clone with full attribution history. The author
cannot write the external consumer, the checker or the ledger.

Compiling a Lean module can run code from it, so the container that compiles a contribution does not
judge it. Two disposable containers of the project image, without network or Docker socket, share the work.

1. The first compiles everything a model wrote: the affected import closure with the umbrella and the
   audits, and the assigned corpus entries. It never sees the assigned use.
2. The second is fresh and receives only the compiled files. It replays each rebuilt module through the
   kernel. `Axioms.lean` then reads the files as data. It lists the axioms of every declaration, private
   ones included, and refuses a module that would run code in the files that import it, such as an
   initializer, a tactic, a macro or a simproc, unless the base's version did so already. An umbrella
   file must declare nothing. The compiled corpus entries go through the same audit. Then the container
   writes the declaration index and the blueprint records and elaborates the assigned use and the stale
   ledger entries. The entries the author wrote come last, when every other verdict has left it.

Before any Lean run a source check refuses what no mathematics needs: commands that run code
(`#eval`, `run_cmd`, macros, initializers), new axioms, kernel options, a name or character that could hide a
command from the check, and an axiom pin that is gone, commented out or allows more than the three
standard axioms. It looks only at lines the contribution adds. It reads text and can be fooled, so it is
there for early advice and the compiled files decide. The author's own records check applies the same rule, and also points out four habits of house style that readers send back. That is
advice and refuses nothing. The compiled statement still comes from the first container, so full CI, which
builds the merged source again, remains the last word. A definition added here has no compiled code yet,
so a `#guard` that evaluates one fails and belongs in a later change.

The verifier also compares compiled public declarations, checks the ratchets and runs the repository's
tests. When an entry leaves the blueprint's map, the refusal names the entry and the node whose new proof
no longer uses what it cites. The blueprint preview includes proposed PR links and leaves the real tracker
untouched.

This route is for changes small enough to verify locally. The ledger checks at most 40 affected
entries, a few for each turn with the Lean slot, and requires zero stale and missing rows afterward.
A wider migration needs the project's runner workflow. Only the contribution's own applications are
compiled. The others import the whole library and are left to CI. The focused export re-infers links for requested labels and
rebuilt modules. Full export, full Lake build and any required comparator remain CI work.
A reviewer still has to catch vacuity, circular definitions, unnecessary assumptions and
a wrong reading of the financial claim. Three independent calls can share a model's blind spots.

See the [integration trial](../../docs/autoformalization-integration-2026-12-20.md).

## Historical authoring trials

This experiment measures what one Codex author produces from an old source tree, what survives
a focused Lean check and what changes after review. It has no scheduler or publishing step.
See [the first run](../../docs/autoformalization-replay-2026-12-20.md).

### Author a patch

Use a full local Git history, a recent Python with tar extraction filters, GNU timeout and an
authenticated Linux Codex CLI. The experiment makes metered model calls. Its command uses the
permissions profile exercised with Codex CLI 0.179.0. Test isolation again on a different host or
client before relying on it. Keep the trial directory private and outside any repository.

```bash
trial=$(mktemp -d)
python3 -m tools.replay.author run "$trial" direct libor
python3 -m tools.replay.author audit "$trial" direct libor
```

Repeat with `crr`, `put`, `black-scholes` or `mixability`. The sixth case `crr-informed`
contains an answer hint. Exclude it from results. The case tasks and rubric are separate.
Only the common prompt and task enter the first turn. The author has no Git history, external
search, Lean or Docker. This deliberately isolates source authoring. It underestimates what an
interactive author with a running Lean session can do. Historical cases may be familiar to a model.

Each run gets a fresh directory. An exit status of zero from the author command means the CLI
finished a turn and changed files. Read the patch and report separately. `collect` can reconstruct
the original receipt from the saved run. `audit` restores the patch on another archive, checks
the changed paths, checks the hashes against the receipt and compares the old and new ledger
counts. A successful audit may report stale entries. Keep raw events private.

### Verify a reviewed candidate

Read the diff before executing Lean. Use the repo's single local Lean slot only when free. Use
a trusted, already published project image matching both pins. This example checks the repaired
LIBOR modules. Change the names as needed for the patch. The project has since been renamed.

```bash
image=ghcr.io/formal-applied-math/mathfin-verify:ed09f75af68946a41daf085cc7a00db262670bb2
src="$trial/repair1/libor/src"
docker run --rm --pull=never --network none --cap-drop ALL --security-opt no-new-privileges \
  --cpus=2 --memory=6g --pids-limit 256 --entrypoint python3 \
  -v "$PWD/tools/verify/library.py:/helper/library.py:ro" \
  -v "$PWD/tools/replay/check.py:/helper/check.py:ro" -v "$src:/trial:ro" \
  -v "$PWD/tools/replay/Axioms.lean:/helper/Axioms.lean:ro" \
  "$image" /helper/check.py MathFin.Probability.Brownian.Ito.AdaptedDrift \
    MathFin.Pricing.ForwardMeasureConditional MathFin.Models.Rates.LiborDiffusion \
    MathFin.Models.Rates.LiborMartingale --axioms MathFin.AdaptedDrift.stronglyAdapted_driftPath \
    MathFin.Contracts.martingale_forwardLibor MathFin.Contracts.forwardLibor_adjacent_drift_of_independent \
    --entry mf-libor-payment-martingale
```

The checker reads the historical imports using the repository parser, creates a temporary
module path, reuses compiled project dependencies when their entire source closure matches,
and rebuilds changed dependencies and requested modules sequentially. With names it replays the
requested modules through the kernel and checks the axioms of everything they declare. Optional snippets must import modules available in that closure. Exit 1 for
an axiom check can be the correct outcome for a still-open Frontier problem. A timeout is
inconclusive. This tool cannot certify meaning, downstream coverage, umbrella imports
or a fresh ledger. Use the ordinary repository gates for any real integration.

### Continue from evidence

Write the review and relevant diagnostics to `$trial/direct/libor/feedback.txt` after checking
the first patch. Keep compiler evidence distinct from mathematical guidance. A new call restores
the last cumulative patch on the original base before work. Each call has its own 480 second cap.

```bash
python3 -m tools.replay.author run "$trial" repair1 libor
python3 -m tools.replay.author audit "$trial" repair1 libor
```

For another pass, put new feedback in the preceding round and increment the number. Do not
show the author the reference solution. Recheck the affected declarations, public claims,
scope and callers. Count every turn and retain failures. A patch that proves only a helper
remains a partial result even if all the helper probes pass.

## Discovery, assigned work and joint verification

[Research notebooks](../discovery/README.md) start with a remit or paper excerpt.
Use the assigned queue above when the operator has already set the question and
the private application. In a blinded test the held-out type stays private. In an
automatically designed investigation the author receives the reviewed proposition
and the independent application remains private. Report these as separate experiments.

Set `contributor` to the verified contributor name for any new Lean file. This makes
the supervisor check both attribution lines before the submission has Git history.
For a maintainer edit, append the maintainer to the existing Authors line when
absent. Existing names, their order, copyright notices and unrelated records are
protected. Unclear attribution goes to the maintainer. Warnings on added Lean lines
return to the author. The feedback distinguishes a failed full signature with a
working application from a failed economic use without disclosing the private proof.

Inside the author workspace, `python3 CLIENT --records` also checks source debt,
benchmark citations, forbidden text and the module doc standard where the base
provides those tests. The client runs the original Python code in isolated mode
on the edited files. It reports independent failures together and uses no Lean
requests. A passing preview leaves the full independent verification unchanged.

For a frozen cohort of one to three live research jobs, enable `research.challenge`
and set explicit attribution before freezing. After each final review the challenger
must use the assembled theorem directly in a new public-import proof. When every
assignment reaches the maintainer, run the following command once with a new output
directory outside the checkout and queue.

```sh
python3 -m tools.replay.joint "$work/jobs" "$work/combined"
```

This checks the original denominator, receipts, provenance, challenges, base and a
zero-call restart. It combines the **submitted sources** in a new clone. It can
combine independent insertions into the ordered list of public test imports. Other
conflicts stop the check. Each hidden use and challenge runs in its own Lean file.
The supervisor regenerates shared outputs, verifies the affected ledger rows together
and requires a clean ledger. The combined patch needs its own values review and CI.
A successful individual check cannot establish that the union will pass.

If a strengthened theorem takes the original blueprint label, the supervisor can
migrate its taxonomy landmark in the same module. It checks the exact baseline,
label and audited public target against the verified export. It preserves the old
landmark if that name still has a tag. A duplicate destination, an ambiguous
occurrence, a move to a different module or any unrelated taxonomy change blocks
the submission. The author has no permission to edit the taxonomy. Reviewers see
the precise change alongside the proof.
