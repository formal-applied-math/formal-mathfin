# How far the MathFinLib author transfers

20 December 2026 · [Running the private queue](../tools/replay/README.md) · [Previous trials](autoformalization-integration-2026-12-20.md)

**Keep publication off.** All three searches found useful mathematics. Zero of three
assignments reached maintainer review in the original unattended batch. Subsequent
repairs and rereadings are separate experiments. This trial does not establish parity
with a supervised author.

## Questions fixed before the run

I selected three new questions on [`809b8315`](https://github.com/formal-applied-math/mathfinlib/tree/809b8315048416e2fa4ecfe20c8eea21188ad055).
Each extends an existing model and full benchmark entry. I specified the question, names,
assumptions, allowed files, intended type and a private caller. The Codex search and author
received the assignment, without a proof, patch, review, type file or caller. The questions
were chosen for different arguments. They are neither a random sample nor a test of whether
the author can choose a worthwhile financial problem.

| Area | Required mathematical change | What an independent caller needed |
| --- | --- | --- |
| Insurance | Compare the Bühlmann premium with arbitrary affine combinations of the entire history. Allow zero process variance. | A predictor using a single year cannot improve on the premium. |
| Risk | Identify the exact gap in the entropic variational inequality and characterize equality. Do not presuppose attainment. | Any admissible law other than the exponential tilt is strictly suboptimal. |
| Market impact | When the propagator tends to zero at infinity, deduce positive semidefiniteness on every distinct schedule from the round-trip condition. | A negative cost for any signed schedule rules out safety on closing schedules. |

For each question I checked that the hidden proof compiled when the proposed interface was
available as a local hypothesis. Substituting the closest existing result broke the same proof.
This distinguishes two interfaces. Different arguments or combinations of old theorems can
still prove the desired result.

The batch had one search and up to two author rounds per problem. A verified submission
needed independent readings for economics, reuse and style. The call ceiling was 27.
The prespecified endpoint was a private candidate for the maintainer on all three problems,
followed by a zero-call restart. A stopped job, a failed verification or a lost response still
counts in the denominator. The three readers use the same provider and can share blind spots.

| Frozen assignment | First submission | Second submission | Calls |
| --- | --- | --- | ---: |
| Insurance | Passed the old automated checks despite damage to shared files. Three readers asked for repair. | Could not recover the original files. Readers again requested changes. | 9 |
| Risk | Lean succeeded. The program graph regressed. | Repaired the proof architecture. Readers found a false dependency and an incomplete description of attainment. | 6 |
| Market impact | Three readers attributed the verifier's generated files to the author. | The author returned identical source. The queue stopped the repeat. | 6 |

The original run used 21 of 27 calls. All three jobs stopped at their attempt limits.
A zero-call restart returned the same unfinished status and preserved the hashes of 47
checkpoints, patches, receipts and verification logs. The remaining budget was reserved
for separate evaluations. The original questions, controller and outcomes stayed fixed.

## What the scratch proofs established

All three searches produced a Lean proof on the original revision. Each proof passed
independent recompilation with only the standard axioms.

* **Insurance.** Write $B=\sum_i b_i$, $a$ for variance of the hypothetical mean and
  $s^2$ for expected process variance. The existing single-index portfolio calculation
  gives residual variance $(1-B)^2a+s^2\sum_i b_i^2$. At fixed total loading, equal weights
  minimize the sum of squares. The scalar regression theorem then applies. This argument
  never divides by $s^2$. The minimizing coefficients need not be unique.
* **Risk.** Relative entropy with respect to the tilt is finite for the admissible
  stress laws under consideration. Dividing it by positive risk aversion gives the gap.
  Equality therefore identifies the tilt. A unique admissible optimizer exists precisely
  when the loss is integrable under the tilt. Identifying an equality case alone would
  leave the existence question unanswered.
* **Market impact.** Pair a schedule with a distant translated copy whose trades have
  opposite signs. This closes the position while preserving the two within-copy costs.
  Their cross terms tend to zero. Passing to the limit proves nonnegativity of the original
  cost. A constant negative kernel shows why the decay hypothesis matters.

## What the first integration attempt exposed

The insurance author used a truncated terminal display to rewrite the axiom audit,
blueprint and coverage history. The audit dropped from 1,059 printed checks to 711.
Reconstructing blueprint labels also changed their order. A correct proof and successful
checks of selected modules left a seriously damaged contribution. The old runner
also passed all 217 repository tests and reported 1,173 fresh ledger rows on that
tree. The ledger measured the inputs to the benchmark proofs. It could not detect
deletions elsewhere in the audit history.

I kept the original submission and tested the corrective code separately. The new verifier
identified the three damaged files on this exact patch. A repair snapshot restored those
three to their base bytes while retaining the other four submitted files byte for byte.
The new author workspace includes a read-only base, so a repair no longer has to reconstruct
the old text from console output. The verifier checks shared record order and unrelated
benchmark entries before launching the compiler. A repair still consumes a round and
must go through every check and reader. These checks cannot detect every change in meaning
inside a preserved section.

## A repair that improved the mathematics

Both new entropic risk theorems initially sat four statement hops from the financial
core. The fraction of theorems beyond three hops rose from 250 to 251 per thousand
after rounding. The repository rejected that increase. On the next attempt the author
replaced a direct calculation about a fair coin with an application of the new duality
result. Using an optimizer for twice the loss pays the entropy penalty only once.
Positive homogeneity would force the penalty to vanish. The original probability law
would then have to equal its nonconstant exponential tilt.

This rederived the existing noncoherence theorem without changing its statement.
The measured debt fell to 249 per thousand and no baseline was edited. The author
found this use independently. In a separate replay using only the base and assignment,
a new diagnostic reproduced the first-round warning and identified the same theorem
by following concepts in the assigned file.

The readers identified a second, different issue. The blueprint claimed a dependency
on a finite-space utility-acceptance result. Neither proof used it. The new verifier
walks the compiled dependencies of each changed node, including private helpers, to
check new edges. On the five submitted patches with fresh exports it caught both
versions of that edge and accepted the other three exports. In a separate correction
I removed the unsupported edge and made integrability under the tilt explicit in
the maximum theorem's opening sentence. I kept the proof terms and signatures.

## What the readers received

The assignment prohibited author edits to generated files. Readers saw only the
assembled patch, which necessarily contained regenerated files. On the market impact
case, all three recommended revision for that reason. Comparing the staged trees
identified seven author paths and four verifier paths. A new panel received this
breakdown and the exact same assembled patch. All three recommended forwarding it
to the maintainer. Their suggestions concerned the interpretation of the unaffected
price in expectation and two simplifications to the public test. This is a second
reading by the same provider, so the effect of improved instructions cannot be
separated from sampling variation.

The supervisor now checks that only derived files changed during verification,
records the two sets of paths and binds each review receipt to the assembled patch.
It also checks the full requested type. A negative control proved the square of one
nonnegative using a theorem whose conclusion was constant in its argument. The old
direct-use check accepted it. Lean rejected it at the required type for every real
number. The three proposed interfaces and their real implementations all passed the
revised type check independently.

## Rechecking on the next revision

[Main advanced](https://github.com/formal-applied-math/mathfinlib/pull/856) to
[`e0788da2`](https://github.com/formal-applied-math/mathfinlib/tree/e0788da2e28b6865a70b48f955e23603e06b6959)
during the run. The new base added a public test import and measured statement
distance in two ways. I used its published image and index. A three-way application
of each source patch preserved the new import. The verifier reran the paired controls,
rebuilt the affected modules and public callers, checked the compiled declarations
and Frontier, replayed the affected kernels and verified the stale ledger rows.
Each of the three final individual trees passed 221 tests and had 1,173 current rows.

| Candidate | Intervention after the trial | Review of this exact revision |
| --- | --- | --- |
| Insurance | Restored the three shared documents and reinserted the author's isolated additions. | No fresh panel. Attribution of the new test remains unresolved. |
| Market impact | Reapplied the same authored source. | The three positive rereadings concerned the earlier base. |
| Risk | Clarified attainment and corrected the blueprint and audit. | Three readers recommended maintainer review. |

Deleting the unsupported risk edge alone left a disconnected node. Tagging the existing
`entropicRisk` definition let Lean infer both links. The values test then rejected
the missing axiom guard on that definition. I expanded the private recheck assignment
to include the label and probe. The definition and both theorems depend only on the
standard axioms. None of the three interventions changed a theorem statement or proof.
The original job could not enlarge its own scope.

The risk readers suggested a public example of nonattainment, a search for a shorter
proof of tilt invariance and a more explicit qualification in an existing benchmark
docstring. The reviewed bytes remain fixed. The two extra panels used the six remaining
calls. The total was 27, including the original 21.

Before a new paired run, the supervisor now finds the baseline's blueprint label
and public definitions shared by statement types. On the three base assignments it
found the existing insurance and propagator labels and identified `entropicRisk` in
the utility theorem. The distinction matters when two results concern the same model
without depending on each other. This check uses neither the held-out caller nor a
proposed proof. Its effect on future author decisions is unmeasured.

### Compatibility across contributions

The new indexed measure counted 1,597 of 6,044 finance statements beyond three hops.
If the four new declarations had inherited their baselines' distances with all other
distances fixed, rounding would have hidden the individual increases. The combined
projection rose from 264 to 265 per thousand. The following numbers use the actual
compiled declarations. Lower values mean fewer distant statements per thousand.

| Tree | Beyond three hops | Indexed | Legacy |
| --- | ---: | ---: | ---: |
| Main | 1,597 / 6,044 | 264 | 245 |
| Insurance | 1,597 / 6,045 | 264 | 244 |
| Market impact | 1,598 / 6,045 | 264 | 245 |
| Risk | 1,587 / 6,046 | 262 | 243 |
| Risk and market impact | 1,588 / 6,047 | 263 | 243 |
| All three | 1,588 / 6,048 | 263 | 243 |

The market impact and risk patches conflicted in generated blueprint data. In a private
compatibility experiment I combined disjoint labels, regenerated the aggregate documents
and audit, and checked the result against a fresh Lean export for the affected modules.
Both private callers passed in one file. The joint tree passed the 221 repository tests,
kernel replay of three modules, the proposed issue links and both architecture checks.
It retained 1,173 current ledger rows from the base and separate verifications.

Adding insurance exposed a conflict in `MathFinLibTest.lean`. I verified that each
patch added exactly one import and preserved every other byte of that file, then
combined the imports in order. All three hidden proofs compiled together. The
combined library added four public theorems without removing, renaming or changing
any existing public signature. Four affected modules passed kernel replay. None of
the 73 Lean warnings with project source locations pointed to an added line.
All 221 tests passed on that tree. With the automation applied, 391 tests passed
and all 1,173 ledger rows remained current. These private checks used the affected
module export. They leave full export and the full Lake build to CI.

This was a supervised compatibility test. The queue does not merge candidates or
resolve conflicts on its own. No reader or maintainer approved the joint tree.

## Finding the right lemmas

This was a separate experiment. The three authors above did not receive these rankings.
I developed the ranking on Contracts, Models, Pricing and Probability and reserved Choice,
Insurance, Markets and Risk for one comparison. The criterion for using the new ordering
was an increase in pooled development hits without a decrease in pooled reserved hits.

For each public theorem, hide its proof. Use the printed type and the compiler's references
in its type. Restrict candidates to earlier public theorems in the same file or public
theorems reachable through imports. Exclude the target line, private declarations and
names already in the type. A hit means that one of the first eight suggestions occurs
among the compiler's recorded references in the proof after those exclusions.
Queries with no such reference are unscored. Another proof could use other lemmas.
The experiment measures retrieval of MathFinLib results. It does not score Mathlib
or BrownianMotion search.

The first attempt to let similar proofs vote freely reduced development hits from 5,829
to 5,587. I used only development results to adjust the weights. The final order keeps
five high-scoring statements and allows the premises of the nearest sixteen theorems to
compete for three places. Ties use declaration names. The middle column below isolates
the preference for the assignment's own module.

| Queries | Scored / public | Statement similarity | With module preference | With proof references |
| --- | ---: | ---: | ---: | ---: |
| Development | 6,702 / 9,515 | 5,829 | 5,939 | 6,090 |
| Choice | 201 / 368 | 195 | 192 | 195 |
| Insurance | 132 / 191 | 119 | 121 | 127 |
| Markets | 144 / 279 | 140 | 141 | 141 |
| Risk | 385 / 578 | 339 | 350 | 351 |
| Reserved | 862 / 1,416 | 793 | 804 | 814 |

On the reserved queries the hit rate rose from 92.0% to 94.4%. There were 37 gains,
16 losses and 809 ties. Averaging the hit-rate difference equally across 146 modules
gives +2.65 percentage points. Mean per-query recall rose from 76.0% to 79.0%.
These queries share library dependencies and are correlated.

| References outside the query module | Scored | Statement similarity | With module preference | With proof references |
| --- | ---: | ---: | ---: | ---: |
| Development | 4,094 | 2,518 | 2,239 | 2,588 |
| Choice | 82 | 66 | 54 | 61 |
| Insurance | 78 | 50 | 47 | 54 |
| Markets | 62 | 46 | 44 | 44 |
| Risk | 218 | 129 | 119 | 133 |
| Reserved | 440 | 291 | 264 | 292 |

For outside references 42 queries gained a hit and 41 lost one. Mean recall fell
from 55.0% to 53.4%. Choice and Markets lost hits. The author therefore sees additional
matches from plain similarity after the ranked list. The numbers above are for eight
items only. They do not score the appended matches.

In live use the query is the baseline theorem's statement. The new theorem's hidden
type never enters the search. Whether the extra suggestions improve the quality of new
proofs needs a separate prospective test. These four reserved families are now observed.

## Production decision

Keep the queue private. The next meaningful test is a fresh batch of consequential
questions from other families, with a fixed controller, paired interfaces, a call
limit and the same requirement that every submission reach independent review.
Count all failures and require a restart without another call. Compare the results
with a supervised author on the same inputs before claiming parity. Rechecking
the three known examples cannot answer either question.

The public workflow is a separate path. The [December 19 run](https://github.com/formal-applied-math/mathfinlib/actions/runs/50474659552/job/155743248377)
hit a provider quota before proof verification. The private Codex run gives no
evidence of recovery for [that assignment](https://github.com/formal-applied-math/mathfinlib/issues/843).
Full CI, maintainer review and approval for release remain outstanding.
