# What an unattended MathFinLib run can deliver

20 December 2026 · [Original failure analysis](autoformalization-review-2026-12-19.md) · [Historical trials](autoformalization-replay-2026-12-20.md) · [Run the queue](../tools/replay/README.md)

**Keep acceptance with the maintainer.** Give the runner a precise financial problem, a fixed
public use, a clean revision and a finite budget. It can assemble and critique a candidate
privately. The difficult part is deciding whether the statement is the right theorem for this
library. No comparison here establishes parity with supervised work or state-of-the-art performance.

## Why the earlier four successful theorem checks were misleading

I restored each saved patch onto its historical archive and compared the resulting files with
the original run. I ran the repository tests, ledger status and metadata check there, on the base
and on the reference revision. The tests come from those dates. The archives lacked Git history,
so attribution checks that require it were skipped. The references were individual commits and
sometimes required subsequent ledger refreshes. A stale hash means verification is due.

| Case | Test failures, base / candidate / reference | Stale / missing rows on candidate | Problems relevant to acceptance |
| --- | --- | --- | --- |
| CRR convergence | 0 / 0 / 0 | 7 / 0 | Useful eventual no-arbitrage argument. The auxiliary laws change an interface. Both candidate and reference left seven rows to check. |
| Forward LIBOR | 3 / 4 / 0 | 53 / 11 | The base already lacked eleven rows and had count and metadata failures. The patch also left the blueprint out of sync. |
| Perpetual put | 0 / 7 / 0 | 51 / 1 | The scope excludes dividends. The audit, blueprint, metadata, counts and debt checks were unfinished. |
| Black–Scholes | 0 / 5 / 0 | 316 / 0 | The candidate changed a pricing rule outside the assignment. Restoring the original rule exposed a stale name, unresolved citations and audit and style failures. |
| Mixability | 0 / 1 / 0 | 3 / 0 | Five declarations were outside the Frontier naming discipline. The proof still assumed a correction coupling. |

The full reference results include 55 stale rows on LIBOR and zero on the put, Black–Scholes
and mixability. Those raw numbers measure integration work, not mathematical depth. I would
accept none of the five trial patches as submitted. The CRR argument merits separate review.

## A stronger forward rate result

The new assignment started on `ab01428a` with an independent downstream file. A caller has
positive discounts through fixing and at payment, integrable endpoint discounts and a measurable
payment discount. Can that caller use the **existing frozen bond-implied forward** as a martingale
at every time? The original theorem also asked for positivity of conditional means and
integrability of the payment discount times the rate. Neither is in the new interface.

The author worked with the pinned index, Mathlib and BrownianMotion sources and real Lean
diagnostics. The first turn took 412 seconds and made 12 compiler requests. After independent
review a second turn used 251 seconds and eight requests. These figures exclude the integration,
verification and review costs. The first external consumer assumed two more proof arguments on
downstream results than the new API requires. I retained the failed file and tested a second
version with those arguments removed. Only the original file was fixed before generation.
This is an assisted development case, not a blind win.

The supervisor ran a separate proposition comparison. The old headline and an unrelated
theorem both failed against the stronger statement. The new theorem matched. The comparison
checks the elaborated expression and allowed axioms. It cannot certify that every definition
has the intended meaning. The catalogue comparator and independent readings still matter.

### How the review changed the mathematics and its use

| Library value | Concrete change or remaining limit |
| --- | --- |
| Inspired math | Payment weighting cancels the denominator of the ratio of the two terminal discounts. An affine transform and freezing yield the martingale. |
| Coherence | On the newer base the inflation model already contained the Bayes argument. I extracted a pricing result for both models and reused the library's forward measure and density theorem. |
| Zero slop | The drift proof uses one conditional-mean identity. The compiled index caught a private one-line positivity lemma after the Python suite passed. Its two consumers now use the positive normalizer and density together. |
| Architecture | Both directions of the first-moment equivalence have callers. The product identity handles the discount ratio and three inflation calculations. It belongs in Pricing. |
| First principles | Bond data give fixing-discount measurability. The portfolio identity gives product integrability under the later measure. The earlier forward still needs a first moment there. |
| Idiom | The original seven public names remain. Positional callers must drop redundant proofs. An umbrella-only test proves an event integral equality and another obtains zero drift at zero conditional covariance. Contributor notices stay intact. |
| Clarity | The general exchange weight has density after normalization. The Gaussian model supplies unit mean. Almost-sure statements are for each fixed observation, and the drift limit is along the selected sequence. |
| Elegance | The proof no longer depends on the unconditional forward pricing formula. The blueprint uses the actual joint result `BondModel.libor_consistency`, which consumes the martingale and derives the Black caplet price. |

The additional automated panel supplied a counterexample to a reading of the coverage paragraph.
Take the fixing and last discounts equal to one. Let the intermediate discount be uniform on
the open unit interval and known at the intermediate observation. With unit accrual the earlier
rate there is the reciprocal of that discount minus one. Its expectation under the last payment
measure diverges. All three discounts are positive and integrable. The first moment belongs in
the finite-step statement as well as along the sequence in the limit. Codex corrected the
coverage paragraph while leaving the proof code intact.

The proof does not identify the two constructed Brownian rate paths with a single discount
process. [Issue 65](https://github.com/formal-applied-math/mathfinlib/issues/65) stays open.

## What the queue measures

The [AIProver harness](https://aiprover.github.io/#harness) is relevant to proof search and
assembly. Its reported benchmark does not measure MathFinLib integration. The supplied
[CDRL paper](https://arxiv.org/html/2608.20686v1#S4.SS5) studies neutrino models. Here the
transferable distinction is between definitive evidence, such as a failed equality check for
a specific revision, and guidance about another approach. This work did not train a model.

The queue saves the patch and diagnostics across rounds, rejects repeated solutions and freezes
the public consumer outside the author's checkout. Three readers split the eight lenses. One
required correction is sufficient to send a candidate back. An objection to the assignment
itself ends the run. A round that cannot be accounted for stays interrupted.

The local queue and hosted Cátedra are separate. Hosted changes use the configured Claude
client, skip claimed work, recheck availability, prevent partial source PRs and propose
completed changes only as drafts. The hosted proof route checks the assigned Frontier statement,
fresh Lean export, full entry, public test, audits, kernel, compiled index, tests and ledger
before delivery. The local Codex queue has no publication credentials or publishing step.
A live hosted deployment and autonomous acceptance rate remain untested.

### What happened when the base changed

The first unattended review used an assisted submission at `ee170991`. The three readers
completed their reports. The economics reader requested a revision. Main moved before
the next author turn, so the live job became stale after three calls. On a frozen copy of
that revision I supplied the source and finding again. The queue ran one real Codex repair,
checked the changed coverage paragraph and unchanged Lean sources, and sent the assembled
patch to three new readers. All three would forward it to the maintainer. The runner stopped
there. That run verified two ledger rows, replayed three modules and passed 212 tests on
its base. It establishes recovery on that particular task.

The more recent revision introduced another inflation entry using the shared mechanism.
Applying the source alone now left three stale rows. Reusing the two previous verifications
would have missed a consumer.

The queue tests exercise a lost model response, busy compiler, competing supervisor,
overlapping obligations, a changed controller, changed evidence, a head change during
review and replacement of a stale job. They use stand-ins for the expensive calls. A
rejected mathematical claim and an unavailable service have different consequences.
The first can return to the author with evidence. The second pauses spending.

### Integration on 20 December

I prepared a new job at [`809b8315`](https://github.com/formal-applied-math/mathfinlib/commit/809b8315048416e2fa4ecfe20c8eea21188ad055)
using the matching [declaration index](https://github.com/formal-applied-math/mathfinlib/actions/runs/50626742953)
and [published image](https://github.com/formal-applied-math/mathfinlib/actions/runs/50626742971).
I supplied the reviewed source and a downstream use, without the previous ledger or verdicts.
This tests unattended verification and review of an assisted solution.

| Check | Observed result |
| --- | --- |
| Lean | Rebuilt 13 of 1,396 modules in the import closure. The downstream proof and all three benchmark snippets compiled. All 53 linter warnings point to unchanged lines. |
| Kernel and axioms | Replayed the pricing module, LIBOR and two inflation modules. All nine public declarations used only the three standard axioms. |
| Public API | Two additions, seven changed signatures, no removals or renames. Existing positional callers need to drop the redundant proofs. |
| Ledger | Verified three affected entries. All 1,173 rows fresh. |
| Tests | 217 passed in the library candidate. In a separate checkout the candidate plus the automation passed 315 tests, including 42 on the local queue. |
| Blueprint | The joint caplet result depends on the martingale. The real tracker snapshot lacks a link to `thm:lmm-caplet-consistency`. Previewing the proposed PR body resolves this outstanding link. |

The job stopped at `maintainer_review` after three fresh Codex readings. On a restart with
zero budget, the state, assembled patch, verification log and all three decisions were
byte-for-byte unchanged. The economics reader suggested moving the reciprocal-discount
counterexample above into the public coverage
text. The other suggestions are for the rates maintainer, in order of mathematical impact.

1. Narrow the diffusion hypothesis in `forwardLibor_adjacent_drift_limit` to the selected
   sequence. The current proof invokes the universal hypothesis only at `v`. This changes
   the interface again, so it needs a new consumer and review.
2. Pass the portfolio equality at the later observation to both the integrability and
   conditional expectation proofs. Check the other caller in the sequence limit too.

The upstream CI runs supplied the base artifacts. The candidate still needs a maintainer
decision, full CI, the complete blueprint export and the actual public link. No PR was opened.

## Finding an argument without a starting patch

For [the Asian option question](https://github.com/formal-applied-math/mathfinlib/issues/606),
the library already bounded twice the gap between the average-strike call price and its
conditioning lower bound by the discounted mean absolute regression error. A desk still had
to estimate that expectation. Can it bound the gap from the fixing dates and market inputs
alone, including schedules with repeated dates?

I fixed the financial question, hypotheses, desired interface, module and a separate
downstream use on the same December revision. I asked for an exact deterministic expression
for the mean square error, its integrability and a discounted root mean square bound.
I gave no formula, proof sketch or source patch. The hidden test derives exact pricing when
the integrated squared residual vanishes. It compiles given the requested interface. With
the earlier theorem substituted, Lean cannot extract the moment assertions.

### The argument found by Codex

Write $X=S_T-A$ for the terminal stock less the arithmetic average. Let $u$ give weight
$-1/n$ to each of the $n$ fixings and $1$ to the terminal stock. Write $Z$ for the
standardized Brownian contrast, $g(Z)$ for the library's regression, $c_i$ for its
conditional rates and $F_i=S_0\exp(rt_i)$. The search produced

$$
R = E[(X-g(Z))^2] =
\sum_{i,j} u_i u_j F_i F_j
\left(\exp(\sigma^2\min(t_i,t_j))-\exp(c_i c_j)\right).
$$

The proof establishes square integrability. It identifies the regression as a conditional
expectation using the library's equality of integrals over observable events. The residual
second moment is therefore the difference of two second moments. The same product calculation
for centered jointly Gaussian drivers evaluates both sums, including pairs of identical
dates. If $L$ is the existing conditioning lower bound and $V$ is the actual market price,
then $0 \le 2(V-L) \le \exp(-rT)\sqrt R$. This evaluates the **unconditional** mean square
error. A formula for the conditional variance at each value of $Z$ remains open here.

### How informative is the upper bound?

I separately integrated the residual on six schedules by Gaussian quadrature over independent
Brownian increments. For the price I integrated the final increment analytically conditional
on the past. With spot 100, volatility 0.30 and maturity 1, the 12- and 20-node rules agreed
within $10^{-7}$ in these examples. These are numerical diagnostics. The proof makes no
general accuracy claim for the approximation.

| Fixings | Rate | Mean square error | Price gap | Upper bound on gap |
| --- | ---: | ---: | ---: | ---: |
| 0 | 2% | 0 | 0 | 0 |
| 0.6 | 2% | 21.20504 | 0 | 2.25686 |
| 0.2, 0.7 | 2% | 9.66848 | 0.00323 | 1.52392 |
| 0.7, 0.2 | 2% | 9.66848 | 0.00323 | 1.52392 |
| 0.25, 0.25, 1 | −1% | 6.92796 | 0 | 1.32928 |
| 0, 0.3, 0.7, 1 | −4% | 2.17317 | 0.00186 | 0.76716 |

For two distinct fixings, omitting off-diagonal terms would give 470.33 instead of 9.67.
There is also a simple reason to avoid the converse of the hidden test. With a single
fixing at $0<t<T$, write $X=S_t H(Z)$, where
$H(z)=\exp((r-\sigma^2/2)(T-t)+\sigma\sqrt{T-t}\,z)-1$. The increment defining $Z$ is
independent of $S_t$. The sign of $X$ is determined by $Z$, so taking the positive part
commutes with conditioning here and the lower price is exact. The mean square residual
is $\operatorname{Var}(S_t) E[H(Z)^2]>0$ for positive spot and volatility. This argument
explains the second row. It is separate from the Lean contribution.

### Execution record

The first search proved the result in a scratch module. An independent compilation found
only the three standard axioms. Integration stopped when another local build occupied Lean.
Of the author's 40 requests, only two reached the compiler. I count this as an interrupted
attempt. The revised supervisor waits for availability and counts invocations separately.
I restarted from the same frozen inputs without handing over any of the first run's work.

Both searches arrived at the same finite sum. The first took 229 seconds and used the
conditional expectation identity above. The second took 299 seconds and computed the mixed
moment directly. For the second approach, covariance of the log driver at fixing $i$ with
the fitted log driver at fixing $j$ is $c_i c_j$. This gives the same mixed moment as
the second moment of the fitted sum. Each route had an independent Lean check on the
unchanged base. These are two runs on **one** problem, with the question and consequence
supplied by the operator. Neither timing includes integration or review.

The second scratch proof derived the root mean square inequality from nonnegativity of
variance. During integration the author found the library's
`integral_abs_le_sqrt_integral_sq` and proved the measurability needed to invoke it.
The public test proves strict positivity of the residual variance for fixings at 0 and 4
with maturity 7, then quotes the corresponding price interval. The new search for helpers
with similar conclusions was tested separately on the saved sources. It retrieved the
existing inequality for the scratch proof. It also suggested a martingale result for the
first proof that would need different premises. The running author did not see these hints.

The first library patch in the second trial compiled, passed the hidden use and survived
kernel replay. The compiled index nevertheless caught two private lemmas stated entirely in
Mathlib terms. The queue returned that rejection to the author. Codex moved the Gaussian
product calculation into the portfolio moment proof and expanded the square directly in the
projection proof. The module went from 252 to 233 lines. The public theorem, including its
proof, and all other submitted files were byte-identical across this repair. The initial
author took 595 seconds and the repair took 136 seconds.

One limitation of this trial concerns feedback. The first verification log disclosed the
**name** of the successful hidden test to the repair turn. Its proof was never in the prompt
or checkout. The name describes the consequence, so only the first patch is a blind result.
The supervisor now withholds the entire downstream check from repair prompts, including
goals in failing diagnostics. It also identifies private helpers by name and line when
the compiled ratchet fails. The frozen run received only the aggregate count.

### What reached the maintainer

The second trial stopped at `maintainer_review` after six calls, one search, two authors
and three independent readings. The checker rebuilt 10 of 1,396 modules, verified the
downstream proof's direct use of the new theorem, compiled the benchmark examples and
replayed the new module. Only the three standard axioms appeared. All 53 linter warnings
pointed to unchanged lines. The compiled API gained the theorem and the deterministic
error formula, with no other public changes. The benchmark count stayed fixed. One ledger
row needed verification, leaving all 1,173 fresh. The library patch passed 217 tests.
A zero-budget restart preserved the state, research proof and log, patch, verification log
and three decisions byte for byte.

The new two-search option was tested separately by replaying the two recorded Codex
responses through the supervisor. Lean checked both proofs again on the original base,
with restarts between steps. Both reached the input to the author. This did not run a
new author or panel. A negative experiment mentioned the old theorem in a `#check` beside
an unrelated proof. The proof-term audit rejected it.

The readers recommended the following upgrades in order of mathematical impact.

1. **Asian option tests.** Show that the new mean square error can be strictly positive
   when the price is exact. This also gives the coverage maintainer a useful distinction
   to make explicit. For a single fixing strictly between zero and maturity, it is the
   conditioning lower price that equals the forward-start price.
2. **Black–Scholes maintainers.** Consider writing the covariance in the moment sum
   directly and performing the Brownian substitutions at the call sites. Compare this
   with passing the covariance matrix and its identifying equalities separately.
3. **Module maintainers.** Consider `integral_portfolio_mul` and `integral_sq_sub_expSum`
   for the two remaining private lemmas. These names describe their conclusions.

### Turning a review suggestion into a checked counterexample

I ran the first upgrade as a separate experiment against the reviewed patch. The caller
received the original assignment and the economics reader's suggestion. The reader supplied
the one-fixing formula for $R$ and conjectured the conditional distinction. A new Codex turn
had to justify both from the public import. It took 307 seconds and ten compiler requests.
The library patch stayed fixed.

For unit spot and volatility, zero rate and **every** $0<t<T$, the new proof combines
the error theorem with the library's single-fixing price identity. It establishes

$$
V-L=0,\qquad R=(e^t-1)(e^{T-t}-1)>0.
$$

It also separates the unconditional and conditional errors. Put $s=\sqrt{T-t}$,
$Z=(W_T-W_t)/s$ and $\varepsilon=X-g(Z)$. Under the same assumptions it proves, almost surely,

$$
E[\varepsilon\mid Z]=0,\qquad
E[\varepsilon^2\mid Z]=(e^{sZ-s^2/2}-1)^2(e^t-1).
$$

The residual factors into a function of the increment and a centered function of the stock
at the fixing. Brownian independence gives the conditional moments. The right-hand side is
continuous in $Z$, vanishes at $s/2$ and is positive at $s$. Since the standard Gaussian
assigns positive mass to every open interval, no constant agrees with it almost surely.
The proof includes that last assertion. An operator can now point to a checked case where
using $R$ as the conditional moment gives the wrong answer.

This is a separate scratch proof on the assembled library. It establishes an almost-sure
identity for one fixing at these parameters. A general pointwise formula for arbitrary
schedules remains open in [#606](https://github.com/formal-applied-math/mathfinlib/issues/606).
The queue can now request this kind of experiment automatically. The six-call trial
predates that option. The extra call and the two-search replay are separate evidence.

### Preproduction checks

The updated automation and the reviewed library patch together passed 351 tests at
`809b8315`, including 78 on the queue. The post-review experiment compiled again without
warnings. The proof-term audit confirmed direct use of the assigned theorem and only
the three standard axioms. A second assembly reproduced the Lean sources, compiled index,
blueprint export and ledger input hashes. The recorded verification duration varied.

The private candidate has one missing public tracker link, `thm:asian-price-error`.
Previewing a draft with the link brings the count to zero. No public tracker change,
PR, full CI run or deployment was made. The older LIBOR candidate and this one were
evaluated separately. Combining both would require a new integration and review.

## What would justify turning up autonomy

The [cross-domain trial](autoformalization-generalization-2026-12-20.md) tested whether
the queue could complete three new assignments without an operator repairing the submissions.
It also separated the quality of the scratch proofs from readiness for review.

Use fresh assignments selected before either arm starts. Give a supervised author and an
unattended author the same source, time, tool access and spending ceiling. Freeze the financial
question and a downstream use for each. Record rejections, reviewer hours, changed assumptions,
public API churn, full CI results and first-review acceptance. Preserve unsuccessful runs in the
denominator. Count a contribution requiring a new financial argument from the operator as assisted.
