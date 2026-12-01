# Formalization Status

This project distinguishes two claims:

1. **Backend verification coverage:** active Lean code checks successfully.
2. **Faithful theorem formalization:** the checked statement closely matches the course theorem AND the proof is a real derivation, not a structural projection from an axiomatized conclusion.

The first claim is useful engineering evidence. The second is the academic claim. Do not collapse them.

## Status Vocabulary

- `full`: a faithful formal **derivation** of the textbook theorem from its hypotheses. The hypotheses must be encoded honestly (not the conclusion in disguise) and the proof must do real work — `ring`/`simp`/`rfl` on a structure-projection target does NOT qualify.
- `library_wrapper`: the active code directly invokes a named Lean library theorem whose statement matches the benchmark theorem. The library does the real work.
- `reduced_core`: the active code is honest but narrower than the textbook theorem. This includes:
  - Algebraic / analytic / distributional core checks (e.g., a constant-θ MGF identity behind Wald's exponential).
  - Lean specifications where the textbook conclusion is encoded as a structure field and the proof reads it off via projection. The structure pins down the textbook STATEMENT but does not derive the conclusion.
- `placeholder`: active prover code verifies but does not yet encode a meaningful formal statement of the textbook theorem.

For delivery claims, count only:

```text
full + library_wrapper
```

Report `reduced_core` and `placeholder` separately. **Spec-with-axiomatized-conclusion is `reduced_core`, not `full`.**

## Current Audit


### The backtest: the binomial count of exceptions and their independence (2026-12-02)

Four `full` entries. `qrm-backtest-exceptions-binomial`
(`benchmarks/quantitative_risk_management.json`) adds `MathFin/Risk/Backtest.lean`: a loss with
continuous cdf exceeds its alpha-value-at-risk with probability exactly `1 - alpha`
(`MathFin.probability_of_exception`, resting on `MathFin.valueAtRisk` as the alpha-quantile of
the loss law), so under the model's hypothesis the count of i.i.d. exceptions over n days has
the binomial law `Bin(R, n, 1 - alpha)` (`MathFin.exceptionCount_binomial`, on
`MathFin.bernoulliCount` from `MathFin/Probability/Laws/BernoulliCount.lean`). The tail
probability of the count test is not derived. `qrm-backtest-exceptions-clustering`
(`MathFin/Probability/Discrete/ExceptionClustering.lean`) states independence of exceptions at
the level of cylinder probabilities of the two-state path law: the independence benchmark
`MathFin.constTransition` factors per day, two chains agree on all cylinders exactly when their
transition laws agree (`MathFin.markovPathMeasure_cylinders_eq_iff`, on
`MathFin.markovPathMeasure_cylinder`), and the cluster likelihood ratio
(`MathFin.clusterLikelihoodRatio_eq_prod`, `MathFin.clusterLikelihoodRatio_eq_one_iff`) is
identically 1 exactly under transition-independence; the chi-square law of the test statistic
is not derived. `qrm-es-splitting-first-fall` (in `MathFin/Risk/Backtest.lean`) proves the
fall of expected shortfall at the two-half-bond split at the 95% level:
`MathFin.finiteES_two_halves = 258/5 < 80 = finiteES oneQ oneL`
(`MathFin.finiteES_two_halves_lt_one_bond`), the window where value-at-risk's subadditivity
already fails (`MathFin.DiscreteVaR.finiteVaR_subadditivity_fails`); the general-alpha window
and the monotone fall in the number of names are not derived. Corpus 935 to 939 entries (895 full, from 891).
All four axiom-clean.

### The minimum-variance futures hedge ratio (2026-12-02)

One `full` entry, `mf-futures-hedge-min-var` (`benchmarks/portfolio_and_performance.json`),
in `MathFin/Choice/Portfolio/FuturesHedge.lean`. The hedged position `(1, -h)` under `covTwo`
has `portfolioVarN` quadratic in the hedge ratio (`MathFin.portfolioVarN_hedged`); the weight
`h* = rho*sigma1/sigma2` minimises it (`MathFin.portfolioVarN_hedge_min`) at
`sigma1^2 (1 - rho^2)` (`MathFin.portfolioVarN_hedge_min_eq`), and `h*` is the beta of the
spot change against the futures change (`MathFin.hedgeWeight_eq_beta`, on `MathFin.beta`). In
the probability shape the quadratic is `Var[Y - h X]` (`MathFin.variance_hedged`), minimised
at the regression slope `beta cov[Y, X] Var[X]`
(`MathFin.variance_hedged_min_eq_beta`), with minimum `Var Y - Cov^2/Var X`
(`MathFin.variance_hedged_min_eq`). This is a different family from the budget-constrained
two-asset minimum of `mf-markowitz-min-var-value` (the spot weight is pinned at 1 and the
futures weight is free). The daily-settlement refinement and tailing the hedge are not
derived. Axiom-clean.

### The 2026-11-25 merge
