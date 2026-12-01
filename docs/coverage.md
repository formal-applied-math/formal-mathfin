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


### Two-asset binomial tree with correlated moves (2026-11-29)

Entry `mf-correlated-asset-trees` (benchmarks/binomial.json), module
`MathFin/Models/Binomial/CorrelatedTree.lean`. The two-asset correlated tree, with the
correlation carried by the joint one-step probabilities, is closed at `full`. The correlated
Bernoulli pair `pairMass q1 q2 rho` has Bernoulli marginals for any parameters
(`pairMass_marginal_row`, `pairMass_marginal_col`, `pairMass_sum`); for a free joint up mass the
marginals determine the table (`pairMass_unique`). Its move indicators' covariance is `pairCov`
(`pairMass_covariance`), and `rho` is the indicator correlation when `pairSd` is positive. A
pair exists exactly when `pairCov` lies between the comonotone and countermonotone bounds
(`pairMass_nonneg_iff`, the two-point-grid instance of the Frechet-Hoeffding sharp bounds,
recalled as eq. (2) of Tankov, J. Appl. Probab. 48(2) (2011), arXiv:1004.4153); for `q1`
different from `q2` the feasible `rho` range is a strict
subinterval of `[-1, 1]`. On the step-pair paths `pairFlipMeasure`, each asset's own moves are
the one-asset coin-flip law (`pairFlipMeasure_map_fst`, `pairFlipMeasure_map_snd`), each
deflated spot is a pair-filtration martingale (`martingale_pair_discountedSpot1`,
`martingale_pair_discountedSpot2`), the joint law with CRR marginals prices the two-asset
market (`isPricingMeasure_pairFlipMeasure`), and an option on the joint moves is priced at the
discounted sum over the `4^N` step-pair patterns (`integral_comp_pairFlips`,
`price_twoAssetMarket_pay`), the one-step case being the discounted four-cell table
(`twoAssetPrice_oneStep`). Not proved: the five-node Boyle lattice, correlation that varies
across steps, monitoring off the grid, and incompleteness (that distinct `rho` give distinct
prices, and the full set of pricing measures); the i.i.d. pricing measures proved here form a
one-parameter family indexed by the feasible correlation.
