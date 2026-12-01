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


### Kyle single-period equilibrium (2026-11-25)

Entry `mf-kyle-equilibrium` (benchmarks/market_microstructure.json), module
`MathFin/Markets/Microstructure/Kyle.lean`.

Proved: in the one-period Kyle model (KyleModel: Gaussian value v ~ N(p0, sigma_v^2), independent
Gaussian noise u ~ N(0, sigma_u^2)), the linear demand x = beta*(v - p0) and linear pricing p = p0 +
lam*(x + u) can form an equilibrium only at beta = sigma_u/sigma_v and lam = sigma_v/(2*sigma_u).
Necessity is kyleEquilibriumCoefficients, which states the best response for the reduced quadratic
payoff (v - p0)*x - lam*x^2; the same conclusion from the expected-profit integral is
kyleEquilibriumCoefficients_of_profit, through the public lemma kyleProfit_integral. The pair itself
satisfying both conditions in the reduced form is existsKyleEquilibrium. In the expected-profit form
(V ~ N(m, tau^2), U ~ N(0, sigma^2) independent, Borel strategies; tau = sigma_v, sigma = sigma_u)
the pair phi(v) = (sigma/tau)(v - m), p(y) = m + tau/(2*sigma)*y is an equilibrium
(kyleEquilibrium_exists): the profit integral E[(v - p(x + U))*x] is (v - m)*x - k*x^2 because E[U]
= 0 (kyleProfit_integral), and efficiency is kyleMarket_isPricingMeasure (date 1, via
kyleMarketEfficiency); the order flow phi(V) + U is kyleFlow (sigma/tau) V U m. The model bundle
behind kyleEquilibrium_exists is built from the laws by a private helper. The market-maker half
(kyleMarketEfficiency) is the bivariate Gaussian projection of v on the order flow, via
BivariateGaussianHyp.conditional_expectation_formula; the informed half (kyleProfit_integral)
reduces the expected profit against the linear rule to the quadratic (v - p0)*x - lam*x^2 because
E[u] = 0; the best response at every signal forces lam > 0 and beta = 1/(2*lam)
(kyleMaxCoefficients); the fixed point gives the coefficients (kyleEquilibriumCoefficients), and the
model bundle is witnessed by independent Gaussian coordinates (kyleModel_prod).
kyleMarket_isPricingMeasure shows that the market maker's price process (p0, then p0 + lam*flow with
the projection slope) is almost surely the conditional-expectation process E[v | order flow] and
that P prices the market whose traded asset is that price (the price process being a P-martingale,
as a step of the proof); kyleEquilibrium_exists takes its efficiency conjunct from it, and the
date-1 case is kyleMarketEfficiency.

Corpus example pins: existence in the expected-profit form with efficiency at the equilibrium slope
(kyleEquilibrium_exists), and necessity of the coefficients from the expected-profit integral
(kyleEquilibriumCoefficients_of_profit, through kyleModel_prod). The other results above, including
kyleEquilibriumCoefficients, kyleProfit_integral, kyleMaxCoefficients, existsKyleEquilibrium,
kyleMarketEfficiency, measurable_kyleFlow and kyleMarket_isPricingMeasure, are module-only results;
every public theorem and lemma of the module is axiom-pinned in MathFin/AxiomAudit.lean or
MathFin/AxiomAuditGen.lean.

Not proved: uniqueness among all demands (open problem #537 (MF-OP-008), frontier node
thm:kyle-equilibrium-unique); the multi-period and continuous-auction versions; the best response
against pricing rules that are not linear; necessity for rules not anchored at p0 (that the
intercepts of an affine pair are forced is not proved); other consequences of Kyle's Theorem 1, such
as the posterior variance Sigma_1 = Sigma_0/2 and the insider's expected profit sigma_v*sigma_u/2.

Blueprint node thm:kyle-equilibrium is delivered by kyleEquilibrium_exists (its frontier entry is removed); the converse direction, uniqueness, stays the frontier node thm:kyle-equilibrium-unique.
