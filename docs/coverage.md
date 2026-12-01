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


### Gamma swap replication and fair strike (2026-11-28)

One `reduced_core` entry in `benchmarks/jumps_and_variance_swaps.json` (85 entries in that file). It is `reduced_core` because the Itô identification of the strip with the floating leg is not derived and no stochastic process appears; the three public theorems instantiate `carrMadan_spanning` / `integral_eq_carrMadan` at one payoff.

- **`mf-gamma-swap-replication`** (MathFin/Models/ModelFree/GammaSwap.lean): the gamma swap
  (Jacquier–Slaoui arXiv:1004.0125, section 2) runs on the payoff
  `phi(x) = x log(x/kappa) - x + kappa`, whose convexity `phi'' = 1/K` is the gamma swap's
  strip weight — where the log payoff's Carr–Madan weight is `-1/K^2` (the variance swap's
  strip), the gamma swap's is `1/K`. `gammaSwapPayoff_eq_strip` proves the payoff equals its
  own `1/K`-weighted strip of OTM puts on `[L, kappa]` and calls on `[kappa, U]`, pathwise on
  a positive compact strike range: `phi(kappa) = phi'(kappa) = 0`, so no cash or forward leg
  remains. `Market.IsPricingMeasure.integral_eq_gammaSwap` lifts it to a market with unit
  numeraire: under a pricing measure `Q` with `S_T` in the range almost surely, the expected
  payoff is the market price of that strip (`Market.IsPricingMeasure.integral_eq_carrMadan`
  instantiated at the payoff). `Market.gammaSwapFairStrike` is the normalized strip as
  twice the strip per `kappa * T` — the source's printed
  `K_Gamma = (2e^{2rT}/(T S_0))[integral P/K + integral C/K]` at the zero-rate,
  numeraire-discounted instance where the factor collapses to `2` (reference level in the
  `S_0` slot, compact range) — and `gammaSwapFairStrike_eq_integral` proves
  `2 E_Q[phi(S_T)]/(kappa T)`, the level the source's floating leg reads at under
  its zero-rate Itô dynamics at the at-the-money-forward instance `kappa = F_0` (that
  Itô identification is the source's and is not proved here).

  Disclosed out of scope: the unbounded strip, the nonzero-rate factor `e^{2rT}`, the
  mark-to-market formula, the Greeks and the dynamic dispersion decomposition of the source's
  §5 (they need the forward dynamics of `S` and a multi-asset index), and the static
  dispersion decomposition of the source's §3.1. Axioms-clean, `reduced_core`.

### The 2026-11-25 merge
