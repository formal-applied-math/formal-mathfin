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


### The Gaussian short rate solves its SDE, and the bond price satisfies the bond-price SDE (2026-11-30)

Entry `mf-gaussian-short-rate-sde` (`benchmarks/interest_rates.json`), module
`MathFin/Models/Rates/GaussianShortRateSDE.lean`. The Itô-process form of the Gaussian short
rate, `Rates.gaussRatePath` (the deterministic part `HullWhite.deterministic` plus `σ·e^{−κt}`
times the driver integral `∫₀ᵗ e^{κu} dB_u` of `Rates.gaussDriver`), solves its SDE as an
identity of processes (`Rates.gaussRatePath_solves_sde`: drift `θ(t) − κ·r`, diffusion `σ`, by
`ito_formula_adapted_unbounded_process`). At constant forcing `θ ≡ κθ_v` and `κ ≠ 0` the Vasicek
affine form at remaining maturity `T − t` satisfies the bond-price SDE (`Rates.vasicekBondPrice_sde`):
`dP/P = r·dt − vasicekBondB κ (T−t)·σ·dB`. The drift is the Vasicek pricing PDE read in calendar
time, and the diffusion coefficient is `∂_r P = −vasicekBondB κ (T−t)·P` times `σ`. For `0 < κ`
the Vasicek market's price of the unit payment is the affine form
(`Rates.price_pay_vasicekMarket`, existing). For `0 < κ` and each `t ≤ T` the contract value `Contracts.bondPrice` of the Vasicek
discount factor is almost surely the affine form at the library's short rate
(`Rates.contracts_bondPrice_eq`). On the Wiener side, for `0 < κ` the library's Vasicek and
Hull–White short rates are almost surely their deterministic part plus `σ·e^{−κt}` times the
driver kernel's Wiener integral (`Rates.vasicekShortRate_ae_eq_driver`,
`Rates.integratedRate_ae_eq_driver`), and for `0 ≤ κ` the Vasicek kernel's Wiener integral is
`e^{−κt}` times the driver kernel's (`Rates.wienerIntegralLp_kernel_eq`). Corpus: 935 → 936
entries; 76 in `interest_rates.json`.

Not proved: the pathwise identification of the Wiener integral `wienerIntegralLp` with the
localised Itô integral `localItoIntegral`. The SDEs are stated along the Itô-process form of the
rate, and the library's Wiener-representation rates are related to it at each fixed time only,
so the SDE is not stated for `vasicekShortRate` itself. The Hull–White bond SDE with a
time-dependent `θ(t)` (it needs the `θ`-dependent level coefficient) and the CIR volatility case
`dP/P = r dt − B σ √r dz` are not treated.
