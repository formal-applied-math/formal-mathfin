# The Heath–Jarrow–Morton drift condition

Status of one open program: the HJM drift condition, with the bond dynamics derived from a
stochastic Fubini theorem. The umbrella issue is
[#138](https://github.com/formal-applied-math/formal-mathfin/issues/138). The program sits in the
term-structure [model family](organization.md#kinds-of-randomness-the-model-families); its
frontier nodes are in [`blueprint_frontier.toml`](blueprint_frontier.toml)
(`thm:hjm-log-bond-dynamics`, `thm:hjm-bond-dynamics`, `thm:hjm-drift-condition`,
`thm:hjm-affine-models`, `thm:hjm-short-rate`, `thm:hjm-musiela`).

## The goal

Let `W` be a Brownian motion under the pricing measure. The state is the forward-rate curve
`f(t,T)`, `t ≤ T`, an Itô process in `t` for each maturity `T`:
`df(t,T) = α(t,T) dt + σ(t,T) dW_t`. With the bond `P(t,T) = exp(−∫_t^T f(t,u) du)`, the short
rate `r(t) = f(t,t)` and the bank account `B(t) = exp(∫₀ᵗ r)`, the Heath–Jarrow–Morton drift
condition says that the discounted bonds `P(·,T)/B` are martingales for every `T` exactly when

```
α(t,T) = σ(t,T) · ∫_t^T σ(t,u) du .
```

The target is this equivalence with the bond dynamics derived rather than assumed. The route has
five identities. Writing `α*` and `σ*` for the integrals of `α` and `σ` over `[t,T]`:

1. The log-bond has `dY = (r − α*) dt − σ* dW`, where `Y = log P`. The interchange of
   `∫_t^T (σ(t,u) dW_t) du` with `(∫_t^T σ(t,u) du) dW_t` is the stochastic Fubini theorem, and
   the moving lower limit contributes the term `r(t) dt`.
2. Itô's formula for the exponential gives `dP/P = (r − α* + ½σ*²) dt − σ* dW`.
3. Dividing by the bank account gives `dZ/Z = (−α* + ½σ*²) dt − σ* dW` for `Z = P/B`.
4. `Z` is a local martingale exactly when its drift vanishes, `α* = ½σ*²`.
5. Differentiating in `T` gives `α = σσ*`; integrating from `t` to `T` using `σ*(t,t) = 0` gives
   the converse.

The martingale statement needs an integrability condition beyond the local-martingale form; the
first target is the local-martingale equivalence.

## The shared primitive

An Itô, Wiener or compensated-Poisson integral is a continuous linear map out of an `L²` space, and
a continuous linear map commutes with a Bochner integral
(`ContinuousLinearMap.integral_comp_comm`). The stochastic Fubini theorem is that commutation plus
one analytic fact, the pointwise representative of an `L²`-valued Bochner integral. It is proved
once for any continuous linear map, and each integral is an instance.

## What is proved

* `StochasticFubini.coeFn_integral_ae_eq` and `StochasticFubini.stochFubini_ofCLM`
  (`Probability/Brownian/Ito/StochasticFubini.lean`): for a continuous linear
  `I : Lp ℝ 2 m →L[ℝ] F` and a Bochner-integrable family `φ : A → Lp ℝ 2 m` with jointly
  integrable representatives `ψ`, `∫ u, I (φ u) ∂ν = I g` for any `g` representing
  `x ↦ ∫ u, ψ u x ∂ν`. Corpus entry `sc-stochastic-fubini-clm`.
* `StochasticFubini.stochFubini_ito` and `StochasticFubini.stochFubini_wiener`
  (`Probability/Brownian/Ito/StochasticFubiniIto.lean`): the instances at the Itô isometry on
  `[0,T]` and at `wienerIntegralLp`. Corpus entries `sc-stochastic-fubini-ito` and
  `sc-stochastic-fubini-wiener`.
* `StochasticFubini.stochFubini_itoProcessCLM`, `StochasticFubini.stochFubini_process` and
  `StochasticFubini.stochFubini_exists_versions`
  (`Probability/Brownian/Ito/StochasticFubiniProcess.lean`, on the general filtration): at each
  `t ≤ T` the parameter integral of the time-`t` Itô integrals is the time-`t` integral of the
  integrated integrand in `L²(μ)`; for **given** jointly measurable, dominated, continuous
  versions of the integral processes, almost surely and for all `t ≤ T` at once, their parameter
  integral is the continuous version of the process of the integrated integrand; and such versions
  exist for every Bochner integrable family `φ` with jointly integrable representatives `ψ`, over a
  Brownian motion with continuous paths and `0 < T`, so the pathwise identity holds with no
  hypothesis on the versions. The existence goes through `CommonPathCLM.itoPathCLM`, the Itô integral as a
  continuous linear map `L²(trim_T) →L Lp C([0,T], ℝ) 2 μ` of norm at most `2` (Doob), and
  `Lp.exists_jointVersion_ae` (`Probability/Analysis/JointVersion.lean`), a jointly measurable
  version of an `Lp`-valued family. Corpus entry `sc-stochastic-fubini-process`.
* `HJMModel.starDrift_eq_half_sq_iff` and `timeIntegral_eq_half_sq_iff`
  (`Models/Rates/HJMDriftCondition.lean`): step 5 as a deterministic identity at one `(t, ω)`. For
  drift and volatility continuous in the maturity on `[t, ∞)`, `α*(t,T) = ½σ*(t,T)²` for all `T ≥ t`
  iff `α(t,T) = σ(t,T) σ*(t,T)` for all `T ≥ t`. Corpus entry `mf-hjm-drift-condition-core`.
  Its consequences `drift_of_const_vol` (constant volatility: `α = σ²(T − t)`, the Ho–Lee drift)
  and `drift_of_exp_vol` (volatility `σ e^{-κ(u-t)}`: integrated volatility `σ B(T−t)` with
  `B = vasicekBondB`, the Vasicek affine coefficient, and `α = σ² e^{-κ(T-t)} B(T−t)`); corpus
  entries `mf-hjm-ho-lee-drift` and `mf-hjm-vasicek-volatility-drift`. These say nothing about the
  bond dynamics or local martingales, and do not derive the Ho–Lee or Vasicek bond price.
* `HJMModel.log_bond_eq` (`Models/Rates/HJMLogBond.lean`): step 1, **pathwise**. For a scenario whose
  drift is jointly integrable on `(0,T]²`, `log P(t,T) = log P(0,T) + ∫₀ᵗ (r_s − α*(s,T)) ds − Ξ(t,T)`
  with `Ξ(t,T) = ∫₀ᵀ S(w∧t, w) dw` (`logBondNoise`), `S` the stochastic term of the forward rate
  (`stochTerm`). The moving boundary is the splitting `(0,T] = (0,t] ∪ (t,T]` of one integral over
  the maturity, which is where `r_s = f(s,s)` enters; the drift term is Fubini on the strip
  (`integral_integral_Ioc_min_swap`). No stochastic integral is involved.
* `HJMModel.logBondNoise_ae_eq` and `HJMModel.log_bond_dynamics`
  (`Models/Rates/HJMLogBondDynamics.lean`): at each **fixed** `t ≤ T ≤ H`, `Ξ(t,T) = (∫ σ*(·,T) dB)_t`
  almost surely, by `stochFubini_ofCLM` for the family `w ↦ 𝟙_{(0,w]} σ(·,w)` (`volTrunc`) and the
  locality `itoProcessCLM_sub_restrictAfterCLM`; hence the log-bond dynamics at fixed `t`. The
  Bochner integrability of the family, the joint integrability of its representatives and of the
  stochastic terms are hypotheses. Corpus entries `mf-hjm-log-bond-pathwise` and
  `mf-hjm-log-bond-dynamics-fixed-time`.
* `HJMModel.integral_discount_eq` (`Models/Rates/HJMDiscountExpectation.lean`): for a deterministic
  integrated volatility `σ*(s,t) = F(s)`, `F ∈ L²`, and the integrated drift condition on `(0,t]`,
  `𝔼[D(t)] = P(0,t)`: the pricing hypothesis of `value_fixedFlows_hjm`, from the fixed-time
  log-bond dynamics at `T = t` and the Wiener exponential moment. Corpus entry
  `mf-hjm-expected-discount`.
* `HJMModel.integral_discount_eq_of_detVol` (`Models/Rates/HJMDeterministicVol.lean`): the same
  conclusion with the integrability hypotheses derived from a deterministic square integrable
  volatility `σ` (the joint measurability of the stochastic term and the drift integrability stay
  hypotheses).
* `HJM.hoLee` (`Models/Rates/HJMHoLee.lean`): the Ho–Lee forward curve as an `HJMModel`, with the
  drift condition, `𝔼[D(t)] = exp(−∫₀ᵗ f₀)`, the coupon bond value, and the equality with the
  short-rate bond price of `HoLeeBondPrice.lean` (through its Wiener representation `bondRate`) at
  time `0` for the induced curve. Corpus entry
  `mf-hjm-holee-expected-discount`.
* `HJM.HJMModel` and its derived objects `bond`, `shortRate`, `integratedRate`, `bankAccount`,
  `discountedBond`, `starDrift`, `starVol` (`Models/Rates/HJM.lean`), with `bond_self`,
  `bond_pos`, `bankAccount_pos`, `discountedBond_pos`, and `bond_of_flat` (on a flat curve the bond
  is `zcbFormula r t T`).
* `value_fixedFlows_hjm` and `value_fixedFlows_hjm_flat` (`Models/Rates/HJMBond.lean`): a schedule
  of fixed cash flows is worth `∑ P(0, tᵢ) cᵢ` given the pricing hypothesis `𝔼[D tᵢ] = P(0, tᵢ)`,
  and unconditionally on a flat deterministic curve. The hypothesis is what the drift condition
  would deliver, so the first of these is a `reduced_core` entry (`mf-hjm-fixed-flows`; the flat
  case is `mf-hjm-flat-curve-fixed-flows`).

## What is open

* The Lévy instance of stochastic Fubini, through `itoLevyIntegralL2`. No declaration exists yet.
* The refactor of the integrated-rate step of the Vasicek bond price onto the Wiener instance.
* The log-bond dynamics **as an identity of processes in `t`** (step 1 is proved at each fixed `t`
  only; the all-`t` form can now go through `stochFubini_process`, which since #444 holds with no
  hypothesis on the versions), then the bond and discounted-bond dynamics (Itô's formula for the
  exponential along `ito_formula_adapted_unbounded_process`, whose input is a `localItoProcess`)
  and the equivalence of `α* = ½σ*²` with the local-martingale property of the discounted bond
  (steps 2 to 4). The direction "local martingale ⇒ zero drift" rests on the uniqueness of the
  semimartingale decomposition, proved (`ae_forall_eq_of_decomposition`), applied in
  `DriftUniqueness.isLocalMartingale_iff_drift_eq_zero` (abstract in the martingale) and
  instantiated at the library's Itô process, `localItoProcess`
  (`ItoFormulaAdapted.isLocalMartingale_localItoProcess_iff_drift_eq_zero`, entry
  `sc-ito-process-local-martingale-iff-zero-drift`): for every continuous version `X` of the Itô
  process on `[0, T]`, adapted to the null-augmented Brownian filtration and frozen at `T`, `X − X₀`
  is a local martingale iff the drift rate vanishes on `(0, T]`. What the HJM drift condition still
  needs from the model: the discounted bond as such an Itô process. `HJMModel` states the forward
  curve only almost surely at each fixed `(t, T)` (`fwd_ito`), so `bond · T` and `discountedBond · T`
  are not shown to have any pathwise regularity in `t`; the all-`t` log-bond dynamics, and the
  coefficients `α*(·,T)`, `σ*(·,T)` as continuous adapted processes (needed to read the log bond as
  a `localItoProcess`), need a version bundle beside `HJMModel` (a forward curve continuous in
  `(t, u)` with the dynamics holding on every path of a version), and the integrated volatility's
  Itô integral must be identified with `localItoIntegral` (the integral of the `L²` class `g`
  representing `σ*(·,T)` is `itoProcessCLM`, while `localItoIntegral` is the clipped continuous
  version).
  Step 5 is proved as a deterministic identity.
* The general short-rate dynamics induced by `r(t) = f(t,t)`, the Ho–Lee affine bond at
  arbitrary observation times and the Musiela parametrization `r(t,x) = f(t,t+x)`.
  For exponential volatility and compatible initial data,
  [HJMExponential](../MathFin/Models/Rates/HJMExponential.lean) identifies the diagonal
  with a Hull–White rate at each fixed time and connects the bond to `bondPrice_hullWhite`
  and, for constant forcing, `vasicekBondPrice_affine`. See the
  [precise assumptions](coverage.md#exponential-hjm-volatility-and-affine-bonds-issue-157).
* Removing the pricing hypothesis of `value_fixedFlows_hjm` once the drift condition is a theorem
  about martingales.

## Open issues

| issue | content |
|---|---|
| [#138](https://github.com/formal-applied-math/formal-mathfin/issues/138) | umbrella |
| [#142](https://github.com/formal-applied-math/formal-mathfin/issues/142) | Stochastic Fubini, Itô, terminal |
| [#143](https://github.com/formal-applied-math/formal-mathfin/issues/143) | Stochastic Fubini, Itô, process |
| [#144](https://github.com/formal-applied-math/formal-mathfin/issues/144) | Stochastic Fubini, Wiener, and the Vasicek refactor |
| [#145](https://github.com/formal-applied-math/formal-mathfin/issues/145) | Stochastic Fubini, Lévy (also unblocks #132, #133) |
| [#146](https://github.com/formal-applied-math/formal-mathfin/issues/146), [#147](https://github.com/formal-applied-math/formal-mathfin/issues/147), [#148](https://github.com/formal-applied-math/formal-mathfin/issues/148) | log-bond dynamics: fixed lower limit, moving-boundary term, assembly |
| [#149](https://github.com/formal-applied-math/formal-mathfin/issues/149), [#150](https://github.com/formal-applied-math/formal-mathfin/issues/150) | bond and discounted-bond dynamics |
| [#151](https://github.com/formal-applied-math/formal-mathfin/issues/151), [#152](https://github.com/formal-applied-math/formal-mathfin/issues/152), [#153](https://github.com/formal-applied-math/formal-mathfin/issues/153), [#154](https://github.com/formal-applied-math/formal-mathfin/issues/154) | drift condition: integrated, pointwise, converse, equivalence |
| [#155](https://github.com/formal-applied-math/formal-mathfin/issues/155), [#156](https://github.com/formal-applied-math/formal-mathfin/issues/156), [#157](https://github.com/formal-applied-math/formal-mathfin/issues/157), [#158](https://github.com/formal-applied-math/formal-mathfin/issues/158) | short rate, Ho–Lee, Vasicek and Hull–White, Musiela |

The Itô-jump consumers of the Lévy instance are
[#132](https://github.com/formal-applied-math/formal-mathfin/issues/132) (the Itô–Lévy formula)
and [#133](https://github.com/formal-applied-math/formal-mathfin/issues/133) (the Merton PIDE).
The model bundle (#139) and the tower-agnostic primitive (#141) are closed.

## References

* Heath, Jarrow, Morton (1992), *Bond pricing and the term structure of interest rates*,
  Econometrica 60(1).
* Björk, *Arbitrage Theory in Continuous Time*, 3rd ed., ch. 23–25.
* Filipović, *Term-Structure Models: A Graduate Course*.
* Veraar (2012), *The stochastic Fubini theorem revisited*, Thm 2.2.
