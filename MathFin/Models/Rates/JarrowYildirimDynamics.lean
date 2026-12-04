/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Pricing.WienerIntegralForwardMeasure
public import MathFin.Models.Rates.Inflation

/-!
# Jarrow–Yildirim: the identification and the real-rate drift shift

This is not the SDE statement of Bagaria's eq. (17.9). Two model-level facts that the landed
inflation layer (`Models/Rates/Inflation.lean`, `Models/Rates/JarrowYildirim.lean`) carries as
hypotheses are stated here: one is a change-of-measure identity that holds by the definition of
the index, the other a one-horizon Gaussian law. Both are stated here as one-time laws at a horizon
`S` (terminal distributions of Wiener integrals
against one pre-Brownian motion), not as SDE statements: the drift shift keeps its variance and
moves its mean; the identification is a change-of-measure transport. The SDE shape of Bagaria's
Calculation 17.7 is not claimed: the library's Itô formulae cover one Brownian driver
(`MathFin.ItoFormulaAdapted`) and an independent Brownian pair with bounded spatial derivatives
(`MathFin.FilteredIto.CommonIto.ito_formula`), while the product `I·Pʳ` rides correlated drivers
with unbounded (linear) tests.

Write `ε = exp(∫₀ˢ g dB − ⟪g,g⟫/2)` for the normalized exponential of the index driver kernel
`g` (the Doléans exponential of the index's driving Brownian motion), `Bⁿ` and `Bʳ` for the
nominal and real bank-account terminals, and

  `Qʳ := forwardMeasure Qn (fun ω ↦ Real.exp (⟪g,g⟫_ℝ / 2 − ∫₀ˢ g dB))`,

the `S`-forward measure of `1/ε`. Its density is `dQʳ/dQn = ε`. Reading `Qʳ` as the numéraire
measure of `I·Bʳ` for the index `I = I₀·ε·Bⁿ/Bʳ` — the change of country of Bagaria §17.3,
with the price index in the place of the exchange rate — is an informal reading, exact
for `I₀ > 0` and `Bʳ > 0` and not proved here; the theorems below price through
`forwardMeasure_price` directly. `Bʳ` is an arbitrary positive account, not tied to the real
short rate.

* **The identification** (`indexLinkedBond_realCurve_price`, the `hident` of `Inflation.lean`):
  it holds by construction. `jyIndexTerminal` is defined as `I₀·ε·Bⁿ/Bʳ` and `Qʳ` is the forward
  measure of `1/ε`, so the identity is `forwardMeasure_price`, the change-of-measure identity;
  nothing ties `Bʳ` to a real short rate. With the index `I` so defined, the index-linked bond is
  priced on the real curve,

  `𝔼^{Qn}[I / Bⁿ] = I₀ · Pʳ`,  where `Pʳ = 𝔼^{Qʳ}[1/Bʳ]`,

  for every positive nominal account `Bⁿ`; the real account enters the identity without
  hypotheses, and no integrability is assumed beyond what the statement displays. The corollaries
  `forwardIndex_eq_of_realCurve_price` and `breakeven_eq_of_realCurve_price` run
  `ZCSwap.forwardIndex_eq` and `ZCSwap.breakeven_eq` in the model, so eqs. (17.6) and (17.7)
  hold without `hident`.
* **The real-rate drift shift** (`realRate_hasLaw_realMeasure`, eq. (17.9)): the real short rate
  `r = m + σ_r·∫₀ˢ f dB` under `Qn` has, under `Qʳ`, the same variance and a mean higher by
  `σ_r·⟪f, g⟫`; with the drivers' covariance tied to the correlation and the index volatility by
  `⟪f, g⟫ = ρ_{rI}·σ_I·S`, the shift is `ρ_{rI}σ_rσ_I·S`. This is the one-horizon law only; that the
  drift under `Qn`
  carries `δ = −ρ_{rI}σ_rσ_I` per unit time (eq. (17.9)'s printed SDE form) is not proved. The
  hypothesis `hρ` does not constrain `|ρ_{rI}| ≤ 1`.

## Main definitions

* `jyRealMeasureAccount`: the reciprocal of the normalized index-driver exponential,
  `exp(⟪g,g⟫_ℝ/2 − ∫₀ˢ g dB)`; its `S`-forward measure is `Qʳ`.
* `jyIndexTerminal`: the index as the exchange rate, `I₀·ε·Bⁿ/Bʳ`.

## Main results

* `integral_jyExchangeDensity_eq_one`: `𝔼[ε] = 1` — the Doléans normalization that makes `Qʳ` a
  probability measure with `P = 𝔼[1/(1/ε)] = 1`.
* `realRate_hasLaw_realMeasure`: the real rate under `Qʳ`; the one-horizon mean shift
  `σ_r·⟪f, g⟫` (`ρ_{rI}σ_rσ_I·S` under `hρ`), the terminal-law form of eq. (17.9).
* `indexLinkedBond_realCurve_price`: the identification, `𝔼^{Qn}[I/Bⁿ] = I₀·𝔼^{Qʳ}[1/Bʳ]`.
* `forwardIndex_eq_of_realCurve_price`, `breakeven_eq_of_realCurve_price`: eqs. (17.6)/(17.7)
  hold in the model without the identification hypothesis.

## Scope

One-time laws only. The drift shift is a statement about the terminal distribution of the real
rate at `S`; that the rate follows an SDE with the shifted drift at every `t`, and the Itô
product rule on `I·Pʳ(t,T)`, are not claimed: the library's Itô formulae cover one Brownian
driver and an independent pair with bounded spatial derivatives, while `I·Pʳ` rides correlated
drivers with unbounded (linear) tests. The identification is the terminal-slice form of the
tradability of `I·Pʳ(t,T)`: the exchange rate `I·Bʳ/Bⁿ = I₀·ε` is a normalized exponential
martingale at the horizon, which is what `𝔼^{Qn}[I·Bʳ/Bⁿ] = I₀` says; the process-level
martingale property in `t` is not claimed. The forward-index martingale with `V(0,T)` and the
exact year-on-year caplet of the frontier node are not here. Junk corners: `jyIndexTerminal`
at `Bⁿ = 0` or `Bʳ = 0` is junk (`I₀·ε·Bⁿ/Bʳ` by Lean's division convention); the
identification is stated with `Bⁿ` positive, which is what its proof consumes, and carries no
hypothesis on `Bʳ` — the identity holds verbatim at `Bʳ = 0`, where both sides are the junk
value. `realRate_hasLaw_realMeasure`
needs no `|ρ_{rI}| ≤ 1` bound (the convention of `Models/Rates/TimingAdjustment`); the
hypotheses hold jointly with `f` the unit kernel and `g = σ_I·(ρ_{rI}·1 + √(1−ρ_{rI}²)·h)` for
any `h` orthogonal to `1` of squared norm `S` (e.g. the centred half–half kernel over `(0,S]`),
so `ρ_{rI}` is genuinely the drivers' correlation there.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 17 §17.3
  (Calculation 17.5, eqs. 17.6/17.7) and §17.4, Calculation 17.7 (eq. 17.9)
* [D. Brigo and F. Mercurio, *Interest Rate Models --- Theory and Practice*][BrigoMercurio2006],
  2nd ed. (2006), §15.3 (the JY model; the drift shift of the real rate under the nominal
  measure)
* [H. Dam, A. Macrina, D. Skovmand and D. Sloth, *Rational Models for Inflation-Linked
  Derivatives*, SIAM J. Financial Mathematics 11(4) (2020), 974–1006][DamMacrinaSkovmandSloth2020],
  §2.2 of the arXiv version 1801.08804
* [R. Jarrow and Y. Yildirim, *Pricing Treasury Inflation Protected Securities and Related
  Derivatives using an HJM Model*, J. Financial and Quantitative Analysis 38(2) (2003),
  337–358][JarrowYildirim2003] (the model; not consulted — see the scope note in
  `Models/Rates/JarrowYildirim.lean`)

## Tags

Jarrow–Yildirim, inflation model, change of numéraire, quanto adjustment, drift shift,
identification, Hull–White, MSC 91G30, MSC 91G20, JEL E31
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open MathFin.WienerIntegralL2
open scoped NNReal InnerProductSpace

namespace MathFin.Inflation.JarrowYildirim

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Qn : Measure Ω} [IsProbabilityMeasure Qn]
  {B : ℝ≥0 → Ω → ℝ}

/-- The **real-measure account**: the reciprocal of the normalized index-driver exponential,
`exp(⟪g,g⟫_ℝ/2 − ∫₀ˢ g dB)`, for an index driver kernel `g`. Its `S`-forward measure
`forwardMeasure Qn (jyRealMeasureAccount hB S g)` has density `dQʳ/dQn = ε` with
`ε = exp(∫₀ˢ g dB − ⟪g,g⟫_ℝ/2)` (`integral_jyExchangeDensity_eq_one`), so it is the numéraire
measure of the index-linked real account when the index is `jyIndexTerminal` — the real
economy's own measure. -/
noncomputable def jyRealMeasureAccount (hB : IsPreBrownianReal B Qn) (S : ℝ≥0)
    (g : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (S : ℝ)))) : Ω → ℝ :=
  fun ω ↦ Real.exp (⟪g, g⟫_ℝ / 2 - wienerIntegralLp B hB S g ω)

/-- The **index as an exchange rate** (Bagaria ch. 17 §17.3): the normalized exponential of the
index driver, `ε = exp(∫₀ˢ g dB − ⟪g,g⟫_ℝ/2)`, scaled by today's index `I₀` and the accounts,
`I = I₀·ε·Bⁿ/Bʳ` — the terminal value of the index in the Jarrow–Yildirim model, with `Bⁿ` the
nominal and `Bʳ` the real bank-account terminals. Then `I·Bʳ/Bⁿ = I₀·ε`. For `I₀ > 0` and
`Bʳ > 0`, `Qʳ = forwardMeasure Qn (jyRealMeasureAccount hB S g)` reads as the numéraire measure
of `I·Bʳ` (`numeraireMeasure Qn Bⁿ (fun ω ↦ I ω * Bʳ ω) 1 I₀`, densities `I·Bʳ/(I₀·Bⁿ) = ε` and
`1/(1/ε) = ε`, both normalized by `𝔼[ε] = 1`) — an informal reading, not proved here;
`indexLinkedBond_realCurve_price` derives the price identity from `forwardMeasure_price`. -/
noncomputable def jyIndexTerminal (hB : IsPreBrownianReal B Qn) (S : ℝ≥0)
    (g : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (S : ℝ)))) (I₀ : ℝ) (Bn Br : Ω → ℝ) :
    Ω → ℝ :=
  fun ω ↦ I₀ * Real.exp (wienerIntegralLp B hB S g ω - ⟪g, g⟫_ℝ / 2) * Bn ω / Br ω

/-- The **Doléans normalization**: `𝔼[exp(∫₀ˢ g dB − ⟪g,g⟫_ℝ/2)] = 1` for every index-driver
kernel. It makes `Qʳ` a probability measure (`forwardMeasure_isProbabilityMeasure`, the
reciprocal account `jyRealMeasureAccount` being positive and integrable) with normalisation
`𝔼[1/(1/ε)] = 1`. -/
theorem integral_jyExchangeDensity_eq_one (hB : IsPreBrownianReal B Qn) (S : ℝ≥0)
    (g : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (S : ℝ)))) :
    ∫ ω, Real.exp (wienerIntegralLp B hB S g ω - ⟪g, g⟫_ℝ / 2) ∂Qn = 1 := by
  have hnorm : ⟪g, g⟫_ℝ = ∫ s in Set.Ioc (0 : ℝ) (S : ℝ), (g s) ^ 2 := by
    rw [real_inner_self_eq_norm_sq, lp_two_norm_sq]
  have h := integral_exp_neg_add_mul_wienerIntegralLp hB S (⟪g, g⟫_ℝ / 2) (-1) g
  rw [hnorm] at h
  have hint : (∫ ω, Real.exp (wienerIntegralLp B hB S g ω - ⟪g, g⟫_ℝ / 2) ∂Qn)
      = (∫ ω, Real.exp (-(⟪g, g⟫_ℝ / 2 + -1 * wienerIntegralLp B hB S g ω)) ∂Qn) := by
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only []
    congr 1
    linarith
  rw [hint, hnorm, h, show ((-1 : ℝ) ^ 2) = 1 from by norm_num, one_mul, neg_add_cancel,
    Real.exp_zero]

/-- **The real rate under the real economy's measure** — the one-horizon mean shift
`σ_r·⟪f, g⟫`, i.e. `ρ_{rI}σ_rσ_I·S` under `hρ` (Bagaria ch. 17 §17.4, Calculation 17.7,
eq. (17.9)), in one-time-law form; the SDE-level drift `−ρ_{rI}σ_rσ_I` is not proved. The real short
rate
is `r = m + σ_r·∫₀ˢ f dB` under the nominal measure `Qn` (`f` its driver kernel), and the price
index rides the driver kernel `g`. The measure `Qʳ := forwardMeasure Qn (jyRealMeasureAccount
hB S g)` — the `S`-forward measure of `1/ε`, `ε` the normalized index-driver exponential, the
numéraire measure of the index-linked real account (`indexLinkedBond_realCurve_price`) — is the
real economy's own measure. Under it the rate keeps its variance and its mean shifts by
`σ_r·⟪f, g⟫`; with the drivers' covariance tied to the correlation and the index volatility by
`hρ : ⟪f, g⟫_ℝ = ρ_{rI}·σ_I·S`, the shift is `ρ_{rI}σ_rσ_I·S`: the quanto adjustment with the
real rate in the place of the foreign asset and the price index in the place of the exchange
rate, at one horizon. That the drift under `Qn` is `−ρ_{rI}σ_rσ_I` per unit time at every `t`
is not proved. `hρ` is a constraint on `⟪f, g⟫` only; it does not bound `|ρ_{rI}| ≤ 1`.

The hypotheses hold jointly with `f` the unit kernel (`⟪f, f⟫ = S`, so the variance is
`σ_r²·S`) and `g = σ_I·(ρ_{rI}·1 + √(1−ρ_{rI}²)·h)` for any kernel `h` orthogonal to `1` with
`‖h‖² = S` (e.g. the centred half–half kernel over `(0,S]`), so `ρ_{rI}` is genuinely the
drivers' correlation there; the algebra needs no `|ρ_{rI}| ≤ 1` bound (the convention of
`MathFin.integral_mul_exp_neg_gaussian` in `Models/Rates/TimingAdjustment`). The measure `Qʳ`
is a probability measure by `forwardMeasure_isProbabilityMeasure` (the normalisation is
`integral_jyExchangeDensity_eq_one`). -/
theorem realRate_hasLaw_realMeasure (hB : IsPreBrownianReal B Qn) (S : ℝ≥0)
    (m σr ρrI σI : ℝ) (f g : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (S : ℝ))))
    (hρ : ⟪f, g⟫_ℝ = ρrI * σI * S) :
    HasLaw (fun ω ↦ m + σr * wienerIntegralLp B hB S f ω)
      (gaussianReal (m + ρrI * σr * σI * S)
        ((σr ^ 2 * ∫ s in Set.Ioc (0 : ℝ) (S : ℝ), f s ^ 2).toNNReal))
      (forwardMeasure Qn (jyRealMeasureAccount hB S g)) := by
  have hlaw : HasLaw (fun ω ↦ m + σr * wienerIntegralLp B hB S f ω)
      (gaussianReal m ((σr ^ 2 * ∫ s in Set.Ioc (0 : ℝ) (S : ℝ), f s ^ 2).toNNReal)) Qn := by
    have h1 := gaussianReal_const_mul (wienerIntegralLp_hasLaw_gaussian hB S f) σr
    have h2 := gaussianReal_const_add h1 m
    have hvar : NNReal.mk (σr ^ 2) (sq_nonneg σr)
        * ((∫ s in Set.Ioc (0 : ℝ) (S : ℝ), f s ^ 2).toNNReal)
        = ((σr ^ 2 * ∫ s in Set.Ioc (0 : ℝ) (S : ℝ), f s ^ 2)).toNNReal := by
      apply NNReal.eq
      rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal', Real.coe_toNNReal']
      rcases le_or_gt (∫ s in Set.Ioc (0 : ℝ) (S : ℝ), f s ^ 2) 0 with h | h
      · have haw : σr ^ 2 * (∫ s in Set.Ioc (0 : ℝ) (S : ℝ), f s ^ 2) ≤ 0 := by nlinarith
        rw [max_eq_right h, mul_zero, max_eq_right haw]
      · rw [max_eq_left h.le, max_eq_left (mul_nonneg (sq_nonneg σr) h.le)]
    rw [show ((σr * 0 : ℝ) + m) = m from by ring, hvar] at h2
    refine ⟨h2.aemeasurable.congr (Filter.Eventually.of_forall fun ω ↦ ?_), ?_⟩
    · simp
    · refine (Measure.map_congr (Filter.Eventually.of_forall fun ω ↦ ?_)).trans h2.map_eq
      simp
  have h := hasLaw_forwardMeasure_wienerIntegralLp hB S m (⟪g, g⟫_ℝ / 2) σr (-1) m f g hlaw
  simp only [hρ, mul_neg_one, neg_mul, one_mul] at h
  have hAcc : jyRealMeasureAccount hB S g
      = fun ω ↦ Real.exp (⟪g, g⟫_ℝ / 2 + -wienerIntegralLp B hB S g ω) := by
    funext ω
    simp only [jyRealMeasureAccount]
    ring_nf
  rw [show m + ρrI * σr * σI * S = m - -(σr * (ρrI * σI * S)) from by ring, hAcc]
  exact h

/-! ### The identification -/

omit [IsProbabilityMeasure Qn] in
/-- The reciprocal of the real-measure account is the normalized index-driver exponential:
`1 / jyRealMeasureAccount hB S g ω = ε ω = exp(∫₀ˢ g dB − ⟪g,g⟫_ℝ/2)`. -/
private theorem one_div_jyRealMeasureAccount (hB : IsPreBrownianReal B Qn) (S : ℝ≥0)
    (g : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (S : ℝ)))) (ω : Ω) :
    1 / jyRealMeasureAccount hB S g ω
      = Real.exp (wienerIntegralLp B hB S g ω - ⟪g, g⟫_ℝ / 2) := by
  simp only [jyRealMeasureAccount, one_div, ← Real.exp_neg]
  congr 1
  ring

/-- **The identification: the index-linked bond is priced on the real curve** (Bagaria ch. 17
§17.3, Calculation 17.5; this is the `hident` hypothesis of
`MathFin.Inflation.ZCSwap.forwardIndex_eq` and `breakeven_eq`, discharged by the model's
definition of the index, not derived from dynamics). With the index the
exchange rate `jyIndexTerminal hB S g I₀ Bn Br = I₀·ε·Bⁿ/Bʳ` (`ε` the normalized index-driver
exponential) and `Qʳ = forwardMeasure Qn (jyRealMeasureAccount hB S g)` — read informally as the
numéraire measure of `I·Bʳ` (its density there is `I·Bʳ/(I₀·Bⁿ) = ε`, at `I₀ > 0`, `Bʳ > 0`;
the proof itself goes through `forwardMeasure_price`) — the discounted index-linked bond is
priced on the real discount curve:

  `𝔼^{Qn}[I / Bⁿ] = I₀ · 𝔼^{Qʳ}[1 / Bʳ]`.

`Bⁿ` is the nominal money-market terminal, `Bʳ` the real one; only the positivity of `Bⁿ` is
assumed, which the proof cancels. The statement carries no hypothesis on `Bʳ`: the identity
holds verbatim at `Bʳ = 0`, where both sides are the junk value `0`. The index is defined so that
this
holds, and the statement reduces to the change-of-measure identity
`MathFin.forwardMeasure_price` at the normalized driver, whose
normalisation `𝔼[1/(1/ε)] = 1` is `integral_jyExchangeDensity_eq_one`. -/
theorem indexLinkedBond_realCurve_price (hB : IsPreBrownianReal B Qn) (S : ℝ≥0)
    (g : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (S : ℝ)))) (I₀ : ℝ) (Bn Br : Ω → ℝ)
    (hBnpos : ∀ ω, 0 < Bn ω) :
    ∫ ω, jyIndexTerminal hB S g I₀ Bn Br ω / Bn ω ∂Qn
      = I₀ * ∫ ω, 1 / Br ω ∂(forwardMeasure Qn (jyRealMeasureAccount hB S g)) := by
  have hXmeas : Measurable fun ω ↦ (wienerIntegralLp B hB S g) ω :=
    (Lp.stronglyMeasurable (wienerIntegralLp B hB S g)).measurable
  have hAm : Measurable (jyRealMeasureAccount hB S g) :=
    Measurable.exp (measurable_const.sub hXmeas)
  have hP0 : (∫ ω, 1 / jyRealMeasureAccount hB S g ω ∂Qn) = 1 := by
    have hint : (∫ ω, 1 / jyRealMeasureAccount hB S g ω ∂Qn)
        = ∫ ω, Real.exp (wienerIntegralLp B hB S g ω - ⟪g, g⟫_ℝ / 2) ∂Qn := by
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      simp only []
      rw [one_div_jyRealMeasureAccount]
    rw [hint, integral_jyExchangeDensity_eq_one]
  have hfp := forwardMeasure_price (Q := Qn) (B := jyRealMeasureAccount hB S g)
    (fun ω ↦ 1 / Br ω) hAm (fun ω ↦ Real.exp_pos _) (by rw [hP0]; exact zero_lt_one)
  rw [hP0, one_mul] at hfp
  have hlhs : (∫ ω, jyIndexTerminal hB S g I₀ Bn Br ω / Bn ω ∂Qn)
      = I₀ * (∫ ω, Real.exp (wienerIntegralLp B hB S g ω - ⟪g, g⟫_ℝ / 2) / Br ω ∂Qn) := by
    have h1 : (∫ ω, jyIndexTerminal hB S g I₀ Bn Br ω / Bn ω ∂Qn)
        = (∫ ω, I₀ * Real.exp (wienerIntegralLp B hB S g ω - ⟪g, g⟫_ℝ / 2) / Br ω ∂Qn) := by
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      simp only [jyIndexTerminal]
      field_simp [(hBnpos ω).ne']
    have h2 : (∫ ω, I₀ * Real.exp (wienerIntegralLp B hB S g ω - ⟪g, g⟫_ℝ / 2) / Br ω ∂Qn)
        = (∫ ω, I₀ * (Real.exp (wienerIntegralLp B hB S g ω - ⟪g, g⟫_ℝ / 2) / Br ω) ∂Qn) := by
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      simp only []
      exact mul_div_assoc I₀ _ _
    rw [h1, h2, integral_const_mul]
  have hrhs : (∫ ω, 1 / Br ω ∂(forwardMeasure Qn (jyRealMeasureAccount hB S g)))
      = ∫ ω, Real.exp (wienerIntegralLp B hB S g ω - ⟪g, g⟫_ℝ / 2) / Br ω ∂Qn := by
    rw [hfp]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only []
    rw [show (1 : ℝ) / Br ω / jyRealMeasureAccount hB S g ω
        = Real.exp (wienerIntegralLp B hB S g ω - ⟪g, g⟫_ℝ / 2) / Br ω from
      by rw [← one_div_jyRealMeasureAccount]; ring]
  rw [hlhs, hrhs]

/-- **The forward index in the model** (eq. (17.6) without the identification hypothesis):
`MathFin.Inflation.ZCSwap.forwardIndex_eq` at the model index `jyIndexTerminal`, its `hident`
discharged by `indexLinkedBond_realCurve_price`. `Pn0T` is the nominal bond price
(`hP`), `Pr0T` the real bond price `𝔼^{Qʳ}[1/Bʳ]` (`hPr0T`). -/
theorem forwardIndex_eq_of_realCurve_price (hB : IsPreBrownianReal B Qn) (S : ℝ≥0)
    (g : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (S : ℝ)))) (I₀ Pn0T Pr0T : ℝ) (Bn Br : Ω → ℝ)
    (hBnpos : ∀ ω, 0 < Bn ω) (hBnmeas : Measurable Bn) (hPn0T : 0 < Pn0T)
    (hP : Pn0T = ∫ ω, 1 / Bn ω ∂Qn)
    (hPr0T : Pr0T = ∫ ω, 1 / Br ω ∂(forwardMeasure Qn (jyRealMeasureAccount hB S g))) :
    ∫ ω, jyIndexTerminal hB S g I₀ Bn Br ω ∂(forwardMeasure Qn Bn) = I₀ * Pr0T / Pn0T := by
  have hident := indexLinkedBond_realCurve_price hB S g I₀ Bn Br hBnpos
  rw [← hPr0T] at hident
  exact ZCSwap.forwardIndex_eq Bn Pn0T Pr0T I₀ (jyIndexTerminal hB S g I₀ Bn Br) hBnpos
    hBnmeas hPn0T hP hident

/-- **The breakeven inflation rate in the model** (eq. (17.7) without the identification
hypothesis): `MathFin.Inflation.ZCSwap.breakeven_eq` at the model index, its `hident`
discharged by `indexLinkedBond_realCurve_price`; only the fairness of the quoted swap
(`hfair`) remains a hypothesis. -/
theorem breakeven_eq_of_realCurve_price (hB : IsPreBrownianReal B Qn) (S : ℝ≥0)
    (g : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (S : ℝ)))) (I₀ Pn0T Pr0T b : ℝ) (T : ℕ)
    (Bn Br : Ω → ℝ) (hBnpos : ∀ ω, 0 < Bn ω) (hBnmeas : Measurable Bn) (hPn0T : 0 < Pn0T)
    (hI0 : 0 < I₀) (hP : Pn0T = ∫ ω, 1 / Bn ω ∂Qn)
    (hPr0T : Pr0T = ∫ ω, 1 / Br ω ∂(forwardMeasure Qn (jyRealMeasureAccount hB S g)))
    (hfair : ∫ ω, jyIndexTerminal hB S g I₀ Bn Br ω ∂(forwardMeasure Qn Bn)
      = I₀ * (1 + b) ^ T) :
    (1 + b) ^ T = Pr0T / Pn0T := by
  have hident := indexLinkedBond_realCurve_price hB S g I₀ Bn Br hBnpos
  rw [← hPr0T] at hident
  exact ZCSwap.breakeven_eq Bn Pn0T Pr0T I₀ b T (jyIndexTerminal hB S g I₀ Bn Br) hBnpos
    hBnmeas hPn0T hI0 hP hident hfair

end MathFin.Inflation.JarrowYildirim
