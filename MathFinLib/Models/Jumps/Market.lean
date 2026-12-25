/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Models.Jumps.JumpDiffusionIncompleteness
public import MathFinLib.Pricing.OneDateMarket
public import MathFinLib.Pricing.UpperPrice

/-!
# The jump-diffusion market at one date

The jump-diffusion model of the log return over one date `τ` as a `Market`
(`JumpDiffusion.market`): the sample space is the line of log returns `y` with the physical law
`jumpDiffusionIncrementLaw b σ Λ ν τ` as reference measure, the asset is quoted at `S e^{rt}`
before `τ` and is `S e^y` at `τ`, and the numéraire is the money market `e^{rt}`. It is the
one-date market (`Market.oneDate`) of the terminal value `S e^y`: nothing is said of the process
between `0` and `τ`.

The Esscher law, the physical law tilted by `e^{θy}` at an Esscher parameter `θ`, is a pricing
measure of this market (`JumpDiffusion.isPricingMeasure_esscher`): it is equivalent to the
physical law and compensated, `∫ eʸ = e^{rτ}`. So is the Merton measure, which keeps `σ`, `Λ`
and `ν` and moves the drift to the compensated drift (`JumpDiffusion.isPricingMeasure_merton`).
Under the Esscher pricing measure the European call is worth the Poisson mixture of
Black–Scholes prices (`JumpDiffusion.price_europeanCall_esscher`), Merton's formula for the
tilted jump characteristics.

**The market has more than one pricing measure** at one date: for `σ ≠ 0`, nontrivial jumps and
a physical drift that is not already compensated, the two pricing measures give the call different
prices at some strike, so `Market.price` is not unique
(`JumpDiffusion.exists_isPricingMeasure_price_call_ne`,
`JumpDiffusion.not_subsingleton_isPricingMeasure`). This is the pricing-measure form of
`exists_call_esscher_ne_merton`, which is about the two laws. That some claim cannot be
replicated is not proved here.

The scope is one date. The Esscher and Merton laws of the log return are pricing measures of the
market that only reads the asset at `τ`. The Esscher law is the time-`τ` marginal of a pricing
measure of the process (`JumpDiffusionProcess.isPricingMeasure_tilted_iff`,
`JumpDiffusionProcess.map_increment_tilted`). For the Merton law this is not proved. For a complete
filtration of the drivers, `σ ≠ 0`, `S₀ ≠ 0` and `∫ eˣ dν < ∞` equivalent martingale measures of the
process exist (`JumpDiffusionDrivers.exists_isPricingMeasure`).

## Main definitions

* `JumpDiffusion.market`: the one-date market of the jump-diffusion log return.

## Main results

* `JumpDiffusion.isPricingMeasure_esscher`: the Esscher law is a pricing measure.
* `JumpDiffusion.isPricingMeasure_merton`: the Merton measure's law is a pricing measure.
* `jumpDiffusionCallPrice` and `jumpDiffusionPutPrice` use this market with its reference law.
* `JumpDiffusion.price_europeanCall_esscher`: under the Esscher pricing measure the call is worth
  the Poisson mixture of Black–Scholes prices.
* `JumpDiffusion.price_europeanCall_merton`: the Merton measure prices the call at Merton's
  formula for the jump law.
* `JumpDiffusionHyp.integral_call_eq_price_market`: the expected discounted payoff of the mixing
  formula, in any realisation of the one-date model, is that market price.
* `JumpDiffusion.exists_isPricingMeasure_price_call_ne`: two pricing measures price some call
  differently.
* `JumpDiffusion.not_subsingleton_isPricingMeasure`: the market has more than one pricing
  measure.

## References

* [Cont and Tankov, *Financial Modelling with Jump Processes*][ContTankov2004]
* [Gerber and Shiu, *Option pricing by Esscher transforms*][GerberShiu1994]
* [R. C. Merton, *Option pricing when underlying stock returns are discontinuous*][Merton1976]

## Tags

jump-diffusion market, Esscher pricing measure, non-unique pricing measure,
Merton formula, MSC 91G20, MSC 60G51, JEL G13
-/

@[expose] public section

namespace MathFinLib.JumpDiffusion

open MeasureTheory ProbabilityTheory Real MathFinLib.Contracts
open scoped NNReal ENNReal

variable {b σ r : ℝ} {Λ : ℝ≥0} {ν : Measure ℝ} [IsProbabilityMeasure ν] {S : ℝ} {τ : ℝ≥0}

omit [IsProbabilityMeasure ν] in
/-- **A compensated equivalent law is a pricing measure.** A probability measure `Q` on the line of
log returns, equivalent to the physical law, with `∫ eʸ dQ = e^{rτ}`, prices the market. -/
theorem isPricingMeasure_market {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hQP : Q ≪ jumpDiffusionIncrementLaw b σ Λ ν τ)
    (hPQ : jumpDiffusionIncrementLaw b σ Λ ν τ ≪ Q) (hint : Integrable rexp Q)
    (hmean : ∫ y, rexp y ∂Q = rexp (r * τ)) :
    (market b σ Λ ν S r τ).IsPricingMeasure τ Q :=
  Market.isPricingMeasure_oneDate hQP hPQ (hint.const_mul S)
    (by simp only [integral_const_mul, hmean])

/-- At the compensated drift the reference law prices the one-date market. This applies
also at zero volatility or zero maturity. -/
theorem isPricingMeasure_market_self_of_compensated (hν : Integrable rexp ν)
    (hb : b = r - σ ^ 2 / 2 - Λ * (∫ x, rexp x ∂ν - 1)) :
    (market b σ Λ ν S r τ).IsPricingMeasure τ (jumpDiffusionIncrementLaw b σ Λ ν τ) :=
  isPricingMeasure_market .rfl .rfl (integrable_exp_jumpDiffusionIncrementLaw b σ Λ hν τ)
    (integral_exp_jumpDiffusionIncrementLaw_of_compensated hν hb τ)

/-- **The Esscher law is a pricing measure of the jump-diffusion market.** When the
moment-generating function of the jump law is finite at the Esscher parameter `θ` and at `1 + θ`,
and `κ(1 + θ) − κ(θ) = r`, the physical log-return law tilted by `e^{θy}` is equivalent to it
(Mathlib's `tilted_absolutelyContinuous` and `absolutelyContinuous_tilted`) and compensated: the
tilted law is the log-return law of the tilted characteristics (`jumpDiffusionIncrementLaw_tilted`),
whose forward is `e^{rτ}` at the Esscher condition (`compensated_tilted_iff`). -/
theorem isPricingMeasure_esscher {θ : ℝ} (hθν : Integrable (fun x ↦ rexp (θ * x)) ν)
    (h1θ : Integrable (fun x ↦ rexp ((1 + θ) * x)) ν)
    (hθ : jumpDiffusionExponent b σ Λ ν (1 + θ) - jumpDiffusionExponent b σ Λ ν θ = r) :
    (market b σ Λ ν S r τ).IsPricingMeasure τ
      ((jumpDiffusionIncrementLaw b σ Λ ν τ).tilted (θ * ·)) := by
  have : IsProbabilityMeasure (ν.tilted (θ * ·)) := isProbabilityMeasure_tilted hθν
  have hE1 : Integrable rexp (ν.tilted (θ * ·)) := by
    simpa only [one_mul] using integrable_exp_mul_tilted_const_mul hθν h1θ
  have hθL := integrable_exp_mul_jumpDiffusionIncrementLaw b σ Λ hθν τ
  have : IsProbabilityMeasure ((jumpDiffusionIncrementLaw b σ Λ ν τ).tilted (θ * ·)) :=
    isProbabilityMeasure_tilted hθL
  refine isPricingMeasure_market (tilted_absolutelyContinuous _ _)
    (absolutelyContinuous_tilted hθL) ?_ ?_
  · rw [jumpDiffusionIncrementLaw_tilted b σ Λ hθν τ]
    exact integrable_exp_jumpDiffusionIncrementLaw _ _ _ hE1 τ
  · rw [jumpDiffusionIncrementLaw_tilted b σ Λ hθν τ,
      integral_exp_jumpDiffusionIncrementLaw _ _ _ hE1]
    congr 1
    linear_combination (τ : ℝ) * (compensated_tilted_iff b σ r Λ hθν).2 hθ

/-- **The Merton measure's law is a pricing measure of the jump-diffusion market.** For `σ ≠ 0` and
`τ > 0`, the log-return law with the compensated drift `c = r − σ²/2 − Λ(∫ eˣ dν − 1)` is
equivalent to the physical law (`jumpDiffusionIncrementLaw_absolutelyContinuous`, static Girsanov
on the Gaussian factor) and has forward `e^{rτ}`
(`integral_exp_jumpDiffusionIncrementLaw_of_compensated`). -/
theorem isPricingMeasure_merton {c : ℝ} (hσ : σ ≠ 0) (h1 : Integrable rexp ν)
    (hc : c = r - σ ^ 2 / 2 - Λ * (∫ x, rexp x ∂ν - 1)) (hτ : 0 < τ) :
    (market b σ Λ ν S r τ).IsPricingMeasure τ (jumpDiffusionIncrementLaw c σ Λ ν τ) :=
  isPricingMeasure_market (jumpDiffusionIncrementLaw_absolutelyContinuous b c hσ Λ ν hτ)
    (jumpDiffusionIncrementLaw_absolutelyContinuous c b hσ Λ ν hτ)
    (integrable_exp_jumpDiffusionIncrementLaw c σ Λ h1 τ)
    (integral_exp_jumpDiffusionIncrementLaw_of_compensated h1 hc τ)

omit [IsProbabilityMeasure ν] in
/-- The price of the European call in the jump-diffusion market under a measure `Q`:
`𝔼_Q[e^{−rτ} (S e^y − K)⁺]`. -/
theorem price_europeanCall_market (Q : Measure ℝ) (K : ℝ) :
    (market b σ Λ ν S r τ).price Q (europeanCall K τ)
      = ∫ y, rexp (-r * τ) * max (S * rexp y - K) 0 ∂Q :=
  Market.price_europeanCall_oneDate Q K

omit [IsProbabilityMeasure ν] in
/-- At positive maturity, every pricing measure puts the European call between zero and spot
when spot and strike are nonnegative. -/
theorem price_europeanCall_mem_Icc {Q : Measure ℝ} {K : ℝ}
    (hQ : (market b σ Λ ν S r τ).IsPricingMeasure τ Q) (hτ : 0 < τ)
    (hS : 0 ≤ S) (hK : 0 ≤ K) :
    (market b σ Λ ν S r τ).price Q (europeanCall K τ) ∈ Set.Icc 0 S := by
  have := hQ.isProb
  obtain ⟨hX, hmean⟩ := Market.integral_eq_of_isPricingMeasure_oneDate hτ hQ
  have hpay : Integrable (fun y ↦ max (S * rexp y - K) 0) Q :=
    (hX.sub (integrable_const K)).pos_part
  rw [price_europeanCall_market]
  refine ⟨integral_nonneg (fun _ ↦ mul_nonneg (Real.exp_pos _).le (le_max_right _ _)), ?_⟩
  rw [integral_const_mul]
  calc
    _ ≤ rexp (-r * τ) * ∫ y, S * rexp y ∂Q :=
      mul_le_mul_of_nonneg_left
        (integral_mono hpay hX fun y ↦ max_le (sub_le_self _ hK)
          (mul_nonneg hS (Real.exp_pos y).le)) (Real.exp_pos _).le
    _ = S := by
      rw [hmean, mul_left_comm, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]

/-- The Esscher call price lies in the interval of lower and upper prices. The range is
nonempty by Esscher calibration and is bounded between zero and spot. -/
theorem esscher_call_price_bounds {θ K : ℝ} (hθν : Integrable (fun x ↦ rexp (θ * x)) ν)
    (h1θ : Integrable (fun x ↦ rexp ((1 + θ) * x)) ν)
    (hθ : jumpDiffusionExponent b σ Λ ν (1 + θ) - jumpDiffusionExponent b σ Λ ν θ = r)
    (hτ : 0 < τ) (hS : 0 ≤ S) (hK : 0 ≤ K) :
    let M := market b σ Λ ν S r τ
    let Q := (jumpDiffusionIncrementLaw b σ Λ ν τ).tilted (θ * ·)
    M.price Q (europeanCall K τ) ∈
      Set.Icc (M.lowerPrice τ (europeanCall K τ)) (M.superPrice τ (europeanCall K τ)) := by
  intro M Q
  have hQ : Q ∈ M.pricingMeasures τ ∩ Set.univ :=
    ⟨isPricingMeasure_esscher hθν h1θ hθ, Set.mem_univ _⟩
  have hsub : M.priceRange τ (europeanCall K τ) ⊆ Set.Icc 0 S := by
    rintro _ ⟨Q', hQ', rfl⟩
    exact price_europeanCall_mem_Icc hQ'.1 hτ hS hK
  exact ⟨Market.lowerPrice_le_price hQ (bddBelow_Icc.mono hsub),
    Market.price_le_superPrice hQ (bddAbove_Icc.mono hsub)⟩

omit [IsProbabilityMeasure ν] in
/-- The price of the European put in the jump-diffusion market under a measure `Q`:
`𝔼_Q[e^{−rτ} (K − S e^y)⁺]`. -/
theorem price_europeanPut_market (Q : Measure ℝ) (K : ℝ) :
    (market b σ Λ ν S r τ).price Q (europeanPut K τ)
      = ∫ y, rexp (-r * τ) * max (K - S * rexp y) 0 ∂Q :=
  Market.price_europeanPut_oneDate Q K

/-- **Esscher pricing of the call, in the market.** Under the Esscher pricing measure
(`isPricingMeasure_esscher`) the market's price of the European call is the `Poisson(Λm(θ)τ)`
mixture of Black–Scholes values over jumps of law `ν.tilted (θ * ·)`
(`integral_call_tilted_eq_merton`). -/
theorem price_europeanCall_esscher {K : ℝ} (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ) {θ : ℝ}
    (hθν : Integrable (fun x ↦ rexp (θ * x)) ν) (h1θ : Integrable (fun x ↦ rexp ((1 + θ) * x)) ν)
    (hθ : jumpDiffusionExponent b σ Λ ν (1 + θ) - jumpDiffusionExponent b σ Λ ν θ = r)
    (hτ : 0 < τ) :
    (market b σ Λ ν S r τ).price ((jumpDiffusionIncrementLaw b σ Λ ν τ).tilted (θ * ·))
        (europeanCall K τ)
      = ∫ n, ∫ j, bsCallFormula K r σ (S * rexp (-((Λ * jumpMoment ν θ : ℝ≥0) * τ
          * (∫ x, rexp x ∂(ν.tilted (θ * ·)) - 1)) + ∑ i ∈ Finset.range n, j i)) τ
          ∂(Measure.infinitePi fun _ : ℕ ↦ ν.tilted (θ * ·))
          ∂(poissonMeasure (Λ * jumpMoment ν θ * τ)) := by
  rw [price_europeanCall_market]
  exact integral_call_tilted_eq_merton hS hK hσ hθν h1θ hθ hτ

/-- **Merton's formula is a price in the market.** In the one-date jump-diffusion market with any
physical drift `b`, the Merton measure (the log-return law with the compensated drift
`c = r − σ²/2 − Λ(𝔼[e^J] − 1)`, a pricing measure by `isPricingMeasure_merton`)
gives the European call Merton's mixture for the jump law `ν`. The Esscher measure of the same
market gives the mixture for the tilted characteristics
(`price_europeanCall_esscher`). -/
theorem price_europeanCall_merton {S K r b c σ : ℝ} (hS : 0 < S) (hK : 0 < K)
    (hσ : 0 < σ) {Λ : ℝ≥0} {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : Integrable rexp ν)
    (hc : c = r - σ ^ 2 / 2 - Λ * (∫ x, rexp x ∂ν - 1)) {τ : ℝ≥0} (hτ : 0 < τ) :
    (market b σ Λ ν S r τ).price (jumpDiffusionIncrementLaw c σ Λ ν τ)
        (europeanCall K τ)
      = ∫ n, ∫ j, bsCallFormula K r σ (S * rexp (-(Λ * τ * (∫ x, rexp x ∂ν - 1))
          + ∑ i ∈ Finset.range n, j i)) τ
          ∂(Measure.infinitePi fun _ : ℕ ↦ ν) ∂(poissonMeasure (Λ * τ)) := by
  rw [price_europeanCall_market,
    ← jumpDiffusionCallPrice_eq_integral S K r c σ Λ ν τ]
  exact jumpDiffusionCallPrice_eq_merton hS hK hσ hν hc hτ

/-- **The mixing formula is the market price.** Take any realisation of the jump-diffusion at one
date (`JumpDiffusionHyp`, with expected jump count `Λτ`, jump law `ν` and the compensator
`Λτ(𝔼[e^J] − 1)`). The expected discounted call payoff in it is the price of the call in the
jump-diffusion market under the Merton measure, for any physical drift `b`. -/
theorem _root_.MathFinLib.JumpDiffusionHyp.integral_call_eq_price_market {Ω : Type*}
    {mΩ : MeasurableSpace Ω}
    {Q : Measure Ω} {Λ τ : ℝ≥0} {Z : Ω → ℝ} {N : Ω → ℕ} {J : ℕ → Ω → ℝ}
    (h : JumpDiffusionHyp Q (Λ * τ) Z N J) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hJ : HasLaw (J 0) ν Q) (hν : Integrable rexp ν) {S K r c σ : ℝ} (b : ℝ) (hS : 0 < S)
    (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ)
    (hc : c = r - σ ^ 2 / 2 - Λ * (∫ x, rexp x ∂ν - 1)) :
    ∫ ω, rexp (-r * τ) * max (jumpDiffusionTerminal S r σ τ (Λ * τ * (∫ x, rexp x ∂ν - 1))
        (Z ω) (N ω) (fun i ↦ J i ω) - K) 0 ∂Q
      = (market b σ Λ ν S r τ).price (jumpDiffusionIncrementLaw c σ Λ ν τ)
          (europeanCall K τ) := by
  have hJexp : Integrable (fun ω ↦ rexp (J 0 ω)) Q := hJ.integrable_fun_comp hν
  have key := h.call_eq_integral_infinitePi (r := r) hJexp hS hK hσ (NNReal.coe_pos.2 hτ)
    (Λ * τ * (∫ x, rexp x ∂ν - 1))
  rw [hJ.map_eq] at key
  rw [key, price_europeanCall_merton hS hK hσ hν hc hτ]

/-- **Incompleteness of the jump-diffusion market at one date.** For `σ ≠ 0`, nontrivial jumps
(`Λ > 0` and `ν` not the point mass at `0`), an Esscher parameter `θ` with the exponential
moments of `exists_call_esscher_ne_merton`, and a physical drift `b` different from the compensated
drift `c`, at every date `τ > 0` the Esscher law and the Merton measure's law are two pricing
measures of the market, and for every spot `S > 0` some strike `K > 0` gives the European call
different prices under them. -/
theorem exists_isPricingMeasure_price_call_ne {c : ℝ} (hS : 0 < S) (hσ : σ ≠ 0) (hΛ : 0 < Λ)
    (hν0 : ν ≠ Measure.dirac 0)
    (h1 : Integrable rexp ν) {θ : ℝ} (hθν : Integrable (fun x ↦ rexp (θ * x)) ν)
    (h1θ : Integrable (fun x ↦ rexp ((1 + θ) * x)) ν)
    (hθ : jumpDiffusionExponent b σ Λ ν (1 + θ) - jumpDiffusionExponent b σ Λ ν θ = r)
    (hc : c = r - σ ^ 2 / 2 - Λ * (∫ x, rexp x ∂ν - 1)) (hb : b ≠ c) (hτ : 0 < τ) :
    ∃ K, 0 < K ∧ ∃ Q Q', (market b σ Λ ν S r τ).IsPricingMeasure τ Q ∧
      (market b σ Λ ν S r τ).IsPricingMeasure τ Q' ∧
      (market b σ Λ ν S r τ).price Q (europeanCall K τ)
        ≠ (market b σ Λ ν S r τ).price Q' (europeanCall K τ) := by
  obtain ⟨-, -, K, hK, hne⟩ :=
    exists_call_esscher_ne_merton hS hσ hΛ hν0 h1 hθν h1θ hθ hc hb hτ
  refine ⟨K, hK, _, _, isPricingMeasure_esscher hθν h1θ hθ,
    isPricingMeasure_merton hσ h1 hc hτ, ?_⟩
  rw [price_europeanCall_market, price_europeanCall_market]
  simpa only [jumpDiffusionCallPrice_eq_integral] using hne

/-- **The jump-diffusion market has more than one pricing measure** (same hypotheses as
`exists_isPricingMeasure_price_call_ne`): the set of its pricing measures at the date `τ` is not a
subsingleton, since two of them price a call differently. -/
theorem not_subsingleton_isPricingMeasure {c : ℝ} (hS : 0 < S) (hσ : σ ≠ 0) (hΛ : 0 < Λ)
    (hν0 : ν ≠ Measure.dirac 0)
    (h1 : Integrable rexp ν) {θ : ℝ} (hθν : Integrable (fun x ↦ rexp (θ * x)) ν)
    (h1θ : Integrable (fun x ↦ rexp ((1 + θ) * x)) ν)
    (hθ : jumpDiffusionExponent b σ Λ ν (1 + θ) - jumpDiffusionExponent b σ Λ ν θ = r)
    (hc : c = r - σ ^ 2 / 2 - Λ * (∫ x, rexp x ∂ν - 1)) (hb : b ≠ c) (hτ : 0 < τ) :
    ¬ {Q | (market b σ Λ ν S r τ).IsPricingMeasure τ Q}.Subsingleton := by
  obtain ⟨K, -, Q, Q', hQ, hQ', hne⟩ :=
    exists_isPricingMeasure_price_call_ne hS hσ hΛ hν0 h1 hθν h1θ hθ hc hb hτ
  have hQ₁ : Q ∈ {Q | (market b σ Λ ν S r τ).IsPricingMeasure τ Q} := hQ
  have hQ₂ : Q' ∈ {Q | (market b σ Λ ν S r τ).IsPricingMeasure τ Q} := hQ'
  exact fun h ↦ hne (by rw [h hQ₁ hQ₂])

end MathFinLib.JumpDiffusion
