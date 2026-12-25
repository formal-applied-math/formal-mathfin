/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# The drift of a stock with jumps and a random volatility

A model builder writes the log-price of a stock as
`X_t = x + ∫₀ᵗ b ds + ∫₀ᵗ σ dW + ∑_{i < N_t} J_i`.
The volatility `σ` may be random in any predictable, locally bounded way: Heston's square root, a
rough volatility, a volatility which reacts to past jumps. The jumps come at the rate `Λ` with sizes
of law `ν`, as in the model of Bates (1996). Does the drift which works for a constant volatility
still work?

It does. With `b = r - ½ σ² - Λ (∫ e^y ν(dy) - 1)` the discounted price `e^{X_t - r t}` is a local
martingale after its value at `0` is subtracted, whatever the model of the volatility
(`isLocalMartingale_discountedPrice`). This is the compensated Itô–Lévy formula for the exponential:
its generator is `e^x (b - r + ½ σ² + Λ ∫ (e^y - 1) ν(dy))`, which vanishes. Being positive, the
discounted price is a supermartingale, so `E e^{X_t - r t} ≤ e^x` at every date
(`integral_discountedPrice_le`): in no such model does the mean discounted price exceed the price
today, and the mean discounted payoff of a call with a discounted strike `k ≥ 0` is at most the
price of the stock today (`integral_discountedCall_le`). For every such volatility the price process
exists (`exists_discountedLogPrice`).

Limits. That no other drift does the same is not proved here; the library has it for constant
coefficients (`JumpDiffusionDrivers.martingale_jumpDiffusionPrice_iff`). Equality
`E e^{X_t - r t} = e^x` is not claimed: in diffusion models it is known to fail for some
volatilities, which is not proved here. The jump sizes need `∫ e^y ν(dy) < ∞`. The filtration may be
larger than the one which `W`, `N` and `J` generate, so the volatility may have a noise of its own,
but after each date `s` the drivers must be independent of what is known at `s`: the volatility must
not anticipate them.

## Main results

* `exists_discountedLogPrice`: the discounted log-price exists for every volatility.
* `isLocalMartingale_discountedPrice`: the discounted price minus its initial value is a local
  martingale.
* `integral_discountedPrice_le`: its mean is at most the price today.
* `integral_discountedCall_le`: the mean discounted payoff of a call is at most the price of the
  stock today.

## References

* [Bates, *Jumps and Stochastic Volatility: Exchange Rate Processes Implicit in Deutsche Mark
  Options*][Bates1996]
* [R. Cont and P. Tankov, *Financial Modelling with Jump Processes*][ContTankov2004]

## Tags

Bates model, stochastic volatility, jump-diffusion, risk-neutral drift, local martingale,
MSC 91G20, MSC 60H05, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open MathFinLib.FilteredIto.CommonIto MathFinLib.ItoIntegralL2
open scoped NNReal ENNReal

namespace MathFinLib.Examples.StochasticVolatilityJumpDrift

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → ℕ} {J : ℕ → Ω → ℝ} {Λ : ℝ≥0} {ν : Measure ℝ}

/-- The drift of the discounted log-price: `-½ σ² - Λ (∫ e^y ν(dy) - 1)`. -/
noncomputable def discountedDrift (Λ : ℝ≥0) (ν : Measure ℝ) (σ : ℝ≥0 × Ω → ℝ) (z : ℝ≥0 × Ω) : ℝ :=
  -(1 / 2 * σ z ^ 2) - Λ * (∫ y, Real.exp y ∂ν - 1)

variable [IsProbabilityMeasure ν] [𝓕.IsComplete P]

omit [IsProbabilityMeasure ν] [𝓕.IsComplete P] in
private theorem discountedDrift_props {σ : ℝ≥0 × Ω → ℝ} (hσ : StronglyMeasurable[𝓕.predictable] σ)
    (hσb : IsLocallyBounded 𝓕 P σ) : StronglyMeasurable[𝓕.predictable] (discountedDrift Λ ν σ) ∧
      IsLocallyBounded 𝓕 P (discountedDrift Λ ν σ) := by
  refine ⟨((hσ.pow 2).const_mul (1 / 2)).neg.sub stronglyMeasurable_const,
    (((hσb.mul hσb).const_mul (-(1 / 2))).add (isLocallyBounded_of_bounded
      (H := fun _ ↦ -(Λ * (∫ y, Real.exp y ∂ν - 1))) fun _ ↦ le_rfl)).of_abs_le fun z ↦ le_of_eq ?_⟩
  congr 1
  simp only [discountedDrift, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  ring

/-- **The model exists** for every predictable locally bounded volatility and every discounted
log-price `y` today: there is an adapted process `Y` with càdlàg paths, the drift
`discountedDrift Λ ν σ`, the volatility `σ` and the jumps of the drivers. -/
theorem exists_discountedLogPrice (h : JumpDiffusionDrivers P 𝓕 W N J Λ ν) {σ : ℝ≥0 × Ω → ℝ}
    (hσ : StronglyMeasurable[𝓕.predictable] σ) (hσb : IsLocallyBounded 𝓕 P σ) (y : ℝ) :
    ∃ Y : ℝ≥0 → Ω → ℝ, StronglyAdapted 𝓕 Y ∧ (∀ ω, IsCadlag (Y · ω)) ∧ (∀ᵐ ω ∂P, Y 0 ω = y) ∧
      ∀ᵐ ω ∂P, ∀ t, Y t ω = Y 0 ω + ∫ s in Ioc 0 t, discountedDrift Λ ν σ (s, ω) ∂timeMeasure
        + stochInt 𝓕 P W σ t ω + compoundSum (N t) J ω := by
  obtain ⟨hb, hbb⟩ := discountedDrift_props (Λ := Λ) (ν := ν) hσ hσb
  obtain ⟨Y, hY, h0, hYe⟩ := h.exists_isItoLevyProcess hb hbb hσ hσb (X₀ := fun _ ↦ y)
    stronglyMeasurable_const
  refine ⟨Y, hY.adapted, hY.cadlag, h0, ?_⟩
  filter_upwards [hYe, h0] with ω h1 h2 t
  rw [h1 t, h2]

/-- **The discounted price is a local martingale** for every predictable locally bounded volatility.
Here `Y` is the discounted log-price `X_t - r t`, with the drift `discountedDrift Λ ν σ`. The
process `e^{Y_t} - e^{Y_0}` is a local martingale. -/
theorem isLocalMartingale_discountedPrice (h : JumpDiffusionDrivers P 𝓕 W N J Λ ν)
    (hν : Integrable Real.exp ν) {σ : ℝ≥0 × Ω → ℝ} (hσ : StronglyMeasurable[𝓕.predictable] σ)
    (hσb : IsLocallyBounded 𝓕 P σ) {Y : ℝ≥0 → Ω → ℝ} (hY : StronglyAdapted 𝓕 Y)
    (hYc : ∀ ω, IsCadlag (Y · ω))
    (hYe : ∀ᵐ ω ∂P, ∀ t, Y t ω = Y 0 ω + ∫ s in Ioc 0 t, discountedDrift Λ ν σ (s, ω) ∂timeMeasure
      + stochInt 𝓕 P W σ t ω + compoundSum (N t) J ω) :
    IsLocalMartingale (fun t ω ↦ Real.exp (Y t ω) - Real.exp (Y 0 ω)) 𝓕 P := by
  have := h.isProbabilityMeasure
  obtain ⟨hb, hbb⟩ := discountedDrift_props (Λ := Λ) (ν := ν) hσ hσb
  have hgen (x : ℝ) : ∫ y, (Real.exp (x + y) - Real.exp x) ∂ν
      = Real.exp x * (∫ y, Real.exp y ∂ν - 1) := by
    simp only [Real.exp_add]
    rw [integral_sub (hν.const_mul _) (integrable_const _), integral_const_mul]
    simp
    ring
  obtain ⟨M, hM, hMa, -, hMe⟩ := h.exists_isLocalMartingale_generator hb hbb hσ hσb hY hYc hYe
    Real.contDiff_exp fun K ↦ by
      have h1 : Integrable (fun y ↦ Real.exp K * (Real.exp y - 1)) ν :=
        (hν.sub (integrable_const 1)).const_mul _
      refine ⟨(∫⁻ y, ‖Real.exp K * (Real.exp y - 1)‖ₑ ∂ν).toNNReal, fun x hx ↦ ?_⟩
      rw [ENNReal.coe_toNNReal h1.2.ne]
      refine lintegral_mono fun y ↦ ?_
      rw [Real.exp_add, ← mul_sub_one, ← ofReal_norm, ← ofReal_norm, norm_mul, norm_mul,
        Real.norm_of_nonneg (Real.exp_pos x).le, Real.norm_of_nonneg (Real.exp_pos K).le]
      exact ENNReal.ofReal_le_ofReal (by gcongr; exact (le_abs_self x).trans hx)
  have hMD : ∀ᵐ ω ∂P, ∀ t, M t ω = Real.exp (Y t ω) - Real.exp (Y 0 ω) := by
    refine hMe.mono fun ω h1 t ↦ ?_
    rw [← h1 t, integral_eq_zero_of_ae, sub_zero]
    refine ae_of_all _ fun s ↦ ?_
    simp only [Real.deriv_exp, hgen, discountedDrift, Pi.zero_apply]
    ring
  refine isLocalMartingale_congr_ae hM (fun t ↦ ?_) (fun ω ↦ ?_) hMD
  · exact (Real.continuous_exp.comp_stronglyMeasurable (hY t)).sub
      (Real.continuous_exp.comp_stronglyMeasurable ((hY 0).mono (𝓕.mono zero_le)))
  · exact (hYc ω).continuous_comp (g := fun x ↦ Real.exp x - Real.exp (Y 0 ω)) (by fun_prop)

/-- **The mean discounted price does not exceed the price today**: `E e^{Y_t} ≤ e^y` if the
discounted log-price starts at the constant `y`. -/
theorem integral_discountedPrice_le (h : JumpDiffusionDrivers P 𝓕 W N J Λ ν)
    (hν : Integrable Real.exp ν) {σ : ℝ≥0 × Ω → ℝ} (hσ : StronglyMeasurable[𝓕.predictable] σ)
    (hσb : IsLocallyBounded 𝓕 P σ) {Y : ℝ≥0 → Ω → ℝ} (hY : StronglyAdapted 𝓕 Y)
    (hYc : ∀ ω, IsCadlag (Y · ω)) {y : ℝ} (hY0 : ∀ᵐ ω ∂P, Y 0 ω = y)
    (hYe : ∀ᵐ ω ∂P, ∀ t, Y t ω = Y 0 ω + ∫ s in Ioc 0 t, discountedDrift Λ ν σ (s, ω) ∂timeMeasure
      + stochInt 𝓕 P W σ t ω + compoundSum (N t) J ω) (t : ℝ≥0) :
    Integrable (fun ω ↦ Real.exp (Y t ω)) P ∧ ∫ ω, Real.exp (Y t ω) ∂P ≤ Real.exp y := by
  have := h.isProbabilityMeasure
  have hM := isLocalMartingale_discountedPrice h hν hσ hσb hY hYc hYe
  set M : ℝ≥0 → Ω → ℝ := fun t ω ↦ Real.exp (Y t ω) - Real.exp (Y 0 ω) with hMdef
  have hMa : StronglyAdapted 𝓕 M := fun t ↦
    (Real.continuous_exp.comp_stronglyMeasurable (hY t)).sub
      (Real.continuous_exp.comp_stronglyMeasurable ((hY 0).mono (𝓕.mono zero_le)))
  have h1 : ∀ᵐ ω ∂P, ∀ t, Real.exp (Y t ω) = M t ω + Real.exp y := by
    filter_upwards [hY0] with ω h2 t
    simp only [hMdef, h2, sub_add_cancel]
  have h0 (ω : Ω) : M 0 ω = 0 := sub_self _
  have hs := supermartingale_of_isLocalMartingale_of_le hM hMa (ae_of_all _ h0) (b := -Real.exp y)
    (h1.mono fun ω h2 t ↦ by have := (Real.exp_pos (Y t ω)).le; rw [h2 t] at this; linarith)
  have h2 : (fun ω ↦ Real.exp (Y t ω)) =ᵐ[P] fun ω ↦ M t ω + Real.exp y := h1.mono fun ω h ↦ h t
  refine ⟨((hs.integrable t).add (integrable_const _)).congr h2.symm, ?_⟩
  have h3 := hs.setIntegral_le (zero_le : 0 ≤ t) MeasurableSet.univ
  have h4 : ∫ ω, M 0 ω ∂P = 0 := integral_eq_zero_of_ae (ae_of_all _ h0)
  simp only [setIntegral_univ, h4] at h3
  rw [integral_congr_ae h2, integral_add (hs.integrable t) (integrable_const _)]
  simpa using h3

/-- **The mean discounted payoff of a call is at most the price of the stock today**: with the drift
above, `E (e^{Y_t} - k)⁺ ≤ e^y` for a discounted strike `k ≥ 0`, whatever the volatility does. -/
theorem integral_discountedCall_le (h : JumpDiffusionDrivers P 𝓕 W N J Λ ν)
    (hν : Integrable Real.exp ν) {σ : ℝ≥0 × Ω → ℝ} (hσ : StronglyMeasurable[𝓕.predictable] σ)
    (hσb : IsLocallyBounded 𝓕 P σ) {Y : ℝ≥0 → Ω → ℝ} (hY : StronglyAdapted 𝓕 Y)
    (hYc : ∀ ω, IsCadlag (Y · ω)) {y : ℝ} (hY0 : ∀ᵐ ω ∂P, Y 0 ω = y)
    (hYe : ∀ᵐ ω ∂P, ∀ t, Y t ω = Y 0 ω + ∫ s in Ioc 0 t, discountedDrift Λ ν σ (s, ω) ∂timeMeasure
      + stochInt 𝓕 P W σ t ω + compoundSum (N t) J ω) {k : ℝ} (hk : 0 ≤ k) (t : ℝ≥0) :
    ∫ ω, max (Real.exp (Y t ω) - k) 0 ∂P ≤ Real.exp y := by
  obtain ⟨h1, h2⟩ := integral_discountedPrice_le h hν hσ hσb hY hYc hY0 hYe t
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω ↦ le_max_right _ _) h1
    (ae_of_all _ fun ω ↦ ?_)).trans h2
  exact max_le (sub_le_self _ hk) (Real.exp_pos _).le

end MathFinLib.Examples.StochasticVolatilityJumpDrift
