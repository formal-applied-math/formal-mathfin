/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# A call hedged by holding the stock only above the strike

A dealer has sold a call with the strike `K` on a forward price `F`. The dealer holds one unit
forward while `F > K` and nothing while `F ≤ K`, and starts with the intrinsic value `(F_0 - K)⁺`.
At each crossing of the strike the position is bought and sold at the same price `K`. So the
strategy seems to deliver the payoff `(F_T - K)⁺` for the intrinsic value, and every option with
time value would be too expensive.

Where is the error? The gain is a stochastic integral, not a finite sum of trades at the price `K`.
By Tanaka's formula it is short of the payoff by one half of the local time of `F` at the strike
(`Dupire.payoff_sub_stopLossWealth`). The shortfall is never negative and grows only while the price
is at the strike. For a price of finite variation it is zero and the strategy does hedge the call,
which is classical and not proved here; in the Black–Scholes model the mean of the shortfall is the
whole time value (`exists_mean_shortfall`), which is positive (`bsCallFormula_gt_intrinsic`).

For every continuous martingale price the mean shortfall is the time value `C (T, K) - C (0, K)` of
the call (`Dupire.integral_payoff_sub_stopLossWealth`). In the Black–Scholes model this is the
Black–Scholes price without interest less the intrinsic value. At the money it is
`K (2 Φ(σ √T / 2) - 1)`: for `K = 100`, `σ = 20 %` and one year about `7.97`.

Limits: prices are forward prices, so there is no interest; trading is continuous and free of cost;
the law is the pricing law.

## Main results

* `exists_mean_shortfall`: in the Black–Scholes model the shortfall is an increasing process which
  grows only while the price is at the strike, and its mean is the time value of the call.
* `exists_mean_shortfall_atTheMoney`: the case `F_0 = K`.

## References

* [P. Carr and R. Jarrow, *The stop-loss start-gain paradox and option valuation: a new
  decomposition into intrinsic and time value*][CarrJarrow1990]
* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  chapter 3

## Tags

stop-loss start-gain strategy, call option, time value, local time, Tanaka's formula, MSC 91G20,
MSC 60H05, MSC 60J55, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MathFinLib.Examples.StopLossStartGain

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- The forward price of the Black–Scholes model under the pricing law. -/
noncomputable def forward (F₀ σ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  F₀ * Real.exp (σ * W t ω - σ ^ 2 * t / 2)

/-- **The mean shortfall is the time value of the call.** In the Black–Scholes model the shortfall
is an increasing process which starts at `0` and is constant on each interval on which the price
avoids the strike. Under the pricing law its mean at the time `T` is the price of the call without
interest less the intrinsic value. -/
theorem exists_mean_shortfall [IsProbabilityMeasure P] [𝓕.IsComplete P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownian W 𝓕 P) (hWc : ∀ ω, Continuous (W · ω)) {F₀ K σ : ℝ} (hF : 0 < F₀)
    (hK : 0 < K) (hσ : 0 < σ) : ∃ D : ℝ≥0 → Ω → ℝ, IsIncreasingProcess 𝓕 D ∧
      (∀ᵐ ω ∂P, ∀ t, max (forward F₀ σ W t ω - K) 0
        - Dupire.stopLossWealth 𝓕 P (forward F₀ σ W) K t ω = D t ω) ∧
      (∀ ω s t, s ≤ t → (∀ u ∈ Set.Icc s t, forward F₀ σ W u ω ≠ K) → D s ω = D t ω) ∧
      ∀ T : ℝ≥0, 0 < T → ∫ ω, D T ω ∂P
        = F₀ * Phi (bsd1 F₀ K 0 σ T) - K * Phi (bsd2 F₀ K 0 σ T) - max (F₀ - K) 0 := by
  have hM : Martingale (forward F₀ σ W) 𝓕 P := (hW.waldExponential_isMartingale σ).smul F₀
  have hc (ω : Ω) : Continuous (forward F₀ σ W · ω) := by
    have := hWc ω
    unfold forward
    fun_prop
  obtain ⟨L, hL, hsupp⟩ := (isSemimartingale_of_isLocalMartingale
    (.of_prop ⟨hM, fun ω ↦ (hc ω).isCadlag⟩) hM.stronglyAdapted
      fun ω ↦ (hc ω).isCadlag).exists_isLocalTime hc
  have hLK := hL.increasing K
  refine ⟨fun t ω ↦ L K t ω / 2,
    { adapted := fun t ↦ by
        simpa only [div_eq_mul_inv] using (hLK.adapted t).mul_const (2⁻¹ : ℝ)
      continuous := fun ω ↦ (hLK.continuous ω).div_const 2
      zero := fun ω ↦ by rw [hLK.zero, zero_div]
      mono := fun ω s t hst ↦ div_le_div_of_nonneg_right (hLK.mono ω hst) zero_le_two },
    Dupire.payoff_sub_stopLossWealth hL K,
    fun ω s t hst hne ↦ congrArg (· / 2) (hsupp K ω s t hst hne), fun T hT ↦ ?_⟩
  have h0 : ∀ᵐ ω ∂P, max (forward F₀ σ W 0 ω - K) 0 = max (F₀ - K) 0 := by
    filter_upwards [hW.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hω
    simp [forward, hω]
  have h1 := bs_call_formula_via_brownian P W hW.toIsPreBrownianReal hF hK hσ (r := 0)
    (T := T) (NNReal.coe_pos.2 hT)
  have e (ω : Ω) : bsTerminal F₀ 0 σ T (W (T : ℝ).toNNReal ω / Real.sqrt T)
      = forward F₀ σ W T ω := by
    have : Real.sqrt T ≠ 0 := (Real.sqrt_pos.2 (NNReal.coe_pos.2 hT)).ne'
    rw [Real.toNNReal_coe, bsTerminal, forward]
    congr 2
    field_simp
    ring
  simp only [e, neg_zero, zero_mul, Real.exp_zero, one_mul, mul_one] at h1
  rw [integral_div, ← Dupire.callSurface_sub_eq_integral_localTime hL hM hc, Dupire.callSurface,
    Dupire.callSurface, Real.toNNReal_coe, Real.toNNReal_zero, integral_congr_ae h0, h1,
    integral_const, probReal_univ, one_smul]

/-- **At the money** the mean shortfall is `K (2 Φ(σ √T / 2) - 1)`. -/
theorem exists_mean_shortfall_atTheMoney [IsProbabilityMeasure P] [𝓕.IsComplete P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownian W 𝓕 P) (hWc : ∀ ω, Continuous (W · ω))
    {K σ : ℝ} (hK : 0 < K) (hσ : 0 < σ) : ∃ D : ℝ≥0 → Ω → ℝ, IsIncreasingProcess 𝓕 D ∧
      (∀ᵐ ω ∂P, ∀ t, max (forward K σ W t ω - K) 0
        - Dupire.stopLossWealth 𝓕 P (forward K σ W) K t ω = D t ω) ∧
      ∀ T : ℝ≥0, 0 < T → ∫ ω, D T ω ∂P = K * (2 * Phi (σ * Real.sqrt T / 2) - 1) := by
  obtain ⟨D, h1, h2, -, h3⟩ := exists_mean_shortfall hW hWc hK hK hσ
  refine ⟨D, h1, h2, fun T hT ↦ ?_⟩
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.2 (NNReal.coe_pos.2 hT)
  have hd1 : bsd1 K K 0 σ T = σ * Real.sqrt T / 2 := by
    have h4 := Real.mul_self_sqrt T.coe_nonneg
    rw [bsd1, div_self hK.ne', Real.log_one, div_eq_iff (by positivity)]
    linear_combination (-(σ ^ 2) / 2) * h4
  have hd2 : bsd2 K K 0 σ T = -(σ * Real.sqrt T / 2) := by
    rw [bsd2, hd1]
    ring
  rw [h3 T hT, hd1, hd2, Phi_neg, sub_self, max_self]
  ring

end MathFinLib.Examples.StopLossStartGain
