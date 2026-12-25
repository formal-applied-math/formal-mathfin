/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# Which model prices options on a price that moves by ticks?

The price of a stock grows at the interest rate `r` and otherwise moves only by ticks, which come at
random times at the rate `Λ`: each one moves the log price up by `a` with probability `p`, down by
`a` otherwise. Options on this stock have no single price: the stock fixes the odds of an up tick
against a down tick, but not how often the ticks come (not proved here). The Esscher measure is one
choice of the rate. Which model does it give, and what is left of the trend `p`?

* **There is exactly one Esscher parameter**, `θ = (log ((1 - p) / p) - a) / (2 a)`
  (`isPricingMeasure_iff`).
* **The pricing model is again a tick model**, and its up probability is `1 / (1 + eᵃ)`, whatever
  `p` is: `hasLaw_increment` for one increment, and `JumpDiffusionProcess.map_path_tilted` in the
  library for the whole path up to `T`. This is the probability for which one tick is a fair game for the
  price (`fair_tick`), as in the binomial model.
* **The trend changes the number of ticks.** Under the pricing measure they come at the rate
  `2 √(p (1 - p)) cosh (a / 2) Λ`. The factor is at most `cosh (a / 2)`, and equal to it only
  for `p = 1/2` (`tickRate_le`, `tickRate_eq_iff`). So of two stocks with the same ticks the one
  with a trend, up or down, is priced as if it moved less often than the one with `p = 1/2`: by 2%
  for `p = 0.6` and by 40% for `p = 0.9`.

**Inputs.** The tick size, the rate of the ticks, the up probability and the interest rate. The
first three can be counted in the record of trades.

**Limits.** The choice of the Esscher measure is a convention: other measures also price the stock,
with other rates of the ticks. Real ticks have a fixed size in money and not in the log price, and
their directions and times are not independent. The percentages above are arithmetic and not part of
the proofs.

## Main definitions

* `tickLaw`: the law of one tick.
* `tickParameter`: the Esscher parameter.
* `tickRate`: the factor by which the rate of the ticks changes.

## Main results

* `isPricingMeasure_iff`: which Esscher measure prices the stock.
* `hasLaw_increment`: the model under this measure.
* `fair_tick`: its up probability makes one tick a fair game.
* `tickRate_le`, `tickRate_eq_iff`: a trend lowers the rate of the ticks.

## References

* [H. U. Gerber and E. S. W. Shiu, *Option pricing by Esscher transforms*][GerberShiu1994]

## Tags

Esscher transform, tick size, pure jump model, incomplete market, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.Examples.TickPriceEsscher

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

/-- The law of one tick of the log price: up by `a` with probability `p`, else down by `a`. -/
noncomputable def tickLaw (p a : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • Measure.dirac a + ENNReal.ofReal (1 - p) • Measure.dirac (-a)

/-- The Esscher parameter of the price that moves by ticks. -/
noncomputable def tickParameter (p a : ℝ) : ℝ := (log ((1 - p) / p) - a) / (2 * a)

variable {p a : ℝ}

theorem isProbabilityMeasure_tickLaw (hp : 0 < p) (hp1 : p < 1) :
    IsProbabilityMeasure (tickLaw p a) := by
  constructor
  simp only [tickLaw, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hp.le (by linarith)]
  simp

lemma integrable_tickLaw (p a : ℝ) (f : ℝ → ℝ) : Integrable f (tickLaw p a) :=
  ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

lemma integral_tickLaw (hp : 0 < p) (hp1 : p < 1) (f : ℝ → ℝ) :
    ∫ x, f x ∂(tickLaw p a) = p * f a + (1 - p) * f (-a) := by
  rw [tickLaw, integral_add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_ofReal hp.le,
    ENNReal.toReal_ofReal (by linarith), smul_eq_mul, smul_eq_mul]

/-- The up tick and the down tick have the odds `1 : eᵃ` after tilting. -/
private lemma mul_exp_tickParameter (ha : 0 < a) (hp : 0 < p) (hp1 : p < 1) :
    (1 - p) * rexp (-(tickParameter p a * a)) = p * rexp (tickParameter p a * a) * rexp a := by
  have h1 : rexp (tickParameter p a * a) * rexp (tickParameter p a * a) * rexp a = (1 - p) / p := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_log (div_pos (sub_pos.2 hp1) hp)]
    congr 1
    rw [tickParameter]
    field_simp
    ring
  rw [Real.exp_neg, ← div_eq_mul_inv, div_eq_iff (Real.exp_pos _).ne']
  field_simp at h1
  linarith

/-- The factor by which the rate of the ticks changes under the Esscher measure. -/
noncomputable def tickRate (p a : ℝ) : ℝ := 2 * √(p * (1 - p)) * cosh (a / 2)

/-- The factor is the mean of `e^{θ x}` over one tick at the Esscher parameter `θ`. -/
theorem integral_exp_tickParameter (ha : 0 < a) (hp : 0 < p) (hp1 : p < 1) :
    ∫ x, rexp (tickParameter p a * x) ∂(tickLaw p a) = tickRate p a := by
  have h1 := mul_exp_tickParameter ha hp hp1
  set E := rexp (tickParameter p a * a) with hE
  have hEpos : 0 < E := Real.exp_pos _
  have h3 : rexp (a / 2) * rexp (a / 2) = rexp a := by
    rw [← Real.exp_add]
    ring_nf
  have h4 : 1 - p = p * E * E * rexp a := by
    rw [Real.exp_neg, ← hE, ← div_eq_mul_inv, div_eq_iff hEpos.ne'] at h1
    linarith
  have h2 : √(p * (1 - p)) = p * E * rexp (a / 2) := by
    have h6 : p * (1 - p) = p * E * rexp (a / 2) * (p * E * rexp (a / 2)) := by
      linear_combination p * h4 - p * p * E * E * h3
    rw [h6, Real.sqrt_mul_self (by positivity)]
  have h5 : rexp (a / 2) * (rexp (a / 2) + rexp (-(a / 2))) = rexp a + 1 := by
    rw [mul_add, ← Real.exp_add, ← Real.exp_add]
    simp
  rw [integral_tickLaw hp hp1, mul_neg, h1, tickRate, h2, Real.cosh_eq]
  linear_combination -(p * E) * h5

/-- **The trend drops out.** Tilted at the Esscher parameter, the law of one tick is the law of a
tick with the up probability `1 / (1 + eᵃ)`, whatever the probability `p` was. -/
theorem tilted_tickLaw (ha : 0 < a) (hp : 0 < p) (hp1 : p < 1) :
    (tickLaw p a).tilted (tickParameter p a * ·) = tickLaw (1 / (1 + rexp a)) a := by
  have h1 := mul_exp_tickParameter ha hp hp1
  have hE := Real.exp_pos (tickParameter p a * a)
  have ha' := Real.exp_pos a
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_tilted, integral_tickLaw hp hp1]
  simp only [tickLaw, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
    ← mul_assoc]
  rw [← ENNReal.ofReal_mul hp.le, ← ENNReal.ofReal_mul (by linarith), mul_neg, h1]
  congr 3
  · field_simp
  · rw [← mul_div_assoc, h1]
    field_simp
    ring

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {X : ℝ≥0 → Ω → ℝ} {r S₀ : ℝ} {Λ : ℝ≥0}

/-- The Esscher parameter solves the equation of Gerber and Shiu. -/
private lemma tickParameter_esscher (ha : 0 < a) (hp : 0 < p) (hp1 : p < 1) :
    jumpDiffusionExponent r 0 Λ (tickLaw p a) (1 + tickParameter p a)
      - jumpDiffusionExponent r 0 Λ (tickLaw p a) (tickParameter p a) = r := by
  have h1 := mul_exp_tickParameter ha hp hp1
  have h2 : rexp a * rexp (-a) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [jumpDiffusionExponent_one_add_sub, integral_tickLaw hp hp1, integral_tickLaw hp hp1]
  simp only [add_mul, one_mul, mul_neg, neg_add, Real.exp_add]
  linear_combination Λ * (rexp (-a) - 1) * h1
    + Λ * p * rexp (tickParameter p a * a) * h2

/-- **Exactly one Esscher measure prices the stock.** Let `a > 0`, `0 < p < 1`, `Λ > 0`, `S₀ ≠ 0`
and `T > 0`. The measure `P` tilted by `e^{θ X_T}` is a pricing measure up to `T` for the stock
`S₀ e^{X_t}` if and only if `θ = (log ((1 - p) / p) - a) / (2 a)`. -/
theorem isPricingMeasure_iff (ha : 0 < a) (hp : 0 < p) (hp1 : p < 1)
    (h : JumpDiffusionProcess P 𝓕 X r 0 Λ (tickLaw p a)) (hΛ : 0 < Λ) (hS₀ : S₀ ≠ 0) {T : ℝ≥0}
    (hT : 0 < T) (θ : ℝ) :
    (h.market S₀ r).IsPricingMeasure T (P.tilted fun ω ↦ θ * X T ω) ↔ θ = tickParameter p a := by
  have := isProbabilityMeasure_tickLaw (a := a) hp hp1
  have hν (u : ℝ) := integrable_tickLaw p a fun x ↦ rexp (u * x)
  have hup : 0 < tickLaw p a (Ioi 0) := by
    simp [tickLaw, ha, hp]
  have hdown : 0 < tickLaw p a (Iio 0) := by
    simp [tickLaw, ha, hp1]
  rw [h.isPricingMeasure_tilted_iff hS₀ (hν θ) (hν (1 + θ)) hT]
  refine ⟨fun hθ ↦ ?_, fun hθ ↦ hθ ▸ tickParameter_esscher ha hp hp1⟩
  exact ((existsUnique_esscher_iff r 0 r Λ hν).2 (.inr ⟨hΛ, .inl hdown, .inl hup⟩)).unique hθ
    (tickParameter_esscher ha hp hp1)

/-- **The pricing model is a tick model.** Under the Esscher measure of the horizon `T` the log
price grows over `[s, t]`, `t ≤ T`, like a tick model with the same tick size and drift, the up
probability `1 / (1 + eᵃ)` and the rate of the ticks multiplied by `tickRate p a`. -/
theorem hasLaw_increment (ha : 0 < a) (hp : 0 < p) (hp1 : p < 1)
    (h : JumpDiffusionProcess P 𝓕 X r 0 Λ (tickLaw p a)) {s t T : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T) :
    HasLaw (fun ω ↦ X t ω - X s ω) (jumpDiffusionIncrementLaw r 0 (Λ * (tickRate p a).toNNReal)
      (tickLaw (1 / (1 + rexp a)) a) (t - s)) (P.tilted fun ω ↦ tickParameter p a * X T ω) := by
  have := isProbabilityMeasure_tickLaw (a := a) hp hp1
  have h1 := h.hasLaw_increment_tilted (integrable_tickLaw p a _) hst htT (θ := tickParameter p a)
  have h2 : jumpMoment (tickLaw p a) (tickParameter p a) = (tickRate p a).toNNReal := by
    rw [← integral_exp_tickParameter ha hp hp1, ← coe_jumpMoment, Real.toNNReal_coe]
  rwa [tilted_tickLaw ha hp hp1, h2, zero_pow two_ne_zero, mul_zero, add_zero] at h1

/-- With the up probability `1 / (1 + eᵃ)` one tick is a fair game: the mean of the factor by which
the price changes is `1`. -/
theorem fair_tick (a : ℝ) :
    1 / (1 + rexp a) * rexp a + (1 - 1 / (1 + rexp a)) * rexp (-a) = 1 := by
  have h1 : rexp a * rexp (-a) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 : (1 : ℝ) + rexp a ≠ 0 := by positivity
  field_simp
  linear_combination h1

/-- Without a trend the rate of the ticks grows by the factor `cosh (a / 2)`; a trend lowers it. -/
theorem tickRate_le (p a : ℝ) : tickRate p a ≤ cosh (a / 2) := by
  have h1 : √(p * (1 - p)) ≤ 1 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    nlinarith [sq_nonneg (p - 1 / 2)]
  rw [tickRate]
  nlinarith [Real.cosh_pos (a / 2)]

/-- The rate is the highest exactly if there is no trend. -/
theorem tickRate_eq_iff (p a : ℝ) : tickRate p a = cosh (a / 2) ↔ p = 1 / 2 := by
  have hc := Real.cosh_pos (a / 2)
  rw [tickRate, mul_eq_right₀ hc.ne']
  constructor
  · intro h
    have h1 : √(p * (1 - p)) = 1 / 2 := by linarith
    have h2 : p * (1 - p) = 1 / 4 := by
      rcases le_or_gt 0 (p * (1 - p)) with h3 | h3
      · rw [← Real.sq_sqrt h3, h1]
        norm_num
      · rw [Real.sqrt_eq_zero_of_nonpos h3.le] at h1
        norm_num at h1
    have h3 : (p - 1 / 2) ^ 2 = 0 := by linarith [h2]
    linarith [pow_eq_zero_iff two_ne_zero |>.1 h3]
  · rintro rfl
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) * (1 / 2) by norm_num,
      Real.sqrt_mul_self (by norm_num)]
    norm_num

end MathFinLib.Examples.TickPriceEsscher
