/-
Copyright (c) 2026 Pavel Gusev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pavel Gusev
-/
module

public import MathFin.Init
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The call transform of a law

For an integrable random variable `X`, the function `K ↦ ∫ (X − K)⁺ dμ` is the undiscounted call
price in the strike (the stop-loss transform in insurance). This file collects the facts about it
that use nothing but the law: when it is positive, its continuity, its limit at large strikes,
and its expression as an integral of the tail, `∫ (x − a)⁺ dρ = ∫_a^∞ ρ (u, ∞) du`.

The library's other facts about the call transform are stated where they are used: convexity in
the strike (`convexOn_integral_call`, `Models/BlackScholes/StrikeConvexity.lean`), put–call
parity (`Contracts.integral_call_sub_put`, `Pricing/Parity.lean`), the pointwise Lipschitz bound
of the payoff and differentiability in the strike (`abs_call_payoff_sub_le`,
`hasDerivAt_integral_call`, `Models/ModelFree/CallSpreadDigital.lean`), and the call transform of
a positive mean-one variable as a normalised call price function
(`isNormalizedCallPrice_integral_call`, `Models/ModelFree/MarketCallPrice.lean`).

## Main results

* `integral_call_pos_iff`, `integral_max_zero_pos_iff`, `integral_put_pos_iff`: the call is
  worth something exactly when `X` exceeds the strike with positive probability (at the strike
  `0`: the positive part has a positive mean exactly when `X` can be positive), and the put when
  `X` falls below it.
* `tendsto_integral_call_atTop`: the call transform vanishes at large strikes.
* `lipschitzWith_integral_call`, `continuous_integral_call`: under a finite measure it is
  Lipschitz in the strike, with the total mass as constant.
* `lintegral_lintegral_Ioo`: Tonelli for a tail integral,
  `∫ (∫_a^x f(y) dy) dρ(x) = ∫_a^∞ f(y) · ρ (y, ∞) dy`.
* `lintegral_Ioi_measure_Ioi`: the call payoff as an integral of the tail.

## Tags

call price in strike, stop-loss transform, layer cake, tail integral, MSC 60E05, MSC 91G20
-/

@[expose] public section

namespace MathFin

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

section Variable

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ} {K : ℝ}

/-- **The call is worth something exactly when `X` exceeds the strike with positive
probability.** -/
theorem integral_call_pos_iff (h : Integrable (fun ω ↦ max (X ω - K) 0) μ) :
    0 < ∫ ω, max (X ω - K) 0 ∂μ ↔ μ {ω | K < X ω} ≠ 0 := by
  rw [integral_pos_iff_support_of_nonneg (f := fun ω ↦ max (X ω - K) 0)
    (fun ω ↦ le_max_right _ _) h, pos_iff_ne_zero]
  have hs : Function.support (fun ω ↦ max (X ω - K) 0) = {ω | K < X ω} := by
    ext ω
    simp [Function.mem_support]
  rw [hs]

/-- **The positive part has a positive mean exactly when `X` is positive with positive
probability**: the call struck at `0` (`integral_call_pos_iff`). -/
theorem integral_max_zero_pos_iff (h : Integrable (fun ω ↦ max (X ω) 0) μ) :
    0 < ∫ ω, max (X ω) 0 ∂μ ↔ μ {ω | 0 < X ω} ≠ 0 := by
  simpa only [sub_zero] using
    integral_call_pos_iff (μ := μ) (X := X) (K := 0) (by simpa only [sub_zero] using h)

/-- **The put is worth something exactly when `X` falls below the strike with positive
probability.** -/
theorem integral_put_pos_iff (h : Integrable (fun ω ↦ max (K - X ω) 0) μ) :
    0 < ∫ ω, max (K - X ω) 0 ∂μ ↔ μ {ω | X ω < K} ≠ 0 := by
  rw [integral_pos_iff_support_of_nonneg (f := fun ω ↦ max (K - X ω) 0)
    (fun ω ↦ le_max_right _ _) h, pos_iff_ne_zero]
  have hs : Function.support (fun ω ↦ max (K - X ω) 0) = {ω | X ω < K} := by
    ext ω
    simp [Function.mem_support]
  rw [hs]

/-- **The call transform vanishes at large strikes**: `∫ (X − K)⁺ dμ → 0` as `K → ∞`, by
dominated convergence. -/
theorem tendsto_integral_call_atTop (hX : Integrable X μ) :
    Tendsto (fun K ↦ ∫ ω, max (X ω - K) 0 ∂μ) atTop (𝓝 0) := by
  simpa using tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atTop)
    (F := fun K ω ↦ max (X ω - K) 0) (f := fun _ ↦ 0) (fun ω ↦ |X ω|)
    (.of_forall fun K ↦ ((hX.aemeasurable.sub_const K).max aemeasurable_const).aestronglyMeasurable)
    (by
      filter_upwards [eventually_ge_atTop 0] with K hK
      exact .of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith [le_abs_self (X ω)]) (abs_nonneg _))
    hX.abs
    (.of_forall fun ω ↦ tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop (X ω)] with K hK
      exact (max_eq_right (by linarith)).symm))

variable [IsFiniteMeasure μ]

/-- **The call transform is Lipschitz in the strike**, with the total mass as constant:
`|(x − K)⁺ − (x − K')⁺| ≤ |K − K'|`. -/
theorem lipschitzWith_integral_call (hX : Integrable X μ) :
    LipschitzWith (μ univ).toNNReal fun K ↦ ∫ ω, max (X ω - K) 0 ∂μ := by
  have hcall (K : ℝ) : Integrable (fun ω ↦ max (X ω - K) 0) μ :=
    (hX.sub (integrable_const K)).pos_part
  refine LipschitzWith.of_dist_le_mul fun K K' ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, ← integral_sub (hcall K) (hcall K')]
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ ω, |max (X ω - K) 0 - max (X ω - K') 0| ∂μ ≤ ∫ _, |K - K'| ∂μ :=
        integral_mono ((hcall K).sub (hcall K')).abs (integrable_const _) fun ω ↦
          (abs_max_sub_max_le_abs _ _ _).trans_eq (by rw [sub_sub_sub_cancel_left, abs_sub_comm])
    _ = ((μ univ).toNNReal : ℝ) * |K - K'| := by
        rw [integral_const, smul_eq_mul]
        rfl

theorem continuous_integral_call (hX : Integrable X μ) :
    Continuous fun K ↦ ∫ ω, max (X ω - K) 0 ∂μ :=
  (lipschitzWith_integral_call hX).continuous

end Variable

/-- **Tonelli for a tail integral**: `∫ (∫_a^x f(y) dy) dρ(x) = ∫_a^∞ f(y) · ρ (y, ∞) dy`. It is
the `ℝ≥0∞` form of Mathlib's layer cake `lintegral_comp_eq_lintegral_meas_lt_mul`, for an integrand
that need not be locally integrable. -/
theorem lintegral_lintegral_Ioo (ρ : Measure ℝ) [SFinite ρ] {f : ℝ → ℝ≥0∞} {a : ℝ}
    (hf : AEMeasurable f (volume.restrict (Ioi a))) :
    ∫⁻ x, (∫⁻ y in Ioo a x, f y) ∂ρ = ∫⁻ y in Ioi a, f y * ρ (Ioi y) := by
  have h1 (x : ℝ) : ∫⁻ y in Ioo a x, f y = ∫⁻ y in Ioi a, (Iio x).indicator f y := by
    rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Iio_inter_Ioi]
  simp_rw [h1]
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun y ↦ ?_
    have h2 : (fun x ↦ (Iio x).indicator f y) = (Ioi y).indicator fun _ ↦ f y := by
      funext x
      by_cases h : y < x <;> simp [h]
    rw [h2, lintegral_indicator measurableSet_Ioi, setLIntegral_const]
  · have h3 : (Function.uncurry fun x y ↦ (Iio x).indicator f y)
        = {z : ℝ × ℝ | z.2 < z.1}.indicator fun z ↦ f z.2 := by
      funext z
      by_cases h : z.2 < z.1 <;> simp [Function.uncurry, h]
    rw [h3]
    exact hf.comp_snd.indicator (measurableSet_lt measurable_snd measurable_fst)

/-- **The call payoff as an integral of the tail**: `∫_a^∞ ρ (u, ∞) du = ∫ (x − a)⁺ dρ`. -/
theorem lintegral_Ioi_measure_Ioi (ρ : Measure ℝ) [SFinite ρ] (a : ℝ) :
    ∫⁻ u in Ioi a, ρ (Ioi u) = ∫⁻ x, ENNReal.ofReal (max (x - a) 0) ∂ρ := by
  have h := lintegral_lintegral_Ioo ρ (f := fun _ ↦ 1) (a := a)
    aemeasurable_const
  simp only [one_mul] at h
  rw [← h]
  refine lintegral_congr fun x ↦ ?_
  rw [setLIntegral_const, one_mul, Real.volume_Ioo]
  rcases le_total (x - a) 0 with hx | hx
  · rw [max_eq_right hx, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos hx]
  · rw [max_eq_left hx]

end MathFin
