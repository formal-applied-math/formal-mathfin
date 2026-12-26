/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.ConcaveDeriv
public import MathFinLib.Probability.Laws.CallTransform
public import MathFinLib.Probability.Laws.ConvexOrder
public import MathFinLib.Probability.Laws.ConvexOrderCalls
public import MathFinLib.Probability.Laws.WeakTransport.Coupling
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.CDF
public import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# The potential of a law on the line

The potential `z ↦ ∫ |x - z| μ(dx)` of a law with a first moment is convex, its right derivative
is `2 F - 1`, and far out it is the distance to the mean. Ordered potentials and equal means give
convex order, a convex function between two potentials is a potential, and pointwise convergence of
potentials gives weak convergence.

## Main definitions

* `absPotential`: the potential of a law on the line.

## Main results

* `ConvexOrder.of_absPotential_le`: equal means and ordered potentials give convex order.
* `convexOrder_iff_absPotential_le`: convex order is the order of potentials with equal means.
* `exists_absPotential_eq`: convex functions between two potentials are potentials.
* `tendsto_of_tendsto_absPotential`: convergence of potentials gives weak convergence.

## References

* [V. Strassen, *The existence of probability measures with given marginals*][Strassen1965]

## Tags

potential function, convex order, call prices, weak convergence, MSC 60E15, MSC 60G42,
MSC 60B10
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace MathFinLib

/-- The potential `z ↦ ∫ |x - z| μ(dx)` of a law on the line. It is meant for laws with a first
moment; without one it is the junk value `0`. -/
noncomputable def absPotential (μ : Measure ℝ) (z : ℝ) : ℝ := ∫ x, |x - z| ∂μ

section Potential

variable {μ ν : Measure ℝ}

/-- `x ↦ |x - z|` is integrable under a finite law with a first moment. -/
lemma integrable_abs_sub_const [IsFiniteMeasure μ] (hμ : Integrable id μ) (z : ℝ) :
    Integrable (fun x ↦ |x - z|) μ :=
  (hμ.sub (integrable_const z)).abs

/-- A potential is convex. -/
lemma convexOn_absPotential [IsFiniteMeasure μ] (hμ : Integrable id μ) :
    ConvexOn ℝ univ (absPotential μ) := by
  refine ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ ?_⟩
  simp only [absPotential, smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_abs_sub_const hμ s).const_mul a)
      ((integrable_abs_sub_const hμ t).const_mul b)]
  refine integral_mono (integrable_abs_sub_const hμ _) (((integrable_abs_sub_const hμ s).const_mul
    a).add ((integrable_abs_sub_const hμ t).const_mul b)) fun x ↦ ?_
  have h : x - (a * s + b * t) = a * (x - s) + b * (x - t) := by
    linear_combination (-x) * hab
  calc |x - (a * s + b * t)| ≤ |a * (x - s)| + |b * (x - t)| := h ▸ abs_add_le _ _
    _ = a * |x - s| + b * |x - t| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- A potential of a finite measure is continuous. -/
lemma continuous_absPotential [IsFiniteMeasure μ] (hμ : Integrable id μ) :
    Continuous (absPotential μ) :=
  continuousOn_univ.1 ((convexOn_absPotential hμ).continuousOn isOpen_univ)

/-- The potential dominates the distance to the mean. -/
lemma abs_sub_le_absPotential [IsProbabilityMeasure μ] (hμ : Integrable id μ) (z : ℝ) :
    |z - ∫ x, x ∂μ| ≤ absPotential μ z := by
  have h : ∫ x, (x - z) ∂μ = ∫ x, x ∂μ - z := by
    rw [integral_sub (f := fun x ↦ x) hμ (integrable_const z)]; simp
  rw [abs_sub_comm, ← h]
  exact abs_integral_le_integral_abs

/-- Far to the right the potential is the distance to the mean. -/
lemma tendsto_absPotential_sub_atTop [IsProbabilityMeasure μ] (hμ : Integrable id μ) :
    Tendsto (fun z ↦ absPotential μ z - (z - ∫ x, x ∂μ)) atTop (𝓝 0) := by
  have h (z : ℝ) : absPotential μ z - (z - ∫ x, x ∂μ) = ∫ x, (|x - z| - (z - x)) ∂μ := by
    have h1 : Integrable (fun x ↦ z - x) μ := (integrable_const z).sub hμ
    rw [integral_sub (integrable_abs_sub_const hμ z) h1,
      integral_sub (g := fun x ↦ x) (integrable_const z) hμ]
    simp [absPotential]
  simp_rw [h]
  have h0 : (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) ∂μ := by simp
  rw [h0]
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ 2 * |x|)
    (.of_forall fun z ↦ by fun_prop) ?_ (hμ.abs.const_mul 2) (ae_of_all _ fun x ↦ ?_)
  · filter_upwards [eventually_ge_atTop 0] with z hz
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> rcases abs_cases (x - z) with h | h <;> rcases abs_cases x with h' | h' <;>
      linarith [h.1, h.2, h'.1, h'.2]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop x] with z hz
    rw [abs_of_nonpos (by linarith)]; ring

/-- Reflecting a law reflects its potential. -/
lemma absPotential_map_neg (μ : Measure ℝ) (z : ℝ) :
    absPotential (μ.map Neg.neg) z = absPotential μ (-z) := by
  rw [absPotential, absPotential, show (Neg.neg : ℝ → ℝ) = MeasurableEquiv.neg ℝ from rfl,
    integral_map_equiv]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  change |-x - z| = |x - -z|
  rw [← abs_neg]; ring_nf

/-- Far to the left the potential is the distance to the mean. -/
lemma tendsto_absPotential_sub_atBot [IsProbabilityMeasure μ] (hμ : Integrable id μ) :
    Tendsto (fun z ↦ absPotential μ z - (∫ x, x ∂μ - z)) atBot (𝓝 0) := by
  have : IsProbabilityMeasure (μ.map Neg.neg) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).2 ‹_›
  have h1 : Integrable id (μ.map Neg.neg) :=
    (integrable_map_equiv (MeasurableEquiv.neg ℝ) id).2 hμ.neg
  have h2 : ∫ x, x ∂(μ.map Neg.neg) = -∫ x, x ∂μ := by
    rw [show (Neg.neg : ℝ → ℝ) = MeasurableEquiv.neg ℝ from rfl, integral_map_equiv]
    exact integral_neg _
  refine ((tendsto_absPotential_sub_atTop h1).comp tendsto_neg_atBot_atTop).congr fun z ↦ ?_
  simp only [Function.comp_apply, absPotential_map_neg, h2, neg_neg]
  ring

/-- The right derivative of a potential is `2 F - 1`. -/
lemma hasDerivWithinAt_absPotential [IsProbabilityMeasure μ] (hμ : Integrable id μ) (z : ℝ) :
    HasDerivWithinAt (absPotential μ) (2 * μ.real (Iic z) - 1) (Ioi z) z := by
  rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
  have h : ∫ x, (Iic z).indicator (fun _ ↦ (2 : ℝ)) x - 1 ∂μ = 2 * μ.real (Iic z) - 1 := by
    rw [integral_sub ((integrable_const _).indicator measurableSet_Iic) (integrable_const _),
      integral_indicator_const _ measurableSet_Iic]
    simp [mul_comm]
  have hs (t : ℝ) : slope (absPotential μ) z t = ∫ x, (|x - t| - |x - z|) / (t - z) ∂μ := by
    rw [slope_def_field, integral_div, integral_sub (integrable_abs_sub_const hμ t)
      (integrable_abs_sub_const hμ z)]
    rfl
  rw [← h, funext hs]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1)
    (.of_forall fun t ↦ by fun_prop) ?_ (integrable_const _) (ae_of_all _ fun x ↦ ?_)
  · filter_upwards [self_mem_nhdsWithin] with t (ht : z < t)
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (sub_pos.2 ht), div_le_one (sub_pos.2 ht)]
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans_eq ?_
    rw [abs_sub_comm, ← abs_of_pos (sub_pos.2 ht)]; ring_nf
  · refine tendsto_const_nhds.congr' ?_
    by_cases hx : x ≤ z
    · filter_upwards [self_mem_nhdsWithin] with t (ht : z < t)
      rw [indicator_of_mem (mem_Iic.2 hx), abs_of_nonpos (by linarith : x - t ≤ 0),
        abs_of_nonpos (by linarith : x - z ≤ 0), eq_div_iff (sub_pos.2 ht).ne']
      ring
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (not_le.1 hx))] with t (ht : z < t) (ht' : t < x)
      rw [indicator_of_notMem (by simpa using hx), abs_of_pos (by linarith : 0 < x - t),
        abs_of_pos (by linarith : 0 < x - z), eq_div_iff (sub_pos.2 ht).ne']
      ring

/-- The call price of a law is half of its potential plus half of its mean above the strike. -/
lemma callTransform_eq_absPotential [IsProbabilityMeasure μ] (hμ : Integrable id μ) (t : ℝ) :
    callTransform μ t = (absPotential μ t + (∫ x, x ∂μ - t)) / 2 := by
  have h1 : Integrable (fun x ↦ x - t) μ := hμ.sub (integrable_const t)
  have h2 : ∫ x, (x - t) ∂μ = ∫ x, x ∂μ - t := by
    rw [integral_sub (f := fun x ↦ x) hμ (integrable_const t)]; simp
  rw [← h2, callTransform, absPotential, ← integral_add (integrable_abs_sub_const hμ t) h1,
    ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  rcases le_total (x - t) 0 with h | h
  · simp [max_eq_right h, abs_of_nonpos h]
  · simp [max_eq_left h, abs_of_nonneg h]

/-- Laws with a common mean whose potentials are ordered have ordered prices of every call. -/
lemma callTransform_le_of_absPotential_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) (hm : ∫ x, x ∂μ = ∫ x, x ∂ν)
    (h : absPotential μ ≤ absPotential ν) (t : ℝ) : callTransform μ t ≤ callTransform ν t := by
  rw [callTransform_eq_absPotential hμ, callTransform_eq_absPotential hν, hm]
  linarith [h t]

/-- **Convex order on the line from potentials**: equal means and ordered potentials. -/
theorem ConvexOrder.of_absPotential_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) (hm : ∫ x, x ∂μ = ∫ x, x ∂ν)
    (h : absPotential μ ≤ absPotential ν) : ConvexOrder μ ν :=
  .of_callTransform_le hμ hν (by simp only [probReal_univ]) hm
    (callTransform_le_of_absPotential_le hμ hν hm h)

/-- A convex function on the line that is `|z - m|` up to `o(1)` far out has right derivative
tending to `-1` and to `1`. -/
lemma _root_.ConvexOn.tendsto_rightDeriv_of_tendsto_sub {S : ℝ → ℝ} (hS : ConvexOn ℝ univ S) {m : ℝ}
    (htop : Tendsto (fun z ↦ S z - z) atTop (𝓝 (-m)))
    (hbot : Tendsto (fun z ↦ S z + z) atBot (𝓝 m)) :
    Tendsto (fun z ↦ derivWithin S (Ioi z) z) atTop (𝓝 1) ∧
      Tendsto (fun z ↦ derivWithin S (Ioi z) z) atBot (𝓝 (-1)) := by
  set R : ℝ → ℝ := fun z ↦ derivWithin S (Ioi z) z with hR
  have hRs {x y : ℝ} (h : x < y) : R x ≤ (S y - S x) / (y - x) := by
    rw [← slope_def_field]
    exact hS.rightDeriv_le_slope (mem_univ x) (mem_univ y) h
      (hS.differentiableWithinAt_Ioi_of_mem_interior (by simp))
  have hsR {x y : ℝ} (h : x < y) : (S y - S x) / (y - x) ≤ R y := by
    rw [← slope_def_field]
    exact (hS.slope_le_leftDeriv_of_mem_interior (mem_univ x) (by simp) h).trans
      (hS.leftDeriv_le_rightDeriv_of_mem_interior (by simp))
  have hmono : Monotone R := fun a b h ↦ hS.monotoneOn_rightDeriv (by simp) (by simp) h
  have hsl (w : ℝ) : Tendsto (fun y ↦ (S y - S w) / (y - w)) atTop (𝓝 1) := by
    have h1 := ((htop.add_const (w - S w)).div_atTop
      (tendsto_atTop_add_const_right _ (-w) tendsto_id)).const_add 1
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop w] with y hy
    have : y - w ≠ 0 := (sub_pos.2 hy).ne'
    rw [id, ← sub_eq_add_neg]; field_simp; ring
  have hsl' (w : ℝ) : Tendsto (fun y ↦ (S w - S y) / (w - y)) atBot (𝓝 (-1)) := by
    have h1 := ((hbot.neg.add_const (S w + w)).div_atTop
      (tendsto_atTop_add_const_left _ w tendsto_neg_atBot_atTop)).const_add (-1)
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_lt_atBot w] with y hy
    have : w - y ≠ 0 := (sub_pos.2 hy).ne'
    rw [← sub_eq_add_neg w]; field_simp; ring
  have hR1 (z : ℝ) : R z ≤ 1 :=
    ge_of_tendsto (hsl z) ((eventually_gt_atTop z).mono fun y hy ↦ hRs hy)
  have hR2 (z : ℝ) : -1 ≤ R z :=
    le_of_tendsto (hsl' z) ((eventually_lt_atBot z).mono fun y hy ↦ hsR hy)
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' (hsl 0) tendsto_const_nhds
      ((eventually_gt_atTop 0).mono fun y hy ↦ hsR hy) (.of_forall hR1),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hsl' 0) (.of_forall hR2)
      ((eventually_lt_atBot 0).mono fun y hy ↦ hRs hy)⟩

/-- A convex function `S ≥ |z - m|` with right derivative from `-1` to `1` belongs to a law with a
first moment, half of the second derivative of `S`: the right derivative of `S` is `2 F - 1`. -/
lemma _root_.ConvexOn.exists_law_rightDeriv_eq {S : ℝ → ℝ} (hS : ConvexOn ℝ univ S) {m : ℝ}
    (hlow : ∀ z, |z - m| ≤ S z)
    (hRtop : Tendsto (fun z ↦ derivWithin S (Ioi z) z) atTop (𝓝 1))
    (hRbot : Tendsto (fun z ↦ derivWithin S (Ioi z) z) atBot (𝓝 (-1))) :
    ∃ σ : Measure ℝ, σ = (2⁻¹ : ℝ≥0∞) • hS.secondDerivMeasure ∧ IsProbabilityMeasure σ ∧
      Integrable id σ ∧ ∀ z, derivWithin S (Ioi z) z = 2 * σ.real (Iic z) - 1 := by
  set R : ℝ → ℝ := fun z ↦ derivWithin S (Ioi z) z with hR
  have hcS : Continuous S := continuousOn_univ.1 (hS.continuousOn isOpen_univ)
  have hRd (z : ℝ) : HasDerivWithinAt S (R z) (Ioi z) z :=
    (hS.differentiableWithinAt_Ioi_of_mem_interior (by simp)).hasDerivWithinAt
  have hmono : Monotone R := fun a b h ↦ hS.monotoneOn_rightDeriv (by simp) (by simp) h
  set G := hS.monotone_leftDeriv.stieltjesFunction with hG
  have hGR (z : ℝ) : G z = R z := by
    refine rightLim_eq_of_tendsto (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (((hS.continuousWithinAt_Ici_rightDeriv isOpen_univ (mem_univ z)).mono
        Ioi_subset_Ici_self).tendsto) ?_ (.of_forall fun y ↦
          hS.leftDeriv_le_rightDeriv_of_mem_interior (by simp)))
    filter_upwards [self_mem_nhdsWithin] with y (hy : z < y)
    exact (hS.rightDeriv_le_slope (mem_univ z) (mem_univ y) hy
      (hS.differentiableWithinAt_Ioi_of_mem_interior (by simp))).trans
        (hS.slope_le_leftDeriv_of_mem_interior (mem_univ z) (by simp) hy)
  set F : ℝ → ℝ := fun z ↦ (R z + 1) / 2 with hF'
  have hF (z : ℝ) : F z = (R z + 1) / 2 := rfl
  have hFm : Monotone F := fun a b h ↦ by simp only [hF]; linarith [hmono h]
  have hF0 : Tendsto F atBot (𝓝 0) := by
    have := (hRbot.add_const 1).div_const 2
    rwa [show (-1 + 1 : ℝ) / 2 = 0 by norm_num] at this
  have hF1 : Tendsto F atTop (𝓝 1) := by
    have := (hRtop.add_const 1).div_const 2
    rwa [show (1 + 1 : ℝ) / 2 = 1 by norm_num] at this
  have hG0 : Tendsto G atBot (𝓝 (-1)) := hRbot.congr fun z ↦ (hGR z).symm
  have hG1 : Tendsto G atTop (𝓝 1) := hRtop.congr fun z ↦ (hGR z).symm
  have h2 (x : ℝ) : (2⁻¹ : ℝ≥0∞) * ENNReal.ofReal x = ENNReal.ofReal (x / 2) := by
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat, ENNReal.div_eq_inv_mul]
  set σ : Measure ℝ := (2⁻¹ : ℝ≥0∞) • hS.secondDerivMeasure with hσ
  have hIic (z : ℝ) : σ (Iic z) = ENNReal.ofReal (F z) := by
    rw [hσ, smul_apply, smul_eq_mul, ConvexOn.secondDerivMeasure, ← hG,
      G.measure_Iic hG0, h2, hGR, sub_neg_eq_add]
  have hIoi (z : ℝ) : σ (Ioi z) = ENNReal.ofReal (1 - F z) := by
    rw [hσ, smul_apply, smul_eq_mul, ConvexOn.secondDerivMeasure, ← hG,
      G.measure_Ioi hG1, h2, hGR, hF]
    ring_nf
  have : IsProbabilityMeasure σ := ⟨by
    rw [hσ, smul_apply, smul_eq_mul, ConvexOn.secondDerivMeasure, ← hG,
      G.measure_univ hG0 hG1, h2]
    norm_num⟩
  -- first moment
  set g : ℝ → ℝ := fun t ↦ 1 - F t + F (-t) with hg
  have hF01 (z : ℝ) : 0 ≤ F z ∧ F z ≤ 1 :=
    ⟨hFm.le_of_tendsto hF0 z, hFm.ge_of_tendsto hF1 z⟩
  have hg0 (t : ℝ) : 0 ≤ g t := by simp only [hg]; linarith [(hF01 t).2, (hF01 (-t)).1]
  have hRi (a b : ℝ) : IntervalIntegrable R volume a b := hmono.intervalIntegrable
  have hFTC (a b : ℝ) : ∫ t in a..b, R t = S b - S a :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right hcS.continuousOn (fun x _ ↦ hRd x) (hRi a b)
  have hgR : g = fun t ↦ 1 + (R (-t) - R t) / 2 := by
    funext t; simp only [hg, hF]; ring
  have hgi (a b : ℝ) : IntervalIntegrable g volume a b := by
    have h1 : IntervalIntegrable (fun t ↦ R (-t)) volume a b := by
      simpa using (hRi (-a) (-b)).comp_sub_left 0
    rw [hgR]
    exact intervalIntegrable_const.add ((h1.sub (hRi a b)).div_const 2)
  have hgint : IntegrableOn g (Ioi 0) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (S 0) 0 (fun T : ℝ ↦ (hgi 0 T).1)
      tendsto_id ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    have h1 : IntervalIntegrable (fun t ↦ R (-t)) volume 0 T := by
      simpa using (hRi 0 (-T)).comp_sub_left 0
    have h2 : ∫ t in (0 : ℝ)..T, R (-t) = S 0 - S (-T) := by
      rw [intervalIntegral.integral_comp_neg, neg_zero, hFTC]
    change ∫ t in (0 : ℝ)..T, ‖g t‖ ≤ S 0
    simp_rw [Real.norm_of_nonneg (hg0 _)]
    rw [hgR]
    rw [intervalIntegral.integral_add intervalIntegrable_const ((h1.sub (hRi 0 T)).div_const 2),
      intervalIntegral.integral_div, intervalIntegral.integral_sub h1 (hRi 0 T), h2, hFTC]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    linarith [hlow T, hlow (-T), le_abs_self (T - m), neg_le_abs (-T - m)]
  have hint : Integrable id σ := by
    refine ⟨aestronglyMeasurable_id, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp only [id, Real.norm_eq_abs]
    rw [lintegral_eq_lintegral_meas_lt _ (ae_of_all _ fun x ↦ abs_nonneg x) (by fun_prop)]
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi fun t _ ↦ ?_)
      hgint.setLIntegral_lt_top
    have h1 : {x : ℝ | t < |x|} ⊆ Ioi t ∪ Iic (-t) := fun x (hx : t < |x|) ↦ by
      rcases lt_abs.1 hx with h | h
      exacts [.inl h, .inr (mem_Iic.2 (by linarith))]
    refine (measure_mono h1).trans ((measure_union_le _ _).trans_eq ?_)
    rw [hIoi, hIic, ← ENNReal.ofReal_add (sub_nonneg.2 (hF01 t).2) (hF01 _).1]
  refine ⟨σ, rfl, this, hint, fun z ↦ ?_⟩
  change R z = _
  rw [measureReal_def, hIic, ENNReal.toReal_ofReal (hF01 z).1, hF]; ring

/-- A convex function between the potentials of two laws with the same mean is the potential of
a law with that mean; its right derivative is `2 F - 1`, and the law is half of the second
derivative of the function. -/
theorem exists_absPotential_eq {S : ℝ → ℝ} (hS : ConvexOn ℝ univ S) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : Integrable id μ) (hν : Integrable id ν)
    (hm : ∫ x, x ∂μ = ∫ x, x ∂ν) (hμS : absPotential μ ≤ S) (hSν : S ≤ absPotential ν) :
    ∃ σ : Measure ℝ, IsProbabilityMeasure σ ∧ Integrable id σ ∧ ∫ x, x ∂σ = ∫ x, x ∂μ ∧
      absPotential σ = S ∧ (∀ z, derivWithin S (Ioi z) z = 2 * σ.real (Iic z) - 1) ∧
      σ = (2⁻¹ : ℝ≥0∞) • hS.secondDerivMeasure := by
  set m := ∫ x, x ∂μ with hm'
  have hlow (z : ℝ) : |z - m| ≤ S z := (abs_sub_le_absPotential hμ z).trans (hμS z)
  have htop : Tendsto (fun z ↦ S z - z) atTop (𝓝 (-m)) := by
    have h1 := (tendsto_absPotential_sub_atTop hν).add_const (-m)
    rw [zero_add, ← hm] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h1.congr fun z ↦ (by ring : _ = absPotential ν z - z)) (fun z ↦ ?_)
      fun z ↦ sub_le_sub_right (hSν z) z
    linarith [hlow z, le_abs_self (z - m)]
  have hbot : Tendsto (fun z ↦ S z + z) atBot (𝓝 m) := by
    have h1 := (tendsto_absPotential_sub_atBot hν).add_const m
    rw [zero_add, ← hm] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h1.congr fun z ↦ (by ring : _ = absPotential ν z + z)) (fun z ↦ ?_)
      fun z ↦ add_le_add (hSν z) le_rfl
    linarith [hlow z, neg_le_abs (z - m)]
  obtain ⟨hRtop, hRbot⟩ := hS.tendsto_rightDeriv_of_tendsto_sub htop hbot
  obtain ⟨σ, hσS, _, hint, hσ⟩ := hS.exists_law_rightDeriv_eq hlow hRtop hRbot
  have hcS : Continuous S := continuousOn_univ.1 (hS.continuousOn isOpen_univ)
  have hRd (z : ℝ) : HasDerivWithinAt S (derivWithin S (Ioi z) z) (Ioi z) z :=
    (hS.differentiableWithinAt_Ioi_of_mem_interior (by simp)).hasDerivWithinAt
  set f := fun z ↦ absPotential σ z - S z with hf
  have hconst (a b : ℝ) (hab : a ≤ b) : f b = f a := by
    refine constant_of_has_deriv_right_zero
      ((continuous_absPotential hint).sub hcS).continuousOn (fun x _ ↦ ?_) b ⟨hab, le_rfl⟩
    have h1 := hasDerivWithinAt_absPotential hint x
    rw [← hσ] at h1
    have h2 := (h1.sub (hRd x)).Ici_of_Ioi
    rwa [sub_self] at h2
  have hc (z : ℝ) : f z = f 0 := by
    rcases le_total 0 z with h | h
    exacts [hconst 0 z h, (hconst z 0 h).symm]
  set mσ := ∫ x, x ∂σ with hmσ
  have h1 : f 0 = 0 + (-m) * -1 - mσ := by
    have := ((tendsto_absPotential_sub_atTop hint).sub (htop.add_const m))
    have h2 : Tendsto f atTop (𝓝 (m - mσ)) := by
      have h3 := this.add_const (m - mσ)
      rw [neg_add_cancel, sub_zero, zero_add] at h3
      exact h3.congr fun z ↦ by simp only [hf, ← hmσ]; ring
    rw [tendsto_nhds_unique (tendsto_const_nhds.congr fun z ↦ (hc z).symm) h2]; ring
  have h4 : f 0 = mσ - m := by
    have h2 : Tendsto f atBot (𝓝 (mσ - m)) := by
      have h3 := ((tendsto_absPotential_sub_atBot hint).sub (hbot.sub_const m)).add_const (mσ - m)
      rw [sub_self, sub_zero, zero_add] at h3
      exact h3.congr fun z ↦ by simp only [hf, ← hmσ]; ring
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun z ↦ (hc z).symm) h2
  have h0 : f 0 = 0 := by linarith
  refine ⟨σ, ‹_›, hint, by linarith, funext fun z ↦ ?_, hσ, hσS⟩
  exact sub_eq_zero.1 ((hc z).trans h0)

/-- The potential at `0` is the first absolute moment. -/
lemma absPotential_zero (μ : Measure ℝ) : absPotential μ 0 = ∫ x, |x| ∂μ := by
  simp [absPotential]

/-- Convex order orders the potentials. -/
lemma ConvexOrder.absPotential_le {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ConvexOrder μ ν) (hμ : Integrable id μ) (hν : Integrable id ν) :
    absPotential μ ≤ absPotential ν := fun z ↦ by
  refine h (φ := fun x ↦ |x - z|) ?_ (integrable_abs_sub_const hμ z)
    (integrable_abs_sub_const hν z)
  have := (convexOn_univ_norm (E := ℝ)).translate_left (-z)
  simpa [Function.comp_def, sub_eq_add_neg, add_comm] using this

/-- **Convex order on the line is the order of the potentials with equal means**, for laws with
first moments. -/
theorem convexOrder_iff_absPotential_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    ConvexOrder μ ν ↔ ∫ x, x ∂μ = ∫ x, x ∂ν ∧ absPotential μ ≤ absPotential ν :=
  ⟨fun h ↦ ⟨h.integral_id_eq hμ hν, h.absPotential_le hμ hν⟩,
    fun h ↦ .of_absPotential_le hμ hν h.1 h.2⟩

/-- Potentials differ by at most the Wasserstein distance. -/
lemma abs_absPotential_sub_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) (h : transportCost edist μ ν ≠ ∞) (z : ℝ) :
    |absPotential μ z - absPotential ν z| ≤ (transportCost edist μ ν).toReal := by
  rw [← ENNReal.ofReal_le_iff_le_toReal h]
  refine le_iInf₂ fun π ⟨h1, h2⟩ ↦ ?_
  have i1 : Integrable (fun p : ℝ × ℝ ↦ |p.1 - z|) π := by
    have := integrable_abs_sub_const hμ z
    rw [← h1] at this
    exact this.comp_measurable measurable_fst
  have i2 : Integrable (fun p : ℝ × ℝ ↦ |p.2 - z|) π := by
    have := integrable_abs_sub_const hν z
    rw [← h2] at this
    exact this.comp_measurable measurable_snd
  have e1 : absPotential μ z = ∫ p, |p.1 - z| ∂π := by
    rw [absPotential, ← h1, Measure.fst, integral_map (by fun_prop) (by fun_prop)]
  have e2 : absPotential ν z = ∫ p, |p.2 - z| ∂π := by
    rw [absPotential, ← h2, Measure.snd, integral_map (by fun_prop) (by fun_prop)]
  rw [e1, e2, ← integral_sub i1 i2, ← Real.eNorm_eq_ofReal_abs]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun p ↦ ?_)
  rw [Real.eNorm_eq_ofReal_abs, edist_dist, Real.dist_eq]
  refine ENNReal.ofReal_le_ofReal ((abs_abs_sub_abs_le_abs_sub _ _).trans_eq ?_)
  ring_nf

/-- The potential of a mixture of two laws is the mixture of the potentials. -/
lemma absPotential_mixture [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) {ε : ℝ} (hε : ε ∈ Ioo 0 1) :
    IsProbabilityMeasure (ENNReal.ofReal (1 - ε) • μ + ENNReal.ofReal ε • ν) ∧
      Integrable id (ENNReal.ofReal (1 - ε) • μ + ENNReal.ofReal ε • ν) ∧
      ∀ z, absPotential (ENNReal.ofReal (1 - ε) • μ + ENNReal.ofReal ε • ν) z =
        (1 - ε) * absPotential μ z + ε * absPotential ν z := by
  have hsum : ENNReal.ofReal (1 - ε) + ENNReal.ofReal ε = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.2 hε.2.le) hε.1.le, sub_add_cancel, ENNReal.ofReal_one]
  refine ⟨⟨by simp [hsum]⟩, (hμ.smul_measure ENNReal.ofReal_ne_top).add_measure
    (hν.smul_measure ENNReal.ofReal_ne_top), fun z ↦ ?_⟩
  simp only [absPotential]
  rw [integral_add_measure ((integrable_abs_sub_const hμ z).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_abs_sub_const hν z).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.2 hε.2.le), ENNReal.toReal_ofReal hε.1.le]
  simp

end Potential

/-- Laws whose potentials converge pointwise converge weakly. -/
lemma tendsto_of_tendsto_absPotential {σs : ℕ → ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure ℝ}
    (hσ : ∀ᶠ k in atTop, Integrable id (σs k : Measure ℝ))
    (hρ : Integrable id (ρ : Measure ℝ))
    (h : ∀ z, Tendsto (fun k ↦ absPotential (σs k) z) atTop (𝓝 (absPotential ρ z))) :
    Tendsto σs atTop (𝓝 ρ) := by
  set F : ℝ → ℝ := fun z ↦ (ρ : Measure ℝ).real (Iic z) with hF
  set N : Set ℝ := {a | (ρ : Measure ℝ) {a} = 0} with hN
  have hcdf (z : ℝ) (hz : z ∈ N) :
      Tendsto (fun k ↦ (σs k : Measure ℝ).real (Iic z)) atTop (𝓝 (F z)) := by
    have hsl {q : ProbabilityMeasure ℝ} (hq : Integrable id (q : Measure ℝ)) {x y : ℝ}
        (hxy : x < y) :
        2 * (q : Measure ℝ).real (Iic x) - 1 ≤ (absPotential q y - absPotential q x) / (y - x) ∧
          (absPotential q y - absPotential q x) / (y - x)
            ≤ 2 * (q : Measure ℝ).real (Iic y) - 1 := by
      have hc := convexOn_absPotential hq
      have hd (t : ℝ) := hasDerivWithinAt_absPotential (μ := (q : Measure ℝ)) hq t
      have hR (t : ℝ) : derivWithin (absPotential q) (Ioi t) t
          = 2 * (q : Measure ℝ).real (Iic t) - 1 := (hd t).derivWithin (uniqueDiffWithinAt_Ioi t)
      rw [← slope_def_field, ← hR, ← hR]
      exact ⟨hc.rightDeriv_le_slope (mem_univ x) (mem_univ y) hxy (hd x).differentiableWithinAt,
        (hc.slope_le_leftDeriv_of_mem_interior (mem_univ x) (by simp) hxy).trans
          (hc.leftDeriv_le_rightDeriv_of_mem_interior (by simp))⟩
    have hlimsl (x y : ℝ) : Tendsto (fun k ↦ (absPotential (σs k) y - absPotential (σs k) x)
        / (y - x)) atTop (𝓝 ((absPotential ρ y - absPotential ρ x) / (y - x))) :=
      ((h y).sub (h x)).div_const _
    have hFr : ContinuousWithinAt F (Ioi z) z := by
      have := ((cdf (ρ : Measure ℝ)).right_continuous z).mono Ioi_subset_Ici_self
      exact this.congr (fun y _ ↦ (cdf_eq_real _ y).symm) (cdf_eq_real _ z).symm
    have hFl : Tendsto F (𝓝[<] z) (𝓝 (F z)) := by
      have hcont : ContinuousAt (cdf (ρ : Measure ℝ)) z := by
        refine (monotone_cdf _).continuousAt_iff_leftLim_eq_rightLim.2 ?_
        have h1 := (cdf (ρ : Measure ℝ)).measure_singleton z
        rw [measure_cdf, show (ρ : Measure ℝ) {z} = 0 from hz, eq_comm,
          ENNReal.ofReal_eq_zero, sub_nonpos] at h1
        rw [(cdf (ρ : Measure ℝ)).rightLim_eq]
        exact le_antisymm ((monotone_cdf _).leftLim_le le_rfl) h1
      have e : F = cdf (ρ : Measure ℝ) := funext fun y ↦ (cdf_eq_real _ y).symm
      exact e ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
    · have h1 : Tendsto (fun t ↦ 2 * F t - 1) (𝓝[<] z) (𝓝 (2 * F z - 1)) :=
        (hFl.const_mul 2).sub_const 1
      obtain ⟨t, ht1, ht2⟩ := ((h1.eventually_const_lt (by linarith : 2 * c - 1 < 2 * F z - 1)).and
        self_mem_nhdsWithin).exists
      have h2 := (hsl hρ ht2).1
      filter_upwards [(hlimsl t z).eventually_const_lt (ht1.trans_le h2), hσ] with k hk hi
      have := hk.trans_le (hsl hi ht2).2
      linarith
    · have h1 : Tendsto (fun t ↦ 2 * F t - 1) (𝓝[>] z) (𝓝 (2 * F z - 1)) :=
        (hFr.tendsto.const_mul 2).sub_const 1
      obtain ⟨t, ht1, ht2⟩ := ((h1.eventually_lt_const (by linarith : 2 * F z - 1 < 2 * c - 1)).and
        self_mem_nhdsWithin).exists
      have h2 := (hsl hρ ht2).2
      filter_upwards [(hlimsl z t).eventually_lt_const (h2.trans_lt ht1), hσ] with k hk hi
      have := (hsl hi ht2).1.trans_lt hk
      linarith
  have hIoc (q : ProbabilityMeasure ℝ) {a b : ℝ} (hab : a ≤ b) :
      (q : Measure ℝ).real (Ioc a b)
        = (q : Measure ℝ).real (Iic b) - (q : Measure ℝ).real (Iic a) := by
    rw [← Iic_sdiff_Iic, measureReal_sdiff (Iic_subset_Iic.2 hab) measurableSet_Iic]
  have hpi : IsPiSystem {s | ∃ a ∈ N, ∃ b ∈ N, s = Ioc a b} := by
    rintro _ ⟨a, ha, b, hb, rfl⟩ _ ⟨c, hc, d, hd, rfl⟩ -
    refine ⟨a ⊔ c, ?_, b ⊓ d, ?_, Ioc_inter_Ioc⟩
    · rcases max_choice a c with h | h <;> rw [h] <;> assumption
    · rcases min_choice b d with h | h <;> rw [h] <;> assumption
  refine hpi.tendsto_probabilityMeasure_of_tendsto_of_mem
    (by rintro _ ⟨a, -, b, -, rfl⟩; exact measurableSet_Ioc) (fun u hu x hx ↦ ?_) ?_
  · have hcount : {a : ℝ | 0 < (ρ : Measure ℝ) {a}}.Countable :=
      Measure.countable_meas_pos_of_disjoint_iUnion (fun _ ↦ measurableSet_singleton _)
        fun a b hab ↦ disjoint_singleton.2 hab
    have hdense : Dense N := by
      refine (Set.Countable.dense_compl ℝ hcount).mono fun a ha ↦ ?_
      exact nonpos_iff_eq_zero.1 (not_lt.1 ha)
    obtain ⟨d, hd, hsub⟩ := Metric.isOpen_iff.1 hu x hx
    obtain ⟨a, ha, ha1, ha2⟩ := hdense.exists_between (show x - d < x by linarith)
    obtain ⟨b, hb, hb1, hb2⟩ := hdense.exists_between (show x < x + d by linarith)
    refine ⟨Ioc a b, ⟨a, ha, b, hb, rfl⟩, Ioc_mem_nhds ha2 hb1, fun y hy ↦ hsub ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2]
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    refine NNReal.tendsto_coe.1 ?_
    change Tendsto (fun k ↦ (σs k : Measure ℝ).real (Ioc a b)) atTop
      (𝓝 ((ρ : Measure ℝ).real (Ioc a b)))
    rcases le_total a b with hab | hab
    · simp_rw [fun k ↦ hIoc (σs k) hab, hIoc ρ hab]
      exact (hcdf b hb).sub (hcdf a ha)
    · simp [Ioc_eq_empty (not_lt.2 hab)]

/-- Two laws with the same distribution function on `[a, b)` agree on `(a, b)`. -/
lemma _root_.MeasureTheory.Measure.restrict_Ioo_eq_of_Iic {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {a b : ℝ} (h : ∀ z ∈ Ico a b, μ.real (Iic z) = ν.real (Iic z)) :
    μ.restrict (Ioo a b) = ν.restrict (Ioo a b) := by
  have hIoc (c d : ℝ) (hc : a ≤ c) (hd : d < b) : μ (Ioc c d) = ν (Ioc c d) := by
    rcases lt_or_ge c d with hcd | hcd
    swap
    · simp [Ioc_eq_empty (not_lt.2 hcd)]
    have key (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
        ρ.real (Ioc c d) = ρ.real (Iic d) - ρ.real (Iic c) := by
      rw [← Iic_sdiff_Iic, measureReal_sdiff (Iic_subset_Iic.2 hcd.le) measurableSet_Iic]
    refine (measureReal_eq_measureReal_iff).1 ?_
    rw [key μ, key ν, h d ⟨hc.trans hcd.le, hd⟩, h c ⟨hc, hcd.trans hd⟩]
  obtain ⟨w, hwm, hwlt, hwt⟩ : ∃ w : ℕ → ℝ, Monotone w ∧ (∀ n, w n < b) ∧
      Tendsto w atTop (𝓝 b) := by
    obtain ⟨w, h1, h2, h3⟩ := exists_seq_strictMono_tendsto b
    exact ⟨w, h1.monotone, h2, h3⟩
  refine Measure.ext_of_Ioc _ _ fun s t _ ↦ ?_
  rw [Measure.restrict_apply measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc]
  have hU : Ioc s t ∩ Ioo a b = ⋃ n, Ioc (s ⊔ a) (t ⊓ w n) := by
    ext y
    simp only [mem_inter_iff, mem_Ioc, mem_Ioo, mem_iUnion, sup_lt_iff, le_inf_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      obtain ⟨n, hn⟩ := (hwt.eventually_const_le h4).exists
      exact ⟨n, ⟨h1, h3⟩, h2, hn⟩
    · rintro ⟨n, ⟨h1, h3⟩, h2, hn⟩
      exact ⟨⟨h1, h2⟩, h3, hn.trans_lt (hwlt n)⟩
  have hm : Monotone fun n ↦ Ioc (s ⊔ a) (t ⊓ w n) := fun i j hij ↦
    Ioc_subset_Ioc_right (inf_le_inf_left _ (hwm hij))
  rw [hU, hm.measure_iUnion, hm.measure_iUnion]
  exact iSup_congr fun n ↦ hIoc _ _ le_sup_right (inf_le_right.trans_lt (hwlt n))

end MathFinLib
