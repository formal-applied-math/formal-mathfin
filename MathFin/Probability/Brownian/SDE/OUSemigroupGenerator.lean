/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Probability.Brownian.SDE.OUSemigroup
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# The OU semigroup: its generator and the backward equation

The semigroup `ouSemigroup` of `OUSemigroup.lean` is the heat flow `feynmanU` taken at the
OU-intrinsic time `ouVar σ κ t` and started at the moving coordinate `e^{-κt}·x`. This file
differentiates it, in space and in time, for a bounded continuous payoff; reads the backward
equation `∂_t P_t f = L P_t f` as the heat equation `feynmanU_heat_equation` in moving
coordinates; and puts the generator on the payoff, `∂_t P_t f = P_t (Lf)`, so that the
generator commutes with its semigroup.

The generator is `Lf(y) = -κ·y·f'(y) + (σ²/2)·f''(y)` (`ouGenerator`); on polynomials it is
`ouGen κ σ` (`eval_ouGen_eq_ouGenerator`). The junk values are those of `OUSemigroup.lean`: the
statements below assume `0 < κ`, `0 < t` and, through the variance, `σ ≠ 0`.

## Main definitions

* `ouGenerator`: `Lf(y) = -κ·y·f'(y) + (σ²/2)·f''(y)`.

## Main results

* `hasDerivAt_ouSemigroup_id`, `hasDerivAt_ouSemigroup_sq`: the first two moments and their
  differential equations.
* `hasDerivAt_ouSemigroup_x`, `hasDerivAt_ouSemigroup_xx`, `hasDerivAt_ouSemigroup_t`: the
  space and time derivatives of `P_t f`, for bounded continuous `f` and `t > 0`.
* `ouSemigroup_backward_eq`: the backward equation `∂_t(P_t f)(x) = -κx·∂_x(P_t f)(x) +
  (σ²/2)·∂²_x(P_t f)(x)` (proposition 3.6).
* `ouSemigroup_tendsto_zero`: `P_t f(x) → f(x)` as `t → 0⁺` when `f` has a bounded derivative.
* `ouSemigroup_deriv_eq_generator`, `ouSemigroup_commute`: for `f ∈ C²_b` the time derivative is
  `P_t (Lf)(x)`, so the generator commutes with its semigroup.

## Scope

Not proved here: the generator as a limit, `(P_t f - f)/t → Lf`; Dynkin's formula in
expectation, `P_t f(x) - f(x) = ∫₀ᵗ P_s (Lf)(x) ds`; the moment ladder `d/dt 𝔼[Xⁿ] = -nκ·𝔼[Xⁿ] +
(σ²/2)·n(n-1)·𝔼[Xⁿ⁻²]` beyond its first two rungs (the monomials are unbounded, and the
derivative results assume a bounded payoff); and the `L²(π)` theory.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 3 (proposition 3.6
  and eq. (3.6), the backward equation), ch. 14 (calculation 14.4, eq. (14.2)).

## Tags

Ornstein–Uhlenbeck process, Markov semigroup, infinitesimal generator, backward equation,
moment ladder, Vasicek model, mean reversion, MSC 60J60, MSC 91G30, JEL E43
-/
@[expose] public section

namespace MathFin.OUSemigroup

open MeasureTheory ProbabilityTheory Polynomial Real FeynmanKacHeatEquation OUSpectral Filter
open scoped NNReal ENNReal Topology

/-! ### The derivatives of the first two rungs -/
/-- **The first ladder rung as a differential equation** (14.2's `m₁` line): the mean of the OU
flow satisfies `d/dt P_t(id) = -κ · P_t(id)` — it decays at `κ`, the slowest relaxation rate of
the ladder. -/
theorem hasDerivAt_ouSemigroup_id {σ κ x : ℝ} (hσ : σ ≠ 0) (hκ : 0 < κ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ ouSemigroup (fun y ↦ y) σ κ s x)
      (-(κ * Real.exp (-(κ * t)) * x)) t := by
  have hu : HasDerivAt (fun s : ℝ ↦ Real.exp (-(κ * s)) * x)
    (-(κ * Real.exp (-(κ * t)) * x)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ -(κ * s)) (-κ) t := by
      simpa using (hasDerivAt_id t).const_mul (-κ)
    have h2 := ((Real.hasDerivAt_exp (-(κ * t))).comp t h1).mul
      (hasDerivAt_const (c := x) (x := t))
    simp only [Function.comp_def] at h2
    convert h2 using 1
    ring
  refine HasDerivAt.congr_of_eventuallyEq hu
    (Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht)
      (fun s hs ↦ ouSemigroup_id_eq hσ hκ (Set.mem_Ioi.mp hs)))

/-- The OU variance moves at `σ²e^{-2κt}`: `d/dt ouVar σ κ t = σ²·e^{-2κt}`. -/
private lemma hasDerivAt_ouVar {σ κ : ℝ} (hκ : κ ≠ 0) {t : ℝ} :
    HasDerivAt (fun s : ℝ ↦ ouVar σ κ s) (σ ^ 2 * Real.exp (-(2 * κ * t))) t := by
  unfold ouVar ouHeatTime
  have h3 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(2 * κ * s)))
      (-(2 * κ) * Real.exp (-(2 * κ * t))) t := by
    have h4 : HasDerivAt (fun s : ℝ ↦ -(2 * κ * s)) (-(2 * κ)) t := by
      simpa using (hasDerivAt_id t).const_mul (-(2 * κ))
    convert (Real.hasDerivAt_exp (-(2 * κ * t))).comp t h4 using 1
    · simp only [Function.comp_def]
    · ring
  have h5 : HasDerivAt (fun s : ℝ ↦ (1 - Real.exp (-(2 * κ * s))) / (2 * κ))
      (Real.exp (-(2 * κ * t))) t := by
    have h6 := ((hasDerivAt_const (c := (1 : ℝ)) (x := t)).sub h3).div_const (2 * κ)
    have hval : ((0 : ℝ) - -(2 * κ) * Real.exp (-(2 * κ * t))) / (2 * κ)
        = Real.exp (-(2 * κ * t)) := by
      field_simp
      ring
    rw [hval] at h6
    exact h6
  exact h5.const_mul (σ ^ 2)

/-- **The second ladder rung as a differential equation** (14.2's `m₂` line):
`d/dt P_t(y²) = -2κ · P_t(y²) + σ²` — the second moment decays at `2κ` (rung `n` of the ladder
relaxes at `κn`) under the constant forcing `σ²` that becomes the stationary variance
`σ²/(2κ)`. -/
theorem hasDerivAt_ouSemigroup_sq {σ κ x : ℝ} (hσ : σ ≠ 0) (hκ : 0 < κ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ ouSemigroup (fun y ↦ y ^ 2) σ κ s x)
      (-(2 * κ) * ((Real.exp (-(κ * t)) * x) ^ 2 + ouVar σ κ t) + σ ^ 2) t := by
  have hu : HasDerivAt (fun s : ℝ ↦ Real.exp (-(κ * s)) * x)
    (-(κ * Real.exp (-(κ * t)) * x)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ -(κ * s)) (-κ) t := by
      simpa using (hasDerivAt_id t).const_mul (-κ)
    have h2 := ((Real.hasDerivAt_exp (-(κ * t))).comp t h1).mul
      (hasDerivAt_const (c := x) (x := t))
    simp only [Function.comp_def] at h2
    convert h2 using 1
    ring
  have hsq : HasDerivAt (fun s : ℝ ↦ (Real.exp (-(κ * s)) * x) ^ 2)
      (-(2 * κ) * (Real.exp (-(κ * t)) * x) ^ 2) t := by
    convert hu.pow 2 using 1
    ring
  have hv := hasDerivAt_ouVar (σ := σ) (κ := κ) hκ.ne' (t := t)
  have hval : (-(2 * κ) * (Real.exp (-(κ * t)) * x) ^ 2 + σ ^ 2 * Real.exp (-(2 * κ * t)))
      = -(2 * κ) * ((Real.exp (-(κ * t)) * x) ^ 2 + ouVar σ κ t) + σ ^ 2 := by
    unfold ouVar ouHeatTime
    field_simp
    ring
  have hsum := hsq.add hv
  rw [hval] at hsum
  exact hsum.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht)
    (fun s hs ↦ ouSemigroup_sq_eq hσ hκ (Set.mem_Ioi.mp hs)))

/-! ### Space derivatives of the semigroup -/

/-- A bounded payoff times the shifted heat kernel is integrable (`v > 0`). -/
private lemma integrable_bdd_mul_shift {f : ℝ → ℝ} (hfc : Continuous f) {C : ℝ}
    (hf : ∀ z, |f z| ≤ C) {v x : ℝ} (hv : 0 < v) :
    Integrable (fun z ↦ f z * heatKernel v (z - x)) volume :=
  ((integrable_heatKernel hv).comp_sub_right x).bdd_mul hfc.aestronglyMeasurable
    (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hf z)

/-- The second moment of the shifted heat kernel is integrable (`v > 0`). -/
private lemma integrable_sq_shift {v x : ℝ} (hv : 0 < v) :
    Integrable (fun z ↦ (z - x) ^ 2 * heatKernel v (z - x)) volume :=
  (integrable_sq_mul_heatKernel hv).comp_sub_right x

/-- The shifted heat kernel is continuous. -/
private lemma continuous_heatKernel_shift {v x : ℝ} :
    Continuous (fun z ↦ heatKernel v (z - x)) :=
  (continuous_heatKernel v).comp (continuous_id.sub continuous_const)

/-- Measurability of the first-derivative integrand. -/
private lemma measurable_dK {f : ℝ → ℝ} (hfc : Continuous f) {v x : ℝ} :
    AEStronglyMeasurable (fun z ↦ f z * ((z - x) / v * heatKernel v (z - x))) volume :=
  (hfc.mul (((continuous_id.sub continuous_const).div_const v).mul
    continuous_heatKernel_shift)).aestronglyMeasurable

/-- The first-derivative integrand `h z·((z − x)/v)·K(v, z − x)` is integrable for a bounded
payoff (`v > 0`). -/
private lemma integrable_dK_shift {f : ℝ → ℝ} (hfc : Continuous f) {C : ℝ} (hf : ∀ z, |f z| ≤ C)
    {v x : ℝ} (hv : 0 < v) :
    Integrable (fun z ↦ f z * ((z - x) / v * heatKernel v (z - x))) volume := by
  have hC : (0 : ℝ) ≤ C := (abs_nonneg (f 0)).trans (hf 0)
  refine ((((integrable_sq_shift (x := x) hv).add
      (((integrable_heatKernel hv).comp_sub_right x).const_mul 1)).const_mul C).const_mul
        (1 / v)).mono' (measurable_dK hfc) (Filter.Eventually.of_forall fun z ↦ ?_)
  have hKnn : 0 ≤ heatKernel v (z - x) := heatKernel_nonneg hv _
  have hsq : |z - x| ≤ (z - x) ^ 2 + 1 := by
    nlinarith [sq_nonneg (|z - x| - 1), sq_abs (z - x), abs_nonneg (z - x)]
  rw [show ‖f z * ((z - x) / v * heatKernel v (z - x))‖
      = 1 / v * (|f z| * (|z - x| * heatKernel v (z - x))) from by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_nonneg hKnn, abs_of_nonneg hv.le]
    ring]
  calc 1 / v * (|f z| * (|z - x| * heatKernel v (z - x)))
      ≤ 1 / v * (C * (|z - x| * heatKernel v (z - x))) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hf z) (mul_nonneg (abs_nonneg _) hKnn)) (by positivity)
    _ ≤ 1 / v * (C * (((z - x) ^ 2 + 1) * heatKernel v (z - x))) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hsq hKnn) hC)
          (by positivity)
    _ = (1 / v) * (C * ((z - x) ^ 2 * heatKernel v (z - x)
        + 1 * heatKernel v (z - x))) := by ring

/-- **Space derivative of the heat flow for a bounded payoff.** For `h` continuous with
`|h| ≤ C` and `t > 0`, `x' ↦ feynmanU h t x'` is differentiable with derivative
`∫ z, h z·((z − x)/t)·K(t, z − x)`: the bounded-payoff counterpart of `hasDerivAt_feynmanU_x`,
which assumes the one-sided bound `|h z| ≤ eᶻ`. The derivative falls on the kernel. -/
private theorem hasDerivAt_feynmanU_x_bdd {t : ℝ} (ht : 0 < t) {h : ℝ → ℝ} (hhc : Continuous h)
    {C : ℝ} (hh : ∀ z, |h z| ≤ C) (x : ℝ) :
    HasDerivAt (fun x' ↦ feynmanU h t x')
      (∫ z, h z * ((z - x) / t * heatKernel t (z - x)) ∂volume) x := by
  change HasDerivAt (fun x' ↦ ∫ z, h z * heatKernel t (z - x') ∂volume)
      (∫ z, h z * ((z - x) / t * heatKernel t (z - x)) ∂volume) x
  have h2t : (0 : ℝ) < 2 * t := by positivity
  have hC : (0 : ℝ) ≤ C := (abs_nonneg (h 0)).trans (hh 0)
  refine hasDerivAt_integral_mul_kernelFamily (φ := fun x' z ↦ heatKernel t (z - x'))
    (φ' := fun x' z ↦ (z - x') / t * heatKernel t (z - x'))
    (p₀ := x) (r := 1) hhc (by norm_num)
    (fun _ ↦ continuous_heatKernel_shift)
    (((continuous_id.sub continuous_const).div_const t).mul continuous_heatKernel_shift)
    (integrable_bdd_mul_shift hhc hh ht)
    ((((integrable_sq_shift (x := x) h2t).add
        (((integrable_heatKernel h2t).comp_sub_right x).const_mul 2)).const_mul C).const_mul
      (Real.sqrt 2 * Real.exp (1 / (2 * t)) / t))
    ?_ (fun z x' _ ↦ hasDerivAt_heatKernel_x ht z x')
  · refine Filter.Eventually.of_forall fun z x' hx' ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq] at hx'
    have hKsnn : 0 ≤ heatKernel t (z - x') := heatKernel_nonneg ht _
    have hKshift : heatKernel t (z - x')
        ≤ Real.sqrt 2 * Real.exp (1 / (2 * t)) * heatKernel (2 * t) (z - x) := by
      simpa [one_pow] using heatKernel_shift_le ht hx' z
    have htri : |z - x'| ≤ |z - x| + |x - x'| := by
      have hsplit : z - x' = (z - x) + (x - x') := by ring
      rw [hsplit]; exact abs_add_le _ _
    have hxx : |x - x'| ≤ 1 := by rw [abs_sub_comm]; linarith [hx']
    have habs2 : |z - x'| ≤ (z - x) ^ 2 + 2 := by
      have hsq : |z - x| ≤ (z - x) ^ 2 + 1 := by
        nlinarith [sq_nonneg (|z - x| - 1), sq_abs (z - x), abs_nonneg (z - x)]
      linarith
    have hsq : (0 : ℝ) ≤ (z - x) ^ 2 + 2 := by positivity
    rw [show ‖h z * ((z - x') / t * heatKernel t (z - x'))‖
        = 1 / t * (|h z| * (|z - x'| * heatKernel t (z - x'))) from by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_nonneg hKsnn, abs_of_nonneg ht.le]
      ring]
    calc 1 / t * (|h z| * (|z - x'| * heatKernel t (z - x')))
        ≤ 1 / t * (C * (|z - x'| * heatKernel t (z - x'))) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hh z) (mul_nonneg (abs_nonneg _) hKsnn)) (by positivity)
      _ ≤ 1 / t * (C * (((z - x) ^ 2 + 2) * heatKernel t (z - x'))) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right habs2 hKsnn) hC)
            (by positivity)
      _ ≤ 1 / t * (C * (((z - x) ^ 2 + 2)
          * (Real.sqrt 2 * Real.exp (1 / (2 * t)) * heatKernel (2 * t) (z - x)))) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hKshift hsq) hC)
            (by positivity)
      _ = (Real.sqrt 2 * Real.exp (1 / (2 * t)) / t)
          * (C * ((z - x) ^ 2 * heatKernel (2 * t) (z - x)
              + 2 * heatKernel (2 * t) (z - x))) := by ring

/-- The time-derivative integrand `h z·K(v, z − w)·((z − w)² − v)/(2v²)` is integrable for a
bounded payoff (`v > 0`). -/
private lemma integrable_tK_shift {f : ℝ → ℝ} (hfc : Continuous f) {C : ℝ} (hf : ∀ z, |f z| ≤ C)
    {v w : ℝ} (hv : 0 < v) :
    Integrable (fun z ↦ f z * (heatKernel v (z - w) * ((z - w) ^ 2 - v) / (2 * v ^ 2))) volume := by
  have hC : (0 : ℝ) ≤ C := (abs_nonneg (f 0)).trans (hf 0)
  have hk : Continuous (fun z ↦ heatKernel v (z - w)) := continuous_heatKernel_shift
  have hq : Continuous (fun z ↦ (z - w) ^ 2 - v) :=
    ((continuous_id.sub continuous_const).pow 2).sub continuous_const
  have hmeas : AEStronglyMeasurable
      (fun z ↦ f z * (heatKernel v (z - w) * ((z - w) ^ 2 - v) / (2 * v ^ 2))) volume :=
    (hfc.mul ((hk.mul hq).div_const (2 * v ^ 2))).aestronglyMeasurable
  refine ((((integrable_sq_shift (x := w) hv).add
      (((integrable_heatKernel hv).comp_sub_right w).const_mul v)).const_mul C).const_mul
        (1 / (2 * v ^ 2))).mono' hmeas (Filter.Eventually.of_forall fun z ↦ ?_)
  have hKnn : 0 ≤ heatKernel v (z - w) := heatKernel_nonneg hv _
  have hab : |(z - w) ^ 2 - v| ≤ (z - w) ^ 2 + v := by
    rw [abs_le]; constructor <;> linarith [sq_nonneg (z - w)]
  rw [show ‖f z * (heatKernel v (z - w) * ((z - w) ^ 2 - v) / (2 * v ^ 2))‖
      = (1 / (2 * v ^ 2)) * (|f z| * (heatKernel v (z - w) * |(z - w) ^ 2 - v|)) from by
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_of_nonneg hKnn,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * v ^ 2)]
    ring]
  calc (1 / (2 * v ^ 2)) * (|f z| * (heatKernel v (z - w) * |(z - w) ^ 2 - v|))
      ≤ (1 / (2 * v ^ 2)) * (C * (heatKernel v (z - w) * |(z - w) ^ 2 - v|)) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hf z) (mul_nonneg hKnn (abs_nonneg _))) (by positivity)
    _ ≤ (1 / (2 * v ^ 2)) * (C * (heatKernel v (z - w) * ((z - w) ^ 2 + v))) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hab hKnn) hC)
          (by positivity)
    _ = (1 / (2 * v ^ 2)) * (C * ((z - w) ^ 2 * heatKernel v (z - w)
        + v * heatKernel v (z - w))) := by ring

/-- **Second space derivative of the heat flow for a bounded payoff.** For `h` continuous
with `|h| ≤ C` and `t > 0`, the first-derivative integral is differentiable with derivative
`∫ z, h z·K(t, z − x)·((z − x)² − t)/t²`: the bounded-payoff counterpart of
`hasDerivAt_feynmanU_xx`. -/
private theorem hasDerivAt_feynmanU_xx_bdd {t : ℝ} (ht : 0 < t) {h : ℝ → ℝ} (hhc : Continuous h)
    {C : ℝ} (hh : ∀ z, |h z| ≤ C) (x : ℝ) :
    HasDerivAt (fun x' ↦ ∫ z, h z * ((z - x') / t * heatKernel t (z - x')) ∂volume)
      (∫ z, h z * (heatKernel t (z - x) * ((z - x) ^ 2 - t) / t ^ 2) ∂volume) x := by
  have h2t : (0 : ℝ) < 2 * t := by positivity
  have hC : (0 : ℝ) ≤ C := (abs_nonneg (h 0)).trans (hh 0)
  refine hasDerivAt_integral_mul_kernelFamily
    (φ := fun x' z ↦ (z - x') / t * heatKernel t (z - x'))
    (φ' := fun x' z ↦ heatKernel t (z - x') * ((z - x') ^ 2 - t) / t ^ 2)
    (p₀ := x) (r := 1) hhc (by norm_num)
    (fun _ ↦ ((continuous_id.sub continuous_const).div_const t).mul
      continuous_heatKernel_shift)
    ((continuous_heatKernel_shift (x := x)).mul
        (((continuous_id.sub continuous_const).pow 2).sub continuous_const) |>.div_const
      (t ^ 2))
    (integrable_dK_shift hhc hh ht)
    ((((integrable_sq_shift (x := x) h2t).add
        (((integrable_heatKernel h2t).comp_sub_right x).const_mul (3 + t))).const_mul C).const_mul
      (3 * Real.sqrt 2 * Real.exp (1 / (2 * t)) / t ^ 2))
    ?_ (fun z x' _ ↦ hasDerivAt_heatKernel_x_x ht z x')
  · refine Filter.Eventually.of_forall fun z x' hx' ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq] at hx'
    have hKsnn : 0 ≤ heatKernel t (z - x') := heatKernel_nonneg ht _
    have hKshift : heatKernel t (z - x')
        ≤ Real.sqrt 2 * Real.exp (1 / (2 * t)) * heatKernel (2 * t) (z - x) := by
      simpa [one_pow] using heatKernel_shift_le ht hx' z
    have hb : (x - x') ^ 2 ≤ 1 := by
      have hxx : |x - x'| ≤ 1 := by rw [abs_sub_comm]; linarith [hx']
      nlinarith [sq_abs (x - x'), hxx, abs_nonneg (x - x')]
    have habs2 : |(z - x') ^ 2 - t| ≤ 3 * ((z - x) ^ 2 + (3 + t)) := by
      rw [abs_le]
      refine ⟨?_, ?_⟩ <;>
        nlinarith [sq_nonneg (z - x), sq_nonneg (z - 2 * x + x'),
          sq_nonneg (2 * (z - x) + (x - x')), hb, ht.le, sq_nonneg (z - x')]
    have hP : (0 : ℝ) ≤ 3 * ((z - x) ^ 2 + (3 + t)) := by positivity
    rw [show ‖h z * (heatKernel t (z - x') * ((z - x') ^ 2 - t) / t ^ 2)‖
        = 1 / t ^ 2 * (|h z| * (heatKernel t (z - x') * |(z - x') ^ 2 - t|)) from by
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_of_nonneg hKsnn,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ t ^ 2)]
      ring]
    calc 1 / t ^ 2 * (|h z| * (heatKernel t (z - x') * |(z - x') ^ 2 - t|))
        ≤ 1 / t ^ 2 * (C * (heatKernel t (z - x') * |(z - x') ^ 2 - t|)) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hh z) (mul_nonneg hKsnn (abs_nonneg _)))
            (by positivity)
      _ ≤ 1 / t ^ 2 * (C * (heatKernel t (z - x') * (3 * ((z - x) ^ 2 + (3 + t))))) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left habs2 hKsnn) hC)
            (by positivity)
      _ ≤ 1 / t ^ 2 * (C * ((Real.sqrt 2 * Real.exp (1 / (2 * t)) * heatKernel (2 * t) (z - x))
            * (3 * ((z - x) ^ 2 + (3 + t))))) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hKshift hP) hC)
            (by positivity)
      _ = (3 * Real.sqrt 2 * Real.exp (1 / (2 * t)) / t ^ 2)
          * (C * ((z - x) ^ 2 * heatKernel (2 * t) (z - x)
              + (3 + t) * heatKernel (2 * t) (z - x))) := by ring

/-- **Space derivative of the OU semigroup.** For `f` continuous with `|f| ≤ C`, `σ ≠ 0`,
`0 < κ` and `t > 0`, `P_t f` is differentiable in the start point, with
`∂_x(P_t f)(x) = e^{-κt}·∫ z, f z·((z − m)/v)·K(v, z − m)` for `v = ouVar σ κ t`,
`m = e^{-κt}·x`: the chain rule through the moving coordinate, on top of the kernel
derivative. -/
theorem hasDerivAt_ouSemigroup_x {f : ℝ → ℝ} (hfc : Continuous f) {C : ℝ} (hf : ∀ z, |f z| ≤ C)
    {σ κ t x : ℝ} (hσ : σ ≠ 0) (hκ : 0 < κ) (ht : 0 < t) :
    HasDerivAt (fun x' ↦ ouSemigroup f σ κ t x')
      (Real.exp (-(κ * t)) * ∫ z, f z * ((z - Real.exp (-(κ * t)) * x) / ouVar σ κ t
        * heatKernel (ouVar σ κ t) (z - Real.exp (-(κ * t)) * x)) ∂volume) x := by
  have hv : 0 < ouVar σ κ t := ouVar_pos hσ hκ ht
  have hscale : HasDerivAt (fun x' : ℝ ↦ Real.exp (-(κ * t)) * x') (Real.exp (-(κ * t))) x := by
    simpa using (hasDerivAt_id x).const_mul (Real.exp (-(κ * t)))
  have h := (hasDerivAt_feynmanU_x_bdd hv hfc hf (Real.exp (-(κ * t)) * x)).comp x hscale
  simp only [ouSemigroup, ite_eq_right ht.ne']
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x' ↦ rfl) |>.congr_deriv (by ring)

/-- **Second space derivative of the OU semigroup.** For `f` continuous with `|f| ≤ C`,
`σ ≠ 0`, `0 < κ` and `t > 0`, the first-derivative integral is differentiable in the start
point, with `∂²_x(P_t f)(x) = e^{-2κt}·∫ z, f z·K(v, z − m)·((z − m)² − v)/v²`. -/
theorem hasDerivAt_ouSemigroup_xx {f : ℝ → ℝ} (hfc : Continuous f) {C : ℝ} (hf : ∀ z, |f z| ≤ C)
    {σ κ t x : ℝ} (hσ : σ ≠ 0) (hκ : 0 < κ) (ht : 0 < t) :
    HasDerivAt (fun x' ↦ Real.exp (-(κ * t)) * ∫ z, f z * ((z - Real.exp (-(κ * t)) * x')
        / ouVar σ κ t * heatKernel (ouVar σ κ t) (z - Real.exp (-(κ * t)) * x')) ∂volume)
      (Real.exp (-(κ * t)) * (Real.exp (-(κ * t)) * ∫ z, f z * (heatKernel (ouVar σ κ t)
        (z - Real.exp (-(κ * t)) * x) * ((z - Real.exp (-(κ * t)) * x) ^ 2 - ouVar σ κ t)
        / ouVar σ κ t ^ 2) ∂volume)) x := by
  have hv : 0 < ouVar σ κ t := ouVar_pos hσ hκ ht
  have hscale : HasDerivAt (fun x' : ℝ ↦ Real.exp (-(κ * t)) * x') (Real.exp (-(κ * t))) x := by
    simpa using (hasDerivAt_id x).const_mul (Real.exp (-(κ * t)))
  have h := (hasDerivAt_feynmanU_xx_bdd hv hfc hf (Real.exp (-(κ * t)) * x)).comp x hscale
  exact ((h.const_mul (Real.exp (-(κ * t)))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x' ↦ rfl)).congr_deriv (by ring)
/-! ### The time derivative and the backward equation (proposition 3.6, eq. (3.6)) -/

/-- **The two kernel-derivative integrals combine into one integral.** -/
private lemma integral_split_tK {f : ℝ → ℝ} (hfc : Continuous f) {C : ℝ} (hf : ∀ z, |f z| ≤ C)
    {σ κ t x : ℝ} (hv : 0 < ouVar σ κ t) :
    σ ^ 2 * Real.exp (-(2 * κ * t)) * (∫ z, f z * (heatKernel (ouVar σ κ t)
        (z - Real.exp (-(κ * t)) * x) * ((z - Real.exp (-(κ * t)) * x) ^ 2
        - ouVar σ κ t) / (2 * ouVar σ κ t ^ 2)) ∂volume)
      + (-(κ * Real.exp (-(κ * t)) * x)) * (∫ z, f z * ((z - Real.exp (-(κ * t)) * x)
        / ouVar σ κ t * heatKernel (ouVar σ κ t) (z - Real.exp (-(κ * t)) * x)) ∂volume)
      = ∫ z, f z * (σ ^ 2 * Real.exp (-(2 * κ * t)) * (heatKernel (ouVar σ κ t)
          (z - Real.exp (-(κ * t)) * x) * ((z - Real.exp (-(κ * t)) * x) ^ 2
          - ouVar σ κ t) / (2 * ouVar σ κ t ^ 2))
        + (-(κ * Real.exp (-(κ * t)) * x)) * ((z - Real.exp (-(κ * t)) * x)
          / ouVar σ κ t * heatKernel (ouVar σ κ t) (z - Real.exp (-(κ * t)) * x))) ∂volume := by
  have h1 : Integrable (fun z ↦ σ ^ 2 * Real.exp (-(2 * κ * t)) * (f z * (heatKernel (ouVar σ κ t)
        (z - Real.exp (-(κ * t)) * x) * ((z - Real.exp (-(κ * t)) * x) ^ 2
        - ouVar σ κ t) / (2 * ouVar σ κ t ^ 2)))) volume :=
    (integrable_tK_shift hfc hf hv).const_mul _
  have h2 : Integrable (fun z ↦ (-(κ * Real.exp (-(κ * t)) * x)) * (f z * ((z
        - Real.exp (-(κ * t)) * x) / ouVar σ κ t
        * heatKernel (ouVar σ κ t) (z - Real.exp (-(κ * t)) * x)))) volume :=
    (integrable_dK_shift hfc hf hv).const_mul _
  calc σ ^ 2 * Real.exp (-(2 * κ * t)) * (∫ z, f z * (heatKernel (ouVar σ κ t)
          (z - Real.exp (-(κ * t)) * x) * ((z - Real.exp (-(κ * t)) * x) ^ 2
          - ouVar σ κ t) / (2 * ouVar σ κ t ^ 2)) ∂volume)
        + (-(κ * Real.exp (-(κ * t)) * x)) * (∫ z, f z * ((z - Real.exp (-(κ * t)) * x)
          / ouVar σ κ t * heatKernel (ouVar σ κ t) (z - Real.exp (-(κ * t)) * x)) ∂volume)
        = (∫ z, σ ^ 2 * Real.exp (-(2 * κ * t)) * (f z * (heatKernel (ouVar σ κ t)
            (z - Real.exp (-(κ * t)) * x) * ((z - Real.exp (-(κ * t)) * x) ^ 2
            - ouVar σ κ t) / (2 * ouVar σ κ t ^ 2))) ∂volume)
          + (∫ z, (-(κ * Real.exp (-(κ * t)) * x)) * (f z * ((z - Real.exp (-(κ * t)) * x)
            / ouVar σ κ t * heatKernel (ouVar σ κ t) (z - Real.exp (-(κ * t)) * x))) ∂volume) := by
          rw [integral_const_mul, integral_const_mul]
      _ = ∫ z, (σ ^ 2 * Real.exp (-(2 * κ * t)) * (f z * (heatKernel (ouVar σ κ t)
            (z - Real.exp (-(κ * t)) * x) * ((z - Real.exp (-(κ * t)) * x) ^ 2
            - ouVar σ κ t) / (2 * ouVar σ κ t ^ 2)))
          + (-(κ * Real.exp (-(κ * t)) * x)) * (f z * ((z - Real.exp (-(κ * t)) * x)
            / ouVar σ κ t * heatKernel (ouVar σ κ t) (z - Real.exp (-(κ * t)) * x)))) ∂volume :=
        (integral_add h1 h2).symm
      _ = ∫ z, f z * (σ ^ 2 * Real.exp (-(2 * κ * t)) * (heatKernel (ouVar σ κ t)
          (z - Real.exp (-(κ * t)) * x) * ((z - Real.exp (-(κ * t)) * x) ^ 2
          - ouVar σ κ t) / (2 * ouVar σ κ t ^ 2))
          + (-(κ * Real.exp (-(κ * t)) * x)) * ((z - Real.exp (-(κ * t)) * x)
            / ouVar σ κ t * heatKernel (ouVar σ κ t) (z - Real.exp (-(κ * t)) * x))) ∂volume := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
        ring


/-- The OU variance is increasing in `t` (for `0 < κ`). -/
private lemma ouVar_mono_le {σ κ s t : ℝ} (hκ : 0 < κ) (hst : s ≤ t) :
    ouVar σ κ s ≤ ouVar σ κ t := by
  have hκ2 : 2 * κ * s ≤ 2 * κ * t := mul_le_mul_of_nonneg_left hst (by positivity)
  have hexp : Real.exp (-(2 * κ * t)) ≤ Real.exp (-(2 * κ * s)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hs : (1 - Real.exp (-(2 * κ * s))) / (2 * κ) ≤ (1 - Real.exp (-(2 * κ * t))) / (2 * κ) :=
    (div_le_div_iff₀ (by linarith) (by linarith)).2
      (mul_le_mul_of_nonneg_right
        (show (1:ℝ) - Real.exp (-(2 * κ * s)) ≤ 1 - Real.exp (-(2 * κ * t)) from by linarith)
        (by positivity))
  unfold ouVar ouHeatTime
  exact mul_le_mul_of_nonneg_left hs (by positivity)

/-- The OU variance is strictly increasing in `t` (for `σ ≠ 0`, `0 < κ`). -/
private lemma ouVar_mono_lt {σ κ s t : ℝ} (hσ : σ ≠ 0) (hκ : 0 < κ) (hst : s < t) :
    ouVar σ κ s < ouVar σ κ t := by
  have hκ2 : 2 * κ * s < 2 * κ * t := mul_lt_mul_of_pos_left hst (by positivity)
  have hexp : Real.exp (-(2 * κ * t)) < Real.exp (-(2 * κ * s)) :=
    Real.exp_lt_exp.mpr (by linarith)
  have hs : (1 - Real.exp (-(2 * κ * s))) / (2 * κ) < (1 - Real.exp (-(2 * κ * t))) / (2 * κ) :=
    (div_lt_div_iff₀ (by linarith) (by linarith)).2
      (mul_lt_mul_of_pos_right
        (show (1:ℝ) - Real.exp (-(2 * κ * s)) < 1 - Real.exp (-(2 * κ * t)) from by linarith)
        (by positivity))
  unfold ouVar ouHeatTime
  exact mul_lt_mul_of_pos_left hs (sq_pos_of_ne_zero hσ)

/-- **The time-derivative of the OU semigroup.** For `f` continuous with `|f| ≤ C`, `σ ≠ 0`,
`0 < κ` and `t > 0`, the map `s ↦ P_s f(x)` is differentiable at `t`, with
`d(P_t f)(x)/dt = σ²e^{-2κt}·I_t + (-κ·e^{-κt}·x)·I_x` for
`I_t = ∫ z, f z·K(v, z-m)·((z-m)²-v)/(2v²)` and `I_x = ∫ z, f z·((z-m)/v)·K(v, z-m)`,
where `v = ouVar σ κ t` and `m = e^{-κt}·x`: the curve `s ↦ (ouVar σ κ s, e^{-κs}·x)` is
differentiated under the integral, dominated uniformly on a time-neighbourhood of `t`. -/
theorem hasDerivAt_ouSemigroup_t {f : ℝ → ℝ} (hfc : Continuous f) {C : ℝ} (hf : ∀ z, |f z| ≤ C)
    {σ κ t x : ℝ} (hσ : σ ≠ 0) (hκ : 0 < κ) (ht : 0 < t) :
    HasDerivAt (fun s ↦ ouSemigroup f σ κ s x)
      (σ ^ 2 * Real.exp (-(2 * κ * t)) * ∫ z, f z * (heatKernel (ouVar σ κ t)
            (z - Real.exp (-(κ * t)) * x) * ((z - Real.exp (-(κ * t)) * x) ^ 2
            - ouVar σ κ t) / (2 * ouVar σ κ t ^ 2)) ∂volume
        + (-(κ * Real.exp (-(κ * t)) * x)) * ∫ z, f z * ((z - Real.exp (-(κ * t)) * x)
            / ouVar σ κ t * heatKernel (ouVar σ κ t) (z - Real.exp (-(κ * t)) * x)) ∂volume) t := by
  have hC : (0 : ℝ) ≤ C := (abs_nonneg (f 0)).trans (hf 0)
  have hκ0 : κ ≠ 0 := hκ.ne'
  have hvt : 0 < ouVar σ κ t := ouVar_pos hσ hκ ht
  have hv2 : 0 < ouVar σ κ (t / 2) := ouVar_pos hσ hκ (by linarith)
  obtain ⟨v₀, hv₀def⟩ : ∃ v₀, v₀ = 2 * ouVar σ κ (t / 2) := ⟨_, rfl⟩
  have hv0 : 0 < v₀ := by rw [hv₀def]; positivity
  have h3v0 : 0 < 3 * v₀ := by positivity
  obtain ⟨w₀, hw₀def⟩ : ∃ w₀, w₀ = Real.exp (-(κ * t)) * x := ⟨_, rfl⟩
  obtain ⟨d, hddef⟩ : ∃ d, d = |x| * Real.exp (-(κ * t / 2)) + 1 := ⟨_, rfl⟩
  have hd0 : 0 < d := by rw [hddef]; positivity
  obtain ⟨VDB, hVDBdef⟩ : ∃ VDB, VDB = σ ^ 2 * Real.exp (-(κ * t)) := ⟨_, rfl⟩
  have hVDB0 : 0 < VDB := by
    rw [hVDBdef]; exact mul_pos (sq_pos_of_ne_zero hσ) (Real.exp_pos _)
  obtain ⟨WDB, hWDBdef⟩ : ∃ WDB, WDB = κ * |x| * Real.exp (-(κ * t / 2)) := ⟨_, rfl⟩
  have hWDB0 : 0 ≤ WDB := by rw [hWDBdef]; positivity
  obtain ⟨A1, hA1def⟩ : ∃ A1, A1 = 4 * VDB / v₀ ^ 2 + 2 * WDB / v₀ := ⟨_, rfl⟩
  obtain ⟨E, hEdef⟩ : ∃ E, E = VDB * (4 * d ^ 2 + 3 * v₀) / v₀ ^ 2
      + 2 * WDB * (1 + d) / v₀ := ⟨_, rfl⟩
  -- on the time-ball, the moving centre stays within `d` of its base point `w₀`
  have hcenter : ∀ s ∈ Metric.ball t (t / 2), |Real.exp (-(κ * s)) * x - w₀| < d := by
    intro s hs
    rw [hw₀def, hddef]
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    have hκs : κ * t / 2 < κ * s := by
      rw [mul_div_assoc]
      exact mul_lt_mul_of_pos_left (show (t : ℝ) / 2 < s from by linarith) hκ
    have hκt2 : κ * t / 2 < κ * t := div_lt_self (mul_pos hκ ht) (by norm_num)
    have hA : Real.exp (-(κ * s)) < Real.exp (-(κ * t / 2)) := Real.exp_lt_exp.mpr (by linarith)
    have hB : Real.exp (-(κ * t)) < Real.exp (-(κ * t / 2)) := Real.exp_lt_exp.mpr (by linarith)
    have hA0 : 0 ≤ Real.exp (-(κ * s)) := Real.exp_nonneg _
    have hB0 : 0 ≤ Real.exp (-(κ * t)) := Real.exp_nonneg _
    rw [show Real.exp (-(κ * s)) * x - Real.exp (-(κ * t)) * x
        = (Real.exp (-(κ * s)) - Real.exp (-(κ * t))) * x from by ring, abs_mul]
    have hdiff : |Real.exp (-(κ * s)) - Real.exp (-(κ * t))| < Real.exp (-(κ * t / 2)) := by
      rw [abs_lt]; constructor <;> linarith
    calc |Real.exp (-(κ * s)) - Real.exp (-(κ * t))| * |x|
        ≤ Real.exp (-(κ * t / 2)) * |x| :=
          mul_le_mul hdiff.le (le_refl |x|) (abs_nonneg _) (Real.exp_nonneg (-(κ * t / 2)))
      _ < |x| * Real.exp (-(κ * t / 2)) + 1 := by linarith
  have hKct : Continuous (fun z ↦ heatKernel (ouVar σ κ t) (z - Real.exp (-(κ * t)) * x)) :=
    continuous_heatKernel_shift
  have hkey := hasDerivAt_integral_mul_kernelFamily hfc (by positivity)
    (φ := fun s z ↦ heatKernel (ouVar σ κ s) (z - Real.exp (-(κ * s)) * x))
    (φ' := fun s z ↦ σ ^ 2 * Real.exp (-(2 * κ * s)) * (heatKernel (ouVar σ κ s)
          (z - Real.exp (-(κ * s)) * x) * ((z - Real.exp (-(κ * s)) * x) ^ 2
          - ouVar σ κ s) / (2 * ouVar σ κ s ^ 2))
        + (-(κ * Real.exp (-(κ * s)) * x)) * ((z - Real.exp (-(κ * s)) * x)
          / ouVar σ κ s * heatKernel (ouVar σ κ s) (z - Real.exp (-(κ * s)) * x)))
    (p₀ := t) (r := t / 2)
    (fun s ↦ continuous_heatKernel_shift (x := Real.exp (-(κ * s)) * x))
    (by fun_prop)
    (integrable_bdd_mul_shift hfc hf hvt)
    (((((((integrable_sq_shift (x := w₀) h3v0).const_mul A1).add
        (((integrable_heatKernel h3v0).comp_sub_right w₀).const_mul E)).const_mul C).const_mul
      (Real.sqrt 3 * (Real.sqrt 2 * Real.exp (d ^ 2 / (3 * v₀)))))))
    ?_ (fun z s hs ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
      have hu : HasDerivAt (fun s : ℝ ↦ Real.exp (-(κ * s)) * x)
        (-(κ * Real.exp (-(κ * s)) * x)) s := by
        have h1 : HasDerivAt (fun s : ℝ ↦ -(κ * s)) (-κ) s := by
          simpa using (hasDerivAt_id s).const_mul (-κ)
        have h2 := ((Real.hasDerivAt_exp (-(κ * s))).comp s h1).mul
          (hasDerivAt_const (c := x) (x := s))
        simp only [Function.comp_def] at h2
        convert h2 using 1
        ring
      exact hasDerivAt_heatKernel_comp (hasDerivAt_ouVar (σ := σ) (κ := κ) hκ0)
        hu (ouVar_pos hσ hκ (by linarith : (0 : ℝ) < s)) z)
  · have hval := integral_split_tK (x := x) hfc hf hvt
    rw [hval]
    refine hkey.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (show t / 2 < t by linarith)] with s hs
    have hspos : (0 : ℝ) < s := by linarith [Set.mem_Ioi.mp hs]
    rw [ouSemigroup, ite_eq_right (ne_of_gt hspos), feynmanU]
  · -- uniform domination on the time-ball
    refine Filter.Eventually.of_forall fun z s hs ↦ ?_
    have hsball := hs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    have hvs : 0 < ouVar σ κ s := ouVar_pos hσ hκ (by linarith [hs.2])
    have hmono : ouVar σ κ (t / 2) < ouVar σ κ s := ouVar_mono_lt hσ hκ (by linarith)
    have hvlo : v₀ / 2 < ouVar σ κ s := by
      rw [hv₀def]
      linarith
    have hvhi : ouVar σ κ s < 3 * v₀ / 2 := by
      have hle : ouVar σ κ s ≤ ouVar σ κ (3 * t / 2) := ouVar_mono_le hκ (by linarith)
      refine lt_of_le_of_lt hle ?_
      have hy0 : (0 : ℝ) < Real.exp (-(κ * t)) := Real.exp_pos _
      have hy1 : Real.exp (-(κ * t)) < 1 := by
        have := mul_pos hκ ht
        exact Real.exp_lt_one_iff.mpr (by linarith)
      have hfac : (1 - Real.exp (-(κ * t))) ^ 2 * (Real.exp (-(κ * t)) + 2) > 0 :=
        mul_pos (sq_pos_of_ne_zero (by linarith)) (by linarith)
      have h1 : (1 : ℝ) - Real.exp (-(κ * t)) ^ 3 < 3 * (1 - Real.exp (-(κ * t))) := by
        nlinarith [hfac]
      have hcub : Real.exp (-(2 * κ * (3 * t / 2))) = Real.exp (-(κ * t)) ^ 3 := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have hcub2 : Real.exp (-(2 * κ * (t / 2))) = Real.exp (-(κ * t)) := by congr 1; ring
      have ha : (0 : ℝ) < σ ^ 2 / (2 * κ) := div_pos (sq_pos_of_ne_zero hσ) (by linarith)
      have hlt : σ ^ 2 / (2 * κ) * (1 - Real.exp (-(κ * t)) ^ 3)
          < σ ^ 2 / (2 * κ) * (3 * (1 - Real.exp (-(κ * t)))) :=
        mul_lt_mul_of_pos_left h1 ha
      have h3 : 3 * (2 * ouVar σ κ (t / 2)) / 2 = 3 * ouVar σ κ (t / 2) := by ring
      rw [hv₀def, h3]
      unfold ouVar ouHeatTime
      rw [hcub, hcub2]
      convert hlt using 1 <;> ring
    have hKs : 0 ≤ heatKernel (ouVar σ κ s) (z - Real.exp (-(κ * s)) * x) :=
      heatKernel_nonneg hvs _
    have hVDBub : σ ^ 2 * Real.exp (-(2 * κ * s)) ≤ VDB := by
      rw [hVDBdef]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have h2 : t ≤ 2 * s := by linarith
      have hk2 : κ * t ≤ 2 * κ * s := by
        have := mul_le_mul_of_nonneg_left h2 hκ.le
        linarith
      linarith
    have hWDBub : κ * |x| * Real.exp (-(κ * s)) ≤ WDB := by
      rw [hWDBdef]
      have hks : κ * t / 2 ≤ κ * s := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (by linarith) hκ.le
      have hE : |x| * Real.exp (-(κ * s)) ≤ |x| * Real.exp (-(κ * t / 2)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (abs_nonneg x)
      calc κ * |x| * Real.exp (-(κ * s)) = κ * (|x| * Real.exp (-(κ * s))) := by ring
        _ ≤ κ * (|x| * Real.exp (-(κ * t / 2))) := mul_le_mul_of_nonneg_left hE hκ.le
        _ = κ * |x| * Real.exp (-(κ * t / 2)) := by ring
    have hloc := heatKernel_loc_le (v₀ := v₀) (v := ouVar σ κ s)
      (x := Real.exp (-(κ * s)) * x) (x₀ := w₀) (δ := d) hv0 hvlo hvhi (hcenter s hsball) z
    have hW : |(z - Real.exp (-(κ * s)) * x) - (z - w₀)| ≤ d := by
      rw [show z - Real.exp (-(κ * s)) * x - (z - w₀) = w₀ - Real.exp (-(κ * s)) * x from by
        ring, abs_sub_comm]
      exact (hcenter s hsball).le
    have hr1 := curve_sq_ratio_le (v₀ := v₀) (v := ouVar σ κ s)
      (W := z - Real.exp (-(κ * s)) * x) (W₀ := z - w₀) (d := d) hv0 hvlo hvhi hW hd0.le
    have hr2 := curve_abs_ratio_le (v₀ := v₀) (v := ouVar σ κ s)
      (W := z - Real.exp (-(κ * s)) * x) (W₀ := z - w₀) (d := d) hv0 hvlo hW hd0.le
    have hid : VDB * (2 * (2 * (z - w₀) ^ 2 + 2 * d ^ 2 + 3 * v₀ / 2) / v₀ ^ 2)
        + WDB * (2 * ((z - w₀) ^ 2 + 1 + d) / v₀) = A1 * (z - w₀) ^ 2 + E := by
      rw [hA1def, hEdef]
      field_simp [hv0.ne']
      ring
    rw [Real.norm_eq_abs, abs_mul]
    refine le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg (f z))) ?_
    have hn1 : |σ ^ 2 * Real.exp (-(2 * κ * s)) * (heatKernel (ouVar σ κ s)
          (z - Real.exp (-(κ * s)) * x) * ((z - Real.exp (-(κ * s)) * x) ^ 2
          - ouVar σ κ s) / (2 * ouVar σ κ s ^ 2))|
        = σ ^ 2 * Real.exp (-(2 * κ * s)) * (heatKernel (ouVar σ κ s)
            (z - Real.exp (-(κ * s)) * x) * (|(z - Real.exp (-(κ * s)) * x) ^ 2
            - ouVar σ κ s| / (2 * ouVar σ κ s ^ 2))) := by
      rw [abs_mul, abs_mul, abs_div, abs_mul, abs_of_nonneg (sq_nonneg σ),
        abs_of_nonneg (Real.exp_nonneg _), abs_of_nonneg hKs,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ouVar σ κ s ^ 2)]
      ring
    have hn2 : |(-(κ * Real.exp (-(κ * s)) * x)) * ((z - Real.exp (-(κ * s)) * x)
          / ouVar σ κ s * heatKernel (ouVar σ κ s) (z - Real.exp (-(κ * s)) * x))|
        = κ * |x| * Real.exp (-(κ * s)) * (|z - Real.exp (-(κ * s)) * x| / ouVar σ κ s
            * heatKernel (ouVar σ κ s) (z - Real.exp (-(κ * s)) * x)) := by
      rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_mul, abs_div, abs_of_nonneg hκ.le,
        abs_of_nonneg (Real.exp_nonneg _), abs_of_nonneg hvs.le, abs_of_nonneg hKs]
      ring
    rw [hn1, hn2]
    have hK3 : 0 ≤ heatKernel (3 * v₀) (z - w₀) := heatKernel_nonneg (by linarith) _
    have hCKnn : 0 ≤ Real.sqrt 3 * (Real.sqrt 2 * Real.exp (d ^ 2 / (3 * v₀))) := by positivity
    have hQ1 : (0 : ℝ) ≤ 2 * (2 * (z - w₀) ^ 2 + 2 * d ^ 2 + 3 * v₀ / 2) / v₀ ^ 2 := by
      positivity
    have hQ2 : (0 : ℝ) ≤ 2 * ((z - w₀) ^ 2 + 1 + d) / v₀ := by positivity
    calc |f z| * (σ ^ 2 * Real.exp (-(2 * κ * s)) * (heatKernel (ouVar σ κ s)
            (z - Real.exp (-(κ * s)) * x) * (|(z - Real.exp (-(κ * s)) * x) ^ 2
            - ouVar σ κ s| / (2 * ouVar σ κ s ^ 2)))
          + κ * |x| * Real.exp (-(κ * s)) * (|z - Real.exp (-(κ * s)) * x| / ouVar σ κ s
            * heatKernel (ouVar σ κ s) (z - Real.exp (-(κ * s)) * x)))
        ≤ C * (σ ^ 2 * Real.exp (-(2 * κ * s)) * (heatKernel (ouVar σ κ s)
            (z - Real.exp (-(κ * s)) * x) * (|(z - Real.exp (-(κ * s)) * x) ^ 2
            - ouVar σ κ s| / (2 * ouVar σ κ s ^ 2)))
          + κ * |x| * Real.exp (-(κ * s)) * (|z - Real.exp (-(κ * s)) * x| / ouVar σ κ s
            * heatKernel (ouVar σ κ s) (z - Real.exp (-(κ * s)) * x))) := by
          refine mul_le_mul_of_nonneg_right (hf z) (by positivity)
      _ ≤ C * (VDB * (heatKernel (ouVar σ κ s) (z - Real.exp (-(κ * s)) * x)
            * (2 * (2 * (z - w₀) ^ 2 + 2 * d ^ 2 + 3 * v₀ / 2) / v₀ ^ 2))
          + WDB * (2 * ((z - w₀) ^ 2 + 1 + d) / v₀
            * heatKernel (ouVar σ κ s) (z - Real.exp (-(κ * s)) * x))) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC
          · refine le_trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hr1 hKs) (by positivity)) ?_
            exact mul_le_mul_of_nonneg_right hVDBub (mul_nonneg hKs hQ1)
          · refine le_trans (mul_le_mul_of_nonneg_right hWDBub (by positivity)) ?_
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hr2 hKs) hWDB0
      _ ≤ C * (VDB * ((Real.sqrt 3 * (Real.sqrt 2 * Real.exp (d ^ 2 / (3 * v₀)))
              * heatKernel (3 * v₀) (z - w₀))
            * (2 * (2 * (z - w₀) ^ 2 + 2 * d ^ 2 + 3 * v₀ / 2) / v₀ ^ 2))
          + WDB * (2 * ((z - w₀) ^ 2 + 1 + d) / v₀
            * (Real.sqrt 3 * (Real.sqrt 2 * Real.exp (d ^ 2 / (3 * v₀)))
              * heatKernel (3 * v₀) (z - w₀)))) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC
          · exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hloc hQ1) hVDB0.le
          · exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hloc hQ2) hWDB0
      _ = Real.sqrt 3 * (Real.sqrt 2 * Real.exp (d ^ 2 / (3 * v₀)))
          * (C * ((VDB * (2 * (2 * (z - w₀) ^ 2 + 2 * d ^ 2 + 3 * v₀ / 2) / v₀ ^ 2)
            + WDB * (2 * ((z - w₀) ^ 2 + 1 + d) / v₀)) * heatKernel (3 * v₀) (z - w₀))) := by
          ring
      _ = Real.sqrt 3 * (Real.sqrt 2 * Real.exp (d ^ 2 / (3 * v₀)))
          * (C * ((A1 * (z - w₀) ^ 2 + E) * heatKernel (3 * v₀) (z - w₀))) := by
          rw [hid]
      _ = Real.sqrt 3 * (Real.sqrt 2 * Real.exp (d ^ 2 / (3 * v₀)))
          * (C * (A1 * ((z - w₀) ^ 2 * heatKernel (3 * v₀) (z - w₀))
            + E * heatKernel (3 * v₀) (z - w₀))) := by ring

/-- **The backward equation** (proposition 3.6, eq. (3.6)). For `f` continuous with `|f| ≤ C`,
`σ ≠ 0`, `0 < κ` and every `t > 0`,
`d(P_t f)(x)/dt = -κx·d(P_t f)(x)/dx + (σ²/2)·d²(P_t f)(x)/dx²`.
The OU semigroup solves its own backward equation: the heat equation in moving coordinates,
where `-κx` is the velocity of the centre `e^{-κt}·x` and `σ²e^{-2κt}` the growth rate of the
variance `ouVar σ κ t`. -/
theorem ouSemigroup_backward_eq {f : ℝ → ℝ} (hfc : Continuous f) {C : ℝ} (hf : ∀ z, |f z| ≤ C)
    {σ κ t x : ℝ} (hσ : σ ≠ 0) (hκ : 0 < κ) (ht : 0 < t) :
    deriv (fun s ↦ ouSemigroup f σ κ s x) t
      = -(κ * x) * deriv (fun x' ↦ ouSemigroup f σ κ t x') x
        + σ ^ 2 / 2 * deriv (fun x' ↦ deriv (fun x'' ↦ ouSemigroup f σ κ t x'') x') x := by
  have hv : 0 < ouVar σ κ t := ouVar_pos hσ hκ ht
  have hx : ∀ y : ℝ, deriv (fun x' ↦ ouSemigroup f σ κ t x') y
      = Real.exp (-(κ * t)) * ∫ z, f z * ((z - Real.exp (-(κ * t)) * y) / ouVar σ κ t
        * heatKernel (ouVar σ κ t) (z - Real.exp (-(κ * t)) * y)) ∂volume :=
    fun y ↦ (hasDerivAt_ouSemigroup_x hfc hf hσ hκ ht (x := y)).deriv
  simp only [hx]
  rw [(hasDerivAt_ouSemigroup_xx hfc hf hσ hκ ht).deriv,
    (hasDerivAt_ouSemigroup_t hfc hf hσ hκ ht).deriv,
    feynmanU_heat_equation (t := ouVar σ κ t) hv f (Real.exp (-(κ * t)) * x)]
  have hexp : Real.exp (-(2 * κ * t)) = Real.exp (-(κ * t)) * Real.exp (-(κ * t)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]
  ring

/-! ### Continuity at time zero -/

/-- A bounded function times the (centred) heat kernel is integrable (`v > 0`). -/
private lemma integrable_bdd_mul_heatKernel {g : ℝ → ℝ} (hgc : Continuous g) {C : ℝ}
    (hg : ∀ y, |g y| ≤ C) {v : ℝ} (hv : 0 < v) :
    Integrable (fun u ↦ g u * heatKernel v u) volume :=
  (((integrable_heatKernel hv).mul_bdd hgc.aestronglyMeasurable
    (ae_of_all _ fun u ↦ by rw [Real.norm_eq_abs]; exact hg u)).congr
      (Filter.Eventually.of_forall fun u ↦ mul_comm _ _))

/-- The OU variance tends to `0` as `t → 0⁺`, staying positive. -/
private lemma ouVar_tendsto_zero {σ κ : ℝ} (hσ : σ ≠ 0) (hκ : 0 < κ) :
    Tendsto (ouVar σ κ) (𝓝[>] 0) (𝓝[>] 0) := by
  have hcont : Continuous (fun t : ℝ ↦ σ ^ 2 / (2 * κ) * (1 - Real.exp (-(2 * κ * t)))) := by
    fun_prop
  have h0 : Tendsto (fun t : ℝ ↦ σ ^ 2 / (2 * κ) * (1 - Real.exp (-(2 * κ * t)))) (𝓝[>] 0)
      (𝓝 0) := by
    simpa using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · refine h0.congr' (Filter.Eventually.of_forall fun t ↦ ?_)
    unfold ouVar ouHeatTime
    ring
  · exact Filter.eventually_of_mem self_mem_nhdsWithin
      fun t ht ↦ Set.mem_Ioi.mpr (ouVar_pos hσ hκ (Set.mem_Ioi.mp ht))

/-- **The semigroup tends to the identity.** For `f` differentiable with `|f'| ≤ Cf'` and
`|f| ≤ C`, `P_t f(x) → f(x)` as `t → 0⁺`: the moving centre `e^{-κt}·x` tends to `x` (and `f`
is Lipschitz), while the kernel is an approximate identity
(`tendsto_integral_heatKernel_zero`). -/
theorem ouSemigroup_tendsto_zero {f f' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y)
    {C Cf' : ℝ} (hC : ∀ y, |f y| ≤ C) (hCf' : ∀ y, |f' y| ≤ Cf')
    {σ κ x : ℝ} (hσ : σ ≠ 0) (hκ : 0 < κ) :
    Tendsto (fun t ↦ ouSemigroup f σ κ t x) (𝓝[>] 0) (𝓝 (f x)) := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun y ↦ (hf y).continuousAt
  have hlip : ∀ a b, ‖f b - f a‖ ≤ Cf' * ‖b - a‖ := fun a b ↦
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := f') (fun y _ ↦ (hf y).hasDerivWithinAt)
      (fun y _ ↦ hCf' y) (Set.mem_univ a) (Set.mem_univ b)
  have hform : ∀ t ∈ Set.Ioi (0 : ℝ), ouSemigroup f σ κ t x
      = ∫ u, f (Real.exp (-(κ * t)) * x + u) * heatKernel (ouVar σ κ t) u ∂volume := by
    intro t ht
    rw [ouSemigroup_eq_integral f σ κ t x (Set.mem_Ioi.mp ht)]
    exact (integral_shift_eq_feynmanU f (ouVar σ κ t) (Real.exp (-(κ * t)) * x)).symm
  have hm : Continuous (fun t : ℝ ↦ Real.exp (-(κ * t)) * x) := by fun_prop
  have hmtend : Tendsto (fun t : ℝ ↦ Real.exp (-(κ * t)) * x) (𝓝[>] 0) (𝓝 x) := by
    simpa using (hm.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hcx : Continuous (fun u ↦ f (x + u)) := hfc.comp (continuous_const.add continuous_id)
  have hAx : Tendsto (fun t : ℝ ↦ ∫ u, f (x + u) * heatKernel (ouVar σ κ t) u ∂volume)
      (𝓝[>] 0) (𝓝 (f x)) := by
    have h := (tendsto_integral_heatKernel_zero (f := fun u ↦ f (x + u)) hcx
      (fun u ↦ hC (x + u))).comp (ouVar_tendsto_zero hσ hκ)
    simpa only [add_zero] using
      (show Tendsto (fun t : ℝ ↦ ∫ u, f (x + u) * heatKernel (ouVar σ κ t) u ∂volume)
        (𝓝[>] 0) (𝓝 (f (x + 0))) from h)
  have hsqt : Tendsto (fun t : ℝ ↦ Cf' * ‖Real.exp (-(κ * t)) * x - x‖) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ ‖Real.exp (-(κ * t)) * x - x‖) (𝓝[>] 0) (𝓝 ‖x - x‖) :=
      (hmtend.sub tendsto_const_nhds).norm
    simpa using (tendsto_const_nhds (x := Cf')).mul h1
  have hbound : ∀ ⦃t : ℝ⦄, 0 < t →
      ‖(∫ u, f (Real.exp (-(κ * t)) * x + u) * heatKernel (ouVar σ κ t) u ∂volume)
        - ∫ u, f (x + u) * heatKernel (ouVar σ κ t) u ∂volume‖
        ≤ Cf' * ‖Real.exp (-(κ * t)) * x - x‖ := by
    intro t ht
    have hv : 0 < ouVar σ κ t := ouVar_pos hσ hκ ht
    have hcm : Continuous (fun u ↦ f (Real.exp (-(κ * t)) * x + u)) :=
      hfc.comp (continuous_const.add continuous_id)
    have hIm : Integrable (fun u ↦ f (Real.exp (-(κ * t)) * x + u)
        * heatKernel (ouVar σ κ t) u) volume :=
      integrable_bdd_mul_heatKernel hcm (fun u ↦ hC _) hv
    have hIa : Integrable (fun u ↦ f (x + u) * heatKernel (ouVar σ κ t) u) volume :=
      integrable_bdd_mul_heatKernel hcx (fun u ↦ hC _) hv
    have hId : Integrable (fun u ↦ (f (Real.exp (-(κ * t)) * x + u) - f (x + u))
        * heatKernel (ouVar σ κ t) u) volume :=
      (hIm.sub hIa).congr (Filter.Eventually.of_forall fun u ↦ (sub_mul _ _ _).symm)
    have hK0 : ∀ u, 0 ≤ heatKernel (ouVar σ κ t) u := fun u ↦ heatKernel_nonneg hv u
    have h1 : ∀ u, ‖(f (Real.exp (-(κ * t)) * x + u) - f (x + u)) * heatKernel (ouVar σ κ t) u‖
        ≤ Cf' * ‖Real.exp (-(κ * t)) * x - x‖ * heatKernel (ouVar σ κ t) u := by
      intro u
      rw [norm_mul, Real.norm_of_nonneg (hK0 u)]
      refine mul_le_mul_of_nonneg_right ?_ (hK0 u)
      calc ‖f (Real.exp (-(κ * t)) * x + u) - f (x + u)‖
          ≤ Cf' * ‖Real.exp (-(κ * t)) * x + u - (x + u)‖ := hlip _ _
        _ = Cf' * ‖Real.exp (-(κ * t)) * x - x‖ := by
            congr 1
            ring
    have hstep : ∫ u, ‖(f (Real.exp (-(κ * t)) * x + u) - f (x + u))
        * heatKernel (ouVar σ κ t) u‖ ∂volume ≤ Cf' * ‖Real.exp (-(κ * t)) * x - x‖ := by
      have hmono : (∫ u, ‖(f (Real.exp (-(κ * t)) * x + u) - f (x + u))
            * heatKernel (ouVar σ κ t) u‖ ∂volume)
          ≤ ∫ u, Cf' * ‖Real.exp (-(κ * t)) * x - x‖ * heatKernel (ouVar σ κ t) u ∂volume :=
        integral_mono hId.abs
          ((integrable_heatKernel hv).const_mul (Cf' * ‖Real.exp (-(κ * t)) * x - x‖))
          (fun u ↦ h1 u)
      refine le_trans hmono ?_
      rw [integral_const_mul, show (∫ u, heatKernel (ouVar σ κ t) u ∂volume) = 1 from by
        simpa using integral_heatKernel_shift_eq_one (m := 0) hv, mul_one]
    rw [show (∫ u, f (Real.exp (-(κ * t)) * x + u) * heatKernel (ouVar σ κ t) u ∂volume)
        - ∫ u, f (x + u) * heatKernel (ouVar σ κ t) u ∂volume
        = ∫ u, (f (Real.exp (-(κ * t)) * x + u) - f (x + u))
            * heatKernel (ouVar σ κ t) u ∂volume from
      (integral_sub hIm hIa).symm.trans
        (integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by ring))]
    exact le_trans abs_integral_le_integral_abs hstep
  have hD : Tendsto (fun t : ℝ ↦ (∫ u, f (Real.exp (-(κ * t)) * x + u)
        * heatKernel (ouVar σ κ t) u ∂volume)
        - ∫ u, f (x + u) * heatKernel (ouVar σ κ t) u ∂volume) (𝓝[>] 0) (𝓝 0) := by
    have hsqn : Tendsto (fun t : ℝ ↦ -(Cf' * ‖Real.exp (-(κ * t)) * x - x‖)) (𝓝[>] 0)
        (𝓝 0) := by simpa using hsqt.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsqn hsqt ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have h := hbound (Set.mem_Ioi.mp ht)
      rw [Real.norm_eq_abs] at h
      exact (abs_le.mp h).1
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have h := hbound (Set.mem_Ioi.mp ht)
      rw [Real.norm_eq_abs] at h
      exact (abs_le.mp h).2
  have hH : Tendsto (fun t : ℝ ↦ (∫ u, f (x + u) * heatKernel (ouVar σ κ t) u ∂volume)
      + ((∫ u, f (Real.exp (-(κ * t)) * x + u) * heatKernel (ouVar σ κ t) u ∂volume)
        - ∫ u, f (x + u) * heatKernel (ouVar σ κ t) u ∂volume)) (𝓝[>] 0) (𝓝 (f x)) := by
    simpa using hAx.add hD
  refine hH.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [hform t ht]
  ring

/-! ### The generator on the payoff: the two readings of eq. (3.6) -/

/-- **The generator as a function**: `Lf(y) = -κ·y·f'(y) + (σ²/2)·f''(y)`, given the
derivative `f'` and second derivative `f''` of `f`. For a polynomial `p` this is `ouGen κ σ p`
(`eval_ouGen_eq_ouGenerator`). -/
noncomputable def ouGenerator (κ σ : ℝ) (f' f'' : ℝ → ℝ) : ℝ → ℝ :=
  fun y ↦ -(κ * y) * f' y + σ ^ 2 / 2 * f'' y

/-- `ouGen` is the generator applied to a polynomial: `(ouGen κ σ p).eval y` is the
generator at `p`, `p'` and `p''`. -/
theorem eval_ouGen_eq_ouGenerator (κ σ : ℝ) (p : Polynomial ℝ) (y : ℝ) :
    (ouGen κ σ p).eval y = ouGenerator κ σ (fun x ↦ p.derivative.eval x)
      (fun x ↦ p.derivative.derivative.eval x) y := by
  simp only [ouGenerator, ouGen, Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_mul,
    Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_X]

/-- **The OU variance identity**: `½σ²e^{-2κt} = ½σ² − κ·ouVar σ κ t`, the rate of the
variance against its level. -/
private lemma ouVar_rate {σ κ t : ℝ} (hκ : κ ≠ 0) :
    σ ^ 2 / 2 * Real.exp (-(2 * κ * t)) = σ ^ 2 / 2 - κ * ouVar σ κ t := by
  have hA : 2 * (κ * ((1 - Real.exp (-(2 * κ * t))) / (2 * κ)))
      = 1 - Real.exp (-(2 * κ * t)) := by
    calc 2 * (κ * ((1 - Real.exp (-(2 * κ * t))) / (2 * κ)))
        = ((1 - Real.exp (-(2 * κ * t))) / (2 * κ)) * (2 * κ) := by ring
      _ = 1 - Real.exp (-(2 * κ * t)) := div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hκ)
  unfold ouVar ouHeatTime
  linear_combination (σ ^ 2 / 2) * hA

/-- **Stein's identity for the shifted kernel.** For `g` differentiable with `g` and `g'`
bounded and `g'` continuous, `∫ g'(y)·K(v, y − m) dy = ∫ g(y)·((y − m)/v)·K(v, y − m) dy`
(`v > 0`): one integration by parts against the Gaussian kernel. -/
private lemma stein_shift {g g' : ℝ → ℝ} (hg : ∀ y, HasDerivAt g (g' y) y) (hg'c : Continuous g')
    {Cg Cg' : ℝ} (hCg : ∀ y, |g y| ≤ Cg) (hCg' : ∀ y, |g' y| ≤ Cg') {v m : ℝ} (hv : 0 < v) :
    (∫ y, g' y * heatKernel v (y - m) ∂volume)
      = ∫ y, g y * ((y - m) / v * heatKernel v (y - m)) ∂volume := by
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun y ↦ (hg y).continuousAt
  have hv' : ∀ y, HasDerivAt (fun z ↦ heatKernel v (z - m))
      (-((y - m) / v) * heatKernel v (y - m)) y := by
    intro y
    have h := (hasDerivAt_heatKernel_y hv (y - m)).comp y ((hasDerivAt_id y).sub_const m)
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ rfl) |>.congr_deriv
      (by ring)
  have hId : Integrable (fun y ↦ g y * ((y - m) / v * heatKernel v (y - m))) volume :=
    integrable_dK_shift hgc hCg hv
  have hI1 : Integrable (fun y ↦ g y * (-((y - m) / v) * heatKernel v (y - m))) volume :=
    hId.neg.congr (Filter.Eventually.of_forall fun y ↦ by simp only [Pi.neg_apply]; ring)
  have hI2 : Integrable (fun y ↦ g' y * heatKernel v (y - m)) volume :=
    integrable_bdd_mul_shift hg'c hCg' hv
  have hI3 : Integrable (fun y ↦ g y * heatKernel v (y - m)) volume :=
    integrable_bdd_mul_shift hgc hCg hv
  have h : (∫ y, g y * (-((y - m) / v) * heatKernel v (y - m)) ∂volume)
      = -(∫ y, g' y * heatKernel v (y - m) ∂volume) :=
    integral_mul_deriv_eq_deriv_mul_of_integrable (u := g) (u' := g')
      (v := fun z ↦ heatKernel v (z - m)) (v' := fun y ↦ -((y - m) / v) * heatKernel v (y - m))
      (fun y _ ↦ hg y) (fun y _ ↦ hv' y) hI1 hI2 hI3
  have h1 : (∫ y, g y * ((y - m) / v * heatKernel v (y - m)) ∂volume)
      = -(∫ y, g y * (-((y - m) / v) * heatKernel v (y - m)) ∂volume) := by
    rw [← integral_neg (fun y ↦ g y * (-((y - m) / v) * heatKernel v (y - m)))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    change g y * ((y - m) / v * heatKernel v (y - m))
      = -(g y * (-((y - m) / v) * heatKernel v (y - m)))
    ring
  linarith [h, h1]

/-- **The second integration by parts against the shifted kernel.** For `g ∈ C²_b`,
`∫ g''(y)·K(v, y − m) dy = ∫ g(y)·K(v, y − m)·((y − m)² − v)/v² dy` (`v > 0`). -/
private lemma ibp_shift {g g' g'' : ℝ → ℝ} (hg : ∀ y, HasDerivAt g (g' y) y)
    (hg' : ∀ y, HasDerivAt g' (g'' y) y) (hg''c : Continuous g'') {Cg Cg' Cg'' : ℝ}
    (hCg : ∀ y, |g y| ≤ Cg) (hCg' : ∀ y, |g' y| ≤ Cg') (hCg'' : ∀ y, |g'' y| ≤ Cg'')
    {v m : ℝ} (hv : 0 < v) :
    (∫ y, g'' y * heatKernel v (y - m) ∂volume)
      = ∫ y, g y * (heatKernel v (y - m) * ((y - m) ^ 2 - v) / v ^ 2) ∂volume := by
  have hlib : (∫ u, g (m + u) * (heatKernel v u * (u ^ 2 - v) / v ^ 2) ∂volume)
      = ∫ u, g'' (m + u) * heatKernel v u ∂volume :=
    ibp_heatKernel hv (f := fun u ↦ g (m + u)) (f' := fun u ↦ g' (m + u))
      (f'' := fun u ↦ g'' (m + u))
      (fun u ↦ ((hg (m + u)).comp u ((hasDerivAt_id u).const_add m)).congr_deriv (by ring))
      (fun u ↦ ((hg' (m + u)).comp u ((hasDerivAt_id u).const_add m)).congr_deriv (by ring))
      (hg''c.comp (continuous_const.add continuous_id)) (fun u ↦ hCg (m + u))
      (fun u ↦ hCg' (m + u)) (fun u ↦ hCg'' (m + u))
  have hL : (∫ y, g'' y * heatKernel v (y - m) ∂volume)
      = ∫ u, g'' (m + u) * heatKernel v u ∂volume := by
    rw [← MeasureTheory.integral_sub_right_eq_self
      (fun z ↦ g'' (m + z) * heatKernel v z) m]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by ring)
  have hR : (∫ y, g y * (heatKernel v (y - m) * ((y - m) ^ 2 - v) / v ^ 2) ∂volume)
      = ∫ u, g (m + u) * (heatKernel v u * (u ^ 2 - v) / v ^ 2) ∂volume := by
    rw [← MeasureTheory.integral_sub_right_eq_self
      (fun z ↦ g (m + z) * (heatKernel v z * (z ^ 2 - v) / v ^ 2)) m]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by ring)
  rw [hL, hR]
  exact hlib.symm

/-- A bounded function times `y` is integrable against the shifted kernel (`v > 0`). -/
private lemma integrable_mul_y_shift {g : ℝ → ℝ} (hgc : Continuous g) {C : ℝ}
    (hg : ∀ y, |g y| ≤ C) {v m : ℝ} (hv : 0 < v) :
    Integrable (fun y ↦ g y * y * heatKernel v (y - m)) volume := by
  have hC : (0 : ℝ) ≤ C := (abs_nonneg (g 0)).trans (hg 0)
  have hmeas : AEStronglyMeasurable (fun y ↦ g y * y * heatKernel v (y - m)) volume :=
    ((hgc.mul continuous_id).mul continuous_heatKernel_shift).aestronglyMeasurable
  have henv : Integrable (fun y ↦ (C * (1 + |m|))
      * ((y - m) ^ 2 * heatKernel v (y - m) + 1 * heatKernel v (y - m))) volume :=
    ((integrable_sq_shift (x := m) hv).add
      (((integrable_heatKernel hv).comp_sub_right m).const_mul 1)).const_mul (C * (1 + |m|))
  refine henv.mono' hmeas (Filter.Eventually.of_forall fun y ↦ ?_)
  have hKnn : 0 ≤ heatKernel v (y - m) := heatKernel_nonneg hv _
  have hy : |y| ≤ |y - m| + |m| := by
    calc |y| = |(y - m) + m| := by ring
      _ ≤ |y - m| + |m| := abs_add_le _ _
  have hsq : |y - m| ≤ (y - m) ^ 2 + 1 := by
    nlinarith [sq_nonneg (|y - m| - 1), sq_abs (y - m), abs_nonneg (y - m)]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hKnn]
  have hle : |g y| * |y| ≤ (C * (1 + |m|)) * ((y - m) ^ 2 + 1) := by
    calc |g y| * |y|
        ≤ C * |y| := mul_le_mul_of_nonneg_right (hg y) (abs_nonneg y)
      _ ≤ C * ((y - m) ^ 2 + 1 + |m|) := by
          refine mul_le_mul_of_nonneg_left ?_ hC
          linarith [hsq, hy]
      _ ≤ (C * (1 + |m|)) * ((y - m) ^ 2 + 1) := by
          nlinarith [mul_nonneg (abs_nonneg m) (sq_nonneg (y - m))]
  calc |g y| * |y| * heatKernel v (y - m)
      ≤ ((C * (1 + |m|)) * ((y - m) ^ 2 + 1))
        * heatKernel v (y - m) := mul_le_mul_of_nonneg_right hle hKnn
    _ = (C * (1 + |m|)) * ((y - m) ^ 2 * heatKernel v (y - m)
        + 1 * heatKernel v (y - m)) := by ring

/-- **The backward equation with the generator on the payoff**: for `f ∈ C²_b` and `t > 0`,
`d(P_t f)(x)/dt = P_t (Lf)(x)` with `Lf(y) = -κ·y·f'(y) + (σ²/2)·f''(y)`. The derivatives
move from the kernel onto `f` (Stein's identity and the double integration by parts), and
`σ²e^{-2κt} = σ² − 2κ·ouVar σ κ t` identifies the two sides. -/
theorem ouSemigroup_deriv_eq_generator {f f' f'' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y)
    (hf' : ∀ y, HasDerivAt f' (f'' y) y) (hf''c : Continuous f'') {C C' C'' : ℝ}
    (hC : ∀ y, |f y| ≤ C) (hC' : ∀ y, |f' y| ≤ C') (hC'' : ∀ y, |f'' y| ≤ C'')
    {σ κ t x : ℝ} (hσ : σ ≠ 0) (hκ : 0 < κ) (ht : 0 < t) :
    deriv (fun s ↦ ouSemigroup f σ κ s x) t
      = ouSemigroup (ouGenerator κ σ f' f'') σ κ t x := by
  have hv : 0 < ouVar σ κ t := ouVar_pos hσ hκ ht
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun y ↦ (hf y).continuousAt
  have hf'c : Continuous f' := continuous_iff_continuousAt.mpr fun y ↦ (hf' y).continuousAt
  have hS1 : (∫ y, f' y * heatKernel (ouVar σ κ t) (y - Real.exp (-(κ * t)) * x) ∂volume)
      = ∫ y, f y
        * ((y - Real.exp (-(κ * t)) * x) / ouVar σ κ t
          * heatKernel (ouVar σ κ t) (y - Real.exp (-(κ * t)) * x)) ∂volume :=
    stein_shift hf hf'c hC hC' hv
  have hS2 : (∫ y, f'' y * heatKernel (ouVar σ κ t) (y - Real.exp (-(κ * t)) * x) ∂volume)
      = ∫ y, f' y
        * ((y - Real.exp (-(κ * t)) * x) / ouVar σ κ t
          * heatKernel (ouVar σ κ t) (y - Real.exp (-(κ * t)) * x)) ∂volume :=
    stein_shift hf' hf''c hC' hC'' hv
  have hIb : (∫ y, f'' y * heatKernel (ouVar σ κ t) (y - Real.exp (-(κ * t)) * x) ∂volume)
      = ∫ y, f y
        * (heatKernel (ouVar σ κ t) (y - Real.exp (-(κ * t)) * x)
          * ((y - Real.exp (-(κ * t)) * x) ^ 2 - ouVar σ κ t)
          / ouVar σ κ t ^ 2) ∂volume :=
    ibp_shift hf hf' hf''c hC hC' hC'' hv
  have hIy : Integrable (fun y ↦ f' y * y
      * heatKernel (ouVar σ κ t) (y - Real.exp (-(κ * t)) * x)) volume :=
    integrable_mul_y_shift hf'c hC' hv
  have hId : Integrable (fun y ↦ f' y * (y - Real.exp (-(κ * t)) * x)
      * heatKernel (ouVar σ κ t) (y - Real.exp (-(κ * t)) * x)) volume :=
    ((integrable_dK_shift (x := Real.exp (-(κ * t)) * x) hf'c hC' hv).const_mul (ouVar σ κ t)).congr
      (Filter.Eventually.of_forall fun y ↦ by field_simp [hv.ne'])
  have hI1 : Integrable (fun y ↦ f' y
      * heatKernel (ouVar σ κ t) (y - Real.exp (-(κ * t)) * x)) volume :=
    integrable_bdd_mul_shift (x := Real.exp (-(κ * t)) * x) hf'c hC' hv
  have hI2 : Integrable (fun y ↦ f'' y
      * heatKernel (ouVar σ κ t) (y - Real.exp (-(κ * t)) * x)) volume :=
    integrable_bdd_mul_shift (x := Real.exp (-(κ * t)) * x) hf''c hC'' hv
  -- `y·f'(y) = f'(y)·(y − m) + m·f'(y)`
  have hfy : (∫ y, f' y * y * heatKernel (ouVar σ κ t) (y - Real.exp (-(κ * t)) * x) ∂volume)
      = (∫ y, f' y * (y - Real.exp (-(κ * t)) * x)
        * heatKernel (ouVar σ κ t) (y - Real.exp (-(κ * t)) * x) ∂volume)
        + (Real.exp (-(κ * t)) * x)
          * (∫ y, f' y * heatKernel (ouVar σ κ t) (y - Real.exp (-(κ * t)) * x) ∂volume) := by
    rw [← integral_const_mul (Real.exp (-(κ * t)) * x) (fun y ↦ f' y
      * heatKernel (ouVar σ κ t) (y - Real.exp (-(κ * t)) * x)),
      ← integral_add hId (hI1.const_mul (Real.exp (-(κ * t)) * x))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    change f' y * y * heatKernel (ouVar σ κ t) (y - Real.exp (-(κ * t)) * x)
      = f' y * (y - Real.exp (-(κ * t)) * x)
        * heatKernel (ouVar σ κ t) (y - Real.exp (-(κ * t)) * x)
        + (Real.exp (-(κ * t)) * x)
          * (f' y * heatKernel (ouVar σ κ t) (y - Real.exp (-(κ * t)) * x))
    ring
  -- Stein's identity at `f'`, scaled by the variance
  have hS2' : (∫ y, f' y * (y - Real.exp (-(κ * t)) * x)
      * heatKernel (ouVar σ κ t) (y - Real.exp (-(κ * t)) * x) ∂volume)
      = ouVar σ κ t
        * (∫ y, f'' y * heatKernel (ouVar σ κ t) (y - Real.exp (-(κ * t)) * x) ∂volume) := by
    rw [hS2, ← integral_const_mul (ouVar σ κ t) (fun y ↦ f' y
      * ((y - Real.exp (-(κ * t)) * x) / ouVar σ κ t
        * heatKernel (ouVar σ κ t) (y - Real.exp (-(κ * t)) * x)))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    change f' y * (y - Real.exp (-(κ * t)) * x)
      * heatKernel (ouVar σ κ t) (y - Real.exp (-(κ * t)) * x)
      = ouVar σ κ t
        * (f' y
          * ((y - Real.exp (-(κ * t)) * x) / ouVar σ κ t
            * heatKernel (ouVar σ κ t) (y - Real.exp (-(κ * t)) * x)))
    field_simp [hv.ne']
  have hfy2 : (∫ y, f' y * y * heatKernel (ouVar σ κ t) (y - Real.exp (-(κ * t)) * x) ∂volume)
      = ouVar σ κ t * (∫ y, f'' y * heatKernel (ouVar σ κ t) (y - Real.exp (-(κ * t)) * x) ∂volume)
        + (Real.exp (-(κ * t)) * x)
          * (∫ y, f' y * heatKernel (ouVar σ κ t) (y - Real.exp (-(κ * t)) * x) ∂volume) := by
    rw [hfy, hS2']
  have hR : (∫ y, ouGenerator κ σ f' f'' y
      * heatKernel (ouVar σ κ t) (y - Real.exp (-(κ * t)) * x) ∂volume)
      = -(κ * (∫ y, f' y * y * heatKernel (ouVar σ κ t) (y - Real.exp (-(κ * t)) * x) ∂volume))
        + σ ^ 2 / 2
          * (∫ y, f'' y * heatKernel (ouVar σ κ t) (y - Real.exp (-(κ * t)) * x) ∂volume) := by
    calc (∫ y, ouGenerator κ σ f' f'' y
      * heatKernel (ouVar σ κ t) (y - Real.exp (-(κ * t)) * x) ∂volume)
        = ∫ y, (-(κ * (f' y * y * heatKernel (ouVar σ κ t) (y - Real.exp (-(κ * t)) * x)))
            + (σ ^ 2 / 2)
              * (f'' y * heatKernel (ouVar σ κ t) (y - Real.exp (-(κ * t)) * x))) ∂volume := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
          simp only [ouGenerator]
          ring
      _ = (∫ y, -(κ * (f' y * y * heatKernel (ouVar σ κ t) (y - Real.exp (-(κ * t)) * x))) ∂volume)
          + ∫ y, (σ ^ 2 / 2)
            * (f'' y * heatKernel (ouVar σ κ t) (y - Real.exp (-(κ * t)) * x)) ∂volume :=
          integral_add (hIy.const_mul κ).neg (hI2.const_mul (σ ^ 2 / 2))
      _ = -(κ * (∫ y, f' y * y * heatKernel (ouVar σ κ t) (y - Real.exp (-(κ * t)) * x) ∂volume))
          + σ ^ 2 / 2
            * (∫ y, f'' y * heatKernel (ouVar σ κ t) (y - Real.exp (-(κ * t)) * x) ∂volume) := by
          rw [integral_neg, integral_const_mul, integral_const_mul]
  rw [(hasDerivAt_ouSemigroup_t hfc hC hσ hκ ht).deriv,
    ouSemigroup_eq_integral (ouGenerator κ σ f' f'') σ κ t x ht, hR, hfy2, hIb, hS1,
    feynmanU_heat_equation (t := ouVar σ κ t) hv f (Real.exp (-(κ * t)) * x),
    show σ ^ 2 * Real.exp (-(2 * κ * t)) = 2 * (σ ^ 2 / 2 * Real.exp (-(2 * κ * t))) from by
      ring, ouVar_rate hκ.ne']
  -- name the two remaining integrals, so the final identity is polynomial in them
  obtain ⟨J2, hJ2⟩ : ∃ J2, J2 = ∫ z, f z * (heatKernel (ouVar σ κ t) (z - Real.exp (-(κ * t)) * x)
      * ((z - Real.exp (-(κ * t)) * x) ^ 2 - ouVar σ κ t) / ouVar σ κ t ^ 2) ∂volume := ⟨_, rfl⟩
  obtain ⟨J1, hJ1⟩ : ∃ J1, J1 = ∫ z, f z * ((z - Real.exp (-(κ * t)) * x) / ouVar σ κ t
      * heatKernel (ouVar σ κ t) (z - Real.exp (-(κ * t)) * x)) ∂volume := ⟨_, rfl⟩
  rw [← hJ2, ← hJ1]
  ring

/-- **The generator commutes with its semigroup** (the second equality of eq. (3.6)): for
`f ∈ C²_b` and `t > 0`, `L(P_t f)(x) = P_t (Lf)(x)`. -/
theorem ouSemigroup_commute {f f' f'' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y)
    (hf' : ∀ y, HasDerivAt f' (f'' y) y) (hf''c : Continuous f'') {C C' C'' : ℝ}
    (hC : ∀ y, |f y| ≤ C) (hC' : ∀ y, |f' y| ≤ C') (hC'' : ∀ y, |f'' y| ≤ C'')
    {σ κ t x : ℝ} (hσ : σ ≠ 0) (hκ : 0 < κ) (ht : 0 < t) :
    -(κ * x) * deriv (fun x' ↦ ouSemigroup f σ κ t x') x
      + σ ^ 2 / 2 * deriv (fun x' ↦ deriv (fun x'' ↦ ouSemigroup f σ κ t x'') x') x
      = ouSemigroup (ouGenerator κ σ f' f'') σ κ t x := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun y ↦ (hf y).continuousAt
  rw [← ouSemigroup_backward_eq hfc hC hσ hκ ht,
    ouSemigroup_deriv_eq_generator hf hf' hf''c hC hC' hC'' hσ hκ ht]

end MathFin.OUSemigroup
