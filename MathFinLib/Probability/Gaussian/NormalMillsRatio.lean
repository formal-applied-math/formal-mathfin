/-
Copyright (c) 2026 Huishu Xue. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huishu Xue, axknxla
-/
module

public import MathFinLib.Probability.Gaussian.NormalTail
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-!
# The Mills ratio of the standard normal law

Let `φ` and `Φ` be the density and the distribution function of a standard normal `Z`.

The variance of a normal distribution restricted to a nonempty half-line is strictly
positive. Expanding its centered second moment gives the division-free inequality
`φ(x)^2 + x φ(x) Φ(x) < Φ(x)^2`. It controls the derivative of the inverse Mills ratio
and supplies the strict sign needed for uniqueness of Merton calibration.

The same inequality at `−x` bounds the tail `P(Z > x) = Φ(−x)` from below by a multiple of the
density,

  `x / (1 + x²) · φ(x) < Φ(−x) ≤ φ(x) / x`,

the first for every real `x`, the second for `x > 0` (`neg_mul_Phi_le_gaussianPDFReal`). The
quotient of the two bounds is `x² / (1 + x²)`, so `Φ(−x) ~ φ(x) / x` as `x → ∞`, and
`log Φ(−x) / x² → −1/2`. In particular a threshold `√(2βu)` with `β < 1` is exceeded with
probability at least `e^{−u}` once `u` is large; the law of the iterated logarithm uses this form.

## Main results

* `gaussianPDFReal_sq_add_mul_Phi_lt`: the strict inequality obtained from the positive
  integral of a centered square on the reflected normal tail.
* `div_mul_gaussianPDFReal_lt_Phi_neg`: `x / (1 + x²) · φ(x) < Φ(−x)` for every real `x`.
* `isEquivalent_Phi_neg`: `Φ(−x) ~ φ(x) / x` as `x → ∞`.
* `tendsto_log_Phi_neg_div_sq`: `log Φ(−x) / x² → −1/2` as `x → ∞`.
* `eventually_exp_neg_le_Phi_neg_sqrt`: `e^{−u} ≤ Φ(−√(2βu))` for `β < 1` and large `u`.

## References

* [N. L. Johnson, S. Kotz and N. Balakrishnan, *Continuous Univariate Distributions,
  Vol. 1*][JohnsonKotzBalakrishnan1994]
* [P. Mörters, Y. Peres, *Brownian Motion*][MortersPeres2010], Lemma 12.9

## Tags

Mills ratio, truncated normal variance, Gaussian tail, normal tail asymptotics, large deviations,
MSC 60E05, MSC 60E15
-/

@[expose] public section

namespace MathFinLib

open Asymptotics Filter MeasureTheory ProbabilityTheory Set Topology

/-- Strict positivity of the centered normal-tail second moment, written without division. -/
theorem gaussianPDFReal_sq_add_mul_Phi_lt (x : ℝ) :
    (gaussianPDFReal 0 1 x) ^ 2 + x * gaussianPDFReal 0 1 x * Phi x < Phi x ^ 2 := by
  let c := gaussianPDFReal 0 1 x / Phi x
  let f : ℝ → ℝ := fun y ↦ (y - c) ^ 2 * gaussianPDFReal 0 1 y
  have h0 := (integrable_gaussianPDFReal 0 1).integrableOn (s := Ioi (-x))
  have h1 := integrable_id_mul_gaussianPDFReal_volume.integrableOn (s := Ioi (-x))
  have h2 := integrable_sq_mul_gaussianPDFReal_volume.integrableOn (s := Ioi (-x))
  have hf : IntegrableOn f (Ioi (-x)) volume := by
    refine ((h2.sub (h1.const_mul (2 * c))).add (h0.const_mul (c ^ 2))).congr ?_
    exact Eventually.of_forall fun y ↦ by dsimp [f]; ring
  have hfcont : Continuous f :=
    ((continuous_id.sub continuous_const).pow 2).mul (continuous_gaussianPDFReal 0 1)
  have hpos : 0 < ∫ y in Ioi (-x), f y := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun y ↦ mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg _ _ _)) hf).2
    apply IsOpen.measure_pos volume (hfcont.isOpen_support.inter isOpen_Ioi)
    refine ⟨max (-x) c + 1, ?_, ?_⟩
    · change (max (-x) c + 1 - c) ^ 2 * gaussianPDFReal 0 1 (max (-x) c + 1) ≠ 0
      apply mul_ne_zero
      · apply pow_ne_zero
        have := le_max_right (-x) c
        linarith
      · exact (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne'
    · change -x < max (-x) c + 1
      have := le_max_left (-x) c
      linarith
  have hvalue : (∫ y in Ioi (-x), f y) =
      Phi x - x * gaussianPDFReal 0 1 x - 2 * c * gaussianPDFReal 0 1 x +
        c ^ 2 * Phi x := by
    calc
      _ = ∫ y in Ioi (-x),
          (y ^ 2 * gaussianPDFReal 0 1 y - 2 * c * (y * gaussianPDFReal 0 1 y)) +
            c ^ 2 * gaussianPDFReal 0 1 y := by
        apply integral_congr_ae
        exact Eventually.of_forall fun y ↦ by dsimp [f]; ring
      _ = _ := by
        have hadd := integral_add (h2.sub (h1.const_mul (2 * c))) (h0.const_mul (c ^ 2))
        have hsub := integral_sub h2 (h1.const_mul (2 * c))
        simp only [Pi.sub_apply] at hadd hsub
        rw [hadd, hsub, integral_const_mul, integral_const_mul,
          integral_sq_mul_gaussianPDFReal_Ioi, integral_id_mul_gaussianPDFReal_Ioi,
          integral_gaussianPDFReal_Ioi, gaussianPDFReal_zero_one_neg, Phi_neg]
        ring
  rw [hvalue] at hpos
  have hc : c * Phi x = gaussianPDFReal 0 1 x := div_mul_cancel₀ _ (Phi_pos x).ne'
  have hid : (Phi x - x * gaussianPDFReal 0 1 x - 2 * c * gaussianPDFReal 0 1 x +
      c ^ 2 * Phi x) * Phi x =
      Phi x ^ 2 - x * gaussianPDFReal 0 1 x * Phi x - (gaussianPDFReal 0 1 x) ^ 2 := by
    calc
      _ = Phi x ^ 2 - x * gaussianPDFReal 0 1 x * Phi x -
          2 * (c * Phi x) * gaussianPDFReal 0 1 x + (c * Phi x) ^ 2 := by ring
      _ = _ := by rw [hc]; ring
  have h := mul_pos hpos (Phi_pos x)
  rw [hid] at h
  linarith

/-- **The lower Mills bound**: `x / (1 + x²) · φ(x) < Φ(−x)` for every real `x`. For `x ≤ 0` the
left side is not positive. -/
theorem div_mul_gaussianPDFReal_lt_Phi_neg (x : ℝ) :
    x / (1 + x ^ 2) * gaussianPDFReal 0 1 x < Phi (-x) := by
  have h := gaussianPDFReal_sq_add_mul_Phi_lt (-x)
  rw [gaussianPDFReal_zero_one_neg] at h
  have hφ := gaussianPDFReal_pos 0 1 x one_ne_zero
  have hΦ := Phi_pos (-x)
  by_contra! hle
  have hx : 0 < x := by
    by_contra! hx
    exact absurd (hΦ.trans_le hle) (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg hx (by positivity)) hφ.le))
  set r := x / (1 + x ^ 2) with hr
  have hr0 : 0 < r := by positivity
  -- `r² + x r = 1 - 1 / (1 + x²)²`
  have hr1 : r ^ 2 + x * r ≤ 1 := by
    rw [hr, div_pow, mul_div_assoc', div_add_div _ _ (by positivity) (by positivity),
      div_le_one (by positivity)]
    nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
  have h1 : Phi (-x) ^ 2 ≤ (r * gaussianPDFReal 0 1 x) ^ 2 := pow_le_pow_left₀ hΦ.le hle 2
  have h2 : x * gaussianPDFReal 0 1 x * Phi (-x)
      ≤ x * gaussianPDFReal 0 1 x * (r * gaussianPDFReal 0 1 x) :=
    mul_le_mul_of_nonneg_left hle (by positivity)
  have h3 : (r ^ 2 + x * r) * gaussianPDFReal 0 1 x ^ 2 ≤ gaussianPDFReal 0 1 x ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) hr1
  nlinarith

/-- **The tail of the standard normal law**: `Φ(−x) ~ φ(x) / x` as `x → ∞`. -/
theorem isEquivalent_Phi_neg :
    (fun x ↦ Phi (-x)) ~[atTop] fun x ↦ gaussianPDFReal 0 1 x / x := by
  have hφ (x : ℝ) := gaussianPDFReal_pos 0 1 x one_ne_zero
  refine isEquivalent_of_tendsto_one ?_
  have hlow : Tendsto (fun x : ℝ ↦ 1 - (1 + x ^ 2)⁻¹) atTop (𝓝 1) := by
    have : Tendsto (fun x : ℝ ↦ 1 + x ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero)
    simpa using this.inv_tendsto_atTop.const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx
    have h := div_mul_gaussianPDFReal_lt_Phi_neg x
    rw [Pi.div_apply, le_div_iff₀ (div_pos (hφ x) hx)]
    refine le_trans (le_of_eq ?_) h.le
    field_simp
    ring
  · filter_upwards [eventually_gt_atTop 0] with x hx
    have h := neg_mul_Phi_le_gaussianPDFReal (-x)
    rw [neg_neg, gaussianPDFReal_zero_one_neg] at h
    rw [Pi.div_apply, div_le_one (div_pos (hφ x) hx), le_div_iff₀ hx]
    linarith

/-- **The exponential rate of the normal tail**: `log Φ(−x) / x² → −1/2` as `x → ∞`. -/
theorem tendsto_log_Phi_neg_div_sq :
    Tendsto (fun x ↦ Real.log (Phi (-x)) / x ^ 2) atTop (𝓝 (-(1 / 2))) := by
  set C := Real.log (√(2 * Real.pi)) with hC
  have hinv : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  -- the lower bound uses `exp (-2x) ≤ x / (1 + x²)` for `x ≥ 1`
  have hlow : Tendsto (fun x : ℝ ↦ -(1 / 2) - (2 * x⁻¹ + C * x⁻¹ ^ 2)) atTop (𝓝 (-(1 / 2))) := by
    have := ((hinv.const_mul 2).add ((hinv.pow 2).const_mul C)).const_sub (-(1 / 2))
    rwa [mul_zero, zero_pow two_ne_zero, mul_zero, add_zero, sub_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with x hx
    have hx0 : 0 < x := by linarith
    have hr : Real.exp (-(2 * x)) ≤ x / (1 + x ^ 2) := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div,
        div_le_iff₀ hx0]
      nlinarith [Real.add_one_le_exp (2 * x)]
    have hpdf : gaussianPDFReal 0 1 x = Real.exp (-C - x ^ 2 / 2) := by
      rw [gaussianPDFReal_def, sub_eq_add_neg, Real.exp_add, Real.exp_neg, hC,
        Real.exp_log (by positivity), ← neg_div]
      simp only [NNReal.coe_one, mul_one, sub_zero]
    have h : Real.exp (-(2 * x) + (-C - x ^ 2 / 2)) ≤ Phi (-x) := by
      rw [Real.exp_add, ← hpdf]
      exact (mul_le_mul_of_nonneg_right hr (gaussianPDFReal_nonneg _ _ _)).trans
        (div_mul_gaussianPDFReal_lt_Phi_neg x).le
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) ((Real.le_log_iff_exp_le (Phi_pos _)).2 h)
    field_simp
    ring
  · filter_upwards [eventually_gt_atTop 0] with x hx
    rw [div_le_iff₀ (by positivity)]
    refine (Real.log_le_iff_le_exp (Phi_pos _)).2 ((Phi_neg_le_exp hx.le).trans_eq ?_)
    ring_nf

/-- **A threshold below `√(2u)` is exceeded with probability at least `e^{−u}`**: for `β < 1`,
`exp(−u) ≤ Φ(−√(2βu))` for all large `u`. For `β = 1` it fails, since
`Φ(−√(2u)) ≤ φ(√(2u)) / √(2u) = exp(−u) / √(4πu)`. -/
theorem eventually_exp_neg_le_Phi_neg_sqrt {β : ℝ} (hβ : β < 1) :
    ∀ᶠ u : ℝ in atTop, Real.exp (-u) ≤ Phi (-√(2 * β * u)) := by
  -- a larger `β` makes the right side smaller, so `β` may be taken positive
  obtain ⟨b, hb, hb1⟩ := exists_between (max_lt hβ one_pos : max β 0 < 1)
  have hb0 : 0 < b := (le_max_right _ _).trans_lt hb
  have hlt : -(1 / (2 * b)) < -(1 / 2 : ℝ) := by
    rw [neg_lt_neg_iff]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hy : Tendsto (fun u : ℝ ↦ √(2 * b * u)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_id.const_mul_atTop (by positivity))
  filter_upwards [hy.eventually (tendsto_log_Phi_neg_div_sq.eventually (lt_mem_nhds hlt)),
    eventually_gt_atTop 0] with u hu hu0
  rw [Real.sq_sqrt (by positivity), lt_div_iff₀ (by positivity),
    show -(1 / (2 * b)) * (2 * b * u) = -u by field_simp, Real.lt_log_iff_exp_lt (Phi_pos _)] at hu
  have hβb : β ≤ b := ((le_max_left _ _).trans_lt hb).le
  exact hu.le.trans (Phi_le_Phi (by gcongr))

end MathFinLib
