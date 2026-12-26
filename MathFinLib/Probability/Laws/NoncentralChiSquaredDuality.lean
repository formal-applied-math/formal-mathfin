/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Probability.Jumps.PoissonCounting
public import MathFinLib.Probability.Laws.NoncentralChiSquared

/-!
# Schroder's identity for the noncentral chi-squared law

Write `χ²(x; δ, λ)` for the distribution function of the noncentral chi-squared law with `δ` degrees
of freedom and noncentrality `λ`. For `ν > 0`, `λ ≥ 0` and `a ≥ 0`,

`λ^ν ∫_{(a, ∞)} z^{−ν} χ²(dz; 2ν + 2, λ) = χ²(λ; 2ν, a)`.

The threshold on the left is the noncentrality on the right. The density of the law with `2ν + 2`
degrees of freedom at `z`, times `(λ/z)^ν`, is the same density with its argument and its
noncentrality exchanged, so this is Schroder's integral of a density over its noncentrality.

The proof is by series. Both sides are the sum over `m, j ≥ 0` of
`(e^{−a/2} (a/2)^m / m!) · (e^{−λ/2} (λ/2)^{ν+m+j} / Γ(ν + m + j + 1))`: on the left the tail of a
gamma law with an integer shape is a finite Poisson sum, and on the right the distribution function
of a gamma law is the sum of all the later gaps between the gamma laws of shapes `s, s + 1, …`.

## Main results

* `gammaMeasure_Iic_eq_add`, `gammaMeasure_Iic_eq_tsum`: the gap between the distribution functions
  of the gamma laws of shapes `s` and `s + 1`, and the distribution function as a series.
* `gammaMeasure_Ioi_eq_sum`: the tail of a gamma law with an integer shape is a Poisson sum.
* `lintegral_Ioi_rpow_gammaMeasure`: a power lowers the shape of a gamma law.
* `tsum_sum_range_mul`: a sum over `m ≤ n` as a sum over `m` and `j = n − m`.
* `lintegral_Ioi_rpow_noncentralChiSquaredMeasure`: Schroder's identity.

## References

* [M. Schroder, *Computing the Constant Elasticity of Variance Option Pricing
  Formula*][Schroder1989], as quoted in
  [A. E. Lindsay and D. R. Brecher, *Simulation of the CEV process and the local martingale
  property*][LindsayBrecher2012], eq. (12)

## Tags

noncentral chi-squared, incomplete gamma function, Poisson sum, constant elasticity of variance,
MSC 60E05, MSC 33B20
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped NNReal ENNReal Nat

variable {ν s r t : ℝ}

/-- The gap between the distribution functions of the gamma laws of shapes `s` and `s + 1`. -/
theorem gammaMeasure_Iic_eq_add (hs : 0 < s) (hr : 0 < r) (ht : 0 ≤ t) :
    gammaMeasure s r (Set.Iic t) = ENNReal.ofReal (rexp (-(r * t)) * (r * t) ^ s / Gamma (s + 1))
      + gammaMeasure (s + 1) r (Set.Iic t) := by
  have h0 : 0 < s + 1 := by linarith
  rw [PoissonCounting.gammaMeasure_Iic hs hr ht, PoissonCounting.gammaMeasure_Iic h0 hr ht,
    ← ENNReal.ofReal_add (by have := Gamma_pos_of_pos h0; positivity)
      (intervalIntegral.integral_nonneg ht fun _ _ ↦ gammaPDFReal_nonneg h0 hr _),
    ← PoissonCounting.integral_gammaPDFReal_sub_succ hs hr ht, sub_add_cancel]

/-- **The distribution function of a gamma law as a series**: for shape `s > 0`, rate `r > 0` and
`t ≥ 0` it is `∑ⱼ e^{−rt} (rt)^{s+j} / Γ(s + j + 1)`. -/
theorem gammaMeasure_Iic_eq_tsum (hs : 0 < s) (hr : 0 < r) (ht : 0 ≤ t) :
    gammaMeasure s r (Set.Iic t)
      = ∑' j : ℕ, ENNReal.ofReal (rexp (-(r * t)) * (r * t) ^ (s + j) / Gamma (s + j + 1)) := by
  have hsum (n : ℕ) : gammaMeasure s r (Set.Iic t)
      = (∑ j ∈ Finset.range n,
          ENNReal.ofReal (rexp (-(r * t)) * (r * t) ^ (s + j) / Gamma (s + j + 1)))
        + gammaMeasure (s + n) r (Set.Iic t) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih, Finset.sum_range_succ, gammaMeasure_Iic_eq_add (s := s + n) (by positivity) hr ht,
        add_assoc]
      simp only [Nat.cast_succ, add_assoc]
  -- the remainder is at most `e^{rt} 2^{-(s + n)}`
  have hlim : Tendsto (fun n : ℕ ↦ gammaMeasure (s + n) r (Set.Iic t)) atTop (𝓝 0) := by
    have hb (n : ℕ) : gammaMeasure (s + n) r (Set.Iic t)
        ≤ ENNReal.ofReal (rexp (r * t) * (1 / 2) ^ s * (1 / 2) ^ n) := by
      have hsn : 0 < s + n := by positivity
      have := isProbabilityMeasure_gammaMeasure hsn hr
      have hm : ∫ x, rexp (-r * x) ∂gammaMeasure (s + n) r = (r / (r - -r)) ^ (s + n) :=
        GammaPoissonMixturePgf.mgf_id_gammaMeasure hsn hr (by linarith)
      have hq : r / (r - -r) = 1 / 2 := by field_simp; ring
      rw [hq] at hm
      have h := measure_le_le_exp_mul_mgf (μ := gammaMeasure (s + n) r) (X := id) t (t := -r)
        (by linarith) (.of_integral_ne_zero (hm ▸ (by positivity)))
      rw [← ofReal_measureReal]
      refine ENNReal.ofReal_le_ofReal (h.trans_eq ?_)
      rw [mgf, neg_neg]
      simp only [id, hm]
      rw [rpow_add_natCast (by norm_num), mul_assoc]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le) hb
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul (rexp (r * t) * (1 / 2) ^ s)
    simpa using ENNReal.tendsto_ofReal this
  refine tendsto_nhds_unique (l := atTop) (tendsto_const_nhds.congr hsum) ?_
  simpa using CompleteLattice.summable.hasSum.tendsto_sum_nat.add hlim

/-- The tail of a gamma law with an integer shape is a Poisson sum. -/
theorem gammaMeasure_Ioi_eq_sum (hr : 0 < r) (ht : 0 ≤ t) (n : ℕ) :
    gammaMeasure (n + 1) r (Set.Ioi t)
      = ∑ m ∈ Finset.range (n + 1), ENNReal.ofReal (rexp (-(r * t)) * (r * t) ^ m / m !) := by
  have hc (k : ℕ) : gammaMeasure (k + 1) r (Set.Ioi t)
      = 1 - gammaMeasure (k + 1) r (Set.Iic t) := by
    have := isProbabilityMeasure_gammaMeasure (a := (k : ℝ) + 1) (by positivity) hr
    rw [← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic]
  induction n with
  | zero =>
    rw [hc, Nat.cast_zero, zero_add, PoissonCounting.gammaMeasure_Iic one_pos hr ht,
      PoissonCounting.integral_gammaPDFReal_one hr ht, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (by
        have := exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hr.le ht)); linarith)]
    simp
  | succ n ih =>
    have := isProbabilityMeasure_gammaMeasure (a := (n : ℝ) + 1 + 1) (by positivity) hr
    have := isProbabilityMeasure_gammaMeasure (a := (n : ℝ) + 1) (by positivity) hr
    have h := gammaMeasure_Iic_eq_add (s := (n : ℝ) + 1) (by positivity) hr ht
    have h1 := prob_add_prob_compl (μ := gammaMeasure ((n : ℝ) + 1) r) (measurableSet_Iic (a := t))
    have h2 := prob_add_prob_compl (μ := gammaMeasure ((n : ℝ) + 1 + 1) r)
      (measurableSet_Iic (a := t))
    rw [Set.compl_Iic] at h1 h2
    rw [← h1, h, add_right_comm, add_comm, add_right_comm] at h2
    rw [Finset.sum_range_succ, ← ih, Nat.cast_succ]
    refine (ENNReal.add_left_inj (measure_ne_top (gammaMeasure ((n : ℝ) + 1 + 1) r)
      (Set.Iic t))).1 (h2.trans ?_)
    rw [← Nat.cast_succ, rpow_natCast, Gamma_nat_eq_factorial]
    ring

/-- The power `z^{−ν}` lowers the shape of a gamma law by `ν`. -/
theorem lintegral_Ioi_rpow_gammaMeasure (hν : 0 < ν) {a : ℝ} (ha : 0 ≤ a) (hr : 0 < r)
    (hs : 0 < s) :
    ∫⁻ z in Set.Ioi a, ENNReal.ofReal (z ^ (-ν)) ∂gammaMeasure (ν + s) r
      = ENNReal.ofReal (r ^ ν * Gamma s / Gamma (ν + s)) * gammaMeasure s r (Set.Ioi a) := by
  have h1 := Gamma_pos_of_pos hs
  have h2 := Gamma_pos_of_pos (add_pos hν hs)
  have hm (b : ℝ) : Measurable (gammaPDF b r) := (measurable_gammaPDFReal b r).ennreal_ofReal
  rw [gammaMeasure, gammaMeasure, withDensity_apply _ measurableSet_Ioi,
    setLIntegral_withDensity_eq_setLIntegral_mul _ (hm _) (by fun_prop) measurableSet_Ioi,
    ← lintegral_const_mul _ (hm _)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
  have hz0 : 0 < z := ha.trans_lt hz
  simp only [Pi.mul_apply, gammaPDF]
  rw [← ENNReal.ofReal_mul (gammaPDFReal_nonneg (add_pos hν hs) hr z),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [gammaPDFReal, ite_eq_left hz0.le]
  rw [rpow_add hr, show ν + s - 1 = ν + (s - 1) by ring, rpow_add hz0, rpow_neg hz0.le]
  field_simp

/-- The sum of `f m * g n` over the pairs `m ≤ n`, written as a sum over `m` and the difference
`j = n - m`. -/
theorem tsum_sum_range_mul (f g : ℕ → ℝ≥0∞) :
    ∑' n, ∑ m ∈ Finset.range (n + 1), f m * g n = ∑' m, ∑' j, f m * g (m + j) := by
  rw [← tsum_prod (f := fun m j ↦ f m * g (m + j)),
    ← (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).tsum_eq, tsum_sigma']
  refine tsum_congr fun n ↦ ?_
  simp only [Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply]
  rw [Finset.tsum_subtype (Finset.antidiagonal n) fun x ↦ f x.1 * g (x.1 + x.2),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))]

/-- **Schroder's identity**: for `ν > 0`, a noncentrality `lam ≥ 0` and a threshold `a ≥ 0`,
`lam^ν · E[Z^{−ν}; Z > a] = P(Z' ≤ lam)`, with `Z` noncentral chi-squared with `2ν + 2` degrees of
freedom and noncentrality `lam`, and `Z'` with `2ν` degrees of freedom and noncentrality `a`. -/
theorem lintegral_Ioi_rpow_noncentralChiSquaredMeasure (hν : 0 < ν) (lam a : ℝ≥0) :
    ENNReal.ofReal ((lam : ℝ) ^ ν)
        * ∫⁻ z in Set.Ioi (a : ℝ), ENNReal.ofReal (z ^ (-ν))
            ∂noncentralChiSquaredMeasure (2 * ν + 2) lam
      = noncentralChiSquaredMeasure (2 * ν) a (Set.Iic (lam : ℝ)) := by
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  have hbind (δ : ℝ) (l : ℝ≥0) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
      ∫⁻ z, f z ∂noncentralChiSquaredMeasure δ l
        = ∑' n : ℕ, (∫⁻ z, f z ∂gammaMeasure (δ / 2 + n) (1 / 2))
            * ENNReal.ofReal (rexp (-(l / 2)) * (l / 2) ^ n / n !) := by
    rw [noncentralChiSquaredMeasure, Measure.lintegral_bind Measurable.of_discrete.aemeasurable
      hf.aemeasurable, lintegral_countable']
    simp only [poissonMeasure_singleton, NNReal.coe_div, NNReal.coe_ofNat]
  have hf : Measurable fun z : ℝ ↦ ENNReal.ofReal (z ^ (-ν)) := by fun_prop
  rw [← lintegral_indicator measurableSet_Ioi, hbind _ _ (hf.indicator measurableSet_Ioi),
    ← lintegral_indicator_one measurableSet_Iic,
    hbind _ _ (measurable_one.indicator measurableSet_Iic), ← ENNReal.tsum_mul_left]
  simp only [lintegral_indicator measurableSet_Ioi, lintegral_indicator_one measurableSet_Iic]
  set P : ℕ → ℝ≥0∞ := fun m ↦ ENNReal.ofReal (rexp (-(a / 2)) * (a / 2) ^ m / m !)
  set Q : ℕ → ℝ≥0∞ := fun n ↦
    ENNReal.ofReal (rexp (-(lam / 2)) * (lam / 2) ^ (ν + n) / Gamma (ν + n + 1))
  trans ∑' n, ∑ m ∈ Finset.range (n + 1), P m * Q n
  · refine tsum_congr fun n ↦ ?_
    have hG := Gamma_pos_of_pos (show 0 < ν + n + 1 by positivity)
    have hw : ENNReal.ofReal ((lam : ℝ) ^ ν)
        * ENNReal.ofReal ((1 / 2) ^ ν * Gamma (n + 1) / Gamma (ν + (n + 1)))
        * ENNReal.ofReal (rexp (-(lam / 2)) * (lam / 2) ^ n / n !) = Q n := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [rpow_add_of_nonneg (by positivity) hν.le (by positivity), rpow_natCast,
        div_rpow (by positivity) (by norm_num), Gamma_nat_eq_factorial, div_rpow (by norm_num)
        (by norm_num), one_rpow, add_assoc]
      field_simp
    rw [show (2 * ν + 2) / 2 + n = ν + ((n : ℝ) + 1) by ring,
      lintegral_Ioi_rpow_gammaMeasure hν a.coe_nonneg hr (by positivity),
      gammaMeasure_Ioi_eq_sum hr a.coe_nonneg, ← Finset.sum_mul, ← hw]
    simp only [P, one_div, inv_mul_eq_div]
    ring
  · rw [tsum_sum_range_mul]
    refine tsum_congr fun m ↦ ?_
    rw [ENNReal.tsum_mul_left, mul_comm, show 2 * ν / 2 + m = ν + (m : ℝ) by ring,
      gammaMeasure_Iic_eq_tsum (by positivity) hr lam.coe_nonneg]
    congr 1
    refine tsum_congr fun j ↦ ?_
    simp only [Q, one_div, inv_mul_eq_div, Nat.cast_add, add_assoc]

end MathFinLib
