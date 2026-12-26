/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFinLib.Probability.Gaussian.GaussianSquareMGF
public import MathFinLib.Probability.Jumps.CompoundPoissonLaw
public import MathFinLib.Probability.Laws.Esscher
public import MathFinLib.Probability.Laws.GammaPoissonMixturePgf
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Exponential

/-!
# The noncentral chi-squared law

The noncentral chi-squared law with `δ` degrees of freedom and noncentrality `λ` is the
`Poisson(λ/2)` mixture of the gamma laws of shape `δ/2 + n` and rate `1/2`. The degrees of freedom
are any positive real.

Its moment-generating function is that of `Gamma(δ/2, 1/2)` times the compound-Poisson one with rate
`λ/2` and `Exp(1/2)` claims, `(1 − 2t)^{−δ/2} · e^{λt/(1 − 2t)}` for `t < 1/2`. For an integer
number of degrees of freedom the sum of the squares of independent unit normals has the same
function near `0`, hence the same law.

## Main definitions

* `noncentralChiSquaredMeasure δ λ`: the law, a measure on `ℝ`.

## Main results

* `noncentralChiSquaredMeasure_zero`: at `λ = 0` it is the gamma law of shape `δ/2` and rate `1/2`;
  for `δ > 0` this is the central chi-squared law.
* `isProbabilityMeasure_noncentralChiSquaredMeasure`: it is a probability measure for `δ > 0`.
* `mgf_id_noncentralChiSquaredMeasure`: its moment-generating function for `t < 1/2`.
* `integral_exp_neg_mul_noncentralChiSquaredMeasure`: its Laplace transform for `s > −1/2`.
* `hasLaw_sum_sq_noncentralChiSquaredMeasure`: a sum of squares of independent unit-variance
  Gaussians is noncentral chi-squared, with one degree of freedom per summand and noncentrality the
  sum of the squared means.

## References

* [N. L. Johnson, S. Kotz and N. Balakrishnan, *Continuous Univariate Distributions,
  Vol.~2*][JohnsonKotzBalakrishnan1995], ch. 29

## Tags

noncentral chi-squared, Poisson–gamma mixture, Laplace transform, sum of squares, squared Bessel,
square-root process, MSC 60E05, MSC 60E10
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Real
open GammaPoissonMixturePgf
open scoped NNReal ENNReal

/-- The **noncentral chi-squared law** with `δ` degrees of freedom and noncentrality `lam`: the
`Poisson(lam/2)` mixture over `n` of the gamma laws of shape `δ/2 + n` and rate `1/2`. It is the
textbook law for `δ > 0`; no property is claimed for `δ ≤ 0`. -/
noncomputable def noncentralChiSquaredMeasure (δ : ℝ) (lam : ℝ≥0) : Measure ℝ :=
  (poissonMeasure (lam / 2)).bind fun n ↦ gammaMeasure (δ / 2 + n) (1 / 2)

variable {δ : ℝ}

/-- At noncentrality `0` the Poisson index is `0` almost surely, and the law is the gamma law of
shape `δ/2` and rate `1/2`. For `δ > 0` this is the central chi-squared law with `δ` degrees of
freedom. -/
theorem noncentralChiSquaredMeasure_zero (δ : ℝ) :
    noncentralChiSquaredMeasure δ 0 = gammaMeasure (δ / 2) (1 / 2) := by
  rw [noncentralChiSquaredMeasure, zero_div, poissonMeasure_zero,
    Measure.dirac_bind .of_discrete, Nat.cast_zero, add_zero]

/-- For `δ > 0` every gamma law in the mixture is a probability measure, so the mixture is one. -/
theorem isProbabilityMeasure_noncentralChiSquaredMeasure (hδ : 0 < δ) (lam : ℝ≥0) :
    IsProbabilityMeasure (noncentralChiSquaredMeasure δ lam) :=
  isProbabilityMeasure_bind (Measurable.of_discrete).aemeasurable
    (ae_of_all _ fun n ↦ isProbabilityMeasure_gammaMeasure (by positivity) (by norm_num))

/-- **The moment-generating function of the noncentral chi-squared law**: for `δ > 0` and
`t < 1/2`, `E[e^{tX}] = (1 − 2t)^{−δ/2} · e^{λt/(1 − 2t)}`. The `n`-th mixture component has the
function of `Gamma(δ/2, 1/2)` times that of a sum of `n` independent `Exp(1/2)` variables, so the
Poisson mixture leaves the compound-Poisson function `compoundPoisson_mgf`. -/
theorem mgf_id_noncentralChiSquaredMeasure (hδ : 0 < δ) (lam : ℝ≥0) {t : ℝ} (ht : t < 1 / 2) :
    mgf id (noncentralChiSquaredMeasure δ lam) t
      = (1 - 2 * t) ^ (-(δ / 2)) * exp (lam * t / (1 - 2 * t)) := by
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  have hq : 0 < 1 - 2 * t := by linarith
  have hM : (1 : ℝ) / 2 / (1 / 2 - t) = (1 - 2 * t)⁻¹ := by
    rw [inv_eq_one_div, div_eq_div_iff (by linarith) hq.ne']
    ring
  have hgamma {a : ℝ} (ha : 0 < a) :
      ∫ x, rexp (t * x) ∂gammaMeasure a (1 / 2) = (1 - 2 * t)⁻¹ ^ a := by
    exact (mgf_id_gammaMeasure ha hr ht).trans (by rw [hM])
  have hcomp (n : ℕ) : ∫⁻ x, ENNReal.ofReal (rexp (t * x)) ∂gammaMeasure (δ / 2 + n) (1 / 2)
      = ENNReal.ofReal ((1 - 2 * t)⁻¹ ^ (δ / 2) * (1 - 2 * t)⁻¹ ^ n) := by
    have h := hgamma (a := δ / 2 + n) (by positivity)
    rw [← ofReal_integral_eq_lintegral_ofReal
      (.of_integral_ne_zero (h ▸ (rpow_pos_of_pos (inv_pos.2 hq) _).ne'))
      (ae_of_all _ fun _ ↦ (exp_pos _).le), h, rpow_add_natCast (inv_pos.2 hq).ne']
  -- the `n` factors are those of `n` independent `Exp(1/2)` claims
  have hmix : ∫ n, (1 - 2 * t)⁻¹ ^ n ∂poissonMeasure (lam / 2)
      = exp ((lam / 2 : ℝ≥0) * ((1 - 2 * t)⁻¹ - 1)) := by
    have := isProbabilityMeasure_expMeasure hr
    obtain ⟨h, hlaw⟩ := isCompoundPoisson_canonical (lam / 2) (expMeasure (1 / 2))
    have hsum := compoundPoisson_mgf (lam / 2) t _ h.iIndepFun_X h.identDistrib_X
    simp only [mgf_range_sum_of_iid t _ h.iIndepFun_X h.identDistrib_X] at hsum
    have hclaim : mgf (fun p : ℕ × (ℕ → ℝ) ↦ p.2 0)
        ((poissonMeasure (lam / 2)).prod (Measure.infinitePi fun _ : ℕ ↦ expMeasure (1 / 2))) t
          = (1 - 2 * t)⁻¹ := by
      rw [← mgf_id_map (hlaw 0).aemeasurable, (hlaw 0).map_eq]
      exact (hgamma one_pos).trans (rpow_one _)
    rwa [hclaim] at hsum
  have hlint : ∫⁻ x, ENNReal.ofReal (rexp (t * x)) ∂noncentralChiSquaredMeasure δ lam
      = ENNReal.ofReal ((1 - 2 * t)⁻¹ ^ (δ / 2)
          * ∫ n, (1 - 2 * t)⁻¹ ^ n ∂poissonMeasure (lam / 2)) := by
    rw [noncentralChiSquaredMeasure, Measure.lintegral_bind Measurable.of_discrete.aemeasurable
      (by fun_prop), lintegral_congr hcomp, ← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal
        ((PoissonPgf.integrable_pow_poissonMeasure _ _).const_mul _)
        (ae_of_all _ fun _ ↦ by positivity)]
  simp only [mgf, id_eq]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (exp_pos _).le) (by fun_prop),
    hlint, hmix, ENNReal.toReal_ofReal (by positivity), inv_rpow hq.le, ← rpow_neg hq.le]
  congr 2
  push_cast
  field_simp
  ring

/-- **The Laplace transform of the noncentral chi-squared law**: for `δ > 0` degrees of freedom,
noncentrality `lam ≥ 0` and `s > −1/2`, `E[e^{−sX}] = (1 + 2s)^{−δ/2} · e^{−λs/(1 + 2s)}`. -/
theorem integral_exp_neg_mul_noncentralChiSquaredMeasure (hδ : 0 < δ) (lam : ℝ≥0) {s : ℝ}
    (hs : -(1 / 2) < s) :
    ∫ x, rexp (-(s * x)) ∂noncentralChiSquaredMeasure δ lam
      = (1 + 2 * s) ^ (-(δ / 2)) * exp (-(lam * s) / (1 + 2 * s)) := by
  simpa only [mgf, id_eq, neg_mul, mul_neg, sub_neg_eq_add] using
    mgf_id_noncentralChiSquaredMeasure hδ lam (t := -s) (by linarith)

/-- **A sum of squares of independent unit normals is noncentral chi-squared**: if the `Xᵢ`,
`i` in a nonempty finite type, are independent with `Xᵢ ~ N(mᵢ, 1)`, then `∑ Xᵢ²` has the
noncentral chi-squared law with as many degrees of freedom as summands and noncentrality `∑ mᵢ²`. -/
theorem hasLaw_sum_sq_noncentralChiSquaredMeasure {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [Fintype ι] [Nonempty ι] {X : ι → Ω → ℝ} {m : ι → ℝ}
    (hX : ∀ i, HasLaw (X i) (gaussianReal (m i) 1) P) (hind : iIndepFun X P) :
    HasLaw (fun ω ↦ ∑ i, X i ω ^ 2)
      (noncentralChiSquaredMeasure (Fintype.card ι) (∑ i, m i ^ 2).toNNReal) P := by
  have := hind.isProbabilityMeasure
  have hδ : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hmeas : AEMeasurable (fun ω ↦ ∑ i, X i ω ^ 2) P :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦ (hX i).aemeasurable.pow_const 2
  have := isProbabilityMeasure_noncentralChiSquaredMeasure hδ (∑ i, m i ^ 2).toNNReal
  have := (Measure.isProbabilityMeasure_map_iff hmeas).2 hind.isProbabilityMeasure
  refine ⟨hmeas, (measure_eq_of_mgf_id_eventuallyEq ?_ ?_).symm⟩
  · refine mem_interior.2 ⟨Set.Iio (1 / 2), fun t ht ↦ ?_, isOpen_Iio, by norm_num⟩
    refine mgf_pos_iff.1 ?_
    rw [mgf_id_noncentralChiSquaredMeasure hδ _ ht]
    exact mul_pos (rpow_pos_of_pos (by linarith [Set.mem_Iio.1 ht]) _) (exp_pos _)
  filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)] with t (ht : t < 1 / 2)
  have hq : 0 < 1 - 2 * t := by linarith
  have hsq (i : ι) : mgf (fun ω ↦ X i ω ^ 2) P t
      = exp (t * m i ^ 2 / (1 - 2 * t)) / √(1 - 2 * t) := by
    have h := mgf_sq_gaussianReal (m i) 1 (t := t) (by simpa using by linarith)
    rw [NNReal.coe_one, mul_one, ← (hX i).map_eq, mgf_map (hX i).aemeasurable (by fun_prop)] at h
    exact h
  have hsum := (hind.comp (fun _ x ↦ x ^ 2) fun _ ↦ by fun_prop).mgf_sum₀ (t := t)
    (s := Finset.univ) fun i ↦ (hX i).aemeasurable.pow_const 2
  simp only [Function.comp_def, Finset.sum_fn, hsq] at hsum
  rw [mgf_id_noncentralChiSquaredMeasure hδ _ ht, mgf_id_map hmeas, hsum,
    Finset.prod_div_distrib, ← exp_sum, Finset.prod_const, Finset.card_univ, ← Finset.sum_div,
    ← Finset.mul_sum, Real.coe_toNNReal _ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    rpow_neg hq.le, show (Fintype.card ι : ℝ) / 2 = (1 / 2) * Fintype.card ι by ring,
    rpow_mul_natCast hq.le, ← sqrt_eq_rpow, inv_mul_eq_div, mul_comm t]

end MathFinLib
