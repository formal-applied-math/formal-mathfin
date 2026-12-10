/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Init
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The Laplace transform of the exponential law

Mathlib has the density, the distribution function and the Gaussian moment generating function,
but no moment generating function of `expMeasure`. For `T ∼ Exp(r)`, `𝔼[e^{t T}] = r / (r − t)`
for `t < r`: the density `r e^{−r x}` on `(0, ∞)` times `e^{t x}` integrates to `r / (r − t)`
(`integral_exp_mul_Ioi`). For `t ≥ r` the integral diverges, so `t < r` is the true range; in the
Laplace form `𝔼[e^{−a T}] = r / (r + a)` it is `a > −r`.

## Main results

* `MathFin.mgf_id_expMeasure`: `mgf id (expMeasure r) t = r / (r - t)` for `0 < r`, `t < r`.
* `MathFin.integrable_exp_mul_expMeasure`: `e^{t x}` is integrable under `expMeasure r` for `t < r`.
* `MathFin.HasLaw.mgf_expMeasure`: the same for a random variable with law `expMeasure r`.
* `MathFin.HasLaw.mgf_neg_expMeasure`: the Laplace transform `𝔼[e^{−a T}] = r / (r + a)` for
  `a > −r`.
* `MathFin.integrable_exp_mul_expMeasure`, `MathFin.memLp_id_expMeasure`: `e^{t x}` is integrable
  against `expMeasure r` for `t < r`, so the identity has all moments.
* `MathFin.integral_id_expMeasure`, `MathFin.variance_id_expMeasure`: the mean `1/r` and the
  variance `1/r²` of `expMeasure r`, read off the derivatives of the moment generating function.

## References

* [Y. F. Saporito, *Stochastic Processes*][Saporito], B.2

## Tags

exponential distribution, Laplace transform, moment generating function, MSC 60E05, MSC 60E10
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

/-- **The moment generating function of the exponential law**:
`∫ e^{t x} d Exp(r)(x) = r / (r − t)` for `t < r`. -/
theorem mgf_id_expMeasure {r t : ℝ} (hr : 0 < r) (ht : t < r) :
    mgf id (expMeasure r) t = r / (r - t) := by
  have hmeas : Measurable (gammaPDF 1 r) :=
    (measurable_gammaPDFReal 1 r).ennreal_ofReal
  have hdens : ∀ x : ℝ, (gammaPDF 1 r x).toReal = gammaPDFReal 1 r x := fun x ↦
    ENNReal.toReal_ofReal (gammaPDFReal_nonneg one_pos hr x)
  unfold mgf expMeasure gammaMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hmeas
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [hdens, smul_eq_mul, id_eq]
  have hz : ∀ x, x ∉ Ici (0 : ℝ) → gammaPDFReal 1 r x * Real.exp (t * x) = 0 := fun x hx ↦ by
    have hx' : ¬ 0 ≤ x := hx
    simp [gammaPDFReal, hx']
  have h : ∀ x ∈ Ici (0 : ℝ),
      gammaPDFReal 1 r x * Real.exp (t * x) = r * Real.exp ((t - r) * x) := fun x hx ↦ by
    rw [gammaPDFReal, if_pos (show 0 ≤ x from hx)]
    simp only [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    setIntegral_congr_fun measurableSet_Ici h, integral_const_mul, integral_Ici_eq_integral_Ioi,
    integral_exp_mul_Ioi (sub_neg.2 ht), mul_zero, Real.exp_zero,
    show t - r = -(r - t) by ring, neg_div_neg_eq, mul_one_div]

/-- The exponential law has the exponential moment of every order `t < r`. -/
theorem integrable_exp_mul_expMeasure {r t : ℝ} (hr : 0 < r) (ht : t < r) :
    Integrable (fun x ↦ Real.exp (t * x)) (expMeasure r) :=
  Integrable.of_integral_ne_zero (by
    rw [show ∫ x, Real.exp (t * x) ∂(expMeasure r) = r / (r - t) from mgf_id_expMeasure hr ht]
    exact div_ne_zero hr.ne' (sub_pos.2 ht).ne')

/-- **The moment generating function of a random variable with exponential law.** -/
theorem _root_.ProbabilityTheory.HasLaw.mgf_expMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {T : Ω → ℝ} {r t : ℝ} (hT : HasLaw T (expMeasure r) P) (hr : 0 < r)
    (ht : t < r) : mgf T P t = r / (r - t) := by
  rw [← mgf_id_map hT.aemeasurable, hT.map_eq, mgf_id_expMeasure hr ht]

/-- **The Laplace transform of the exponential law**: `𝔼[e^{−a T}] = r / (r + a)` for
`T ∼ Exp(r)` and `a > −r`. -/
theorem _root_.ProbabilityTheory.HasLaw.mgf_neg_expMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {T : Ω → ℝ} {r a : ℝ} (hT : HasLaw T (expMeasure r) P) (hr : 0 < r)
    (ha : -r < a) : mgf T P (-a) = r / (r + a) := by
  rw [hT.mgf_expMeasure hr (by linarith), sub_neg_eq_add]

/-- **`e^{t x}` is integrable against the exponential law** for `t < r`. -/
theorem integrable_exp_mul_expMeasure {r t : ℝ} (hr : 0 < r) (ht : t < r) :
    Integrable (fun x : ℝ ↦ Real.exp (t * x)) (expMeasure r) := by
  have hmeas : Measurable (gammaPDF 1 r) := (measurable_gammaPDFReal 1 r).ennreal_ofReal
  have hdens : ∀ x : ℝ, (gammaPDF 1 r x).toReal = gammaPDFReal 1 r x := fun x ↦
    ENNReal.toReal_ofReal (gammaPDFReal_nonneg one_pos hr x)
  unfold expMeasure gammaMeasure
  rw [integrable_withDensity_iff_integrable_smul' hmeas
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have h : (fun x : ℝ ↦ (gammaPDF 1 r x).toReal • Real.exp (t * x))
      = (Ici (0 : ℝ)).indicator (fun x ↦ r * Real.exp ((t - r) * x)) := by
    funext x
    rw [hdens x, smul_eq_mul]
    by_cases hx : 0 ≤ x
    · rw [indicator_of_mem (mem_Ici.2 hx), gammaPDFReal, if_pos hx]
      simp only [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    · rw [indicator_of_notMem (by simpa using hx)]
      simp [gammaPDFReal, hx]
  rw [h]
  exact (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
    ((integrableOn_exp_mul_Ioi (sub_neg.2 ht) 0).const_mul r)).integrable_indicator
      measurableSet_Ici

/-- The exponential moment set of the exponential law has `0` in its interior. -/
theorem zero_mem_interior_integrableExpSet_expMeasure {r : ℝ} (hr : 0 < r) :
    (0 : ℝ) ∈ interior (integrableExpSet id (expMeasure r)) := by
  rw [mem_interior_iff_mem_nhds]
  exact Filter.mem_of_superset (Iio_mem_nhds hr) fun t ht ↦ integrable_exp_mul_expMeasure hr ht

/-- **The exponential law has all moments**: the identity is in `ℒᵖ` for every finite `p`. -/
theorem memLp_id_expMeasure {r : ℝ} (hr : 0 < r) (p : ℝ≥0) : MemLp id p (expMeasure r) :=
  memLp_of_mem_interior_integrableExpSet (zero_mem_interior_integrableExpSet_expMeasure hr) p

/-- The derivative of `t ↦ r / (r − t)` away from the pole. -/
private lemma hasDerivAt_div_sub {r t : ℝ} (ht : t < r) :
    HasDerivAt (fun u : ℝ ↦ r / (r - u)) (r / (r - t) ^ 2) t :=
  ((hasDerivAt_const t r).div ((hasDerivAt_id t).const_sub r) (sub_pos.2 ht).ne').congr_deriv
    (by simp)

/-- Near `0` the moment generating function of the exponential law is `r / (r − t)`. -/
private lemma mgf_id_expMeasure_eventuallyEq {r : ℝ} (hr : 0 < r) :
    mgf id (expMeasure r) =ᶠ[nhds 0] fun t ↦ r / (r - t) :=
  Filter.eventuallyEq_of_mem (Iio_mem_nhds hr) fun _ ht ↦ mgf_id_expMeasure hr ht

/-- **The mean of the exponential law**: `∫ x d Exp(r) = 1 / r`, the derivative at `0` of its moment
generating function `r / (r − t)`. -/
theorem integral_id_expMeasure {r : ℝ} (hr : 0 < r) : (expMeasure r)[id] = 1 / r := by
  rw [← deriv_mgf_zero (zero_mem_interior_integrableExpSet_expMeasure hr),
    (mgf_id_expMeasure_eventuallyEq hr).deriv_eq, (hasDerivAt_div_sub hr).deriv]
  simp only [sub_zero]
  field_simp

/-- **The variance of the exponential law**: `Var Exp(r) = 1 / r²`. The second moment is the second
derivative at `0` of the moment generating function `r / (r − t)`, which is `2 / r²`. -/
theorem variance_id_expMeasure {r : ℝ} (hr : 0 < r) : Var[id; expMeasure r] = 1 / r ^ 2 := by
  have h := zero_mem_interior_integrableExpSet_expMeasure hr
  have hd : deriv (mgf id (expMeasure r)) =ᶠ[nhds 0] fun t ↦ r / (r - t) ^ 2 :=
    ((mgf_id_expMeasure_eventuallyEq hr).deriv).trans
      (Filter.eventuallyEq_of_mem (Iio_mem_nhds hr) fun _ ht ↦ (hasDerivAt_div_sub ht).deriv)
  have h2 : (expMeasure r)[id ^ 2] = 2 / r ^ 2 := by
    rw [← iteratedDeriv_mgf_zero h 2, iteratedDeriv_succ, iteratedDeriv_one, hd.deriv_eq]
    have hd2 : HasDerivAt (fun t : ℝ ↦ r / (r - t) ^ 2) (2 / r ^ 2) 0 :=
      ((hasDerivAt_const (0 : ℝ) r).div (((hasDerivAt_id (0 : ℝ)).const_sub r).pow 2)
        (by simp [hr.ne'])).congr_deriv (by simp <;> field_simp <;> ring)
    rw [hd2.deriv]
  have h1 : (expMeasure r)[id] = 1 / r := integral_id_expMeasure hr
  have := isProbabilityMeasure_expMeasure hr
  rw [variance_eq_sub (by simpa using memLp_id_expMeasure hr 2), h2, h1]
  field_simp
  ring

end MathFin
