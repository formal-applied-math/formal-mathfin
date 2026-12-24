/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib

/-!
# How fast does a rate forget which scenario it started from?

A desk models the gap `X` between a short rate and its long-run mean, in percentage points, by
`dX = -X dt - 2 dB`. It has two scenarios for today's gap, `1` and `3`, and gives each the weight
one. The total weight is `2`: the forward equation takes any finite initial law. The desk follows
the law through the pairing of its density `p_t` with `sin`, one of the waves in which a law is
expanded.

The pairing has a closed form (`integral_sin_mul_density`). Its rate of change is, by the weak
forward equation, the pairing of `p_t` with the generator `-y cos y - 2 sin y`. That function is
unbounded, and its integral against `p_t` is found here without computing it: it is the derivative
of the closed form (`integral_generator_sin_mul_density`).

**Source of inputs.** The numbers are illustrative.

**Limits.** `p_t` is the mixture of the two transition densities. That it is the law of a solution
started from the two scenarios is not proved.

## Main results

* `integral_sin_mul_density`: the pairing of the density with `sin` at every `t > 0`.
* `integral_generator_sin_mul_density`: the pairing with the generator of `sin`.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], §3.3

## Tags

Ornstein–Uhlenbeck process, forward equation, scenario analysis, short rate, JEL E43, MSC 60J60
-/

@[expose] public section

namespace MathFinLib.Examples.TwoRateScenarios

open MeasureTheory ProbabilityTheory MathFinLib.OUSemigroup

/-- Today's gap is `1` or `3`, each with weight one. -/
noncomputable def scenarios : Measure ℝ := .dirac 1 + .dirac 3

instance : IsFiniteMeasure scenarios := by unfold scenarios; infer_instance

private lemma ouSemigroup_sin {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ouSemigroup Real.sin (-2) 1 t x
      = Real.exp (Real.exp (-t) ^ 2 - 1) * Real.sin (Real.exp (-t) * x) := by
  have hσ : (-2 : ℝ) ≠ 0 := by norm_num
  have hv : ouVar (-2) 1 t = 2 * (1 - Real.exp (-t) ^ 2) := by
    rw [ouVar, ouHeatTime, ← Real.exp_nat_mul]
    push_cast
    ring_nf
  rw [← ouSemigroup_eq_expectation_of_hasLaw Real.continuous_sin hσ one_pos ht HasLaw.id]
  set m := Real.exp (-(1 * t)) * x with hm
  have hi : Integrable (fun y : ℝ ↦ Complex.exp (y * Complex.I))
      (gaussianReal m (ouVar (-2) 1 t).toNNReal) :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop)
      (ae_of_all _ fun y ↦ (Complex.norm_exp_ofReal_mul_I y).le)
  have h := charFun_gaussianReal (μ := m) (v := (ouVar (-2) 1 t).toNNReal) 1
  rw [charFun_apply_real] at h
  simp only [Complex.ofReal_one, one_mul] at h
  have h2 := congrArg Complex.im h
  rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hi] at h2
  have h3 (v : ℝ) : (m * Complex.I - v * 1 ^ 2 / 2 : ℂ) = ((-(v / 2) : ℝ) : ℂ) + m * Complex.I := by
    push_cast
    ring
  rw [h3, Complex.exp_add, ← Complex.ofReal_exp, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_im, Real.coe_toNNReal _ (ouVar_pos hσ one_pos ht).le] at h2
  simp only [Complex.imCLM_apply, Complex.exp_ofReal_mul_I_im] at h2
  simp only [id_eq]
  rw [h2, hv, hm, one_mul]
  congr 2
  ring

/-- The pairing of the density with `sin`: each scenario decays towards the mean, and the noise
damps the wave. -/
theorem integral_sin_mul_density {t : ℝ} (ht : 0 < t) :
    ∫ y, Real.sin y * ouMarginalDensity (-2) 1 scenarios t y
      = Real.exp (Real.exp (-t) ^ 2 - 1)
        * (Real.sin (Real.exp (-t)) + Real.sin (Real.exp (-t) * 3)) := by
  rw [integral_mul_ouMarginalDensity (by norm_num) one_pos ht Real.measurable_sin
    Real.abs_sin_le_one, scenarios, integral_add_measure (integrable_dirac (by finiteness))
    (integrable_dirac (by finiteness)), integral_dirac, integral_dirac, ouSemigroup_sin ht,
    ouSemigroup_sin ht, mul_one, mul_add]

/-- **The pairing with the generator of `sin`**, an unbounded function, read off the closed form by
the weak forward equation. -/
theorem integral_generator_sin_mul_density {t : ℝ} (ht : 0 < t) :
    ∫ y, (-(y * Real.cos y) - 2 * Real.sin y) * ouMarginalDensity (-2) 1 scenarios t y
      = -(Real.exp (-t) * Real.exp (Real.exp (-t) ^ 2 - 1)
        * (2 * Real.exp (-t) * (Real.sin (Real.exp (-t)) + Real.sin (Real.exp (-t) * 3))
          + Real.cos (Real.exp (-t)) + 3 * Real.cos (Real.exp (-t) * 3))) := by
  have h := hasDerivAt_integral_mul_ouMarginalDensity (σ := -2) (κ := 1) (μ := scenarios)
    (by norm_num) one_pos ht Real.hasDerivAt_sin Real.hasDerivAt_cos Real.continuous_sin.neg
    Real.abs_sin_le_one Real.abs_cos_le_one (fun y ↦ (abs_neg _).trans_le (Real.abs_sin_le_one y))
    ((integrable_dirac (by finiteness)).add_measure (integrable_dirac (by finiteness)))
  have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  have hc := (((he.fun_pow 2).sub_const 1).exp.fun_mul (he.sin.fun_add (he.mul_const 3).sin))
  have hu := h.unique (hc.congr_of_eventuallyEq
    ((lt_mem_nhds ht).mono fun s hs ↦ integral_sin_mul_density hs))
  convert hu using 1
  · congr 1 with y
    rw [ouGenerator]
    ring
  · push_cast
    ring

end MathFinLib.Examples.TwoRateScenarios
