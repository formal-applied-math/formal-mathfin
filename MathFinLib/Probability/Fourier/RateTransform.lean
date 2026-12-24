/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The one-sided Laplace transform with positive exponent

## Main definitions

* `rateKernel`: the kernel `exp (z * t) * f t`.
* `rateTransform`: the integral of that kernel over positive times beyond a cutoff.

## Main results

* `rate_analytic`: an exponentially decaying function has a holomorphic rate transform
  in the half-plane to the left of its decay exponent.

## Tags

Laplace transform, holomorphy, MSC 44A10
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper

open MeasureTheory Set Filter
open scoped Topology
noncomputable section

/-- The integrand of the rate transform: `exp (z t) f t`. -/
def rateKernel (f : ℝ → ℂ) (z : ℂ) (t : ℝ) : ℂ := Complex.exp (z * t) * f t

/-- The rate transform of `f` from `T`: the integral of `exp (z t) f t` over `t ∈ (T, ∞)`. -/
def rateTransform (T : ℝ) (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in Ioi T, rateKernel f z t

variable {f : ℝ → ℂ} {T B R : ℝ} {z : ℂ}

private theorem kernel_meas (hf : Measurable f) (z : ℂ) :
    Measurable (rateKernel f z) := by
  unfold rateKernel
  fun_prop

private theorem kernel_bound {t : ℝ} (hb : ‖f t‖ ≤ B * Real.exp (-R*t)) (z : ℂ) :
    ‖rateKernel f z t‖ ≤ B * Real.exp ((z.re-R)*t) := by
  rw [rateKernel,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero]
  apply (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans_eq
  rw [mul_left_comm,← Real.exp_add]
  ring_nf

theorem rate_integrable (hf : Measurable f) (hb : ∀ t > T, ‖f t‖ ≤ B * Real.exp (-R*t))
    (hz : z.re < R) : IntegrableOn (rateKernel f z) (Ioi T) := by
  apply Integrable.mono' ((integrableOn_exp_mul_Ioi (sub_neg.mpr hz) T).const_mul B)
    (kernel_meas hf z).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact kernel_bound (hb t ht) z

theorem rate_deriv (hf : Measurable f) (hT : 0 ≤ T) (hB : 0 ≤ B)
    (hb : ∀ t > T, ‖f t‖ ≤ B * Real.exp (-R*t)) (hz : z.re < R) :
    HasDerivAt (rateTransform T f) (rateTransform T (fun t => t * f t) z) z := by
  let δ := (R-z.re)/3
  have hδ : 0 < δ := by unfold δ; linarith
  let U := {x : ℂ | x.re < R - 2*δ}
  have hU : U ∈ 𝓝 z := (isOpen_lt Complex.continuous_re continuous_const).mem_nhds
    (show z.re < R - 2*δ by unfold δ; linarith)
  have hd : ∀ t : ℝ, ∀ x : ℂ, HasDerivAt (fun y => rateKernel f y t)
      (rateKernel (fun u => u * f u) x t) x := by
    intro t x
    unfold rateKernel
    simpa only [id_eq,one_mul,mul_assoc] using
      (((hasDerivAt_id' x).mul_const (t : ℂ)).cexp.mul_const (f t))
  have hbound : ∀ᵐ t ∂volume.restrict (Ioi T), ∀ x ∈ U,
      ‖rateKernel (fun u => u * f u) x t‖ ≤ (B/δ) * Real.exp (-δ*t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro x hx
    change x.re < R - 2*δ at hx
    have ht0 := hT.trans (le_of_lt (show T < t from ht))
    have ht' : t ≤ Real.exp (δ*t) / δ := by
      rw [le_div_iff₀ hδ]
      linarith [Real.add_one_le_exp (δ*t)]
    have he : rateKernel (fun u => u * f u) x t = (t : ℂ) * rateKernel f x t := by
      unfold rateKernel
      ring
    rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht0]
    apply (mul_le_mul ht' (kernel_bound (hb t ht) x) (norm_nonneg _)
      (div_nonneg (Real.exp_pos _).le hδ.le)).trans
    rw [show Real.exp (δ*t) / δ * (B * Real.exp ((x.re-R)*t)) =
      B/δ * (Real.exp (δ*t) * Real.exp ((x.re-R)*t)) by ring, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (div_nonneg hB hδ.le)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi T)) (F := rateKernel f)
    (F' := rateKernel (fun t => t * f t)) hU
    (Eventually.of_forall fun x => (kernel_meas hf x).aestronglyMeasurable)
    (rate_integrable hf hb hz) (kernel_meas (by fun_prop) z).aestronglyMeasurable
    hbound ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hδ) T).const_mul (B/δ))
    (Eventually.of_forall fun t x _ => hd t x)).2

theorem rate_analytic (hf : Measurable f) (hT : 0 ≤ T) (hB : 0 ≤ B)
    (hb : ∀ t > T, ‖f t‖ ≤ B * Real.exp (-R*t)) :
    AnalyticOnNhd ℂ (rateTransform T f) {z | z.re < R} :=
  DifferentiableOn.analyticOnNhd (fun _ hz =>
    (rate_deriv hf hT hB hb hz).differentiableAt.differentiableWithinAt)
    (isOpen_lt Complex.continuous_re continuous_const)

end
end MathFinLib.BlackScholes.AmericanPut.Hyper
