/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Foundation.Barrier
public import MathFin.Models.BlackScholes.American.Stopping.Canonical.BoundarySemicontinuity
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Complex.CauchyIntegral

/-! # The rate transform in its initial half-plane

The rate transform `rateTransform T f z = ∫ t in (T, ∞), exp (z t) f t` is holomorphic on
the half-plane `re z < R` whenever `f` is measurable and `‖f t‖ ≤ B exp (-R t)` for
`t > T`. Applied to the `n`-th power of the canonical log gap `logGap k h` (the log
boundary minus the log of the perpetual floor), it is analytic on
`re z < n · speed k h ^ 2`. These statements use the actual stopping threshold and assume
no analytic continuation.

## Main definitions

* `rateKernel f z t`: the integrand `exp (z t) f t`.
* `rateTransform T f z`: the integral of `rateKernel f z` over `(T, ∞)`.

## Main results

* `rate_integrable`: the kernel is integrable on `(T, ∞)` when `re z < R`.
* `rate_deriv`: the complex derivative of `rateTransform T f` is the transform of `t f t`.
* `rate_analytic`: `rateTransform T f` is analytic on `{z | re z < R}`.
* `power_decay`: `‖logGap k h t ^ n‖ ≤ B exp (-n · speed k h ^ 2 · t)` for `t > 0`.
* `canonical_rate_analytic`: the transform of `logGap k h ^ n` from `0` is analytic on
  `re z < n · speed k h ^ 2`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

American put, exercise boundary, Laplace transform, holomorphy, exponential decay,
MSC 35R35, MSC 44A10, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper
open MeasureTheory Set Filter Stopping
open scoped Topology
noncomputable section

/-- The integrand of the rate transform: `exp (z t) f t`. -/
def rateKernel (f : ℝ → ℂ) (z : ℂ) (t : ℝ) : ℂ := Complex.exp (z * t) * f t

/-- The rate transform of `f` from `T`: the integral of `exp (z t) f t` over `t ∈ (T, ∞)`. -/
def rateTransform (T : ℝ) (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in Ioi T, rateKernel f z t

variable {f : ℝ → ℂ} {T B R k h : ℝ} {z : ℂ}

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

theorem measurable_log_gap (hk : 0 < k) (h : ℝ) : Measurable (logGap k h) := by
  have hm : Measurable (canonicalStockBoundary k h) :=
    (canonicalStockBoundary_antitone hk.le).measurable
  unfold logGap maturityLogBoundary canonicalLogBoundary
  fun_prop

theorem power_decay (hk : 0 < k) (hh : 0 ≤ h) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t > (0 : ℝ), ‖(logGap k h ^ n) t‖ ≤
      B * Real.exp (-((n : ℝ)*speed k h ^ 2)*t) := by
  let a := (k-h-1)/2
  let s := floorBoundary k h
  have hs : 0 < s := floor_pos hk h
  let M := 4 * (Real.exp |a| * Real.exp (|a| * (-Real.log s))) / s
  refine ⟨M^n, by unfold M; positivity, ?_⟩
  intro t ht
  rw [Pi.pow_apply,norm_pow]
  apply (pow_le_pow_left₀ (norm_nonneg _) (log_gap_bound hk hh ht) n).trans_eq
  rw [mul_pow,← Real.exp_nat_mul]
  unfold M a s
  ring_nf

theorem canonical_rate_analytic (hk : 0 < k) (hh : 0 ≤ h) (n : ℕ) :
    AnalyticOnNhd ℂ (rateTransform 0 (logGap k h ^ n))
      {z | z.re < (n : ℝ)*speed k h ^ 2} := by
  obtain ⟨B,hB,hb⟩ := power_decay hk hh n
  exact rate_analytic ((measurable_log_gap hk h).pow_const n) le_rfl hB hb

end
end MathFin.BlackScholes.AmericanPut.Hyper
