/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Foundation.Parametric
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Analytic.Uniqueness

/-! # Uniqueness from a tail of the Laplace transform

A continuous integrable function that vanishes on `(-∞, 0]` and whose Laplace transform vanishes
at `z²` for all sufficiently large real `z` is identically zero.

## Main results

* `lap_unique`: if `f` is continuous and integrable, `f t = 0` for `t ≤ 0`, and
  `∫ t, exp (-z² t) f t = 0` for all sufficiently large `z`, then `f = 0`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

Laplace transform, uniqueness, analytic continuation, Fourier transform, MSC 44A10, MSC 35R35,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper.Wall
open Filter Set MeasureTheory
open scoped Topology FourierTransform
noncomputable section

variable {f : ℝ → ℝ}

private def transform (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ t : ℝ, Complex.exp (-z*t) * (f t : ℂ)

private theorem transform_analytic (hc : Continuous f) (hz : ∀ t, t ≤ 0 → f t = 0)
    (hi : Integrable f) : AnalyticOnNhd ℂ (transform f) {z | 0 < z.re} := by
  let F := fun (z : ℂ) (t : ℝ) => Complex.exp (-z*t) * (f t : ℂ)
  have hf : transform f = fun z => ∫ t in Ioi (0:ℝ), F z t := by
    funext z
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    simp [F, hz t (le_of_not_gt ht)]
  rw [hf]
  intro z hpos
  have hu : {w : ℂ | 0 < w.re} ∈ 𝓝 z :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hpos
  apply analytic_integral_local (F := F) hu _ _ hi.norm.integrableOn
  · intro w hw t ht
    have hn : (-w * (t:ℂ)).re ≤ 0 := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.neg_re]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_of_lt hw)) ht.le
    unfold F
    rw [norm_mul, Complex.norm_exp, Complex.norm_real]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr hn)
  · intro t _ w _
    exact ((analyticAt_id.neg.mul analyticAt_const).cexp.mul analyticAt_const)
  · intro w _
    exact (show Continuous (F w) by unfold F; fun_prop).measurable

private theorem transform_zero (hc : Continuous f) (hz : ∀ t, t ≤ 0 → f t = 0)
    (hi : Integrable f) (he : ∀ᶠ z : ℝ in atTop, (∫ t, Real.exp (-(z^2)*t) * f t) = 0) :
    EqOn (transform f) (fun _ => 0) {z : ℂ | 0 < z.re} := by
  have ht : ∀ᶠ x : ℝ in atTop, transform f x = 0 := by
    filter_upwards [Real.tendsto_sqrt_atTop.eventually he, eventually_ge_atTop (0:ℝ)]
      with x hx hx0
    rw [Real.sq_sqrt hx0] at hx
    have heq : transform f x = ((∫ t, Real.exp (-x*t) * f t : ℝ):ℂ) := by
      rw [transform, ← integral_complex_ofReal]
      apply integral_congr_ae
      filter_upwards with t
      rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg]
    rw [heq, hx, Complex.ofReal_zero]
  obtain ⟨b,hb⟩ := eventually_atTop.mp ht
  let c := max b 1
  have hpos : 0 < c := zero_lt_one.trans_le (le_max_right _ _)
  have hU : IsPreconnected {z : ℂ | 0 < z.re} :=
    (convex_halfSpace_gt Complex.reLm.isLinear 0).isPreconnected
  apply (transform_analytic hc hz hi).eqOn_of_preconnected_of_frequently_eq
    analyticOnNhd_const hU (show (c : ℂ) ∈ {z : ℂ | 0 < z.re} from hpos)
  have hl : Tendsto Complex.ofReal (𝓝[>] c) (𝓝[≠] (c : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(Complex.continuous_ofReal.tendsto c).mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact fun hn => (ne_of_gt hx) (Complex.ofReal_injective hn)
  apply hl.frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact hb _ ((le_max_left _ _).trans (le_of_lt hx))

/-- A continuous, integrable function supported on the positive half-line is
determined pointwise by its Laplace transform at all sufficiently large squares.
The Fourier transform of its exponential tilt is the trace on the line Re z = 1. -/
theorem lap_unique (hc : Continuous f) (hz : ∀ t, t ≤ 0 → f t = 0)
    (hi : Integrable f) (he : ∀ᶠ z : ℝ in atTop, (∫ t, Real.exp (-(z^2)*t) * f t) = 0) :
    ∀ t, f t = 0 := by
  let g := fun t : ℝ => Complex.exp (-(t:ℂ)) * (f t:ℂ)
  have hg : Continuous g := by unfold g; fun_prop
  have hgi : Integrable g := by
    refine hi.norm.mono' hg.aestronglyMeasurable ?_
    filter_upwards with t
    rcases le_total t 0 with ht | ht
    · simp [g, hz t ht]
    · unfold g
      rw [norm_mul, Complex.norm_exp, Complex.norm_real, Complex.neg_re, Complex.ofReal_re]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))
  have hft : 𝓕 g = 0 := by
    funext y
    let z := 1 + (2*Real.pi*y:ℝ) * Complex.I
    have hz' : 0 < z.re := by simp [z]
    refine Eq.trans ?_ (transform_zero hc hz hi he hz')
    rw [Real.fourier_real_eq_integral_exp_smul, transform]
    apply integral_congr_ae
    filter_upwards with t
    unfold g z
    rw [smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hfi : Integrable (𝓕 g) := by rw [hft]; exact integrable_zero _ _ _
  intro t
  have hrec := hgi.fourierInv_fourier_eq hfi (hg.continuousAt (x := t))
  rw [hft, Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at hrec
  have heq : g t = 0 := by simpa using hrec.symm
  exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left (Complex.exp_ne_zero _))

end
end MathFin.BlackScholes.AmericanPut.Hyper.Wall
