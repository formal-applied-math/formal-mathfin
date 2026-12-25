/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Analysis.CompleteMonotonicity.Mixtures

/-!
# A Pick extension after a time shift

The initial time interval contributes an analytic term that is real on the real axis.
This relates the transform of a function to that of its shifted tail.

## Main results

* `pick_shift`

## References

* [R. Martin, Lean development][MartinAmericanPutLeanFollowups], `Hyper/PickShift.lean`.

## Tags

American put, complete monotonicity, Pick function, Laplace transform, MSC 44A10, JEL G13
-/

@[expose] public section

namespace MathFinLib.CompleteMonotonicity

open MathFinLib.BlackScholes.AmericanPut.Hyper
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

variable {f : ℝ → ℝ} {T C : ℝ}

private def earlyPart (T : ℝ) (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ t in Ioc 0 T, rateKernel (fun s ↦ (f s : ℂ)) z t

private theorem earlyPart_real (x : ℝ) : (earlyPart T f x).im = 0 := by
  have h : earlyPart T f x = ((∫ t in Ioc 0 T, Real.exp (x*t) * f t : ℝ) : ℂ) := by
    rw [earlyPart, ← integral_complex_ofReal]
    simp only [rateKernel, Complex.ofReal_mul, Complex.ofReal_exp]
  rw [h, Complex.ofReal_im]

private theorem earlyPart_analytic (hf : Measurable f) (hC : 0 ≤ C)
    (hb : ∀ t : ℝ, 0 < t → |f t| ≤ C) (z : ℂ) : AnalyticAt ℂ (earlyPart T f) z := by
  let g : ℝ → ℂ := (Iic T).indicator (fun t ↦ (f t : ℂ))
  have hm : Measurable g := (Complex.measurable_ofReal.comp hf).indicator measurableSet_Iic
  have he : earlyPart T f = rateTransform 0 g := by
    funext w
    have he' : rateKernel g w =
        (Iic T).indicator (rateKernel (fun s ↦ (f s : ℂ)) w) := by
      funext t
      by_cases h : t ∈ Iic T <;> simp [rateKernel, g, h]
    rw [rateTransform, he', setIntegral_indicator measurableSet_Iic]
    rfl
  let R := |z.re| + 1
  have hR : 0 ≤ R := by unfold R; positivity
  have hd : ∀ t : ℝ, 0 < t → ‖g t‖ ≤ C * Real.exp (R*T) * Real.exp (-R*t) := by
    intro t ht
    by_cases h : t ∈ Iic T
    · rw [show g t = (f t : ℂ) from indicator_of_mem h _, Complex.norm_real,
        Real.norm_eq_abs, mul_assoc, ← Real.exp_add]
      apply (hb t ht).trans
      exact le_mul_of_one_le_right hC (Real.one_le_exp_iff.mpr
        (by rw [neg_mul, ← sub_eq_add_neg, ← mul_sub]
            exact mul_nonneg hR (sub_nonneg.mpr h)))
    · rw [show g t = 0 from indicator_of_notMem h _, norm_zero]
      positivity
  rw [he]
  exact rate_analytic hm le_rfl (by positivity) hd z
    (show z.re < R by unfold R; linarith [le_abs_self z.re])

private theorem tail_translate (f : ℝ → ℝ) (T : ℝ) (z : ℂ) :
    rateTransform T (fun t ↦ (f t : ℂ)) z =
      Complex.exp (z*T) * rateTransform 0 (fun t ↦ (f (T+t) : ℂ)) z := by
  have h := (measurePreserving_add_left (volume : Measure ℝ) T).setIntegral_preimage_emb
    (MeasurableEquiv.addLeft T).measurableEmbedding (rateKernel (fun t ↦ (f t : ℂ)) z) (Ioi T)
  have he : (fun t ↦ T+t) ⁻¹' Ioi T = Ioi 0 := by ext t; simp
  rw [rateTransform, ← h, he, rateTransform, ← integral_const_mul]
  simp only [rateKernel, Complex.ofReal_add, mul_add, Complex.exp_add, mul_assoc]

private theorem shift_decompose (hT : 0 ≤ T) (hf : Measurable f)
    (hb : ∀ t : ℝ, 0 < t → |f t| ≤ C) {z : ℂ} (hz : z.re < 0) :
    earlyPart T f z + Complex.exp (z*T) * rateTransform 0 (fun t ↦ (f (T+t) : ℂ)) z =
      rateTransform 0 (fun t ↦ (f t : ℂ)) z := by
  have hi : IntegrableOn (rateKernel (fun t ↦ (f t : ℂ)) z) (Ioi 0) := by
    apply rate_integrable (B := C) (by fun_prop) _ hz
    intro t ht
    simpa using hb t ht
  rw [← tail_translate, earlyPart, rateTransform, rateTransform, ← Ioc_union_Ioi_eq_Ioi hT,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hi.mono_set fun _ ht ↦ ht.1) (hi.mono_set (Ioi_subset_Ioi hT))]

/-- If the shifted transform has nonpositive imaginary part throughout the lower
half-plane, every finite lower boundary value of the continued original transform
has nonpositive imaginary part. No restriction on the approach path is needed. -/
theorem pick_shift (hT : 0 ≤ T) (hf : Measurable f)
    (hb : ∃ C : ℝ, ∀ t : ℝ, 0 < t → |f t| ≤ C)
    (hp : HasLowerPick (fun t ↦ f (T+t))) :
    ∃ P : ℂ → ℂ, AnalyticOnNhd ℂ P lowerDomain ∧
      (∀ z ∈ lowerDomain, z.re < 0 → P z = rateTransform 0 (fun t ↦ (f t : ℂ)) z) ∧
      ∀ (x : ℝ) (u : ℝ → ℂ) (y : ℂ),
        (∀ᶠ t : ℝ in 𝓝[>] 0, u t ∈ lowerDomain) →
        Tendsto u (𝓝[>] 0) (𝓝 (x:ℂ)) →
        Tendsto (fun t ↦ P (u t)) (𝓝[>] 0) (𝓝 y) → y.im ≤ 0 := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨Q, ha, hi, hQ⟩ := hp
  have he : ∀ z : ℂ, AnalyticAt ℂ (earlyPart T f) z :=
    earlyPart_analytic hf ((abs_nonneg _).trans (hC 1 one_pos)) hC
  let P := fun z : ℂ ↦ earlyPart T f z + Complex.exp (z*T) * Q z
  refine ⟨P, ?_, ?_, ?_⟩
  · intro z hz
    exact (he z).add (((analyticAt_id.mul analyticAt_const).cexp').mul (ha z hz))
  · intro z hz hneg
    unfold P
    rw [hQ z hz hneg]
    exact shift_decompose hT hf hC hneg
  · intro x u y hu hux hy
    have hl : Tendsto (fun t ↦ Complex.exp (-(u t*T)) * (P (u t) - earlyPart T f (u t)))
        (𝓝[>] 0) (𝓝 (Complex.exp (-((x:ℂ)*T)) * (y - earlyPart T f x))) :=
      (Complex.continuous_exp.continuousAt.tendsto.comp (hux.mul_const (T:ℂ)).neg).mul
        (hy.sub ((he x).continuousAt.tendsto.comp hux))
    have hl' : (Complex.exp (-((x:ℂ)*T)) * (y - earlyPart T f x)).im ≤ 0 := by
      apply le_of_tendsto (Complex.continuous_im.continuousAt.tendsto.comp hl)
      filter_upwards [hu] with t ht
      change (Complex.exp (-(u t*T)) * (P (u t) - earlyPart T f (u t))).im ≤ 0
      unfold P
      rw [add_sub_cancel_left, Complex.exp_neg, inv_mul_cancel_left₀ (Complex.exp_ne_zero _)]
      exact hi _ ht
    rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.sub_im, earlyPart_real, sub_zero] at hl'
    exact nonpos_of_mul_nonpos_right hl' (Real.exp_pos _)

end

end MathFinLib.CompleteMonotonicity
