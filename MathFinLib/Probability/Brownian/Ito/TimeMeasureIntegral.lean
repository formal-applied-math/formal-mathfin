/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Probability.Brownian.Ito.IntegralBase

/-!
# Interval integrals on the nonnegative time axis

## Main results

* `MathFinLib.ItoIntegralL2.setIntegral_timeMeasure_Ioc_eq_intervalIntegral`: change variables
  along the embedding `ℝ≥0 → ℝ` to read a time-measure integral as a real interval integral.
* `MathFinLib.ItoIntegralL2.exp_setIntegral_Ioc_eq_one_add`: the bank account at a continuous rate.
* `MathFinLib.ItoIntegralL2.exp_mul_eq_one_add_setIntegral_Ioc`: the bank account at a constant
  rate.
* `MathFinLib.ItoIntegralL2.timeMeasure_Ioc_eq_interval`: the zero-anchored version
  for a function on `ℝ≥0`.
* `MathFinLib.ItoIntegralL2.setIntegral_timeMeasure_Ioc_eq_clamp`: the same for `f : ℝ≥0 → ℝ`, with
  the argument clamped at the lower limit.
* `MathFinLib.ItoIntegralL2.continuous_setIntegral_timeMeasure_Ioc`: an integral of a jointly
  continuous integrand over `(a x, b x]` is continuous in the parameter.
* `MathFinLib.continuous_timeMeasure_primitive`: for continuous `h`, `t ↦ ∫_{(0,t]} h` is
  continuous.
* `MathFinLib.ItoIntegralL2.continuousOn_timeIntegral_Ioc`: continuity in the upper limit for an
  integrand continuous on `[t, ∞)`.
* `MathFinLib.ItoIntegralL2.lintegral_exp_mul_Ioc_le`: the integral of an exponential over `(0, t]`.
* `MathFinLib.ItoIntegralL2.measurePreserving_add_left_timeMeasure`,
  `MathFinLib.ItoIntegralL2.setIntegral_timeMeasure_add_left`: a new origin of time.
* `MathFinLib.ItoIntegralL2.measurePreserving_sub_left_timeMeasure`: reversal of time on `(0, t]`.
* `MathFinLib.ItoIntegralL2.sq_setIntegral_eq`: the square of an integral over `(0, t]` as an
  iterated integral.

## Tags

Lebesgue time measure, change of variables, interval integral, MSC 28A25
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace MathFinLib
namespace ItoIntegralL2

/-- A function continuous on `[0, t]` is integrable on `(0, t]`. -/
theorem integrableOn_Ioc_of_continuousOn {g : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hg : ContinuousOn g (Icc 0 t)) : IntegrableOn g (Ioc 0 t) timeMeasure :=
  (hg.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

/-- Change variables along the coercion from `ℝ≥0` to `ℝ` on the time interval `(a, b]`. -/
theorem setIntegral_timeMeasure_Ioc_eq_intervalIntegral {a b : ℝ≥0} (hab : a ≤ b) (g : ℝ → ℝ) :
    ∫ u in Ioc a b, g (u : ℝ) ∂timeMeasure = ∫ x in (a : ℝ)..(b : ℝ), g x := by
  rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.2 hab)]
  have he := measurableEmbedding_nnrealCoe
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (a : ℝ) (b : ℝ) = Ioc a b := by
    ext s; simp
  rw [← hpre, ← he.setIntegral_map, timeMeasure, he.map_comap,
    Measure.restrict_restrict measurableSet_Ioc]
  have hsub : Ioc (a : ℝ) (b : ℝ) ⊆ range ((↑) : ℝ≥0 → ℝ) := by
    rintro x ⟨hx, -⟩
    exact ⟨⟨x, (a.coe_nonneg.trans hx.le)⟩, rfl⟩
  rw [inter_eq_left.mpr hsub]

/-- **The bank account at a continuous rate**: `N_t = exp(∫₀ᵗ ρ ds)` satisfies
`N_t = 1 + ∫₀ᵗ ρ_s N_s ds`. -/
theorem exp_setIntegral_Ioc_eq_one_add {ρ : ℝ≥0 → ℝ} (hρ : Continuous ρ) (t : ℝ≥0) :
    Real.exp (∫ s in Ioc 0 t, ρ s ∂timeMeasure)
      = 1 + ∫ s in Ioc 0 t, ρ s * Real.exp (∫ u in Ioc 0 s, ρ u ∂timeMeasure) ∂timeMeasure := by
  let f : ℝ → ℝ := fun s ↦ ρ s.toNNReal
  let A : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, f s
  have hf : Continuous f := hρ.comp continuous_real_toNNReal
  have hA (u : ℝ) : HasDerivAt A (f u) u :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have hAeq (u : ℝ≥0) : ∫ s in Ioc 0 u, ρ s ∂timeMeasure = A u := by
    simpa only [f, A, Real.toNNReal_coe, NNReal.coe_zero] using
      setIntegral_timeMeasure_Ioc_eq_intervalIntegral (zero_le (a := u)) f
  have hd (u : ℝ) : HasDerivAt (fun s ↦ Real.exp (A s)) (f u * Real.exp (A u)) u := by
    simpa only [mul_comm] using (hA u).exp
  have hc : Continuous fun u ↦ f u * Real.exp (A u) :=
    hf.mul (Real.continuous_exp.comp (continuous_iff_continuousAt.mpr fun u ↦ (hA u).continuousAt))
  have h := setIntegral_timeMeasure_Ioc_eq_intervalIntegral (zero_le (a := t))
    fun u ↦ f u * Real.exp (A u)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    (hc.intervalIntegrable _ _)] at h
  have h0 : A ((0 : ℝ≥0) : ℝ) = 0 := by simp [A]
  have hf' (s : ℝ≥0) : f s = ρ s := congrArg ρ Real.toNNReal_coe
  simp only [h0, hf', Real.exp_zero] at h
  simp only [hAeq, h]
  ring

/-- The bank account at a constant rate: `e^{qt} = 1 + ∫₀ᵗ q e^{qs} ds`. -/
theorem exp_mul_eq_one_add_setIntegral_Ioc (q : ℝ) (t : ℝ≥0) :
    Real.exp (q * t) = 1 + ∫ s in Ioc 0 t, q * Real.exp (q * s) ∂timeMeasure := by
  have hq (u : ℝ≥0) : ∫ _ in Ioc 0 u, q ∂timeMeasure = q * u := by
    rw [setIntegral_timeMeasure_Ioc_eq_intervalIntegral (zero_le (a := u)) fun _ ↦ q,
      intervalIntegral.integral_const, NNReal.coe_zero, sub_zero, smul_eq_mul, mul_comm]
  simpa only [hq] using exp_setIntegral_Ioc_eq_one_add (ρ := fun _ ↦ q) continuous_const t

/-- The same for a function on `ℝ≥0`: `∫_{(a,b]} f = ∫_a^b f(max x a)`, the clamp making the
integrand defined and continuous on all of `ℝ` when `f` is continuous on `[a, ∞)`. -/
theorem setIntegral_timeMeasure_Ioc_eq_clamp {a b : ℝ≥0} (hab : a ≤ b) (f : ℝ≥0 → ℝ) :
    ∫ u in Ioc a b, f u ∂timeMeasure = ∫ x in (a : ℝ)..(b : ℝ), f (max x a).toNNReal := by
  rw [← setIntegral_timeMeasure_Ioc_eq_intervalIntegral hab]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
  simp [max_eq_left (NNReal.coe_le_coe.2 hu.1.le)]

/-- A function on `ℝ≥0` continuous on `[t, ∞)`, read at `max x t`, is continuous on `ℝ`. -/
theorem continuous_comp_toNNReal_max {t : ℝ≥0} {f : ℝ≥0 → ℝ} (hf : ContinuousOn f (Ici t)) :
    Continuous fun x : ℝ ↦ f (max x t).toNNReal :=
  hf.comp_continuous (continuous_real_toNNReal.comp (continuous_id.max continuous_const)) fun x ↦
    mem_Ici.2 (by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (t.coe_nonneg.trans (le_max_right _ _))]
      exact le_max_right _ _)

/-- A time integral over `(a x, b x]` of a jointly continuous integrand is continuous in `x` when
both limits are. -/
theorem continuous_setIntegral_timeMeasure_Ioc {X : Type*} [TopologicalSpace X]
    {F : X → ℝ≥0 → ℝ} (hF : Continuous (Function.uncurry F)) {a b : X → ℝ≥0} (ha : Continuous a)
    (hb : Continuous b) : Continuous fun x ↦ ∫ u in Ioc (a x) (b x), F x u ∂timeMeasure := by
  have hF' : Continuous (Function.uncurry fun (x : X) (s : ℝ) ↦ F x s.toNNReal) :=
    hF.comp (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))
  have hI {c : X → ℝ≥0} (hc : Continuous c) :
      Continuous fun x ↦ ∫ s in (0 : ℝ)..(c x : ℝ), F x s.toNNReal :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (a₀ := (0 : ℝ)) hF'
      (NNReal.continuous_coe.comp hc)
  have hi (x : X) (c d : ℝ) : IntervalIntegrable (fun s ↦ F x s.toNNReal) volume c d :=
    (hF'.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (μ := volume) c d
  have h (x : X) : ∫ u in Ioc (a x) (b x), F x u ∂timeMeasure
      = (∫ s in (0 : ℝ)..(b x : ℝ), F x s.toNNReal)
        - ∫ s in (0 : ℝ)..(min (a x) (b x) : ℝ≥0), F x s.toNNReal := by
    have he : Ioc (a x) (b x) = Ioc (min (a x) (b x)) (b x) := by
      rcases le_total (a x) (b x) with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h, Ioc_eq_empty_of_le h, Ioc_self]
    rw [he, intervalIntegral.integral_interval_sub_left (hi _ _ _) (hi _ _ _),
      ← setIntegral_timeMeasure_Ioc_eq_intervalIntegral (min_le_right (a x) (b x))
        (fun s ↦ F x s.toNNReal)]
    simp only [Real.toNNReal_coe]
  simp_rw [h]
  exact (hI hb).sub (hI (ha.min hb))

/-- A time integral `T ↦ ∫_{(t,T]} a` is continuous in its upper end on `[t, ∞)` when `a` is
continuous there. -/
theorem continuousOn_timeIntegral_Ioc {t : ℝ≥0} {a : ℝ≥0 → ℝ} (ha : ContinuousOn a (Ici t)) :
    ContinuousOn (fun T ↦ ∫ u in Ioc t T, a u ∂timeMeasure) (Ici t) := by
  have hc := continuous_comp_toNNReal_max ha
  refine (((intervalIntegral.continuous_primitive (μ := volume)
    (fun _ _ ↦ hc.intervalIntegrable _ _) (t : ℝ)).comp
    NNReal.continuous_coe).continuousOn).congr fun T hT ↦ ?_
  exact setIntegral_timeMeasure_Ioc_eq_clamp hT a

/-- The integral of `exp (l r)` over `(0, t]` is at most `exp (l t) / l`. -/
theorem lintegral_exp_mul_Ioc_le {l : ℝ≥0} (hl : 0 < l) (t : ℝ≥0) :
    ∫⁻ r in Ioc 0 t, ENNReal.ofReal (Real.exp (l * r)) ∂timeMeasure
      ≤ ENNReal.ofReal (Real.exp (l * t)) / l := by
  have hc : Continuous fun r : ℝ≥0 ↦ Real.exp (l * r) := by fun_prop
  have hi : IntegrableOn (fun r : ℝ≥0 ↦ Real.exp (l * r)) (Ioc 0 t) timeMeasure :=
    (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hl.ne')) (Or.inl ENNReal.coe_ne_top),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : ∫ r in Ioc 0 t, Real.exp (l * r) ∂timeMeasure
      = ∫ x in (0 : ℝ)..t, Real.exp (l * x) := by
    simpa using setIntegral_timeMeasure_Ioc_eq_intervalIntegral
      (a := 0) (b := t) zero_le fun x ↦ Real.exp (l * x)
  have hl' : (l : ℝ) ≠ 0 := by exact_mod_cast hl.ne'
  rw [h1, intervalIntegral.integral_comp_mul_left (fun x ↦ Real.exp x) hl', integral_exp, mul_zero,
    Real.exp_zero, smul_eq_mul, mul_comm, mul_inv_cancel_left₀ hl']
  linarith

/-- The translation by `r` sends the time measure on `(0, T]` to the time measure on
`(r, r + T]`. -/
theorem measurePreserving_add_left_timeMeasure (r T : ℝ≥0) :
    MeasurePreserving (r + ·) (timeMeasure.restrict (Ioc 0 T))
      (timeMeasure.restrict (Ioc r (r + T))) := by
  refine ⟨measurable_const_add r, Measure.ext fun S hS ↦ ?_⟩
  have he := measurableEmbedding_nnrealCoe
  rw [Measure.map_apply (measurable_const_add r) hS, Measure.restrict_apply hS,
    Measure.restrict_apply (measurable_const_add r hS), timeMeasure, he.comap_apply,
    he.comap_apply, ← measure_preimage_add volume (r : ℝ) (_ '' (S ∩ Ioc r (r + T)))]
  congr 1
  ext x
  simp only [mem_image, mem_preimage, mem_inter_iff, mem_Ioc]
  constructor
  · rintro ⟨s, ⟨hs, h1, h2⟩, rfl⟩
    exact ⟨r + s, ⟨hs, lt_add_of_pos_right r h1, add_le_add_right h2 r⟩, by push_cast; rfl⟩
  · rintro ⟨u, ⟨hu, h1, h2⟩, hx⟩
    refine ⟨u - r, ⟨by rwa [add_tsub_cancel_of_le h1.le], tsub_pos_of_lt h1,
      tsub_le_iff_left.2 h2⟩, ?_⟩
    rw [NNReal.coe_sub h1.le]
    linarith

/-- Reversal of time on `[0, t]` preserves the time measure on `(0, t]`. -/
theorem measurePreserving_sub_left_timeMeasure (t : ℝ≥0) :
    MeasurePreserving (t - ·) (timeMeasure.restrict (Ioc 0 t))
      (timeMeasure.restrict (Ioc 0 t)) := by
  have hm : Measurable fun s : ℝ≥0 ↦ t - s := by fun_prop
  refine ⟨hm, Measure.ext fun S hS ↦ ?_⟩
  have he := measurableEmbedding_nnrealCoe
  have h1 : ((↑) : ℝ≥0 → ℝ) '' ((t - ·) ⁻¹' S ∩ Ioc 0 t)
      = (fun x : ℝ ↦ (t : ℝ) - x) ⁻¹' (((↑) : ℝ≥0 → ℝ) '' (S ∩ Ico 0 t)) := by
    ext x
    simp only [mem_image, mem_preimage, mem_inter_iff, mem_Ioc, mem_Ico]
    constructor
    · rintro ⟨s, ⟨hs, h1, h2⟩, rfl⟩
      exact ⟨t - s, ⟨hs, zero_le, tsub_lt_self (h1.trans_le h2) h1⟩, NNReal.coe_sub h2⟩
    · rintro ⟨u, ⟨hu, -, h2⟩, hx⟩
      have hx' : x = ((t - u : ℝ≥0) : ℝ) := by
        rw [NNReal.coe_sub h2.le]
        linarith
      refine ⟨t - u, ⟨?_, tsub_pos_of_lt h2, tsub_le_self⟩, hx'.symm⟩
      rwa [tsub_tsub_cancel_of_le h2.le]
  rw [Measure.map_apply hm hS, Measure.restrict_apply (hm hS),
    ← Measure.restrict_congr_set (Ico_ae_eq_Ioc (μ := timeMeasure) (a := 0) (b := t)),
    Measure.restrict_apply hS, timeMeasure, he.comap_apply, he.comap_apply, h1]
  exact (Measure.measurePreserving_sub_left volume (t : ℝ)).measure_preimage
    (he.measurableSet_image.2 (hS.inter measurableSet_Ico)).nullMeasurableSet

/-- The time integral after `r`. -/
theorem setIntegral_timeMeasure_add_left {f : ℝ≥0 → ℝ} {r t : ℝ≥0}
    (hf : IntegrableOn f (Ioc 0 (r + t)) timeMeasure) :
    ∫ s in Ioc 0 t, f (r + s) ∂timeMeasure
      = ∫ s in Ioc 0 (r + t), f s ∂timeMeasure - ∫ s in Ioc 0 r, f s ∂timeMeasure := by
  have h1 : MeasurableEmbedding (r + · : ℝ≥0 → ℝ≥0) :=
    (measurable_const_add r).measurableEmbedding (add_right_injective r)
  have h2 : Disjoint (Ioc 0 r) (Ioc r (r + t)) :=
    disjoint_left.2 fun s (h2 : s ∈ Ioc 0 r) (h3 : s ∈ Ioc r (r + t)) ↦ h3.1.not_ge h2.2
  rw [(measurePreserving_add_left_timeMeasure r t).integral_comp h1 f, eq_sub_iff_add_eq',
    ← setIntegral_union h2 measurableSet_Ioc (hf.mono_set (Ioc_subset_Ioc_right le_self_add))
      (hf.mono_set (Ioc_subset_Ioc_left zero_le)), Ioc_union_Ioc_eq_Ioc zero_le le_self_add]

/-- The square of an integral over `(0, t]` is twice the integral of the function against its
primitive. The square `(0, t]²` is cut along the diagonal, which has measure zero. -/
lemma sq_setIntegral_eq {a : ℝ≥0 → ℝ} {t : ℝ≥0} (ha : IntegrableOn a (Ioc 0 t) timeMeasure) :
    (∫ s in Ioc 0 t, a s ∂timeMeasure) ^ 2
      = 2 * ∫ s in Ioc 0 t, (∫ r in Ioc 0 s, a r ∂timeMeasure) * a s ∂timeMeasure := by
  set ν : Measure ℝ≥0 := timeMeasure.restrict (Ioc 0 t) with hν
  have : IsFiniteMeasure ν := ⟨by simp [hν, timeMeasure_Ioc]⟩
  have : NullSingletonClass ν := inferInstanceAs (NullSingletonClass (timeMeasure.restrict _))
  have hF : Integrable (fun p : ℝ≥0 × ℝ≥0 ↦ a p.1 * a p.2) (ν.prod ν) := ha.mul_prod ha
  have hD : MeasurableSet {p : ℝ≥0 × ℝ≥0 | p.1 ≤ p.2} :=
    measurableSet_le measurable_fst measurable_snd
  have hin (s : ℝ≥0) (hs : s ∈ Ioc 0 t) :
      ∫ r in Iic s, a r ∂ν = ∫ r in Ioc 0 s, a r ∂timeMeasure := by
    rw [hν, Measure.restrict_restrict measurableSet_Iic]
    congr 2
    ext r
    simp only [mem_inter_iff, mem_Iic, mem_Ioc]
    exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans hs.2⟩⟩
  have hlow : ∫ p in {p : ℝ≥0 × ℝ≥0 | p.1 ≤ p.2}, a p.1 * a p.2 ∂(ν.prod ν)
      = ∫ s in Ioc 0 t, (∫ r in Ioc 0 s, a r ∂timeMeasure) * a s ∂timeMeasure := by
    rw [← integral_indicator hD, integral_prod_symm _ (hF.indicator hD)]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have : (fun r ↦ {p : ℝ≥0 × ℝ≥0 | p.1 ≤ p.2}.indicator (fun p ↦ a p.1 * a p.2) (r, s))
        = (Iic s).indicator fun r ↦ a r * a s := by
      funext r
      simp [indicator]
    change ∫ r, {p : ℝ≥0 × ℝ≥0 | p.1 ≤ p.2}.indicator (fun p ↦ a p.1 * a p.2) (r, s) ∂ν = _
    rw [this, integral_indicator measurableSet_Iic, integral_mul_const, hin s hs]
  have hup : ∫ p in {p : ℝ≥0 × ℝ≥0 | p.1 ≤ p.2}ᶜ, a p.1 * a p.2 ∂(ν.prod ν)
      = ∫ s in Ioc 0 t, (∫ r in Ioc 0 s, a r ∂timeMeasure) * a s ∂timeMeasure := by
    rw [← integral_indicator hD.compl, integral_prod _ (hF.indicator hD.compl)]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have : (fun r ↦ {p : ℝ≥0 × ℝ≥0 | p.1 ≤ p.2}ᶜ.indicator (fun p ↦ a p.1 * a p.2) (s, r))
        = (Iio s).indicator fun r ↦ a r * a s := by
      funext r
      simp [indicator, mul_comm]
    change ∫ r, {p : ℝ≥0 × ℝ≥0 | p.1 ≤ p.2}ᶜ.indicator (fun p ↦ a p.1 * a p.2) (s, r) ∂ν = _
    rw [this, integral_indicator measurableSet_Iio, integral_mul_const,
      setIntegral_congr_set (Iio_ae_eq_Iic (μ := ν)), hin s hs]
  rw [two_mul, ← hlow]
  nth_rewrite 2 [hlow]
  rw [← hup, integral_add_compl hD hF, integral_prod_mul, sq]

end ItoIntegralL2

/-- **The drift primitive is continuous.** `t ↦ ∫_{(0,t]} h dτ` for continuous `h` and
`τ = timeMeasure`. -/
lemma continuous_timeMeasure_primitive {h : ℝ≥0 → ℝ} (hh : Continuous h) :
    Continuous fun t : ℝ≥0 ↦ ∫ s in Ioc 0 t, h s ∂ItoIntegralL2.timeMeasure :=
  ItoIntegralL2.continuous_setIntegral_timeMeasure_Ioc (F := fun _ s ↦ h s) (a := fun _ ↦ 0)
    (hh.comp continuous_snd) continuous_const continuous_id

namespace ItoIntegralL2

/-- A `timeMeasure` integral on `(0, T]` is the real interval integral of the integrand
extended to `ℝ` by `Real.toNNReal`. -/
theorem timeMeasure_Ioc_eq_interval {g : ℝ≥0 → ℝ} (T : ℝ≥0) :
    ∫ s in Set.Ioc 0 T, g s ∂timeMeasure = ∫ x in (0 : ℝ)..(T : ℝ), g (Real.toNNReal x) := by
  simpa only [NNReal.coe_zero, Real.toNNReal_coe] using
    setIntegral_timeMeasure_Ioc_eq_intervalIntegral (a := 0) (b := T) zero_le (fun x ↦ g x.toNNReal)

end ItoIntegralL2
end MathFinLib
