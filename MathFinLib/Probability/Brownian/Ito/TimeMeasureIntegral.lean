/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Ito.IntegralBase

/-!
# Interval integrals on the nonnegative time axis

## Main results

* `MathFinLib.ItoIntegralL2.setIntegral_timeMeasure_Ioc_eq_intervalIntegral`: change variables
  along the embedding `ℝ≥0 → ℝ` to read a time-measure integral as a real interval integral.
* `MathFinLib.ItoIntegralProcessGeneral.timeMeasure_Ioc_eq_interval`: the zero-anchored version
  for a function on `ℝ≥0`.
* `MathFinLib.ItoIntegralL2.setIntegral_timeMeasure_Ioc_eq_clamp`: the same for `f : ℝ≥0 → ℝ`, with
  the argument clamped at the lower limit.
* `MathFinLib.ItoIntegralL2.continuous_setIntegral_timeMeasure_Ioc`: an integral of a jointly
  continuous integrand over `(a x, b x]` is continuous in the parameter.
* `MathFinLib.continuous_timeMeasure_primitive`: for continuous `h`, `t ↦ ∫_{(0,t]} h` is
  continuous.
* `MathFinLib.ItoIntegralL2.continuousOn_timeIntegral_Ioc`: continuity in the upper limit for an
  integrand continuous on `[t, ∞)`.

## Tags

Lebesgue time measure, change of variables, interval integral, MSC 28A25
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace MathFinLib
namespace ItoIntegralL2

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

end ItoIntegralL2

/-- **The drift primitive is continuous.** `t ↦ ∫_{(0,t]} h dτ` for continuous `h` and
`τ = timeMeasure`. -/
lemma continuous_timeMeasure_primitive {h : ℝ≥0 → ℝ} (hh : Continuous h) :
    Continuous fun t : ℝ≥0 ↦ ∫ s in Ioc 0 t, h s ∂ItoIntegralL2.timeMeasure :=
  ItoIntegralL2.continuous_setIntegral_timeMeasure_Ioc (F := fun _ s ↦ h s) (a := fun _ ↦ 0)
    (hh.comp continuous_snd) continuous_const continuous_id

namespace ItoIntegralProcessGeneral

open ItoIntegralL2

/-- A `timeMeasure` integral on `(0, T]` is the real interval integral of the integrand
extended to `ℝ` by `Real.toNNReal`. -/
theorem timeMeasure_Ioc_eq_interval {g : ℝ≥0 → ℝ} (T : ℝ≥0) :
    ∫ s in Set.Ioc 0 T, g s ∂timeMeasure = ∫ x in (0 : ℝ)..(T : ℝ), g (Real.toNNReal x) := by
  simpa only [NNReal.coe_zero, Real.toNNReal_coe] using
    setIntegral_timeMeasure_Ioc_eq_intervalIntegral (a := 0) (b := T) zero_le (fun x ↦ g x.toNNReal)

end ItoIntegralProcessGeneral
end MathFinLib
