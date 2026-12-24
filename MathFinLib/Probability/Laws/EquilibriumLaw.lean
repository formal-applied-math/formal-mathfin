/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import MathFinLib.Probability.Laws.ExponentialClock
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Real

/-!
# The equilibrium law of a positive variable

For a law `ν` on `[0, ∞)` with mean `μ > 0`, the **equilibrium law** (integrated-tail law) has the
density `ν(x, ∞) / μ` on `(0, ∞)`. It is the law of the stationary excess of a renewal process
and, in insurance, of the first amount by which the surplus falls below its initial level.

## Main definitions

* `MathFinLib.equilibriumLaw ν`: the law with density `ν(x, ∞) / ∫ y ν(dy)` on `(0, ∞)`.

## Main results

* `MathFinLib.isProbabilityMeasure_equilibriumLaw`: it is a probability law.
* `MathFinLib.equilibriumLaw_expMeasure`: the exponential law is its own equilibrium law.
* `MathFinLib.setIntegral_Ioi_measureReal_Ioi`: the tail integrates to the mean.
* `MathFinLib.integral_mul_measureReal_Ioi`: `∫₀^∞ w x · ν(x, ∞) dx = ∫ (∫₀ˣ w) ν(dx)`.
* `MathFinLib.setIntegral_Icc_equilibriumLaw`: integration against it is integration against the
  tail.

## References

* [S. Asmussen and H. Albrecher, *Ruin Probabilities*][AsmussenAlbrecher2010], Ch. IV

## Tags

equilibrium distribution, integrated tail, stationary excess, MSC 60E05, MSC 60G50
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- The **equilibrium law** of `ν`: density `ν(x, ∞) / ∫ y ν(dy)` on `(0, ∞)`. It is a
probability law when `ν` is a probability law on `[0, ∞)` with a finite positive mean
(`isProbabilityMeasure_equilibriumLaw`). -/
noncomputable def equilibriumLaw (ν : Measure ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun x ↦ ENNReal.ofReal (ν.real (Ioi x) / ∫ y, y ∂ν)

/-- The tail `x ↦ ν(x, ∞)` of a finite measure is measurable. -/
lemma measurable_measureReal_Ioi (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Measurable fun x ↦ ν.real (Ioi x) :=
  Antitone.measurable fun _ _ h ↦ measureReal_mono (Ioi_subset_Ioi h)

variable {ν : Measure ℝ} [IsFiniteMeasure ν]

/-- The tail of an integrable law on `[0, ∞)` is integrable on `(0, ∞)`. -/
lemma integrableOn_measureReal_Ioi (hν : 0 ≤ᵐ[ν] id) (hmean : Integrable id ν) :
    IntegrableOn (fun x ↦ ν.real (Ioi x)) (Ioi 0) := by
  refine ⟨(measurable_measureReal_Ioi ν).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ measureReal_nonneg)]
  have h := lintegral_eq_lintegral_meas_lt ν hν aemeasurable_id
  have h' : (fun x ↦ ENNReal.ofReal (ν.real (Ioi x))) = fun x ↦ ν {y | x < id y} :=
    funext fun _ ↦ ofReal_measureReal
  rw [h']
  exact h.symm.trans_lt ((hasFiniteIntegral_iff_ofReal hν).1 hmean.hasFiniteIntegral)

omit [IsFiniteMeasure ν] in
/-- **The tail integrates to the mean**: `∫₀^∞ ν(x, ∞) dx = ∫ y ν(dy)`. -/
lemma setIntegral_Ioi_measureReal_Ioi (hν : 0 ≤ᵐ[ν] id) (hmean : Integrable id ν) :
    ∫ x in Ioi 0, ν.real (Ioi x) = ∫ y, y ∂ν :=
  (Integrable.integral_eq_integral_meas_lt hmean hν).symm

/-- The equilibrium law of a law on `[0, ∞)` with a finite positive mean is a probability law. -/
lemma isProbabilityMeasure_equilibriumLaw (hν : 0 ≤ᵐ[ν] id) (hmean : Integrable id ν)
    (hpos : 0 < ∫ y, y ∂ν) : IsProbabilityMeasure (equilibriumLaw ν) := by
  constructor
  have hi : IntegrableOn (fun x ↦ ν.real (Ioi x) / ∫ y, y ∂ν) (Ioi 0) :=
    (integrableOn_measureReal_Ioi hν hmean).div_const _
  rw [equilibriumLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun _ ↦ div_nonneg measureReal_nonneg hpos.le),
    integral_div, setIntegral_Ioi_measureReal_Ioi hν hmean, div_self hpos.ne', ENNReal.ofReal_one]

omit [IsFiniteMeasure ν] in
/-- **Integration against the tail.** For a nonnegative continuous weight `w` with `∫₀ˣ w`
integrable against a law `ν` on `[0, ∞)`, the function `w · ν(·, ∞)` is integrable on `(0, ∞)`
and `∫₀^∞ w x · ν(x, ∞) dx = ∫ (∫₀ˣ w) ν(dx)`. -/
lemma integral_mul_measureReal_Ioi [IsFiniteMeasure ν] (hν : 0 ≤ᵐ[ν] id) {w : ℝ → ℝ}
    (hw : Continuous w) (hw0 : ∀ t, 0 ≤ t → 0 ≤ w t)
    (hwi : Integrable (fun x ↦ ∫ t in (0)..x, w t) ν) :
    IntegrableOn (fun x ↦ w x * ν.real (Ioi x)) (Ioi 0) ∧
      ∫ x in Ioi 0, w x * ν.real (Ioi x) = ∫ x, (∫ t in (0)..x, w t) ∂ν := by
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun x ↦ w x * ν.real (Ioi x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (hw0 x (le_of_lt hx)) measureReal_nonneg
  have hW : 0 ≤ᵐ[ν] fun x ↦ ∫ t in (0)..x, w t := hν.mono fun x hx ↦
    intervalIntegral.integral_nonneg hx fun t ht ↦ hw0 t ht.1
  have hm : AEStronglyMeasurable (fun x ↦ w x * ν.real (Ioi x)) (volume.restrict (Ioi 0)) :=
    (hw.measurable.mul (measurable_measureReal_Ioi ν)).aestronglyMeasurable
  have h : ∫⁻ x, ENNReal.ofReal (∫ t in (0)..x, w t) ∂ν
      = ∫⁻ x in Ioi 0, ENNReal.ofReal (w x * ν.real (Ioi x)) := by
    refine (lintegral_comp_eq_lintegral_meas_lt_mul ν hν aemeasurable_id
      (fun _ _ ↦ hw.intervalIntegrable _ _)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ hw0 t (le_of_lt ht))).trans ?_
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [ENNReal.ofReal_mul (hw0 t (le_of_lt ht)), ofReal_measureReal, mul_comm]
    rfl
  have hi : IntegrableOn (fun x ↦ w x * ν.real (Ioi x)) (Ioi 0) :=
    ⟨hm, (hasFiniteIntegral_iff_ofReal hnn).2 <|
      h ▸ (hasFiniteIntegral_iff_ofReal hW).1 hwi.hasFiniteIntegral⟩
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hm,
    integral_eq_lintegral_of_nonneg_ae hW hwi.aestronglyMeasurable, h]

/-- Integration over `[0, u]` against the equilibrium law:
`∫_{[0,u]} f dB₀ = (∫₀ᵘ f x · ν(x, ∞) dx) / μ`. -/
lemma setIntegral_Icc_equilibriumLaw (hpos : 0 ≤ ∫ y, y ∂ν) (f : ℝ → ℝ) {u : ℝ} (hu : 0 ≤ u) :
    ∫ y in Icc 0 u, f y ∂(equilibriumLaw ν)
      = (∫ y in (0)..u, f y * ν.real (Ioi y)) / ∫ y, y ∂ν := by
  have hm : Measurable fun x ↦ ENNReal.ofReal (ν.real (Ioi x) / ∫ y, y ∂ν) :=
    ((measurable_measureReal_Ioi ν).div_const _).ennreal_ofReal
  rw [equilibriumLaw, setIntegral_withDensity_eq_setIntegral_toReal_smul hm
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _ measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc, intervalIntegral.integral_of_le hu,
    ← integral_div]
  have : Icc 0 u ∩ Ioi (0 : ℝ) = Ioc 0 u := by
    ext y; exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨h.1.le, h.2⟩, h.1⟩⟩
  rw [this]
  refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
  rw [ENNReal.toReal_ofReal (div_nonneg measureReal_nonneg hpos), smul_eq_mul]
  ring

/-- **The exponential law is its own equilibrium law**: its tail `e^{−β x}` over its mean `1/β`
is its density. -/
lemma equilibriumLaw_expMeasure {β : ℝ} (hβ : 0 < β) :
    equilibriumLaw (expMeasure β) = expMeasure β := by
  have : IsProbabilityMeasure (expMeasure β) := isProbabilityMeasure_expMeasure hβ
  have hmean : ∫ y, y ∂(expMeasure β) = 1 / β := integral_id_expMeasure hβ
  have htail (x : ℝ) (hx : 0 < x) : (expMeasure β).real (Ioi x) = Real.exp (-(β * x)) := by
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, measureReal_def,
      expMeasure_Iic β hβ hx.le, ENNReal.toReal_ofReal (sub_nonneg.2
        (Real.exp_le_one_iff.2 (by nlinarith [mul_pos hβ hx]))), sub_sub_cancel]
  rw [equilibriumLaw, show expMeasure β = volume.withDensity (exponentialPDF β) from rfl,
    ← withDensity_indicator measurableSet_Ioi]
  refine withDensity_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := volume) (0 : ℝ))] with x hx
  rcases lt_or_gt_of_ne (show x ≠ 0 from hx) with h | h
  · rw [indicator_of_notMem (notMem_Ioi.2 h.le), exponentialPDF_of_neg h]
  · rw [indicator_of_mem (mem_Ioi.2 h), exponentialPDF_of_nonneg h.le]
    change ENNReal.ofReal ((expMeasure β).real (Ioi x) / ∫ y, y ∂(expMeasure β)) = _
    rw [htail x h, hmean, div_div_eq_mul_div, div_one, mul_comm]

/-- The equilibrium law sits on `(0, ∞)`. -/
lemma equilibriumLaw_Iic_zero (ν : Measure ℝ) : equilibriumLaw ν (Iic 0) = 0 :=
  withDensity_absolutelyContinuous _ _ <| by
    rw [Measure.restrict_apply measurableSet_Iic, Iic_inter_Ioi, Ioc_self, measure_empty]

end MathFinLib
