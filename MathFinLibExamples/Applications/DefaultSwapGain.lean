/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# How uncertain is the gain on default protection?

Credit events arrive as the jumps of a Poisson random measure `N` with a mark in a set `A`, at the
rate `λ = ν(A)`. The buyer of protection receives `1` at the first event and pays a premium at the
rate `λ` until then. With interest at zero, the position is the integral of the holding "one unit
until the first event" against the compensated number of events,

`gain = ∫₀ᵀ H dÑ(A) = ∫_{(0, T] × A} H_s N(ds, dx) - λ ∫₀ᵀ H_s ds`.

The holding is known just before each date, since it looks only at the dates strictly before. So the
gain is a stochastic integral, and the isometry for the compensated Poisson measure gives its
variance:

* the premium `λ` is fair: the gain has mean `0`;
* the variance of the gain is **the probability `1 - exp(-λ T)` of an event before `T`**.

For the hazard rate `λ = 2%` and `T = 5` years the variance is `1 - exp(-1/10) ≈ 0.095`, a standard
deviation of about `0.31` per unit of protection. The model has a constant rate, no recovery and no
interest, and the law `P` is the one under which the events have the rate `λ`.

## Main results

* `gain_ae_eq`: the protection payments minus the premium paid.
* `integral_gain`: the premium is fair.
* `integral_sq_gain`: the variance is the probability of an event.

## References

* [D. Applebaum, *Lévy Processes and Stochastic Calculus*][Applebaum2009], §4.2

## Tags

credit default swap, hazard rate, compensated Poisson integral, Itô isometry, predictable process,
JEL G12, JEL G13, MSC 60G55, MSC 91G40
-/

@[expose] public section

namespace MathFinLib.Examples.DefaultSwapGain

open MeasureTheory ProbabilityTheory Filter Set MathFinLib PoissonRandomMeasure
open MathFinLib.ItoIntegralL2
open scoped NNReal ENNReal Topology

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {E : Type*} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  (N : PoissonRandomMeasure P ν) (A : Set E)

/-- No event up to the date `t`. -/
def noEvent (t : ℝ≥0) : Set Ω := {ω | N.N ω (Ioc (0 : ℝ) t ×ˢ A) = 0}

/-- The dates and outcomes with no event strictly before the date. The union runs over a countable
dense set of earlier dates. -/
def alive : Set (ℝ≥0 × Ω) :=
  (⋃ n : ℕ, Ioi (TopologicalSpace.denseSeq ℝ≥0 n) ×ˢ
    (noEvent N A (TopologicalSpace.denseSeq ℝ≥0 n))ᶜ)ᶜ

/-- The holding: one unit of protection until the first event. -/
noncomputable def holding : ℝ≥0 × Ω → ℝ := (alive N A).indicator 1

/-- The **gain on protection** up to `T`: the holding integrated against the compensated number of
events. -/
noncomputable def gain (𝓕 : Filtration ℝ≥0 mΩ) (T : ℝ≥0) : Ω → ℝ :=
  stochInt 𝓕 P (N.compensatedProcess A) (holding N A) T

variable {N A}

lemma noEvent_anti {s t : ℝ≥0} (h : s ≤ t) : noEvent N A t ⊆ noEvent N A s := fun _ hω ↦
  measure_mono_null (prod_mono_left (Ioc_subset_Ioc_right (NNReal.coe_le_coe.2 h))) hω

lemma mem_alive {s : ℝ≥0} {ω : Ω} : (s, ω) ∈ alive N A ↔
    ∀ n, TopologicalSpace.denseSeq ℝ≥0 n < s →
      ω ∈ noEvent N A (TopologicalSpace.denseSeq ℝ≥0 n) := by
  simp [alive]

/-- The holding is known just before each date. -/
theorem stronglyMeasurable_holding (hA : MeasurableSet A) :
    StronglyMeasurable[N.history.predictable] (holding N A) := by
  refine StronglyMeasurable.indicator stronglyMeasurable_const (MeasurableSet.compl <|
    MeasurableSet.iUnion fun n ↦ measurableSet_predictable_Ioi_prod (MeasurableSet.compl ?_))
  exact measurable_count_history hA _ (measurableSet_singleton 0)

lemma abs_holding_le (z : ℝ≥0 × Ω) : |holding N A z| ≤ 1 := by
  by_cases h : z ∈ alive N A <;> simp [holding, h]

/-- **The gain is the protection payments minus the premium paid**, almost surely. -/
theorem gain_ae_eq {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsComplete P] (h𝓕 : ∀ t, N.history t ≤ 𝓕 t)
    (hA : MeasurableSet A) (hν : ν A ≠ ⊤) (T : ℝ≥0) : ∀ᵐ ω ∂P, gain N A 𝓕 T ω
      = ∫ z in Ioc (0 : ℝ) T ×ˢ A, holding N A (z.1.toNNReal, ω) ∂N.N ω
        - (ν A).toReal * ∫ s in Ioc 0 T, holding N A (s, ω) ∂timeMeasure := by
  filter_upwards [stochInt_compensatedProcess_ae_eq h𝓕 hA hν
    ((stronglyMeasurable_holding hA).mono (FilteredIto.CommonLift.predictable_le h𝓕))
    (isLocallyBounded_of_bounded abs_holding_le)] with ω h
  exact h T

/-- **The premium rate `ν(A)` is fair**: the gain has mean `0`. -/
theorem integral_gain {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsComplete P] (h𝓕 : ∀ t, N.history t ≤ 𝓕 t)
    (hA : MeasurableSet A) (hν : ν A ≠ ⊤) (T : ℝ≥0) : ∫ ω, gain N A 𝓕 T ω ∂P = 0 :=
  integral_stochInt_compensatedProcess_eq_zero h𝓕 hA hν T (stronglyMeasurable_holding hA)
    ⟨1, abs_holding_le⟩

lemma measurableSet_noEvent (hA : MeasurableSet A) (t : ℝ≥0) : MeasurableSet (noEvent N A t) :=
  N.measurable_eval (measurableSet_Ioc.prod hA) (measurableSet_singleton 0)

/-- The probability of no event up to `t` is `exp(-λ t)`. -/
theorem measureReal_noEvent (hA : MeasurableSet A) (hν : ν A ≠ ⊤) (t : ℝ≥0) :
    P.real (noEvent N A t) = Real.exp (-((ν A).toReal * t)) := by
  have hB : MeasurableSet (Ioc (0 : ℝ) t ×ˢ A) := measurableSet_Ioc.prod hA
  have h1 : P (noEvent N A t)
      = poissonMeasure (referenceIntensity ν (Ioc (0 : ℝ) t ×ˢ A)).toNNReal {0} := by
    have h := congrArg (fun m : Measure ℝ≥0∞ ↦ m {0})
      (N.poisson_law hB (referenceIntensity_box_ne_top hν))
    simp only [poissonMeasureENN] at h
    rw [Measure.map_apply (N.measurable_eval hB) (measurableSet_singleton 0),
      Measure.map_apply (by fun_prop) (measurableSet_singleton 0)] at h
    have e : (fun n : ℕ ↦ (n : ℝ≥0∞)) ⁻¹' {0} = {0} := by
      ext n
      simp
    rwa [e] at h
  rw [measureReal_def, h1, ← measureReal_def, poissonMeasure_real_singleton,
    ENNReal.coe_toNNReal_eq_toReal, referenceIntensity_box_toReal le_rfl t.coe_nonneg]
  simp [mul_comm]

/-- Just before `s` protection is still running with probability `exp(-λ s)`. -/
theorem measureReal_alive (hA : MeasurableSet A) (hν : ν A ≠ ⊤) (s : ℝ≥0) :
    P.real {ω | (s, ω) ∈ alive N A} = Real.exp (-((ν A).toReal * s)) := by
  refine le_antisymm ?_ ?_
  · rcases eq_or_ne s 0 with rfl | hs
    · simpa using measureReal_le_one
    have hne : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 hs⟩
    have hc : Tendsto (fun t : ℝ≥0 ↦ Real.exp (-((ν A).toReal * t))) (𝓝[<] s)
        (𝓝 (Real.exp (-((ν A).toReal * s)))) :=
      Continuous.continuousWithinAt (by fun_prop)
    refine ge_of_tendsto hc (eventually_mem_nhdsWithin.mono fun t (ht : t < s) ↦ ?_)
    obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
      (nonempty_Ioo.2 ht)
    rw [← measureReal_noEvent (N := N) hA hν t]
    exact measureReal_mono fun ω hω ↦ noEvent_anti hn.1.le (mem_alive.1 hω n hn.2)
  · rw [← measureReal_noEvent (N := N) hA hν s]
    exact measureReal_mono fun ω hω ↦ mem_alive.2 fun n hn ↦ noEvent_anti hn.le hω

/-- The expected time under protection before `T`, times the rate, is the probability of an event
before `T`. -/
theorem rate_mul_integral_holding_sq (hA : MeasurableSet A) (hν : ν A ≠ ⊤) (T : ℝ≥0) :
    (ν A).toReal * ∫ ω, ∫ s in Ioc 0 T, holding N A (s, ω) ^ 2 ∂timeMeasure ∂P
      = 1 - Real.exp (-((ν A).toReal * T)) := by
  have hm : Measurable (holding N A) :=
    ((stronglyMeasurable_holding hA).mono N.history.predictable_le_prod).measurable
  have hfin : IsFiniteMeasure (timeMeasure.restrict (Ioc 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hint : Integrable (Function.uncurry fun ω s ↦ holding N A (s, ω) ^ 2)
      (P.prod (timeMeasure.restrict (Ioc 0 T))) :=
    Integrable.of_bound ((hm.comp measurable_swap).pow_const 2).aestronglyMeasurable 1
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, Function.uncurry, abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (abs_holding_le _))
  have hs (s : ℝ≥0) : ∫ ω, holding N A (s, ω) ^ 2 ∂P = Real.exp (-((ν A).toReal * s)) := by
    have hms : MeasurableSet {ω | (s, ω) ∈ alive N A} := by
      have h : MeasurableSet (alive N A) := MeasurableSet.compl <| MeasurableSet.iUnion fun n ↦
        measurableSet_Ioi.prod (measurableSet_noEvent hA _).compl
      exact measurable_prodMk_left h
    rw [← measureReal_alive (N := N) hA hν s, ← integral_indicator_one hms]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    by_cases h : (s, ω) ∈ alive N A <;> simp [holding, h]
  have hd (s : ℝ) : HasDerivAt (fun s : ℝ ↦ -Real.exp (-((ν A).toReal * s)))
      ((ν A).toReal * Real.exp (-((ν A).toReal * s))) s := by
    have h : HasDerivAt (fun s : ℝ ↦ -Real.exp (-((ν A).toReal * s)))
        (-(Real.exp (-((ν A).toReal * s)) * -((ν A).toReal * 1))) s :=
      (((hasDerivAt_id s).const_mul (ν A).toReal).fun_neg).exp.fun_neg
    exact h.congr_deriv (by ring)
  rw [integral_integral_swap hint, integral_congr_ae (ae_of_all _ hs),
    setIntegral_timeMeasure_Ioc_eq_intervalIntegral (a := 0) (b := T) zero_le
      (fun s ↦ Real.exp (-((ν A).toReal * s))),
    ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [NNReal.coe_zero, mul_zero, neg_zero, Real.exp_zero]
  ring

/-- **The variance of the gain on protection is the probability of an event before `T`.** The mean
is `0` (`integral_gain`), so the second moment is the variance. -/
theorem integral_sq_gain {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsComplete P] (h𝓕 : ∀ t, N.history t ≤ 𝓕 t)
    (hA : MeasurableSet A) (hν : ν A ≠ ⊤) (T : ℝ≥0) :
    ∫ ω, gain N A 𝓕 T ω ^ 2 ∂P = P.real (noEvent N A T)ᶜ := by
  rw [probReal_compl_eq_one_sub (measurableSet_noEvent hA T), measureReal_noEvent hA hν,
    ← rate_mul_integral_holding_sq (N := N) hA hν T]
  exact integral_sq_stochInt_compensatedProcess h𝓕 hA hν T (stronglyMeasurable_holding hA)
    ⟨1, abs_holding_le⟩

/-- With a hazard rate of 2% a year and five years to run, the variance is `1 - exp(-1/10)`. -/
theorem integral_sq_gain_five_years {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsComplete P]
    (h𝓕 : ∀ t, N.history t ≤ 𝓕 t) (hA : MeasurableSet A) (hν : ν A = ENNReal.ofReal (1 / 50)) :
    ∫ ω, gain N A 𝓕 5 ω ^ 2 ∂P = 1 - Real.exp (-(1 / 10)) := by
  have hν' : ν A ≠ ⊤ := by simp [hν]
  rw [integral_sq_gain h𝓕 hA hν', probReal_compl_eq_one_sub (measurableSet_noEvent hA 5),
    measureReal_noEvent hA hν', hν, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

end MathFinLib.Examples.DefaultSwapGain
