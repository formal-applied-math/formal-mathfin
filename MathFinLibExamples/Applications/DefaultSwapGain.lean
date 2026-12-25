/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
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

Almost surely no two events share an instant, and if there is an event before `T`, then there is a
first one. So the payments `∫ H dN`, the number of events counted while protection runs, are `1` if
there is an event up to `T` and `0` if there is none: protection pays at the first event and nothing
after it (`payments_ae_eq`). Such a random measure `N` exists for every σ-finite `ν`
(`exists_poissonRandomMeasure`).

The holding is known just before each date, since it looks only at the dates strictly before. So the
gain is a stochastic integral, and the isometry for the compensated Poisson measure gives its
variance:

* the premium `λ` is fair: the gain has mean `0`;
* the variance of the gain is **the probability `1 - exp(-λ T)` of an event before `T`**.

For the hazard rate `λ = 2%` and `T = 5` years the variance is `1 - exp(-1/10) ≈ 0.095`, a standard
deviation of about `0.31` per unit of protection. The model has a constant rate, no recovery and no
interest, and the law `P` is the one under which the events have the rate `λ`.

## Main results

* `payments_ae_eq`: protection pays `1` at the first event and nothing after it.
* `gain_ae_eq`, `gain_ae_eq_indicator`: the protection payment minus the premium paid.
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

open MeasureTheory ProbabilityTheory TopologicalSpace Set MathFinLib PoissonRandomMeasure
open MathFinLib.ItoIntegralL2
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {E : Type*} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  (N : PoissonRandomMeasure P ν) (A : Set E)

/-- No event up to the date `t`. -/
def noEvent (t : ℝ≥0) : Set Ω := {ω | N.N ω (Ioc (0 : ℝ) t ×ˢ A) = 0}

/-- The dates and outcomes with no event strictly before the date. -/
def alive : Set (ℝ≥0 × Ω) := {z | N.N z.2 (Ioo (0 : ℝ) z.1 ×ˢ A) = 0}

/-- The holding: one unit of protection until the first event. -/
noncomputable def holding : ℝ≥0 × Ω → ℝ := (alive N A).indicator 1

/-- The **gain on protection** up to `T`: the holding integrated against the compensated number of
events. -/
noncomputable def gain (𝓕 : Filtration ℝ≥0 mΩ) (T : ℝ≥0) : Ω → ℝ :=
  stochInt 𝓕 P (N.compensatedProcess A) (holding N A) T

variable {N A}

/-- There is an event strictly before the date if and only if there is one up to some earlier date
of a countable dense set. -/
lemma compl_alive : (alive N A)ᶜ
    = ⋃ n : ℕ, Ioi (denseSeq ℝ≥0 n) ×ˢ (noEvent N A (denseSeq ℝ≥0 n))ᶜ := by
  ext ⟨s, ω⟩
  have e : Ioo (0 : ℝ) s ×ˢ A
      = ⋃ n : {n // denseSeq ℝ≥0 n < s}, Ioc (0 : ℝ) (denseSeq ℝ≥0 n) ×ˢ A := by
    ext ⟨x, y⟩
    simp only [mem_prod, mem_Ioo, mem_iUnion, mem_Ioc, Subtype.exists, exists_prop]
    refine ⟨fun ⟨⟨h0, hs⟩, hy⟩ ↦ ?_, fun ⟨n, hn, ⟨h0, hx⟩, hy⟩ ↦
      ⟨⟨h0, hx.trans_lt (NNReal.coe_lt_coe.2 hn)⟩, hy⟩⟩
    obtain ⟨n, hn⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
      (nonempty_Ioo.2 ((Real.toNNReal_lt_iff_lt_coe h0.le).2 hs))
    exact ⟨n, hn.2, ⟨h0, Real.toNNReal_le_iff_le_coe.1 hn.1.le⟩, hy⟩
  have h : N.N ω (Ioo (0 : ℝ) s ×ˢ A) = 0
      ↔ ∀ n, denseSeq ℝ≥0 n < s → N.N ω (Ioc (0 : ℝ) (denseSeq ℝ≥0 n) ×ˢ A) = 0 := by
    rw [e, measure_iUnion_null_iff, Subtype.forall]
  simp only [alive, noEvent, mem_compl_iff, mem_ofPred_eq, mem_iUnion, mem_prod, mem_Ioi, h,
    not_forall, exists_prop]

/-- Whether protection is still running at a date is known just before it. -/
theorem measurableSet_alive (hA : MeasurableSet A) :
    MeasurableSet[N.history.predictable] (alive N A) := by
  refine MeasurableSet.of_compl ?_
  rw [compl_alive]
  refine MeasurableSet.iUnion fun n ↦ measurableSet_predictable_Ioi_prod (MeasurableSet.compl ?_)
  exact measurable_count_history hA _ (measurableSet_singleton 0)

/-- The holding is known just before each date. -/
theorem stronglyMeasurable_holding (hA : MeasurableSet A) :
    StronglyMeasurable[N.history.predictable] (holding N A) :=
  StronglyMeasurable.indicator stronglyMeasurable_const (measurableSet_alive hA)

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
  exact (h T).trans (compensatedMarkIntegral_indicator_fst hA _ T ω)

/-- **Protection pays `1` at the first event and nothing after it.** Almost surely, for every
maturity `T` at once, the payments up to `T` are `1` if there is an event up to `T` and `0` if there
is none. -/
theorem payments_ae_eq (hA : MeasurableSet A) (hν : ν A ≠ ⊤) : ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
    ∫ z in Ioc (0 : ℝ) T ×ˢ A, holding N A (z.1.toNNReal, ω) ∂N.N ω
      = (noEvent N A T)ᶜ.indicator 1 ω := by
  filter_upwards [N.ae_exists_first_jump hA hν] with ω h1 T
  by_cases h2 : N.N ω (Ioc (0 : ℝ) T ×ˢ A) = 0
  · rw [indicator_of_notMem (not_not.2 h2 : ω ∉ (noEvent N A T)ᶜ), setIntegral_measure_zero _ h2]
  rw [indicator_of_mem (h2 : ω ∈ (noEvent N A T)ᶜ)]
  -- the first event is at the time `s`: protection runs up to `s` and not after it
  obtain ⟨s, hs, h3, h4⟩ := h1 T h2
  have h5 : EqOn (fun z : ℝ × E ↦ holding N A (z.1.toNNReal, ω))
      ((Ioc 0 s ×ˢ A).indicator 1) (Ioc (0 : ℝ) T ×ˢ A) := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have h6 : (x.toNNReal, ω) ∈ alive N A ↔ x ≤ s := by
      rw [alive, mem_ofPred_eq, Real.coe_toNNReal x hx.1.le]
      refine ⟨fun h ↦ ?_, fun h ↦ measure_mono_null (prod_mono_left (Ioo_subset_Ioo_right h)) h3⟩
      by_contra h7
      have h8 : ({s} : Set ℝ) ×ˢ A ⊆ Ioo 0 x ×ˢ A :=
        prod_mono_left (singleton_subset_iff.2 ⟨hs.1, not_le.1 h7⟩)
      exact one_ne_zero (h4.symm.trans (measure_mono_null h8 h))
    by_cases h7 : x ≤ s
    · simp [holding, h6.2 h7, hx.1, h7, hy]
    · simp [holding, mt h6.1 h7, h7]
  have h6 : N.N ω (Ioc 0 s ×ˢ A) = 1 := by
    rw [← Ioo_union_right hs.1, union_prod, measure_union (Set.disjoint_prod.2 (.inl (by simp)))
      ((measurableSet_singleton s).prod hA), h3, h4, zero_add]
  have h7 : Ioc 0 s ×ˢ A ⊆ Ioc (0 : ℝ) T ×ˢ A := prod_mono_left (Ioc_subset_Ioc_right hs.2)
  rw [setIntegral_congr_fun (measurableSet_Ioc.prod hA) h5, integral_indicator_one
    (measurableSet_Ioc.prod hA), measureReal_restrict_apply (measurableSet_Ioc.prod hA),
    inter_eq_left.2 h7, measureReal_def, h6]
  simp

/-- **The gain is the payment at the first event minus the premium paid**, almost surely: `1` if
there is an event up to `T`, less the rate times the time under protection. -/
theorem gain_ae_eq_indicator {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsComplete P]
    (h𝓕 : ∀ t, N.history t ≤ 𝓕 t) (hA : MeasurableSet A) (hν : ν A ≠ ⊤) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, gain N A 𝓕 T ω = (noEvent N A T)ᶜ.indicator 1 ω
        - (ν A).toReal * ∫ s in Ioc 0 T, holding N A (s, ω) ∂timeMeasure := by
  filter_upwards [gain_ae_eq h𝓕 hA hν T, payments_ae_eq (N := N) hA hν] with ω h1 h2
  rw [h1, h2]

/-- The gain is square-integrable. -/
theorem memLp_gain {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsComplete P] (h𝓕 : ∀ t, N.history t ≤ 𝓕 t)
    (hA : MeasurableSet A) (hν : ν A ≠ ⊤) (T : ℝ≥0) : MemLp (gain N A 𝓕 T) 2 P :=
  memLp_stochInt_compensatedProcess h𝓕 hA hν T (stronglyMeasurable_holding hA)
    ⟨1, abs_holding_le⟩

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
  rw [noEvent, N.measureReal_count_eq_zero (measurableSet_Ioc.prod hA)
    (referenceIntensity_box_ne_top hν), referenceIntensity_box_toReal le_rfl t.coe_nonneg,
    sub_zero, mul_comm (t : ℝ)]

/-- Just before `s` protection is still running with probability `exp(-λ s)`. -/
theorem measureReal_alive (hA : MeasurableSet A) (hν : ν A ≠ ⊤) (s : ℝ≥0) :
    P.real {ω | (s, ω) ∈ alive N A} = Real.exp (-((ν A).toReal * s)) := by
  have e : referenceIntensity ν (Ioo (0 : ℝ) s ×ˢ A)
      = referenceIntensity ν (Ioc (0 : ℝ) s ×ˢ A) := by
    rw [referenceIntensity, Measure.prod_prod, Measure.prod_prod, measure_congr
      (Ioo_ae_eq_Ioc (μ := volume.restrict (Ici (0 : ℝ))) (a := 0) (b := (s : ℝ)))]
  have h := N.measureReal_count_eq_zero (measurableSet_Ioo.prod hA)
    (e.trans_ne (referenceIntensity_box_ne_top hν))
  rw [e, referenceIntensity_box_toReal le_rfl s.coe_nonneg, sub_zero, mul_comm (s : ℝ)] at h
  exact h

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
    have hms : MeasurableSet {ω | (s, ω) ∈ alive N A} :=
      measurable_prodMk_left (N.history.predictable_le_prod _ (measurableSet_alive hA))
    rw [← measureReal_alive (N := N) hA hν s, ← integral_indicator_one hms]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    by_cases h : (s, ω) ∈ alive N A <;> simp [holding, h]
  rw [integral_integral_swap hint, integral_congr_ae (ae_of_all _ hs),
    setIntegral_timeMeasure_Ioc_eq_intervalIntegral (a := 0) (b := T) zero_le
      (fun s ↦ Real.exp (-((ν A).toReal * s))), NNReal.coe_zero]
  rcases eq_or_ne (ν A).toReal 0 with h | h
  · simp [h]
  · rw [intervalIntegral_exp_neg_mul h, mul_div_cancel₀ _ h]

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
