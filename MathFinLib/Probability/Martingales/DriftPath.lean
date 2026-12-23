/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye, axknxla
-/
module

public import MathFinLib.Probability.Brownian.Ito.IntegralBase

/-! # The drift path of a rate

The path-level half of `AdaptedDrift`: the pathwise integral `A_t(ω) = ∫₀ᵗ b_s(ω) ds` of a rate `b`
and what holds on every single path. For a bounded rate with continuous paths the integral is
Lipschitz in time. For a rate that is only integrable over each bounded interval, such as a default
intensity or a square-root short rate, it is continuous, and nondecreasing when the rate is
nonnegative. The integral of a progressive rate is adapted.

## Main definitions

* `driftPath`: the drift path `A_t(ω) = ∫₀ᵗ b_s(ω) ds`, the pathwise integral of the drift
  rate `b` against `timeMeasure`.

## Main results

* `driftPath_sub`: the increment of the drift path over `(s, t]` is the integral of the rate
  over `(s, t]`; `driftPath_sub_of_integrableOn` asks only that the rate be integrable.
* `abs_driftPath_sub_le`: the drift path is Lipschitz in time, with the bound of the rate as
  constant.
* `continuous_driftPath`: the drift path is continuous.
* `continuousOn_setIntegral_Ioc`: the integral of an integrable function is continuous in its upper
  limit.
* `continuous_driftPath_of_integrableOn`, `driftPath_le_driftPath`: the drift path of a locally
  integrable rate is continuous, and nondecreasing when the rate is nonnegative.
* `stronglyAdapted_driftPath_of_isStronglyProgressive`: the drift path of a progressive rate is
  adapted.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  ch. 3.

## Tags

drift, pathwise integral, Lipschitz path, Itô process, MSC 60H05,
MSC 28A25
-/

@[expose] public section

namespace MathFinLib
namespace AdaptedDrift

open MeasureTheory ProbabilityTheory Filter Topology
open ItoIntegralL2
open scoped NNReal ENNReal

variable {Ω : Type*} {b : ℝ≥0 → Ω → ℝ}
  (hb_cont : ∀ ω, Continuous fun s ↦ b s ω) {Cb : ℝ} (hb_bdd : ∀ s ω, |b s ω| ≤ Cb)

/-- The drift path `A_t = ∫₀ᵗ b_s ds`, the pathwise integral of the drift rate. -/
noncomputable def driftPath (b : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ s in Set.Ioc 0 t, b s ω ∂timeMeasure

/-- The drift path at `t` depends only on the rate on `(0, t]`. -/
theorem driftPath_congr {b' : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {ω : Ω}
    (h : ∀ s ∈ Set.Ioc 0 t, b s ω = b' s ω) : driftPath b t ω = driftPath b' t ω :=
  setIntegral_congr_fun measurableSet_Ioc h

/-- The drift path of the constant rate `c` is `∫₀ᵗ c ds = t c`. -/
theorem driftPath_const (c : ℝ) (t : ℝ≥0) (ω : Ω) : driftPath (fun _ _ ↦ c) t ω = t * c := by
  rw [driftPath, setIntegral_const, smul_eq_mul, measureReal_def, timeMeasure_Ioc,
    NNReal.coe_zero, sub_zero, ENNReal.toReal_ofReal t.coe_nonneg]

/-- The drift path of the constant rate `1` is the time: `∫₀ᵗ 1 ds = t`. -/
theorem driftPath_one (t : ℝ≥0) (ω : Ω) : driftPath (fun _ _ ↦ (1 : ℝ)) t ω = t := by
  rw [driftPath_const, mul_one]

/-- A bounded continuous path is integrable over a bounded interval of time. -/
theorem integrableOn_Ioc {ω : Ω} (hb_cont : Continuous fun s ↦ b s ω) {Cb : ℝ}
    (hb_bdd : ∀ s, |b s ω| ≤ Cb) (u t : ℝ≥0) :
    IntegrableOn (fun s ↦ b s ω) (Set.Ioc u t) timeMeasure :=
  Measure.integrableOn_of_bounded (by rw [timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top)
    hb_cont.aestronglyMeasurable (ae_of_all _ fun s ↦ (Real.norm_eq_abs _).trans_le (hb_bdd s))

/-- The increment over `(s, t]` of the integral of a rate that is integrable on `(0, t]` is the
integral of the rate over `(s, t]`. -/
theorem driftPath_sub_of_integrableOn {ω : Ω} {s t : ℝ≥0} (hst : s ≤ t)
    (hb : IntegrableOn (fun x ↦ b x ω) (Set.Ioc 0 t) timeMeasure) :
    driftPath b t ω - driftPath b s ω = ∫ x in Set.Ioc s t, b x ω ∂timeMeasure := by
  rw [driftPath, driftPath, ← Set.Ioc_union_Ioc_eq_Ioc zero_le hst,
    setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hb.mono_set (Set.Ioc_subset_Ioc_right hst)) (hb.mono_set (Set.Ioc_subset_Ioc_left zero_le)),
    add_sub_cancel_left]

/-- The increment of the drift path over `(s, t]` is the integral of the rate over it. -/
theorem driftPath_sub {ω : Ω} (hb_cont : Continuous fun s ↦ b s ω) {Cb : ℝ}
    (hb_bdd : ∀ s, |b s ω| ≤ Cb) {s t : ℝ≥0} (hst : s ≤ t) :
    driftPath b t ω - driftPath b s ω = ∫ x in Set.Ioc s t, b x ω ∂timeMeasure :=
  driftPath_sub_of_integrableOn hst (integrableOn_Ioc hb_cont hb_bdd 0 t)

include hb_cont hb_bdd in
/-- **The drift path is Lipschitz in time**, with the bound of the rate as its constant. -/
theorem abs_driftPath_sub_le ⦃s t : ℝ≥0⦄ (hst : s ≤ t) (ω : Ω) :
    |driftPath b t ω - driftPath b s ω| ≤ Cb * ((t : ℝ) - s) := by
  rw [driftPath_sub (hb_cont ω) (fun s ↦ hb_bdd s ω) hst, ← Real.norm_eq_abs]
  refine
      (norm_setIntegral_le_of_norm_le_const (by rw [timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top)
    fun x _ ↦ (Real.norm_eq_abs _).trans_le (hb_bdd x ω)).trans_eq ?_
  rw [measureReal_def, timeMeasure_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.2 (NNReal.coe_le_coe.2 hst))]

include hb_cont hb_bdd in
/-- Every drift path is continuous. -/
theorem continuous_driftPath (ω : Ω) : Continuous fun t ↦ driftPath b t ω := by
  have hCb : 0 ≤ Cb := (abs_nonneg _).trans (hb_bdd 0 ω)
  refine (LipschitzWith.of_dist_le_mul (K := Cb.toNNReal) fun s t ↦ ?_).continuous
  rw [Real.dist_eq, NNReal.dist_eq, Real.coe_toNNReal _ hCb]
  rcases le_total t s with h | h
  · exact (abs_driftPath_sub_le hb_cont hb_bdd h ω).trans_eq
      (by rw [abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 h))])
  · rw [abs_sub_comm, abs_sub_comm (s : ℝ)]
    exact (abs_driftPath_sub_le hb_cont hb_bdd h ω).trans_eq
      (by rw [abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 h))])

/-! ### Rates that are only integrable

A nonnegative or unbounded rate, such as a default intensity or a square-root short rate, need not
be bounded or continuous. Its drift path is still finite, continuous and, for a nonnegative rate,
nondecreasing on every path that is integrable over each bounded interval. -/

section Integrable

variable {c : ℝ≥0 → Ω → ℝ} {ω : Ω} {s t : ℝ≥0}

/-- The drift path starts at zero. -/
theorem driftPath_zero (b : ℝ≥0 → Ω → ℝ) (ω : Ω) : driftPath b 0 ω = 0 := by
  simp [driftPath]

/-- The drift path of a sum of integrable rates is the sum of the drift paths. -/
theorem driftPath_add_of_integrableOn (hb : IntegrableOn (fun s ↦ b s ω) (Set.Ioc 0 t) timeMeasure)
    (hc : IntegrableOn (fun s ↦ c s ω) (Set.Ioc 0 t) timeMeasure) :
    driftPath (fun s ω ↦ b s ω + c s ω) t ω = driftPath b t ω + driftPath c t ω :=
  integral_add hb hc

/-- The drift path of a rate that is nonnegative and integrable on `(0, t]` is nondecreasing
up to `t`. -/
theorem driftPath_le_driftPath (hb : IntegrableOn (fun s ↦ b s ω) (Set.Ioc 0 t) timeMeasure)
    (h0 : ∀ s, 0 ≤ b s ω) (hst : s ≤ t) : driftPath b s ω ≤ driftPath b t ω :=
  setIntegral_mono_set hb (ae_of_all _ h0) (Set.Ioc_subset_Ioc_right hst).eventuallySubset

/-- The drift path of a nonnegative rate is nonnegative. -/
theorem driftPath_nonneg (h0 : ∀ s, 0 ≤ b s ω) (t : ℝ≥0) : 0 ≤ driftPath b t ω :=
  integral_nonneg h0

/-- **The integral of an integrable function is continuous in its upper limit**, on `[0, T]` if the
function is integrable on `(0, T]`. -/
theorem continuousOn_setIntegral_Ioc {g : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hg : IntegrableOn g (Set.Ioc 0 T) timeMeasure) :
    ContinuousOn (fun t ↦ ∫ s in Set.Ioc 0 t, g s ∂timeMeasure) (Set.Icc 0 T) := by
  have hc : Continuous fun t ↦ ∫ s in Set.Ioc 0 T, (Set.Iic t).indicator g s ∂timeMeasure := by
    refine continuous_iff_continuousAt.2 fun t ↦ ?_
    refine continuousAt_of_dominated (bound := fun s ↦ ‖g s‖)
      (Eventually.of_forall fun _ ↦ hg.aestronglyMeasurable.indicator measurableSet_Iic)
      (Eventually.of_forall fun u ↦ ae_of_all _ fun s ↦ norm_indicator_le_norm_self _ _) hg.norm ?_
    have hne : ∀ᵐ s ∂(timeMeasure.restrict (Set.Ioc 0 T)), s ≠ t := by
      refine ae_mono Measure.restrict_le_self ?_
      change ∀ᵐ s ∂timeMeasure, s ≠ t
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_eq_eq_singleton] using timeMeasure_singleton t
    filter_upwards [hne] with s hst
    rcases lt_or_gt_of_ne hst with h | h
    · refine (continuousAt_congr ?_).2 (continuousAt_const (y := g s))
      filter_upwards [Ioi_mem_nhds h] with u hu
      exact Set.indicator_of_mem (le_of_lt hu) _
    · refine (continuousAt_congr ?_).2 (continuousAt_const (y := (0 : ℝ)))
      filter_upwards [Iio_mem_nhds h] with u hu
      exact Set.indicator_of_notMem (not_le.2 hu) _
  refine hc.continuousOn.congr fun t ht ↦ ?_
  beta_reduce
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    Set.inter_comm, Set.Ioc_inter_Iic, min_eq_right ht.2]

/-- **The drift path of a locally integrable rate is continuous.** -/
theorem continuous_driftPath_of_integrableOn
    (hb : ∀ t, IntegrableOn (fun s ↦ b s ω) (Set.Ioc 0 t) timeMeasure) :
    Continuous fun t ↦ driftPath b t ω :=
  continuous_iff_continuousAt.2 fun t ↦
    (continuousOn_setIntegral_Ioc (hb (t + 1)) t ⟨zero_le, le_self_add⟩).continuousAt
      (mem_of_superset (Iic_mem_nhds (lt_add_one t)) fun _ hs ↦ ⟨zero_le, hs⟩)

/-- **The drift path of a progressive rate is adapted**: the integral up to `t` is measurable for
the information at `t`. No bound, continuity or integrability is needed: on a path that is not
integrable the integral is `0` by convention. -/
theorem stronglyAdapted_driftPath_of_isStronglyProgressive {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (hb : IsStronglyProgressive 𝓕 b) :
    StronglyAdapted 𝓕 (driftPath b) := by
  intro t
  have hfin : IsFiniteMeasure (timeMeasure.restrict (Set.Ioc 0 t)) :=
    ⟨by rw [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have he : driftPath b t = fun ω ↦ ∫ s : Set.Iic t, b s ω
      ∂(timeMeasure.restrict (Set.Ioc 0 t)).comap Subtype.val := by
    funext ω
    rw [integral_subtype_comap measurableSet_Iic fun s ↦ b s ω,
      Measure.restrict_restrict measurableSet_Iic,
      Set.inter_eq_right.2 (Set.Ioc_subset_Iic_self)]
    rfl
  rw [he]
  have hS : SFinite ((timeMeasure.restrict (Set.Ioc 0 t)).comap
    (Subtype.val : Set.Iic t → ℝ≥0)) := inferInstance
  let : MeasurableSpace Ω := 𝓕 t
  exact (hb t).integral_prod_left

end Integrable

end AdaptedDrift

end MathFinLib
