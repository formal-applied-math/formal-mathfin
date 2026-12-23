/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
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
  over `(s, t]`.
* `abs_driftPath_sub_le`: the drift path is Lipschitz in time, with the bound of the rate as
  constant.
* `continuous_driftPath`: the drift path is continuous.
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

/-- The drift path of the constant rate `1` is the time: `∫₀ᵗ 1 ds = t`. -/
theorem driftPath_one (t : ℝ≥0) (ω : Ω) : driftPath (fun _ _ ↦ (1 : ℝ)) t ω = t := by
  rw [driftPath, setIntegral_const, smul_eq_mul, mul_one, measureReal_def, timeMeasure_Ioc,
    NNReal.coe_zero, sub_zero]
  exact ENNReal.toReal_ofReal t.coe_nonneg

/-- A bounded continuous path is integrable over a bounded interval of time. -/
theorem integrableOn_Ioc {ω : Ω} (hb_cont : Continuous fun s ↦ b s ω) {Cb : ℝ}
    (hb_bdd : ∀ s, |b s ω| ≤ Cb) (u t : ℝ≥0) :
    IntegrableOn (fun s ↦ b s ω) (Set.Ioc u t) timeMeasure :=
  Measure.integrableOn_of_bounded (by rw [timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top)
    hb_cont.aestronglyMeasurable (ae_of_all _ fun s ↦ (Real.norm_eq_abs _).trans_le (hb_bdd s))

/-- The increment of the drift path over `(s, t]` is the integral of the rate over it. -/
theorem driftPath_sub {ω : Ω} (hb_cont : Continuous fun s ↦ b s ω) {Cb : ℝ}
    (hb_bdd : ∀ s, |b s ω| ≤ Cb) {s t : ℝ≥0} (hst : s ≤ t) :
    driftPath b t ω - driftPath b s ω = ∫ x in Set.Ioc s t, b x ω ∂timeMeasure := by
  rw [driftPath, driftPath, ← Set.Ioc_union_Ioc_eq_Ioc zero_le hst,
    setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (integrableOn_Ioc hb_cont hb_bdd 0 s) (integrableOn_Ioc hb_cont hb_bdd s t),
    add_sub_cancel_left]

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

/-- **The drift path of a locally integrable rate is continuous.** -/
theorem continuous_driftPath_of_integrableOn
    (hb : ∀ t, IntegrableOn (fun s ↦ b s ω) (Set.Ioc 0 t) timeMeasure) :
    Continuous fun t ↦ driftPath b t ω := by
  refine continuous_iff_continuousAt.2 fun t ↦ ?_
  have he : (fun x ↦ driftPath b x ω) =ᶠ[𝓝 t] fun x ↦
      ∫ s in Set.Ioc 0 (t + 1), (Set.Iic x).indicator (fun s ↦ b s ω) s ∂timeMeasure := by
    filter_upwards [eventually_lt_nhds (lt_add_one t)] with x hx
    rw [setIntegral_indicator measurableSet_Iic, driftPath, ← Set.Ioi_inter_Iic,
      ← Set.Ioi_inter_Iic, Set.inter_assoc, Set.Iic_inter_Iic, min_eq_right hx.le]
  refine ContinuousAt.congr ?_ he.symm
  refine continuousAt_of_dominated (bound := fun s ↦ ‖b s ω‖) (.of_forall fun x ↦
    (hb (t + 1)).aestronglyMeasurable.indicator measurableSet_Iic)
    (.of_forall fun x ↦ .of_forall fun s ↦ norm_indicator_le_norm_self (fun s ↦ b s ω) s)
    (hb (t + 1)).norm ?_
  filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 (timeMeasure_singleton t))]
    with s hs
  rcases lt_or_gt_of_ne (show s ≠ t from hs) with h | h
  · refine (continuousAt_const (y := b s ω)).congr ?_
    filter_upwards [eventually_gt_nhds h] with x hx
    exact (Set.indicator_of_mem (show s ∈ Set.Iic x from hx.le) fun s ↦ b s ω).symm
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [eventually_lt_nhds h] with x hx
    exact (Set.indicator_of_notMem (show s ∉ Set.Iic x from hx.not_ge) fun s ↦ b s ω).symm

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
