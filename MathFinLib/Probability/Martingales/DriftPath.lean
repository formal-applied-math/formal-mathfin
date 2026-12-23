/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFinLib.Probability.Brownian.Ito.IntegralBase

/-! # The drift path of a bounded continuous rate

The path-level half of `AdaptedDrift`: for a bounded rate `b` with continuous paths, the
pathwise integral `A_t(ω) = ∫₀ᵗ b_s(ω) ds` and what holds on every single path, with no
σ-algebra or filtration in sight.

## Main definitions

* `driftPath`: the drift path `A_t(ω) = ∫₀ᵗ b_s(ω) ds`, the pathwise integral of the drift
  rate `b` against `timeMeasure`.

## Main results

* `driftPath_sub`: the increment of the drift path over `(s, t]` is the integral of the rate
  over `(s, t]`; `driftPath_sub_of_integrableOn` asks only that the rate be integrable.
* `abs_driftPath_sub_le`: the drift path is Lipschitz in time, with the bound of the rate as
  constant.
* `continuous_driftPath`: the drift path is continuous.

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

end AdaptedDrift

end MathFinLib
