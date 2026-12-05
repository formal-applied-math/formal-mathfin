/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Probability.Brownian.Ito.DriftRiemannConvergence

/-! # The drift path of a bounded continuous rate

The path-level half of `AdaptedDrift`: for a bounded rate `b` with continuous paths, the
pathwise integral `A_t(ω) = ∫₀ᵗ b_s(ω) ds` and what holds on every single path, with no
σ-algebra or filtration in sight.

## Main definitions

* `driftPath`: the drift path `A_t(ω) = ∫₀ᵗ b_s(ω) ds`, the pathwise integral of the drift
  rate `b` against `timeMeasure`.

## Main results

* `driftPath_sub`: the increment of the drift path over `(s, t]` is the integral of the rate
  over `(s, t]`.
* `abs_driftPath_sub_le`: the drift path is Lipschitz in time, with the bound of the rate as
  constant.
* `continuous_driftPath`: the drift path is continuous.
* `tendsto_sum_mul_driftPath_sub`: at a path `ω` whose rate is continuous and bounded, for each
  `g` continuous and bounded on `[0, T]`, the sums `∑ₖ g(tₖ)·(A_{tₖ₊₁} − A_{tₖ})` along the
  uniform partitions converge (to `∫₀ᵀ g_s b_s ds`).

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  ch. 3.

## Tags

drift, pathwise integral, Riemann–Stieltjes sum, Lipschitz path, Itô process, MSC 60H05,
MSC 28A25
-/

@[expose] public section

namespace MathFin
namespace AdaptedDrift

open MeasureTheory ProbabilityTheory Filter Topology
open ItoIntegralL2 ItoIntegralBrownian ItoIntegralRiemannBridge QuadraticVariationL2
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

/-- **Riemann–Stieltjes sums against the drift path converge**, at a path `ω` whose rate is
continuous and bounded, for each `g : ℝ≥0 → ℝ` continuous and bounded on `[0, T]`:
`∑ₖ g(tₖ)·(A_{tₖ₊₁} − A_{tₖ}) → ∫₀ᵀ g_s b_s ds`. The sum is the integral of the left-endpoint
step function of `g` against `b ds`, and the step functions converge on `(0, T]` under the bound
of `g` (`tendsto_sum_indicator_unifPart`). -/
theorem tendsto_sum_mul_driftPath_sub {ω : Ω} (hb_cont : Continuous fun s ↦ b s ω) {Cb : ℝ}
    (hb_bdd : ∀ s, |b s ω| ≤ Cb) (T : ℝ≥0) {g : ℝ≥0 → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 T)) {Cg : ℝ} (hg_bdd : ∀ s ∈ Set.Icc 0 T, |g s| ≤ Cg) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range n, g (unifPart T n k)
        * (driftPath b (unifPart T n (k + 1)) ω - driftPath b (unifPart T n k) ω)) atTop
      (𝓝 (∫ s in Set.Ioc 0 T, g s * b s ω ∂timeMeasure)) := by
  have hCg : 0 ≤ Cg := (abs_nonneg _).trans (hg_bdd 0 ⟨le_rfl, zero_le⟩)
  have hCb : 0 ≤ Cb := (abs_nonneg _).trans (hb_bdd 0)
  -- on `(0, T]` the step function is a value of `g` on `[0, T]`, so `g`'s bound bounds it
  have hF_bdd (n : ℕ) {s : ℝ≥0} (hs : s ∈ Set.Ioc 0 T) :
      |∑ j ∈ Finset.range n, (Set.Ioc (unifPart T n j) (unifPart T n (j + 1))).indicator
        (fun _ ↦ g (unifPart T n j)) s| ≤ Cg := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using hCg
    · obtain ⟨k, hk, hval, -⟩ := cell_collapse T n hn s hs (fun j ↦ g (unifPart T n j))
      exact hval ▸ hg_bdd _ ⟨zero_le, unifPart_le_T hk.le⟩
  have : IsFiniteMeasure (timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) T)) :=
    ⟨by rw [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩
  set F : ℕ → ℝ≥0 → ℝ := fun n s ↦ ∑ j ∈ Finset.range n,
    (Set.Ioc (unifPart T n j) (unifPart T n (j + 1))).indicator (fun _ ↦ g (unifPart T n j)) s
  have hFm (n : ℕ) : Measurable (F n) :=
    Finset.measurable_fun_sum _ fun j _ ↦ measurable_const.indicator measurableSet_Ioc
  -- each sum is the integral of the step function against `b ds`
  have hsum (n : ℕ) : ∑ k ∈ Finset.range n, g (unifPart T n k)
        * (driftPath b (unifPart T n (k + 1)) ω - driftPath b (unifPart T n k) ω)
      = ∫ s in Set.Ioc 0 T, F n s * b s ω ∂timeMeasure := by
    have hint (j : ℕ) (hj : j ∈ Finset.range n) : Integrable (fun s ↦
        (Set.Ioc (unifPart T n j) (unifPart T n (j + 1))).indicator (fun _ ↦ g (unifPart T n j)) s
          * b s ω) (timeMeasure.restrict (Set.Ioc 0 T)) :=
      (integrable_const (Cg * Cb)).mono'
        ((measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable.mul
          hb_cont.aestronglyMeasurable)
        (ae_of_all _ fun s ↦ by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          refine mul_le_mul ?_ (hb_bdd s) (abs_nonneg _) hCg
          by_cases h : s ∈ Set.Ioc (unifPart T n j) (unifPart T n (j + 1))
          · simpa only [Set.indicator_of_mem h] using
              hg_bdd _ ⟨zero_le, unifPart_le_T (Finset.mem_range.mp hj).le⟩
          · simpa only [Set.indicator_of_notMem h, abs_zero] using hCg)
    simp only [F, Finset.sum_mul]
    rw [integral_finsetSum _ hint]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hcell : Set.Ioc 0 T ∩ Set.Ioc (unifPart T n k) (unifPart T n (k + 1))
        = Set.Ioc (unifPart T n k) (unifPart T n (k + 1)) :=
      Set.inter_eq_right.2 (Set.Ioc_subset_Ioc zero_le (unifPart_le_T (Finset.mem_range.mp hk)))
    have hind : (fun s ↦ (Set.Ioc (unifPart T n k) (unifPart T n (k + 1))).indicator
          (fun _ ↦ g (unifPart T n k)) s * b s ω)
        = (Set.Ioc (unifPart T n k) (unifPart T n (k + 1))).indicator
          fun s ↦ g (unifPart T n k) * b s ω := by
      funext s
      by_cases hs : s ∈ Set.Ioc (unifPart T n k) (unifPart T n (k + 1)) <;> simp [hs]
    rw [driftPath_sub hb_cont hb_bdd (unifPart_mono T n (Nat.le_succ k)), ← integral_const_mul,
      hind, setIntegral_indicator measurableSet_Ioc, hcell]
  simp only [hsum]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ Cg * Cb)
    (fun n ↦ (hFm n).aestronglyMeasurable.mul hb_cont.aestronglyMeasurable)
    (integrable_const _) (fun n ↦ ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul (hF_bdd n hs) (hb_bdd s)
      (abs_nonneg _) hCg
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (tendsto_sum_indicator_unifPart T hs (hg s ⟨hs.1.le, hs.2⟩)).mul_const _

end AdaptedDrift

end MathFin
