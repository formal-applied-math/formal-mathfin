/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFinLib.Probability.Martingales.DriftPath
public import MathFinLib.Probability.Brownian.Ito.DriftRiemannConvergence

/-! # The drift of an Itô process with adapted coefficients

The drift part of the adapted-coefficient Itô formula (`ItoFormulaAdapted`). For a bounded adapted
drift rate `b` with continuous paths, the pathwise integral `A_t = ∫₀ᵗ b_s ds` is taken as it
stands, with no modification:

* it is Lipschitz in time with the bound of `b` as constant, on every path
  (`abs_driftPath_sub_le`), which is the hypothesis the quadratic variation
  `AdaptedQuadraticVariation.tendsto_qv_adapted` asks of a drift;
* it is adapted, as a limit of Riemann sums of `𝓕_t`-measurable values, and so predictable, being
  continuous (`driftPath_isStronglyPredictable`);
* at each path with a continuous bounded rate and for each `g : ℝ≥0 → ℝ` continuous and
  bounded on `[0, T]`, its Riemann–Stieltjes
  sums converge: `∑ₖ g(tₖ)·(A_{tₖ₊₁} − A_{tₖ}) → ∫₀ᵀ g_s b_s ds`
  (`tendsto_sum_mul_driftPath_sub`), the drift half of the formula's first-order term.

## Main definitions

* `driftPath`: the drift path `A_t(ω) = ∫₀ᵗ b_s(ω) ds` (`DriftPath`, the path-level half of this
  development).

The pathwise limit process `driftContinuousMod` of the `L²` drift operator is this path for the
rate `(s, ω) ↦ ⇑g (s, ω)`: `driftContinuousMod_ae_eq_driftPath` gives, for each `t ≤ T`, almost
surely `driftContinuousMod T hBmeas g t ω = driftPath (fun s ω ↦ ⇑g (s, ω)) t ω`.

## Main results

The rate `b` is bounded and continuous in time where nothing else is said, and adapted to the
Brownian filtration for the measurability results.

* `driftPath_sub`: the increment of the drift path over `(s, t]` is the integral of the rate
  over `(s, t]`.
* `abs_driftPath_sub_le`: the drift path is Lipschitz in time, with the bound of the rate as
  constant.
* `continuous_driftPath`: the drift path is continuous.
* `stronglyAdapted_driftPath`: the pathwise integral of a bounded rate is adapted.
* `stronglyAdapted_driftPath_of_isStronglyPredictable`: adaptedness for any predictable rate.
* `stronglyAdapted_driftPath_of_continuous`: adaptedness for any continuous adapted rate.
* `continuousOn_setIntegral_Ioc`: the integral of an integrable function is continuous in its upper
  limit; `continuous_driftPath_of_integrableOn`: so is the drift path of a locally integrable rate.
* `stronglyMeasurable_driftPath`, `driftPath_isStronglyPredictable`: `A_t` is measurable for the
  Brownian filtration at time `t`, and the drift path is predictable.
* `tendsto_sum_mul_driftPath_sub`: at each path with a continuous bounded rate and for each `g`
  continuous and bounded on `[0, T]`, the
  sums `∑ₖ g(tₖ)·(A_{tₖ₊₁} − A_{tₖ})` along the uniform partitions converge (to `∫₀ᵀ g_s b_s ds`).

## Tags

Itô process, drift, Riemann–Stieltjes sum, predictable process, Itô formula, MSC 60H05, MSC 60G07
-/

@[expose] public section

namespace MathFinLib
namespace AdaptedDrift

open MeasureTheory ProbabilityTheory Filter Topology
open ItoIntegralL2 ItoIntegralBrownian ItoIntegralRiemannBridge QuadraticVariationL2
open scoped NNReal ENNReal

/-- Integrating a bounded continuous adapted rate along each path gives an adapted drift.
Each Riemann sum uses only observations up to the integration date. -/
theorem stronglyAdapted_driftPath {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {b : ℝ≥0 → Ω → ℝ} (hb_adap : StronglyAdapted 𝓕 b)
    (hb_cont : ∀ ω, Continuous fun s ↦ b s ω) {Cb : ℝ} (hb_bdd : ∀ s ω, |b s ω| ≤ Cb) :
    StronglyAdapted 𝓕 (driftPath b) := by
  intro t
  have hmeas (n : ℕ) : StronglyMeasurable[𝓕 t] fun ω ↦ ∑ k ∈ Finset.range n,
      b (unifPart t n k) ω * ((unifPart t n (k + 1) : ℝ) - unifPart t n k) :=
    Finset.stronglyMeasurable_fun_sum _ fun k hk ↦ ((hb_adap _).mono (𝓕.mono
      (unifPart_le_T (Finset.mem_range.mp hk).le))).mul_const _
  let : MeasurableSpace Ω := 𝓕 t
  exact stronglyMeasurable_of_tendsto atTop hmeas (tendsto_pi_nhds.2 fun ω ↦
    tendsto_riemannSum_setIntegral (hb_cont ω) (fun s ↦ hb_bdd s ω) t)

/-- **The pathwise integral of a predictable rate is adapted.** At time `t`, the rate clamped in
time at `t` is jointly measurable for `ℱ t` and has the same integral up to `t`. Nothing is asked of
the paths of the rate: where the rate is not integrable the integral is zero. -/
theorem stronglyAdapted_driftPath_of_isStronglyPredictable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {b : ℝ≥0 → Ω → ℝ} (hb : IsStronglyPredictable ℱ b) :
    StronglyAdapted ℱ (driftPath b) := by
  intro t
  have hprog := hb.isStronglyProgressive t
  let : MeasurableSpace Ω := ℱ t
  have htime : Measurable fun s : ℝ≥0 ↦ (⟨min s t, min_le_right s t⟩ : Set.Iic t) :=
    (measurable_id.min measurable_const).subtype_mk
  have hjoint : StronglyMeasurable fun p : Ω × ℝ≥0 ↦ b (min p.2 t) p.1 :=
    hprog.comp_measurable ((htime.comp measurable_snd).prodMk measurable_fst)
  have he : driftPath b t = driftPath (fun s ω ↦ b (min s t) ω) t := by
    funext ω
    exact driftPath_congr fun s hs ↦ by rw [min_eq_left hs.2]
  rw [he]
  exact hjoint.integral_prod_right

/-- The pathwise integral of a continuous adapted rate is adapted. -/
theorem stronglyAdapted_driftPath_of_continuous {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {b : ℝ≥0 → Ω → ℝ} (hb : StronglyAdapted ℱ b)
    (hbc : ∀ ω, Continuous fun s ↦ b s ω) : StronglyAdapted ℱ (driftPath b) :=
  stronglyAdapted_driftPath_of_isStronglyPredictable
    (StronglyAdapted.isStronglyPredictable_of_leftContinuous hb
      fun ω _ ↦ (hbc ω).continuousWithinAt)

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

/-- The path `t ↦ ∫₀ᵗ b_s ds` of a rate that is integrable on every `(0, T]` is continuous. -/
theorem continuous_driftPath_of_integrableOn {Ω : Type*} {b : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hb : ∀ T, IntegrableOn (fun s ↦ b s ω) (Set.Ioc 0 T) timeMeasure) :
    Continuous fun t ↦ driftPath b t ω :=
  continuous_iff_continuousAt.2 fun t ↦
    (continuousOn_setIntegral_Ioc (hb (t + 1)) t ⟨zero_le, le_self_add⟩).continuousAt
      (mem_of_superset (Iic_mem_nhds (lt_add_one t)) fun _ hs ↦ ⟨zero_le, hs⟩)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ} (hBmeas : ∀ t, Measurable (B t))
  {b : ℝ≥0 → Ω → ℝ}
  (hb_adap : ∀ t, StronglyMeasurable[(natFiltration hBmeas t : MeasurableSpace Ω)] (b t))
  (hb_cont : ∀ ω, Continuous fun s ↦ b s ω) {Cb : ℝ} (hb_bdd : ∀ s ω, |b s ω| ≤ Cb)

include hb_adap hb_cont hb_bdd in
/-- The drift path is measurable at each date of the Brownian natural filtration. -/
theorem stronglyMeasurable_driftPath (t : ℝ≥0) :
    StronglyMeasurable[(natFiltration hBmeas t : MeasurableSpace Ω)] (driftPath b t) :=
  stronglyAdapted_driftPath hb_adap hb_cont hb_bdd t

include hb_adap hb_cont hb_bdd in
/-- **The drift path is predictable**: adapted, with continuous paths. -/
theorem driftPath_isStronglyPredictable :
    IsStronglyPredictable (natFiltration hBmeas) (driftPath b) :=
  StronglyAdapted.isStronglyPredictable_of_leftContinuous
    (stronglyMeasurable_driftPath hBmeas hb_adap hb_cont hb_bdd)
    fun ω _ ↦ (continuous_driftPath hb_cont hb_bdd ω).continuousWithinAt

omit mΩ in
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

end MathFinLib
