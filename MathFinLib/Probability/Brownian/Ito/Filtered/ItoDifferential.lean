/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla, Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.PredictableItoFormula
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoHorizon
public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoFormulaScalar
public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoGradient
public import MathFinLib.Probability.Martingales.ItoBracket

/-!
# Itô differentials of real processes

`HasItoDifferential hB T X a σ` says `dX = a dt + ∑ⱼ σⱼ dBʲ` on `[0, T]`, for a finite Brownian
family and coefficients that are only predictable and integrable along almost every path: `a` in
`L¹(0, T]` and each `σⱼ` in `L²(0, T]`. The differential is a statement about a process, not a
construction of one, and its coefficients are unique up to a null set of paths and times. The rules
of the calculus are proved for it: functions of time and of finitely many processes, of class
`C^{1,2}` on an open set, products, reciprocals and quotients.

The analysis is in `ito_formula_predictable`, Itô's formula along an Itô process up to a stopping
time. Here it is read as a rule for differentials: the coefficients of `f(X)` have predictable
versions in the right classes again, so the rules can be applied one after the other. The reciprocal
is the rule on the open set `x ≠ 0`.

The rules for `f(X)` ask that the filtration contain the null sets at time zero, because `f(X)` must
have coefficients that are predictable and integrable on every path. Linear combinations and the
uniqueness of the coefficients do not need it. `hasItoDifferential_iff_itoContinuousMod` is about a
filtration without the null sets and the `L²` integral. The Brownian paths are continuous
throughout. Itô's formula is proved once, for a function of time and of the processes
(`HasItoDifferential.comp_time_of_isOpen`); a function of the processes alone is the case without a
derivative in time.

## Main definitions

* `PredictableMemLp ℱ μ T p u`: `u` has a predictable version with every path in `Lᵖ(0, T]`.
* `HasItoDifferential hB T X a σ`: `dX = a dt + ∑ⱼ σⱼ dBʲ` on `[0, T]`.

## Main results

* `HasItoDifferential.exists_isItoProcessUntil`: versions that `ito_formula_predictable` accepts.
* `HasItoDifferential.comp_time_of_isOpen`: Itô's formula for a function of time and of finitely
  many processes, of class `C^{1,2}` on an open set that the path does not leave.
* `HasItoDifferential.comp_of_isOpen`, `HasItoDifferential.comp`: the same for a function of the
  processes alone, of class `C²` on an open set, and on the whole space.
* `HasItoDifferential.comp_time₂`: the formula for a function of time and two processes.
* `HasItoDifferential.linearCombination`, `HasItoDifferential.sum`: linear combinations and sums.
* `HasItoDifferential.mul_sub_min`: the gain of a position that is opened at a date.
* `HasItoDifferential.mul`, `HasItoDifferential.inv`, `HasItoDifferential.div`: product,
  reciprocal and quotient.
* `HasItoDifferential.integral_eq_of_abs_le`: with bounded coefficients,
  `E X_τ = E X_0 + ∫₀^τ E a_s ds`.
* `HasItoDifferential.integral_comp_eq`: the integrated drift identity for `E f(X_τ)` with `f` of
  class `C²`.
* `HasItoDifferential.drift_add_brownian`, `HasItoDifferential.single_brownian`: Brownian motion
  with drift, and one Brownian motion.
* `HasItoDifferential.exp_driftPath`: the exponential of a time integral, a bank account.
* `HasItoDifferential.unique`: uniqueness of the coefficients.
* `HasItoDifferential.ae_forall_eq`: the equation, with any versions of the coefficients.
* `HasItoDifferential.of_forall_lt`: from `[0, S]` for all `S < T` to `[0, T]`.
* `hasItoDifferential_iff_itoContinuousMod`: the equation with the `L²` integral;
  `HasItoDifferential.ae_eq_add_itoProcessCLM` is the case without drift, at one date.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Theorem 3.3.6
* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII],
  §4.4 (Itô processes) and §4.6 (several variables, the product rule)
* [Y. F. Saporito, *Stochastic Processes*][Saporito], Chapter 7
* [B. Øksendal, *Stochastic Differential Equations*][Oksendal2003], §7.4
* [D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*][RevuzYor], §IV.3

## Tags

Itô process, Itô formula, product rule, quotient rule, stochastic integral, MSC 60H05
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.AdaptedDrift (driftPath)
open MathFinLib.FilteredIto.CommonPredictable MathFinLib.FilteredIto.CommonStopping
  MathFinLib.FilteredIto.CommonContinuous MathFinLib.FilteredIto.LocalIto
  MathFinLib.FilteredIto.CommonIto MathFinLib.FilteredIto.CommonNoise
open MathFinLib.ItoLocalMartingale (nullsAlg nullAugmentation exists_nullsAlg_of_ae)
open scoped NNReal ENNReal

namespace MathFinLib

/-! ### The time integral of one path -/

section DriftPath

variable {Ω : Type*} {T : ℝ≥0} {u v : ℝ≥0 → Ω → ℝ} {ω : Ω}

/-- Rates that agree at almost every time of `(0, T]` have the same integral up to `T`. -/
theorem driftPath_congr_ae (h : ∀ᵐ s ∂timeMeasureT T, u s ω = v s ω) {t : ℝ≥0}
    (ht : t ≤ T) : driftPath u t ω = driftPath v t ω :=
  integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht) h)

/-- An integrable path whose integral vanishes at every time of the horizon is zero almost
everywhere: the positive and the negative part have the same integral over each `(0, t]`. -/
theorem ae_eq_zero_of_driftPath_eq_zero (hu : Integrable (fun s ↦ u s ω) (timeMeasureT T))
    (h : ∀ t ≤ T, driftPath u t ω = 0) : ∀ᵐ t ∂timeMeasureT T, u t ω = 0 := by
  have hm : AEMeasurable (fun s ↦ u s ω) (timeMeasureT T) := hu.aestronglyMeasurable.aemeasurable
  have hfin {w : ℝ≥0 → ℝ} (hw : Integrable w (timeMeasureT T)) :
      ∫⁻ s, ENNReal.ofReal (w s) ∂timeMeasureT T ≠ ∞ :=
    ((lintegral_mono fun s ↦ Real.ofReal_le_eNorm (w s)).trans_lt hw.2).ne
  have : IsFiniteMeasure ((timeMeasureT T).withDensity fun s ↦ ENNReal.ofReal (u s ω)) :=
    isFiniteMeasure_withDensity (hfin hu)
  have hae := (withDensity_eq_iff hm.ennreal_ofReal hm.neg.ennreal_ofReal (hfin hu)).mp
    (Measure.ext_of_Iic _ _ fun t ↦ by
      have h1 : ∫ s in Iic t, u s ω ∂timeMeasureT T = 0 := by
        rw [timeMeasureT, Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioc_inter_Iic]
        exact h _ (min_le_left _ _)
      rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hu.integrableOn, sub_eq_zero] at h1
      rw [withDensity_apply _ measurableSet_Iic, withDensity_apply _ measurableSet_Iic]
      exact (ENNReal.toReal_eq_toReal_iff'
        ((setLIntegral_le_lintegral _ _).trans_lt (hfin hu).lt_top).ne
        ((setLIntegral_le_lintegral _ _).trans_lt (hfin hu.neg).lt_top).ne).mp h1)
  filter_upwards [hae] with s hs
  change ENNReal.ofReal (u s ω) = ENNReal.ofReal (-u s ω) at hs
  rcases le_total (u s ω) 0 with h0 | h0
  · rw [ENNReal.ofReal_of_nonpos h0] at hs
    exact le_antisymm h0 (neg_nonpos.mp (ENNReal.ofReal_eq_zero.mp hs.symm))
  · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h0)] at hs
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp hs) h0

/-- The time integral of a coefficient that is switched on after the time `a` and multiplied by a
factor that does not depend on time. -/
theorem driftPath_mul_indicator_Ioi (hu : IntegrableOn (fun s ↦ u s ω) (Ioc 0 T) timeMeasure)
    (a : ℝ≥0) (Z : Ω → ℝ) {t : ℝ≥0} (ht : t ≤ T) :
    driftPath (fun s ω ↦ (Ioi a).indicator (fun r ↦ Z ω * u r ω) s) t ω
      = Z ω * (driftPath u t ω - driftPath u (min t a) ω) := by
  have hI : Ioc 0 t ∩ Ioi a = Ioc (min t a) t := by
    ext s
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨(min_le_right _ _).trans_lt h2, h1.2⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
    have h3 := (min_lt_iff.1 h1).resolve_left h2.not_gt
    exact ⟨⟨zero_le.trans_lt h3, h2⟩, h3⟩
  rw [driftPath, driftPath, driftPath, setIntegral_indicator measurableSet_Ioi, hI,
    integral_const_mul, setIntegral_Ioc_sub hu (min_le_left t a) ht]

end DriftPath

/-! ### Coefficients with a predictable version -/

/-- A measurable function of time that is bounded on `[0, T]` by a continuous one is in every
`Lᵖ(0, T]`. -/
theorem memLp_timeMeasureT_of_norm_le {T : ℝ≥0} {p : ℝ≥0∞} {f g : ℝ≥0 → ℝ} (hf : Measurable f)
    (hg : ContinuousOn g (Icc 0 T)) (h : ∀ s ≤ T, ‖f s‖ ≤ g s) : MemLp f p (timeMeasureT T) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine (memLp_top_of_bound hf.aestronglyMeasurable C ?_).mono_exponent le_top
  exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
    ((h s hs.2).trans (le_abs_self _)).trans (hC s (Ioc_subset_Icc_self hs))

/-- `u` has a predictable version all of whose paths are in `Lᵖ(0, T]`. The version agrees with `u`
for almost every path at almost every time, so only the class of `u` matters. -/
def PredictableMemLp {Ω : Type*} [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω)
    (T : ℝ≥0) (p : ℝ≥0∞) (u : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ v : ℝ≥0 → Ω → ℝ, IsStronglyPredictable ℱ v ∧ (∀ ω, MemLp (fun s ↦ v s ω) p (timeMeasureT T)) ∧
    ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, v s ω = u s ω

namespace PredictableMemLp

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} {T : ℝ≥0}
  {p q r : ℝ≥0∞} {u v : ℝ≥0 → Ω → ℝ}

/-- Only the class of the coefficient matters. -/
theorem congr (hu : PredictableMemLp ℱ μ T p u)
    (h : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, u s ω = v s ω) : PredictableMemLp ℱ μ T p v := by
  obtain ⟨w, hw, hwp, he⟩ := hu
  refine ⟨w, hw, hwp, ?_⟩
  filter_upwards [he, h] with ω h1 h2
  filter_upwards [h1, h2] with s h3 h4 using h3.trans h4

/-- A predictable process with almost every path in `Lᵖ(0, T]`, on a filtration with the null
sets. -/
theorem of_ae (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hu : IsStronglyPredictable ℱ u)
    (h : ∀ᵐ ω ∂μ, MemLp (fun s ↦ u s ω) p (timeMeasureT T)) : PredictableMemLp ℱ μ T p u := by
  obtain ⟨G, hG, hGc, hGood⟩ := exists_nullsAlg_of_ae (μ := μ) h
  refine ⟨fun s ↦ G.indicator (u s), hu.indicator_of_bot (h0 _ hG), fun ω ↦ ?_, ?_⟩
  · by_cases hω : ω ∈ G
    · simpa only [indicator_of_mem hω] using hGood ω hω
    · simpa only [indicator_of_notMem hω] using memLp_const (0 : ℝ)
  · have hGae : ∀ᵐ ω ∂μ, ω ∈ G := by rw [ae_iff]; exact hGc
    filter_upwards [hGae] with ω hω
    exact ae_of_all _ fun s ↦ by rw [indicator_of_mem hω]

/-- A predictable process that is bounded on every path by a function that is continuous on
`[0, T]`. The filtration need not contain the null sets. -/
theorem of_norm_le (hu : IsStronglyPredictable ℱ u) {g : Ω → ℝ≥0 → ℝ}
    (hg : ∀ ω, ContinuousOn (g ω) (Icc 0 T)) (h : ∀ ω, ∀ s ≤ T, ‖u s ω‖ ≤ g ω s) :
    PredictableMemLp ℱ μ T p u :=
  ⟨u, hu, fun ω ↦ memLp_timeMeasureT_of_norm_le (FilteredIto.IsStronglyPredictable.measurable_path
    hu ω) (hg ω) (h ω), ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl⟩

/-- A predictable process that is bounded on almost every path by a function that is continuous on
`[0, T]`, on a filtration with the null sets. -/
theorem of_ae_norm_le (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hu : IsStronglyPredictable ℱ u)
    {g : Ω → ℝ≥0 → ℝ} (hg : ∀ᵐ ω ∂μ, ContinuousOn (g ω) (Icc 0 T))
    (h : ∀ᵐ ω ∂μ, ∀ s ≤ T, ‖u s ω‖ ≤ g ω s) : PredictableMemLp ℱ μ T p u :=
  of_ae h0 hu <| by
    filter_upwards [hg, h] with ω h1 h2
    exact memLp_timeMeasureT_of_norm_le (FilteredIto.IsStronglyPredictable.measurable_path hu ω)
      h1 h2

/-- A predictable process with every path continuous on `[0, T]`. -/
theorem of_continuousOn (hu : IsStronglyPredictable ℱ u)
    (hc : ∀ ω, ContinuousOn (fun s ↦ u s ω) (Icc 0 T)) : PredictableMemLp ℱ μ T p u :=
  of_norm_le hu (fun ω ↦ (hc ω).norm) fun _ _ _ ↦ le_rfl

/-- On a bounded time interval a smaller exponent asks for less. -/
theorem mono_exponent (hu : PredictableMemLp ℱ μ T q u) (hpq : p ≤ q) :
    PredictableMemLp ℱ μ T p u := by
  obtain ⟨w, hw, hwq, he⟩ := hu
  exact ⟨w, hw, fun ω ↦ (hwq ω).mono_exponent hpq, he⟩

open scoped Classical in
/-- A function of time and of processes with continuous adapted versions, continuous on a set of
times and states that the path does not leave during `[0, T]`, on a filtration with the null
sets. -/
theorem of_continuousOn_comp (h0 : nullsAlg mΩ μ ≤ ℱ 0) {ι : Type*} [Finite ι]
    {X : ι → ℝ≥0 → Ω → ℝ} (hX : ∀ i, ∃ Z : ℝ≥0 → Ω → ℝ, StronglyAdapted ℱ Z ∧
      (∀ ω, Continuous fun t ↦ Z t ω) ∧ ∀ᵐ ω ∂μ, ∀ t ≤ T, Z t ω = X i t ω)
    {g : ℝ × (ι → ℝ) → ℝ} {U : Set (ℝ × (ι → ℝ))} (hU : MeasurableSet U) (hg : ContinuousOn g U)
    (hXU : ∀ᵐ ω ∂μ, ∀ t ≤ T, ((t : ℝ), fun i ↦ X i t ω) ∈ U) :
    PredictableMemLp ℱ μ T ∞ fun s ω ↦ g ((s : ℝ), fun i ↦ X i s ω) := by
  have := Fintype.ofFinite ι
  choose Z hZa hZc hZ using hX
  have hZp (i : ι) := StronglyAdapted.isStronglyPredictable_of_leftContinuous (hZa i)
    fun ω _ ↦ (hZc i ω).continuousWithinAt
  have hTp : IsStronglyPredictable ℱ fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ) :=
    StronglyAdapted.isStronglyPredictable_of_leftContinuous (fun _ ↦ stronglyMeasurable_const)
      fun _ _ ↦ NNReal.continuous_coe.continuousWithinAt
  -- outside the set the function is replaced by zero, which makes it measurable
  let G : ℝ × (ι → ℝ) → ℝ := U.piecewise g fun _ ↦ 0
  have hG : Measurable G := hg.measurable_piecewise continuousOn_const hU
  have hGp : IsStronglyPredictable ℱ fun s ω ↦ G ((s : ℝ), fun i ↦ Z i s ω) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (hG.comp (hTp.measurable.prodMk
      (Measurable.of_eval fun i ↦ (hZp i).measurable))).stronglyMeasurable
  refine (of_ae h0 hGp ?_).congr ?_
  · filter_upwards [ae_all_iff.mpr hZ, hXU] with ω h1 h2
    have hmem (s : ℝ≥0) (hs : s ∈ Icc 0 T) : ((s : ℝ), fun i ↦ Z i s ω) ∈ U := by
      simpa only [fun i ↦ h1 i s hs.2] using h2 s hs.2
    have hc : ContinuousOn (fun s : ℝ≥0 ↦ G ((s : ℝ), fun i ↦ Z i s ω)) (Icc 0 T) :=
      (hg.comp (NNReal.continuous_coe.prodMk (continuous_pi fun i ↦ hZc i ω)).continuousOn
        fun s hs ↦ hmem s hs).congr fun s hs ↦ piecewise_eq_of_mem _ _ _ (hmem s hs)
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    exact memLp_top_of_bound
      ((hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) C
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hC s (Ioc_subset_Icc_self hs))
  · filter_upwards [ae_all_iff.mpr hZ, hXU] with ω h1 h2
    refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_
    simp only [fun i ↦ h1 i s hs.2]
    exact piecewise_eq_of_mem _ _ _ (h2 s hs.2)

/-- A constant coefficient. -/
theorem const (c : ℝ) : PredictableMemLp ℱ μ T p fun _ _ ↦ c :=
  ⟨fun _ _ ↦ c, IsStronglyPredictable.const, fun _ ↦ memLp_const c, by simp⟩

/-- The product of two coefficients, by Hölder's inequality. -/
theorem mul [p.HolderTriple q r] (hu : PredictableMemLp ℱ μ T p u)
    (hv : PredictableMemLp ℱ μ T q v) : PredictableMemLp ℱ μ T r fun s ω ↦ u s ω * v s ω := by
  obtain ⟨u', hu1, hu2, hu3⟩ := hu
  obtain ⟨v', hv1, hv2, hv3⟩ := hv
  refine ⟨fun s ω ↦ u' s ω * v' s ω, hu1.fun_mul hv1, fun ω ↦ (hu2 ω).fun_mul (hv2 ω), ?_⟩
  filter_upwards [hu3, hv3] with ω h1 h2
  filter_upwards [h1, h2] with s h3 h4 using by rw [h3, h4]

/-- A finite sum of coefficients. -/
theorem sum {K : Type*} (s : Finset K) {u : K → ℝ≥0 → Ω → ℝ}
    (hu : ∀ k, PredictableMemLp ℱ μ T p (u k)) :
    PredictableMemLp ℱ μ T p fun t ω ↦ ∑ k ∈ s, u k t ω := by
  choose w hw hwp he using hu
  refine ⟨fun t ω ↦ ∑ k ∈ s, w k t ω, Finset.stronglyMeasurable_fun_sum _ fun k _ ↦ hw k,
    fun ω ↦ memLp_finsetSum _ fun k _ ↦ hwp k ω, ?_⟩
  filter_upwards [(Finset.eventually_all s).mpr fun k _ ↦ he k] with ω h
  filter_upwards [(Finset.eventually_all s).mpr h] with t ht
  exact Finset.sum_congr rfl ht

/-- The sum of two coefficients. -/
theorem add (hu : PredictableMemLp ℱ μ T p u) (hv : PredictableMemLp ℱ μ T p v) :
    PredictableMemLp ℱ μ T p fun s ω ↦ u s ω + v s ω := by
  obtain ⟨u', hu1, hu2, hu3⟩ := hu
  obtain ⟨v', hv1, hv2, hv3⟩ := hv
  refine ⟨fun s ω ↦ u' s ω + v' s ω, hu1.fun_add hv1, fun ω ↦ (hu2 ω).add (hv2 ω), ?_⟩
  filter_upwards [hu3, hv3] with ω h1 h2
  filter_upwards [h1, h2] with s h3 h4 using by rw [h3, h4]

/-- A constant multiple of a coefficient. -/
theorem const_mul (c : ℝ) (hu : PredictableMemLp ℱ μ T p u) :
    PredictableMemLp ℱ μ T p fun s ω ↦ c * u s ω :=
  (const (p := ∞) c).mul hu

end PredictableMemLp

/-! ### Processes with an Itô differential -/

section Differential

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

/-- **`dX = a dt + ∑ⱼ σⱼ dBʲ` on `[0, T]`.** Almost surely, at all times `t ≤ T` at once,
`X_t = x + ∫₀ᵗ a ds + ∑ⱼ ∫₀ᵗ σⱼ dBʲ`, where `x` is known at time zero and the integrals are taken
with predictable versions of the coefficients: the version of `a` is integrable in time on every
path, and the versions of the `σⱼ` are square integrable in time on every path. Coefficients that
agree for almost every path at almost every time give the same statement (`congr`). No moment is
assumed. -/
def HasItoDifferential (hB : IsBrownianFamily B ℱ μ) (T : ℝ≥0) (X a : ℝ≥0 → Ω → ℝ)
    (σ : J → ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ (x : Ω → ℝ) (a' : ℝ≥0 → Ω → ℝ) (σ' : J → ℝ≥0 → Ω → ℝ)
    (hσ' : ∀ j, PathwiseSquareIntegrable ℱ T (σ' j)),
    Measurable[ℱ 0] x ∧ IsStronglyPredictable ℱ a' ∧
    (∀ ω, Integrable (fun s ↦ a' s ω) (timeMeasureT T)) ∧
    (∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, a' s ω = a s ω) ∧
    (∀ j, ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, σ' j s ω = σ j s ω) ∧
    ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = x ω + driftPath a' t ω
      + ∑ j, localItoMod (hB.filtered j) (hσ' j) t ω

namespace HasItoDifferential

variable {hB : IsBrownianFamily B ℱ μ} {X Y a b : ℝ≥0 → Ω → ℝ} {σ τ : J → ℝ≥0 → Ω → ℝ}

/-- The drift coefficient has a predictable version that is integrable in time. -/
theorem drift (h : HasItoDifferential hB T X a σ) : PredictableMemLp ℱ μ T 1 a := by
  obtain ⟨-, a', -, -, -, ha', hai, hae, -⟩ := h
  exact ⟨a', ha', fun ω ↦ memLp_one_iff_integrable.mpr (hai ω), hae⟩

/-- The noise coefficients have predictable versions that are square integrable in time. -/
theorem noise (h : HasItoDifferential hB T X a σ) (j : J) : PredictableMemLp ℱ μ T 2 (σ j) := by
  obtain ⟨-, -, σ', hσ', -, -, -, -, hσe, -⟩ := h
  exact ⟨σ' j, (hσ' j).predictable, fun ω ↦ (hσ' j).memLp ω, hσe j⟩

omit [IsProbabilityMeasure μ] in
/-- A coefficient in `L²(0, T]` has a version that the local Itô integral accepts. -/
theorem _root_.MathFinLib.PredictableMemLp.exists_pathwiseSquareIntegrable {u : ℝ≥0 → Ω → ℝ}
    (hu : PredictableMemLp ℱ μ T 2 u) : ∃ v, PathwiseSquareIntegrable ℱ T v ∧
      ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, v s ω = u s ω := by
  obtain ⟨v, hv, hvp, he⟩ := hu
  exact ⟨v, ⟨hv, fun ω ↦ (hvp ω).integrable_sq⟩, he⟩

/-- The differential from an equation in which the drift integrand need not be the predictable
version. -/
theorem of_eq {x : Ω → ℝ} (hx : Measurable[ℱ 0] x) (ha : PredictableMemLp ℱ μ T 1 a)
    {σ' : J → ℝ≥0 → Ω → ℝ} (hσ' : ∀ j, PathwiseSquareIntegrable ℱ T (σ' j))
    (hσ : ∀ j, ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, σ' j s ω = σ j s ω)
    (hX : ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = x ω + driftPath a t ω
      + ∑ j, localItoMod (hB.filtered j) (hσ' j) t ω) : HasItoDifferential hB T X a σ := by
  obtain ⟨a', ha', hai, hae⟩ := ha
  refine ⟨x, a', σ', hσ', hx, ha', fun ω ↦ memLp_one_iff_integrable.mp (hai ω), hae, hσ, ?_⟩
  filter_upwards [hX, hae] with ω h1 h2 t ht
  rw [h1 t ht, driftPath_congr_ae h2 ht]

/-- The differential depends only on the paths of the process on `[0, T]` and on the classes of
the coefficients. -/
theorem congr (h : HasItoDifferential hB T X a σ) (hX : ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = Y t ω)
    (ha : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, a s ω = b s ω)
    (hσ : ∀ j, ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, σ j s ω = τ j s ω) :
    HasItoDifferential hB T Y b τ := by
  obtain ⟨x, a', σ', hσ', hx, ha', hai, hae, hσe, he⟩ := h
  refine ⟨x, a', σ', hσ', hx, ha', hai, ?_, fun j ↦ ?_, ?_⟩
  · filter_upwards [hae, ha] with ω h1 h2
    filter_upwards [h1, h2] with s h3 h4 using h3.trans h4
  · filter_upwards [hσe j, hσ j] with ω h1 h2
    filter_upwards [h1, h2] with s h3 h4 using h3.trans h4
  · filter_upwards [he, hX] with ω h1 h2 t ht
    rw [← h2 t ht, h1 t ht]

/-- A process without noise: `X_t = x + ∫₀ᵗ a ds` has the differential `dX = a dt`. -/
theorem of_driftPath (hB : IsBrownianFamily B ℱ μ) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    {x : Ω → ℝ} (hx : Measurable[ℱ 0] x) (ha : PredictableMemLp ℱ μ T 1 a)
    (hX : ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = x ω + driftPath a t ω) :
    HasItoDifferential hB T X a fun _ _ _ ↦ 0 := by
  have hz : PathwiseSquareIntegrable ℱ T fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ) :=
    ⟨IsStronglyPredictable.const, fun _ ↦ by simp⟩
  refine of_eq hx ha (fun _ ↦ hz) (fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl) ?_
  filter_upwards [hX, ae_all_iff.mpr fun j ↦
    FilteredIto.CommonIto.localItoMod_eq_zero (hB.filtered j) (hBc j) hz] with ω h1 h2 t ht
  rw [h1 t ht, Finset.sum_eq_zero fun j _ ↦ h2 j t ht, add_zero]

/-- A process that does not move. -/
theorem const (hB : IsBrownianFamily B ℱ μ) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (T : ℝ≥0)
    (c : ℝ) : HasItoDifferential hB T (fun _ _ ↦ c) (fun _ _ ↦ 0) fun _ _ _ ↦ 0 :=
  of_driftPath hB hBc (x := fun _ ↦ c) measurable_const (PredictableMemLp.const 0)
    (ae_of_all _ fun _ _ _ ↦ by simp [driftPath])

/-- The bank account `e^{rt}` at a constant rate: `dN = r N dt`. -/
theorem exp_mul (hB : IsBrownianFamily B ℱ μ) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (T : ℝ≥0)
    (r : ℝ) : HasItoDifferential hB T (fun t _ ↦ Real.exp (r * t))
      (fun s _ ↦ r * Real.exp (r * s)) fun _ _ _ ↦ 0 :=
  have hc : Continuous fun s : ℝ≥0 ↦ r * Real.exp (r * s) := by fun_prop
  of_driftPath hB hBc (x := fun _ ↦ 1) measurable_const
    (.of_continuousOn (StronglyAdapted.isStronglyPredictable_of_leftContinuous
      (fun _ ↦ stronglyMeasurable_const) fun _ _ ↦ hc.continuousWithinAt) fun _ ↦ hc.continuousOn)
    (ae_of_all _ fun _ t _ ↦ ItoIntegralL2.exp_mul_eq_one_add_setIntegral_Ioc r t)

/-- **Brownian motion with drift**: `d(m t + ∑ⱼ cⱼ Bʲ_t) = m dt + ∑ⱼ cⱼ dBʲ`. -/
theorem drift_add_brownian (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (T : ℝ≥0) (m : ℝ) (c : J → ℝ) :
    HasItoDifferential hB T (fun t ω ↦ m * t + ∑ j, c j * B j t ω) (fun _ _ ↦ m)
      fun j _ _ ↦ c j := by
  have h1 : PathwiseSquareIntegrable ℱ T fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : ℝ) :=
    .ofContinuous (fun _ ↦ stronglyMeasurable_const) fun _ ↦ continuous_const
  have hc (j : J) : PathwiseSquareIntegrable ℱ T fun (_ : ℝ≥0) (_ : Ω) ↦ c j * (1 : ℝ) :=
    .ofContinuous (fun _ ↦ stronglyMeasurable_const) fun _ ↦ continuous_const
  have hB0 (j : J) : Measurable[ℱ 0] (B j 0) := ((hB.filtered j).stronglyAdapted 0).measurable
  refine of_eq (x := fun ω ↦ ∑ j, c j * B j 0 ω) ?_ (.const m) hc
    (fun j ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ mul_one _) ?_
  · let : MeasurableSpace Ω := ℱ 0
    exact Finset.measurable_fun_sum _ fun j _ ↦ (hB0 j).const_mul (c j)
  · filter_upwards [ae_all_iff.2 fun j ↦ localItoMod_const_mul (hB.filtered j) (hBc j) (c j) h1
      (hc j), ae_all_iff.2 fun j ↦ localItoMod_one (hB.filtered j) (hBc j) h1] with ω h2 h3 t ht
    have h4 (j : J) : localItoMod (hB.filtered j) (hc j) t ω = c j * B j t ω - c j * B j 0 ω := by
      rw [h2 j t ht, h3 j t ht, mul_sub]
    rw [AdaptedDrift.driftPath_const, Finset.sum_congr rfl fun j _ ↦ h4 j, Finset.sum_sub_distrib]
    ring

/-- **One Brownian motion is an Itô process** with no drift and the volatility `1`. -/
theorem single_brownian [Unique J] (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (T : ℝ≥0) :
    HasItoDifferential hB T (B default) (fun _ _ ↦ 0) fun _ _ _ ↦ 1 :=
  (drift_add_brownian hB hBc T 0 fun _ ↦ 1).congr
    (ae_of_all _ fun _ _ _ ↦ by simp only [Fintype.sum_unique, zero_mul, zero_add, one_mul])
    (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl)
    fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl

/-- A process with an Itô differential has an adapted version with every path continuous. -/
theorem exists_version (h : HasItoDifferential hB T X a σ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0) :
    ∃ Z : ℝ≥0 → Ω → ℝ, StronglyAdapted ℱ Z ∧ (∀ ω, Continuous fun t ↦ Z t ω) ∧
      ∀ᵐ ω ∂μ, ∀ t ≤ T, Z t ω = X t ω := by
  obtain ⟨x, a', σ', hσ', hx, ha', hai, -, -, he⟩ := h
  obtain ⟨Z, hZ, hZc, hZe⟩ := exists_continuous_version (T := T) (μ := μ) h0
    (X := fun t ω ↦ x ω + driftPath a' t ω + ∑ j, localItoMod (hB.filtered j) (hσ' j) t ω)
    (fun t ↦ ((hx.stronglyMeasurable.mono (ℱ.mono zero_le)).add
      (AdaptedDrift.stronglyAdapted_driftPath_of_isStronglyProgressive
        ha'.isStronglyProgressive t)).add
        (Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
          (localItoMod_isStronglyPredictable (hB.filtered j) (hBc j) (hσ' j)).stronglyAdapted t))
    (by
      filter_upwards [ae_all_iff.mpr fun j ↦
        localItoMod_continuousOn (hB.filtered j) (hBc j) (hσ' j)] with ω hω
      exact (continuousOn_const.add (AdaptedDrift.continuousOn_setIntegral_Ioc (hai ω))).add
        (continuousOn_finsetSum _ fun j _ ↦ hω j))
  refine ⟨Z, hZ, hZc, ?_⟩
  filter_upwards [hZe, he] with ω h1 h2 t ht
  rw [h1 t ht, h2 t ht]

/-- Almost every path of a process with an Itô differential is continuous on `[0, T]`. -/
theorem ae_continuousOn (h : HasItoDifferential hB T X a σ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) :
    ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ X t ω) (Icc 0 T) := by
  obtain ⟨x, a', σ', hσ', hx, ha', hai, -, -, he⟩ := h
  filter_upwards [he, ae_all_iff.mpr fun j ↦
    localItoMod_continuousOn (hB.filtered j) (hBc j) (hσ' j)] with ω h1 h2
  exact ((continuousOn_const.add (AdaptedDrift.continuousOn_setIntegral_Ioc (hai ω))).add
    (continuousOn_finsetSum _ fun j _ ↦ h2 j)).congr fun t ht ↦ h1 t ht.2

/-- A differential on `[0, T]` is one on each shorter interval. -/
theorem mono_horizon {S : ℝ≥0} (h : HasItoDifferential hB T X a σ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hS : S ≤ T) : HasItoDifferential hB S X a σ := by
  obtain ⟨x, a', σ', hσ', hx, ha', hai, hae, hσe, he⟩ := h
  have hle : timeMeasureT S ≤ timeMeasureT T :=
    Measure.restrict_mono_set _ (Ioc_subset_Ioc_right hS)
  refine ⟨x, a', σ', fun j ↦ (hσ' j).mono_horizon hS, hx, ha', fun ω ↦ (hai ω).mono_measure hle,
    hae.mono fun _ h ↦ ae_mono hle h, fun j ↦ (hσe j).mono fun _ h ↦ ae_mono hle h, ?_⟩
  filter_upwards [he, ae_all_iff.mpr fun j ↦ localItoMod_eq_of_le_horizon (hB.filtered j) (hBc j)
    ((hσ' j).mono_horizon hS) (hσ' j) hS] with ω h1 h2 t ht
  rw [h1 t (ht.trans hS), Finset.sum_congr rfl fun j _ ↦ (h2 j t ht).symm]

/-- A differential on a filtration is one on the filtration with the null sets added. -/
theorem nullAugmentation (h : HasItoDifferential hB T X a σ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) :
    HasItoDifferential hB.nullAugmentation T X a σ := by
  obtain ⟨x, a', σ', hσ', hx, ha', hai, hae, hσe, he⟩ := h
  have hle (t : ℝ≥0) : ℱ t ≤ ItoLocalMartingale.nullAugmentation ℱ μ t := le_sup_left
  refine ⟨x, a', σ', fun j ↦ (hσ' j).mono_filtration hle, hx.mono (hle 0) le_rfl,
    FilteredIto.CommonLift.predictable_mono hle ha', hai, hae, hσe, ?_⟩
  filter_upwards [he, ae_all_iff.mpr fun j ↦ localItoMod_eq_of_le_filtration hle (hB.filtered j)
    (hB.nullAugmentation.filtered j) (hBc j) (hσ' j) ((hσ' j).mono_filtration hle)]
    with ω h1 h2 t ht
  rw [h1 t ht, Finset.sum_congr rfl fun j _ ↦ (h2 j t ht).symm]

/-- **Linearity**: `d(c X + d Y) = c dX + d dY`. -/
theorem linearCombination (hX : HasItoDifferential hB T X a σ) (hY : HasItoDifferential hB T Y b τ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (c d : ℝ) :
    HasItoDifferential hB T (fun t ω ↦ c * X t ω + d * Y t ω) (fun s ω ↦ c * a s ω + d * b s ω)
      fun j s ω ↦ c * σ j s ω + d * τ j s ω := by
  obtain ⟨x, a', σ', hσ', hx, ha', hai, hae, hσe, he⟩ := hX
  obtain ⟨y, b', τ', hτ', hy, hb', hbi, hbe, hτe, he'⟩ := hY
  have hδ (j : J) : PathwiseSquareIntegrable ℱ T fun s ω ↦ c * σ' j s ω + d * τ' j s ω :=
    ⟨((hσ' j).const_mul c).predictable.fun_add ((hτ' j).const_mul d).predictable,
      fun ω ↦ ((((hσ' j).memLp ω).const_mul c).add (((hτ' j).memLp ω).const_mul d)).integrable_sq⟩
  refine ⟨fun ω ↦ c * x ω + d * y ω, fun s ω ↦ c * a' s ω + d * b' s ω, _, hδ,
    (hx.const_mul c).add (hy.const_mul d),
    (StronglyMeasurable.const_mul ha' c).add (StronglyMeasurable.const_mul hb' d),
    fun ω ↦ ((hai ω).const_mul c).add ((hbi ω).const_mul d), ?_, fun j ↦ ?_, ?_⟩
  · filter_upwards [hae, hbe] with ω h1 h2
    filter_upwards [h1, h2] with s h3 h4 using by rw [h3, h4]
  · filter_upwards [hσe j, hτe j] with ω h1 h2
    filter_upwards [h1, h2] with s h3 h4 using by rw [h3, h4]
  · filter_upwards [he, he', ae_all_iff.mpr fun j ↦ localItoMod_linearCombination (hB.filtered j)
      (hBc j) (hσ' j) (hτ' j) (hδ j) c d (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ rfl)]
      with ω h1 h2 h3 t ht
    have hs : Ioc (0 : ℝ≥0) t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht
    have hd : driftPath (fun s ω ↦ c * a' s ω + d * b' s ω) t ω
        = c * driftPath a' t ω + d * driftPath b' t ω :=
      (integral_add ((IntegrableOn.mono_set (hai ω) hs).const_mul c)
        ((IntegrableOn.mono_set (hbi ω) hs).const_mul d)).trans
        (congrArg₂ (· + ·) (integral_const_mul _ _) (integral_const_mul _ _))
    rw [h1 t ht, h2 t ht, hd, Finset.sum_congr rfl fun j _ ↦ h3 j t ht, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    ring

/-- The sum of two processes. -/
theorem add (hX : HasItoDifferential hB T X a σ) (hY : HasItoDifferential hB T Y b τ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) :
    HasItoDifferential hB T (fun t ω ↦ X t ω + Y t ω) (fun s ω ↦ a s ω + b s ω)
      fun j s ω ↦ σ j s ω + τ j s ω := by
  simpa only [one_mul] using hX.linearCombination hY hBc 1 1

/-- The difference of two processes. -/
theorem sub (hX : HasItoDifferential hB T X a σ) (hY : HasItoDifferential hB T Y b τ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) :
    HasItoDifferential hB T (fun t ω ↦ X t ω - Y t ω) (fun s ω ↦ a s ω - b s ω)
      fun j s ω ↦ σ j s ω - τ j s ω := by
  simpa only [one_mul, neg_mul, ← sub_eq_add_neg] using hX.linearCombination hY hBc 1 (-1)

/-- A multiple of a process. -/
theorem const_mul (hX : HasItoDifferential hB T X a σ) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (c : ℝ) : HasItoDifferential hB T (fun t ω ↦ c * X t ω) (fun s ω ↦ c * a s ω)
      fun j s ω ↦ c * σ j s ω := by
  simpa only [zero_mul, add_zero] using hX.linearCombination hX hBc c 0

/-- A finite sum of processes. -/
theorem sum (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {K : Type*} (S : Finset K)
    {X a : K → ℝ≥0 → Ω → ℝ} {σ : K → J → ℝ≥0 → Ω → ℝ}
    (hX : ∀ k ∈ S, HasItoDifferential hB T (X k) (a k) (σ k)) :
    HasItoDifferential hB T (fun t ω ↦ ∑ k ∈ S, X k t ω) (fun s ω ↦ ∑ k ∈ S, a k s ω)
      fun j s ω ↦ ∑ k ∈ S, σ k j s ω := by
  induction S using Finset.cons_induction with
  | empty => simpa only [Finset.sum_empty] using const hB hBc T 0
  | cons k S hk ih =>
    simp only [Finset.sum_cons]
    exact (hX k (Finset.mem_cons_self k S)).add
      (ih fun i hi ↦ hX i (Finset.mem_cons_of_mem hi)) hBc

/-- One process and a family of processes, as one family. -/
theorem optionElim {K : Type*} {X a : ℝ≥0 → Ω → ℝ} {σ : J → ℝ≥0 → Ω → ℝ} {Y b : K → ℝ≥0 → Ω → ℝ}
    {τ : K → J → ℝ≥0 → Ω → ℝ} (hX : HasItoDifferential hB T X a σ)
    (hY : ∀ k, HasItoDifferential hB T (Y k) (b k) (τ k)) (k : Option K) :
    HasItoDifferential hB T (k.elim X Y : ℝ≥0 → Ω → ℝ) (k.elim a b) (k.elim σ τ) := by
  cases k with
  | none => exact hX
  | some k => exact hY k

/-- **The gain of a position that is opened at a date.** Let `Z` be known at time `a`. The gain
`Z (X_t - X_{t ∧ a})` of `Z` units held from `a` on has the differential `Z 1_{t > a} dX`. The
number of units need not be bounded. -/
theorem mul_sub_min (hX : HasItoDifferential hB T X a σ) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    {r : ℝ≥0} {Z : Ω → ℝ} (hZ : Measurable[ℱ r] Z) :
    HasItoDifferential hB T (fun t ω ↦ Z ω * (X t ω - X (min t r) ω))
      (fun s ω ↦ (Ioi r).indicator (fun u ↦ Z ω * a u ω) s)
      fun j s ω ↦ (Ioi r).indicator (fun u ↦ Z ω * σ j u ω) s := by
  obtain ⟨x, a', σ', hσ', -, ha', hai, hae, hσe, he⟩ := hX
  refine ⟨fun _ ↦ 0, fun s ω ↦ (Ioi r).indicator (fun u ↦ Z ω * a' u ω) s, _,
    fun j ↦ (hσ' j).mul_indicator_Ioi hZ, measurable_const,
    isStronglyPredictable_mul_indicator_Ioi ha' hZ,
    fun ω ↦ Integrable.indicator ((hai ω).const_mul (Z ω)) measurableSet_Ioi, ?_, fun j ↦ ?_, ?_⟩
  · filter_upwards [hae] with ω h1
    filter_upwards [h1] with s h2 using by simp only [indicator_apply, h2]
  · filter_upwards [hσe j] with ω h1
    filter_upwards [h1] with s h2 using by simp only [indicator_apply, h2]
  · filter_upwards [he, ae_all_iff.mpr fun j ↦ localItoMod_mul_indicator_Ioi (hB.filtered j)
      (hBc j) (hσ' j) hZ ((hσ' j).mul_indicator_Ioi hZ)] with ω h1 h2 t ht
    rw [h1 t ht, h1 _ ((min_le_left _ _).trans ht), driftPath_mul_indicator_Ioi (hai ω) r Z ht,
      Finset.sum_congr rfl fun j _ ↦ h2 j t ht, ← Finset.mul_sum, Finset.sum_sub_distrib]
    ring

/-! ### The chain rule -/

section ChainRule

variable {ι : Type*} {X a : ι → ℝ≥0 → Ω → ℝ} {σ : ι → J → ℝ≥0 → Ω → ℝ}

/-- **Itô differentials and Itô processes.** Finitely many processes with Itô differentials have
versions that are an Itô process up to `T`: continuous adapted paths, and predictable coefficients
in the right classes on every path. -/
theorem exists_isItoProcessUntil [Finite ι] (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hX : ∀ i, HasItoDifferential hB T (X i) (a i) (σ i)) :
    ∃ (Z : ι → ℝ≥0 → Ω → ℝ) (y : ι → Ω → ℝ) (a' : ι → ℝ≥0 → Ω → ℝ) (σ' : ι → J → ℝ≥0 → Ω → ℝ),
      IsItoProcessUntil hB T (fun _ ↦ T) y a' σ' Z ∧ (∀ i, Measurable[ℱ 0] (y i)) ∧
      (∀ᵐ ω ∂μ, ∀ i, y i ω = X i 0 ω) ∧ (∀ᵐ ω ∂μ, ∀ i, ∀ t ≤ T, Z i t ω = X i t ω) ∧
      ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, (∀ i, a' i s ω = a i s ω) ∧ ∀ i j, σ' i j s ω = σ i j s ω := by
  choose Z hZ hZc hZX using fun i ↦ (hX i).exists_version hBc h0
  choose y a' σ' hσ' hy ha' hai hae hσe he using hX
  refine ⟨Z, y, a', σ', ⟨hZ, hZc, ha', ae_of_all _ fun ω i ↦ hai i ω, hσ', ?_⟩, hy, ?_,
    ae_all_iff.mpr hZX, ?_⟩
  · filter_upwards [ae_all_iff.mpr hZX, ae_all_iff.mpr he] with ω h1 h2 t ht i
    exact (h1 i t ht).trans (h2 i t ht)
  · filter_upwards [ae_all_iff.mpr he, ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
      localItoMod_zero_ae (hB.filtered j) (hBc j) (hσ' i j)] with ω h1 h2 i
    rw [h1 i 0 zero_le]
    simp [driftPath, h2]
  · filter_upwards [ae_all_iff.mpr hae, ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (hσe i)] with ω h1 h2
    filter_upwards [ae_all_iff.mpr h1, ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (h2 i)] with s h3 h4
    exact ⟨h3, h4⟩

variable [Fintype ι] [DecidableEq ι]

section TimeSpace

variable {f f_t : ℝ × (ι → ℝ) → ℝ} {f_x : ι → ℝ × (ι → ℝ) → ℝ} {f_xx : ι → ι → ℝ × (ι → ℝ) → ℝ}
  {U : Set (ℝ × (ι → ℝ))}

/-- The coefficients of the chain rule have predictable versions in the right classes. -/
private lemma chain_coefficients (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hX : ∀ i, HasItoDifferential hB T (X i) (a i) (σ i))
    (hU : IsOpen U) (hf : HasC12On f f_t f_x f_xx U)
    (hXU : ∀ᵐ ω ∂μ, ∀ t ≤ T, ((t : ℝ), fun i ↦ X i t ω) ∈ U) :
    PredictableMemLp ℱ μ T 1 (fun s ω ↦ itoDriftND f_t f_x f_xx ((s : ℝ), fun i ↦ X i s ω)
      (fun i ↦ a i s ω) fun i j ↦ σ i j s ω) ∧
    ∀ i j, PredictableMemLp ℱ μ T 2 fun s ω ↦ f_x i ((s : ℝ), fun k ↦ X k s ω) * σ i j s ω := by
  have hc {g : ℝ × (ι → ℝ) → ℝ} (hg : ContinuousOn g U) :=
    PredictableMemLp.of_continuousOn_comp h0 (fun i ↦ (hX i).exists_version hBc h0)
      hU.measurableSet hg hXU
  exact ⟨(((hc hf.continuousOn_time).mono_exponent le_top).add
    (PredictableMemLp.sum _ fun i ↦ (hc (hf.continuousOn_space i)).mul (hX i).drift)).add
      (PredictableMemLp.const_mul _ (PredictableMemLp.sum _ fun i ↦ PredictableMemLp.sum _ fun k ↦
        (hc (hf.continuousOn_space_space i k)).mul (PredictableMemLp.sum _ fun j ↦
          PredictableMemLp.mul (r := 1) ((hX i).noise j) ((hX k).noise j)))),
    fun i j ↦ (hc (hf.continuousOn_space i)).mul ((hX i).noise j)⟩

/-- **Itô's formula on an open set of times and states.** Let `dXⁱ = aⁱ dt + ∑ⱼ σⁱʲ dBʲ` on
`[0, T]` for finitely many `i`, with coefficients that are only predictable, `∫₀ᵀ |aⁱ| dt < ∞` and
`∫₀ᵀ (σⁱʲ)² dt < ∞` almost surely. Let `f` be of class `C^{1,2}` on an open set that `(t, X_t)`
almost surely does not leave during `[0, T]`. Then
`df(t, X) = (∂ₜf + ∑ᵢ ∂ᵢf aⁱ + ½ ∑ᵢₖ ∂ᵢₖf ∑ⱼ σⁱʲ σᵏʲ) dt + ∑ⱼ (∑ᵢ ∂ᵢf σⁱʲ) dBʲ`,
the derivatives being taken at `(t, X_t)`. The filtration has the null sets at time zero, and the
Brownian paths are continuous. -/
theorem comp_time_of_isOpen (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hX : ∀ i, HasItoDifferential hB T (X i) (a i) (σ i)) (hU : IsOpen U)
    (hf : HasC12On f f_t f_x f_xx U)
    (hXU : ∀ᵐ ω ∂μ, ∀ t ≤ T, ((t : ℝ), fun i ↦ X i t ω) ∈ U) :
    HasItoDifferential hB T (fun t ω ↦ f ((t : ℝ), fun i ↦ X i t ω))
      (fun s ω ↦ itoDriftND f_t f_x f_xx ((s : ℝ), fun i ↦ X i s ω) (fun i ↦ a i s ω)
        fun i j ↦ σ i j s ω)
      fun j s ω ↦ ∑ i, f_x i ((s : ℝ), fun k ↦ X k s ω) * σ i j s ω := by
  classical
  obtain ⟨hdrift, hnoise⟩ := chain_coefficients hBc h0 hX hU hf hXU
  obtain ⟨Z, y, a', σ', hZ, hy, hyX, hZX, hcoef⟩ := exists_isItoProcessUntil hBc h0 hX
  choose g hg hge using fun i j ↦ (hnoise i j).exists_pathwiseSquareIntegrable
  have hsum (j : J) : PathwiseSquareIntegrable ℱ T fun s ω ↦ ∑ i, g i j s ω :=
    ⟨Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ (hg i j).predictable,
      fun ω ↦ (memLp_finsetSum _ fun i _ ↦ (hg i j).memLp ω).integrable_sq⟩
  have hito := ito_formula_predictable hB hBc hU hf hy (fun _ ↦ MeasurableSet.const _)
    (fun _ ↦ le_rfl) hZ hg (by
      filter_upwards [hZX, hcoef, ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (hge i)] with ω h1 h2 h3
      filter_upwards [h2, ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (h3 i),
        ae_restrict_mem measurableSet_Ioc] with s h4 h5 hs _ _ i j
      simp only [h5, h4.2, fun k ↦ h1 k s hs.2])
  refine of_eq (x := fun ω ↦ U.piecewise f (fun _ ↦ 0) (0, fun i ↦ y i ω)) ?_ hdrift hsum
    (fun j ↦ ?_) ?_
  · let : MeasurableSpace Ω := ℱ 0
    exact (hf.continuousOn.measurable_piecewise continuousOn_const hU.measurableSet).comp
      (measurable_const.prodMk (Measurable.of_eval hy))
  · filter_upwards [ae_all_iff.mpr fun i ↦ hge i j] with ω h
    filter_upwards [ae_all_iff.mpr h] with s hs
    exact Finset.sum_congr rfl fun i _ ↦ hs i
  · filter_upwards [hito, hyX, hZX, hXU, hcoef, ae_all_iff.mpr fun j ↦ localItoMod_finsetSum
      (hB.filtered j) (hBc j) Finset.univ (fun i ↦ hg i j) (hsum j)
        (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ rfl)] with ω h1 h2 h3 h4 h5 h6 t ht
    have hZ' (s : ℝ≥0) (hs : s ≤ T) : (fun i ↦ Z i s ω) = fun i ↦ X i s ω :=
      funext fun i ↦ h3 i s hs
    have h7 := h1 t ht fun s hs ↦ by
      rw [hZ' s (hs.trans ht)]
      exact h4 s (hs.trans ht)
    have h8 : ((0 : ℝ), fun i ↦ y i ω) ∈ U := by
      simpa only [h2, NNReal.coe_zero] using h4 0 zero_le
    rw [piecewise_eq_of_mem _ _ _ h8]
    simp only [hZ' t ht] at h7
    rw [h7, Finset.sum_congr rfl fun j _ ↦ h6 j t ht, Finset.sum_comm]
    congr 2
    refine integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht) ?_)
    filter_upwards [h5, ae_restrict_mem measurableSet_Ioc] with s h9 hs
    simp only [hZ' s hs.2, h9.1, h9.2]

end TimeSpace

variable {f : (ι → ℝ) → ℝ} {V : Set (ι → ℝ)}

/-- **Itô's formula on an open set**, `comp_time_of_isOpen` for a function of the state alone: if
`f` is of class `C²` on an open set that `X` almost surely does not leave during `[0, T]`, then
`df(X) = (∑ᵢ ∂ᵢf(X) aⁱ + ½ ∑ᵢₖ ∂ᵢₖf(X) ∑ⱼ σⁱʲ σᵏʲ) dt + ∑ⱼ (∑ᵢ ∂ᵢf(X) σⁱʲ) dBʲ`. -/
theorem comp_of_isOpen (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hX : ∀ i, HasItoDifferential hB T (X i) (a i) (σ i)) (hV : IsOpen V)
    (hf : ContDiffOn ℝ 2 f V) (hXV : ∀ᵐ ω ∂μ, ∀ t ≤ T, (fun i ↦ X i t ω) ∈ V) :
    HasItoDifferential hB T (fun t ω ↦ f fun i ↦ X i t ω)
      (fun s ω ↦ generator (fun i ↦ a i s ω) (fun i k ↦ ∑ j, σ i j s ω * σ k j s ω) f
        fun i ↦ X i s ω)
      fun j s ω ↦ ∑ i, pd f i (fun k ↦ X k s ω) * σ i j s ω := by
  refine (comp_time_of_isOpen hBc h0 hX (hV.preimage continuous_snd)
    (HasC12On.of_contDiffOn hV hf) hXV).congr (ae_of_all _ fun _ _ _ ↦ rfl)
      (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_)
      fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl
  simp only [itoDriftND, generator, zero_add]
  congr 2
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by
    simp only [mul_comm (σ k _ s ω)]

/-- **Itô's formula for processes with predictable coefficients**, `comp_of_isOpen` for a function
that is `C²` everywhere. -/
theorem comp (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hX : ∀ i, HasItoDifferential hB T (X i) (a i) (σ i)) (hf : ContDiff ℝ 2 f) :
    HasItoDifferential hB T (fun t ω ↦ f fun i ↦ X i t ω)
      (fun s ω ↦ generator (fun i ↦ a i s ω) (fun i k ↦ ∑ j, σ i j s ω * σ k j s ω) f
        fun i ↦ X i s ω)
      fun j s ω ↦ ∑ i, pd f i (fun k ↦ X k s ω) * σ i j s ω :=
  comp_of_isOpen hBc h0 hX isOpen_univ hf.contDiffOn (ae_of_all _ fun _ _ _ ↦ mem_univ _)

end ChainRule

/-! ### Rules of calculation -/

section Rules

variable (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0)
  {N ν : ℝ≥0 → Ω → ℝ} {η : J → ℝ≥0 → Ω → ℝ}
include hBc h0

/-- **Itô's formula for one process.** For `g` of class `C²` on an open set that `X` almost surely
does not leave during `[0, T]`, `dg(X) = (g'(X) a + ½ g''(X) ∑ⱼ σⱼ²) dt + ∑ⱼ g'(X) σⱼ dBʲ`. -/
theorem comp_scalar (hX : HasItoDifferential hB T X a σ) {V : Set ℝ} (hV : IsOpen V) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g V) (hXV : ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω ∈ V) :
    HasItoDifferential hB T (fun t ω ↦ g (X t ω))
      (fun s ω ↦ deriv g (X s ω) * a s ω
        + (1 / 2) * (deriv (deriv g) (X s ω) * ∑ j, σ j s ω * σ j s ω))
      fun j s ω ↦ deriv g (X s ω) * σ j s ω := by
  let e : (Unit → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ()
  have hW : IsOpen (e ⁻¹' V) := hV.preimage e.continuous
  have hd1 (y : Unit → ℝ) (hy : e y ∈ V) :
      fderiv ℝ (fun y ↦ g (e y)) y = deriv g (e y) • e :=
    (((hg.contDiffAt (hV.mem_nhds hy)).differentiableAt two_ne_zero).hasDerivAt.comp_hasFDerivAt y
      e.hasFDerivAt).fderiv
  have h1 (y : Unit → ℝ) (hy : e y ∈ V) : pd (fun y ↦ g (e y)) () y = deriv g (y ()) := by
    rw [pd, hd1 y hy]; simp [e]
  have h2 (y : Unit → ℝ) (hy : e y ∈ V) :
      pd2 (fun y ↦ g (e y)) () () y = deriv (deriv g) (y ()) := by
    have he : fderiv ℝ (fun y ↦ g (e y)) =ᶠ[𝓝 y] fun y ↦ deriv g (e y) • e := by
      filter_upwards [hW.mem_nhds hy] with z hz using hd1 z hz
    have hg' : DifferentiableAt ℝ (deriv g) (e y) :=
      ((hg.deriv_of_isOpen hV one_add_one_eq_two.le).contDiffAt (hV.mem_nhds hy)).differentiableAt
        one_ne_zero
    have hd : HasFDerivAt (fun y ↦ deriv g (e y) • e)
        ((deriv (deriv g) (e y) • e).smulRight e) y :=
      (hg'.hasDerivAt.comp_hasFDerivAt y e.hasFDerivAt).smul_const e
    rw [pd2, he.fderiv_eq, hd.fderiv]
    simp [e]
  refine (comp_of_isOpen (X := fun _ : Unit ↦ X) hBc h0 (fun _ ↦ hX) hW
    (hg.comp e.contDiff.contDiffOn fun _ h ↦ h) hXV).congr (ae_of_all _ fun _ _ _ ↦ rfl) ?_
    fun j ↦ ?_
  · filter_upwards [hXV] with ω h
    refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_
    simp only [Function.comp_def, generator, Finset.univ_unique, Finset.sum_singleton,
      PUnit.default_eq_unit, h1 (fun _ ↦ X s ω) (h s hs.2),
      h2 (fun _ ↦ X s ω) (h s hs.2)]
  · filter_upwards [hXV] with ω h
    refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_
    simp only [Function.comp_def, Finset.univ_unique, Finset.sum_singleton,
      PUnit.default_eq_unit, h1 (fun _ ↦ X s ω) (h s hs.2)]

/-- **Itô's formula for a function of time and two processes.** For `f(t,x,y)` with continuous
`f_t`, `f_x`, `f_y`, `f_xx`, `f_xy = ∂_y f_x`, `f_yx = ∂_x f_y` and `f_yy`,
`df(t,X,Y) = (f_t + f_x a + f_y b + ½ (f_xx ∑σ² + (f_xy + f_yx) ∑στ + f_yy ∑τ²)) dt
+ ∑ⱼ (f_x σⱼ + f_y τⱼ) dBʲ`. -/
theorem comp_time₂ (hX : HasItoDifferential hB T X a σ) (hY : HasItoDifferential hB T Y b τ)
    {f f_t f_x f_y f_xx f_xy f_yx f_yy : ℝ → ℝ → ℝ → ℝ}
    (hf_t : ∀ t x y, HasDerivAt (fun s ↦ f s x y) (f_t t x y) t)
    (hf_x : ∀ t x y, HasDerivAt (fun u ↦ f t u y) (f_x t x y) x)
    (hf_y : ∀ t x y, HasDerivAt (fun v ↦ f t x v) (f_y t x y) y)
    (hf_xx : ∀ t x y, HasDerivAt (fun u ↦ f_x t u y) (f_xx t x y) x)
    (hf_xy : ∀ t x y, HasDerivAt (fun v ↦ f_x t x v) (f_xy t x y) y)
    (hf_yx : ∀ t x y, HasDerivAt (fun u ↦ f_y t u y) (f_yx t x y) x)
    (hf_yy : ∀ t x y, HasDerivAt (fun v ↦ f_y t x v) (f_yy t x y) y)
    (hfc : Continuous fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2)
    (hf_tc : Continuous fun p : ℝ × ℝ × ℝ ↦ f_t p.1 p.2.1 p.2.2)
    (hf_xc : Continuous fun p : ℝ × ℝ × ℝ ↦ f_x p.1 p.2.1 p.2.2)
    (hf_yc : Continuous fun p : ℝ × ℝ × ℝ ↦ f_y p.1 p.2.1 p.2.2)
    (hf_xxc : Continuous fun p : ℝ × ℝ × ℝ ↦ f_xx p.1 p.2.1 p.2.2)
    (hf_xyc : Continuous fun p : ℝ × ℝ × ℝ ↦ f_xy p.1 p.2.1 p.2.2)
    (hf_yxc : Continuous fun p : ℝ × ℝ × ℝ ↦ f_yx p.1 p.2.1 p.2.2)
    (hf_yyc : Continuous fun p : ℝ × ℝ × ℝ ↦ f_yy p.1 p.2.1 p.2.2) :
    HasItoDifferential hB T (fun t ω ↦ f t (X t ω) (Y t ω))
      (fun s ω ↦ f_t s (X s ω) (Y s ω) + f_x s (X s ω) (Y s ω) * a s ω
        + f_y s (X s ω) (Y s ω) * b s ω
        + (1 / 2) * (f_xx s (X s ω) (Y s ω) * ∑ j, σ j s ω * σ j s ω
          + (f_xy s (X s ω) (Y s ω) + f_yx s (X s ω) (Y s ω)) * ∑ j, σ j s ω * τ j s ω
          + f_yy s (X s ω) (Y s ω) * ∑ j, τ j s ω * τ j s ω))
      fun j s ω ↦ f_x s (X s ω) (Y s ω) * σ j s ω + f_y s (X s ω) (Y s ω) * τ j s ω := by
  have hP : Continuous fun p : ℝ × (Fin 2 → ℝ) ↦ ((p.1, p.2 0, p.2 1) : ℝ × ℝ × ℝ) := by
    fun_prop
  have htime (p : ℝ × (Fin 2 → ℝ)) : HasLineDerivAt ℝ
      (fun p : ℝ × (Fin 2 → ℝ) ↦ f p.1 (p.2 0) (p.2 1)) (f_t p.1 (p.2 0) (p.2 1)) p (1, 0) := by
    have h : HasDerivAt (fun s ↦ f (p.1 + s) (p.2 0) (p.2 1)) (f_t p.1 (p.2 0) (p.2 1)) 0 :=
      HasDerivAt.comp_const_add (f := fun s ↦ f s (p.2 0) (p.2 1)) p.1 0
        (by rw [add_zero]; exact hf_t p.1 (p.2 0) (p.2 1))
    simpa [HasLineDerivAt] using h
  have h0x {v v' : ℝ → ℝ → ℝ → ℝ} (hv : ∀ t x y, HasDerivAt (fun u ↦ v t u y) (v' t x y) x)
      (p : ℝ × (Fin 2 → ℝ)) : HasLineDerivAt ℝ
      (fun p : ℝ × (Fin 2 → ℝ) ↦ v p.1 (p.2 0) (p.2 1)) (v' p.1 (p.2 0) (p.2 1)) p
        (0, Pi.single 0 1) := by
    have h : HasDerivAt (fun s ↦ v p.1 (p.2 0 + s) (p.2 1)) (v' p.1 (p.2 0) (p.2 1)) 0 :=
      HasDerivAt.comp_const_add (f := fun u ↦ v p.1 u (p.2 1)) (p.2 0) 0
        (by rw [add_zero]; exact hv p.1 (p.2 0) (p.2 1))
    simpa [HasLineDerivAt, Pi.single_apply] using h
  have h1y {v v' : ℝ → ℝ → ℝ → ℝ} (hv : ∀ t x y, HasDerivAt (fun u ↦ v t x u) (v' t x y) y)
      (p : ℝ × (Fin 2 → ℝ)) : HasLineDerivAt ℝ
      (fun p : ℝ × (Fin 2 → ℝ) ↦ v p.1 (p.2 0) (p.2 1)) (v' p.1 (p.2 0) (p.2 1)) p
        (0, Pi.single 1 1) := by
    have h : HasDerivAt (fun s ↦ v p.1 (p.2 0) (p.2 1 + s)) (v' p.1 (p.2 0) (p.2 1)) 0 :=
      HasDerivAt.comp_const_add (f := fun u ↦ v p.1 (p.2 0) u) (p.2 1) 0
        (by rw [add_zero]; exact hv p.1 (p.2 0) (p.2 1))
    simpa [HasLineDerivAt, Pi.single_apply] using h
  have hf : HasC12On (fun p : ℝ × (Fin 2 → ℝ) ↦ f p.1 (p.2 0) (p.2 1))
      (fun p ↦ f_t p.1 (p.2 0) (p.2 1))
      ![fun p ↦ f_x p.1 (p.2 0) (p.2 1), fun p ↦ f_y p.1 (p.2 0) (p.2 1)]
      ![![fun p ↦ f_xx p.1 (p.2 0) (p.2 1), fun p ↦ f_xy p.1 (p.2 0) (p.2 1)],
        ![fun p ↦ f_yx p.1 (p.2 0) (p.2 1), fun p ↦ f_yy p.1 (p.2 0) (p.2 1)]]
      Set.univ :=
    ⟨fun p _ ↦ htime p, Fin.forall_fin_two.2 ⟨fun p _ ↦ h0x hf_x p, fun p _ ↦ h1y hf_y p⟩,
      Fin.forall_fin_two.2
        ⟨Fin.forall_fin_two.2 ⟨fun p _ ↦ h0x hf_xx p, fun p _ ↦ h1y hf_xy p⟩,
          Fin.forall_fin_two.2 ⟨fun p _ ↦ h0x hf_yx p, fun p _ ↦ h1y hf_yy p⟩⟩,
      (hfc.comp hP).continuousOn, (hf_tc.comp hP).continuousOn,
      Fin.forall_fin_two.2 ⟨(hf_xc.comp hP).continuousOn, (hf_yc.comp hP).continuousOn⟩,
      Fin.forall_fin_two.2
        ⟨Fin.forall_fin_two.2 ⟨(hf_xxc.comp hP).continuousOn, (hf_xyc.comp hP).continuousOn⟩,
          Fin.forall_fin_two.2 ⟨(hf_yxc.comp hP).continuousOn, (hf_yyc.comp hP).continuousOn⟩⟩⟩
  refine (comp_time_of_isOpen hBc h0 (X := ![X, Y]) (a := ![a, b]) (σ := ![σ, τ])
    (Fin.forall_fin_two.2 ⟨hX, hY⟩) isOpen_univ hf
    (ae_of_all _ fun _ _ _ ↦ Set.mem_univ _)).congr (ae_of_all _ fun _ _ _ ↦ rfl)
    (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_)
    fun j ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ by simp [Fin.sum_univ_two]
  have hc : ∑ j, τ j s ω * σ j s ω = ∑ j, σ j s ω * τ j s ω :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  simp only [itoDriftND, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hc]
  ring

/-- **The differential of an exponential.** If `dL = ℓ dt + ∑ⱼ σⱼ dBʲ`, then
`d(e^L) = (ℓ + ½ ∑ⱼ σⱼ²) e^L dt + ∑ⱼ σⱼ e^L dBʲ`. -/
theorem rexp {L ℓ : ℝ≥0 → Ω → ℝ} (hL : HasItoDifferential hB T L ℓ σ) :
    HasItoDifferential hB T (fun t ω ↦ Real.exp (L t ω))
      (fun s ω ↦ (ℓ s ω + 1 / 2 * ∑ j, σ j s ω ^ 2) * Real.exp (L s ω))
      fun j s ω ↦ σ j s ω * Real.exp (L s ω) := by
  refine (hL.comp_scalar hBc h0 isOpen_univ Real.contDiff_exp.contDiffOn
    (ae_of_all _ fun _ _ _ ↦ mem_univ _)).congr (ae_of_all _ fun _ _ _ ↦ rfl)
    (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_) fun j ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_
  · simp only [Real.deriv_exp, ← sq]
    ring
  · simp only [Real.deriv_exp]
    ring

/-- **The exponential of a time integral.** For a rate `ρ` that is integrable in time, the account
`N_t = exp(∫₀ᵗ ρ ds)` satisfies `dN = ρ N dt`. -/
theorem exp_driftPath (hB : IsBrownianFamily B ℱ μ) {ρ : ℝ≥0 → Ω → ℝ}
    (hρ : PredictableMemLp ℱ μ T 1 ρ) :
    HasItoDifferential hB T (fun t ω ↦ Real.exp (driftPath ρ t ω))
      (fun s ω ↦ ρ s ω * Real.exp (driftPath ρ s ω)) fun _ _ _ ↦ 0 :=
  (rexp hBc h0 (of_driftPath hB hBc (x := fun _ ↦ 0) measurable_const hρ (ae_of_all _ fun _ _ _ ↦
    (zero_add _).symm))).congr (ae_of_all _ fun _ _ _ ↦ rfl)
    (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ by simp)
    fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ zero_mul _

/-- **Itô's product rule.** `d(XY) = (X b + Y a + ∑ⱼ σⱼ τⱼ) dt + ∑ⱼ (X τⱼ + Y σⱼ) dBʲ`. -/
theorem mul (hX : HasItoDifferential hB T X a σ) (hY : HasItoDifferential hB T Y b τ) :
    HasItoDifferential hB T (fun t ω ↦ X t ω * Y t ω)
      (fun s ω ↦ X s ω * b s ω + Y s ω * a s ω + ∑ j, σ j s ω * τ j s ω)
      fun j s ω ↦ X s ω * τ j s ω + Y s ω * σ j s ω := by
  let e (i : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hd1 (y : Fin 2 → ℝ) : fderiv ℝ (fun y ↦ e 0 y * e 1 y) y = e 0 y • e 1 + e 1 y • e 0 :=
    ((e 0).hasFDerivAt.mul (e 1).hasFDerivAt).fderiv
  have h1 (i : Fin 2) (y : Fin 2 → ℝ) :
      pd (fun y ↦ e 0 y * e 1 y) i y = ![y 1, y 0] i := by
    rw [pd, hd1]
    fin_cases i <;> simp [e]
  have h2 (i k : Fin 2) (y : Fin 2 → ℝ) :
      pd2 (fun y ↦ e 0 y * e 1 y) i k y = !![0, 1; 1, 0] i k := by
    have : fderiv ℝ (fun y ↦ e 0 y * e 1 y) = fun y ↦ e 0 y • e 1 + e 1 y • e 0 := funext hd1
    have hd : HasFDerivAt (fun y ↦ e 0 y • e 1 + e 1 y • e 0)
        ((e 0).smulRight (e 1) + (e 1).smulRight (e 0)) y :=
      ((e 0).hasFDerivAt.smul_const (e 1)).add ((e 1).hasFDerivAt.smul_const (e 0))
    rw [pd2, this, hd.fderiv]
    fin_cases i <;> fin_cases k <;> simp [e]
  have h := comp (X := ![X, Y]) (a := ![a, b]) (σ := ![σ, τ]) hBc h0
    (fun i ↦ by fin_cases i <;> assumption) ((e 0).contDiff.mul (e 1).contDiff)
  refine h.congr (ae_of_all _ fun ω t _ ↦ by simp [e]) (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_)
    fun j ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_
  · simp only [generator, h1, h2, Fin.sum_univ_two]
    simp [mul_comm]
    ring
  · simp only [h1, Fin.sum_univ_two]
    simp
    ring

/-- **The reciprocal of a process that does not vanish.** For `dN = ν dt + ∑ⱼ ηⱼ dBʲ` with
`N_t ≠ 0` for all `t ≤ T`, almost surely,
`d(1/N) = (- ν / N² + ∑ⱼ ηⱼ² / N³) dt - ∑ⱼ (ηⱼ / N²) dBʲ`. -/
theorem inv (hN : HasItoDifferential hB T N ν η) (hN0 : ∀ᵐ ω ∂μ, ∀ t ≤ T, N t ω ≠ 0) :
    HasItoDifferential hB T (fun t ω ↦ (N t ω)⁻¹)
      (fun s ω ↦ -(ν s ω) / N s ω ^ 2 + (∑ j, η j s ω * η j s ω) / N s ω ^ 3)
      fun j s ω ↦ -(η j s ω) / N s ω ^ 2 := by
  have h2 {x : ℝ} (hx : x ≠ 0) : deriv (deriv fun y : ℝ ↦ y⁻¹) x = 2 * (x ^ 3)⁻¹ := by
    have h : HasDerivAt (fun y : ℝ ↦ -(y ^ 2)⁻¹) (-(-(2 * x) / (x ^ 2) ^ 2)) x := by
      simpa using ((hasDerivAt_pow 2 x).fun_inv (pow_ne_zero 2 hx)).fun_neg
    rw [deriv_inv', h.deriv]
    field_simp
  refine (comp_scalar hBc h0 hN isOpen_compl_singleton (g := fun y ↦ y⁻¹) (contDiffOn_inv ℝ)
    hN0).congr (ae_of_all _ fun _ _ _ ↦ rfl) ?_ fun j ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_
  · filter_upwards [hN0] with ω h
    refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_
    rw [deriv_inv, h2 (h s hs.2)]
    ring
  · rw [deriv_inv]
    ring

/-- **The quotient rule.** For `dX = a dt + ∑ⱼ σⱼ dBʲ` and `dN = ν dt + ∑ⱼ ηⱼ dBʲ` with
`N_t ≠ 0` for all `t ≤ T`, almost surely,
`d(X/N) = ((a - (X/N) ν)/N + ∑ⱼ ((X/N) ηⱼ - σⱼ) ηⱼ / N²) dt + ∑ⱼ (σⱼ - (X/N) ηⱼ)/N dBʲ`. -/
theorem div (hX : HasItoDifferential hB T X a σ) (hN : HasItoDifferential hB T N ν η)
    (hN0 : ∀ᵐ ω ∂μ, ∀ t ≤ T, N t ω ≠ 0) :
    HasItoDifferential hB T (fun t ω ↦ X t ω / N t ω)
      (fun s ω ↦ (a s ω - X s ω / N s ω * ν s ω) / N s ω
        + (∑ j, (X s ω / N s ω * η j s ω - σ j s ω) * η j s ω) / N s ω ^ 2)
      fun j s ω ↦ (σ j s ω - X s ω / N s ω * η j s ω) / N s ω := by
  refine (mul hBc h0 hX (inv hBc h0 hN hN0)).congr
    (ae_of_all _ fun ω t _ ↦ (div_eq_mul_inv _ _).symm)
    (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_)
    fun j ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_
  · simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, div_eq_mul_inv,
      neg_mul, mul_neg, Finset.sum_neg_distrib]
    simp only [← mul_assoc, ← Finset.sum_mul]
    ring
  · ring

/-- The coefficients are unique, on a filtration with the null sets. -/
private lemma unique_of_nulls (hX : HasItoDifferential hB T X a σ)
    (hX' : HasItoDifferential hB T X b τ) :
    (∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, a s ω = b s ω) ∧
      ∀ j, ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, σ j s ω = τ j s ω := by
  -- the zero process has the difference of the coefficients
  have hZ : HasItoDifferential hB T (fun _ _ ↦ 0) (fun s ω ↦ a s ω - b s ω)
      fun j s ω ↦ σ j s ω - τ j s ω := by
    simpa only [sub_self] using hX.sub hX' hBc
  -- a process without noise is the integral of its drift
  have hdet {u : ℝ≥0 → Ω → ℝ} {δ : J → ℝ≥0 → Ω → ℝ}
      (h : HasItoDifferential hB T (fun _ _ ↦ 0) u δ)
      (hδ : ∀ j, ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, δ j s ω = 0) :
      ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, u s ω = 0 := by
    obtain ⟨x, u', δ', hδ', hx, hu', hui, hue, hδe, he⟩ := h
    have hint (j : J) : ∀ᵐ ω ∂μ, ∀ t ≤ T, localItoMod (hB.filtered j) (hδ' j) t ω = 0 := by
      have hz : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, δ' j s ω = 0 * δ' j s ω + 0 * δ' j s ω := by
        filter_upwards [hδe j, hδ j] with ω h1 h2
        filter_upwards [h1, h2] with s h3 h4
        rw [h3, h4]
        ring
      filter_upwards [localItoMod_linearCombination (hB.filtered j) (hBc j) (hδ' j) (hδ' j)
        (hδ' j) 0 0 hz] with ω h1 t ht
      rw [h1 t ht]
      ring
    filter_upwards [he, hue, ae_all_iff.mpr hint] with ω h1 h2 h3
    have hx0 : x ω = 0 := by
      have := h1 0 zero_le
      simpa [driftPath, h3 _ 0 zero_le] using this.symm
    filter_upwards [ae_eq_zero_of_driftPath_eq_zero (hui ω) fun t ht ↦ by
      have := h1 t ht
      simpa [hx0, h3 _ t ht] using this.symm, h2] with s h4 h5
    rw [← h5, h4]
  have hsq := hdet (u := fun s ω ↦ ∑ j, (σ j s ω - τ j s ω) * (σ j s ω - τ j s ω))
    (δ := fun _ _ _ ↦ 0) ((mul hBc h0 hZ hZ).congr (ae_of_all _ fun ω t _ ↦ by simp)
      (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ by simp)
      fun j ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ by simp)
    fun j ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ rfl
  have hnoise (j : J) : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, σ j s ω - τ j s ω = 0 := by
    filter_upwards [hsq] with ω h1
    filter_upwards [h1] with s h2
    exact mul_self_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg _).mp h2 j (Finset.mem_univ j))
  exact ⟨(hdet hZ hnoise).mono fun ω h ↦ h.mono fun s hs ↦ sub_eq_zero.mp hs,
    fun j ↦ (hnoise j).mono fun ω h ↦ h.mono fun s hs ↦ sub_eq_zero.mp hs⟩

omit h0 in
/-- **The coefficients of an Itô differential are unique** up to a null set of paths and times. The
filtration need not contain the null sets. -/
theorem unique (hX : HasItoDifferential hB T X a σ) (hX' : HasItoDifferential hB T X b τ) :
    (∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, a s ω = b s ω) ∧
      ∀ j, ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, σ j s ω = τ j s ω :=
  unique_of_nulls hBc le_sup_right (hX.nullAugmentation hBc) (hX'.nullAugmentation hBc)

end Rules

/-! ### The equation, and the closed horizon -/

section Equation

variable (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
include hBc

/-- **The equation of an Itô differential**, with any versions of the noise coefficients that the
local integral accepts: `X_t = X_0 + ∫₀ᵗ a ds + ∑ⱼ ∫₀ᵗ σⱼ dBʲ` for all `t ≤ T`, almost surely. -/
theorem ae_forall_eq (h : HasItoDifferential hB T X a σ)
    (hσ : ∀ j, PathwiseSquareIntegrable ℱ T (τ j))
    (hτ : ∀ j, ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, τ j s ω = σ j s ω) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = X 0 ω + driftPath a t ω
      + ∑ j, localItoMod (hB.filtered j) (hσ j) t ω := by
  obtain ⟨x, a', σ', hσ', -, -, -, hae, hσe, he⟩ := h
  have hcongr (j : J) : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, σ' j s ω = τ j s ω := by
    filter_upwards [hσe j, hτ j] with ω h1 h2
    filter_upwards [h1, h2] with s h3 h4 using h3.trans h4.symm
  filter_upwards [he, hae,
    ae_all_iff.2 fun j ↦ localItoMod_zero_ae (hB.filtered j) (hBc j) (hσ' j),
    ae_all_iff.2 fun j ↦ localItoMod_congr (hB.filtered j) (hBc j) (hσ j) (hσ' j) (hcongr j)]
    with ω h1 h2 h3 h4 t ht
  have h5 : X 0 ω = x ω := by
    have h6 := h1 0 zero_le
    rwa [Finset.sum_eq_zero fun j _ ↦ h3 j, driftPath, Ioc_self, setIntegral_empty, add_zero,
      add_zero] at h6
  rw [h1 t ht, driftPath_congr_ae h2 ht, h5, Finset.sum_congr rfl fun j _ ↦ h4 j t ht]

/-- **The mean of a process with bounded coefficients.** Let `dX = a dt + ∑ⱼ σⱼ dBʲ` with `a`
predictable, `a` and `σ` bounded on `(0, T]`, and `X_0` integrable. Then `X_τ` is integrable for
every `τ ≤ T`, and `E X_τ = E X_0 + ∫₀^τ E a_s ds`. -/
theorem integral_eq_of_abs_le (h : HasItoDifferential hB T X a σ)
    (ha : IsStronglyPredictable ℱ a) {C : ℝ}
    (haC : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, |a s ω| ≤ C)
    (hσC : ∀ j, ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, |σ j s ω| ≤ C)
    (hX0 : Integrable (X 0) μ) {τ : ℝ≥0} (hτ : τ ≤ T) :
    Integrable (X τ) μ ∧
      ∫ ω, X τ ω ∂μ = ∫ ω, X 0 ω ∂μ + ∫ s in Ioc 0 τ, ∫ ω, a s ω ∂μ ∂timeMeasure := by
  replace h := h.mono_horizon hBc hτ
  have hle : timeMeasureT τ ≤ timeMeasureT T :=
    Measure.restrict_mono_set _ (Ioc_subset_Ioc_right hτ)
  choose g hg hgσ using fun j ↦ (h.noise j).exists_pathwiseSquareIntegrable
  have hgL (j : J) : MemLp (Function.uncurry (g j)) 2 (trimMeasureT (μ := μ) τ ℱ) := by
    have hm : MeasurableSet[ℱ.predictable] {z : ℝ≥0 × Ω | |g j z.1 z.2| ≤ C} := by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact measurableSet_le (hg j).predictable.measurable.norm measurable_const
    refine MemLp.of_bound (hg j).predictable.aestronglyMeasurable C
      (ae_trimMeasureT_of_ae_ae hm ?_)
    filter_upwards [hgσ j, hσC j] with ω h1 h2
    filter_upwards [h1, ae_mono hle h2] with s h3 h4
    exact (congrArg abs h3).trans_le h4
  have hm : Measurable (Function.uncurry a) :=
    (StronglyMeasurable.mono ha ℱ.predictable_le_prod).measurable
  have hi : Integrable (fun p : Ω × ℝ≥0 ↦ a p.2 p.1) (μ.prod (timeMeasureT τ)) := by
    refine .of_bound (hm.comp measurable_swap).aestronglyMeasurable C ?_
    refine (Measure.ae_prod_iff_ae_ae
      (measurableSet_le (hm.comp measurable_swap).norm measurable_const)).2 ?_
    filter_upwards [haC] with ω h1 using ae_mono hle h1
  have hD : Integrable (fun ω ↦ driftPath a τ ω) μ := hi.integral_prod_left
  have hN := integrable_sum_localItoMod (ι := Unit) (fun j ↦ hB.filtered j) hBc
    (fun _ j ↦ hg j) (fun _ j ↦ hgL j)
  have hN0 := integral_sum_localItoMod_eq_zero (ι := Unit) (fun j ↦ hB.filtered j) hBc
    (fun _ j ↦ hg j) (fun _ j ↦ hgL j)
  have hX : X τ =ᵐ[μ] fun ω ↦ X 0 ω + driftPath a τ ω
      + ∑ _i : Unit, ∑ j, localItoMod (hB.filtered j) (hg j) τ ω :=
    (h.ae_forall_eq hBc hg hgσ).mono fun ω h1 ↦ by rw [h1 τ le_rfl]; simp
  refine ⟨((hX0.add hD).add hN).congr hX.symm, ?_⟩
  rw [integral_congr_ae hX, integral_add (f := fun ω ↦ X 0 ω + driftPath a τ ω) (hX0.add hD) hN,
    integral_add hX0 hD, hN0, add_zero]
  exact congrArg (∫ ω, X 0 ω ∂μ + ·) (integral_integral_swap (f := fun ω s ↦ a s ω) hi)

/-- **The integrated drift identity.** Let `dX = β dt + ∑ⱼ δⱼ dBʲ` with `X`, `β`, `δ`
predictable and `β`, `δ` bounded, `f` of class `C²` with `f'` and `f''` bounded and `f(X_0)`
integrable. Then `E f(X_τ) = E f(X_0) + ∫₀^τ (E[f'(X) β] + ½ E[f''(X) ∑ⱼ δⱼ²]) ds` for `τ ≤ T`. -/
theorem integral_comp_eq (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hX : HasItoDifferential hB T X a σ)
    (hXp : IsStronglyPredictable ℱ X) (ha : IsStronglyPredictable ℱ a)
    (hσ : ∀ j, IsStronglyPredictable ℱ (σ j)) {Cb Cd : ℝ} (haC : ∀ s ω, |a s ω| ≤ Cb)
    (hσC : ∀ j s ω, |σ j s ω| ≤ Cd) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {C1 C2 : ℝ}
    (h1 : ∀ x, |deriv f x| ≤ C1) (h2 : ∀ x, |deriv (deriv f) x| ≤ C2)
    (hX0 : Integrable (fun ω ↦ f (X 0 ω)) μ) {τ : ℝ≥0} (hτ : τ ≤ T) :
    ∫ ω, f (X τ ω) ∂μ = ∫ ω, f (X 0 ω) ∂μ
      + ∫ s in Ioc 0 τ, ((∫ ω, deriv f (X s ω) * a s ω ∂μ)
        + 1 / 2 * ∫ ω, deriv (deriv f) (X s ω) * ∑ j, σ j s ω * σ j s ω ∂μ) ∂timeMeasure := by
  have hf' : ContDiff ℝ 1 (deriv f) :=
    (contDiff_succ_iff_deriv.1 (show ContDiff ℝ (1 + 1) f by rwa [one_add_one_eq_two])).2.2
  set D₁ : ℝ≥0 → Ω → ℝ := fun s ω ↦ deriv f (X s ω) * a s ω with hD₁
  set D₂ : ℝ≥0 → Ω → ℝ := fun s ω ↦ deriv (deriv f) (X s ω) * ∑ j, σ j s ω * σ j s ω with hD₂
  have hp₁ : IsStronglyPredictable ℱ D₁ :=
    (hf'.continuous.comp_stronglyMeasurable hXp).mul ha
  have hp₂ : IsStronglyPredictable ℱ D₂ :=
    ((hf'.continuous_deriv le_rfl).comp_stronglyMeasurable hXp).mul
      (Finset.stronglyMeasurable_fun_sum _ fun j _ ↦ (hσ j).mul (hσ j))
  have hb₁ (s ω) : |D₁ s ω| ≤ C1 * Cb := by
    rw [hD₁, abs_mul]
    exact mul_le_mul (h1 _) (haC s ω) (abs_nonneg _) ((abs_nonneg _).trans (h1 0))
  have hb₂ (s ω) : |D₂ s ω| ≤ C2 * ∑ _j : J, Cd * Cd := by
    rw [hD₂, abs_mul]
    refine mul_le_mul (h2 _) ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ ↦ ?_)) (abs_nonneg _) ((abs_nonneg _).trans (h2 0))
    have hCd : 0 ≤ Cd := (abs_nonneg _).trans (hσC j s ω)
    rw [abs_mul]
    exact mul_le_mul (hσC j s ω) (hσC j s ω) (abs_nonneg _) hCd
  have hint {D : ℝ≥0 → Ω → ℝ} (hp : IsStronglyPredictable ℱ D) {C : ℝ} (hb : ∀ s ω, |D s ω| ≤ C)
      (s : ℝ≥0) : Integrable (D s) μ :=
    .of_bound ((StronglyMeasurable.mono hp ℱ.predictable_le_prod).comp_measurable
      measurable_prodMk_left).aestronglyMeasurable C (ae_of_all _ (hb s))
  set C := max (C1 * Cb + 1 / 2 * (C2 * ∑ _j : J, Cd * Cd)) (C1 * Cd) with hC
  have h := integral_eq_of_abs_le hBc
    (comp_scalar hBc h0 hX isOpen_univ hf.contDiffOn
      (ae_of_all _ fun _ _ _ ↦ Set.mem_univ _))
    (hp₁.add (stronglyMeasurable_const.mul hp₂) : IsStronglyPredictable ℱ
      fun s ω ↦ D₁ s ω + 1 / 2 * D₂ s ω) (C := C)
    (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ by
      refine le_trans ((abs_add_le _ _).trans (add_le_add (hb₁ s ω) ?_)) (le_max_left _ _)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact mul_le_mul_of_nonneg_left (hb₂ s ω) (by norm_num))
    (fun j ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ by
      refine le_trans ?_ (le_max_right _ _)
      rw [abs_mul]
      exact mul_le_mul (h1 _) (hσC j s ω) (abs_nonneg _) ((abs_nonneg _).trans (h1 0)))
    hX0 hτ
  rw [h.2]
  refine congrArg (∫ ω, f (X 0 ω) ∂μ + ·) (integral_congr_ae (ae_of_all _ fun s ↦ ?_))
  show ∫ ω, (D₁ s ω + 1 / 2 * D₂ s ω) ∂μ = (∫ ω, D₁ s ω ∂μ) + 1 / 2 * ∫ ω, D₂ s ω ∂μ
  rw [integral_add (hint hp₁ hb₁ s) ((hint hp₂ hb₂ s).const_mul _), integral_const_mul]

/-- A process without noise is its initial value plus the integral of its drift. -/
theorem ae_forall_eq_driftPath (h : HasItoDifferential hB T X a fun _ _ _ ↦ 0) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = X 0 ω + driftPath a t ω := by
  have hz : PathwiseSquareIntegrable ℱ T fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ) :=
    ⟨IsStronglyPredictable.const, fun _ ↦ by simp⟩
  filter_upwards [h.ae_forall_eq hBc (fun _ ↦ hz)
      fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl,
    ae_all_iff.2 fun j ↦ FilteredIto.CommonIto.localItoMod_eq_zero (hB.filtered j) (hBc j) hz]
    with ω h1 h2 t ht
  rw [h1 t ht, Finset.sum_eq_zero fun j _ ↦ h2 j t ht, add_zero]

/-- **Processes with the same differential differ by their initial values.** -/
theorem ae_forall_sub_eq (hX : HasItoDifferential hB T X a σ) (hY : HasItoDifferential hB T Y a σ) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω - Y t ω = X 0 ω - Y 0 ω := by
  filter_upwards [((hX.sub hY hBc).congr (b := fun _ _ ↦ 0) (τ := fun _ _ _ ↦ 0)
    (ae_of_all _ fun _ _ _ ↦ rfl) (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ sub_self _)
    fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ sub_self _).ae_forall_eq_driftPath hBc]
    with ω h t ht
  rw [h t ht, driftPath, integral_zero, add_zero]

/-- **The closed horizon.** A price is often smooth before the maturity `T` only, so Itô's formula
gives its differential on `[0, S]` for each `S < T`. If the coefficients are integrable up to `T`
and almost every path is continuous from the left at `T`, this is the differential on `[0, T]`. -/
theorem of_forall_lt (hT : 0 < T) (h : ∀ S < T, HasItoDifferential hB S X a σ)
    (ha : PredictableMemLp ℱ μ T 1 a) (hσ : ∀ j, PredictableMemLp ℱ μ T 2 (σ j))
    (hXT : ∀ᵐ ω ∂μ, Tendsto (fun t ↦ X t ω) (𝓝[<] T) (𝓝 (X T ω))) :
    HasItoDifferential hB T X a σ := by
  choose τ hτ hτe using fun j ↦ (hσ j).exists_pathwiseSquareIntegrable
  have ⟨a', _, hai, hae⟩ := ha
  -- the initial value is known at time zero, by the differential on `[0, 0]`
  obtain ⟨x, hx, hX0⟩ : ∃ x : Ω → ℝ, Measurable[ℱ 0] x ∧ X 0 =ᵐ[μ] x := by
    obtain ⟨x, a'', σ', hσ', hx, -, -, -, -, he⟩ := h 0 hT
    refine ⟨x, hx, ?_⟩
    filter_upwards [he, ae_all_iff.2 fun j ↦ localItoMod_zero_ae (hB.filtered j) (hBc j) (hσ' j)]
      with ω h1 h2
    rw [h1 0 le_rfl, Finset.sum_eq_zero fun j _ ↦ h2 j, driftPath, Ioc_self, setIntegral_empty,
      add_zero, add_zero]
  let R (t : ℝ≥0) (ω : Ω) : ℝ :=
    x ω + driftPath a t ω + ∑ j, localItoMod (hB.filtered j) (hτ j) t ω
  have hRc : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ R t ω) (Icc 0 T) := by
    filter_upwards [hae, ae_all_iff.2 fun j ↦
      localItoMod_continuousOn (hB.filtered j) (hBc j) (hτ j)] with ω h1 h2
    exact ((continuousOn_const.add (AdaptedDrift.continuousOn_setIntegral_Ioc
      (memLp_one_iff_integrable.1 (hai ω)))).congr fun t ht ↦
        congrArg (x ω + ·) (driftPath_congr_ae h1 ht.2).symm).add
          (continuousOn_finsetSum _ fun j _ ↦ h2 j)
  have hlt (S : ℝ≥0) (hS : S < T) : ∀ᵐ ω ∂μ, ∀ t ≤ S, X t ω = R t ω := by
    have hle : timeMeasureT S ≤ timeMeasureT T :=
      Measure.restrict_mono_set _ (Ioc_subset_Ioc_right hS.le)
    filter_upwards [hX0, (h S hS).ae_forall_eq hBc (fun j ↦ (hτ j).mono_horizon hS.le)
        fun j ↦ (hτe j).mono fun _ h ↦ ae_mono hle h,
      ae_all_iff.2 fun j ↦ localItoMod_eq_of_le_horizon (hB.filtered j) (hBc j)
        ((hτ j).mono_horizon hS.le) (hτ j) hS.le] with ω h0 h1 h2 t ht
    rw [h1 t ht, h0, Finset.sum_congr rfl fun j _ ↦ h2 j t ht]
  refine of_eq hx ha hτ hτe ?_
  obtain ⟨u, -, hu, hut⟩ := exists_seq_strictMono_tendsto' hT
  filter_upwards [ae_all_iff.2 fun n ↦ hlt (u n) (hu n).2, hRc, hXT] with ω h1 h2 h3 t ht
  have h4 (s : ℝ≥0) (hs : s < T) : X s ω = R s ω := by
    obtain ⟨n, hn⟩ := (hut.eventually (lt_mem_nhds hs)).exists
    exact h1 n s hn.le
  rcases ht.lt_or_eq with ht | rfl
  · exact h4 t ht
  · have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hT⟩
    refine tendsto_nhds_unique h3 (((h2 t ⟨zero_le, le_rfl⟩).tendsto.mono_left
      (nhdsWithin_le_iff.2 (Icc_mem_nhdsLT hT))).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with s hs using (h4 s hs).symm

end Equation

end HasItoDifferential

/-! ### Square integrable coefficients on a filtration without the null sets -/

/-- **The differential and the `L²` integral.** Let `W` be a Brownian motion of a filtration `ℱ`,
which need not contain the null sets, `a` predictable with almost every path integrable in time,
and `σ` in `L²(dt ⊗ μ)`. Then `dX = a dt + σ dW` holds, on `ℱ` with the null sets added, if and only
if `X_t = X_0 + ∫₀ᵗ a ds + (σ ● W)_t` for all `t ≤ T` almost surely, with the continuous version of
the `L²` Itô integral on `ℱ`. -/
theorem hasItoDifferential_iff_itoContinuousMod {W X a σ : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownian W ℱ μ) (hWc : ∀ ω, Continuous fun t ↦ W t ω)
    (hX : Measurable[ℱ 0] (X 0)) (ha : IsStronglyPredictable ℱ a)
    (hai : ∀ᵐ ω ∂μ, IntegrableOn (fun s ↦ a s ω) (Ioc 0 T) timeMeasure)
    (hσ : MemLp (Function.uncurry σ) 2 (trimMeasureT (μ := μ) T ℱ)) :
    HasItoDifferential (IsBrownianFamily.singleton hW).nullAugmentation T X a (fun _ ↦ σ) ↔
      ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = X 0 ω + ∫ s in Ioc 0 t, a s ω ∂timeMeasure
        + itoContinuousMod T hW.measurable_eval (hσ.toLp _) t ω := by
  have h0 : nullsAlg mΩ μ ≤ nullAugmentation ℱ μ 0 := le_sup_right
  have hle (t : ℝ≥0) : ℱ t ≤ nullAugmentation ℱ μ t := le_sup_left
  let hW' := (IsBrownianFamily.singleton hW).nullAugmentation (μ := μ)
  let φ := hσ.toLp (Function.uncurry σ)
  let v : ℝ≥0 → Ω → ℝ := fun s ω ↦ φ (s, ω)
  have hv : IsStronglyPredictable ℱ v := Lp.stronglyMeasurable φ
  have hvσ : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, v s ω = σ s ω :=
    ae_ae_of_ae_trimMeasureT (p := fun z ↦ φ z = Function.uncurry σ z) hσ.coeFn_toLp
  have hvL : ∀ᵐ ω ∂μ, MemLp (fun s ↦ v s ω) 2 (timeMeasureT T) := by
    have h1 : Integrable (fun z ↦ φ z ^ 2) ((timeMeasureT T).prod μ) :=
      (memLp_of_memLp_trim ℱ.predictable_le_prod (Lp.memLp φ)).integrable_sq
    filter_upwards [h1.prod_left_ae] with ω h2
    exact (memLp_two_iff_integrable_sq ((hv.mono ℱ.predictable_le_prod).comp_measurable
      measurable_prodMk_right).aestronglyMeasurable).mpr h2
  obtain ⟨w, hw, hwe⟩ := (PredictableMemLp.of_ae h0 (FilteredIto.CommonLift.predictable_mono hle hv)
    hvL).exists_pathwiseSquareIntegrable
  have hwσ : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, w s ω = σ s ω := by
    filter_upwards [hwe, hvσ] with ω h1 h2
    filter_upwards [h1, h2] with s h3 h4 using h3.trans h4
  -- the local integral of the version is the `L²` integral
  have hint : ∀ᵐ ω ∂μ, ∀ t ≤ T, localItoMod (hW'.filtered ()) hw t ω
      = itoContinuousMod T hW.measurable_eval φ t ω := by
    have hφ : ⇑(FilteredIto.CommonLift.lpLift hle T φ)
        =ᵐ[trimMeasureT (μ := μ) T (nullAugmentation ℱ μ)]
          Function.uncurry w := by
      have hm : MeasurableSet[(nullAugmentation ℱ μ).predictable]
          {z : ℝ≥0 × Ω | w z.1 z.2 = v z.1 z.2} := by
        let : MeasurableSpace (ℝ≥0 × Ω) :=
          (nullAugmentation ℱ μ).predictable
        exact measurableSet_eq_fun hw.predictable.measurable
          (FilteredIto.CommonLift.predictable_mono hle hv).measurable
      filter_upwards [FilteredIto.CommonLift.coeFn_lpLift hle T φ,
        ae_trimMeasureT_of_ae_ae hm hwe] with z h1 h2
      exact h1.trans h2.symm
    filter_upwards [localItoMod_eq_continuousMod (hW'.filtered ()) hWc hw _ hφ,
      FilteredIto.CommonLift.continuousMod_commutes hle hW (hW'.filtered ()) hWc T φ]
      with ω h1 h2 t ht
    rw [h1 t ht]
    exact h2 t ht
  have haL : PredictableMemLp (nullAugmentation ℱ μ) μ T 1 a :=
    PredictableMemLp.of_ae h0 (FilteredIto.CommonLift.predictable_mono hle ha)
      (hai.mono fun ω h ↦ memLp_one_iff_integrable.mpr h)
  have hrepr : HasItoDifferential hW' T (fun t ω ↦ X 0 ω + driftPath a t ω
      + ∑ _j : Unit, localItoMod (hW'.filtered ()) hw t ω) a fun _ ↦ σ :=
    HasItoDifferential.of_eq (hX.mono (hle 0) le_rfl) haL (fun _ ↦ hw) (fun _ ↦ hwσ)
      (ae_of_all _ fun _ _ _ ↦ rfl)
  refine ⟨fun h ↦ ?_, fun h ↦ hrepr.congr ?_ (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl)
    fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl⟩
  · obtain ⟨x, a', σ', hσ', hx, ha', hai', hae, hσe, he⟩ := h
    have hσw : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, σ' () s ω = w s ω := by
      filter_upwards [hσe (), hwσ] with ω h1 h2
      filter_upwards [h1, h2] with s h3 h4 using h3.trans h4.symm
    filter_upwards [he, hae, hint, localItoMod_congr (hW'.filtered ()) hWc hw (hσ' ()) hσw,
      localItoMod_zero_ae (hW'.filtered ()) hWc hw] with ω h1 h2 h3 h4 h5 t ht
    have hx0 : X 0 ω = x ω := by
      rw [h1 0 zero_le]
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
      rw [h4 0 zero_le, h5]
      simp [driftPath]
    rw [h1 t ht, hx0, driftPath_congr_ae h2 ht]
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
    rw [h4 t ht, h3 t ht]
    rfl
  · filter_upwards [h, hint] with ω h1 h2 t ht
    simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [h1 t ht, h2 t ht]
    rfl

/-- **From the equation at each date to the differential.** Let `σ` be in `L²(dt ⊗ μ)` over
`(0, T]`. If the paths of `X` are continuous on `[0, S]`, `S ≤ T`, and at each date `t ≤ S`, almost
surely, `X_t = X_0 + ∫₀ᵗ a ds + (σ ● W)_t`, with the `L²` Itô integral on the horizon `T`, then
`dX = a dt + σ dW` on `[0, S]`. -/
theorem HasItoDifferential.of_ae_eq_add_itoProcessCLM {W X a σ : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownian W ℱ μ) (hWc : ∀ ω, Continuous fun t ↦ W t ω) {S : ℝ≥0}
    (hS : S ≤ T) (hX : Measurable[ℱ 0] (X 0)) (ha : IsStronglyPredictable ℱ a)
    (hai : ∀ᵐ ω ∂μ, IntegrableOn (fun s ↦ a s ω) (Ioc 0 T) timeMeasure)
    (hσ : MemLp (Function.uncurry σ) 2 (trimMeasureT (μ := μ) T ℱ))
    (hXc : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ X t ω) (Icc 0 S))
    (h : ∀ t ≤ S, X t =ᵐ[μ] fun ω ↦ X 0 ω + ∫ s in Ioc 0 t, a s ω ∂timeMeasure
      + (FilteredIto.CommonProcessGeneral.itoProcessCLM hW T t (hσ.toLp _) : Ω → ℝ) ω) :
    HasItoDifferential (IsBrownianFamily.singleton hW).nullAugmentation S X a fun _ ↦ σ := by
  let N := itoContinuousMod T hW.measurable_eval (hσ.toLp _)
  have hN {t : ℝ≥0} (ht : t ≤ T) := itoContinuousMod_modification hW T hW.measurable_eval hWc
    (hσ.toLp _) ht
  have hN0 : ∀ᵐ ω ∂μ, N 0 ω = 0 := by
    have h1 := hN zero_le
    rw [FilteredIto.CommonProcessGeneral.itoProcessCLM_zero_time] at h1
    filter_upwards [h1, Lp.coeFn_zero ℝ 2 μ] with ω h2 h3 using h2.trans h3
  -- the process of the equation, started exactly at `X_0`
  let Y (t : ℝ≥0) (ω : Ω) : ℝ := X 0 ω + ∫ s in Ioc 0 t, a s ω ∂timeMeasure + (N t ω - N 0 ω)
  have hY0 : Y 0 = X 0 := funext fun ω ↦ by simp [Y]
  have hY : HasItoDifferential (IsBrownianFamily.singleton hW).nullAugmentation T Y a
      fun _ ↦ σ := by
    refine (hasItoDifferential_iff_itoContinuousMod hW hWc (by rw [hY0]; exact hX) ha hai hσ).mpr ?_
    filter_upwards [hN0] with ω h1 t _
    rw [hY0]
    show X 0 ω + ∫ s in Ioc 0 t, a s ω ∂timeMeasure + (N t ω - N 0 ω)
      = X 0 ω + ∫ s in Ioc 0 t, a s ω ∂timeMeasure + N t ω
    rw [h1, sub_zero]
  have hYS := hY.mono_horizon (fun _ ↦ hWc) hS
  refine hYS.congr (FilteredIto.ae_forall_eq_of_continuousOn S (hYS.ae_continuousOn fun _ ↦ hWc) hXc
    fun t ht ↦ ?_) (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl)
    fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl
  filter_upwards [h t ht, hN (ht.trans hS), hN0] with ω h1 h2 h3
  show X 0 ω + ∫ s in Ioc 0 t, a s ω ∂timeMeasure + (N t ω - N 0 ω) = X t ω
  rw [h1, h3, sub_zero]
  exact congrArg (X 0 ω + ∫ s in Ioc 0 t, a s ω ∂timeMeasure + ·) h2

/-- **A process without drift at a fixed date.** If `dX = σ dW` on `[0, T]` with `σ` in
`L²(dt ⊗ μ)`, then `X_t = X_0 + (σ ● W)_t` almost surely, for each `t ≤ T`, with the class of `σ`
and the `L²` Itô integral. -/
theorem HasItoDifferential.ae_eq_add_itoProcessCLM {W X σ : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownian W ℱ μ) (hWc : ∀ ω, Continuous fun t ↦ W t ω)
    (h : HasItoDifferential (IsBrownianFamily.singleton hW).nullAugmentation T X (fun _ _ ↦ 0)
      fun _ ↦ σ)
    (hX : Measurable[ℱ 0] (X 0)) (hσ : MemLp (Function.uncurry σ) 2 (trimMeasureT (μ := μ) T ℱ))
    {t : ℝ≥0} (ht : t ≤ T) :
    X t =ᵐ[μ] fun ω ↦ X 0 ω
      + (FilteredIto.CommonProcessGeneral.itoProcessCLM hW T t (hσ.toLp _) : Ω → ℝ) ω := by
  filter_upwards [(hasItoDifferential_iff_itoContinuousMod hW hWc hX IsStronglyPredictable.const
      (ae_of_all _ fun _ ↦ integrableOn_zero) hσ).mp h,
    itoContinuousMod_modification hW T hW.measurable_eval hWc (hσ.toLp _) ht] with ω h1 h2
  rw [h1 t ht, ← h2, integral_zero, add_zero]

end Differential

end MathFinLib
