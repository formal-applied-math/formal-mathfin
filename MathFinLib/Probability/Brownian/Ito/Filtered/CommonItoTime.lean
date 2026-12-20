/-
Copyright (c) 2026 Granville Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Granville Gu
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonItoFormula
public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonHorizon
public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonLift
public import MathFinLib.Probability.Brownian.Ito.AdaptedDrift
public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonPredictableProcess

/-!
# Itô's formula at all times, at random times and for stopped processes

The terminal-time formula `CommonIto.ito_formula` is transported to every `t ≤ T` through the
cross-horizon identity of `CommonHorizon`: an Itô process on `[0, T]` restricts to an Itô
process on `[0, t]` with restricted kernels, and the horizon-`t` integrals of the restricted
kernels are the horizon-`T` continuous Itô processes at time `t`. Continuity in `t` then gives
the formula simultaneously for all `t ≤ T`, hence at random times and for stopped processes.
Enlarging the filtration preserves the Itô decomposition whenever the drivers are Brownian
in both filtrations.

## Main results

* `ItoProcFrom.ofCoefficients`
* `ItoProcFrom.lift`
* `ito_formula_all_from`
* `ito_formula_all`
* `ito_formula_random_time`
* `ito_formula_stopped`

## References

* [I. Karatzas and S. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991]

## Tags

Brownian motion, stochastic integration, MSC 60H05
-/

@[expose] public section

noncomputable section
namespace MathFinLib.FilteredIto
namespace CommonIto

open MeasureTheory ProbabilityTheory Filter Topology
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.CommonL2
      MathFinLib.FilteredIto.CommonPredictable MathFinLib.FilteredIto.CommonIntegral
  MathFinLib.FilteredIto.CommonProcess MathFinLib.FilteredIto.CommonProcessGeneral
        MathFinLib.FilteredIto.CommonContinuous
  MathFinLib.FilteredIto.CommonLocality MathFinLib.FilteredIto.CommonStopping
        MathFinLib.FilteredIto.CommonRiemann MathFinLib.FilteredIto.CommonCovariation
  MathFinLib.FilteredIto.CommonHorizon
open MathFinLib (unifPart)
open scoped NNReal ENNReal

local notation "leb" => MathFinLib.ItoIntegralL2.timeMeasure

/-- Drift primitives of continuous paths are continuous. -/
lemma continuousOn_primitive {T : ℝ≥0} {g : ℝ≥0 → ℝ} (hg : ContinuousOn g (Set.Icc 0 T)) :
    ContinuousOn (fun t ↦ ∫ s in Set.Ioc 0 t, g s ∂leb) (Set.Icc 0 T) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hgI := integrableOn_of_continuousOn hg
  have hlip : ∀ x ∈ Set.Icc (0 : ℝ≥0) T, ∀ y ∈ Set.Icc (0 : ℝ≥0) T, x ≤ y →
      |∫ s in Set.Ioc 0 y, g s ∂leb - ∫ s in Set.Ioc 0 x, g s ∂leb| ≤ C * ((y : ℝ) - x) := by
    intro x _ y hy hxy
    rw [setIntegral_Ioc_sub hgI hxy hy.2, ← Real.norm_eq_abs]
    have hfin : leb (Set.Ioc x y) < ∞ := by
      rw [MathFinLib.ItoIntegralL2.timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top
    refine (norm_setIntegral_le_of_norm_le_const (C := C) hfin fun s hs => ?_).trans
      (le_of_eq ?_)
    · exact hC s ⟨zero_le, hs.2.trans hy.2⟩
    · rw [measureReal_def, MathFinLib.ItoIntegralL2.timeMeasure_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hxy))]
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le⟩)
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  refine ⟨ε / (C + 1), by positivity, fun y hy hxy => ?_⟩
  rw [Real.dist_eq]
  rw [NNReal.dist_eq] at hxy
  have hlt : C * |(y : ℝ) - x| < ε := by
    calc C * |(y : ℝ) - x| ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hxy.le hC0
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith
  rcases le_total x y with h | h
  · have := hlip x hx y hy h
    rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h))] at hlt
    linarith
  · have := hlip y hy x hx h
    rw [abs_sub_comm] at this
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h))] at hlt
    linarith

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}

lemma contProcess_mono {t T : ℝ≥0} (htT : t ≤ T) {h : ℝ≥0 → Ω → ℝ}
    (hh : ContProcess ℱ μ T h) : ContProcess ℱ μ t h where
  adapted := hh.adapted
  pred := hh.pred
  cont := by
    filter_upwards [hh.cont] with ω hω
    exact hω.mono (Set.Icc_subset_Icc le_rfl htT)

variable [IsProbabilityMeasure μ]

lemma restrictKernel_mulKernel {s T : ℝ≥0} (hsT : s ≤ T) {w : ℝ≥0 → Ω → ℝ}
    (hwP : Measurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ w p.1 p.2)) {C : ℝ}
    (hC : ∀ t ω, |w t ω| ≤ C) (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    restrictKernel hsT (mulKernel T hwP hC φ) = mulKernel s hwP hC (restrictKernel hsT φ) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_restrictKernel hsT (mulKernel T hwP hC φ),
    ae_mono (trimMeasureT_mono hsT) (coeFn_mulKernel T hwP hC φ),
    coeFn_mulKernel s hwP hC (restrictKernel hsT φ), coeFn_restrictKernel hsT φ]
    with p h1 h2 h3 h4
  rw [h1, h2, h3, h4]

/-- Construct the Itô state `y + ∫ a ds + ∑ⱼ ∫ bⱼ dBⱼ` from a time-zero measurable random
initial state, continuous adapted drift rates and continuous representatives of predictable
square-integrable diffusion kernels. -/
theorem ItoProcFrom.ofCoefficients {ι : Type*} {hB : IsBrownianFamily B ℱ μ} {T : ℝ≥0}
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {y : ι → Ω → ℝ}
    (hy : ∀ i, Measurable[ℱ 0] (y i)) {a : ι → ℝ≥0 → Ω → ℝ}
    (ha : ∀ i, StronglyAdapted ℱ (a i)) (haCont : ∀ i ω, Continuous fun t ↦ a i t ω)
    {b : ι → J → ℝ≥0 → Ω → ℝ} (hb : ∀ i j, ContProcess ℱ μ T (b i j))
    {φ : ι → J → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)}
    (hφ : ∀ i j, ⇑(φ i j) =ᵐ[trimMeasureT (μ := μ) T ℱ] fun p ↦ b i j p.1 p.2) :
    ItoProcFrom hB T
      (fun i t ω ↦ y i ω + AdaptedDrift.driftPath (a i) t ω + itoFamilyMod hB T (φ i) t ω)
      y a b φ := by
  refine ⟨fun i ↦ ?_, ae_of_all _ fun ω i ↦ (haCont i ω).continuousOn, hb, hφ,
    ae_of_all _ fun _ _ _ _ ↦ rfl⟩
  have hyP : IsStronglyPredictable ℱ (fun _ ↦ y i) :=
    StronglyAdapted.isStronglyPredictable_of_leftContinuous
      (fun t ↦ (hy i).stronglyMeasurable.mono (ℱ.mono (zero_le (a := t))))
      (fun _ _ ↦ continuousWithinAt_const)
  have driftCont (ω : Ω) : Continuous fun t ↦ AdaptedDrift.driftPath (a i) t ω := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    exact (continuousOn_primitive (T := t + 1) (haCont i ω).continuousOn).continuousAt
      (mem_of_superset (Iio_mem_nhds (lt_add_one t)) fun s hs ↦ ⟨zero_le, hs.le⟩)
  have hDriftP : IsStronglyPredictable ℱ (AdaptedDrift.driftPath (a i)) :=
    StronglyAdapted.isStronglyPredictable_of_leftContinuous
      (AdaptedDrift.stronglyAdapted_driftPath_of_continuous (ha i) (haCont i))
      fun ω _ ↦ (driftCont ω).continuousWithinAt
  have hNoiseP : IsStronglyPredictable ℱ (itoFamilyMod hB T (φ i)) :=
    Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
      itoContinuousMod_isStronglyPredictable (hB.filtered j) T (hB.filtered j).measurable_eval
        (hBc j) (φ i j)
  have hPred : IsStronglyPredictable ℱ (fun t ω ↦
      y i ω + AdaptedDrift.driftPath (a i) t ω + itoFamilyMod hB T (φ i) t ω) :=
    (hyP.add hDriftP).add hNoiseP
  refine ⟨fun t ↦ (hPred.stronglyAdapted t).measurable, hPred.measurable, ?_⟩
  filter_upwards [itoFamilyMod_continuousOn hB hBc T (φ i)] with ω hω
  exact (continuousOn_const.add (driftCont ω).continuousOn).add hω

/-- An Itô decomposition on a smaller filtration remains valid on a larger filtration on
which the same family still consists of Brownian drivers. The kernels lift isometrically. -/
theorem ItoProcFrom.lift {ι : Type*} [Countable ι] {ℱ' : Filtration ℝ≥0 mΩ}
    {hB : IsBrownianFamily B ℱ μ} {T : ℝ≥0} {Y : ι → ℝ≥0 → Ω → ℝ} {y : ι → Ω → ℝ}
    {a : ι → ℝ≥0 → Ω → ℝ} {b : ι → J → ℝ≥0 → Ω → ℝ}
    {φ : ι → J → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)}
    (hY : ItoProcFrom hB T Y y a b φ) (hle : ∀ t, ℱ t ≤ ℱ' t)
    (hB' : IsBrownianFamily B ℱ' μ) (hBc : ∀ j ω, Continuous fun u : ℝ≥0 ↦ B j u ω) :
    ItoProcFrom hB' T Y y a b (fun i j ↦ CommonLift.lpLift hle T (φ i j)) := by
  have contLift {Z : ℝ≥0 → Ω → ℝ} (hZ : ContProcess ℱ μ T Z) : ContProcess ℱ' μ T Z :=
    ⟨fun t ↦ (hZ.adapted t).mono (hle t) le_rfl,
      hZ.pred.mono (CommonLift.predictable_le hle) le_rfl, hZ.cont⟩
  refine ⟨fun i ↦ contLift (hY.proc i), hY.drift, fun i j ↦ contLift (hY.diff i j),
    fun i j ↦ (CommonLift.coeFn_lpLift hle T (φ i j)).trans (CommonLift.ae_lift hle T
      (Lp.stronglyMeasurable (φ i j)) (hY.diff i j).pred.stronglyMeasurable (hY.ker i j)), ?_⟩
  have h := ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
    CommonLift.continuousMod_commutes hle (hB.filtered j) (hB'.filtered j) (hBc j) T (φ i j)
  filter_upwards [hY.eq, h] with ω hYω hω i t ht
  rw [hYω i t ht]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ (hω i j t ht).symm

/-- An Itô process on `[0, T]` restricts to an Itô process on `[0, t]`. -/
lemma ItoProcFrom.restrict {ι : Type*} [Countable ι] {hB : IsBrownianFamily B ℱ μ} {T : ℝ≥0}
    {Y : ι → ℝ≥0 → Ω → ℝ} {y : ι → Ω → ℝ} {a : ι → ℝ≥0 → Ω → ℝ} {b : ι → J → ℝ≥0 → Ω → ℝ}
    {φ : ι → J → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)} (hY : ItoProcFrom hB T Y y a b φ)
    (hBc : ∀ j ω, Continuous fun u : ℝ≥0 ↦ B j u ω) {t : ℝ≥0} (htT : t ≤ T) :
    ItoProcFrom hB t Y y a b (fun i j ↦ restrictKernel htT (φ i j)) where
  proc i := contProcess_mono htT (hY.proc i)
  drift := by
    filter_upwards [hY.drift] with ω hω i
    exact (hω i).mono (Set.Icc_subset_Icc le_rfl htT)
  diff i j := contProcess_mono htT (hY.diff i j)
  ker i j := (coeFn_restrictKernel htT (φ i j)).trans
    (ae_mono (trimMeasureT_mono htT) (hY.ker i j))
  eq := by
    have h1 := ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun m ↦
      itoContinuousMod_restrictKernel (hB.filtered m) (hBc m) htT (φ i m)
    filter_upwards [hY.eq, h1] with ω hω e1 i s hs
    rw [hω i s (hs.trans htT)]
    congr 1
    exact (Finset.sum_congr rfl fun m _ ↦ e1 i m s hs).symm

lemma ItoProc.restrict {ι : Type*} [Countable ι] {hB : IsBrownianFamily B ℱ μ} {T : ℝ≥0}
    {Y : ι → ℝ≥0 → Ω → ℝ} {y : ι → ℝ} {a : ι → ℝ≥0 → Ω → ℝ} {b : ι → J → ℝ≥0 → Ω → ℝ}
    {φ : ι → J → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)} (hY : ItoProc hB T Y y a b φ)
    (hBc : ∀ j ω, Continuous fun u : ℝ≥0 ↦ B j u ω) {t : ℝ≥0} (htT : t ≤ T) :
    ItoProc hB t Y y a b (fun i j ↦ restrictKernel htT (φ i j)) := by
  have h := hY.toFrom.restrict hBc htT
  exact ⟨h.proc, h.drift, h.diff, h.ker, h.eq⟩

/-- Itô's formula at a fixed time `t ≤ T` from a random start, with the stochastic integrals
written as the horizon-`T` continuous Itô processes at time `t`. -/
theorem ito_formula_at_from {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hB : IsBrownianFamily B ℱ μ) (hBc : ∀ j ω, Continuous fun u : ℝ≥0 ↦ B j u ω)
    {T : ℝ≥0} {Y : ι → ℝ≥0 → Ω → ℝ} {y : ι → Ω → ℝ} {a : ι → ℝ≥0 → Ω → ℝ}
    {b : ι → J → ℝ≥0 → Ω → ℝ} {φ : ι → J → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)}
    (hY : ItoProcFrom hB T Y y a b φ) {f : (ι → ℝ) → ℝ} {C₁ C₂ : ℝ} (hf : ItoTest f C₁ C₂)
    {t : ℝ≥0} (htT : t ≤ T) :
    ∀ᵐ ω ∂μ, f (fun i ↦ Y i t ω) = f (fun i ↦ y i ω)
      + ∫ s in Set.Ioc 0 t, (∑ i, pd f i (fun l ↦ Y l s ω) * a i s ω
          + (1 / 2) * ∑ i, ∑ k, pd2 f i k (fun l ↦ Y l s ω)
              * ∑ m, b i m s ω * b k m s ω) ∂leb
      + ∑ i, ∑ m, itoContinuousMod T (hB.filtered m).measurable_eval (mulKernel T
          (goodProcess_pd hY.proc hf i).pred (goodProcess_pd hY.proc hf i).bdd (φ i m)) t ω := by
  have hY' := hY.restrict hBc htT
  have key := ito_formula_from hB hBc hY' hf
  have hI : ∀ i m, ∀ᵐ ω ∂μ, itoIntegralCLMT (hB.filtered m) t (mulKernel t
      (goodProcess_pd hY'.proc hf i).pred (goodProcess_pd hY'.proc hf i).bdd
        (restrictKernel htT (φ i m))) ω
      = itoContinuousMod T (hB.filtered m).measurable_eval (mulKernel T
          (goodProcess_pd hY.proc hf i).pred (goodProcess_pd hY.proc hf i).bdd (φ i m)) t ω := by
    intro i m
    rw [← restrictKernel_mulKernel htT,
      itoIntegralCLMT_restrictKernel (hB.filtered m) htT (hB.filtered m).measurable_eval]
    filter_upwards [itoContinuousMod_modification (hB.filtered m) T (hB.filtered m).measurable_eval
      (hBc m) (mulKernel T (goodProcess_pd hY.proc hf i).pred (goodProcess_pd hY.proc hf i).bdd
        (φ i m)) htT] with ω hω
    exact hω.symm
  filter_upwards [key, ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (hI i)] with ω hω e1
  rw [hω, Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ e1 i m]

/-- **Itô's formula at a fixed time `t ≤ T`**, with the stochastic integrals written as the
horizon-`T` continuous Itô processes at time `t`. -/
theorem ito_formula_at {ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq J]
    (hB : IsBrownianFamily B ℱ μ) (hBc : ∀ j ω, Continuous fun u : ℝ≥0 ↦ B j u ω)
    {T : ℝ≥0} {Y : ι → ℝ≥0 → Ω → ℝ} {y : ι → ℝ} {a : ι → ℝ≥0 → Ω → ℝ}
    {b : ι → J → ℝ≥0 → Ω → ℝ} {φ : ι → J → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)}
    (hY : ItoProc hB T Y y a b φ) {f : (ι → ℝ) → ℝ} {C₁ C₂ : ℝ} (hf : ItoTest f C₁ C₂)
    {t : ℝ≥0} (htT : t ≤ T) :
    ∀ᵐ ω ∂μ, f (fun i ↦ Y i t ω) = f y
      + ∫ s in Set.Ioc 0 t, (∑ i, pd f i (fun l ↦ Y l s ω) * a i s ω
          + (1 / 2) * ∑ i, ∑ k, pd2 f i k (fun l ↦ Y l s ω)
              * ∑ m, b i m s ω * b k m s ω) ∂leb
      + ∑ i, ∑ m, itoContinuousMod T (hB.filtered m).measurable_eval (mulKernel T
          (goodProcess_pd hY.proc hf i).pred (goodProcess_pd hY.proc hf i).bdd (φ i m)) t ω :=
  ito_formula_at_from hB hBc hY.toFrom hf htT

/-- **Itô's formula, from a random start, simultaneously for all `t ≤ T`.** -/
theorem ito_formula_all_from {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hB : IsBrownianFamily B ℱ μ) (hBc : ∀ j ω, Continuous fun u : ℝ≥0 ↦ B j u ω)
    {T : ℝ≥0} {Y : ι → ℝ≥0 → Ω → ℝ} {y : ι → Ω → ℝ} {a : ι → ℝ≥0 → Ω → ℝ}
    {b : ι → J → ℝ≥0 → Ω → ℝ} {φ : ι → J → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)}
    (hY : ItoProcFrom hB T Y y a b φ) {f : (ι → ℝ) → ℝ} {C₁ C₂ : ℝ} (hf : ItoTest f C₁ C₂) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, f (fun i ↦ Y i t ω) = f (fun i ↦ y i ω)
      + ∫ s in Set.Ioc 0 t, (∑ i, pd f i (fun l ↦ Y l s ω) * a i s ω
          + (1 / 2) * ∑ i, ∑ k, pd2 f i k (fun l ↦ Y l s ω)
              * ∑ m, b i m s ω * b k m s ω) ∂leb
      + ∑ i, ∑ m, itoContinuousMod T (hB.filtered m).measurable_eval (mulKernel T
          (goodProcess_pd hY.proc hf i).pred (goodProcess_pd hY.proc hf i).bdd (φ i m)) t ω := by
  refine MathFinLib.FilteredIto.ae_forall_eq_of_continuousOn _ (X := fun t ω ↦ f (fun i ↦ Y i t ω))
    (Y := fun t ω ↦ f (fun i ↦ y i ω) + ∫ s in Set.Ioc 0 t, (∑ i, pd f i (fun l ↦ Y l s ω) * a i s ω
          + (1 / 2) * ∑ i, ∑ k, pd2 f i k (fun l ↦ Y l s ω)
              * ∑ m, b i m s ω * b k m s ω) ∂leb
      + ∑ i, ∑ m, itoContinuousMod T (hB.filtered m).measurable_eval (mulKernel T
          (goodProcess_pd hY.proc hf i).pred (goodProcess_pd hY.proc hf i).bdd (φ i m)) t ω) ?_ ?_
    fun t ht ↦ ito_formula_at_from hB hBc hY hf ht
  · have h := ae_all_iff.mpr fun i ↦ (hY.proc i).cont
    filter_upwards [h] with ω hω
    exact hf.contDiff.continuous.comp_continuousOn (continuousOn_pi.mpr hω)
  · have hYc := ae_all_iff.mpr fun i ↦ (hY.proc i).cont
    have hbc := ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun m ↦ (hY.diff i m).cont
    have hM := ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun m ↦
      itoContinuousMod_continuousOn (hB.filtered m) T (hB.filtered m).measurable_eval (hBc m)
        (mulKernel T (goodProcess_pd hY.proc hf i).pred (goodProcess_pd hY.proc hf i).bdd (φ i m))
    filter_upwards [hY.drift, hYc, hbc, hM] with ω ha hY' hb hM'
    have hYv : ContinuousOn (fun t l ↦ Y l t ω) (Set.Icc 0 T) := continuousOn_pi.mpr hY'
    have hg : ContinuousOn (fun s ↦ (∑ i, pd f i (fun l ↦ Y l s ω) * a i s ω
          + (1 / 2) * ∑ i, ∑ k, pd2 f i k (fun l ↦ Y l s ω)
              * ∑ m, b i m s ω * b k m s ω)) (Set.Icc 0 T) :=
      (continuousOn_finsetSum _ fun i _ ↦
        ((hf.continuous_pd i).comp_continuousOn hYv).mul (ha i)).add
      (continuousOn_const.mul (continuousOn_finsetSum _ fun i _ ↦
        continuousOn_finsetSum _ fun k _ ↦
          ((hf.continuous_pd2 i k).comp_continuousOn hYv).mul
            (continuousOn_finsetSum _ fun m _ ↦ (hb i m).mul (hb k m))))
    exact (continuousOn_const.add (continuousOn_primitive hg)).add
      (continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun m _ ↦ hM' i m)

/-- **Itô's formula, simultaneously for all `t ≤ T`.** -/
theorem ito_formula_all {ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq J]
    (hB : IsBrownianFamily B ℱ μ) (hBc : ∀ j ω, Continuous fun u : ℝ≥0 ↦ B j u ω)
    {T : ℝ≥0} {Y : ι → ℝ≥0 → Ω → ℝ} {y : ι → ℝ} {a : ι → ℝ≥0 → Ω → ℝ}
    {b : ι → J → ℝ≥0 → Ω → ℝ} {φ : ι → J → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)}
    (hY : ItoProc hB T Y y a b φ) {f : (ι → ℝ) → ℝ} {C₁ C₂ : ℝ} (hf : ItoTest f C₁ C₂) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, f (fun i ↦ Y i t ω) = f y
      + ∫ s in Set.Ioc 0 t, (∑ i, pd f i (fun l ↦ Y l s ω) * a i s ω
          + (1 / 2) * ∑ i, ∑ k, pd2 f i k (fun l ↦ Y l s ω)
              * ∑ m, b i m s ω * b k m s ω) ∂leb
      + ∑ i, ∑ m, itoContinuousMod T (hB.filtered m).measurable_eval (mulKernel T
          (goodProcess_pd hY.proc hf i).pred (goodProcess_pd hY.proc hf i).bdd (φ i m)) t ω :=
  ito_formula_all_from hB hBc hY.toFrom hf

/-- Itô's formula from a random start, evaluated at any random time `τ ≤ T`. -/
theorem ito_formula_random_time_from {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hB : IsBrownianFamily B ℱ μ) (hBc : ∀ j ω, Continuous fun u : ℝ≥0 ↦ B j u ω)
    {T : ℝ≥0} {Y : ι → ℝ≥0 → Ω → ℝ} {y : ι → Ω → ℝ} {a : ι → ℝ≥0 → Ω → ℝ}
    {b : ι → J → ℝ≥0 → Ω → ℝ} {φ : ι → J → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)}
    (hY : ItoProcFrom hB T Y y a b φ) {f : (ι → ℝ) → ℝ} {C₁ C₂ : ℝ} (hf : ItoTest f C₁ C₂)
    {τ : Ω → ℝ≥0} (hτ : ∀ ω, τ ω ≤ T) :
    ∀ᵐ ω ∂μ, f (fun i ↦ Y i (τ ω) ω) = f (fun i ↦ y i ω)
      + ∫ s in Set.Ioc 0 (τ ω), (∑ i, pd f i (fun l ↦ Y l s ω) * a i s ω
          + (1 / 2) * ∑ i, ∑ k, pd2 f i k (fun l ↦ Y l s ω)
              * ∑ m, b i m s ω * b k m s ω) ∂leb
      + ∑ i, ∑ m, itoContinuousMod T (hB.filtered m).measurable_eval (mulKernel T
          (goodProcess_pd hY.proc hf i).pred (goodProcess_pd hY.proc hf i).bdd (φ i m))
          (τ ω) ω := by
  filter_upwards [ito_formula_all_from hB hBc hY hf] with ω hω
  exact hω (τ ω) (hτ ω)

/-- **Itô's formula at a random time** `τ ≤ T` (no stopping property is needed). -/
theorem ito_formula_random_time {ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq J]
    (hB : IsBrownianFamily B ℱ μ) (hBc : ∀ j ω, Continuous fun u : ℝ≥0 ↦ B j u ω)
    {T : ℝ≥0} {Y : ι → ℝ≥0 → Ω → ℝ} {y : ι → ℝ} {a : ι → ℝ≥0 → Ω → ℝ}
    {b : ι → J → ℝ≥0 → Ω → ℝ} {φ : ι → J → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)}
    (hY : ItoProc hB T Y y a b φ) {f : (ι → ℝ) → ℝ} {C₁ C₂ : ℝ} (hf : ItoTest f C₁ C₂)
    {τ : Ω → ℝ≥0} (hτ : ∀ ω, τ ω ≤ T) :
    ∀ᵐ ω ∂μ, f (fun i ↦ Y i (τ ω) ω) = f y
      + ∫ s in Set.Ioc 0 (τ ω), (∑ i, pd f i (fun l ↦ Y l s ω) * a i s ω
          + (1 / 2) * ∑ i, ∑ k, pd2 f i k (fun l ↦ Y l s ω)
              * ∑ m, b i m s ω * b k m s ω) ∂leb
      + ∑ i, ∑ m, itoContinuousMod T (hB.filtered m).measurable_eval (mulKernel T
          (goodProcess_pd hY.proc hf i).pred (goodProcess_pd hY.proc hf i).bdd (φ i m))
          (τ ω) ω :=
  ito_formula_random_time_from hB hBc hY.toFrom hf hτ

/-- Itô's formula from a random start for a process stopped at `τ`. The stochastic terms
are the continuous Itô processes of the kernels `𝟙_{s ≤ τ}·∂ᵢf(Y)·bⁱʲ`. -/
theorem ito_formula_stopped_from {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hB : IsBrownianFamily B ℱ μ) (hBc : ∀ j ω, Continuous fun u : ℝ≥0 ↦ B j u ω)
    {T : ℝ≥0} {Y : ι → ℝ≥0 → Ω → ℝ} {y : ι → Ω → ℝ} {a : ι → ℝ≥0 → Ω → ℝ}
    {b : ι → J → ℝ≥0 → Ω → ℝ} {φ : ι → J → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)}
    (hY : ItoProcFrom hB T Y y a b φ) {f : (ι → ℝ) → ℝ} {C₁ C₂ : ℝ} (hf : ItoTest f C₁ C₂)
    {τ : Ω → ℝ≥0} (hτ : IsStop ℱ τ) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, f (fun i ↦ Y i (min t (τ ω)) ω) = f (fun i ↦ y i ω)
      + ∫ s in Set.Ioc 0 (min t (τ ω)), (∑ i, pd f i (fun l ↦ Y l s ω) * a i s ω
          + (1 / 2) * ∑ i, ∑ k, pd2 f i k (fun l ↦ Y l s ω)
              * ∑ m, b i m s ω * b k m s ω) ∂leb
      + ∑ i, ∑ m, itoContinuousMod T (hB.filtered m).measurable_eval (stopKernel T hτ (mulKernel T
          (goodProcess_pd hY.proc hf i).pred (goodProcess_pd hY.proc hf i).bdd (φ i m))) t ω := by
  have hI := ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun m ↦
    itoContinuousMod_stopKernel (hB.filtered m) T (hB.filtered m).measurable_eval (hBc m) hτ
      (mulKernel T (goodProcess_pd hY.proc hf i).pred (goodProcess_pd hY.proc hf i).bdd (φ i m))
  filter_upwards [ito_formula_all_from hB hBc hY hf, hI] with ω hω e1 t ht
  rw [hω (min t (τ ω)) ((min_le_left _ _).trans ht),
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ e1 i m t ht]

/-- **Itô's formula for the stopped process** `Y_{t ∧ τ}`, `τ` a stopping time: the
stochastic part is the continuous Itô process of the stopped kernels `𝟙_{s ≤ τ}·∂ᵢf(Y)·bⁱʲ`,
simultaneously for all `t ≤ T`. -/
theorem ito_formula_stopped {ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq J]
    (hB : IsBrownianFamily B ℱ μ) (hBc : ∀ j ω, Continuous fun u : ℝ≥0 ↦ B j u ω)
    {T : ℝ≥0} {Y : ι → ℝ≥0 → Ω → ℝ} {y : ι → ℝ} {a : ι → ℝ≥0 → Ω → ℝ}
    {b : ι → J → ℝ≥0 → Ω → ℝ} {φ : ι → J → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)}
    (hY : ItoProc hB T Y y a b φ) {f : (ι → ℝ) → ℝ} {C₁ C₂ : ℝ} (hf : ItoTest f C₁ C₂)
    {τ : Ω → ℝ≥0} (hτ : IsStop ℱ τ) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, f (fun i ↦ Y i (min t (τ ω)) ω) = f y
      + ∫ s in Set.Ioc 0 (min t (τ ω)), (∑ i, pd f i (fun l ↦ Y l s ω) * a i s ω
          + (1 / 2) * ∑ i, ∑ k, pd2 f i k (fun l ↦ Y l s ω)
              * ∑ m, b i m s ω * b k m s ω) ∂leb
      + ∑ i, ∑ m, itoContinuousMod T (hB.filtered m).measurable_eval (stopKernel T hτ (mulKernel T
          (goodProcess_pd hY.proc hf i).pred (goodProcess_pd hY.proc hf i).bdd (φ i m))) t ω :=
  ito_formula_stopped_from hB hBc hY.toFrom hf hτ

end CommonIto
end MathFinLib.FilteredIto
