/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonStopping
public import MathFinLib.Probability.Brownian.ExitTime
public import MathFinLib.Probability.Martingales.MartingaleFrozen
public import MathFinLib.Probability.Martingales.StoppedProcessPaths
public import Mathlib.MeasureTheory.Function.Floor
public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonPredictableProcess

/-!
# Predictable Brownian integration under pathwise square integrability

The energy of the integrand `σ` is `A_t = ∫₀ᵗ σ² ds`. On a finite horizon where each path has
finite energy, `A` is continuous and adapted. Stopping at successively higher energy levels
gives predictable kernels in the original `L²` domain. The stopped-integral identity makes
the continuous integrals agree before their respective stopping times. At each time the local
integral reads the integral at a level above the energy already used, yielding a predictable
process with almost surely continuous paths.

## Main definitions

* `PathwiseSquareIntegrable`
* `energy`, `energyStop`
* `energyKernel`, `localItoMod`

## Main results

* `isStop_energyStop`
* `localItoMod_eq_continuousMod`, `localItoMod_eq_until`
* `localItoMod_continuousOn`, `localItoMod_isStronglyPredictable`
* `martingale_stoppedLocalItoMod`

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  §3.2.D
* [Revuz and Yor, *Continuous Martingales and Brownian Motion*][RevuzYor], Proposition IV.2.13

## Tags

Itô integral, localisation, predictable integrands, Brownian motion, MSC 60H05, MSC 60G44
-/

@[expose] public section

noncomputable section
namespace MathFinLib.FilteredIto.LocalIto

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.FilteredIto.CommonPredictable MathFinLib.FilteredIto.CommonStopping
  MathFinLib.FilteredIto.CommonContinuous
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_singleton)
open MathFinLib.LocalisationInMeasure (measurable_apply_countable)
open scoped NNReal ENNReal Topology

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B σ : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

/-- A predictable process with finite time integral of its square on every path on `[0,T]`. -/
structure PathwiseSquareIntegrable (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0)
    (σ : ℝ≥0 → Ω → ℝ) : Prop where
  predictable : IsStronglyPredictable ℱ σ
  integrable_sq : ∀ ω, Integrable (fun s ↦ σ s ω ^ 2) (timeMeasureT T)

/-- Every continuous adapted process has finite pathwise energy on a finite horizon. -/
theorem PathwiseSquareIntegrable.ofContinuous (hσ : StronglyAdapted ℱ σ)
    (hCont : ∀ ω, Continuous fun t ↦ σ t ω) : PathwiseSquareIntegrable ℱ T σ where
  predictable := StronglyAdapted.isStronglyPredictable_of_leftContinuous hσ
    (fun ω _ ↦ (hCont ω).continuousWithinAt)
  integrable_sq ω := ((hCont ω).pow 2).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set
    Ioc_subset_Icc_self

/-- Multiplication by a bounded predictable process preserves pathwise square integrability. -/
theorem PathwiseSquareIntegrable.bdd_mul (hσ : PathwiseSquareIntegrable ℱ T σ)
    {w : ℝ≥0 → Ω → ℝ} (hw : IsStronglyPredictable ℱ w)
    {C : ℝ} (hC : ∀ t ω, |w t ω| ≤ C) :
    PathwiseSquareIntegrable ℱ T (fun t ω ↦ w t ω * σ t ω) where
  predictable := hw.mul hσ.predictable
  integrable_sq ω := by
    have hP := (hw.mul hσ.predictable).mono ℱ.predictable_le_prod
    refine ((hσ.integrable_sq ω).const_mul (C ^ 2)).mono'
      (((hP.comp_measurable measurable_prodMk_right).pow 2).aestronglyMeasurable)
      (ae_of_all _ fun s ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
    exact mul_le_mul_of_nonneg_right
      (sq_le_sq.mpr ((hC s ω).trans (le_abs_self C))) (sq_nonneg (σ s ω))

/-- Energy accumulated by `σ` up to `t`, constant after the chosen horizon. -/
def energy (T : ℝ≥0) (σ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ s in Set.Iic t, σ s ω ^ 2 ∂(timeMeasureT T)

omit mΩ in
private lemma energy_eq (t : ℝ≥0) (ω : Ω) :
    energy T σ t ω = ∫ s in Set.Ioc 0 (min t T), σ s ω ^ 2 ∂timeMeasure := by
  have hband : Set.Iic t ∩ Set.Ioc 0 T = Set.Ioc 0 (min t T) := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc, le_min_iff]
    tauto
  rw [energy, timeMeasureT, Measure.restrict_restrict measurableSet_Iic, hband]

omit mΩ in
@[simp]
theorem energy_zero (ω : Ω) : energy T σ 0 ω = 0 := by
  rw [energy_eq, min_eq_left zero_le, Set.Ioc_self, setIntegral_empty]

theorem energy_monotone (hσ : PathwiseSquareIntegrable ℱ T σ) (ω : Ω) :
    Monotone fun t ↦ energy T σ t ω := by
  intro s t hst
  exact setIntegral_mono_set (hσ.integrable_sq ω).integrableOn
    (ae_of_all _ fun u ↦ sq_nonneg (σ u ω)) (ae_of_all _ fun _ h ↦ h.trans hst)

theorem energy_stronglyAdapted (hσ : PathwiseSquareIntegrable ℱ T σ) :
    StronglyAdapted ℱ (energy T σ) := by
  intro t
  let u := min t T
  have hProg := hσ.predictable.isStronglyProgressive u
  let : MeasurableSpace Ω := ℱ u
  have htime : Measurable (fun s : ℝ≥0 ↦ (⟨min s u, min_le_right s u⟩ : Set.Iic u)) :=
    (measurable_id.min measurable_const).subtype_mk
  have hjoint : StronglyMeasurable (fun p : Ω × ℝ≥0 ↦ σ (min p.2 u) p.1) :=
    hProg.comp_measurable ((htime.comp measurable_snd).prodMk measurable_fst)
  have hEq : energy T σ t = fun ω ↦ ∫ s in Set.Ioc 0 u, σ (min s u) ω ^ 2 ∂timeMeasure := by
    funext ω
    rw [energy_eq]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [min_eq_left hs.2]
  rw [hEq]
  exact (hjoint.pow 2).integral_prod_right |>.mono (ℱ.mono (min_le_left t T))

theorem energy_continuous (hσ : PathwiseSquareIntegrable ℱ T σ) (ω : Ω) :
    Continuous fun t ↦ energy T σ t ω := by
  have hEq : (fun t ↦ energy T σ t ω) =
      fun t ↦ ∫ s, (Set.Iic t).indicator (fun r ↦ σ r ω ^ 2) s ∂(timeMeasureT T) := by
    funext t
    rw [energy, integral_indicator measurableSet_Iic]
  rw [hEq, continuous_iff_continuousAt]
  intro t
  have hInt := hσ.integrable_sq ω
  refine continuousAt_of_dominated (bound := fun s ↦ σ s ω ^ 2)
    (Eventually.of_forall fun _ ↦ hInt.aestronglyMeasurable.indicator measurableSet_Iic) ?_ hInt ?_
  · exact Eventually.of_forall fun u ↦ ae_of_all _ fun s ↦
      (norm_indicator_le_norm_self _ _).trans_eq (Real.norm_of_nonneg (sq_nonneg (σ s ω)))
  · have hne : ∀ᵐ s ∂(timeMeasureT T), s ≠ t := by
      refine (ae_mono Measure.restrict_le_self) ?_
      change ∀ᵐ s ∂timeMeasure, s ≠ t
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_eq_eq_singleton] using timeMeasure_singleton t
    filter_upwards [hne] with s hst
    rcases lt_or_gt_of_ne hst with hlt | hgt
    · refine (continuousAt_congr ?_).mpr (continuousAt_const (y := σ s ω ^ 2))
      filter_upwards [Ioi_mem_nhds hlt] with u hu
      exact Set.indicator_of_mem hu.le _
    · refine (continuousAt_congr ?_).mpr (continuousAt_const (y := (0 : ℝ)))
      filter_upwards [Iio_mem_nhds hgt] with u hu
      exact Set.indicator_of_notMem (not_le.mpr hu) _

/-- First time the energy reaches `n + 1`, capped at `T`. -/
def energyStop (T : ℝ≥0) (σ : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ≥0 :=
  (min (T : WithTop ℝ≥0) (hittingAfter (energy T σ) (Set.Ici ((n : ℝ) + 1)) 0 ω)).untopA

omit mΩ in
private theorem coe_energyStop (n : ℕ) (ω : Ω) :
    (energyStop T σ n ω : WithTop ℝ≥0) =
      min (T : WithTop ℝ≥0) (hittingAfter (energy T σ) (Set.Ici ((n : ℝ) + 1)) 0 ω) :=
  coe_untopA_min _ _

omit mΩ in
theorem energyStop_le (n : ℕ) (ω : Ω) : energyStop T σ n ω ≤ T :=
  WithTop.coe_le_coe.mp ((coe_energyStop (T := T) (σ := σ) n ω).le.trans (min_le_left _ _))

theorem isStop_energyStop (hσ : PathwiseSquareIntegrable ℱ T σ) (n : ℕ) :
    IsStop ℱ (energyStop T σ n) := by
  have hHit := isStoppingTime_hittingAfter_of_isClosed
    (fun t ↦ (energy_stronglyAdapted hσ t).measurable) (energy_continuous hσ)
    (isClosed_Ici (a := (n : ℝ) + 1))
  exact isStop_cap hHit T

theorem le_energyStop_of_lt (hσ : PathwiseSquareIntegrable ℱ T σ) (n : ℕ)
    {t : ℝ≥0} (ht : t ≤ T) {ω : Ω} (h : energy T σ t ω < (n : ℝ) + 1) :
    t ≤ energyStop T σ n ω := by
  apply WithTop.coe_le_coe.mp
  rw [coe_energyStop, le_min_iff]
  refine ⟨WithTop.coe_le_coe.mpr ht, le_of_not_ge fun hHit ↦ ?_⟩
  obtain ⟨s, hs, hsEnergy⟩ := (hittingAfter_le_iff_of_isClosed isClosed_Ici
    (energy_continuous hσ ω) 0 t).mp hHit
  exact (not_le.mpr h) (hsEnergy.trans (energy_monotone hσ ω hs.2))

theorem energy_energyStop_le (hσ : PathwiseSquareIntegrable ℱ T σ) (n : ℕ) (ω : Ω) :
    energy T σ (energyStop T σ n ω) ω ≤ (n : ℝ) + 1 := by
  by_contra! hn
  have hIc : (n : ℝ) + 1 ∈ Set.Icc (energy T σ 0 ω) (energy T σ (energyStop T σ n ω) ω) :=
    ⟨by rw [energy_zero]; positivity, hn.le⟩
  obtain ⟨s, hs, hsn⟩ := intermediate_value_Icc zero_le
    (energy_continuous hσ ω).continuousOn hIc
  have hslt : s < energyStop T σ n ω := hs.2.lt_of_ne fun he ↦ by
    change energy T σ s ω = (n : ℝ) + 1 at hsn
    rw [he] at hsn
    exact (not_lt_of_ge hsn.le) hn
  have hHit : hittingAfter (energy T σ) (Set.Ici ((n : ℝ) + 1)) 0 ω ≤ (s : WithTop ℝ≥0) :=
    hittingAfter_le_of_mem hs.1 hsn.ge
  have hle : energyStop T σ n ω ≤ s := WithTop.coe_le_coe.mp
    ((coe_energyStop (T := T) (σ := σ) n ω).le.trans ((min_le_right _ _).trans hHit))
  exact (not_lt_of_ge hle) hslt

/-- The integrand switched off after its `n`th energy stop. -/
def energyTrunc (T : ℝ≥0) (σ : ℝ≥0 → Ω → ℝ) (n : ℕ) : ℝ≥0 × Ω → ℝ :=
  (stochInterval (energyStop T σ n)).indicator (Function.uncurry σ)

theorem memLp_energyTrunc (hσ : PathwiseSquareIntegrable ℱ T σ) (n : ℕ) :
    MemLp (energyTrunc T σ n) 2 (trimMeasureT (μ := μ) T ℱ) := by
  have hSm : StronglyMeasurable[ℱ.predictable] (energyTrunc T σ n) :=
    hσ.predictable.indicator (measurableSet_stochInterval (isStop_energyStop hσ n))
  have hSmProd := hSm.mono ℱ.predictable_le_prod
  have hsquare (ω : Ω) : (fun s ↦ energyTrunc T σ n (s, ω) ^ 2) =
      (Set.Iic (energyStop T σ n ω)).indicator (fun s ↦ σ s ω ^ 2) := by
    funext s
    by_cases hs : s ≤ energyStop T σ n ω <;> simp [energyTrunc, stochInterval, hs]
  have hSi (ω : Ω) : Integrable (fun s ↦ energyTrunc T σ n (s, ω) ^ 2) (timeMeasureT T) := by
    rw [hsquare]
    exact (hσ.integrable_sq ω).indicator measurableSet_Iic
  have hAt : Integrable (fun p ↦ energyTrunc T σ n p ^ 2) ((timeMeasureT T).prod μ) := by
    have hMeas : StronglyMeasurable (fun p ↦ energyTrunc T σ n p ^ 2) := hSmProd.pow 2
    refine (integrable_prod_iff' hMeas.aestronglyMeasurable).mpr ⟨ae_of_all _ hSi, ?_⟩
    have hE (ω : Ω) : (∫ s, ‖energyTrunc T σ n (s, ω) ^ 2‖ ∂(timeMeasureT T)) =
        energy T σ (energyStop T σ n ω) ω := by
      simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
      rw [hsquare, integral_indicator measurableSet_Iic, energy]
    refine (integrable_const ((n : ℝ) + 1)).mono'
      (hMeas.norm.integral_prod_left' (μ := timeMeasureT T)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hE]
    exact energy_energyStop_le hσ n ω
  refine memLp_iff.mpr ?_
  rw [trimMeasureT, eLpNorm_trim ℱ.predictable_le_prod hSm]
  exact ((memLp_two_iff_integrable_sq hSmProd.aestronglyMeasurable).mpr hAt).eLpNorm_lt_top

/-- The energy-stopped process as a predictable `L²` kernel. -/
def energyKernel (hσ : PathwiseSquareIntegrable ℱ T σ) (n : ℕ) :
    Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ) :=
  (memLp_energyTrunc (μ := μ) hσ n).toLp (energyTrunc T σ n)

lemma coe_energyKernel (hσ : PathwiseSquareIntegrable ℱ T σ) (n : ℕ) :
    ⇑(energyKernel (μ := μ) hσ n) =ᵐ[trimMeasureT (μ := μ) T ℱ] energyTrunc T σ n :=
  (memLp_energyTrunc (μ := μ) hσ n).coeFn_toLp

/-! ### Agreement of the continuous stopped integrals -/

/-- Two predictable `L²` kernels with the same restriction to a stopping interval have the
same continuous integral up to the stop. -/
theorem continuousMod_eq_until (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) {τ : Ω → ℝ≥0} (hτ : IsStop ℱ τ)
    {φ ψ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)}
    (hEq : ∀ᵐ p ∂(trimMeasureT (μ := μ) T ℱ), p.1 ≤ τ p.2 → φ p = ψ p) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, t ≤ τ ω → itoContinuousMod T hB.measurable_eval φ t ω =
      itoContinuousMod T hB.measurable_eval ψ t ω := by
  have hK : stopKernel T hτ φ = stopKernel T hτ ψ := by
    refine Lp.ext ?_
    filter_upwards [coeFn_stopKernel T hτ φ, coeFn_stopKernel T hτ ψ, hEq] with p hφ hψ hp
    by_cases ht : p.1 ≤ τ p.2 <;> simp [hφ, hψ, stopFactor_apply, ht, hp]
  filter_upwards [itoContinuousMod_stopKernel hB T hB.measurable_eval hBc hτ φ,
    itoContinuousMod_stopKernel hB T hB.measurable_eval hBc hτ ψ] with ω hφ hψ t ht hle
  rw [hK] at hφ
  simpa only [min_eq_left hle] using (hφ t ht).symm.trans (hψ t ht)

/-- The integrals computed at any two energy levels agree before both stops. -/
theorem energyMod_agree (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hσ : PathwiseSquareIntegrable ℱ T σ) (n k : ℕ) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, t ≤ energyStop T σ n ω → t ≤ energyStop T σ k ω →
      itoContinuousMod T hB.measurable_eval (energyKernel (μ := μ) hσ n) t ω =
        itoContinuousMod T hB.measurable_eval (energyKernel (μ := μ) hσ k) t ω := by
  have hStop := (isStop_energyStop hσ n).min_of_isStop (isStop_energyStop hσ k)
  have hEq : ∀ᵐ p ∂(trimMeasureT (μ := μ) T ℱ),
      p.1 ≤ min (energyStop T σ n p.2) (energyStop T σ k p.2) →
      energyKernel (μ := μ) hσ n p = energyKernel (μ := μ) hσ k p := by
    filter_upwards [coe_energyKernel (μ := μ) hσ n, coe_energyKernel (μ := μ) hσ k]
      with p a b hp
    rw [a, b, energyTrunc, energyTrunc, Set.indicator_of_mem (le_min_iff.mp hp).1,
      Set.indicator_of_mem (le_min_iff.mp hp).2]
  filter_upwards [continuousMod_eq_until hB hBc hStop hEq] with ω h t ht hn hk
  exact h t ht (le_min hn hk)

/-- The local integral, using the continuous `L²` integral at a level above the energy used. -/
def localItoMod (hB : IsFilteredPreBrownian B ℱ μ) (hσ : PathwiseSquareIntegrable ℱ T σ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  itoContinuousMod T hB.measurable_eval (energyKernel (μ := μ) hσ ⌈energy T σ t ω⌉₊) t ω

theorem localItoMod_eq_energyMod (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hσ : PathwiseSquareIntegrable ℱ T σ) :
    ∀ᵐ ω ∂μ, ∀ n, ∀ t ≤ T, t ≤ energyStop T σ n ω → localItoMod hB hσ t ω =
      itoContinuousMod T hB.measurable_eval (energyKernel (μ := μ) hσ n) t ω := by
  filter_upwards [ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun k ↦ energyMod_agree hB hBc hσ n k]
    with ω h n t ht hn
  have hCeil : energy T σ t ω < (⌈energy T σ t ω⌉₊ : ℝ) + 1 :=
    (Nat.le_ceil _).trans_lt (lt_add_one _)
  exact h _ n t ht (le_energyStop_of_lt hσ _ ht hCeil) hn

theorem localItoMod_continuousOn (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hσ : PathwiseSquareIntegrable ℱ T σ) :
    ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ localItoMod hB hσ t ω) (Set.Icc 0 T) := by
  filter_upwards [localItoMod_eq_energyMod hB hBc hσ,
    ae_all_iff.mpr fun n ↦ itoContinuousMod_continuousOn hB T hB.measurable_eval hBc
      (energyKernel (μ := μ) hσ n)] with ω h hc
  obtain ⟨n, hn⟩ := exists_nat_ge (energy T σ T ω)
  refine (hc n).congr fun t ht ↦ h n t ht.2 ?_
  exact le_energyStop_of_lt hσ n ht.2
    ((energy_monotone hσ ω ht.2).trans_lt (hn.trans_lt (lt_add_one _)))

theorem localItoMod_isStronglyPredictable (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hσ : PathwiseSquareIntegrable ℱ T σ) :
    IsStronglyPredictable ℱ (localItoMod hB hσ) := by
  have hEnergy := StronglyAdapted.isStronglyPredictable_of_leftContinuous
    (energy_stronglyAdapted hσ)
    (fun ω _ ↦ (energy_continuous hσ ω).continuousWithinAt)
  exact (measurable_apply_countable (mΩ := ℱ.predictable)
    (f := fun n p ↦ itoContinuousMod T hB.measurable_eval (energyKernel (μ := μ) hσ n) p.1 p.2)
    (fun n ↦ (itoContinuousMod_isStronglyPredictable hB T hB.measurable_eval hBc _).measurable)
    (Nat.measurable_ceil.comp hEnergy.measurable)).stronglyMeasurable

theorem localItoMod_zero_ae (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hσ : PathwiseSquareIntegrable ℱ T σ) :
    localItoMod hB hσ 0 =ᵐ[μ] 0 := by
  have hMod := itoContinuousMod_modification hB T hB.measurable_eval hBc
    (energyKernel (μ := μ) hσ 0) (t := 0) zero_le
  rw [CommonProcessGeneral.itoProcessCLM_zero_time] at hMod
  filter_upwards [hMod, Lp.coeFn_zero ℝ 2 μ, localItoMod_eq_energyMod hB hBc hσ]
    with ω hRep hZero hLoc
  exact (hLoc 0 0 zero_le zero_le).trans (hRep.trans hZero)

/-- Stopping a local integral within a fixed energy budget gives a true martingale in the
supplied filtration. -/
theorem martingale_stoppedLocalItoMod_of_le_energyStop (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hσ : PathwiseSquareIntegrable ℱ T σ) (n : ℕ)
    {τ : Ω → ℝ≥0} (hτ : IsStop ℱ τ) (hτn : ∀ ω, τ ω ≤ energyStop T σ n ω) :
    Martingale (stoppedProcess (localItoMod hB hσ) (fun ω ↦ (τ ω : WithTop ℝ≥0))) ℱ μ := by
  let φ := energyKernel (μ := μ) hσ n
  let ψ := stopKernel T hτ φ
  have hMart := martingale_min_of_martingale
    (CommonProcessGeneral.itoProcess_martingale hB T hB.measurable_eval ψ) T
  refine hMart.congr_ae (IsStronglyProgressive.stronglyAdapted_stoppedProcess
    (localItoMod_isStronglyPredictable hB hBc hσ).isStronglyProgressive hτ.isStoppingTime)
    fun t ↦ ?_
  let r := min t T
  have hr : r ≤ T := min_le_right _ _
  filter_upwards [CommonProcessGeneral.itoProcess_ae_eq hB T hB.measurable_eval ψ r,
    itoContinuousMod_modification hB T hB.measurable_eval hBc ψ hr,
    itoContinuousMod_stopKernel hB T hB.measurable_eval hBc hτ φ,
    localItoMod_eq_energyMod hB hBc hσ] with ω hRep hVer hStop hLoc
  have hClock : min r (τ ω) = min t (τ ω) := by
    rw [show r = min t T from rfl, min_assoc, min_eq_right ((hτn ω).trans (energyStop_le n ω))]
  rw [stoppedProcess, ← WithTop.coe_min, coe_untopA, ← hClock]
  exact hRep.trans (hVer.symm.trans ((hStop r hr).trans
    (hLoc n _ ((min_le_left _ _).trans hr) ((min_le_right _ _).trans (hτn ω))).symm))

/-- The local integral stopped at an energy level, capped at the horizon, is a martingale. -/
theorem martingale_stoppedLocalItoMod (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hσ : PathwiseSquareIntegrable ℱ T σ) (n : ℕ) :
    Martingale (stoppedProcess (localItoMod hB hσ)
      (fun ω ↦ (energyStop T σ n ω : WithTop ℝ≥0))) ℱ μ :=
  martingale_stoppedLocalItoMod_of_le_energyStop hB hBc hσ n (isStop_energyStop hσ n)
    (fun _ ↦ le_rfl)

/-- The local construction recovers the original continuous Itô integral whenever the
untruncated process already represents a predictable `L²` kernel. -/
theorem localItoMod_eq_continuousMod (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hσ : PathwiseSquareIntegrable ℱ T σ)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ))
    (hφ : ⇑φ =ᵐ[trimMeasureT (μ := μ) T ℱ] Function.uncurry σ) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, localItoMod hB hσ t ω = itoContinuousMod T hB.measurable_eval φ t ω := by
  have hK (n : ℕ) : energyKernel (μ := μ) hσ n = stopKernel T (isStop_energyStop hσ n) φ := by
    refine Lp.ext ?_
    filter_upwards [coe_energyKernel (μ := μ) hσ n, coeFn_stopKernel T (isStop_energyStop hσ n) φ,
      hφ] with p h₁ h₂ h₃
    by_cases hp : p.1 ≤ energyStop T σ n p.2 <;>
      simp [h₁, h₂, h₃, energyTrunc, stochInterval, stopFactor_apply, hp]
  have hStop (n : ℕ) := itoContinuousMod_stopKernel hB T hB.measurable_eval hBc
    (isStop_energyStop hσ n) φ
  filter_upwards [localItoMod_eq_energyMod hB hBc hσ, ae_all_iff.mpr hStop] with ω h₁ h₂ t ht
  obtain ⟨n, hn⟩ := exists_nat_ge (energy T σ t ω)
  have hle := le_energyStop_of_lt hσ n ht (hn.trans_lt (lt_add_one _))
  rw [h₁ n t ht hle, hK n, h₂ n t ht, min_eq_left hle]

/-- Agreement of two pathwise square-integrable integrands up to a stop gives almost-sure
agreement of their local integrals, at all times up to the stop on the horizon. -/
theorem localItoMod_eq_until (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) {ψ : ℝ≥0 → Ω → ℝ}
    (hσ : PathwiseSquareIntegrable ℱ T σ) (hψ : PathwiseSquareIntegrable ℱ T ψ)
    {τ : Ω → ℝ≥0} (hτ : IsStop ℱ τ)
    (hEq : ∀ᵐ ω ∂μ, ∀ t ∈ Set.Ioc 0 T, t ≤ τ ω → σ t ω = ψ t ω) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, t ≤ τ ω → localItoMod hB hσ t ω = localItoMod hB hψ t ω := by
  have hAgree (n : ℕ) : ∀ᵐ ω ∂μ, ∀ t ≤ T, t ≤ τ ω → t ≤ energyStop T σ n ω →
      t ≤ energyStop T ψ n ω →
      itoContinuousMod T hB.measurable_eval (energyKernel (μ := μ) hσ n) t ω =
        itoContinuousMod T hB.measurable_eval (energyKernel (μ := μ) hψ n) t ω := by
    let ρ := fun ω ↦ min (τ ω) (min (energyStop T σ n ω) (energyStop T ψ n ω))
    have hρ := hτ.min_of_isStop ((isStop_energyStop hσ n).min_of_isStop (isStop_energyStop hψ n))
    have hTrunc : ∀ᵐ p ∂(trimMeasureT (μ := μ) T ℱ), p.1 ≤ ρ p.2 →
        energyTrunc T σ n p = energyTrunc T ψ n p := by
      have pSm : StronglyMeasurable[ℱ.predictable] (energyTrunc T σ n) :=
        hσ.predictable.indicator (measurableSet_stochInterval (isStop_energyStop hσ n))
      have qSm : StronglyMeasurable[ℱ.predictable] (energyTrunc T ψ n) :=
        hψ.predictable.indicator (measurableSet_stochInterval (isStop_energyStop hψ n))
      let f' := fun p ↦ stopFactor ρ p * energyTrunc T σ n p
      let g' := fun p ↦ stopFactor ρ p * energyTrunc T ψ n p
      have hF : StronglyMeasurable[ℱ.predictable] f' :=
        (measurable_stopFactor hρ).stronglyMeasurable.mul pSm
      have hG : StronglyMeasurable[ℱ.predictable] g' :=
        (measurable_stopFactor hρ).stronglyMeasurable.mul qSm
      have hP : f' =ᵐ[trimMeasureT (μ := μ) T ℱ] g' := by
        refine hF.ae_eq_trim_of_stronglyMeasurable ℱ.predictable_le_prod hG ?_
        have hSet : MeasurableSet {p | f' p = g' p} := measurableSet_eq_fun
          (hF.mono ℱ.predictable_le_prod).measurable (hG.mono ℱ.predictable_le_prod).measurable
        rw [Filter.EventuallyEq, Measure.ae_prod_iff_ae_ae hSet]
        have hT : ∀ᵐ t ∂(timeMeasureT T), t ∈ Set.Ioc 0 T :=
          ae_restrict_mem measurableSet_Ioc
        filter_upwards [hT] with t ht
        filter_upwards [hEq] with ω hω
        by_cases hp : t ≤ ρ ω
        · have hle : t ≤ τ ω ∧ t ≤ energyStop T σ n ω ∧ t ≤ energyStop T ψ n ω := by
            simpa only [ρ, le_min_iff] using hp
          simp [f', g', stopFactor_apply, hp, energyTrunc, stochInterval, hle, hω t ht hle.1]
        · simp [f', g', stopFactor_apply, hp]
      filter_upwards [hP] with p hp hle
      simpa [f', g', stopFactor_apply, hle] using hp
    have hKer : ∀ᵐ p ∂(trimMeasureT (μ := μ) T ℱ), p.1 ≤ ρ p.2 →
        energyKernel (μ := μ) hσ n p = energyKernel (μ := μ) hψ n p := by
      filter_upwards [hTrunc, coe_energyKernel (μ := μ) hσ n, coe_energyKernel (μ := μ) hψ n]
        with p hp h₁ h₂ hle
      rw [h₁, h₂, hp hle]
    filter_upwards [continuousMod_eq_until hB hBc hρ hKer] with ω h t ht hτ' hn hk
    exact h t ht (le_min hτ' (le_min hn hk))
  filter_upwards [localItoMod_eq_energyMod hB hBc hσ, localItoMod_eq_energyMod hB hBc hψ,
    ae_all_iff.mpr hAgree] with ω h₁ h₂ h₃ t ht hτ'
  obtain ⟨n, hn⟩ := exists_nat_ge (max (energy T σ t ω) (energy T ψ t ω))
  have hσ' := le_energyStop_of_lt hσ n ht (((le_max_left _ _).trans hn).trans_lt (lt_add_one _))
  have hψ' := le_energyStop_of_lt hψ n ht (((le_max_right _ _).trans hn).trans_lt (lt_add_one _))
  rw [h₁ n t ht hσ', h₂ n t ht hψ', h₃ n t ht hτ' hσ' hψ']

end MathFinLib.FilteredIto.LocalIto
