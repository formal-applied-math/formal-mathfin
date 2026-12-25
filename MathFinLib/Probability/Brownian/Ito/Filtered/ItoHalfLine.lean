/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoGradient
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoHorizon
public import MathFinLib.Probability.Martingales.CompletedFiltration
public import MathFinLib.Probability.Martingales.MartingaleFrozen

/-!
# The Itô integral on the half-line

`itoProcessL2Inf hB t f` is the conditional expectation, given `ℱ t`, of the Itô integral over
`[0, ∞)` of a square-integrable predictable class `f`. Up to a time `T` it only reads `f` on
`(0, T]`: it is the integral on `[0, T]` of the restriction of `f`. So the continuous versions on
the intervals `[0, n]` glue to one continuous version on the half-line, and that version is a
martingale of the filtration completed by the null sets.

Without the second moment, an integrand that is square integrable in time on every path and every
horizon has an integral on the half-line that is a local martingale, and on each horizon it is the
local integral `localItoMod`.

## Main definitions

* `restrictToBand`: the restriction of a class on the half-line to `(0, T]`, a continuous linear
  map.

## Main results

* `restrictToBand_bandExtend`: the restriction undoes the extension by zero.
* `itoProcessL2Inf_eq_itoProcessCLM`: for `t ≤ T`, the integral of `f` up to `t` is the integral of
  its restriction to `(0, T]`.
* `exists_continuous_martingale_itoProcessL2Inf`: the integral process on the half-line has a
  version with every path continuous and started at `0`, and it is a martingale.
* `exists_continuous_martingale_itoProcessCLM`: the same for an integrand on `(0, T]`.
* `exists_isLocalMartingale_forall_sum_localItoMod`: a finite sum of integrals of pathwise square
  integrable integrands is, on the half-line, one continuous local martingale.

## References

* [Y. F. Saporito, *Stochastic Processes*][Saporito], Ch 7
* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  3.2.B

## Tags

Itô integral, half-line, continuous modification, martingale, local martingale, MSC 60H05,
MSC 60G44
-/

@[expose] public section

noncomputable section
namespace MathFinLib.FilteredIto.CommonProcessGeneral

open MeasureTheory ProbabilityTheory
open MathFinLib.FilteredIto.CommonPredictable MathFinLib.FilteredIto.CommonIntegral
  MathFinLib.FilteredIto.CommonL2 MathFinLib.FilteredIto.CommonLocality
  MathFinLib.FilteredIto.CommonContinuous MathFinLib.FilteredIto.CommonIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullAugmentation martingale_nullAugmentation_of_ac)
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}

/-- The predictable reference measure of `(0, T]` is at most the one of the half-line. -/
theorem trimMeasureT_le (T : ℝ≥0) :
    trimMeasureT (μ := μ) T ℱ ≤ (timeMeasure.prod μ).trim ℱ.predictable_le_prod := by
  rw [trimMeasureT_eq_restrict T ℱ]
  exact Measure.restrict_le_self

/-- **Restriction to `(0, T]`** of the square-integrable predictable classes on the half-line, a
continuous linear map of norm at most `1`. -/
def restrictToBand (T : ℝ≥0) : Lp ℝ 2 ((timeMeasure.prod μ).trim ℱ.predictable_le_prod)
    →L[ℝ] Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ) :=
  LinearMap.mkContinuous
    { toFun f := ((Lp.memLp f).mono_measure (trimMeasureT_le T)).toLp f
      map_add' f g := by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ ((Lp.coeFn_add f g).filter_mono (ae_mono (trimMeasureT_le T)))
      map_smul' c f := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ ((Lp.coeFn_smul c f).filter_mono (ae_mono (trimMeasureT_le T))) }
    1 fun f ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_mono_measure f (trimMeasureT_le T))

theorem restrictToBand_coeFn (T : ℝ≥0)
    (f : Lp ℝ 2 ((timeMeasure.prod μ).trim ℱ.predictable_le_prod)) :
    ⇑(restrictToBand T f) =ᵐ[trimMeasureT (μ := μ) T ℱ] f :=
  ((Lp.memLp f).mono_measure (trimMeasureT_le T)).coeFn_toLp

/-- **Restricting undoes the extension by zero.** -/
@[simp] theorem restrictToBand_bandExtend (T : ℝ≥0) (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    restrictToBand T (bandExtend T ℱ φ) = φ := by
  refine Lp.ext ((restrictToBand_coeFn T _).trans ?_)
  filter_upwards [(bandExtend_coeFn T ℱ φ).filter_mono (ae_mono (trimMeasureT_le T)),
    ae_fst_mem_Ioc_trimMeasureT (μ := μ) T ℱ] with z h hz
  rw [h, Set.indicator_of_mem (show z ∈ Set.Ioc 0 T ×ˢ (Set.univ : Set Ω) from
    ⟨hz, Set.mem_univ _⟩)]

/-- **Up to `T`, the integral on the half-line reads the integrand on `(0, T]` only.** -/
theorem itoProcessL2Inf_eq_itoProcessCLM (hB : IsFilteredPreBrownian B ℱ μ) {t T : ℝ≥0}
    (htT : t ≤ T) (f : Lp ℝ 2 ((timeMeasure.prod μ).trim ℱ.predictable_le_prod)) :
    itoProcessL2Inf hB t f = itoProcessCLM hB T t (restrictToBand T f) := by
  have hs : MeasurableSet[ℱ.predictable] (Set.Ioc 0 T ×ˢ (Set.univ : Set Ω)) :=
    measurableSet_predictable_Ioc_prod (𝓕 := ℱ) 0 T MeasurableSet.univ
  have hP : bandExtend T ℱ (restrictToBand T f) = indicatorLpTwoCLM hs f :=
    ((indicatorLpTwoCLM_eq_iff hs).2 ((bandExtend_coeFn T ℱ _).trans
      (indicator_band_ae_eq T ℱ (restrictToBand_coeFn T f)))).symm
  change _ = itoProcessL2Inf hB t (bandExtend T ℱ (restrictToBand T f))
  rw [hP]
  -- both sides are continuous in `f`, so take `f` simple: it lives on some `(0, N]` with `T ≤ N`
  refine (simpleAssembly_denseRange (μ := μ) (ℱ := ℱ)).induction_on f
    (isClosed_eq (itoProcessL2Inf hB t).continuous
      ((itoProcessL2Inf hB t).continuous.comp (indicatorLpTwoCLM hs).continuous)) fun V ↦ ?_
  obtain ⟨N, hTN, hN⟩ : ∃ N, T ≤ N ∧ V ∈ TBoundedSP N ℱ :=
    ⟨max T (V.value.support.sup Prod.snd), le_max_left _ _, fun p hp ↦
      (Finset.le_sup (f := Prod.snd) hp).trans (le_max_right _ _)⟩
  set φ := simpleAssemblyT (μ := μ) N ℱ ⟨V, hN⟩ with hφ
  have hcomm : indicatorLpTwoCLM hs (bandExtend N ℱ φ)
      = bandExtend N ℱ (indicatorLpTwoCLM hs φ) := by
    refine (indicatorLpTwoCLM_eq_iff hs).2 ?_
    filter_upwards [bandExtend_coeFn N ℱ (indicatorLpTwoCLM hs φ),
      indicator_band_ae_eq N ℱ (coeFn_indicatorLpTwoCLM hs φ), bandExtend_coeFn N ℱ φ]
      with z h1 h2 h3
    rw [h1, h2]
    simp only [Set.indicator_apply, h3]
    split_ifs <;> rfl
  rw [← bandExtend_simpleAssembly N ⟨V, hN⟩, ← hφ, hcomm]
  change itoProcessCLM hB N t φ = itoProcessCLM hB N t (indicatorLpTwoCLM hs φ)
  rw [← sub_eq_zero, ← map_sub]
  refine itoProcessCLM_eq_zero_of_vanishes_before hB N t (htT.trans hTN) _ ?_
  filter_upwards [Lp.coeFn_sub φ (indicatorLpTwoCLM hs φ), coeFn_indicatorLpTwoCLM hs φ,
    ae_fst_mem_Ioc_trimMeasureT (μ := μ) N ℱ] with p h1 h2 h3 hp
  rw [h1, Pi.sub_apply, h2,
    Set.indicator_of_mem (show p ∈ Set.Ioc 0 T ×ˢ (Set.univ : Set Ω) from
      ⟨⟨h3.1, hp.trans htT⟩, Set.mem_univ _⟩), sub_self]

@[simp] theorem itoProcessL2Inf_zero_time (hB : IsFilteredPreBrownian B ℱ μ)
    (f : Lp ℝ 2 ((timeMeasure.prod μ).trim ℱ.predictable_le_prod)) :
    itoProcessL2Inf hB 0 f = 0 := by
  rw [itoProcessL2Inf_eq_itoProcessCLM hB le_rfl, itoProcessCLM_zero_time]

/-- **The Itô integral on the half-line is a continuous martingale.** For a square-integrable
predictable `f`, the process `t ↦ ∫₀ᵗ f dB` has a version with every path continuous and started at
`0`, and it is a martingale of the filtration completed by the null sets. -/
theorem exists_continuous_martingale_itoProcessL2Inf (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (f : Lp ℝ 2 ((timeMeasure.prod μ).trim ℱ.predictable_le_prod)) :
    ∃ X : ℝ≥0 → Ω → ℝ, (∀ t, X t =ᵐ[μ] itoProcessL2Inf hB t f) ∧
      (∀ ω, Continuous fun t ↦ X t ω) ∧ (∀ ω, X 0 ω = 0) ∧
      Martingale X (nullAugmentation ℱ μ) μ := by
  have h (n : ℕ) : ∃ N : ℝ≥0 → Ω → ℝ, StronglyAdapted (nullAugmentation ℱ μ) N ∧
      (∀ ω, Continuous fun t ↦ N t ω) ∧ (∀ ω, N 0 ω = 0) ∧
      ∀ t ≤ (n : ℝ≥0), N t =ᵐ[μ] itoProcessL2Inf hB t f := by
    obtain ⟨Z, hZa, hZc, hZ⟩ :=
      exists_continuous_version_itoContinuousMod hB hBc (restrictToBand (n : ℝ≥0) f)
    have hZt (t : ℝ≥0) (ht : t ≤ n) : Z t =ᵐ[μ] itoProcessL2Inf hB t f := by
      rw [itoProcessL2Inf_eq_itoProcessCLM hB ht]
      have h1 : Z t =ᵐ[μ] fun ω ↦ itoContinuousMod (n : ℝ≥0) B (restrictToBand (n : ℝ≥0) f) t ω :=
        hZ.mono fun ω h ↦ h t ht
      exact h1.trans (itoContinuousMod_modification hB n hBc _ ht)
    refine ⟨fun t ω ↦ Z t ω - Z 0 ω, fun t ↦ (hZa t).sub
      ((hZa 0).mono ((nullAugmentation ℱ μ).mono zero_le)),
      fun ω ↦ (hZc ω).sub continuous_const, fun ω ↦ sub_self _, fun t ht ↦ ?_⟩
    filter_upwards [hZt t ht, hZt 0 zero_le, Lp.coeFn_zero ℝ 2 μ] with ω h1 h2 h3
    rw [h1, h2, itoProcessL2Inf_zero_time, h3, Pi.zero_apply, sub_zero]
  obtain ⟨X, hXa, hXc, hX0, hX⟩ := exists_continuous_version_of_forall le_sup_right h
  exact ⟨X, hX, hXc, hX0, (martingale_nullAugmentation_of_ac Measure.AbsolutelyContinuous.rfl
    (martingale_condExp (itoIntegralL2 hB f) ℱ μ)).congr hXa
      fun t ↦ ((hX t).trans (itoProcessL2Inf_ae_eq_condExp hB t f)).symm⟩

/-- **The Itô integral on `[0, T]` is a continuous martingale.** For a square-integrable predictable
`φ` on `(0, T]`, the process `t ↦ ∫₀ᵗ φ dB`, constant after `T`, has a version with every path
continuous and started at `0`, and it is a martingale of the filtration completed by the null sets.
The null sets are needed because the paths are repaired on a null set. -/
theorem exists_continuous_martingale_itoProcessCLM (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (T : ℝ≥0)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    ∃ X : ℝ≥0 → Ω → ℝ, (∀ t, X t =ᵐ[μ] itoProcessCLM hB T t φ) ∧
      (∀ ω, Continuous fun t ↦ X t ω) ∧ (∀ ω, X 0 ω = 0) ∧
      Martingale X (nullAugmentation ℱ μ) μ :=
  exists_continuous_martingale_itoProcessL2Inf hB hBc (bandExtend T ℱ φ)

end MathFinLib.FilteredIto.CommonProcessGeneral

namespace MathFinLib.FilteredIto.LocalIto

open MeasureTheory ProbabilityTheory
open MathFinLib.FilteredIto.CommonNoise
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ}

/-- **The integral on the half-line of pathwise square-integrable integrands is a local
martingale.** Let each `σ k` be an integrand on every horizon, against a Brownian motion `W k` with
continuous paths, and let the filtration contain the null sets at time zero. There is one adapted
local martingale, with every path continuous and started at `0`, which on every horizon `[0, T]` is
almost surely the sum of the local integrals on `[0, T]`, at all times of the horizon. -/
theorem exists_isLocalMartingale_forall_sum_localItoMod (h0 : nullsAlg mΩ μ ≤ ℱ 0) {κ : Type*}
    [Fintype κ] {W σ : κ → ℝ≥0 → Ω → ℝ} (hW : ∀ k, IsFilteredPreBrownian (W k) ℱ μ)
    (hWc : ∀ k ω, Continuous fun t ↦ W k t ω)
    (hσ : ∀ T k, PathwiseSquareIntegrable ℱ T (σ k)) :
    ∃ M : ℝ≥0 → Ω → ℝ, IsLocalMartingale M ℱ μ ∧ StronglyAdapted ℱ M ∧
      (∀ ω, Continuous fun t ↦ M t ω) ∧ (∀ ω, M 0 ω = 0) ∧
      ∀ T, ∀ᵐ ω ∂μ, ∀ t ≤ T, M t ω = ∑ k, localItoMod (hW k) (hσ T k) t ω := by
  -- the integrals at the integer horizons
  choose N hNc hNa hNl hNe using fun n : ℕ ↦
    CommonIto.exists_isLocalMartingale_sum_localItoMod h0 hW hWc (hσ n)
  have hN (n : ℕ) (t : ℝ≥0) (ht : t ≤ n) :
      N n t =ᵐ[μ] fun ω ↦ ∑ k, localItoMod (hW k) (hσ t k) t ω := by
    filter_upwards [hNe n, ae_all_iff.2 fun k ↦
      localItoMod_eq_of_le_horizon (hW k) (hWc k) (hσ t k) (hσ n k) ht] with ω h1 h2
    rw [h1 t, min_eq_left ht]
    exact Finset.sum_congr rfl fun k _ ↦ (h2 k t le_rfl).symm
  have hN0 (n : ℕ) : ∀ᵐ ω ∂μ, N n 0 ω = 0 := by
    filter_upwards [hNe n, ae_all_iff.2 fun k ↦ localItoMod_zero_ae (hW k) (hWc k) (hσ n k)]
      with ω h1 h2
    rw [h1 0, min_eq_left zero_le]
    exact Finset.sum_eq_zero fun k _ ↦ h2 k
  -- they glue to one process
  obtain ⟨M, hMa, hMc, hM0, hM⟩ := CommonIto.exists_continuous_version_of_forall h0
    (Y := fun t ω ↦ ∑ k, localItoMod (hW k) (hσ t k) t ω) fun n ↦
      ⟨fun t ω ↦ N n t ω - N n 0 ω, fun t ↦ (hNa n t).sub ((hNa n 0).mono (ℱ.mono zero_le)),
        fun ω ↦ (hNc n ω).sub continuous_const, fun ω ↦ sub_self _, fun t ht ↦ by
          filter_upwards [hN n t ht, hN0 n] with ω h1 h2
          change N n t ω - N n 0 ω = ∑ k, localItoMod (hW k) (hσ t k) t ω
          rw [h2, sub_zero]
          exact h1⟩
  have hMN (n : ℕ) : ∀ᵐ ω ∂μ, ∀ t ≤ (n : ℝ≥0), M t ω = N n t ω :=
    ae_forall_eq_of_continuousOn (n : ℝ≥0) (ae_of_all _ fun ω ↦ (hMc ω).continuousOn)
      (ae_of_all _ fun ω ↦ (hNc n ω).continuousOn) fun t ht ↦ (hM t).trans (hN n t ht).symm
  refine ⟨M, isLocalMartingale_of_forall_min hMa hMc hM0 fun n ↦ ?_, hMa, hMc, hM0, fun T ↦ ?_⟩
  · refine isLocalMartingale_congr_ae (hNl n) (fun t ↦ (hMa _).mono (ℱ.mono (min_le_left t _)))
      (fun ω ↦ ((hMc ω).comp (continuous_id.min continuous_const)).isCadlag) ?_
    filter_upwards [hMN n, hNe n] with ω h1 h2 t
    rw [h1 _ (min_le_right _ _), h2 t, h2 (min t n), min_assoc, min_self]
  · obtain ⟨n, hn⟩ := exists_nat_ge T
    filter_upwards [hMN n, hNe n, ae_all_iff.2 fun k ↦
      localItoMod_eq_of_le_horizon (hW k) (hWc k) (hσ T k) (hσ n k) hn] with ω h1 h2 h3 t ht
    rw [h1 t (ht.trans hn), h2 t, min_eq_left (ht.trans hn)]
    exact Finset.sum_congr rfl fun k _ ↦ (h3 k t ht).symm

end MathFinLib.FilteredIto.LocalIto
