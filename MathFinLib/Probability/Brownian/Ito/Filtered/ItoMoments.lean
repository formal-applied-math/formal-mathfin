/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoProcess
public import MathFinLib.Probability.Martingales.BoundedLocalMartingale
public import MathFinLib.Probability.Martingales.BurkholderDavisGundy
public import MathFinLib.Probability.Martingales.DoobLLogL
public import MathFinLib.Probability.Martingales.MartingaleFrozen

/-!
# Moments of the stochastic integral

Let `dM = ∑ⱼ φⱼ dBʲ` on `[0, T]` for a finite Brownian family `B`, with integrands that are only
square integrable in time on almost every path. By the Burkholder–Davis–Gundy inequalities the
moments of the maximum of `M` and those of its energy `∫₀ᵀ ∑ⱼ φⱼ² ds` bound each other, for every
order `p > 0`:

* `E sup_{t ≤ T} |M_t - M_0|ᵖ ≤ C_p E (∫₀ᵀ ∑ⱼ φⱼ² ds)^{p/2}`, and the same with the two sides
  exchanged;
* `E sup_{t ≤ T} |M_t|ᵖ` is finite if and only if `E |M_0|ᵖ` and `E (∫₀ᵀ ∑ⱼ φⱼ² ds)^{p/2}` are.

All moments are integrals in `ℝ≥0∞`, and nothing is assumed about their finiteness.

**True martingales.** An integral is in general a local martingale. If its maximum is integrable, it
is a martingale. So `E (∫₀ᵀ ∑ⱼ φⱼ² ds)^{1/2} < ∞` is enough, where the Itô isometry asks for
`E ∫₀ᵀ ∑ⱼ φⱼ² ds < ∞`. For `p > 1` Doob's inequality turns the bounds for the maximum into bounds
for the terminal value. At `p = 1` it takes a finite `E |M_T| log⁺ |M_T|`.

**The bracket.** The inequalities are those for continuous local martingales
(`IsLocalBracket.lintegral_runningSup_rpow_le`, `IsLocalBracket.lintegral_rpow_le`), because the
noise of an Itô process is a local martingale with the bracket `∫₀^{t ∧ T} ∑ⱼ φⱼ² ds`.

**The filtration.** It need not contain the null sets, except where a martingale or a bracket on the
filtration itself is claimed. The other statements add the null sets
(`ItoLocalMartingale.nullAugmentation`) where a process has to be adapted.

## Main results

* `HasItoDifferential.exists_isLocalBracket`: the bracket of an Itô process.
* `HasItoDifferential.lintegral_runningSup_sub_rpow_le`,
  `HasItoDifferential.lintegral_rpow_le_runningSup_sub`: the two inequalities for the increments of
  a process without drift.
* `HasItoDifferential.lintegral_runningSup_rpow_le`,
  `HasItoDifferential.lintegral_rpow_le_runningSup`,
  `HasItoDifferential.lintegral_runningSup_rpow_ne_top_iff`: with the start included.
* `HasItoDifferential.exists_martingale_of_lintegral_runningSup_ne_top`,
  `HasItoDifferential.ae_eq_condExp_of_lintegral_runningSup_ne_top`: an integrable maximum makes the
  process a martingale.
* `HasItoDifferential.exists_martingale_of_lintegral_rpow_ne_top`: predictable integrands with
  `E (∫₀ᵀ ∑ⱼ φⱼ² ds)^{1/2} < ∞` and an integrable start known at time zero give a martingale with
  an integrable maximum.
* `HasItoDifferential.lintegral_runningSup_rpow_le_terminal`,
  `HasItoDifferential.lintegral_runningSup_le_posLog_terminal`,
  `HasItoDifferential.lintegral_rpow_terminal_le`,
  `HasItoDifferential.lintegral_rpow_add_le_terminal`: the terminal value.
* `HasItoDifferential.lintegral_sq_ne_top_of_martingale`: the integrands of a square-integrable
  martingale are square integrable in time and outcome.

## References

* [I. Karatzas and S. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Theorem 3.3.28
* [D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*][RevuzYor], §IV.4
* [J. L. Doob, *Stochastic Processes*][Doob1953], Chapter VII, for the terminal value

## Tags

Itô integral, Burkholder-Davis-Gundy inequality, quadratic variation, moments, maximal inequality,
true martingale, Hardy space, MSC 60H05, MSC 60G44, MSC 60E15
-/

@[expose] public section

noncomputable section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open MathFinLib.AdaptedDrift (driftPath)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.LocalIto
  MathFinLib.FilteredIto.CommonPredictable
open scoped NNReal ENNReal

/-- Predictable integrands whose energy has a finite moment, of any order `q > 0`, have a finite
energy on almost every path. So their integral is defined, on the filtration with the null sets. -/
theorem predictableMemLp_of_lintegral_energy_rpow_ne_top {Ω J : Type*}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} [Fintype J]
    {φ : J → ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {q : ℝ} (hq : 0 < q)
    (hφ : ∀ j, IsStronglyPredictable ℱ (φ j))
    (h : ∫⁻ ω, (∫⁻ s in Ioc 0 T, ∑ j, ‖φ j s ω‖ₑ ^ 2 ∂timeMeasure) ^ q ∂μ ≠ ∞) (j : J) :
    PredictableMemLp (ItoLocalMartingale.nullAugmentation ℱ μ) μ T 2 (φ j) := by
  have hm (i : J) : Measurable fun z : ℝ≥0 × Ω ↦ ‖φ i z.1 z.2‖ₑ ^ 2 :=
    ((hφ i).measurable.mono ℱ.predictable_le_prod le_rfl).eNorm.pow_const 2
  have hE : Measurable fun ω ↦ ∫⁻ s in Ioc 0 T, ∑ j, ‖φ j s ω‖ₑ ^ 2 ∂timeMeasure :=
    (Finset.measurable_fun_sum _ fun i _ ↦ hm i).lintegral_prod_left'
  refine .of_ae le_sup_right (CommonLift.predictable_mono (fun _ ↦ le_sup_left) (hφ j)) ?_
  filter_upwards [ae_lt_top (hE.pow_const q) h] with ω h1
  have hsm : AEStronglyMeasurable (fun s ↦ φ j s ω) (timeMeasureT T) :=
    (((hφ j).mono ℱ.predictable_le_prod).comp_measurable measurable_prodMk_right)
      |>.aestronglyMeasurable
  refine (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hsm).2 ?_
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  refine lt_of_le_of_lt (lintegral_mono fun s ↦ ?_) ((ENNReal.rpow_lt_top_iff_of_pos hq).1 h1)
  exact Finset.single_le_sum (f := fun j ↦ ‖φ j s ω‖ₑ ^ 2) (fun _ _ ↦ zero_le) (Finset.mem_univ j)

namespace HasItoDifferential

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ} {hB : IsBrownianFamily B ℱ μ}
  {T : ℝ≥0} {M : ℝ≥0 → Ω → ℝ} {φ : J → ℝ≥0 → Ω → ℝ} {p : ℝ}

/-! ### The bracket of an Itô process -/

/-- **The bracket of an Itô process.** Let the filtration contain the null sets and let
`dX = a dt + ∑ⱼ σⱼ dBʲ` on `[0, T]`. The noise of `X` is a continuous local martingale `M` from
zero, frozen after `T`, with the bracket `∫₀^{t ∧ T} ∑ⱼ ψⱼ² ds`. The `ψⱼ` are versions of the `σⱼ`
with a finite energy on every path (`PredictableMemLp.exists_pathwiseSquareIntegrable`). -/
theorem exists_isLocalBracket {X a : ℝ≥0 → Ω → ℝ} {σ ψ : J → ℝ≥0 → Ω → ℝ}
    (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hX : HasItoDifferential hB T X a σ)
    (hψ : ∀ j, PathwiseSquareIntegrable ℱ T (ψ j))
    (he : ∀ j, ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, ψ j s ω = σ j s ω) :
    ∃ M : ℝ≥0 → Ω → ℝ, IsLocalMartingale M ℱ μ ∧ StronglyAdapted ℱ M ∧
      (∀ ω, Continuous fun t ↦ M t ω) ∧ (∀ ω, M 0 ω = 0) ∧
      HasItoDifferential hB T M (fun _ _ ↦ 0) σ ∧
      IsLocalBracket ℱ μ M (fun t ω ↦ driftPath (fun s ω ↦ ∑ j, ψ j s ω ^ 2) (min t T) ω) ∧
      ∀ᵐ ω ∂μ, ∀ t, X (min t T) ω = X 0 ω + driftPath a (min t T) ω + M t ω := by
  obtain ⟨M, hM, hMa, hMc, hM0, hMd, hXM⟩ := hX.exists_isLocalMartingale h0 hBc
  have hMf : ∀ᵐ ω ∂μ, ∀ t, M (min t T) ω = M t ω := by
    filter_upwards [hXM] with ω h1 t
    have h2 := h1 (min t T)
    rw [min_assoc, min_self, h1 t] at h2
    exact (add_left_cancel h2).symm
  -- the energy
  set S : ℝ≥0 → Ω → ℝ := fun s ω ↦ ∑ j, ψ j s ω ^ 2
  have hSp : IsStronglyPredictable ℱ S :=
    Finset.stronglyMeasurable_fun_sum _ fun j _ ↦ (hψ j).predictable.pow 2
  have hSi (ω : Ω) : IntegrableOn (fun s ↦ S s ω) (Ioc 0 T) timeMeasure :=
    integrable_finsetSum _ fun j _ ↦ (hψ j).integrable_sq ω
  have hF := isFiniteVariationProcess_driftPath_min (T := T) hSp hSi
  have hA : IsIncreasingProcess ℱ fun t ω ↦ driftPath S (min t T) ω := by
    refine ⟨⟨hF.adapted, fun ω ↦ ?_, hF.zero, fun ω s t hst ↦ ?_⟩, hF.continuous⟩
    · exact (hF.continuous ω).isCadlag.isRightContinuous
    · exact setIntegral_mono_set ((hSi ω).mono_set (Ioc_subset_Ioc_right (min_le_right t T)))
        (ae_of_all _ fun s ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
        (ae_of_all _ (Ioc_subset_Ioc_right (min_le_min_right T hst)))
  refine ⟨M, hM, hMa, hMc, hM0, hMd, ⟨hA, ?_⟩, hXM⟩
  -- `M² - A` has no drift
  have hAd : HasItoDifferential hB T (driftPath S) S fun _ _ _ ↦ 0 :=
    .of_driftPath hB hBc (x := fun _ ↦ 0) measurable_const
      ⟨S, hSp, fun ω ↦ memLp_one_iff_integrable.2 (hSi ω), ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦
        rfl⟩ (ae_of_all _ fun ω t _ ↦ (zero_add _).symm)
  have hY := ((hMd.mul hBc h0 hMd).sub hAd hBc).congr
    (Y := fun t ω ↦ M t ω ^ 2 - driftPath S (min t T) ω) (b := fun _ _ ↦ 0)
    (ae_of_all _ fun ω t ht ↦ by simp only [min_eq_left ht, sq])
    ((ae_all_iff.2 he).mono fun ω h1 ↦ (ae_all_iff.2 h1).mono fun s h2 ↦ by simp [S, h2, sq])
    fun j ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ rfl
  have hYa : StronglyAdapted ℱ fun t ω ↦ M t ω ^ 2 - driftPath S (min t T) ω :=
    fun t ↦ ((hMa t).pow 2).sub (hA.adapted t)
  have hYc (ω : Ω) : Continuous fun t ↦ M t ω ^ 2 - driftPath S (min t T) ω :=
    ((hMc ω).pow 2).sub (hA.continuous ω)
  refine isLocalMartingale_congr_ae ((hY.isLocalMartingale_iff h0 hBc hYa hYc).2
    (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl)) hYa (fun ω ↦ (hYc ω).isCadlag) ?_
  filter_upwards [hMf] with ω h t
  simp [hM0, h, AdaptedDrift.driftPath_zero]

/-! ### Processes without drift -/

/-- The increments of a process without drift are those of a continuous local martingale from zero
whose bracket at `T` is the energy. The filtration need not contain the null sets. -/
private theorem exists_isLocalBracket_nullAugmentation
    (hd : HasItoDifferential hB T M (fun _ _ ↦ 0) φ) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) :
    ∃ N A : ℝ≥0 → Ω → ℝ, IsLocalMartingale N (ItoLocalMartingale.nullAugmentation ℱ μ) μ ∧
      StronglyAdapted (ItoLocalMartingale.nullAugmentation ℱ μ) N ∧
      (∀ ω, Continuous fun t ↦ N t ω) ∧ (∀ ω, N 0 ω = 0) ∧
      IsLocalBracket (ItoLocalMartingale.nullAugmentation ℱ μ) μ N A ∧
      (∀ᵐ ω ∂μ, runningSup (fun s ↦ N s ω) T = runningSup (fun s ↦ M s ω - M 0 ω) T) ∧
      ∀ᵐ ω ∂μ, ENNReal.ofReal (A T ω)
        = ∫⁻ s in Ioc 0 T, ∑ j, ‖φ j s ω‖ₑ ^ 2 ∂timeMeasure := by
  have hd' := hd.nullAugmentation hBc
  choose γ hγ he using fun j ↦ (hd'.noise j).exists_pathwiseSquareIntegrable
  obtain ⟨N, hN, hNa, hNc, hN0, -, hA, hMN⟩ := hd'.exists_isLocalBracket le_sup_right hBc hγ he
  refine ⟨N, _, hN, hNa, hNc, hN0, hA, ?_, ?_⟩
  · filter_upwards [hMN] with ω h
    refine runningSup_congr fun t ht ↦ ?_
    have h1 := h t
    simp only [min_eq_left ht, driftPath, integral_zero, add_zero] at h1
    rw [h1, add_sub_cancel_left]
  · filter_upwards [ae_all_iff.2 he] with ω h
    have hi : IntegrableOn (fun s ↦ ∑ j, γ j s ω ^ 2) (Ioc 0 T) timeMeasure :=
      integrable_finsetSum _ fun j _ ↦ (hγ j).integrable_sq ω
    rw [min_self, driftPath, ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun s ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)]
    refine lintegral_congr_ae ((ae_all_iff.2 h).mono fun s h1 ↦ ?_)
    dsimp only
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ sq_nonneg _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [h1 j, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]

/-- **The upper Burkholder–Davis–Gundy inequality for a process without drift**: if
`dM = ∑ⱼ φⱼ dBʲ` on `[0, T]`, then `E sup_{t ≤ T} |M_t - M_0|ᵖ ≤ C_p E (∫₀ᵀ ∑ⱼ φⱼ² ds)^{p/2}` for
every `p > 0`. The right side may be infinite. -/
theorem lintegral_runningSup_sub_rpow_le (hd : HasItoDifferential hB T M (fun _ _ ↦ 0) φ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hp : 0 < p) :
    ∫⁻ ω, runningSup (fun s ↦ M s ω - M 0 ω) T ^ p ∂μ ≤ bdgConst p *
      ∫⁻ ω, (∫⁻ s in Ioc 0 T, ∑ j, ‖φ j s ω‖ₑ ^ 2 ∂timeMeasure) ^ (p / 2) ∂μ := by
  obtain ⟨N, A, hN, hNa, hNc, hN0, hA, h1, h2⟩ := hd.exists_isLocalBracket_nullAugmentation hBc
  have h := hA.lintegral_runningSup_rpow_le hN hNa hNc hN0 hp T
  rwa [lintegral_congr_ae (h1.mono fun ω h ↦ congrArg (· ^ p) h),
    lintegral_congr_ae (h2.mono fun ω h ↦ congrArg (· ^ (p / 2)) h)] at h

/-- **The lower Burkholder–Davis–Gundy inequality for a process without drift**: if
`dM = ∑ⱼ φⱼ dBʲ` on `[0, T]`, then `E (∫₀ᵀ ∑ⱼ φⱼ² ds)^{p/2} ≤ C_p E sup_{t ≤ T} |M_t - M_0|ᵖ` for
every `p > 0`. The right side may be infinite. -/
theorem lintegral_rpow_le_runningSup_sub (hd : HasItoDifferential hB T M (fun _ _ ↦ 0) φ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hp : 0 < p) :
    ∫⁻ ω, (∫⁻ s in Ioc 0 T, ∑ j, ‖φ j s ω‖ₑ ^ 2 ∂timeMeasure) ^ (p / 2) ∂μ ≤ bdgConst p *
      ∫⁻ ω, runningSup (fun s ↦ M s ω - M 0 ω) T ^ p ∂μ := by
  obtain ⟨N, A, hN, hNa, hNc, hN0, hA, h1, h2⟩ := hd.exists_isLocalBracket_nullAugmentation hBc
  have h := hA.lintegral_rpow_le hN hNa hNc hN0 hp T
  rwa [lintegral_congr_ae (h1.mono fun ω h ↦ congrArg (· ^ p) h),
    lintegral_congr_ae (h2.mono fun ω h ↦ congrArg (· ^ (p / 2)) h)] at h

/-! ### The start included -/

/-- **The maximum of a process without drift**: if `dM = ∑ⱼ φⱼ dBʲ` on `[0, T]`, then for every
`p > 0` the moment `E sup_{t ≤ T} |M_t|ᵖ` is at most `2ᵖ` times
`E |M_0|ᵖ + C_p E (∫₀ᵀ ∑ⱼ φⱼ² ds)^{p/2}`. -/
theorem lintegral_runningSup_rpow_le (hd : HasItoDifferential hB T M (fun _ _ ↦ 0) φ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hp : 0 < p) :
    ∫⁻ ω, runningSup (fun s ↦ M s ω) T ^ p ∂μ ≤ 2 ^ p * (∫⁻ ω, ‖M 0 ω‖ₑ ^ p ∂μ + bdgConst p *
      ∫⁻ ω, (∫⁻ s in Ioc 0 T, ∑ j, ‖φ j s ω‖ₑ ^ 2 ∂timeMeasure) ^ (p / 2) ∂μ) := by
  let D (ω : Ω) : ℝ≥0∞ := runningSup (fun s ↦ M s ω - M 0 ω) T
  have hle (ω : Ω) : runningSup (fun s ↦ M s ω) T ≤ 2 * max ‖M 0 ω‖ₑ (D ω) := by
    refine runningSup_le fun t ht ↦ ?_
    calc ‖M t ω‖ₑ = ‖M 0 ω + (M t ω - M 0 ω)‖ₑ := by rw [add_sub_cancel]
      _ ≤ ‖M 0 ω‖ₑ + ‖M t ω - M 0 ω‖ₑ := eNorm_add_le _ _
      _ ≤ max ‖M 0 ω‖ₑ (D ω) + max ‖M 0 ω‖ₑ (D ω) := add_le_add (le_max_left _ _)
        ((enorm_le_runningSup (fun s ↦ M s ω - M 0 ω) ht).trans (le_max_right _ _))
      _ = _ := (two_mul _).symm
  calc ∫⁻ ω, runningSup (fun s ↦ M s ω) T ^ p ∂μ
    _ ≤ ∫⁻ ω, 2 ^ p * (‖M 0 ω‖ₑ ^ p + D ω ^ p) ∂μ := by
      refine lintegral_mono fun ω ↦ (ENNReal.rpow_le_rpow (hle ω) hp.le).trans ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, (ENNReal.monotone_rpow_of_nonneg hp.le).map_max]
      gcongr
      exact max_le le_self_add le_add_self
    _ = 2 ^ p * (∫⁻ ω, ‖M 0 ω‖ₑ ^ p ∂μ + ∫⁻ ω, D ω ^ p ∂μ) := by
      rw [lintegral_const_mul' _ _ (by finiteness),
        lintegral_add_left' ((hd.aestronglyMeasurable hBc zero_le).eNorm.pow_const p)]
    _ ≤ _ := by
      gcongr
      exact hd.lintegral_runningSup_sub_rpow_le hBc hp

/-- **The start and the integrands of a process without drift**: if `dM = ∑ⱼ φⱼ dBʲ` on `[0, T]`,
then for every `p > 0` both `E |M_0|ᵖ` and `E (∫₀ᵀ ∑ⱼ φⱼ² ds)^{p/2}` are at most a constant times
`E sup_{t ≤ T} |M_t|ᵖ`. -/
theorem lintegral_rpow_le_runningSup (hd : HasItoDifferential hB T M (fun _ _ ↦ 0) φ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hp : 0 < p) :
    ∫⁻ ω, ‖M 0 ω‖ₑ ^ p ∂μ ≤ ∫⁻ ω, runningSup (fun s ↦ M s ω) T ^ p ∂μ ∧
      ∫⁻ ω, (∫⁻ s in Ioc 0 T, ∑ j, ‖φ j s ω‖ₑ ^ 2 ∂timeMeasure) ^ (p / 2) ∂μ
        ≤ 2 ^ p * bdgConst p * ∫⁻ ω, runningSup (fun s ↦ M s ω) T ^ p ∂μ := by
  refine ⟨lintegral_mono fun ω ↦ ?_, (hd.lintegral_rpow_le_runningSup_sub hBc hp).trans ?_⟩
  · gcongr
    exact enorm_le_runningSup (fun s ↦ M s ω) zero_le
  · rw [mul_comm (2 ^ p : ℝ≥0∞), mul_assoc, ← lintegral_const_mul' (2 ^ p) _ (by finiteness)]
    refine mul_le_mul_right (lintegral_mono fun ω ↦ ?_) _
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    refine ENNReal.rpow_le_rpow ?_ hp.le
    refine runningSup_le fun t ht ↦ eNorm_sub_le.trans ?_
    rw [two_mul]
    exact add_le_add (enorm_le_runningSup (fun s ↦ M s ω) ht)
      (enorm_le_runningSup (fun s ↦ M s ω) zero_le)

/-- **When the maximum has a moment.** If `dM = ∑ⱼ φⱼ dBʲ` on `[0, T]` and `p > 0`, then
`E sup_{t ≤ T} |M_t|ᵖ` is finite if and only if `E |M_0|ᵖ` and `E (∫₀ᵀ ∑ⱼ φⱼ² ds)^{p/2}` are. -/
theorem lintegral_runningSup_rpow_ne_top_iff (hd : HasItoDifferential hB T M (fun _ _ ↦ 0) φ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hp : 0 < p) :
    ∫⁻ ω, runningSup (fun s ↦ M s ω) T ^ p ∂μ ≠ ∞ ↔ ∫⁻ ω, ‖M 0 ω‖ₑ ^ p ∂μ ≠ ∞ ∧
      ∫⁻ ω, (∫⁻ s in Ioc 0 T, ∑ j, ‖φ j s ω‖ₑ ^ 2 ∂timeMeasure) ^ (p / 2) ∂μ ≠ ∞ := by
  obtain ⟨h1, h2⟩ := hd.lintegral_rpow_le_runningSup hBc hp
  refine ⟨fun h ↦ ⟨ne_top_of_le_ne_top h h1, ne_top_of_le_ne_top ?_ h2⟩, fun ⟨h, h'⟩ ↦
    ne_top_of_le_ne_top ?_ (hd.lintegral_runningSup_rpow_le hBc hp)⟩ <;> finiteness

/-! ### True martingales -/

/-- **A process without drift whose maximum is integrable is a martingale.** Let the filtration
contain the null sets, `dM = ∑ⱼ φⱼ dBʲ` on `[0, T]` and `E sup_{t ≤ T} |M_t|` be finite. Then
there is a martingale `N` with continuous paths that almost surely agrees with `M` stopped at `T`,
at all times at once. So all values of `N` are dominated by one integrable variable. -/
theorem exists_martingale_of_lintegral_runningSup_ne_top (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hd : HasItoDifferential hB T M (fun _ _ ↦ 0) φ) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hM : ∫⁻ ω, runningSup (fun s ↦ M s ω) T ∂μ ≠ ∞) :
    ∃ N : ℝ≥0 → Ω → ℝ, Martingale N ℱ μ ∧ (∀ ω, Continuous fun t ↦ N t ω) ∧
      ∀ᵐ ω ∂μ, ∀ t, N t ω = M (min t T) ω := by
  obtain ⟨Z, hZa, hZc, hZ⟩ := hd.exists_version hBc h0
  obtain ⟨L, hL, hLa, hLc, -, -, hLM⟩ := hd.exists_isLocalMartingale h0 hBc
  have hNM : ∀ᵐ ω ∂μ, ∀ t, Z 0 ω + L t ω = M (min t T) ω := by
    filter_upwards [hZ, hLM] with ω h1 h2 t
    rw [h2, h1 0 zero_le, driftPath, integral_zero, add_zero]
  let R (ω : Ω) : ℝ≥0∞ := runningSup (fun s ↦ Z s ω) T
  have hRm : Measurable R := measurable_runningSup (fun s ↦ (hZa s).mono (ℱ.le s)) hZc
    measurable_const measurable_id
  have hR : ∫⁻ ω, R ω ∂μ ≠ ∞ := by
    rwa [lintegral_congr_ae (hZ.mono fun ω h ↦ runningSup_congr h)]
  have hbound : ∀ᵐ ω ∂μ, ∀ t, ‖Z 0 ω‖ ≤ (R ω).toReal ∧ ‖Z 0 ω + L t ω‖ ≤ (R ω).toReal := by
    filter_upwards [hZ, hNM, ae_lt_top hRm hR] with ω h1 h2 h3 t
    rw [h2, ← h1 _ (min_le_right t T)]
    simp only [← toReal_eNorm]
    exact ⟨ENNReal.toReal_mono h3.ne (enorm_le_runningSup (fun s ↦ Z s ω) zero_le),
      ENNReal.toReal_mono h3.ne (enorm_le_runningSup (fun s ↦ Z s ω) (min_le_right t T))⟩
  have hRi : Integrable (fun ω ↦ (R ω).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hRm.aemeasurable hR
  have hLm : Martingale L ℱ μ := by
    refine (hL.mono fun _ h ↦ h.1).martingale_of_dominated hLa fun _ ↦
      ⟨fun ω ↦ (R ω).toReal + (R ω).toReal, hRi.add hRi, hbound.mono fun ω h t _ ↦ ?_⟩
    calc ‖L t ω‖ = ‖Z 0 ω + L t ω - Z 0 ω‖ := by rw [add_sub_cancel_left]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (h t).2 (h t).1)
  have hZ0 : Integrable (Z 0) μ := hRi.mono' ((hZa 0).mono (ℱ.le 0)).aestronglyMeasurable
    (hbound.mono fun ω h ↦ (h 0).1)
  exact ⟨_, (martingale_const_fun ℱ μ (hZa 0) hZ0).add hLm,
    fun ω ↦ continuous_const.add (hLc ω), hNM⟩

/-- **The conditional means of the terminal value.** If `dM = ∑ⱼ φⱼ dBʲ` on `[0, T]` and
`E sup_{t ≤ T} |M_t| < ∞`, then `M_t = E[M_T | ℱ_t]` almost surely for every `t ≤ T`. The filtration
need not contain the null sets. -/
theorem ae_eq_condExp_of_lintegral_runningSup_ne_top
    (hd : HasItoDifferential hB T M (fun _ _ ↦ 0) φ) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hM : ∫⁻ ω, runningSup (fun s ↦ M s ω) T ∂μ ≠ ∞) {t : ℝ≥0} (ht : t ≤ T) :
    M t =ᵐ[μ] μ[M T | ℱ t] := by
  obtain ⟨N, hN, -, hNM⟩ := exists_martingale_of_lintegral_runningSup_ne_top le_sup_right
    (hd.nullAugmentation hBc) hBc hM
  have h1 {s : ℝ≥0} (hs : s ≤ T) : N s =ᵐ[μ] M s :=
    hNM.mono fun ω h ↦ by rw [h s, min_eq_left hs]
  exact (h1 ht).symm.trans ((hN.condExp_ae_eq ht).symm.trans ((condExp_congr_ae (h1 le_rfl)).trans
    (ItoLocalMartingale.condExp_sup_nulls (ℱ.le t)
      ((integrable_congr (h1 le_rfl)).1 (hN.integrable T)))))

/-- A process with a differential that consists of conditional means has a version that is a
martingale with continuous paths for the filtration with the null sets. -/
private theorem exists_martingale_of_ae_eq_condExp (hd : HasItoDifferential hB T M (fun _ _ ↦ 0) φ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hM : ∀ t ≤ T, M t =ᵐ[μ] μ[M T | ℱ t]) :
    ∃ N : ℝ≥0 → Ω → ℝ, Martingale N (ItoLocalMartingale.nullAugmentation ℱ μ) μ ∧
      (∀ ω, Continuous fun t ↦ N t ω) ∧ ∀ᵐ ω ∂μ, ∀ t, N t ω = M (min t T) ω := by
  obtain ⟨Z, hZa, hZc, hZ⟩ := (hd.nullAugmentation hBc).exists_version hBc le_sup_right
  have hMT : Integrable (M T) μ := (integrable_congr (hM T le_rfl)).2 integrable_condExp
  refine ⟨fun t ↦ Z (min t T), (martingale_min_of_martingale (martingale_condExp (M T)
    (ItoLocalMartingale.nullAugmentation ℱ μ) μ) T).congr_ae
      (fun t ↦ (hZa _).mono (Filtration.mono _ (min_le_left _ _))) fun t ↦ ?_,
    fun ω ↦ (hZc ω).comp (continuous_id.min continuous_const),
    hZ.mono fun ω h t ↦ h _ (min_le_right _ _)⟩
  have h1 : Z (min t T) =ᵐ[μ] M (min t T) := hZ.mono fun ω h ↦ h _ (min_le_right _ _)
  exact (ItoLocalMartingale.condExp_sup_nulls (ℱ.le _) hMT).trans
    ((hM _ (min_le_right _ _)).symm.trans h1.symm)

/-- **Doob's inequality for a process without drift**: if `dM = ∑ⱼ φⱼ dBʲ` on `[0, T]` and
`M_t = E[M_T | ℱ_t]` almost surely for every `t ≤ T`, then for `p > 1`
`E sup_{t ≤ T} |M_t|ᵖ ≤ (p / (p - 1))ᵖ E |M_T|ᵖ`. -/
theorem lintegral_runningSup_rpow_le_terminal (hd : HasItoDifferential hB T M (fun _ _ ↦ 0) φ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hM : ∀ t ≤ T, M t =ᵐ[μ] μ[M T | ℱ t])
    (hp : 1 < p) :
    ∫⁻ ω, runningSup (fun s ↦ M s ω) T ^ p ∂μ
      ≤ ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ ω, ‖M T ω‖ₑ ^ p ∂μ := by
  obtain ⟨N, hN, hNc, hNM⟩ := hd.exists_martingale_of_ae_eq_condExp hBc hM
  have h1 : ∫⁻ ω, runningSup (fun s ↦ N s ω) T ^ p ∂μ
      ≤ ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ ω, ‖N T ω‖ₑ ^ p ∂μ :=
    hN.lintegral_iSup_le_enorm_rpow_le T (fun ω ↦ (hNc ω).isCadlag.isRightContinuous) hp
  have h2 : ∀ᵐ ω ∂μ, ∀ t ≤ T, N t ω = M t ω :=
    hNM.mono fun ω h t ht ↦ by rw [h t, min_eq_left ht]
  rw [lintegral_congr_ae (h2.mono fun ω h ↦ congrArg (· ^ p) (runningSup_congr h))] at h1
  exact h1.trans_eq (congrArg _ (lintegral_congr_ae (h2.mono fun ω h ↦ by simp only [h T le_rfl])))

/-- **Doob's inequality for a process without drift, at the exponent one**: if `dM = ∑ⱼ φⱼ dBʲ` on
`[0, T]` and `M_t = E[M_T | ℱ_t]` almost surely for every `t ≤ T`, then
`E sup_{t ≤ T} |M_t| ≤ e / (e - 1) (1 + E |M_T| log⁺ |M_T|)`. -/
theorem lintegral_runningSup_le_posLog_terminal (hd : HasItoDifferential hB T M (fun _ _ ↦ 0) φ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hM : ∀ t ≤ T, M t =ᵐ[μ] μ[M T | ℱ t]) :
    ∫⁻ ω, runningSup (fun s ↦ M s ω) T ∂μ ≤ ENNReal.ofReal (Real.exp 1 / (Real.exp 1 - 1)) *
      (1 + ∫⁻ ω, ENNReal.ofReal (‖M T ω‖ * Real.posLog ‖M T ω‖) ∂μ) := by
  obtain ⟨N, hN, hNc, hNM⟩ := hd.exists_martingale_of_ae_eq_condExp hBc hM
  have h1 : ∫⁻ ω, runningSup (fun s ↦ N s ω) T ∂μ ≤ _ :=
    hN.lintegral_iSup_le_posLog_le T fun ω ↦ (hNc ω).isCadlag.isRightContinuous
  have h2 : ∀ᵐ ω ∂μ, ∀ t ≤ T, N t ω = M t ω :=
    hNM.mono fun ω h t ht ↦ by rw [h t, min_eq_left ht]
  rw [measure_univ, lintegral_congr_ae (h2.mono fun ω h ↦ runningSup_congr h)] at h1
  exact h1.trans_eq (congrArg (fun a ↦ _ * (1 + a))
    (lintegral_congr_ae (h2.mono fun ω h ↦ by simp only [h T le_rfl])))

/-- **The terminal value from the start and the integrands**: if `dM = ∑ⱼ φⱼ dBʲ` on `[0, T]`, then
for every `p > 0` the moment `E |M_T|ᵖ` is at most `2ᵖ` times
`E |M_0|ᵖ + C_p E (∫₀ᵀ ∑ⱼ φⱼ² ds)^{p/2}`. -/
theorem lintegral_rpow_terminal_le (hd : HasItoDifferential hB T M (fun _ _ ↦ 0) φ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hp : 0 < p) :
    ∫⁻ ω, ‖M T ω‖ₑ ^ p ∂μ ≤ 2 ^ p * (∫⁻ ω, ‖M 0 ω‖ₑ ^ p ∂μ + bdgConst p *
      ∫⁻ ω, (∫⁻ s in Ioc 0 T, ∑ j, ‖φ j s ω‖ₑ ^ 2 ∂timeMeasure) ^ (p / 2) ∂μ) :=
  (lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow
    (enorm_le_runningSup (fun s ↦ M s ω) le_rfl) hp.le).trans
      (hd.lintegral_runningSup_rpow_le hBc hp)

/-- **The start and the integrands from the terminal value**: if `dM = ∑ⱼ φⱼ dBʲ` on `[0, T]` and
`M_t = E[M_T | ℱ_t]` almost surely for every `t ≤ T`, then for `p > 1` the sum
`E |M_0|ᵖ + E (∫₀ᵀ ∑ⱼ φⱼ² ds)^{p/2}` is at most a constant times `E |M_T|ᵖ`. The constant depends on
`p` only. -/
theorem lintegral_rpow_add_le_terminal (hd : HasItoDifferential hB T M (fun _ _ ↦ 0) φ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hM : ∀ t ≤ T, M t =ᵐ[μ] μ[M T | ℱ t])
    (hp : 1 < p) :
    ∫⁻ ω, ‖M 0 ω‖ₑ ^ p ∂μ
      + ∫⁻ ω, (∫⁻ s in Ioc 0 T, ∑ j, ‖φ j s ω‖ₑ ^ 2 ∂timeMeasure) ^ (p / 2) ∂μ
      ≤ (1 + 2 ^ p * bdgConst p) * ENNReal.ofReal ((p / (p - 1)) ^ p)
        * ∫⁻ ω, ‖M T ω‖ₑ ^ p ∂μ := by
  obtain ⟨h1, h2⟩ := hd.lintegral_rpow_le_runningSup hBc (one_pos.trans hp)
  refine (add_le_add h1 h2).trans ?_
  rw [← one_add_mul, mul_assoc]
  gcongr
  exact hd.lintegral_runningSup_rpow_le_terminal hBc hM hp

/-- **The integrands of a square-integrable martingale** are square integrable in time and outcome:
if a martingale has the differential `dM = ∑ⱼ φⱼ dBʲ` on `[0, T]` and `M_T` is square integrable,
then `E ∫₀ᵀ φⱼ² ds < ∞` for every `j`. This is `lintegral_rpow_add_le_terminal` for `p = 2`. -/
theorem lintegral_sq_ne_top_of_martingale (hd : HasItoDifferential hB T M (fun _ _ ↦ 0) φ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hM : Martingale M ℱ μ) (hM2 : MemLp (M T) 2 μ)
    (j : J) : ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖φ j s ω‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞ := by
  have h := hd.lintegral_rpow_add_le_terminal hBc (fun t ht ↦ (hM.condExp_ae_eq ht).symm)
    one_lt_two
  have hC : ((1 : ℝ≥0∞) + 2 ^ (2 : ℝ) * bdgConst 2) * ENNReal.ofReal ((2 / (2 - 1)) ^ (2 : ℝ))
      * ∫⁻ ω, ‖M T ω‖ₑ ^ (2 : ℝ) ∂μ ≠ ∞ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg zero_le_two ENNReal.ofNat_ne_top)
        ENNReal.coe_ne_top⟩) ENNReal.ofReal_ne_top) ?_
    simpa only [ENNReal.toReal_ofNat] using (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top
      two_ne_zero ENNReal.ofNat_ne_top hM2.eLpNorm_lt_top).ne
  have h2 := ne_top_of_le_ne_top hC (le_add_self.trans h)
  simp only [div_self (two_ne_zero' ℝ), ENNReal.rpow_one] at h2
  exact ne_top_of_le_ne_top h2 (lintegral_mono fun ω ↦ lintegral_mono fun s ↦
    Finset.single_le_sum (f := fun j ↦ ‖φ j s ω‖ₑ ^ 2) (fun _ _ ↦ zero_le) (Finset.mem_univ j))

/-- **True martingales without a second moment.** Let the `φⱼ` be predictable with
`E (∫₀ᵀ ∑ⱼ φⱼ² ds)^{1/2} < ∞` and let `x` be integrable and known at time zero. Then there is a
martingale `M` with continuous paths and `M_0 = x` that has the differential `∑ⱼ φⱼ dBʲ` on
`[0, T]`, and `E sup_{t ≤ T} |M_t| < ∞`. -/
theorem exists_martingale_of_lintegral_rpow_ne_top (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hφ : ∀ j, IsStronglyPredictable ℱ (φ j))
    (hφ1 : ∫⁻ ω, (∫⁻ s in Ioc 0 T, ∑ j, ‖φ j s ω‖ₑ ^ 2 ∂timeMeasure) ^ (1 / 2 : ℝ) ∂μ ≠ ∞)
    {x : Ω → ℝ} (hx : Measurable[ℱ 0] x) (hxi : Integrable x μ) :
    ∃ M : ℝ≥0 → Ω → ℝ, Martingale M (ItoLocalMartingale.nullAugmentation ℱ μ) μ ∧
      (∀ ω, Continuous fun t ↦ M t ω) ∧ M 0 =ᵐ[μ] x ∧
      HasItoDifferential hB.nullAugmentation T M (fun _ _ ↦ 0) φ ∧
      ∫⁻ ω, runningSup (fun s ↦ M s ω) T ∂μ ≠ ∞ := by
  have hle (t : ℝ≥0) : ℱ t ≤ ItoLocalMartingale.nullAugmentation ℱ μ t := le_sup_left
  have hφL := predictableMemLp_of_lintegral_energy_rpow_ne_top one_half_pos hφ hφ1
  choose γ hγ he using fun j ↦ (hφL j).exists_pathwiseSquareIntegrable
  let X (t : ℝ≥0) (ω : Ω) : ℝ :=
    x ω + ∑ j, localItoMod (hB.nullAugmentation.filtered j) (hγ j) t ω
  have hX : HasItoDifferential hB.nullAugmentation T X (fun _ _ ↦ 0) φ :=
    .of_eq (hx.mono (hle 0) le_rfl) (.const 0) hγ he
      (ae_of_all _ fun ω t _ ↦ by simp only [X, driftPath, integral_zero, add_zero])
  have hX0 : X 0 =ᵐ[μ] x := by
    filter_upwards [ae_all_iff.2 fun j ↦ localItoMod_zero_ae (hB.nullAugmentation.filtered j)
      (hBc j) (hγ j)] with ω h
    simp only [X, Finset.sum_eq_zero fun j _ ↦ h j, add_zero]
  have hXs : ∫⁻ ω, runningSup (fun s ↦ X s ω) T ∂μ ≠ ∞ := by
    have h1 := (hX.lintegral_runningSup_rpow_ne_top_iff hBc one_pos).2 ⟨?_, hφ1⟩
    · simpa only [ENNReal.rpow_one] using h1
    · simp only [ENNReal.rpow_one]
      rw [lintegral_congr_ae (hX0.mono fun ω h ↦ by rw [h])]
      exact hxi.2.ne
  obtain ⟨N, hN, hNc, hNX⟩ :=
    hX.exists_martingale_of_lintegral_runningSup_ne_top le_sup_right hBc hXs
  have hNX' : ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = N t ω :=
    hNX.mono fun ω h t ht ↦ by rw [h t, min_eq_left ht]
  have hN0 : N 0 =ᵐ[μ] X 0 := hNX'.mono fun ω h ↦ (h 0 zero_le).symm
  refine ⟨N, hN, hNc, hN0.trans hX0,
    hX.congr hNX' (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl)
      fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl, ?_⟩
  rwa [← lintegral_congr_ae (hNX'.mono fun ω h ↦ runningSup_congr h)]

end HasItoDifferential

end MathFinLib
