/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoMoments
public import MathFinLib.Probability.Brownian.SDE.ItoSolution
public import MathFinLib.Probability.Brownian.SDE.LipschitzEstimate
public import MathFinLib.Probability.Brownian.SDE.PicardIteration

/-!
# Moments of every order of the solutions of Lipschitz equations

Let `D` be continuous and adapted with the Itô differential `β ds + γ dB` on `[0, T]`, for a finite
Brownian family with continuous paths, and let `‖β‖, ‖γ‖ ≤ K sup_{r ≤ s} ‖D r‖ + G s`, where `G` may
be random. For `p ≥ 2`

`E sup_{t ≤ T} ‖D t‖^p ≤ C (E ‖D 0‖^p + E ∫₀ᵀ G^p ds)`.

With `G = 0` it is the stability of a Lipschitz equation in its start. With a `G` that is not zero
it is the stability in the coefficients, and the estimate for a linear equation along another
solution. All inequalities are in `ℝ≥0∞`. Nothing is assumed about the finiteness of their right
sides or about the measurability of `G`, and the filtration is arbitrary. The stochastic integrals
are bounded by the Burkholder-Davis-Gundy inequality (`ItoMoments`).

The last part is about equations with random coefficients: a process with given integrands, a
solution for random Lipschitz coefficients by Picard iteration, and the estimate for a linear
equation.

## Main definitions

* `lpStepConst`, `lpConst`: the constants. They depend on the dimensions, on `T`, on `p`, and the
  second one on `K`.

## Main results

* `lintegral_runningSup_rpow_le`: the basic estimate of order `p`, up to a stopping time.
* `lintegral_runningSup_rpow_le_of_affine`: the a priori bound of order `p`.
* `IsSDESolution.lintegral_runningSup_sub_rpow_le`: stability in the start and the coefficients.
* `IsSDESolution.lintegral_runningSup_rpow_le`: the moments of a solution.
* `exists_hasItoDifferential_of_lipschitzWith`: existence for random Lipschitz coefficients.
* `lintegral_runningSup_rpow_le_of_linear`: the estimate for a linear equation with random
  coefficients.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Problem 5.3.15
* [P. E. Protter, *Stochastic Integration and Differential Equations*][Protter2005], Chapter V

## Tags

stochastic differential equation, Burkholder-Davis-Gundy inequality, moments, stability, Gronwall
lemma, MSC 60H10, MSC 60H05
-/

@[expose] public section

noncomputable section

namespace MathFinLib.FilteredIto

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.AdaptedDrift (driftPath)
open MathFinLib.ItoLocalMartingale (nullsAlg nullAugmentation)
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.LocalIto
  MathFinLib.FilteredIto.CommonPredictable MathFinLib.FilteredIto.CommonStopping
open scoped NNReal ENNReal

/-! ### The estimate -/

section Estimate

variable {Ω ι J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [Fintype ι] [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianFamily B ℱ μ} {T K : ℝ≥0} {p : ℝ} {D : ℝ≥0 → Ω → ι → ℝ}
  {β : ℝ≥0 → Ω → ι → ℝ} {γ : ℝ≥0 → Ω → ι → J → ℝ} {G : ℝ≥0 → Ω → ℝ≥0∞}

/-- The constant of the basic estimate of order `p`. -/
def lpStepConst (ι J : Type*) [Fintype ι] [Fintype J] (T : ℝ≥0) (p : ℝ) : ℝ≥0 :=
  4 ^ (p - 1) * (1 + T ^ (p - 1) + Fintype.card ι ^ p *
    (bdgConst p * (Fintype.card J ^ (p / 2) * T ^ (p / 2 - 1))))

/-- **The basic estimate of order `p ≥ 2`.** Let `D` have the Itô differential `β ds + γ dB` on
`[0, T]`, for a finite Brownian family with continuous paths, with `‖β‖, ‖γ‖ ≤ G` for almost all
times, almost surely. Let `t ≤ T` and let `τ` be a stopping time. Then the `p`-th moment of the
maximum of `D` up to `t ∧ τ` is at most a constant times `E‖D 0‖^p + E ∫₀^{t ∧ τ} G^p`. The constant
depends on the dimensions, on `T` and on `p` only, and nothing else is assumed of `G`. -/
theorem lintegral_runningSup_rpow_le (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hp : 2 ≤ p)
    (hD : ∀ i, HasItoDifferential hB T (fun t ω ↦ D t ω i) (fun s ω ↦ β s ω i)
      fun j s ω ↦ γ s ω i j)
    (hβG : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, ‖β s ω‖ₑ ≤ G s ω)
    (hγG : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, ‖γ s ω‖ₑ ≤ G s ω)
    {τ : Ω → ℝ≥0} (hτ : IsStop ℱ τ) {t : ℝ≥0} (ht : t ≤ T) :
    ∫⁻ ω, runningSup (fun s ↦ D s ω) (min t (τ ω)) ^ p ∂μ
      ≤ lpStepConst ι J T p * (∫⁻ ω, ‖D 0 ω‖ₑ ^ p ∂μ
        + ∫⁻ ω, ∫⁻ s in Ioc 0 (min t (τ ω)), G s ω ^ p ∂timeMeasure ∂μ) := by
  have hp0 : 0 < p := two_pos.trans_le hp
  have hp1 : 1 ≤ p := one_le_two.trans hp
  have hD0 : AEMeasurable (fun ω ↦ ‖D 0 ω‖ₑ) μ := (aemeasurable_pi_iff.2 fun i ↦
    ((hD i).aestronglyMeasurable hBc zero_le).aemeasurable).eNorm
  -- square integrable versions of the integrands, switched off after `τ`
  choose γ' hγ' hγe using fun (i : ι) (j : J) ↦ ((hD i).noise j).exists_pathwiseSquareIntegrable
  have hγτ (i : ι) (j : J) : PathwiseSquareIntegrable ℱ T
      fun s ω ↦ stopFactor τ (s, ω) * γ' i j s ω := (hγ' i j).stopFactor_mul hτ
  let N (i : ι) : ℝ≥0 → Ω → ℝ := fun s ω ↦ ∑ j, localItoMod (hB.filtered j) (hγτ i j) s ω
  let M (i : ι) (ω : Ω) : ℝ≥0∞ := runningSup (fun s ↦ N i s ω) t
  let A (ω : Ω) : ℝ≥0∞ := ∫⁻ s in Ioc 0 (min t (τ ω)), G s ω ^ p ∂timeMeasure
  have hmass (ω : Ω) : (timeMeasure.restrict (Ioc 0 (min t (τ ω)))) univ ≤ T := by
    rw [Measure.restrict_apply_univ, timeMeasure_Ioc, NNReal.coe_zero, sub_zero,
      ENNReal.ofReal_coe_nnreal]
    exact ENNReal.coe_le_coe.2 ((min_le_left _ _).trans ht)
  have hres (ω : Ω) : timeMeasure.restrict (Ioc 0 (min t (τ ω))) ≤ timeMeasureT T :=
    Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ((min_le_left _ _).trans ht))
  have hMm (i : ι) : AEMeasurable (M i) μ := by
    refine aemeasurable_runningSup (fun s ↦ ?_) ?_
    · exact (Finset.stronglyMeasurable_fun_sum _ fun j _ ↦ ((localItoMod_isStronglyPredictable
        (hB.filtered j) (hBc j) (hγτ i j)).stronglyAdapted s).mono (ℱ.le s)).aestronglyMeasurable
    · filter_upwards [ae_all_iff.2 fun j ↦
        localItoMod_continuousOn (hB.filtered j) (hBc j) (hγτ i j)] with ω h
      exact continuousOn_finsetSum _ fun j _ ↦ (h j).mono (Icc_subset_Icc_right ht)
  have hM (i : ι) : ∫⁻ ω, M i ω ^ p ∂μ
      ≤ (bdgConst p * (Fintype.card J ^ (p / 2) * T ^ (p / 2 - 1)) : ℝ≥0) * ∫⁻ ω, A ω ∂μ := by
    have hN : HasItoDifferential hB t (N i) (fun _ _ ↦ 0)
        fun j s ω ↦ stopFactor τ (s, ω) * γ' i j s ω :=
      (HasItoDifferential.of_eq (x := fun _ ↦ 0) measurable_const (.const 0) (hγτ i)
        (fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl)
        (ae_of_all _ fun ω s _ ↦ by simp [N, driftPath])).mono_horizon hBc ht
    have hN0 : ∀ᵐ ω ∂μ, N i 0 ω = 0 := by
      filter_upwards [ae_all_iff.2 fun j ↦
        localItoMod_zero_ae (hB.filtered j) (hBc j) (hγτ i j)] with ω h
      exact Finset.sum_eq_zero fun j _ ↦ h j
    refine (lintegral_congr_ae (g := fun ω ↦ runningSup (fun s ↦ N i s ω - N i 0 ω) t ^ p)
      (hN0.mono fun ω h ↦ by simp only [M, h, sub_zero])).trans_le
        ((hN.lintegral_runningSup_sub_rpow_le hBc hp0).trans ?_)
    rw [ENNReal.coe_mul, mul_assoc]
    refine mul_le_mul_right ?_ _
    rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hγG, ae_all_iff.2 (hγe i)] with ω h1 h2
    have h3 : ∫⁻ s in Ioc 0 t, ∑ j, ‖stopFactor τ (s, ω) * γ' i j s ω‖ₑ ^ 2 ∂timeMeasure
        ≤ Fintype.card J * ∫⁻ s in Ioc 0 (min t (τ ω)), G s ω ^ 2 ∂timeMeasure := by
      have h4 (s : ℝ≥0) : ∑ j, ‖stopFactor τ (s, ω) * γ' i j s ω‖ₑ ^ 2
          = (Iic (τ ω)).indicator (fun s ↦ ∑ j, ‖γ' i j s ω‖ₑ ^ 2) s := by
        by_cases hs : s ≤ τ ω <;> simp [stopFactor_apply, hs]
      simp only [h4]
      rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
        inter_comm, Ioc_inter_Iic, ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_mono (hres ω) h1, ae_mono (hres ω) (ae_all_iff.2 h2)] with s h5 h6
      refine (Finset.sum_le_card_nsmul _ _ (G s ω ^ 2) fun j _ ↦ ?_).trans_eq (by simp)
      rw [h6 j]
      exact pow_le_pow_left₀ zero_le ((eNorm_le_iff_norm_le.2 ((norm_le_pi_norm (γ s ω i) j).trans
        (norm_le_pi_norm (γ s ω) i))).trans h5) 2
    refine (ENNReal.rpow_le_rpow h3 (by positivity)).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.coe_mul, mul_assoc,
      ENNReal.coe_rpow_of_nonneg _ (by positivity), ENNReal.coe_natCast]
    refine mul_le_mul_right ?_ _
    refine (rpow_lintegral_le_measure_univ_rpow_mul _ _
      (by linarith)).trans ?_
    have h5 (s : ℝ≥0) : (G s ω ^ 2) ^ (p / 2) = G s ω ^ p := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      congr 1
      push_cast
      ring
    simp only [h5]
    refine mul_le_mul_left ?_ _
    rw [ENNReal.coe_rpow_of_nonneg _ (by linarith)]
    exact ENNReal.rpow_le_rpow (hmass ω) (by linarith)
  -- the bound on each path
  have hpath : ∀ᵐ ω ∂μ, runningSup (fun s ↦ D s ω) (min t (τ ω)) ^ p
      ≤ (4 ^ (p - 1) : ℝ≥0) * (‖D 0 ω‖ₑ ^ p + ((T ^ (p - 1) : ℝ≥0) * A ω
        + (Fintype.card ι ^ (p - 1) : ℝ≥0) * ∑ i, M i ω ^ p)) := by
    have heq (i : ι) := (hD i).ae_forall_eq hBc (hγ' i) (hγe i)
    have hstop (i : ι) (j : J) := localItoMod_eq_until (hB.filtered j) (hBc j) (hγ' i j)
      (hγτ i j) hτ (ae_of_all _ fun ω s _ hs ↦ by rw [stopFactor_apply, ite_eq_left hs, one_mul])
    filter_upwards [ae_all_iff.2 heq, ae_all_iff.2 fun i ↦ ae_all_iff.2 (hstop i), hβG]
      with ω h1 h2 hω
    have h3 : runningSup (fun s ↦ D s ω) (min t (τ ω))
        ≤ ‖D 0 ω‖ₑ + ∫⁻ s in Ioc 0 (min t (τ ω)), G s ω ∂timeMeasure + ∑ i, M i ω := by
      refine runningSup_le fun s hs ↦ ?_
      rw [← edist_zero_right]
      refine edist_pi_le_iff.2 fun i ↦ ?_
      rw [Pi.zero_apply, edist_zero_right]
      have hst : s ≤ t := hs.trans (min_le_left _ _)
      rw [h1 i s (hst.trans ht)]
      refine (eNorm_add_le _ _).trans (add_le_add ((eNorm_add_le _ _).trans
        (add_le_add (eNorm_le_iff_norm_le.2 (norm_le_pi_norm _ i)) ?_)) ?_)
      · refine (eNorm_integral_le_lintegral_eNorm _).trans
          (le_trans ?_ (lintegral_mono_set (Ioc_subset_Ioc_right hs)))
        refine lintegral_mono_ae ?_
        filter_upwards [ae_mono (Measure.restrict_mono_set timeMeasure
          (Ioc_subset_Ioc_right (hst.trans ht))) hω] with r hr
        exact (eNorm_le_iff_norm_le.2 (norm_le_pi_norm _ i)).trans hr
      · refine le_trans ?_ (Finset.single_le_sum (f := fun i ↦ M i ω) (fun _ _ ↦ zero_le)
          (Finset.mem_univ i))
        rw [Finset.sum_congr rfl fun j _ ↦ h2 i j s (hst.trans ht) (hs.trans (min_le_right _ _))]
        exact enorm_le_runningSup (fun s ↦ N i s ω) hst
    refine (ENNReal.rpow_le_rpow h3 hp0.le).trans ?_
    have h4 (a b c : ℝ≥0∞) : (a + b + c) ^ p
        ≤ (4 ^ (p - 1) : ℝ≥0) * (a ^ p + (b ^ p + c ^ p)) := by
      have h5 : (1 : ℝ≥0∞) ≤ 2 ^ (p - 1) := ENNReal.one_le_rpow one_le_two (by linarith)
      have h6 : ((4 ^ (p - 1) : ℝ≥0) : ℝ≥0∞) = 2 ^ (p - 1) * 2 ^ (p - 1) := by
        rw [ENNReal.coe_rpow_of_nonneg _ (by linarith), ← ENNReal.mul_rpow_of_nonneg _ _
          (by linarith)]
        norm_num
      calc (a + b + c) ^ p ≤ 2 ^ (p - 1) * ((a + b) ^ p + c ^ p) :=
            ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp1
        _ ≤ 2 ^ (p - 1) * (2 ^ (p - 1) * (a ^ p + b ^ p) + 2 ^ (p - 1) * c ^ p) := by
            gcongr
            · exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp1
            · exact le_mul_of_one_le_left zero_le h5
        _ = _ := by rw [h6]; ring
    refine (h4 _ _ _).trans (mul_le_mul_right (add_le_add le_rfl (add_le_add ?_ ?_)) _)
    · refine (rpow_lintegral_le_measure_univ_rpow_mul _ _ hp1).trans
        (mul_le_mul_left ?_ _)
      rw [ENNReal.coe_rpow_of_nonneg _ (by linarith)]
      exact ENNReal.rpow_le_rpow (hmass ω) (by linarith)
    · refine (ENNReal.rpow_sum_le_const_mul_sum_rpow _ _ hp1).trans_eq ?_
      rw [ENNReal.coe_rpow_of_nonneg _ (by linarith), ENNReal.coe_natCast, Finset.card_univ]
  -- integration
  have hcard : (Fintype.card ι : ℝ≥0) ^ (p - 1) * Fintype.card ι = Fintype.card ι ^ p := by
    rw [← NNReal.rpow_add_one' (by simpa using hp0.ne'), sub_add_cancel]
  calc ∫⁻ ω, runningSup (fun s ↦ D s ω) (min t (τ ω)) ^ p ∂μ
    _ ≤ ∫⁻ ω, (4 ^ (p - 1) : ℝ≥0) * (‖D 0 ω‖ₑ ^ p + ((T ^ (p - 1) : ℝ≥0) * A ω
        + (Fintype.card ι ^ (p - 1) : ℝ≥0) * ∑ i, M i ω ^ p)) ∂μ := lintegral_mono_ae hpath
    _ = (4 ^ (p - 1) : ℝ≥0) * (∫⁻ ω, ‖D 0 ω‖ₑ ^ p ∂μ + ((T ^ (p - 1) : ℝ≥0) * ∫⁻ ω, A ω ∂μ
        + (Fintype.card ι ^ (p - 1) : ℝ≥0) * ∑ i, ∫⁻ ω, M i ω ^ p ∂μ)) := by
      rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_add_left' (hD0.pow_const p),
        lintegral_add_right', lintegral_const_mul' _ _ ENNReal.coe_ne_top,
        lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_finsetSum' _ fun i _ ↦
          (hMm i).pow_const p]
      exact (Finset.aemeasurable_fun_sum _ fun i _ ↦ (hMm i).pow_const p).const_mul _
    _ ≤ (4 ^ (p - 1) : ℝ≥0) * (∫⁻ ω, ‖D 0 ω‖ₑ ^ p ∂μ + ((T ^ (p - 1) : ℝ≥0) * ∫⁻ ω, A ω ∂μ
        + (Fintype.card ι ^ (p - 1) : ℝ≥0) * (Fintype.card ι *
          ((bdgConst p * (Fintype.card J ^ (p / 2) * T ^ (p / 2 - 1)) : ℝ≥0)
            * ∫⁻ ω, A ω ∂μ)))) := by
      gcongr
      refine (Finset.sum_le_sum fun i _ ↦ hM i).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ lpStepConst ι J T p * (∫⁻ ω, ‖D 0 ω‖ₑ ^ p ∂μ + ∫⁻ ω, A ω ∂μ) := by
      rw [lpStepConst, ← hcard]
      set c := bdgConst p * (Fintype.card J ^ (p / 2) * T ^ (p / 2 - 1))
      set x := ∫⁻ ω, ‖D 0 ω‖ₑ ^ p ∂μ
      set y := ∫⁻ ω, A ω ∂μ
      push_cast
      rw [mul_assoc]
      refine mul_le_mul_right ?_ _
      generalize ((T ^ (p - 1) : ℝ≥0) : ℝ≥0∞) = u
      generalize ((Fintype.card ι ^ (p - 1) : ℝ≥0) : ℝ≥0∞) = v
      calc x + (u * y + v * (Fintype.card ι * (c * y)))
        _ ≤ x + (u * y + v * (Fintype.card ι * (c * y)))
            + (u + v * Fintype.card ι * c) * x + y := by
          rw [add_assoc]
          exact le_self_add
        _ = _ := by ring

/-- The constant of the a priori bound of order `p`. -/
def lpConst (ι J : Type*) [Fintype ι] [Fintype J] (T K : ℝ≥0) (p : ℝ) : ℝ≥0 :=
  lpStepConst ι J T p * 2 ^ (p - 1)
    * (Real.exp (lpStepConst ι J T p * 2 ^ (p - 1) * K ^ p * T)).toNNReal

/-- **The a priori bound of order `p ≥ 2`.** Let a continuous adapted process `D` have the Itô
differential `β ds + γ dB` on `[0, T]`, with `‖β s‖, ‖γ s‖ ≤ K sup_{r ≤ s} ‖D r‖ + G s`. Then
`E sup_{t ≤ T} ‖D t‖^p ≤ C (E ‖D 0‖^p + E ∫₀ᵀ G^p ds)`. The inhomogeneity `G` may be random. -/
theorem lintegral_runningSup_rpow_le_of_affine (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hp : 2 ≤ p) (hDa : StronglyAdapted ℱ D) (hDc : ∀ ω, Continuous fun t ↦ D t ω)
    (hD : ∀ i, HasItoDifferential hB T (fun t ω ↦ D t ω i) (fun s ω ↦ β s ω i)
      fun j s ω ↦ γ s ω i j)
    (hβG : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, ‖β s ω‖ₑ ≤ K * runningSup (fun r ↦ D r ω) s + G s ω)
    (hγG : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, ‖γ s ω‖ₑ ≤ K * runningSup (fun r ↦ D r ω) s + G s ω) :
    ∫⁻ ω, runningSup (fun s ↦ D s ω) T ^ p ∂μ
      ≤ lpConst ι J T K p * (∫⁻ ω, ‖D 0 ω‖ₑ ^ p ∂μ
        + ∫⁻ ω, ∫⁻ s in Ioc 0 T, G s ω ^ p ∂timeMeasure ∂μ) := by
  have hp0 : 0 < p := two_pos.trans_le hp
  have hp1 : 1 ≤ p := one_le_two.trans hp
  have hDm (s : ℝ≥0) : StronglyMeasurable (D s) := (hDa s).mono (ℱ.le s)
  set c := lpStepConst ι J T p with hc
  set q : ℝ≥0 := 2 ^ (p - 1) with hq
  have hq1 : (1 : ℝ≥0∞) ≤ q := by
    rw [hq, ← ENNReal.coe_one]
    exact ENNReal.coe_le_coe.2 (NNReal.one_le_rpow one_le_two (by linarith))
  set x := ∫⁻ ω, ‖D 0 ω‖ₑ ^ p ∂μ with hx
  set y := ∫⁻ ω, ∫⁻ s in Ioc 0 T, G s ω ^ p ∂timeMeasure ∂μ with hy
  have hL : lpConst ι J T K p = c * q * (Real.exp (c * q * K ^ p * T)).toNNReal := by
    simp only [lpConst, c, q, NNReal.coe_rpow, NNReal.coe_ofNat]
  have hE : (0 : ℝ≥0∞) < (Real.exp (c * q * K ^ p * T)).toNNReal := by
    simp [Real.exp_pos]
  rcases eq_or_ne (x + y) ∞ with hinf | hfin
  · have hc0 : (c : ℝ≥0∞) ≠ 0 := by
      rw [hc, lpStepConst]
      simp only [ne_eq, ENNReal.coe_eq_zero, mul_eq_zero, not_or]
      exact ⟨(NNReal.rpow_pos (by norm_num)).ne', by positivity⟩
    rw [hinf, hL, ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.mul_top
      (mul_ne_zero (mul_ne_zero hc0 (zero_lt_one.trans_le hq1).ne') hE.ne')]
    exact le_top
  have hxfin : x ≠ ∞ := (ENNReal.add_ne_top.1 hfin).1
  obtain ⟨τ, hτ, -, hτb, hτT⟩ := exists_isStop_norm_le hDa hDc T
  have hSm (N : ℕ) : Measurable fun p' : Ω × ℝ≥0 ↦
      runningSup (fun s ↦ D s p'.1) (min p'.2 (τ N p'.1)) ^ p :=
    (measurable_runningSup hDm hDc (measurable_snd.min
      ((measurable_of_Iic fun r ↦ ℱ.le r _ (hτ N r)).comp measurable_fst))
      measurable_fst).pow_const p
  have hN (N : ℕ) : ∫⁻ ω, runningSup (fun s ↦ D s ω) (min T (τ N ω)) ^ p ∂μ
      ≤ lpConst ι J T K p * (x + y) := by
    let u (t : ℝ≥0) : ℝ≥0∞ := ∫⁻ ω, runningSup (fun s ↦ D s ω) (min t (τ N ω)) ^ p ∂μ
    have hu : Monotone u := fun s t hst ↦ lintegral_mono fun ω ↦
      ENNReal.rpow_le_rpow (runningSup_mono _ (min_le_min_right _ hst)) hp0.le
    have huM (t : ℝ≥0) : u t ≤ q * (x + (N : ℝ≥0∞) ^ p) := by
      calc u t ≤ ∫⁻ ω, q * (‖D 0 ω‖ₑ ^ p + (N : ℝ≥0∞) ^ p) ∂μ := by
            refine lintegral_mono fun ω ↦ ?_
            rw [hq, ENNReal.coe_rpow_of_nonneg _ (by linarith), ENNReal.coe_ofNat]
            refine (ENNReal.rpow_le_rpow (runningSup_le fun s hs ↦ ?_) hp0.le).trans
              (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp1)
            rcases (zero_le (a := s)).eq_or_lt with rfl | hs0
            · exact le_self_add
            · refine le_trans ?_ le_add_self
              rw [← ofReal_norm, ← ENNReal.ofReal_natCast]
              exact ENNReal.ofReal_le_ofReal (hτb N ω s hs0 (hs.trans (min_le_right _ _)))
        _ = _ := by
            rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_add_right _
              measurable_const, lintegral_const, measure_univ, mul_one]
    have hstep (t : ℝ≥0) (ht : t ≤ T) :
        u t ≤ (c * q : ℝ≥0) * (x + y) + (c * q * K ^ p : ℝ≥0) * ∫⁻ r in Ioc 0 t, u r
          ∂timeMeasure := by
      refine (lintegral_runningSup_rpow_le hBc hp hD hβG hγG (hτ N) ht).trans ?_
      have h1 : ∫⁻ ω, ∫⁻ s in Ioc 0 (min t (τ N ω)),
            (K * runningSup (fun r ↦ D r ω) s + G s ω) ^ p ∂timeMeasure ∂μ
          ≤ q * (K ^ p : ℝ≥0) * ∫⁻ r in Ioc 0 t, u r ∂timeMeasure + q * y := by
        calc _ ≤ ∫⁻ ω, (∫⁻ s in Ioc 0 t, q * (K ^ p : ℝ≥0) *
                runningSup (fun r ↦ D r ω) (min s (τ N ω)) ^ p ∂timeMeasure
              + ∫⁻ s in Ioc 0 T, q * G s ω ^ p ∂timeMeasure) ∂μ := by
              refine lintegral_mono fun ω ↦ ?_
              have hm : Measurable fun s ↦ q * (K ^ p : ℝ≥0) *
                  runningSup (fun r ↦ D r ω) (min s (τ N ω)) ^ p :=
                ((hSm N).comp measurable_prodMk_left).const_mul _
              refine le_trans ?_ (add_le_add (lintegral_mono_set
                (Ioc_subset_Ioc_right (min_le_left t (τ N ω)))) (lintegral_mono_set
                (Ioc_subset_Ioc_right ((min_le_left t (τ N ω)).trans ht))))
              rw [← lintegral_add_left hm]
              refine setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ?_
              refine (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp1).trans ?_
              rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, hq, ENNReal.coe_rpow_of_nonneg _
                (by linarith), ENNReal.coe_ofNat, ENNReal.coe_rpow_of_nonneg _ hp0.le, mul_add,
                ← mul_assoc]
              gcongr
              exact runningSup_mono _ (le_min le_rfl (hs.2.trans (min_le_right _ _)))
          _ = _ := by
              have hm : Measurable fun ω ↦ ∫⁻ s in Ioc 0 t, q * (K ^ p : ℝ≥0) *
                  runningSup (fun r ↦ D r ω) (min s (τ N ω)) ^ p ∂timeMeasure :=
                ((hSm N).const_mul _).lintegral_prod_right'
              rw [lintegral_add_left hm]
              simp only [lintegral_const_mul' _ _ ENNReal.coe_ne_top, mul_assoc]
              rw [lintegral_lintegral_swap (hSm N).aemeasurable]
      calc _ ≤ (c : ℝ≥0∞) * (x + (q * (K ^ p : ℝ≥0) * ∫⁻ r in Ioc 0 t, u r ∂timeMeasure
            + q * y)) := mul_le_mul_right (add_le_add le_rfl h1) _
        _ ≤ (c : ℝ≥0∞) * (q * x + (q * (K ^ p : ℝ≥0) * ∫⁻ r in Ioc 0 t, u r ∂timeMeasure
            + q * y)) := by
          gcongr
          exact le_mul_of_one_le_left zero_le hq1
        _ = _ := by
          push_cast
          ring
    have h2 := Volterra.le_mul_exp_of_le_add_lintegral hu.measurable
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.2
        ⟨hxfin, ENNReal.rpow_ne_top_of_nonneg hp0.le (ENNReal.natCast_ne_top N)⟩))
      (fun t _ ↦ huM t) hstep le_rfl
    refine h2.trans_eq ?_
    rw [hL, ENNReal.ofReal]
    push_cast
    ring
  refine lintegral_le_of_ae_eventually_le
    (fun N ↦ ((hSm N).comp measurable_prodMk_right).aemeasurable) (ae_of_all _ fun ω ↦ ?_) hN
  filter_upwards [hτT ω] with N h
  rw [Function.comp_apply, h, min_self]

end Estimate

/-! ### Solutions of Lipschitz equations -/

section Solution

variable {Ω ι J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [Fintype ι] [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianFamily B ℱ μ} {T K : ℝ≥0} {p : ℝ} {b b' : ℝ≥0 → (ι → ℝ) → ι → ℝ}
  {σ σ' : ℝ≥0 → (ι → ℝ) → ι → J → ℝ} {x y : Ω → ι → ℝ} {X Y : ℝ≥0 → Ω → ι → ℝ}

omit [IsProbabilityMeasure μ] in
private theorem ae_enorm_sub_le {E : Type*} [NormedAddCommGroup E] {f f' : ℝ≥0 → (ι → ℝ) → E}
    {G : ℝ≥0 → Ω → ℝ≥0∞} (hf : ∀ t ≤ T, LipschitzWith K (f t))
    (hfG : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, ‖f s (Y s ω) - f' s (Y s ω)‖ₑ ≤ G s ω) :
    ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, ‖f s (X s ω) - f' s (Y s ω)‖ₑ
      ≤ K * runningSup (fun r ↦ X r ω - Y r ω) s + G s ω := by
  filter_upwards [hfG] with ω h1
  filter_upwards [h1, ae_lt_timeMeasureT T] with s h2 h3
  calc ‖f s (X s ω) - f' s (Y s ω)‖ₑ
    _ = ‖(f s (X s ω) - f s (Y s ω)) + (f s (Y s ω) - f' s (Y s ω))‖ₑ := by
      rw [sub_add_sub_cancel]
    _ ≤ _ := (eNorm_add_le _ _).trans (add_le_add
      ((enorm_sub_le_of_lipschitzWith (hf s h3.le) _ _).trans (mul_le_mul_right
        (enorm_le_runningSup (fun r ↦ X r ω - Y r ω) le_rfl) _)) h2)

/-- **Stability of order `p ≥ 2` in the start and in the coefficients.** Let `X` solve the equation
of `(b, σ)` from `x` and `Y` that of `(b', σ')` from `y`, on `[0, T]` and with one Brownian family.
If `b` and `σ` are `K`-Lipschitz in the state, both drifts are jointly measurable (which the
estimate for `p = 2`, `IsSDESolution.lintegral_iSup_sub_sq_le`, does not ask), and the coefficients
differ by at most `G s` at the points `Y s`, then
`E sup_{t ≤ T} ‖X t - Y t‖^p ≤ C (E ‖x - y‖^p + E ∫₀ᵀ G^p ds)`. -/
theorem IsSDESolution.lintegral_runningSup_sub_rpow_le (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hp : 2 ≤ p) (hbm : Measurable (Function.uncurry b)) (hbm' : Measurable (Function.uncurry b'))
    (hb : ∀ t ≤ T, LipschitzWith K (b t)) (hσ : ∀ t ≤ T, LipschitzWith K (σ t))
    (hX : IsSDESolution hB b σ T x X) (hY : IsSDESolution hB b' σ' T y Y) {G : ℝ≥0 → Ω → ℝ≥0∞}
    (hbG : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, ‖b s (Y s ω) - b' s (Y s ω)‖ₑ ≤ G s ω)
    (hσG : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, ‖σ s (Y s ω) - σ' s (Y s ω)‖ₑ ≤ G s ω) :
    ∫⁻ ω, runningSup (fun t ↦ X t ω - Y t ω) T ^ p ∂μ
      ≤ lpConst ι J T K p * (∫⁻ ω, ‖x ω - y ω‖ₑ ^ p ∂μ
        + ∫⁻ ω, ∫⁻ s in Ioc 0 T, G s ω ^ p ∂timeMeasure ∂μ) := by
  have hD (i : ι) : HasItoDifferential hB T (fun t ω ↦ (X t ω - Y t ω) i)
      (fun s ω ↦ (b s (X s ω) - b' s (Y s ω)) i)
      fun j s ω ↦ (σ s (X s ω) - σ' s (Y s ω)) i j := by
    simpa only [Pi.sub_apply] using
      (hX.hasItoDifferential hBc hbm i).sub (hY.hasItoDifferential hBc hbm' i) hBc
  have h0 : ∫⁻ ω, ‖x ω - y ω‖ₑ ^ p ∂μ = ∫⁻ ω, ‖X 0 ω - Y 0 ω‖ₑ ^ p ∂μ := lintegral_congr_ae (by
    filter_upwards [hX.zero_ae hBc, hY.zero_ae hBc] with ω h1 h2
    simp only [h1, h2])
  rw [h0]
  exact lintegral_runningSup_rpow_le_of_affine (D := fun t ω ↦ X t ω - Y t ω) hBc hp
    (fun t ↦ (hX.adapted t).sub (hY.adapted t)) (fun ω ↦ (hX.continuous ω).sub (hY.continuous ω))
    hD (ae_enorm_sub_le hb hbG) (ae_enorm_sub_le hσ hσG)

/-- **The moments of a solution**: `E sup_{t ≤ T} ‖X t‖^p ≤ C (E ‖x‖^p + K^p T)` for `p ≥ 2`, with a
constant that depends on the dimensions, on `T`, `p` and the constant of the coefficients. -/
theorem IsSDESolution.lintegral_runningSup_rpow_le (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hp : 2 ≤ p) (hc : LipschitzCoeff b σ T K) (hX : IsSDESolution hB b σ T x X) :
    ∫⁻ ω, runningSup (fun t ↦ X t ω) T ^ p ∂μ
      ≤ lpConst ι J T K p * (∫⁻ ω, ‖x ω‖ₑ ^ p ∂μ + K ^ p * T) := by
  have hst : ∀ᵐ s ∂timeMeasureT T, s ≤ T := (ae_lt_timeMeasureT T).mono fun _ h ↦ h.le
  have hbd (ω : Ω) (s : ℝ≥0) : (K : ℝ≥0∞) * (‖X s ω‖ₑ + (1 : ℝ≥0))
      ≤ K * runningSup (fun r ↦ X r ω) s + K := by
    rw [mul_add, ENNReal.coe_one, mul_one]
    gcongr
    exact enorm_le_runningSup (fun r ↦ X r ω) le_rfl
  refine (lintegral_runningSup_rpow_le_of_affine (hB := hB) (K := K) (G := fun _ _ ↦ K) hBc hp
    hX.adapted hX.continuous (hX.hasItoDifferential hBc hc.measurable_drift)
    (ae_of_all _ fun ω ↦ hst.mono fun s hs ↦ (hc.enorm_drift_le hs _).trans (hbd ω s))
    (ae_of_all _ fun ω ↦ hst.mono fun s hs ↦ (hc.enorm_diffusion_le hs _).trans
      (hbd ω s))).trans_eq ?_
  congr 2
  · exact lintegral_congr_ae ((hX.zero_ae hBc).mono fun ω h ↦ by simp only [h])
  · simp [timeMeasure_Ioc]

end Solution

/-! ### Equations with random coefficients -/

section RandomCoefficients

variable {ι J Ω : Type*} [Fintype J] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
  {T K : ℝ≥0} {p : ℝ}

/-- **Every admissible pair of integrands is an Itô differential**: for a drift that is integrable
and a diffusion coefficient that is square integrable in time, both predictable, there is a
continuous adapted process with this differential that is almost surely equal to a given variable at
time zero. The variable is known at time zero, and the filtration contains the null sets there. -/
theorem exists_hasItoDifferential (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {x : Ω → ℝ} (hx : Measurable[ℱ 0] x)
    {a : ℝ≥0 → Ω → ℝ} {σ : J → ℝ≥0 → Ω → ℝ} (ha : PredictableMemLp ℱ μ T 1 a)
    (hσ : ∀ j, PredictableMemLp ℱ μ T 2 (σ j)) :
    ∃ X, StronglyAdapted ℱ X ∧ (∀ ω, Continuous fun t ↦ X t ω) ∧ X 0 =ᵐ[μ] x ∧
      HasItoDifferential hB T X a σ := by
  choose σ' hσ' hσe using fun j ↦ (hσ j).exists_pathwiseSquareIntegrable
  have h1 : HasItoDifferential hB T (fun t ω ↦ x ω + driftPath a t ω
      + ∑ j, localItoMod (hB.filtered j) (hσ' j) t ω) a σ :=
    .of_eq hx ha hσ' hσe (ae_of_all _ fun _ _ _ ↦ rfl)
  obtain ⟨Z, hZ, hZc, hZX⟩ := h1.exists_version hBc h0
  refine ⟨Z, hZ, hZc, ?_, h1.congr (hZX.mono fun ω h t ht ↦ (h t ht).symm)
    (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl) fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦
      rfl⟩
  filter_upwards [hZX, ae_all_iff.2 fun j ↦ localItoMod_zero_ae (hB.filtered j) (hBc j) (hσ' j)]
    with ω h2 h3
  rw [h2 0 zero_le, driftPath, Ioc_self, setIntegral_empty, add_zero,
    Finset.sum_eq_zero fun j _ ↦ h3 j, add_zero]

variable [Fintype ι]

/-- **Existence for random Lipschitz coefficients.** Let `β s ω` and `γ s ω` be `K`-Lipschitz
functions of the state, for `s ≤ T`, that give admissible integrands along every continuous adapted
process. Let the start `z` be known at time zero, and let the filtration contain the null sets
there. If `β` and `γ` are square integrable at `z`, in time and probability, there is a continuous
adapted process `Z` with `Z 0 = z` almost surely and with the Itô differential
`β s ω (Z s) ds + γ s ω (Z s) dB` on `[0, T]`. -/
theorem exists_hasItoDifferential_of_lipschitzWith (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hB : IsBrownianFamily B ℱ μ) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    {β : ℝ≥0 → Ω → (ι → ℝ) → ι → ℝ} {γ : ℝ≥0 → Ω → (ι → ℝ) → ι → J → ℝ}
    (hβ : ∀ s ≤ T, ∀ ω, LipschitzWith K (β s ω)) (hγ : ∀ s ≤ T, ∀ ω, LipschitzWith K (γ s ω))
    (hβp : ∀ Z : ℝ≥0 → Ω → ι → ℝ, StronglyAdapted ℱ Z → (∀ ω, Continuous fun t ↦ Z t ω) →
      ∀ i, PredictableMemLp ℱ μ T 1 fun s ω ↦ β s ω (Z s ω) i)
    (hγp : ∀ Z : ℝ≥0 → Ω → ι → ℝ, StronglyAdapted ℱ Z → (∀ ω, Continuous fun t ↦ Z t ω) →
      ∀ i j, PredictableMemLp ℱ μ T 2 fun s ω ↦ γ s ω (Z s ω) i j)
    {z : Ω → ι → ℝ} (hz : Measurable[ℱ 0] z) {G : ℝ≥0 → Ω → ℝ≥0∞}
    (hβG : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, ‖β s ω (z ω)‖ₑ ≤ G s ω)
    (hγG : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, ‖γ s ω (z ω)‖ₑ ≤ G s ω)
    (hfin : ∫⁻ ω, ∫⁻ s in Ioc 0 T, G s ω ^ (2 : ℝ) ∂timeMeasure ∂μ ≠ ∞) :
    ∃ Z, StronglyAdapted ℱ Z ∧ (∀ ω, Continuous fun t ↦ Z t ω) ∧ Z 0 =ᵐ[μ] z ∧
      ∀ i, HasItoDifferential hB T (fun t ω ↦ Z t ω i) (fun s ω ↦ β s ω (Z s ω) i)
        fun j s ω ↦ γ s ω (Z s ω) i j := by
  have hstop : IsStop ℱ fun _ : Ω ↦ T := fun r ↦ MeasurableSet.const _
  let R (Z Z' : ℝ≥0 → Ω → ι → ℝ) : Prop := Z' 0 =ᵐ[μ] z ∧
    ∀ i, HasItoDifferential hB T (fun t ω ↦ Z' t ω i) (fun s ω ↦ β s ω (Z s ω) i)
      fun j s ω ↦ γ s ω (Z s ω) i j
  have hstep (Z : ℝ≥0 → Ω → ι → ℝ) (hZ : StronglyAdapted ℱ Z)
      (hZc : ∀ ω, Continuous fun t ↦ Z t ω) :
      ∃ Z', StronglyAdapted ℱ Z' ∧ (∀ ω, Continuous fun t ↦ Z' t ω) ∧ R Z Z' := by
    choose Y hY hYc hY0 hYd using fun i ↦ exists_hasItoDifferential h0 hB hBc
      ((measurable_pi_apply i).comp hz) (hβp Z hZ hZc i) (hγp Z hZ hZc i)
    refine ⟨fun t ω i ↦ Y i t ω, fun t ↦ (@measurable_pi_iff _ _ _ (ℱ t) _ _).2
      (fun i ↦ (hY i t).measurable) |>.stronglyMeasurable, fun ω ↦ continuous_pi fun i ↦ hYc i ω,
      ?_, hYd⟩
    filter_upwards [ae_all_iff.2 hY0] with ω h
    exact funext h
  have hcontr (X Y X' Y' : ℝ≥0 → Ω → ι → ℝ) (hX : StronglyAdapted ℱ X)
      (hXc : ∀ ω, Continuous fun t ↦ X t ω) (hY : StronglyAdapted ℱ Y)
      (hYc : ∀ ω, Continuous fun t ↦ Y t ω) (hX' : R X X') (hY' : R Y Y') (t : ℝ≥0) (ht : t ≤ T) :
      ∫⁻ ω, runningSup (fun s ↦ X' s ω - Y' s ω) t ^ 2 ∂μ ≤ (lpStepConst ι J T 2 * K ^ 2 : ℝ≥0)
        * ∫⁻ r in Ioc 0 t, ∫⁻ ω, runningSup (fun s ↦ X s ω - Y s ω) r ^ 2 ∂μ ∂timeMeasure := by
    have hD0 : ∀ᵐ ω ∂μ, X' 0 ω - Y' 0 ω = 0 := by
      filter_upwards [hX'.1, hY'.1] with ω h1 h2
      rw [h1, h2, sub_self]
    have h1 := lintegral_runningSup_rpow_le (D := fun t ω ↦ X' t ω - Y' t ω)
      (β := fun s ω ↦ β s ω (X s ω) - β s ω (Y s ω)) (γ := fun s ω ↦ γ s ω (X s ω) - γ s ω (Y s ω))
      (G := fun s ω ↦ K * ‖X s ω - Y s ω‖ₑ) hBc le_rfl
      (fun i ↦ by simpa only [Pi.sub_apply] using (hX'.2 i).sub (hY'.2 i) hBc)
      (ae_of_all _ fun ω ↦ (ae_restrict_iff' measurableSet_Ioc).2 <| ae_of_all _ fun s hs ↦
        enorm_sub_le_of_lipschitzWith (hβ s hs.2 ω) _ _)
      (ae_of_all _ fun ω ↦ (ae_restrict_iff' measurableSet_Ioc).2 <| ae_of_all _ fun s hs ↦
        enorm_sub_le_of_lipschitzWith (hγ s hs.2 ω) _ _) hstop ht
    have hm : Measurable fun p : Ω × ℝ≥0 ↦ ‖X p.2 p.1 - Y p.2 p.1‖ₑ ^ 2 :=
      ((stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
        (u := fun s ω ↦ X s ω - Y s ω) (fun ω ↦ (hXc ω).sub (hYc ω))
        fun s ↦ ((hX s).sub (hY s)).mono (ℱ.le s)).comp_measurable
          measurable_swap).eNorm.pow_const 2
    simp only [min_eq_left ht, ENNReal.rpow_two, mul_pow] at h1
    have h2 : ∫⁻ ω, ‖X' 0 ω - Y' 0 ω‖ₑ ^ 2 ∂μ = 0 := by
      rw [lintegral_congr_ae (g := fun _ ↦ 0) (hD0.mono fun ω h ↦ by simp [h]), lintegral_zero]
    rw [h2, zero_add] at h1
    refine h1.trans ?_
    simp_rw [lintegral_const_mul' _ _ (by finiteness : (K : ℝ≥0∞) ^ 2 ≠ ∞)]
    rw [lintegral_lintegral_swap hm.aemeasurable, ENNReal.coe_mul, ENNReal.coe_pow, mul_assoc]
    gcongr with r ω
    exact enorm_le_runningSup (fun s ↦ X s ω - Y s ω) le_rfl
  have hfinR (Z : ℝ≥0 → Ω → ι → ℝ) (hZ : R (fun _ ↦ z) Z) :
      ∫⁻ ω, runningSup (fun s ↦ Z s ω - z ω) T ^ 2 ∂μ ≠ ∞ := by
    have h1 := lintegral_runningSup_rpow_le (hB := hB) (D := fun t ω ↦ Z t ω - z ω)
      (β := fun s ω ↦ β s ω (z ω)) (γ := fun s ω ↦ γ s ω (z ω)) (G := G) hBc le_rfl (fun i ↦ ?_)
      hβG hγG hstop le_rfl
    · simp only [min_self, ENNReal.rpow_two] at h1
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ?_) h1
      have h2 : ∫⁻ ω, ‖Z 0 ω - z ω‖ₑ ^ 2 ∂μ = 0 := by
        rw [lintegral_congr_ae (g := fun _ ↦ 0) (hZ.1.mono fun ω h ↦ by simp [h]), lintegral_zero]
      rw [h2, zero_add]
      simpa only [ENNReal.rpow_two] using hfin
    · have h2 := (hZ.2 i).sub (.of_driftPath (x := fun ω ↦ z ω i) (a := fun _ _ ↦ 0) hB hBc
        ((measurable_pi_apply i).comp hz) (.const 0)
        (ae_of_all _ fun ω t _ ↦ by simp [driftPath]) (X := fun _ ω ↦ z ω i)) hBc
      simpa only [Pi.sub_apply, sub_zero] using h2
  obtain ⟨X, X', hX, hXc, ⟨hX0, hXd⟩, hXX'⟩ := exists_fixedPoint_of_lintegral_runningSup_sub_sq_le
    h0 hstep hcontr (Z₀ := fun _ ↦ z)
    (fun t ↦ (hz.mono (ℱ.mono zero_le) le_rfl).stronglyMeasurable) (fun _ ↦ continuous_const) hfinR
  refine ⟨X, hX, hXc, ?_, fun i ↦ (hXd i).congr (hXX'.mono fun ω h t ht ↦ by rw [h t ht])
    (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl) fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦
      rfl⟩
  filter_upwards [hX0, hXX'] with ω h1 h2
  rw [h2 0 zero_le, h1]

private theorem enorm_apply_add_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : (ι → ℝ) →L[ℝ] F) (hL : ‖L‖ ≤ K) {f : ℝ≥0 → ι → ℝ} (s : ℝ≥0) {y : F} {c : ℝ≥0∞}
    (hy : ‖y‖ₑ ≤ c) : ‖L (f s) + y‖ₑ ≤ K * runningSup f s + c := by
  refine (eNorm_add_le _ _).trans (add_le_add ((L.le_opENorm _).trans ?_) hy)
  gcongr
  · rwa [← ofReal_norm, ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top]
  · exact enorm_le_runningSup f le_rfl

/-- **The estimate for a linear equation with random coefficients.** Let `D` be a continuous adapted
process with the Itô differential `(A D + g) ds + (C D + c) dB` on `[0, T]`, where the linear maps
`A s ω` and `C s ω` have norm at most `K` and `‖g‖, ‖c‖ ≤ G`. For `p ≥ 2`,
`E sup_{t ≤ T} ‖D t‖^p` is at most a constant times `E ‖D 0‖^p + E ∫₀ᵀ G^p ds`. -/
theorem lintegral_runningSup_rpow_le_of_linear {hB : IsBrownianFamily B ℱ μ}
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hp : 2 ≤ p) {D g : ℝ≥0 → Ω → ι → ℝ}
    {c : ℝ≥0 → Ω → ι → J → ℝ} {A : ℝ≥0 → Ω → (ι → ℝ) →L[ℝ] (ι → ℝ)}
    {C : ℝ≥0 → Ω → (ι → ℝ) →L[ℝ] (ι → J → ℝ)} {G : ℝ≥0 → Ω → ℝ≥0∞}
    (hDa : StronglyAdapted ℱ D) (hDc : ∀ ω, Continuous fun t ↦ D t ω)
    (hD : ∀ i, HasItoDifferential hB T (fun t ω ↦ D t ω i) (fun s ω ↦ (A s ω (D s ω) + g s ω) i)
      fun j s ω ↦ (C s ω (D s ω) + c s ω) i j)
    (hA : ∀ s ≤ T, ∀ ω, ‖A s ω‖ ≤ K) (hC : ∀ s ≤ T, ∀ ω, ‖C s ω‖ ≤ K)
    (hg : ∀ᵐ ω ∂μ, ∀ s ≤ T, ‖g s ω‖ₑ ≤ G s ω)
    (hc : ∀ᵐ ω ∂μ, ∀ s ≤ T, ‖c s ω‖ₑ ≤ G s ω) :
    ∫⁻ ω, runningSup (fun s ↦ D s ω) T ^ p ∂μ ≤ lpConst ι J T K p * (∫⁻ ω, ‖D 0 ω‖ₑ ^ p ∂μ
      + ∫⁻ ω, ∫⁻ s in Ioc 0 T, G s ω ^ p ∂timeMeasure ∂μ) := by
  refine lintegral_runningSup_rpow_le_of_affine hBc hp hDa hDc hD ?_ ?_
  · filter_upwards [hg] with ω h
    exact (ae_restrict_iff' measurableSet_Ioc).2 <| ae_of_all _ fun s hs ↦
      enorm_apply_add_le (f := fun r ↦ D r ω) (A s ω) (hA s hs.2 ω) s (h s hs.2)
  · filter_upwards [hc] with ω h
    exact (ae_restrict_iff' measurableSet_Ioc).2 <| ae_of_all _ fun s hs ↦
      enorm_apply_add_le (f := fun r ↦ D r ω) (C s ω) (hC s hs.2 ω) s (h s hs.2)

end RandomCoefficients

end MathFinLib.FilteredIto
