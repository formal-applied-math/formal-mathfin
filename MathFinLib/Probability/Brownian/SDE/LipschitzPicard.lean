/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Brownian.Ito.AdaptedDrift
public import MathFinLib.Probability.Brownian.SDE.LipschitzEstimate

/-!
# Lipschitz stochastic differential equations: existence for a square-integrable start

The Picard iteration `Z ↦ y + ∫ b(s, Z s) ds + ∫ σ(s, Z s) dB` on continuous adapted processes. The
filtration contains the null sets at time zero. This is used to choose, for the stochastic integral,
an adapted version with every path continuous. By the basic estimate the second moment of the
maximum of `Z (n + 1) - Z n` decays geometrically. The iterates then converge almost surely,
uniformly on `[0, T]`, and the limit solves the equation.

`VolterraPicard.lean` has the fixed point of a scalar Volterra map on `L²` kernels, by a
contraction in a complete space. Here the state is a vector and the iterates are processes with
continuous paths, so the iteration is written for the maximum of the paths.

## Main definitions

* `IsPicardStep hB b σ T y Z Z'`: `Z'` is the result of one Picard step from `Z`.

## Main results

* `LipschitzCoeff.integrableOn_drift`, `LipschitzCoeff.pathwiseSquareIntegrable`: continuous
  adapted processes may be put into Lipschitz coefficients.
* `IsSDESolution.congr`: a solution may be changed on a null set of paths.
* `exists_limit_of_lintegral_sub_sq_le`: the limit of a sequence of continuous adapted processes.
* `LipschitzCoeff.exists_isSDESolution_of_lintegral_sq_ne_top`: existence on `[0, T]` for a
  square-integrable start.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Theorem 5.2.9

## Tags

stochastic differential equation, Picard iteration, strong solution, MSC 60H10
-/

@[expose] public section

noncomputable section

namespace MathFinLib.FilteredIto

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open MathFinLib.ItoLocalMartingale (nullsAlg exists_nullsAlg_of_ae)
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.LocalIto
  MathFinLib.FilteredIto.CommonPredictable MathFinLib.FilteredIto.CommonStopping
open scoped NNReal ENNReal

variable {Ω ι J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} [Fintype ι] [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
  {b : ℝ≥0 → (ι → ℝ) → ι → ℝ} {σ : ℝ≥0 → (ι → ℝ) → ι → J → ℝ} {T K : ℝ≥0}
  {y : Ω → ι → ℝ} {X Y : ℝ≥0 → Ω → ι → ℝ}

/-! ### Continuous adapted processes in Lipschitz coefficients -/

theorem LipschitzCoeff.norm_drift_le (hc : LipschitzCoeff b σ T K) {t : ℝ≥0}
    (ht : t ≤ T) (u : ι → ℝ) : ‖b t u‖ ≤ K * (‖u‖ + 1) := by
  have h := ENNReal.toReal_mono (by finiteness) (hc.enorm_drift_le ht u)
  rwa [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness),
    toReal_eNorm] at h

theorem LipschitzCoeff.norm_diffusion_le (hc : LipschitzCoeff b σ T K) {t : ℝ≥0}
    (ht : t ≤ T) (u : ι → ℝ) : ‖σ t u‖ ≤ K * (‖u‖ + 1) := by
  have h := ENNReal.toReal_mono (by finiteness) (hc.enorm_diffusion_le ht u)
  rwa [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness),
    toReal_eNorm] at h

/-- Along a continuous path both coefficients are bounded on `[0, T]`. -/
theorem LipschitzCoeff.exists_norm_le (hc : LipschitzCoeff b σ T K) {z : ℝ≥0 → ι → ℝ}
    (hz : Continuous z) : ∃ C : ℝ, ∀ s ≤ T, ‖b s (z s)‖ ≤ C ∧ ‖σ s (z s)‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hz.continuousOn
  have h (s : ℝ≥0) (hs : s ≤ T) : (K : ℝ) * (‖z s‖ + 1) ≤ K * (C + 1) := by
    gcongr
    exact hC s ⟨zero_le, hs⟩
  exact ⟨K * (C + 1), fun s hs ↦ ⟨(hc.norm_drift_le hs _).trans (h s hs),
    (hc.norm_diffusion_le hs _).trans (h s hs)⟩⟩

/-- Along a continuous path the drift is integrable in time. -/
theorem LipschitzCoeff.integrableOn_drift (hc : LipschitzCoeff b σ T K) {z : ℝ≥0 → ι → ℝ}
    (hz : Continuous z) (i : ι) : IntegrableOn (fun s ↦ b s (z s) i) (Ioc 0 T) timeMeasure := by
  obtain ⟨C, hC⟩ := hc.exists_norm_le hz
  exact (integrableOn_comp_of_norm_le hc.measurable_drift hz.measurable fun s hs ↦
    (hC s hs).1).eval i

/-- A continuous adapted process in the diffusion coefficient gives an integrand of the local Itô
integral. -/
theorem LipschitzCoeff.pathwiseSquareIntegrable (hc : LipschitzCoeff b σ T K)
    (hX : StronglyAdapted ℱ X) (hXc : ∀ ω, Continuous fun t ↦ X t ω) (i : ι) (j : J) :
    PathwiseSquareIntegrable ℱ T fun s ω ↦ σ s (X s ω) i j :=
  pathwiseSquareIntegrable_comp_of_norm_le hc.measurable_diffusion hX hXc
    (fun ω ↦ (hc.exists_norm_le (hXc ω)).imp fun _ h s hs ↦ (h s hs).2) i j

variable [IsProbabilityMeasure μ]

/-- **A solution may be changed on a null set of paths**, and after the horizon: a continuous
adapted process that agrees with a solution on `[0, T]` almost surely is a solution. -/
theorem IsSDESolution.congr {hB : IsBrownianFamily B ℱ μ}
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hc : LipschitzCoeff b σ T K)
    (hX : IsSDESolution hB b σ T y X) (hY : StronglyAdapted ℱ Y)
    (hYc : ∀ ω, Continuous fun t ↦ Y t ω) (h : ∀ᵐ ω ∂μ, ∀ t ≤ T, Y t ω = X t ω) :
    IsSDESolution hB b σ T y Y where
  adapted := hY
  continuous := hYc
  drift i ω := hc.integrableOn_drift (hYc ω) i
  diffusion := hc.pathwiseSquareIntegrable hY hYc
  equation := by
    have h1 (i : ι) (j : J) := localItoMod_congr (hB.filtered j) (hBc j) (hX.diffusion i j)
      (hc.pathwiseSquareIntegrable hY hYc i j) (h.mono fun ω hω ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [hω s hs.2])
    filter_upwards [h, hX.equation, ae_all_iff.2 fun i ↦ ae_all_iff.2 (h1 i)]
      with ω h2 h3 h4 t ht i
    rw [h2 t ht, h3 t ht i, Finset.sum_congr rfl fun j _ ↦ h4 i j t ht]
    congr 2
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [h2 s (hs.2.trans ht)]

/-! ### One step of the iteration -/

/-- `Z'` is the result of one Picard step from `Z`: it agrees on `[0, T]`, almost surely, with
`y + ∫ b(s, Z s) ds + ∫ σ(s, Z s) dB`. -/
def IsPicardStep (hB : IsBrownianFamily B ℱ μ) (b : ℝ≥0 → (ι → ℝ) → ι → ℝ)
    (σ : ℝ≥0 → (ι → ℝ) → ι → J → ℝ) (T : ℝ≥0) (y : Ω → ι → ℝ) (Z Z' : ℝ≥0 → Ω → ι → ℝ) : Prop :=
  ∃ hσ : ∀ i j, PathwiseSquareIntegrable ℱ T fun s ω ↦ σ s (Z s ω) i j,
    ∀ᵐ ω ∂μ, ∀ t ≤ T, ∀ i, Z' t ω i = y ω i + ∫ s in Ioc 0 t, b s (Z s ω) i ∂timeMeasure
      + ∑ j, localItoMod (hB.filtered j) (hσ i j) t ω

/-- The step is possible from every continuous adapted process, inside continuous adapted
processes. Here the null sets of `ℱ 0` are used. -/
theorem exists_isPicardStep (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hc : LipschitzCoeff b σ T K)
    (hy : Measurable[ℱ 0] y) (hX : StronglyAdapted ℱ X) (hXc : ∀ ω, Continuous fun t ↦ X t ω) :
    ∃ Z, StronglyAdapted ℱ Z ∧ (∀ ω, Continuous fun t ↦ Z t ω) ∧
      IsPicardStep hB b σ T y X Z := by
  have hσ := hc.pathwiseSquareIntegrable hX hXc
  have hb (i : ι) : IsStronglyPredictable ℱ fun s ω ↦ b s (X s ω) i :=
    isStronglyPredictable_comp (f := fun s x ↦ b s x i)
      ((measurable_pi_apply i).comp hc.measurable_drift) hX hXc
  have hyi (i : ι) (t : ℝ≥0) : StronglyMeasurable[ℱ t] fun ω ↦ y ω i :=
    Measurable.stronglyMeasurable <|
      @Measurable.eval _ _ _ (ℱ t) _ i _ (hy.mono (ℱ.mono zero_le) le_rfl)
  have h1 (i : ι) := CommonIto.exists_continuous_version (T := T) h0
    (X := fun t ω ↦ y ω i + ∫ s in Ioc 0 t, b s (X s ω) i ∂timeMeasure
      + ∑ j, localItoMod (hB.filtered j) (hσ i j) t ω)
    (fun t ↦ ((hyi i t).add
        (AdaptedDrift.stronglyAdapted_driftPath_of_isStronglyPredictable (hb i) t)).add
        (Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
          (localItoMod_isStronglyPredictable (hB.filtered j) (hBc j) (hσ i j)).stronglyAdapted t))
    (by
      filter_upwards [ae_all_iff.2 fun j ↦
        localItoMod_continuousOn (hB.filtered j) (hBc j) (hσ i j)] with ω h
      exact (continuousOn_const.add (AdaptedDrift.continuousOn_setIntegral_Ioc
        (hc.integrableOn_drift (hXc ω) i))).add (continuousOn_finsetSum _ fun j _ ↦ h j))
  choose Z hZ hZc hZX using h1
  refine ⟨fun t ω i ↦ Z i t ω, fun t ↦
    Measurable.stronglyMeasurable <|
      @Measurable.of_eval _ _ _ (ℱ t) _ _ fun i ↦ (hZ i t).measurable,
    fun ω ↦ continuous_pi fun i ↦ hZc i ω, hσ, ?_⟩
  filter_upwards [ae_all_iff.2 hZX] with ω h t ht i
  exact h i t ht

/-- **Two Picard steps from the same start**: the distance of the results in terms of the distance
of the arguments. -/
theorem IsPicardStep.lintegral_sub_sq_le {hB : IsBrownianFamily B ℱ μ}
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hc : LipschitzCoeff b σ T K)
    {X' Y' : ℝ≥0 → Ω → ι → ℝ} (hX : StronglyAdapted ℱ X) (hXc : ∀ ω, Continuous fun t ↦ X t ω)
    (hY : StronglyAdapted ℱ Y) (hYc : ∀ ω, Continuous fun t ↦ Y t ω)
    (hX' : IsPicardStep hB b σ T y X X') (hY' : IsPicardStep hB b σ T y Y Y') {t : ℝ≥0}
    (ht : t ≤ T) :
    ∫⁻ ω, runningSup (fun s ↦ X' s ω - Y' s ω) t ^ 2 ∂μ
      ≤ stepConst ι J T K * ∫⁻ r in Ioc 0 t, ∫⁻ ω, ‖X r ω - Y r ω‖ₑ ^ 2 ∂μ ∂timeMeasure := by
  obtain ⟨hσX, hX'⟩ := hX'
  obtain ⟨hσY, hY'⟩ := hY'
  have hstop : IsStop ℱ fun _ : Ω ↦ T := fun r ↦ MeasurableSet.const _
  have h := lintegral_runningSup_sq_le (T := T) (K := K) hB hBc
    (D := fun t ω ↦ X' t ω - Y' t ω) (d := fun _ ↦ 0)
    (β := fun s ω ↦ b s (X s ω) - b s (Y s ω)) (γ := fun s ω ↦ σ s (X s ω) - σ s (Y s ω))
    (G := fun s ω ↦ ‖X s ω - Y s ω‖ₑ) aemeasurable_const (fun i j ↦ (hσX i j).sub (hσY i j)) ?_
    (fun ω ↦ ((hXc ω).sub (hYc ω)).measurable.eNorm)
    (fun ω s hs ↦ enorm_sub_le_of_lipschitzWith (hc.lipschitz_drift s hs) _ _)
    (fun ω s hs ↦ enorm_sub_le_of_lipschitzWith (hc.lipschitz_diffusion s hs) _ _) hstop ht
  · have hm : Measurable fun p : Ω × ℝ≥0 ↦ ‖X p.2 p.1 - Y p.2 p.1‖ₑ ^ 2 :=
      ((stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
        (u := fun s ω ↦ X s ω - Y s ω) (fun ω ↦ (hXc ω).sub (hYc ω))
        fun s ↦ ((hX s).sub (hY s)).mono (ℱ.le s)).comp_measurable
          measurable_swap).eNorm.pow_const 2
    rw [min_eq_left ht] at h
    refine h.trans_eq ?_
    rw [lintegral_lintegral_swap hm.aemeasurable]
    simp
  · filter_upwards [hX', hY', ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦
      localItoMod_sub (hB.filtered j) (hBc j) (hσX i j) (hσY i j) ((hσX i j).sub (hσY i j))]
      with ω h1 h2 h3 t ht i
    have hs : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht
    simp only [Pi.sub_apply, Pi.zero_apply]
    rw [h1 t ht i, h2 t ht i, integral_sub ((hc.integrableOn_drift (hXc ω) i).mono_set hs)
      ((hc.integrableOn_drift (hYc ω) i).mono_set hs), Finset.sum_congr rfl fun j _ ↦ h3 i j t ht,
      Finset.sum_sub_distrib]
    ring

/-- The distance of the first step from the start. -/
theorem IsPicardStep.lintegral_sub_start_sq_le {hB : IsBrownianFamily B ℱ μ}
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hc : LipschitzCoeff b σ T K)
    (hX : IsPicardStep hB b σ T y (fun _ ↦ y) X) :
    ∫⁻ ω, runningSup (fun s ↦ X s ω - y ω) T ^ 2 ∂μ
      ≤ stepConst ι J T K * (T * ∫⁻ ω, (‖y ω‖ₑ + 1) ^ 2 ∂μ) := by
  obtain ⟨hσ, hX⟩ := hX
  have hstop : IsStop ℱ fun _ : Ω ↦ T := fun r ↦ MeasurableSet.const _
  have h := lintegral_runningSup_sq_le (T := T) (K := K) hB hBc
    (D := fun t ω ↦ X t ω - y ω) (d := fun _ ↦ 0) (β := fun s ω ↦ b s (y ω))
    (γ := fun s ω ↦ σ s (y ω)) (G := fun s ω ↦ ‖y ω‖ₑ + 1) aemeasurable_const hσ
    (by
      filter_upwards [hX] with ω h1 t ht i
      rw [Pi.sub_apply, h1 t ht i, Pi.zero_apply]
      ring)
    (fun ω ↦ measurable_const) (fun ω s hs ↦ by simpa using hc.enorm_drift_le hs (y ω))
    (fun ω s hs ↦ by simpa using hc.enorm_diffusion_le hs (y ω)) hstop le_rfl
  rw [min_self] at h
  refine h.trans_eq ?_
  simp only [lintegral_const, Measure.restrict_apply_univ, timeMeasure_Ioc, NNReal.coe_zero,
    sub_zero, ENNReal.ofReal_coe_nnreal]
  rw [lintegral_mul_const' _ _ ENNReal.coe_ne_top]
  simp [mul_comm]

/-! ### Limits of continuous adapted processes -/

omit [IsProbabilityMeasure μ] in
/-- **A limit of continuous adapted processes.** If the maxima of the increments of a sequence of
continuous adapted processes have second moments below `M 8⁻ⁿ`, the sequence has a continuous
adapted limit, at a distance below `8 M 4⁻ⁿ`. -/
theorem exists_limit_of_lintegral_sub_sq_le (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    {Z : ℕ → ℝ≥0 → Ω → ι → ℝ} (hZ : ∀ n, StronglyAdapted ℱ (Z n))
    (hZc : ∀ n ω, Continuous fun t ↦ Z n t ω) {M : ℝ≥0∞} (hM : M ≠ ∞)
    (h : ∀ n, ∫⁻ ω, runningSup (fun s ↦ Z (n + 1) s ω - Z n s ω) T ^ 2 ∂μ ≤ M * (8⁻¹) ^ n) :
    ∃ X, StronglyAdapted ℱ X ∧ (∀ ω, Continuous fun t ↦ X t ω) ∧
      ∀ n, ∫⁻ ω, runningSup (fun s ↦ X s ω - Z n s ω) T ^ 2 ∂μ ≤ 8 * M * (4⁻¹) ^ n := by
  let a (n : ℕ) (ω : Ω) : ℝ≥0∞ := runningSup (fun s ↦ Z (n + 1) s ω - Z n s ω) T
  let W (ω : Ω) : ℝ≥0∞ := ∑' n, 4 ^ n * a n ω ^ 2
  have ham (n : ℕ) : Measurable (a n) := measurable_runningSup
    (fun s ↦ ((hZ (n + 1) s).sub (hZ n s)).mono (ℱ.le s)) (fun ω ↦ (hZc (n + 1) ω).sub (hZc n ω))
    measurable_const measurable_id
  have hWm : Measurable W := Measurable.tsum fun n ↦ ((ham n).pow_const 2).const_mul _
  have hW : ∫⁻ ω, W ω ∂μ ≤ 2 * M := by
    calc ∫⁻ ω, W ω ∂μ
      _ = ∑' n, 4 ^ n * ∫⁻ ω, a n ω ^ 2 ∂μ := by
        rw [lintegral_tsum fun n ↦ (((ham n).pow_const 2).const_mul _).aemeasurable]
        exact tsum_congr fun n ↦ lintegral_const_mul _ ((ham n).pow_const 2)
      _ ≤ ∑' n, M * (2⁻¹) ^ n := by
        refine tsum_le_tsum fun n ↦ (mul_le_mul_right (h n) _).trans_eq ?_
        rw [mul_left_comm, ← mul_pow]
        congr 2
        rw [show (8 : ℝ≥0∞) = 4 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
          ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
      _ = 2 * M := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
          mul_comm]
  have hWfin : ∀ᵐ ω ∂μ, W ω < ∞ := ae_lt_top hWm (ne_top_of_le_ne_top (by finiteness) hW)
  obtain ⟨S, hS, hSc, hSW⟩ := exists_nullsAlg_of_ae hWfin
  let w (ω : Ω) : ℝ≥0∞ := W ω ^ (2⁻¹ : ℝ)
  have hw2 (ω : Ω) : w ω ^ 2 = W ω := by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  have haw (n : ℕ) (ω : Ω) : a n ω ≤ w ω / 2 ^ n := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl (by simp)),
      ← ENNReal.pow_le_pow_left_iff two_ne_zero, hw2, mul_pow, ← pow_mul, mul_comm n, pow_mul,
      mul_comm, show (2 : ℝ≥0∞) ^ 2 = 4 by norm_num]
    exact le_tsum (fun n ↦ 4 ^ n * a n ω ^ 2) n
  have hdist (n : ℕ) (ω : Ω) (t : ℝ≥0) :
      edist (Z n (min t T) ω) (Z (n + 1) (min t T) ω) ≤ w ω / 2 ^ n := by
    rw [edist_comm, eDist_eq_eNorm_sub]
    exact (enorm_le_runningSup (fun s ↦ Z (n + 1) s ω - Z n s ω) (min_le_right _ _)).trans
      (haw n ω)
  have hwfin (ω : Ω) (hω : ω ∈ S) : w ω ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hSW ω hω).ne
  classical
  let X (t : ℝ≥0) (ω : Ω) : ι → ℝ :=
    if ω ∈ S then limUnder atTop fun n ↦ Z n (min t T) ω else 0
  have hlim (ω : Ω) (hω : ω ∈ S) (t : ℝ≥0) :
      Tendsto (fun n ↦ Z n (min t T) ω) atTop (𝓝 (X t ω)) := by
    simp only [X, ite_eq_left hω]
    exact (cauchySeq_of_edist_le_geometric_two (w ω) (hwfin ω hω)
      fun n ↦ hdist n ω t).tendsto_limUnder
  have hrate (ω : Ω) (hω : ω ∈ S) (t : ℝ≥0) (n : ℕ) :
      edist (Z n (min t T) ω) (X t ω) ≤ 2 * w ω / 2 ^ n :=
    edist_le_of_edist_le_geometric_two_of_tendsto (w ω) (fun n ↦ hdist n ω t) (hlim ω hω t) n
  refine ⟨X, fun t ↦ ?_, fun ω ↦ ?_, fun n ↦ ?_⟩
  · have hSt : MeasurableSet[ℱ t] S := ℱ.mono zero_le _ (h0 _ hS)
    refine stronglyMeasurable_of_tendsto (u := atTop)
      (f := fun n ω ↦ if ω ∈ S then Z n (min t T) ω else 0) (fun n ↦ ?_)
      (tendsto_pi_nhds.2 fun ω ↦ ?_)
    · exact StronglyMeasurable.ite hSt ((hZ n _).mono (ℱ.mono (min_le_left t T)))
        stronglyMeasurable_const
    · by_cases hω : ω ∈ S
      · simpa only [ite_eq_left hω] using hlim ω hω t
      · simp only [X, ite_eq_right hω]
        exact tendsto_const_nhds
  · by_cases hω : ω ∈ S
    · refine TendstoUniformly.continuous (F := fun n t ↦ Z n (min t T) ω) (p := atTop) ?_
        (Eventually.of_forall fun n ↦
          (hZc n ω).comp (continuous_id.min continuous_const)).frequently
      refine EMetric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
      have h1 : Tendsto (fun n : ℕ ↦ 2 * w ω * (2⁻¹ : ℝ≥0∞) ^ n) atTop (𝓝 0) := by
        have h2 := ENNReal.Tendsto.const_mul (a := 2 * w ω)
          (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.inv_lt_one.2 ENNReal.one_lt_two))
          (Or.inr (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (hwfin ω hω)))
        rwa [mul_zero] at h2
      filter_upwards [h1.eventually_lt_const hε] with n hn t
      rw [edist_comm]
      refine (hrate ω hω t n).trans_lt ?_
      rwa [div_eq_mul_inv, ENNReal.inv_pow]
    · simp only [X, ite_eq_right hω]
      exact continuous_const
  · have hpt : ∀ᵐ ω ∂μ, runningSup (fun s ↦ X s ω - Z n s ω) T ^ 2 ≤ 4 * (4⁻¹) ^ n * W ω := by
      have hSae : ∀ᵐ ω ∂μ, ω ∈ S := by
        rw [ae_iff]
        exact hSc
      filter_upwards [hSae] with ω hω
      have h1 : runningSup (fun s ↦ X s ω - Z n s ω) T ≤ 2 * w ω / 2 ^ n := by
        refine runningSup_le fun s hs ↦ ?_
        rw [← eDist_eq_eNorm_sub, edist_comm]
        simpa only [min_eq_left hs] using hrate ω hω s n
      refine (pow_le_pow_left₀ zero_le h1 2).trans_eq ?_
      rw [div_eq_mul_inv, mul_pow, mul_pow, hw2, ← ENNReal.inv_pow, ← pow_mul, mul_comm n, pow_mul,
        ← ENNReal.inv_pow, show (2 : ℝ≥0∞) ^ 2 = 4 by norm_num]
      ring
    calc ∫⁻ ω, runningSup (fun s ↦ X s ω - Z n s ω) T ^ 2 ∂μ
      _ ≤ ∫⁻ ω, 4 * (4⁻¹) ^ n * W ω ∂μ := lintegral_mono_ae hpt
      _ = 4 * (4⁻¹) ^ n * ∫⁻ ω, W ω ∂μ := lintegral_const_mul _ hWm
      _ ≤ 4 * (4⁻¹) ^ n * (2 * M) := mul_le_mul_right hW _
      _ = 8 * M * (4⁻¹) ^ n := by ring

/-! ### Existence -/

/-- **Existence for a square-integrable start**, on `[0, T]`, on a filtration that contains the null
sets. -/
theorem LipschitzCoeff.exists_isSDESolution_of_lintegral_sq_ne_top (hc : LipschitzCoeff b σ T K)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hy : Measurable[ℱ 0] y)
    (hy2 : ∫⁻ ω, ‖y ω‖ₑ ^ 2 ∂μ ≠ ∞) :
    ∃ X, IsSDESolution hB b σ T y X := by
  -- the iterates
  let P : Type _ := {Z : ℝ≥0 → Ω → ι → ℝ // StronglyAdapted ℱ Z ∧ ∀ ω, Continuous fun t ↦ Z t ω}
  have hstep (Z : P) : ∃ Z' : P, IsPicardStep hB b σ T y Z.1 Z'.1 := by
    obtain ⟨Z', h1, h2, h3⟩ := exists_isPicardStep h0 hB hBc hc hy Z.2.1 Z.2.2
    exact ⟨⟨Z', h1, h2⟩, h3⟩
  choose Φ hΦ using hstep
  let Z₀ : P := ⟨fun _ ↦ y, fun t ↦ (hy.mono (ℱ.mono zero_le) le_rfl).stronglyMeasurable,
    fun _ ↦ continuous_const⟩
  let Z (n : ℕ) : P := Φ^[n] Z₀
  have hZs (n : ℕ) : Z (n + 1) = Φ (Z n) := Function.iterate_succ_apply' Φ n Z₀
  have hZ (n : ℕ) : IsPicardStep hB b σ T y (Z n).1 (Z (n + 1)).1 := by
    rw [hZs]
    exact hΦ _
  -- geometric decay
  let c := stepConst ι J T K
  let l : ℝ≥0 := 8 * c + 1
  let e (t : ℝ≥0) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (l * t))
  let M₀ : ℝ≥0∞ := c * (T * ∫⁻ ω, (‖y ω‖ₑ + 1) ^ 2 ∂μ)
  have hM₀ : M₀ ≠ ∞ := by
    refine ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ?_)
    refine ne_top_of_le_ne_top ?_ (lintegral_mono fun ω ↦ sq_add_two_le ‖y ω‖ₑ 1)
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    simpa using ENNReal.mul_ne_top ENNReal.ofNat_ne_top hy2
  have hcl : (c : ℝ≥0∞) * (l : ℝ≥0∞)⁻¹ ≤ 8⁻¹ := by
    rw [← div_eq_mul_inv, ENNReal.div_le_iff (by simp [l]) ENNReal.coe_ne_top]
    calc (c : ℝ≥0∞) = 8⁻¹ * (8 * c) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
      _ ≤ 8⁻¹ * l := by
          refine mul_le_mul_right ?_ _
          simp [l]
  have hdecay (n : ℕ) : ∀ t ≤ T,
      ∫⁻ ω, runningSup (fun s ↦ (Z (n + 1)).1 s ω - (Z n).1 s ω) t ^ 2 ∂μ
        ≤ M₀ * (8⁻¹) ^ n * e t := by
    induction n with
    | zero =>
      intro t ht
      have h1 := IsPicardStep.lintegral_sub_start_sq_le hBc hc (hZ 0)
      have h2 : 1 ≤ e t := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))
      rw [pow_zero, mul_one]
      refine le_trans (lintegral_mono fun ω ↦ ?_) (h1.trans (le_mul_of_one_le_right zero_le h2))
      exact pow_le_pow_left₀ zero_le (runningSup_mono _ ht) 2
    | succ n ih =>
      intro t ht
      refine (IsPicardStep.lintegral_sub_sq_le hBc hc (Z (n + 1)).2.1 (Z (n + 1)).2.2 (Z n).2.1
        (Z n).2.2 (hZ (n + 1)) (hZ n) ht).trans ?_
      calc (c : ℝ≥0∞) * ∫⁻ r in Ioc 0 t,
            ∫⁻ ω, ‖(Z (n + 1)).1 r ω - (Z n).1 r ω‖ₑ ^ 2 ∂μ ∂timeMeasure
        _ ≤ c * ∫⁻ r in Ioc 0 t, M₀ * (8⁻¹) ^ n * e r ∂timeMeasure := by
          refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc fun r hr ↦ ?_) _
          refine (lintegral_mono fun ω ↦ ?_).trans (ih r (hr.2.trans ht))
          exact pow_le_pow_left₀ zero_le
            (enorm_le_runningSup (fun s ↦ (Z (n + 1)).1 s ω - (Z n).1 s ω) le_rfl) 2
        _ ≤ c * (M₀ * (8⁻¹) ^ n * (e t / l)) := by
          rw [lintegral_const_mul _ (by fun_prop)]
          exact mul_le_mul_right (mul_le_mul_right
            (ItoIntegralL2.lintegral_exp_mul_Ioc_le (by positivity) t) _) _
        _ = M₀ * (8⁻¹) ^ n * e t * (c * (l : ℝ≥0∞)⁻¹) := by
          rw [div_eq_mul_inv]
          ring
        _ ≤ M₀ * (8⁻¹) ^ n * e t * 8⁻¹ := mul_le_mul_right hcl _
        _ = _ := by
          rw [pow_succ]
          ring
  -- the limit
  let M := M₀ * e T
  have hM : M ≠ ∞ := ENNReal.mul_ne_top hM₀ ENNReal.ofReal_ne_top
  obtain ⟨X, hX, hXc, hXZ⟩ := exists_limit_of_lintegral_sub_sq_le (T := T) (μ := μ) h0
    (fun n ↦ (Z n).2.1) (fun n ↦ (Z n).2.2) hM fun n ↦ (hdecay n T le_rfl).trans_eq (by ring)
  -- the limit is a fixed point
  obtain ⟨X', hX', hX'c, hstep⟩ := exists_isPicardStep h0 hB hBc hc hy hX hXc
  have hdiff (n : ℕ) : ∫⁻ ω, runningSup (fun s ↦ X' s ω - X s ω) T ^ 2 ∂μ
      ≤ (2 * (c * T * (8 * M)) + 2 * (8 * M)) * (4⁻¹) ^ n := by
    have h1 : ∫⁻ ω, runningSup (fun s ↦ X' s ω - (Z (n + 1)).1 s ω) T ^ 2 ∂μ
        ≤ c * T * (8 * M) * (4⁻¹) ^ n := by
      refine (hstep.lintegral_sub_sq_le hBc hc hX hXc (Z n).2.1 (Z n).2.2 (hZ n) le_rfl).trans ?_
      calc (c : ℝ≥0∞) * ∫⁻ r in Ioc 0 T, ∫⁻ ω, ‖X r ω - (Z n).1 r ω‖ₑ ^ 2 ∂μ ∂timeMeasure
        _ ≤ c * ∫⁻ r in Ioc 0 T, 8 * M * (4⁻¹) ^ n ∂timeMeasure := by
          refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc fun r hr ↦ ?_) _
          refine (lintegral_mono fun ω ↦ ?_).trans (hXZ n)
          exact pow_le_pow_left₀ zero_le
            (enorm_le_runningSup (fun s ↦ X s ω - (Z n).1 s ω) hr.2) 2
        _ = _ := by
          rw [setLIntegral_const, timeMeasure_Ioc, NNReal.coe_zero, sub_zero,
            ENNReal.ofReal_coe_nnreal]
          ring
    have h2 : ∫⁻ ω, runningSup (fun s ↦ X s ω - (Z (n + 1)).1 s ω) T ^ 2 ∂μ
        ≤ 8 * M * (4⁻¹) ^ n := by
      refine (hXZ (n + 1)).trans (mul_le_mul_right ?_ _)
      exact pow_le_pow_of_le_one zero_le (ENNReal.inv_le_one.2 (by norm_num)) n.le_succ
    have hm : Measurable fun ω ↦ runningSup (fun s ↦ X s ω - (Z (n + 1)).1 s ω) T :=
      measurable_runningSup (fun s ↦ ((hX s).sub ((Z (n + 1)).2.1 s)).mono (ℱ.le s))
        (fun ω ↦ (hXc ω).sub ((Z (n + 1)).2.2 ω)) measurable_const measurable_id
    calc ∫⁻ ω, runningSup (fun s ↦ X' s ω - X s ω) T ^ 2 ∂μ
      _ ≤ ∫⁻ ω, (2 * runningSup (fun s ↦ X' s ω - (Z (n + 1)).1 s ω) T ^ 2
          + 2 * runningSup (fun s ↦ X s ω - (Z (n + 1)).1 s ω) T ^ 2) ∂μ := by
        refine lintegral_mono fun ω ↦ (pow_le_pow_left₀ zero_le (runningSup_le fun s hs ↦ ?_)
          2).trans (sq_add_two_le _ _)
        calc ‖X' s ω - X s ω‖ₑ
          _ = ‖(X' s ω - (Z (n + 1)).1 s ω) - (X s ω - (Z (n + 1)).1 s ω)‖ₑ := by
            rw [sub_sub_sub_cancel_right]
          _ ≤ _ := eNorm_sub_le.trans (add_le_add
            (enorm_le_runningSup (fun s ↦ X' s ω - (Z (n + 1)).1 s ω) hs)
            (enorm_le_runningSup (fun s ↦ X s ω - (Z (n + 1)).1 s ω) hs))
      _ ≤ 2 * (c * T * (8 * M) * (4⁻¹) ^ n) + 2 * (8 * M * (4⁻¹) ^ n) := by
        rw [lintegral_add_right _ ((hm.pow_const 2).const_mul 2),
          lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_const_mul _ (hm.pow_const 2)]
        exact add_le_add (mul_le_mul_right h1 _) (mul_le_mul_right h2 _)
      _ = _ := by ring
  have hzero : ∫⁻ ω, runningSup (fun s ↦ X' s ω - X s ω) T ^ 2 ∂μ = 0 := by
    have h1 : Tendsto (fun n : ℕ ↦ (2 * (c * T * (8 * M)) + 2 * (8 * M)) * (4⁻¹ : ℝ≥0∞) ^ n) atTop
        (𝓝 0) := by
      have h2 := ENNReal.Tendsto.const_mul (a := 2 * (c * T * (8 * M)) + 2 * (8 * M))
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 4⁻¹)
          (ENNReal.inv_lt_one.2 (by norm_num))) (Or.inr (by finiteness))
      rwa [mul_zero] at h2
    exact nonpos_iff_eq_zero.1 (ge_of_tendsto' h1 hdiff)
  have heq : ∀ᵐ ω ∂μ, ∀ t ≤ T, X' t ω = X t ω :=
    ae_forall_eq_of_lintegral_runningSup_sub_sq_eq_zero
      (fun s ↦ ((hX' s).mono (ℱ.le s)).aestronglyMeasurable)
      (fun s ↦ ((hX s).mono (ℱ.le s)).aestronglyMeasurable) hX'c hXc hzero
  obtain ⟨hσ, hstep⟩ := hstep
  refine ⟨X, hX, hXc, fun i ω ↦ hc.integrableOn_drift (hXc ω) i, hσ, ?_⟩
  filter_upwards [heq, hstep] with ω h1 h2 t ht i
  rw [← h1 t ht, h2 t ht i]

end MathFinLib.FilteredIto
