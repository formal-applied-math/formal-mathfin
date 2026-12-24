/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla, Raphael Coelho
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
uniformly on `[0, T]`, and the limit solves the equation. The iteration itself is stated for any
step with such an estimate, so that it serves the reflected equation as well
(`Reflected/ReflectedLipschitzSDE.lean`).

`VolterraPicard.lean` has the fixed point of a scalar Volterra map on `L²` kernels, by a
contraction in a complete space. Here the state is a vector and the iterates are processes with
continuous paths, so the iteration is written for the maximum of the paths.

## Main definitions

* `IsPicardStep hB b σ T y Z Z'`: `Z'` is the result of one Picard step from `Z`.

## Main results

* `IsLipschitzCoeff.isPathIntegrableCoeff`: Lipschitz coefficients are path-integrable.
* `exists_isPicardStep`, `IsPicardStep.isSDESolution`: a Picard step is possible for all
  path-integrable coefficients, and a process that is its own step is a solution.
* `exists_limit_of_lintegral_sub_sq_le`: the limit of a sequence of continuous adapted processes.
* `ae_forall_eq_of_tendsto_lintegral_runningSup`: such a sequence has one limit.
* `exists_fixedPoint_of_lintegral_runningSup_sub_sq_le`: a fixed point by Picard iteration.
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

/-- Lipschitz coefficients are path-integrable on `[0, T]`. -/
theorem LipschitzCoeff.pathIntegrableCoeff (hc : LipschitzCoeff b σ T K) :
    PathIntegrableCoeff b σ T := by
  refine .of_locallyBounded hc.measurable_drift hc.measurable_diffusion fun R ↦ ?_
  refine ⟨K * (R + 1), fun t ht x hx ↦ ⟨(hc.norm_drift_le ht x).trans ?_,
    (hc.norm_diffusion_le ht x).trans ?_⟩⟩ <;> gcongr

/-- Lipschitz coefficients are path-integrable. -/
theorem IsLipschitzCoeff.isPathIntegrableCoeff (h : IsLipschitzCoeff b σ) :
    IsPathIntegrableCoeff b σ := fun T ↦ by
  obtain ⟨K, hK⟩ := h T
  exact hK.pathIntegrableCoeff

variable [IsProbabilityMeasure μ]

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
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hc : PathIntegrableCoeff b σ T)
    (hy : Measurable[ℱ 0] y) (hX : StronglyAdapted ℱ X) (hXc : ∀ ω, Continuous fun t ↦ X t ω) :
    ∃ Z, StronglyAdapted ℱ Z ∧ (∀ ω, Continuous fun t ↦ Z t ω) ∧
      IsPicardStep hB b σ T y X Z := by
  have hσ := hc.pathwiseSquareIntegrable hX hXc
  have hb := hc.isStronglyPredictable_drift hX hXc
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
        (hc.drift (hXc ω) i))).add (continuousOn_finsetSum _ fun j _ ↦ h j))
  choose Z hZ hZc hZX using h1
  refine ⟨fun t ω i ↦ Z i t ω, fun t ↦
    Measurable.stronglyMeasurable <|
      @Measurable.of_eval _ _ _ (ℱ t) _ _ fun i ↦ (hZ i t).measurable,
    fun ω ↦ continuous_pi fun i ↦ hZc i ω, hσ, ?_⟩
  filter_upwards [ae_all_iff.2 hZX] with ω h t ht i
  exact h i t ht

/-- **A fixed point is a solution**: a continuous adapted process that agrees on `[0, T]`, almost
surely, with the result of the Picard step from it solves the equation. -/
theorem IsPicardStep.isSDESolution {hB : IsBrownianFamily B ℱ μ} (hc : PathIntegrableCoeff b σ T)
    (hX : StronglyAdapted ℱ X) (hXc : ∀ ω, Continuous fun t ↦ X t ω)
    (h : IsPicardStep hB b σ T y X Y) (hXY : ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = Y t ω) :
    IsSDESolution hB b σ T y X := by
  obtain ⟨hσ, h⟩ := h
  refine ⟨hX, hXc, fun i ω ↦ hc.drift (hXc ω) i, hσ, ?_⟩
  filter_upwards [hXY, h] with ω h1 h2 t ht i
  rw [h1 t ht, h2 t ht i]

omit [Fintype ι] in
/-- A solution is the result of the Picard step from itself. -/
theorem IsSDESolution.isPicardStep {hB : IsBrownianFamily B ℱ μ} (hX : IsSDESolution hB b σ T y X) :
    IsPicardStep hB b σ T y X X :=
  ⟨hX.diffusion, hX.equation⟩

/-- **The difference of two Picard steps from the same start**, for two equations. It solves the
integral equation from zero whose coefficients are the differences of the coefficients. -/
theorem IsPicardStep.exists_sub_eq {hB : IsBrownianFamily B ℱ μ}
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {b' : ℝ≥0 → (ι → ℝ) → ι → ℝ}
    {σ' : ℝ≥0 → (ι → ℝ) → ι → J → ℝ} (hc : PathIntegrableCoeff b σ T)
    (hc' : PathIntegrableCoeff b' σ' T) {X' Y' : ℝ≥0 → Ω → ι → ℝ}
    (hXc : ∀ ω, Continuous fun t ↦ X t ω) (hYc : ∀ ω, Continuous fun t ↦ Y t ω)
    (hX' : IsPicardStep hB b σ T y X X') (hY' : IsPicardStep hB b' σ' T y Y Y') :
    ∃ hγ : ∀ i j, PathwiseSquareIntegrable ℱ T fun s ω ↦ (σ s (X s ω) - σ' s (Y s ω)) i j,
      ∀ᵐ ω ∂μ, ∀ t ≤ T, ∀ i, (X' t ω - Y' t ω) i = (0 : Ω → ι → ℝ) ω i
        + ∫ s in Ioc 0 t, (b s (X s ω) - b' s (Y s ω)) i ∂timeMeasure
        + ∑ j, localItoMod (hB.filtered j) (hγ i j) t ω := by
  obtain ⟨hσX, hX'⟩ := hX'
  obtain ⟨hσY, hY'⟩ := hY'
  refine ⟨fun i j ↦ (hσX i j).sub (hσY i j), ?_⟩
  filter_upwards [hX', hY', ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦
    localItoMod_sub (hB.filtered j) (hBc j) (hσX i j) (hσY i j) ((hσX i j).sub (hσY i j))]
    with ω h1 h2 h3 t ht i
  have hs : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht
  simp only [Pi.sub_apply, Pi.zero_apply]
  rw [h1 t ht i, h2 t ht i, integral_sub ((hc.drift (hXc ω) i).mono_set hs)
    ((hc'.drift (hYc ω) i).mono_set hs), Finset.sum_congr rfl fun j _ ↦ h3 i j t ht,
    Finset.sum_sub_distrib]
  ring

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
  obtain ⟨hγ, heq⟩ :=
    hX'.exists_sub_eq hBc hc.pathIntegrableCoeff hc.pathIntegrableCoeff hXc hYc hY'
  have hstop : IsStop ℱ fun _ : Ω ↦ T := fun r ↦ MeasurableSet.const _
  have h := lintegral_runningSup_sq_le (T := T) (K := K) hB hBc
    (G := fun s ω ↦ ‖X s ω - Y s ω‖ₑ) (by simp) hγ heq
    (fun ω ↦ ((hXc ω).sub (hYc ω)).measurable.eNorm)
    (ae_of_all _ fun ω s hs ↦ enorm_sub_le_of_lipschitzWith (hc.lipschitz_drift s hs) _ _)
    (ae_of_all _ fun ω s hs ↦ enorm_sub_le_of_lipschitzWith (hc.lipschitz_diffusion s hs) _ _)
    hstop ht
  have hm : Measurable fun p : Ω × ℝ≥0 ↦ ‖X p.2 p.1 - Y p.2 p.1‖ₑ ^ 2 :=
    ((stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (u := fun s ω ↦ X s ω - Y s ω) (fun ω ↦ (hXc ω).sub (hYc ω))
      fun s ↦ ((hX s).sub (hY s)).mono (ℱ.le s)).comp_measurable
        measurable_swap).eNorm.pow_const 2
  rw [min_eq_left ht] at h
  refine h.trans_eq ?_
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp

/-- The distance of a step from the start. -/
theorem IsPicardStep.lintegral_sub_start_sq_le {hB : IsBrownianFamily B ℱ μ}
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hc : LipschitzCoeff b σ T K)
    (hXc : ∀ ω, Continuous fun t ↦ X t ω) (hX : IsPicardStep hB b σ T y X Y) :
    ∫⁻ ω, runningSup (fun s ↦ Y s ω - y ω) T ^ 2 ∂μ
      ≤ stepConst ι J T K * ∫⁻ ω, ∫⁻ s in Ioc 0 T, (‖X s ω‖ₑ + 1) ^ 2 ∂timeMeasure ∂μ := by
  obtain ⟨hσ, hX⟩ := hX
  have hstop : IsStop ℱ fun _ : Ω ↦ T := fun r ↦ MeasurableSet.const _
  have h := lintegral_runningSup_sq_le (T := T) (K := K) hB hBc
    (D := fun t ω ↦ Y t ω - y ω) (d := fun _ ↦ 0) (β := fun s ω ↦ b s (X s ω))
    (γ := fun s ω ↦ σ s (X s ω)) (G := fun s ω ↦ ‖X s ω‖ₑ + 1) aemeasurable_const hσ
    (by
      filter_upwards [hX] with ω h1 t ht i
      rw [Pi.sub_apply, h1 t ht i, Pi.zero_apply]
      ring)
    (fun ω ↦ (hXc ω).measurable.eNorm.add_const _)
    (ae_of_all _ fun ω s hs ↦ by simpa using hc.enorm_drift_le hs (X s ω))
    (ae_of_all _ fun ω s hs ↦ by simpa using hc.enorm_diffusion_le hs (X s ω)) hstop le_rfl
  rw [min_self] at h
  simpa using h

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

omit [IsProbabilityMeasure μ] in
/-- **The limit is unique**: two continuous adapted processes are equal on `[0, T]`, almost surely,
if the maxima of their distances to one sequence of continuous adapted processes tend to zero in
mean square. -/
theorem ae_forall_eq_of_tendsto_lintegral_runningSup {Z : ℕ → ℝ≥0 → Ω → ι → ℝ}
    (hX : StronglyAdapted ℱ X) (hXc : ∀ ω, Continuous fun t ↦ X t ω)
    (hY : StronglyAdapted ℱ Y) (hYc : ∀ ω, Continuous fun t ↦ Y t ω)
    (hZ : ∀ n, StronglyAdapted ℱ (Z n)) (hZc : ∀ n ω, Continuous fun t ↦ Z n t ω)
    (hXZ : Tendsto (fun n ↦ ∫⁻ ω, runningSup (fun s ↦ X s ω - Z n s ω) T ^ 2 ∂μ) atTop (𝓝 0))
    (hYZ : Tendsto (fun n ↦ ∫⁻ ω, runningSup (fun s ↦ Y s ω - Z n s ω) T ^ 2 ∂μ) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = Y t ω := by
  have hm (n : ℕ) : Measurable fun ω ↦ runningSup (fun s ↦ Y s ω - Z n s ω) T :=
    measurable_runningSup (fun s ↦ ((hY s).sub (hZ n s)).mono (ℱ.le s))
      (fun ω ↦ (hYc ω).sub (hZc n ω)) measurable_const measurable_id
  have h1 (n : ℕ) : ∫⁻ ω, runningSup (fun s ↦ X s ω - Y s ω) T ^ 2 ∂μ
      ≤ 2 * ∫⁻ ω, runningSup (fun s ↦ X s ω - Z n s ω) T ^ 2 ∂μ
        + 2 * ∫⁻ ω, runningSup (fun s ↦ Y s ω - Z n s ω) T ^ 2 ∂μ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
      ← lintegral_const_mul _ ((hm n).pow_const 2),
      ← lintegral_add_right _ (((hm n).pow_const 2).const_mul 2)]
    refine lintegral_mono fun ω ↦ (pow_le_pow_left₀ zero_le (runningSup_le fun s hs ↦ ?_)
      2).trans (sq_add_two_le _ _)
    calc ‖X s ω - Y s ω‖ₑ
      _ = ‖(X s ω - Z n s ω) - (Y s ω - Z n s ω)‖ₑ := by rw [sub_sub_sub_cancel_right]
      _ ≤ _ := eNorm_sub_le.trans (add_le_add
        (enorm_le_runningSup (fun s ↦ X s ω - Z n s ω) hs)
        (enorm_le_runningSup (fun s ↦ Y s ω - Z n s ω) hs))
  have h2 : Tendsto (fun n ↦ 2 * ∫⁻ ω, runningSup (fun s ↦ X s ω - Z n s ω) T ^ 2 ∂μ
      + 2 * ∫⁻ ω, runningSup (fun s ↦ Y s ω - Z n s ω) T ^ 2 ∂μ) atTop (𝓝 0) := by
    simpa using (ENNReal.Tendsto.const_mul hXZ (.inr ENNReal.ofNat_ne_top)).add
      (ENNReal.Tendsto.const_mul hYZ (.inr ENNReal.ofNat_ne_top))
  exact ae_forall_eq_of_lintegral_runningSup_sub_sq_eq_zero
    (fun s ↦ ((hX s).mono (ℱ.le s)).aestronglyMeasurable)
    (fun s ↦ ((hY s).mono (ℱ.le s)).aestronglyMeasurable) hXc hYc
    (nonpos_iff_eq_zero.1 (ge_of_tendsto' h2 h1))

/-! ### The iteration -/

omit [IsProbabilityMeasure μ] in
/-- **A fixed point by Picard iteration**, on a filtration that contains the null sets. Let
`R Z Z'` say that `Z'` is a result of one step from `Z`. Every continuous adapted process admits a
step, and the results `X'`, `Y'` of two steps are close when their arguments `X`, `Y` are:
`E sup_{s ≤ t} ‖X' - Y'‖² ≤ c ∫₀ᵗ E sup_{r ≤ s} ‖X - Y‖² ds`. If the steps from one process `Z₀`
stay at a finite distance from it, some process agrees on `[0, T]`, almost surely, with the result
of a step from it. -/
theorem exists_fixedPoint_of_lintegral_runningSup_sub_sq_le (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    {R : (ℝ≥0 → Ω → ι → ℝ) → (ℝ≥0 → Ω → ι → ℝ) → Prop} {c : ℝ≥0}
    (hR : ∀ Z, StronglyAdapted ℱ Z → (∀ ω, Continuous fun t ↦ Z t ω) →
      ∃ Z', StronglyAdapted ℱ Z' ∧ (∀ ω, Continuous fun t ↦ Z' t ω) ∧ R Z Z')
    (hc : ∀ X Y X' Y', StronglyAdapted ℱ X → (∀ ω, Continuous fun t ↦ X t ω) →
      StronglyAdapted ℱ Y → (∀ ω, Continuous fun t ↦ Y t ω) → R X X' → R Y Y' → ∀ t ≤ T,
      ∫⁻ ω, runningSup (fun s ↦ X' s ω - Y' s ω) t ^ 2 ∂μ
        ≤ c * ∫⁻ r in Ioc 0 t, ∫⁻ ω, runningSup (fun s ↦ X s ω - Y s ω) r ^ 2 ∂μ ∂timeMeasure)
    {Z₀ : ℝ≥0 → Ω → ι → ℝ} (hZ₀ : StronglyAdapted ℱ Z₀) (hZ₀c : ∀ ω, Continuous fun t ↦ Z₀ t ω)
    (hfin : ∀ Z, R Z₀ Z → ∫⁻ ω, runningSup (fun s ↦ Z s ω - Z₀ s ω) T ^ 2 ∂μ ≠ ∞) :
    ∃ X X', StronglyAdapted ℱ X ∧ (∀ ω, Continuous fun t ↦ X t ω) ∧ R X X' ∧
      ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = X' t ω := by
  -- the iterates
  let P : Type _ := {Z : ℝ≥0 → Ω → ι → ℝ // StronglyAdapted ℱ Z ∧ ∀ ω, Continuous fun t ↦ Z t ω}
  have hstep (Z : P) : ∃ Z' : P, R Z.1 Z'.1 := by
    obtain ⟨Z', h1, h2, h3⟩ := hR Z.1 Z.2.1 Z.2.2
    exact ⟨⟨Z', h1, h2⟩, h3⟩
  choose Φ hΦ using hstep
  let Z (n : ℕ) : P := Φ^[n] ⟨Z₀, hZ₀, hZ₀c⟩
  have hZ (n : ℕ) : R (Z n).1 (Z (n + 1)).1 := by
    rw [show Z (n + 1) = Φ (Z n) from Function.iterate_succ_apply' Φ n _]
    exact hΦ _
  -- geometric decay
  let l : ℝ≥0 := 8 * c + 1
  let e (t : ℝ≥0) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (l * t))
  let M₀ : ℝ≥0∞ := ∫⁻ ω, runningSup (fun s ↦ (Z 1).1 s ω - (Z 0).1 s ω) T ^ 2 ∂μ
  have hM₀ : M₀ ≠ ∞ := hfin _ (hZ 0)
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
      have h2 : 1 ≤ e t := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))
      rw [pow_zero, mul_one]
      exact (lintegral_mono fun ω ↦ pow_le_pow_left₀ zero_le (runningSup_mono _ ht) 2).trans
        (le_mul_of_one_le_right zero_le h2)
    | succ n ih =>
      intro t ht
      refine (hc _ _ _ _ (Z (n + 1)).2.1 (Z (n + 1)).2.2 (Z n).2.1 (Z n).2.2 (hZ (n + 1)) (hZ n)
        t ht).trans ?_
      calc (c : ℝ≥0∞) * ∫⁻ r in Ioc 0 t,
            ∫⁻ ω, runningSup (fun s ↦ (Z (n + 1)).1 s ω - (Z n).1 s ω) r ^ 2 ∂μ ∂timeMeasure
        _ ≤ c * ∫⁻ r in Ioc 0 t, M₀ * (8⁻¹) ^ n * e r ∂timeMeasure :=
          mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc fun r hr ↦
            ih r (hr.2.trans ht)) _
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
  obtain ⟨X', hX', hX'c, hXX'⟩ := hR X hX hXc
  have hlim (C : ℝ≥0∞) (hC : C ≠ ∞) : Tendsto (fun n : ℕ ↦ C * (4⁻¹ : ℝ≥0∞) ^ n) atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul (a := C)
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 4⁻¹)
        (ENNReal.inv_lt_one.2 (by norm_num))) (Or.inr hC)
    rwa [mul_zero] at h1
  have hX'Z (n : ℕ) : ∫⁻ ω, runningSup (fun s ↦ X' s ω - (Z (n + 1)).1 s ω) T ^ 2 ∂μ
      ≤ c * T * (8 * M) * (4⁻¹) ^ n := by
    refine (hc _ _ _ _ hX hXc (Z n).2.1 (Z n).2.2 hXX' (hZ n) T le_rfl).trans ?_
    calc (c : ℝ≥0∞) * ∫⁻ r in Ioc 0 T,
          ∫⁻ ω, runningSup (fun s ↦ X s ω - (Z n).1 s ω) r ^ 2 ∂μ ∂timeMeasure
      _ ≤ c * ∫⁻ r in Ioc 0 T, 8 * M * (4⁻¹) ^ n ∂timeMeasure :=
        mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc fun r hr ↦ (lintegral_mono fun ω ↦
          pow_le_pow_left₀ zero_le (runningSup_mono _ hr.2) 2).trans (hXZ n)) _
      _ = _ := by
        rw [setLIntegral_const, timeMeasure_Ioc, NNReal.coe_zero, sub_zero,
          ENNReal.ofReal_coe_nnreal]
        ring
  refine ⟨X, X', hX, hXc, hXX', ae_forall_eq_of_tendsto_lintegral_runningSup hX hXc hX' hX'c
    (fun n ↦ (Z (n + 1)).2.1) (fun n ↦ (Z (n + 1)).2.2)
    ((tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlim (8 * M) (by finiteness))
      (fun _ ↦ zero_le) hXZ).comp (tendsto_add_atTop_nat 1))
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hlim (c * T * (8 * M)) (by finiteness)) (fun _ ↦ zero_le) hX'Z)⟩

/-! ### Existence -/

/-- **Existence for a square-integrable start**, on `[0, T]`, on a filtration that contains the null
sets. -/
theorem LipschitzCoeff.exists_isSDESolution_of_lintegral_sq_ne_top (hc : LipschitzCoeff b σ T K)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hy : Measurable[ℱ 0] y)
    (hy2 : ∫⁻ ω, ‖y ω‖ₑ ^ 2 ∂μ ≠ ∞) :
    ∃ X, IsSDESolution hB b σ T y X := by
  have hfin : stepConst ι J T K * ∫⁻ ω, ∫⁻ _ in Ioc 0 T, (‖y ω‖ₑ + 1) ^ 2 ∂timeMeasure ∂μ ≠ ∞ := by
    refine ENNReal.mul_ne_top ENNReal.coe_ne_top (ne_top_of_le_ne_top ?_ (lintegral_mono fun ω ↦
      setLIntegral_mono' measurableSet_Ioc fun _ _ ↦ sq_add_two_le ‖y ω‖ₑ 1))
    simp only [setLIntegral_const, timeMeasure_Ioc, add_mul]
    rw [lintegral_add_right _ measurable_const, lintegral_mul_const' _ _ (by finiteness),
      lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_const, measure_univ]
    finiteness
  obtain ⟨X, X', hX, hXc, hstep, hXX'⟩ := exists_fixedPoint_of_lintegral_runningSup_sub_sq_le
    (T := T) (μ := μ) (R := IsPicardStep hB b σ T y) (c := stepConst ι J T K) h0
    (fun _ ↦ exists_isPicardStep h0 hB hBc hc.pathIntegrableCoeff hy)
    (fun X Y _ _ hX hXc hY hYc h h' t ht ↦
      (h.lintegral_sub_sq_le hBc hc hX hXc hY hYc h' ht).trans
        (mul_le_mul_right (lintegral_mono fun r ↦ lintegral_mono fun ω ↦ pow_le_pow_left₀ zero_le
          (enorm_le_runningSup (fun s ↦ X s ω - Y s ω) le_rfl) 2) _))
    (Z₀ := fun _ ↦ y) (fun t ↦ (hy.mono (ℱ.mono zero_le) le_rfl).stronglyMeasurable)
    (fun _ ↦ continuous_const) fun _ h ↦ ne_top_of_le_ne_top hfin
      (h.lintegral_sub_start_sq_le hBc hc fun _ ↦ continuous_const)
  exact ⟨X, hstep.isSDESolution hc.pathIntegrableCoeff hX hXc hXX'⟩

end MathFinLib.FilteredIto
