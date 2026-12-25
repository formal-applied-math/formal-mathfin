/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla, Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.SDE.LipschitzEstimate
public import MathFinLib.Probability.Brownian.SDE.LpEstimate
public import MathFinLib.Probability.Brownian.SDE.Pasting
public import MathFinLib.Probability.Brownian.SDE.PicardIteration

/-!
# Lipschitz stochastic differential equations: solutions for every start and every horizon

Let the coefficients be Lipschitz in the state on every horizon `[0, T]`, with a constant that may
depend on `T`. On a filtration that contains the null sets at time zero there is one continuous
adapted process that solves the equation on every horizon, for every start that is measurable at
time zero. No moment of the start is assumed. With `IsLipschitzCoeff.sdePathwiseUnique` the solution
is unique up to a null set. A filtration without the null sets may be completed by
`IsBrownianFamily.nullAugmentation`.

For a square-integrable start this is the case of deterministic coefficients of the existence
theorem for random Lipschitz coefficients (`exists_hasItoDifferential_of_lipschitzWith` in
`LpEstimate.lean`, by Picard iteration). The passage to all starts, all horizons and all initial
laws is in `Pasting.lean`.

The null sets are used because a solution is asked to be adapted and continuous on every path, while
the stochastic integral is continuous almost surely. The file does not decide whether existence can
fail without them.

The equation for one real process is in `ScalarSolution.lean`.

## Main results

* `IsLipschitzCoeff.isPathIntegrableCoeff`: Lipschitz coefficients are path-integrable.
* `IsPicardStep.lintegral_sub_sq_le`: the distance of two Picard steps.
* `LipschitzCoeff.exists_isSDESolution_of_lintegral_sq_ne_top`: existence on `[0, T]` for a
  square-integrable start.
* `IsLipschitzCoeff.exists_solvesSDE`: existence on a filtration that contains the null sets.
* `IsLipschitzCoeff.exists_solvesSDE_forall_start`: from a point, on every path.
* `IsLipschitzCoeff.exists_unique_solvesSDE`: the same with uniqueness.
* `IsLipschitzCoeff.exists_isWeakSolutionLaw`: for each probability measure on the state space
  there is a weak solution whose start has that law.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Theorem 5.2.9

## Tags

stochastic differential equation, strong solution, weak solution, existence, Picard iteration,
MSC 60H10
-/

@[expose] public section

noncomputable section

namespace MathFinLib.FilteredIto

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.LocalIto
  MathFinLib.FilteredIto.CommonStopping
open scoped NNReal ENNReal

universe u v

section Vector

variable {Ω ι J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} [Fintype ι] [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
  {b : ℝ≥0 → (ι → ℝ) → ι → ℝ} {σ : ℝ≥0 → (ι → ℝ) → ι → J → ℝ} {T K : ℝ≥0}
  {y : Ω → ι → ℝ} {X Y : ℝ≥0 → Ω → ι → ℝ}

/-! ### The coefficients along continuous paths -/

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

/-! ### The distance of two Picard steps -/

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

/-! ### Existence -/

/-- **Existence for a square-integrable start**, on `[0, T]`, on a filtration that contains the null
sets. -/
theorem LipschitzCoeff.exists_isSDESolution_of_lintegral_sq_ne_top (hc : LipschitzCoeff b σ T K)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hy : Measurable[ℱ 0] y)
    (hy2 : ∫⁻ ω, ‖y ω‖ₑ ^ 2 ∂μ ≠ ∞) :
    ∃ X, IsSDESolution hB b σ T y X := by
  have hfin : ∫⁻ ω, ∫⁻ _ in Ioc 0 T, (‖y ω‖ₑ + 1) ^ 2 ∂timeMeasure ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (lintegral_mono fun ω ↦
      setLIntegral_mono' measurableSet_Ioc fun _ _ ↦ sq_add_two_le ‖y ω‖ₑ 1)
    simp only [setLIntegral_const, timeMeasure_Ioc, add_mul]
    rw [lintegral_add_right _ measurable_const, lintegral_mul_const' _ _ (by finiteness),
      lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_const, measure_univ]
    finiteness
  have hG : ∫⁻ ω, ∫⁻ _ in Ioc 0 T, ((K : ℝ≥0∞) * (‖y ω‖ₑ + 1)) ^ (2 : ℝ) ∂timeMeasure ∂μ
      ≠ ∞ := by
    simp only [ENNReal.rpow_two, mul_pow]
    simp_rw [lintegral_const_mul' _ _ (by finiteness : (K : ℝ≥0∞) ^ 2 ≠ ∞)]
    exact ENNReal.mul_ne_top (by finiteness) hfin
  have hβp (Z : ℝ≥0 → Ω → ι → ℝ) (hZ : StronglyAdapted ℱ Z)
      (hZc : ∀ ω, Continuous fun t ↦ Z t ω) (i : ι) :
      PredictableMemLp ℱ μ T 1 fun s ω ↦ b s (Z s ω) i :=
    ⟨_, isStronglyPredictable_comp (f := fun s x ↦ b s x i)
      ((measurable_pi_apply i).comp hc.measurable_drift) hZ hZc,
      fun ω ↦ memLp_one_iff_integrable.2 (hc.pathIntegrableCoeff.drift (hZc ω) i),
      ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl⟩
  have hγp (Z : ℝ≥0 → Ω → ι → ℝ) (hZ : StronglyAdapted ℱ Z)
      (hZc : ∀ ω, Continuous fun t ↦ Z t ω) (i : ι) (j : J) :
      PredictableMemLp ℱ μ T 2 fun s ω ↦ σ s (Z s ω) i j := by
    have h := hc.pathIntegrableCoeff.pathwiseSquareIntegrable hZ hZc i j
    exact ⟨_, h.predictable, fun ω ↦ (memLp_two_iff_integrable_sq
      (IsStronglyPredictable.measurable_path h.predictable ω).aestronglyMeasurable).2
        (h.integrable_sq ω), ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl⟩
  obtain ⟨X, hX, hXc, hX0, hXd⟩ := exists_hasItoDifferential_of_lipschitzWith (T := T) (K := K)
    h0 hB hBc (β := fun s _ ↦ b s) (γ := fun s _ ↦ σ s)
    (fun s hs _ ↦ hc.lipschitz_drift s hs) (fun s hs _ ↦ hc.lipschitz_diffusion s hs) hβp hγp hy
    (G := fun _ ω ↦ (K : ℝ≥0∞) * (‖y ω‖ₑ + 1))
    (ae_of_all _ fun ω ↦ (ae_restrict_iff' measurableSet_Ioc).2 <| ae_of_all _ fun s hs ↦ by
      simpa using hc.enorm_drift_le hs.2 (y ω))
    (ae_of_all _ fun ω ↦ (ae_restrict_iff' measurableSet_Ioc).2 <| ae_of_all _ fun s hs ↦ by
      simpa using hc.enorm_diffusion_le hs.2 (y ω)) hG
  exact ⟨X, (isSDESolution_iff_hasItoDifferential hBc hc.pathIntegrableCoeff).2 ⟨hX, hXc, hX0, hXd⟩⟩

/-- **Existence on `[0, T]`**, for every start that is measurable at time zero. -/
theorem LipschitzCoeff.exists_isSDESolution (hc : LipschitzCoeff b σ T K)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hy : Measurable[ℱ 0] y) :
    ∃ X, IsSDESolution hB b σ T y X :=
  exists_isSDESolution_of_forall_lintegral_sq_ne_top hBc
    (fun _ ↦ hc.exists_isSDESolution_of_lintegral_sq_ne_top h0 hB hBc) hy

/-- **Existence.** Let the coefficients be Lipschitz on every horizon and let the filtration
contain the null sets at time zero. For every start `y` that is measurable at time zero, one
continuous adapted process solves the equation on every horizon and starts from `y` almost surely.
No moment of `y` is assumed. -/
theorem IsLipschitzCoeff.exists_solvesSDE (hc : IsLipschitzCoeff b σ) (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hB : IsBrownianFamily B ℱ μ) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hy : Measurable[ℱ 0] y) : ∃ X, SolvesSDE hB b σ X ∧ ∀ᵐ ω ∂μ, X ω 0 = y ω := by
  choose K hK using hc
  exact exists_solvesSDE_of_forall_nat h0 hBc (fun T ↦ (hK T).pathIntegrableCoeff)
    (fun n ↦ (hK n).exists_isSDESolution h0 hB hBc hy) fun n _ _ hX hX' ↦
      hX.ae_forall_eq_of_lipschitzWith hBc (hK n).lipschitz_drift (hK n).lipschitz_diffusion hX'
        .rfl

/-- **Existence from a point, on every path.** From a deterministic start the solution can be taken
to start there on every path. The comparison theorems up to an exit time ask for such a solution
(`SolvesSDE.isSolutionIn`). -/
theorem IsLipschitzCoeff.exists_solvesSDE_forall_start (hc : IsLipschitzCoeff b σ)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (x : ι → ℝ) :
    ∃ X, SolvesSDE hB b σ X ∧ ∀ ω, X ω 0 = x := by
  obtain ⟨X, hX, hXx⟩ := hc.exists_solvesSDE h0 hB hBc (y := fun _ ↦ x)
    (@measurable_const _ _ _ (ℱ 0) x)
  obtain ⟨Y, hY, hYx, -⟩ := hX.exists_forall_start hBc hc.isPathIntegrableCoeff hXx
  exact ⟨Y, hY, hYx⟩

/-- **Existence and uniqueness for Lipschitz coefficients.** On a filtration that contains the null
sets at time zero there is a solution on `[0, ∞)` from every start `y` that is known at time zero,
and every other solution from `y` agrees with it almost surely, at all times. The start needs no
moment. Uniqueness alone does not need the null sets, and of the coefficients only the
Lipschitz bounds (`SolvesSDE.ae_eq_of_lipschitzWith`). -/
theorem IsLipschitzCoeff.exists_unique_solvesSDE (hc : IsLipschitzCoeff b σ)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hy : Measurable[ℱ 0] y) :
    ∃ X, SolvesSDE hB b σ X ∧ (∀ᵐ ω ∂μ, X ω 0 = y ω) ∧
      ∀ X', SolvesSDE hB b σ X' → (∀ᵐ ω ∂μ, X' ω 0 = y ω) → ∀ᵐ ω ∂μ, X' ω = X ω := by
  obtain ⟨X, hX, hXy⟩ := hc.exists_solvesSDE h0 hB hBc hy
  exact ⟨X, hX, hXy, fun X' hX' hX'y ↦
    hX'.ae_eq_of_lipschitzWith hBc hc.exists_lipschitzWith hX
      (hXy.mp (hX'y.mono fun _ h' h ↦ h'.trans h.symm))⟩

end Vector

/-- **A weak solution from every initial law.** For Lipschitz coefficients and a probability measure
`μ₀` on the state space there is a weak solution whose start has the law `μ₀`. -/
theorem IsLipschitzCoeff.exists_isWeakSolutionLaw {ι : Type u} {J : Type v} [Fintype ι] [Fintype J]
    {b : ℝ≥0 → (ι → ℝ) → ι → ℝ} {σ : ℝ≥0 → (ι → ℝ) → ι → J → ℝ} (hc : IsLipschitzCoeff b σ)
    (μ₀ : Measure (ι → ℝ)) [IsProbabilityMeasure μ₀] :
    ∃ Q, IsWeakSolutionLaw b σ Q ∧ Q.map (fun x ↦ x 0) = μ₀ :=
  exists_isWeakSolutionLaw_of_exists_solvesSDE
    (fun _ _ _ _ _ _ hB hBc h0 _ hy ↦ hc.exists_solvesSDE h0 hB hBc hy) μ₀

end MathFinLib.FilteredIto
