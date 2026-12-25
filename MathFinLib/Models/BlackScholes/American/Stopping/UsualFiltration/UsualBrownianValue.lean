/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin, axknxla
-/
module

public import MathFinLib.Models.BlackScholes.American.Stopping.Brownian.FiltrationExtension
public import MathFinLib.Probability.Brownian.BrownianUsualFiltered
public import MathFinLib.Probability.Martingales.CompletedFiltration
public import
  MathFinLib.Models.BlackScholes.American.Stopping.UsualFiltration.ClassicalSupermartingale

/-!
# The American value on the completed usual Brownian filtration

## Main definitions

* `brownianUsualFiltration`: the usual filtration of `brownian`: the completed raw filtration,
  null-augmented and then made right-continuous.
* `brownianUsualAmericanPut`: the `americanPutValue` of `brownian` on `brownianUsualFiltration`,
  under the completed Gaussian limit measure.
* `brownianUsualExerciseBoundary`: the `exerciseThreshold` of `brownian` on
  `brownianUsualFiltration`, under the completed Gaussian limit measure.

## Main results

* `brownian_completedRaw_le_usual`: the completed raw Brownian filtration is contained in
  `brownianUsualFiltration`.
* `brownian_completed_measurable`: `brownian` is jointly measurable for the completed Gaussian
  σ-algebra.
* `brownian_completed_filtered`, `brownian_usual_filtered`: under the completed Gaussian limit
  measure `brownian` is a Brownian motion for the completed raw filtration and for
  `brownianUsualFiltration`: adapted, with each increment independent of the completed,
  right-continuous past (`IsFilteredPreBrownian`, the predicate the Girsanov and Black-Scholes
  files use). The value results below are about this Brownian motion on this usual filtration.
* `brownianClassicalCandidate_usual_supermartingale`: for a `DividendPutSolution`, `0 ≤ K`,
  `0 ≤ r`, `0 < σ`, the classical candidate is a supermartingale for the usual filtration under
  the completed measure.
* `brownianUsualExerciseBoundary_bounds`, `brownianUsualExerciseBoundary_at_expiry`,
  `brownianUsualExerciseBoundary_antitone`, `brownianUsualAmericanPut_boundary`: for `0 ≤ K` and
  `0 ≤ r` the usual exercise boundary lies in `[0, K]`, is `K` at maturity and nonincreasing in the
  time to maturity, and the put is worth `K - S` there.

That the value here is the one of the raw filtration is `brownianUsualAmericanPut_eq_raw_of_pos`
(`Bermudan/UsualGridMarkov.lean`); the classical form of this boundary and its convexity are there
too.

## Tags

usual filtration, completed filtration, American put value, Brownian filtration, stopping value,
MSC 60G40, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Stopping

open Set Filter MeasureTheory ProbabilityTheory Boundary
open scoped NNReal Topology
open MathFinLib.ItoLocalMartingale (isComplete_nullAugmentation nullAugmentation
  supermartingale_nullAugmentation)

/-- The usual filtration of `brownian`: the completed raw filtration, null-augmented and then
made right-continuous. -/
noncomputable def brownianUsualFiltration :
    Filtration ℝ≥0 (completedMeasurableSpace gaussianLimit) :=
  (nullAugmentation (m0 := completedMeasurableSpace gaussianLimit)
    (completedAmbientFiltration gaussianLimit brownianFiltration)
    (completedMeasure gaussianLimit)).rightCont

theorem brownian_completedRaw_le_usual :
    completedAmbientFiltration gaussianLimit brownianFiltration ≤ brownianUsualFiltration :=
  le_trans le_sup_left (nullAugmentation (m0 := completedMeasurableSpace gaussianLimit)
    (completedAmbientFiltration gaussianLimit brownianFiltration)
        (completedMeasure gaussianLimit)).le_rightCont

instance brownianUsualFiltration_isRightContinuous : brownianUsualFiltration.IsRightContinuous :=
  inferInstanceAs ((nullAugmentation (m0 := completedMeasurableSpace gaussianLimit)
    (completedAmbientFiltration gaussianLimit brownianFiltration)
    (completedMeasure gaussianLimit)).rightCont.IsRightContinuous)

instance brownianUsualFiltration_isComplete :
    brownianUsualFiltration.IsComplete (completedMeasure gaussianLimit) :=
  have := isComplete_nullAugmentation (μ := completedMeasure gaussianLimit)
    (completedAmbientFiltration gaussianLimit brownianFiltration)
  isComplete_rightCont

theorem brownian_completed_measurable :
    @Measurable (ℝ≥0 × (ℝ≥0 → ℝ)) ℝ
      ((inferInstance : MeasurableSpace ℝ≥0).prod (completedMeasurableSpace gaussianLimit))
      inferInstance brownian.uncurry := by
  have hm (t : ℝ≥0) : Measurable[completedMeasurableSpace gaussianLimit] (brownian t) :=
    (measurable_brownian t).mono (ambient_le_completion gaussianLimit) le_rfl
  let : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
  exact measurable_uncurry_of_continuous_of_measurable continuous_brownian
    hm

/-- `brownian` is a Brownian motion for the completed raw filtration under the completed Gaussian
limit measure: the raw independence of increments transfers to the completion. -/
theorem brownian_completed_filtered :
    @IsFilteredPreBrownian (ℝ≥0 → ℝ) (completedMeasurableSpace gaussianLimit) brownian
      (completedAmbientFiltration gaussianLimit brownianFiltration)
      (completedMeasure gaussianLimit) :=
  brownian_filtered.completion

/-- **`brownian` is a Brownian motion for the usual filtration.** Under the completed Gaussian
limit measure, `brownian` is adapted to `brownianUsualFiltration` and each increment
`brownian t - brownian s` is independent of its completed, right-continuous past at `s`: the
canonical case of `IsFilteredPreBrownian.nullAugmentation_rightCont`, for the completed raw
filtration (`brownian_completed_filtered`) and the continuous paths of `brownian`. -/
theorem brownian_usual_filtered :
    @IsFilteredPreBrownian (ℝ≥0 → ℝ) (completedMeasurableSpace gaussianLimit) brownian
      brownianUsualFiltration (completedMeasure gaussianLimit) := by
  let : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
  exact brownian_completed_filtered.nullAugmentation_rightCont continuous_brownian

/-- The `americanPutValue` of `brownian` on `brownianUsualFiltration`, under the completed
Gaussian limit measure. -/
noncomputable def brownianUsualAmericanPut (K r q σ S : ℝ) (T : ℝ≥0) : ℝ :=
  @americanPutValue (ℝ≥0 → ℝ) (completedMeasurableSpace gaussianLimit)
    (completedMeasure gaussianLimit) brownianUsualFiltration brownian K r q σ S T

/-- For a `DividendPutSolution`, `0 ≤ K`, `0 ≤ r` and `0 < σ`, the classical candidate is a
supermartingale for the usual filtration under the completed measure. -/
theorem brownianClassicalCandidate_usual_supermartingale {K r q σ S : ℝ}
    {p : ℝ → ℝ → ℝ} {b : ℝ → ℝ}
    (hp : DividendPutSolution (normalizedRate r σ) (normalizedRate q σ) p b)
    (hK : 0 ≤ K) (hr : 0 ≤ r) (hσ : 0 < σ) (T : ℝ≥0) :
    Supermartingale (classicalCandidate brownian K r q σ S p T)
      brownianUsualFiltration (completedMeasure gaussianLimit) := by
  have hb (t : ℝ≥0) (ω : ℝ≥0 → ℝ) : ‖classicalCandidate brownian K r q σ S p T t ω‖ ≤ K :=
    classicalCandidate_norm_le hp.toPutEnvelope brownian hK hr T t ω
  have hu := supermartingale_completion gaussianLimit
    (brownianClassicalCandidate_supermartingale (S := S) hp.toPutEnvelope hp.putWaiting hK hr hσ T)
  let : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
  exact bounded_continuous_supermartingale_rightCont (supermartingale_nullAugmentation hu)
    (classicalCandidate_continuous hp.toPutEnvelope continuous_brownian T) hb

/-- The `exerciseThreshold` of `brownian` on `brownianUsualFiltration`, under the completed
Gaussian limit measure. -/
noncomputable def brownianUsualExerciseBoundary (K r q σ : ℝ) (T : ℝ≥0) : ℝ :=
  @exerciseThreshold (ℝ≥0 → ℝ) (completedMeasurableSpace gaussianLimit)
    (completedMeasure gaussianLimit) brownianUsualFiltration brownian K r q σ T

/-- The exercise boundary lies between `0` and the strike. -/
theorem brownianUsualExerciseBoundary_bounds {K r q σ : ℝ} (hK : 0 ≤ K) (hr : 0 ≤ r) (τ : ℝ≥0) :
    0 ≤ brownianUsualExerciseBoundary K r q σ τ ∧
      brownianUsualExerciseBoundary K r q σ τ ≤ K := by
  let μ := completedMeasure gaussianLimit
  have hz : ∀ᵐ ω ∂μ, brownian 0 ω = 0 := isBrownianReal_brownian.eval_zero_ae_eq_zero
  let : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
  exact threshold_bounds (P := μ) (𝓕 := brownianUsualFiltration) brownian_completed_measurable
    hz hK hr

/-- At maturity the exercise boundary is the strike. -/
theorem brownianUsualExerciseBoundary_at_expiry {K r q σ : ℝ} (hK : 0 ≤ K) (hr : 0 ≤ r) :
    brownianUsualExerciseBoundary K r q σ 0 = K := by
  let μ := completedMeasure gaussianLimit
  have hz : ∀ᵐ ω ∂μ, brownian 0 ω = 0 := isBrownianReal_brownian.eval_zero_ae_eq_zero
  let : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
  exact threshold_at_expiry (P := μ) (𝓕 := brownianUsualFiltration) brownian_completed_measurable
    hz hK hr

/-- The exercise boundary is nonincreasing in the time to maturity. -/
theorem brownianUsualExerciseBoundary_antitone {K r q σ : ℝ} (hK : 0 ≤ K) (hr : 0 ≤ r) :
    Antitone (brownianUsualExerciseBoundary K r q σ) := by
  let μ := completedMeasure gaussianLimit
  have hz : ∀ᵐ ω ∂μ, brownian 0 ω = 0 := isBrownianReal_brownian.eval_zero_ae_eq_zero
  let : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
  exact threshold_antitone_horizon (P := μ) (𝓕 := brownianUsualFiltration)
    brownian_completed_measurable hz hK hr

/-- At the exercise boundary the American put is worth its exercise value. -/
theorem brownianUsualAmericanPut_boundary {K r q σ : ℝ} (hK : 0 ≤ K) (hr : 0 ≤ r) (τ : ℝ≥0) :
    brownianUsualAmericanPut K r q σ (brownianUsualExerciseBoundary K r q σ τ) τ =
      K - brownianUsualExerciseBoundary K r q σ τ := by
  let μ := completedMeasure gaussianLimit
  have hz : ∀ᵐ ω ∂μ, brownian 0 ω = 0 := isBrownianReal_brownian.eval_zero_ae_eq_zero
  let : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
  exact (threshold_mem_exerciseSet (P := μ) (𝓕 := brownianUsualFiltration)
    brownian_completed_measurable hz hK hr).2.2

end MathFinLib.BlackScholes.AmericanPut.Stopping
