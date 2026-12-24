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
* `brownian_isPreBrownianReal_completed`, `brownian_completed_filtered`, `brownian_usual_filtered`:
  `brownian` is a pre-Brownian
  motion under the completed Gaussian limit measure, and a Brownian motion for
  `brownianUsualFiltration` there: adapted, with each increment independent of the completed,
  right-continuous past (`IsFilteredPreBrownian`, the predicate the Girsanov and Black-Scholes
  files use). The value results below are about this Brownian motion on this usual filtration.
* `brownianClassicalCandidate_usual_supermartingale`: for a `DividendPutSolution`, `0 ≤ K`,
  `0 ≤ r`, `0 < σ`, the classical candidate is a supermartingale for the usual filtration under
  the completed measure.
* `brownianUsualAmericanPut_eq_raw`: for a `DividendPutSolution`, `0 < K`, `0 ≤ r`, `0 < σ` and
  `0 < S`, the usual-filtration American put value equals the raw one.
* `brownianUsualExerciseBoundary_bounds`, `brownianUsualExerciseBoundary_at_expiry`,
  `brownianUsualExerciseBoundary_antitone`, `brownianUsualAmericanPut_boundary`: for `0 ≤ K` and
  `0 ≤ r` the usual exercise boundary lies in `[0, K]`, is `K` at maturity and nonincreasing in the
  time to maturity, and the put is worth `K - S` there.
* `brownianUsual_boundary_eq_classical`: under the same solution and parameter hypotheses, for
  `τ > 0` the usual exercise boundary at `τ` equals `K exp (b (σ²/2 · τ))`.
* `brownianUsual_boundary_conclusions`: under the same hypotheses, for `τ > 0`, the second
  derivative of the log-boundary (over `K`) in time-to-expiry is nonnegative and that of the
  stock boundary is positive at `τ`.

## Tags

usual filtration, completed filtration, American put value, Brownian filtration, stopping value,
MSC 60G40, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Stopping

open Set Filter MeasureTheory ProbabilityTheory Boundary
open scoped NNReal Topology
open MathFinLib.ItoLocalMartingale (nullAugmentation supermartingale_nullAugmentation)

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
    brownianUsualFiltration.IsComplete (completedMeasure gaussianLimit) := by
  constructor
  intro s hs t
  apply (nullAugmentation (m0 := completedMeasurableSpace gaussianLimit)
    (completedAmbientFiltration gaussianLimit brownianFiltration)
    (completedMeasure gaussianLimit)).le_rightCont t
  apply (show MathFinLib.ItoLocalMartingale.nullsAlg _ (completedMeasure gaussianLimit) ≤
    nullAugmentation (m0 := completedMeasurableSpace gaussianLimit)
      (completedAmbientFiltration gaussianLimit brownianFiltration)
      (completedMeasure gaussianLimit) t from le_sup_right)
  exact MeasurableSpace.measurableSet_generateFrom ⟨measurableSet_of_null hs,hs⟩

theorem brownian_completed_measurable :
    @Measurable (ℝ≥0 × (ℝ≥0 → ℝ)) ℝ
      ((inferInstance : MeasurableSpace ℝ≥0).prod (completedMeasurableSpace gaussianLimit))
      inferInstance brownian.uncurry := by
  have hm (t : ℝ≥0) : Measurable[completedMeasurableSpace gaussianLimit] (brownian t) :=
    (measurable_brownian t).mono (ambient_le_completion gaussianLimit) le_rfl
  let : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
  exact measurable_uncurry_of_continuous_of_measurable continuous_brownian
    hm

theorem brownian_isPreBrownianReal_completed :
    @IsPreBrownianReal (ℝ≥0 → ℝ) (completedMeasurableSpace gaussianLimit) brownian
      (completedMeasure gaussianLimit) :=
  ⟨fun I ↦ hasLaw_completion gaussianLimit (isBrownianReal_brownian.hasLaw I)
    (Measurable.of_eval fun i ↦ measurable_brownian i)⟩

/-- `brownian` is a Brownian motion for the completed raw filtration under the completed Gaussian
limit measure: the raw independence of increments transfers to the completion. -/
theorem brownian_completed_filtered :
    @IsFilteredPreBrownian (ℝ≥0 → ℝ) (completedMeasurableSpace gaussianLimit) brownian
      (completedAmbientFiltration gaussianLimit brownianFiltration)
      (completedMeasure gaussianLimit) :=
  @IsFilteredPreBrownian.mk _ _ _ _ _ brownian_isPreBrownianReal_completed
    (fun t ↦ brownian_filtered.stronglyAdapted t)
    (fun s t hst ↦ indep_completion gaussianLimit
      (Measurable.comap_le ((measurable_brownian t).sub (measurable_brownian s)))
      (brownianFiltration.le s) (brownian_filtered.indep s t hst))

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

theorem brownianUsualAmericanPut_eq_raw {K r q σ S : ℝ}
    {p : ℝ → ℝ → ℝ} {b : ℝ → ℝ}
    (hp : DividendPutSolution (normalizedRate r σ) (normalizedRate q σ) p b)
    (hK : 0 < K) (hr : 0 ≤ r) (hσ : 0 < σ) (hS : 0 < S) (T : ℝ≥0) :
    brownianUsualAmericanPut K r q σ S T = brownianAmericanPut K r q σ S T := by
  have hb (t : ℝ≥0) (ω : ℝ≥0 → ℝ) : ‖classicalCandidate brownian K r q σ S p T t ω‖ ≤ K :=
    classicalCandidate_norm_le hp.toPutEnvelope brownian hK.le hr T t ω
  have hU0 : StronglyMeasurable (classicalCandidate brownian K r q σ S p T 0) :=
    ((classicalCandidate_adapted hp.toPutEnvelope brownian_adapted T 0).mono
      (brownianFiltration.le 0) le_rfl).stronglyMeasurable
  have hI0 := integral_completion_original gaussianLimit hU0
  have hinitial :=
      classicalCandidate_initial isBrownianReal_brownian.eval_zero_ae_eq_zero K r q σ S p T
  let θ := brownianClassicalContactRule K S hp T
  have hreward := integral_completion_original gaussianLimit
    (putReward_measurable measurable_brownian_uncurry K r q σ S
        θ.measurable_time).stronglyMeasurable
  have hcontact := brownianClassicalContactRule_expectedReward T hp hK hr hS hσ
  have hprice := brownian_price_identification (T := T) hp hK hr hS hσ
  have hsuper := brownianClassicalCandidate_usual_supermartingale (S := S) hp hK.le hr hσ T
  let θtime := θ.time
  have θstop := θ.stopping
  have θbound := θ.le_horizon
  let μ := completedMeasure gaussianLimit
  let : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
  let θ' : StoppingRule brownianUsualFiltration T :=
    { time := θtime
      stopping := fun t => brownian_completedRaw_le_usual t _ (θstop t)
      le_horizon := θbound }
  apply le_antisymm
  · have hu := value_le_supermartingale_candidate brownian_completed_measurable hK.le hr hS.le
      hsuper (classicalCandidate_continuous hp.toPutEnvelope continuous_brownian T) hb
      (fun _ ht ω => classicalCandidate_dominates hp.toPutEnvelope brownian hK hS ht ω)
    rw [hI0,integral_congr_ae hinitial] at hu
    simp only [integral_const,probReal_univ,one_smul] at hu
    rw [hprice]
    convert! hu using 1
  · have hl := expectedReward_le_value (P := μ) (q := q) (σ := σ)
      brownian_completed_measurable hK.le hr hS.le θ'
    change (∫ ω, putReward brownian K r q σ S θtime ω ∂_) ≤ _ at hl
    rw [hreward] at hl
    rw [hprice]
    rw [hcontact] at hl
    exact hl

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

theorem brownianUsual_boundary_eq_classical {K r q σ : ℝ}
    {p : ℝ → ℝ → ℝ} {b : ℝ → ℝ}
    (hp : DividendPutSolution (normalizedRate r σ) (normalizedRate q σ) p b)
    (hK : 0 < K) (hr : 0 ≤ r) (hσ : 0 < σ) {τ : ℝ} (hτ : 0 < τ) :
    brownianUsualExerciseBoundary K r q σ τ.toNNReal = K*Real.exp (b (σ^2/2*τ)) := by
  have hprice (S : ℝ) (hS : 0 < S) : brownianUsualAmericanPut K r q σ S τ.toNNReal =
      K*p (Real.log (S/K)) (σ^2/2*τ) := by
    rw [brownianUsualAmericanPut_eq_raw hp hK hr hσ hS,
      brownian_price_identification hp hK hr hS hσ,Real.coe_toNNReal _ hτ.le]
  have hz : ∀ᵐ ω ∂completedMeasure gaussianLimit, brownian 0 ω = 0 :=
    isBrownianReal_brownian.eval_zero_ae_eq_zero
  let : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
  exact threshold_eq_of_price_identification hp brownian_completed_measurable hz hK hr
    (mul_pos (div_pos (sq_pos_of_pos hσ) (by norm_num)) hτ) hprice

theorem brownianUsual_boundary_conclusions {K r q σ : ℝ}
    {p : ℝ → ℝ → ℝ} {b : ℝ → ℝ}
    (hp : DividendPutSolution (normalizedRate r σ) (normalizedRate q σ) p b)
    (hK : 0 < K) (hr : 0 ≤ r) (hσ : 0 < σ) {τ : ℝ} (hτ : 0 < τ) :
    (0 ≤ deriv
        (deriv (fun s : ℝ => Real.log (brownianUsualExerciseBoundary K r q σ s.toNNReal/K))) τ) ∧
      0 < deriv (deriv (fun s : ℝ => brownianUsualExerciseBoundary K r q σ s.toNNReal)) τ := by
  have he : (fun s : ℝ => brownianUsualExerciseBoundary K r q σ s.toNNReal) =ᶠ[𝓝 τ]
      (fun s : ℝ => brownianExerciseBoundary K r q σ s.toNNReal) := by
    filter_upwards [Ioi_mem_nhds hτ] with s hs
    rw [brownianUsual_boundary_eq_classical hp hK hr hσ hs,brownian_boundary_eq_classical
        hp hK hr hσ hs]
  have hlog := he.fun_comp (fun y => Real.log (y/K))
  simp only [Function.comp_def] at hlog
  rw [he.deriv.deriv_eq,hlog.deriv.deriv_eq]
  exact brownian_boundary_conclusions hp hK hr hσ hτ

end MathFinLib.BlackScholes.AmericanPut.Stopping
