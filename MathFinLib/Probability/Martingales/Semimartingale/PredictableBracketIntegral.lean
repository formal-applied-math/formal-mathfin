/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Martingales.Semimartingale.PredictableBracket

/-!
# The predictable bracket of a stochastic integral

Let `M` be a local martingale with the predictable bracket `⟨M⟩`, let `K` be predictable, bounded or
not, and let `Y = ∫ K dM` in the sense of `IsVectorIntegral` for one integrator. The measure is
finite and the filtration satisfies the usual conditions, except where a statement asks for less.

* `K` is integrable and `Y` locally square integrable exactly if `∫_(0,T] K² d⟨M⟩ < ∞` for all `T`,
  almost surely. Then `⟨Y⟩ = ∫ K² d⟨M⟩`.
* If `E ∫_(0,T] K² d⟨M⟩ < ∞` for all `T`, then `Y` is a martingale with values in `L²`.
* If `Y` is a martingale, `E Y_T² = E ∫_(0,T] K² d⟨M⟩` in `[0, ∞]`: the **isometry**.
* `⟨∫ H dS, N⟩ = ∫ H d⟨S, N⟩`, also for a vector `S` of local martingales.

The second and the third statement hold with `[M, M]` in place of `⟨M⟩` for every sigma-martingale
`M`, locally square integrable or not, and `K` is then integrable too.

The general tool is a statement on increasing processes: if `B` is the compensator of `A`, then
`∫ f dB` is the compensator of `∫ f dA` for every predictable `f ≥ 0` for which the two integrals
are finite.

## Main results

* `IsCadlagIncreasing.exists_isCadlagIncreasing_lintegral`: increasing versions of `∫ f dB`.
* `IsCompensator.lintegral`: the compensator of an integral with a nonnegative integrand.
* `IsSigmaMartingale.isLocalMartingale_of_isLocallyDominated`,
  `IsSigmaMartingale.martingale_of_lintegral_covariation_ne_top`: sigma-martingales with an
  integrable `[Y, Y]`.
* `IsSigmaMartingale.isVectorIntegrable_of_lintegral_ne_top`,
  `IsVectorIntegral.martingale_of_lintegral_ne_top`,
  `IsVectorIntegral.lintegral_sq_eq_of_martingale`: the theory in `L²` with `[M, M]`.
* `IsPredictableBracket.martingale_of_lintegral_ne_top`, `IsPredictableBracket.lintegral_sq_eq`:
  the theory in `L²` with `⟨M⟩`.
* `IsPredictableBracket.isVectorIntegrable`,
  `IsPredictableBracket.exists_isVectorIntegral_isLocallySquareIntegrable_iff`: when `∫ K dM` exists
  and is locally square integrable.
* `IsPredictableBracket.isPredictableBracket_integral_self`,
  `IsPredictableBracket.ae_lintegral_sq_eq`: `⟨∫ K dM⟩ = ∫ K² d⟨M⟩`.
* `IsPredictableBracket.isVectorIntegral_congr`: integrands which agree almost everywhere for
  `d⟨M⟩` have the same integral.
* `IsPredictableBracket.stochInt`, `IsPredictableBracket.isVectorIntegral`,
  `IsPredictableBracket.ae_eq_integral`: `⟨∫ H dS, N⟩ = ∫ H d⟨S, N⟩`.

## References

* [H. Kunita and S. Watanabe, *On square integrable martingales*][KunitaWatanabe1967]
* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapter IV
* [J. Jacod and A. Shiryaev, *Limit Theorems for Stochastic Processes*][JacodShiryaev2003],
  chapter I, §4

## Tags

stochastic integral, isometry, predictable bracket, square-integrable martingale, sigma-martingale,
compensator, MSC 60H05, MSC 60G44, MSC 60G48
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal Topology

variable {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {A B C D M N X Y Z : ℝ≥0 → Ω → ℝ} {H K : ℝ≥0 × Ω → ℝ}
  {S : ι → ℝ≥0 → Ω → ℝ} {I J : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ}

/-! ### Integrals of nonnegative processes along the paths -/

section Version

variable {f : ℝ≥0 × Ω → ℝ≥0∞}

/-- **An increasing process is its own variation**: `|dB| = dB` along every path. -/
theorem IsCadlagIncreasing.pathMeasure_variation (hB : IsCadlagIncreasing 𝓕 B) (T : ℝ≥0) (ω : Ω) :
    hB.isCadlagFiniteVariation.variation.pathMeasure T ω = hB.pathMeasure T ω := by
  refine IsCadlagIncreasing.pathMeasure_congr _ _ hB fun t _ ↦ ?_
  have h := (hB.isCadlagFiniteVariation.boundedVariation ω)
  have h1 := eVariationOn_Icc_eq_ofReal_variationProcess h t
  have h2 := ((hB.mono ω).monotoneOn univ).eVariationOn_eq (mem_univ 0) (mem_univ t)
  rw [univ_inter, h1, hB.zero, sub_zero] at h2
  exact (ENNReal.ofReal_eq_ofReal_iff (hB.isCadlagFiniteVariation.variation.nonneg t ω)
    (hB.nonneg t ω)).1 h2

/-- If `C_T = ∫_(0,T] f dB` for all `T` along a path, then `dC = f dB` along this path. -/
theorem IsCadlagIncreasing.pathMeasure_eq_withDensity (hB : IsCadlagIncreasing 𝓕 B)
    (hC : IsCadlagIncreasing 𝓕 C) {g : ℝ≥0 → ℝ≥0∞} {ω : Ω}
    (h : ∀ T, ∫⁻ s, g s ∂hB.pathMeasure T ω = ENNReal.ofReal (C T ω)) (T : ℝ≥0) :
    hC.pathMeasure T ω = (hB.pathMeasure T ω).withDensity g := by
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  rw [hC.pathMeasure_Iic, withDensity_apply _ measurableSet_Iic, ← h]
  rcases le_total x T with hx | hx
  · rw [min_eq_left hx, hB.pathMeasure_eq_restrict hx]
  · rw [min_eq_right hx, Measure.restrict_eq_self_of_ae_mem]
    filter_upwards [hB.ae_mem_Ioc_pathMeasure T ω] with s hs
    exact hs.2.trans hx

/-- **The Doléans measure of `C = ∫ f dB` is the one of `B` with the density `f`**, written with
integrals of a nonnegative function `g`. -/
theorem IsCadlagIncreasing.lintegral_pathMeasure_mul (hB : IsCadlagIncreasing 𝓕 B)
    (hC : IsCadlagIncreasing 𝓕 C) (hf : Measurable f)
    (h : ∀ᵐ ω ∂P, ∀ T, ∫⁻ s, f (s, ω) ∂hB.pathMeasure T ω = ENNReal.ofReal (C T ω))
    {g : ℝ≥0 × Ω → ℝ≥0∞} (hg : Measurable g) (T : ℝ≥0) :
    ∫⁻ ω, ∫⁻ s, g (s, ω) ∂hC.pathMeasure T ω ∂P
      = ∫⁻ ω, ∫⁻ s, f (s, ω) * g (s, ω) ∂hB.pathMeasure T ω ∂P := by
  refine lintegral_congr_ae (h.mono fun ω h ↦ ?_)
  dsimp only
  rw [hB.pathMeasure_eq_withDensity hC h]
  exact lintegral_withDensity_eq_lintegral_mul _ (hf.comp measurable_prodMk_right)
    (hg.comp measurable_prodMk_right)

variable [IsFiniteMeasure P] [𝓕.IsComplete P]

/-- **A path integral `∫ f dB` with `f ≥ 0` has an increasing version**, if it is finite along
almost every path. It is predictable if `B` is, for a predictable `f` and a complete filtration. -/
theorem IsCadlagIncreasing.exists_isCadlagIncreasing_lintegral (hB : IsCadlagIncreasing 𝓕 B)
    {f : ℝ≥0 × Ω → ℝ} (hf : StronglyMeasurable[𝓕.predictable] f) (h0 : ∀ z, 0 ≤ f z)
    (h : ∀ᵐ ω ∂P, ∀ T, ∫⁻ s, ENNReal.ofReal (f (s, ω)) ∂hB.pathMeasure T ω ≠ ∞) :
    ∃ C, IsCadlagIncreasing 𝓕 C ∧ (IsStronglyPredictable 𝓕 B → IsStronglyPredictable 𝓕 C) ∧
      ∀ᵐ ω ∂P, ∀ T, ∫⁻ s, ENNReal.ofReal (f (s, ω)) ∂hB.pathMeasure T ω
        = ENNReal.ofReal (C T ω) := by
  have hv := hB.pathMeasure_variation
  obtain ⟨Y, hY, hYe⟩ := hB.isCadlagFiniteVariation.exists_isVectorIntegral hf
    (h.mono fun ω h T ↦ by
      rw [hv]
      exact (lintegral_congr fun s ↦ Real.eNorm_of_nonneg (h0 _)).trans_ne (h T))
  set G : Set Ω := {ω | (∀ T, ∫⁻ s, ENNReal.ofReal (f (s, ω)) ∂hB.pathMeasure T ω
    = ENNReal.ofReal (Y T ω)) ∧ (∀ T, 0 ≤ Y T ω) ∧ Y 0 ω = 0 ∧ ∀ t, Y t ω - leftLim (Y · ω) t
      = f (t, ω) * (B t ω - leftLim (B · ω) t)}
  have hG : ∀ᵐ ω ∂P, ω ∈ G := by
    filter_upwards [h, hYe, hY.zero_ae_eq, hY.jump_ae_eq] with ω h1 h2 h3 h4
    have h5 (T : ℝ≥0) : Y T ω = ∫ s, f (s, ω) ∂hB.pathMeasure T ω := by
      rw [h2, hB.integral_eq_pathIntegral]
      rfl
    refine ⟨fun T ↦ ?_, fun T ↦ ?_, h3, fun t ↦ by simpa using h4 t⟩
    · rw [h5, ← ofReal_integral_eq_lintegral_ofReal ?_ (.of_forall fun s ↦ h0 _)]
      exact (lintegral_ofReal_ne_top_iff_integrable
        ((hf.mono 𝓕.predictable_le_prod).comp_measurable
          measurable_prodMk_right).aestronglyMeasurable (.of_forall fun s ↦ h0 _)).1 (h1 T)
    · rw [h5]
      exact integral_nonneg fun s ↦ h0 _
  have hGm (t : ℝ≥0) : MeasurableSet[𝓕 t] G :=
    (Filtration.IsComplete.measurableSet_of_null (𝓕 := 𝓕) (ae_iff.1 hG) t).of_compl
  refine ⟨fun t ↦ G.indicator (Y t), ⟨fun t ↦ (hY.adapted t).indicator (hGm t), fun ω ↦ ?_,
    fun ω ↦ ?_, fun ω s t hst ↦ ?_⟩, fun hp ↦ ?_, ?_⟩
  · by_cases hω : ω ∈ G
    · simpa only [indicator_of_mem hω] using (hY.cadlag ω).isRightContinuous
    · simpa only [indicator_of_notMem hω] using IsCadlag.const.isRightContinuous
  · by_cases hω : ω ∈ G
    · rw [indicator_of_mem hω]
      exact hω.2.2.1
    · exact indicator_of_notMem hω _
  · by_cases hω : ω ∈ G
    · simp only [indicator_of_mem hω]
      rw [← ENNReal.ofReal_le_ofReal_iff (hω.2.1 t), ← hω.1, ← hω.1,
        hB.pathMeasure_eq_restrict hst]
      exact setLIntegral_le_lintegral _ _
    · simp only [indicator_of_notMem hω, le_refl]
  · have h1 : IsStronglyPredictable 𝓕 fun t ω ↦ leftProcess Y (t, ω)
        + f (t, ω) * (B t ω - leftProcess B (t, ω)) :=
      (stronglyMeasurable_leftProcess hY.adapted hY.cadlag).add
        (hf.mul (StronglyMeasurable.sub hp (stronglyMeasurable_leftProcess hB.adapted hB.cadlag)))
    have h2 : (fun t ↦ G.indicator (Y t)) = fun t ↦ G.indicator fun ω ↦ leftProcess Y (t, ω)
        + f (t, ω) * (B t ω - leftProcess B (t, ω)) := by
      funext t ω
      by_cases hω : ω ∈ G
      · simp only [indicator_of_mem hω, leftProcess, ← hω.2.2.2 t]
        ring
      · simp only [indicator_of_notMem hω]
    rw [h2]
    exact h1.indicator_of_bot (hGm 0)
  · filter_upwards [hG] with ω hω T
    rw [indicator_of_mem hω]
    exact hω.1 T

/-- **The compensator of an integral with a nonnegative integrand**, bounded or not: if `B` is the
compensator of the increasing process `A`, then `∫ f dB` is the compensator of `∫ f dA`. Here `C`
and `D` are increasing versions of the two integrals, `D` predictable, and the filtration satisfies
the usual conditions. -/
theorem IsCompensator.lintegral [𝓕.IsRightContinuous] (h : IsCompensator 𝓕 P A B)
    (hA : IsCadlagIncreasing 𝓕 A) (hB : IsCadlagIncreasing 𝓕 B) (hC : IsCadlagIncreasing 𝓕 C)
    (hD : IsCadlagIncreasing 𝓕 D) (hf : Measurable[𝓕.predictable] f)
    (hp : IsStronglyPredictable 𝓕 D)
    (hCA : ∀ᵐ ω ∂P, ∀ T, ∫⁻ s, f (s, ω) ∂hA.pathMeasure T ω = ENNReal.ofReal (C T ω))
    (hDB : ∀ᵐ ω ∂P, ∀ T, ∫⁻ s, f (s, ω) ∂hB.pathMeasure T ω = ENNReal.ofReal (D T ω)) :
    IsCompensator 𝓕 P C D := by
  have hf' : Measurable f := hf.mono 𝓕.predictable_le_prod le_rfl
  refine (isCompensator_iff_doleans_eq hC hD hp).2 fun T ↦ @Measure.ext _ 𝓕.predictable _ _
    fun S hS ↦ ?_
  have h1 : Measurable[𝓕.predictable] (S.indicator (1 : ℝ≥0 × Ω → ℝ≥0∞)) :=
    measurable_const.indicator hS
  have h1' := h1.mono 𝓕.predictable_le_prod le_rfl
  rw [← lintegral_indicator_one hS, ← lintegral_indicator_one hS, hC.lintegral_doleans T h1,
    hD.lintegral_doleans T h1, hA.lintegral_pathMeasure_mul hC hf' hCA h1',
    hB.lintegral_pathMeasure_mul hD hf' hDB h1']
  exact h.lintegral_lintegral_eq hA hB (hf.mul h1) T

/-- `IsCadlagIncreasing.exists_isCadlagIncreasing_lintegral` for the square of an integrand. -/
private theorem IsCadlagIncreasing.exists_isCadlagIncreasing_lintegral_sq
    (hB : IsCadlagIncreasing 𝓕 B) (hK : StronglyMeasurable[𝓕.predictable] K)
    (h : ∀ᵐ ω ∂P, ∀ T, ∫⁻ s, ‖K (s, ω)‖ₑ ^ 2 ∂hB.pathMeasure T ω ≠ ∞) :
    ∃ C, IsCadlagIncreasing 𝓕 C ∧ (IsStronglyPredictable 𝓕 B → IsStronglyPredictable 𝓕 C) ∧
      ∀ᵐ ω ∂P, ∀ T, ∫⁻ s, ‖K (s, ω)‖ₑ ^ 2 ∂hB.pathMeasure T ω = ENNReal.ofReal (C T ω) := by
  have e (x : ℝ) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (x ^ 2) := by
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  simp only [e] at h ⊢
  exact hB.exists_isCadlagIncreasing_lintegral (hK.pow 2) (fun z ↦ sq_nonneg _) h

omit [IsFiniteMeasure P] [𝓕.IsComplete P] in
/-- If `C_T = ∫_(0,T] K² dB` is at most `c` up to `τ`, the integral of `K²` up to `τ` is at most
`c`. -/
private theorem lintegral_cutIoc_sq_le (hB : IsCadlagIncreasing 𝓕 B) {τ : Ω → WithTop ℝ≥0} {ω : Ω}
    (h : ∀ T, ∫⁻ s, ‖K (s, ω)‖ₑ ^ 2 ∂hB.pathMeasure T ω = ENNReal.ofReal (C T ω)) {c : ℝ}
    (hc : ∀ t : ℝ≥0, 0 < t → (t : WithTop ℝ≥0) ≤ τ ω → |C t ω| ≤ c) (T : ℝ≥0) :
    ∫⁻ s, ‖cutIoc τ K (s, ω)‖ₑ ^ 2 ∂hB.pathMeasure T ω ≤ ENNReal.ofReal c := by
  have h1 := coe_untopA_min T (τ ω)
  set t := (min (T : WithTop ℝ≥0) (τ ω)).untopA
  have htT : t ≤ T := WithTop.coe_le_coe.1 (h1.trans_le (min_le_left _ _))
  calc ∫⁻ s, ‖cutIoc τ K (s, ω)‖ₑ ^ 2 ∂hB.pathMeasure T ω
      ≤ ∫⁻ s, (Iic t).indicator (fun s ↦ ‖K (s, ω)‖ₑ ^ 2) s ∂hB.pathMeasure T ω := by
        refine lintegral_mono_ae ?_
        filter_upwards [hB.ae_mem_Ioc_pathMeasure T ω] with s hs
        by_cases hsτ : (s : WithTop ℝ≥0) ≤ τ ω
        · have h2 : s ≤ t :=
            WithTop.coe_le_coe.1 ((le_min (WithTop.coe_le_coe.2 hs.2) hsτ).trans_eq h1.symm)
          rw [cutIoc_of_le hs.1 hsτ, indicator_of_mem (s := Iic t) h2]
        · simp [cutIoc_of_lt (not_le.1 hsτ)]
    _ = ENNReal.ofReal (C t ω) := by
        rw [lintegral_indicator measurableSet_Iic, ← hB.pathMeasure_eq_restrict htT, h]
    _ ≤ ENNReal.ofReal c := by
        rcases (zero_le (a := t)).eq_or_lt with h2 | h2
        · have h3 : hB.pathMeasure 0 ω = 0 := by
            rw [← Measure.measure_univ_eq_zero, hB.pathMeasure_univ, hB.zero, ENNReal.ofReal_zero]
          rw [← h2, ← h, h3, lintegral_zero_measure]
          exact zero_le
        · exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans
            (hc t h2 (h1.trans_le (min_le_right _ _))))

end Version

/-! ### Integrands with a finite second moment -/

section SecondMoment

variable [IsFiniteMeasure P] [𝓕.IsComplete P]

/-- **A sigma-martingale whose bracket `[Y, Y]` is locally dominated is a local martingale**: its
jumps are bounded by the root of `[Y, Y]`. -/
theorem IsSigmaMartingale.isLocalMartingale_of_isLocallyDominated (hY : IsSigmaMartingale 𝓕 P Y)
    (hJ : IsIntegralOperator 𝓕 P Y J) (hA : IsCadlagIncreasing 𝓕 A)
    (h : ∀ᵐ ω ∂P, ∀ t, covariation J J Y Y t ω = A t ω) (hd : IsLocallyDominated 𝓕 P A) :
    IsLocalMartingale Y 𝓕 P := by
  have ha := hY.isIntegrator.adapted
  have hc := hY.isIntegrator.cadlag
  obtain ⟨τ, hτ, hB⟩ := isLocallyDominated_iff.1 hd
  refine hY.isLocalMartingale_iff.2 ⟨τ, hτ, fun n T ↦ ?_⟩
  obtain ⟨B, hBi, hB⟩ := hB n T
  refine ⟨fun ω ↦ -(1 + |B ω|), ((integrable_const 1).add hBi.abs).neg, ?_⟩
  filter_upwards [h, jump_covariation_ae_eq hJ hJ ha hc ha hc] with ω h1 h2 t ht htτ
  rcases (zero_le (a := t)).eq_or_lt with rfl | h0
  · rw [leftLim_eq_of_eq_bot _ (by simp), sub_self]
    exact neg_nonpos.2 (by positivity)
  · have h3 := h2 t
    rw [funext h1, h1] at h3
    have h4 := (hA.nonneg 0 ω).trans ((hA.mono ω).le_leftLim h0)
    have h5 := (hB ω ((WithTop.coe_lt_coe.2 h0).trans_le htτ) t ht htτ).trans (le_abs_self _)
    rw [abs_of_nonneg (hA.nonneg t ω)] at h5
    nlinarith [sq_nonneg (Y t ω - leftLim (Y · ω) t + 1)]

/-- **A sigma-martingale from `0` whose bracket `[Y, Y]` has a finite mean at every time is a
martingale with values in `L²`.** -/
theorem IsSigmaMartingale.martingale_of_lintegral_covariation_ne_top (hY : IsSigmaMartingale 𝓕 P Y)
    (h0 : ∀ᵐ ω ∂P, Y 0 ω = 0) (hJ : IsIntegralOperator 𝓕 P Y J) (hA : IsCadlagIncreasing 𝓕 A)
    (h : ∀ᵐ ω ∂P, ∀ t, covariation J J Y Y t ω = A t ω)
    (hT : ∀ T, ∫⁻ ω, ENNReal.ofReal (A T ω) ∂P ≠ ∞) :
    Martingale Y 𝓕 P ∧ ∀ T, MemLp (Y T) 2 P := by
  have ha := hY.isIntegrator.adapted
  have hc := hY.isIntegrator.cadlag
  have hd : IsLocallyDominated 𝓕 P A := isLocallyDominated_iff.2
    ⟨_, isLocalizingSequence_const_top 𝓕 P, fun _ T ↦ ⟨A T, (lintegral_ofReal_ne_top_iff_integrable
      ((hA.adapted T).mono (𝓕.le T)).aestronglyMeasurable (.of_forall fun ω ↦ hA.nonneg T ω)).1
        (hT T), fun ω _ t ht _ ↦ (abs_of_nonneg (hA.nonneg t ω)).trans_le (hA.mono ω ht)⟩⟩
  have hm := hY.isLocalMartingale_of_isLocallyDominated hJ hA h hd
  exact martingale_of_lintegral_ne_top hm h0 hA (isLocalMartingale_sq_sub hm ha hc h0 hJ hA h)
    ha hc hT

variable (hM : IsSigmaMartingale 𝓕 P M) (hI : IsIntegralOperator 𝓕 P M I)
  (hA : IsCadlagIncreasing 𝓕 A) (hMA : ∀ᵐ ω ∂P, ∀ t, covariation I I M M t ω = A t ω)

include hM hI hMA in
/-- **An integral whose integrand has a finite second moment for `[M, M]` is a martingale with
values in `L²`.** Here `M` is a sigma-martingale, `A` an increasing version of `[M, M]`, and
`E ∫_(0,T] K² dA < ∞` for all `T`. -/
theorem IsVectorIntegral.martingale_of_lintegral_ne_top
    (hY : IsVectorIntegral 𝓕 P (fun _ : Unit ↦ M) (fun _ ↦ K) Y)
    (hT : ∀ T, ∫⁻ ω, ∫⁻ s, ‖K (s, ω)‖ₑ ^ 2 ∂hA.pathMeasure T ω ∂P ≠ ∞) :
    Martingale Y 𝓕 P ∧ ∀ T, MemLp (Y T) 2 P := by
  have hJ := hY.isIntegrator.isIntegralOperator_stochInt
  obtain ⟨C, hC, h⟩ := exists_isCadlagIncreasing_covariation_self hJ hY.adapted hY.cadlag
  refine (hY.isSigmaMartingale fun _ ↦ hM).martingale_of_lintegral_covariation_ne_top hY.zero_ae_eq
    hJ hC h fun T ↦ (lintegral_congr_ae ?_).trans_ne (hT T)
  filter_upwards [hY.lintegral_sq_ae_eq hA hI hMA hJ, h] with ω h1 h2
  rw [h1, h2]

include hI hMA in
/-- **The isometry**, for an integral which is a martingale: `E Y_T² = E ∫_(0,T] K² d[M, M]`, both
sides finite or not. -/
theorem IsVectorIntegral.lintegral_sq_eq_of_martingale
    (hY : IsVectorIntegral 𝓕 P (fun _ : Unit ↦ M) (fun _ ↦ K) Y) (hm : Martingale Y 𝓕 P)
    (T : ℝ≥0) :
    ∫⁻ ω, ‖Y T ω‖ₑ ^ 2 ∂P = ∫⁻ ω, ∫⁻ s, ‖K (s, ω)‖ₑ ^ 2 ∂hA.pathMeasure T ω ∂P := by
  have hJ := hY.isIntegrator.isIntegralOperator_stochInt
  obtain ⟨C, hC, h⟩ := exists_isCadlagIncreasing_covariation_self hJ hY.adapted hY.cadlag
  have hYl : IsLocalMartingale Y 𝓕 P := Locally.of_prop ⟨hm, hY.cadlag⟩
  rw [MathFinLib.lintegral_sq_eq_of_martingale hYl hY.zero_ae_eq hC
    (isLocalMartingale_sq_sub hYl hY.adapted hY.cadlag hY.zero_ae_eq hJ hC h) hm
      (fun ω ↦ (hY.cadlag ω).isRightContinuous)]
  refine lintegral_congr_ae ?_
  filter_upwards [hY.lintegral_sq_ae_eq hA hI hMA hJ, h] with ω h1 h2
  rw [h1, h2]

include hM hI hMA in
/-- **A predictable integrand with a finite second moment for `[M, M]` is integrable** with respect
to the sigma-martingale `M`. -/
theorem IsSigmaMartingale.isVectorIntegrable_of_lintegral_ne_top
    (hK : StronglyMeasurable[𝓕.predictable] K)
    (hT : ∀ T, ∫⁻ ω, ∫⁻ s, ‖K (s, ω)‖ₑ ^ 2 ∂hA.pathMeasure T ω ∂P ≠ ∞) :
    IsVectorIntegrable 𝓕 P (fun _ : Unit ↦ M) fun _ ↦ K := by
  refine (isVectorIntegrable_iff_tail (fun _ ↦ hM.isIntegrator) fun _ ↦ hK).2 fun T ε hε ↦ ?_
  rcases eq_or_ne ε ∞ with rfl | hε'
  · exact ⟨0, fun _ _ _ _ _ ↦ le_top⟩
  have hKm : Measurable[𝓕.predictable] fun z ↦ ‖K z‖ₑ ^ 2 := hK.eNorm.pow_const 2
  -- the second moment of the large values of `K` tends to `0`
  have h1 : Tendsto (fun n : ℕ ↦ ∫⁻ z, {z | (n : ℝ) < |K z|}.indicator (fun z ↦ ‖K z‖ₑ ^ 2) z
      ∂hA.doleans T P) atTop (𝓝 0) := by
    have hs (n : ℕ) : MeasurableSet[𝓕.predictable] {z | (n : ℝ) < |K z|} :=
      (continuous_abs.measurable.comp hK.measurable) measurableSet_Ioi
    rw [← lintegral_zero (μ := hA.doleans T P)]
    refine @tendsto_lintegral_of_dominated_convergence _ 𝓕.predictable _ _ _ (fun z ↦ ‖K z‖ₑ ^ 2)
      (fun n ↦ hKm.indicator (hs n))
      (fun n ↦ .of_forall fun z ↦ indicator_le_self _ _ z)
      ((hA.lintegral_doleans T hKm).trans_ne (hT T)) (.of_forall fun z ↦ ?_)
    obtain ⟨m, hm⟩ := exists_nat_ge |K z|
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop m).mono fun n hn ↦ ?_)
    exact (indicator_of_notMem (not_lt.2 (hm.trans (by exact_mod_cast hn))) _).symm
  have h2 : (0 : ℝ≥0∞) < ε ^ 3 / 4 := by
    refine ENNReal.div_pos (pow_ne_zero _ hε.ne') (by simp)
  obtain ⟨N, hN⟩ := (h1.eventually (Iio_mem_nhds h2)).exists
  refine ⟨N, fun θ hθ hθ1 hθ0 hθb ↦ ?_⟩
  obtain ⟨c, hc⟩ := hθb
  have hθK : StronglyMeasurable[𝓕.predictable] (θ * K) := hθ.mul hK
  set Z := sumInt 𝓕 P (fun _ : Unit ↦ M) fun _ ↦ θ * K
  have hZ : IsVectorIntegral 𝓕 P (fun _ : Unit ↦ M) (fun _ ↦ θ * K) Z :=
    isVectorIntegral_sumInt (fun _ ↦ hM.isIntegrator) (fun _ ↦ hθK)
      fun _ ↦ isLocallyBounded_of_bounded (c := c) fun z ↦ hc () z
  have h3 (z : ℝ≥0 × Ω) :
      ‖(θ * K) z‖ₑ ^ 2 ≤ {z | (N : ℝ) < |K z|}.indicator (fun z ↦ ‖K z‖ₑ ^ 2) z := by
    by_cases hz : (N : ℝ) < |K z|
    · rw [indicator_of_mem (s := {z | (N : ℝ) < |K z|}) hz, Pi.mul_apply, eNorm_mul]
      gcongr
      refine mul_le_of_le_one_left' ?_
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_one.2 (hθ1 z)
    · rw [Pi.mul_apply, hθ0 z fun _ ↦ not_lt.1 hz]
      simp
  have h4 (T : ℝ≥0) : ∫⁻ ω, ∫⁻ s, ‖(θ * K) (s, ω)‖ₑ ^ 2 ∂hA.pathMeasure T ω ∂P ≠ ∞ :=
    ne_top_of_le_ne_top (hT T) (lintegral_mono fun ω ↦ lintegral_mono fun s ↦
      (h3 _).trans (indicator_le_self _ _ _))
  have h5 := (hZ.martingale_of_lintegral_ne_top hM hI hA hMA h4).1
  have h6 : ∫⁻ ω, supUpTo T Z ω ^ 2 ∂P ≤ ε ^ 3 := by
    refine (lintegral_supUpTo_sq_le_of_martingale h5
      (fun ω ↦ (hZ.cadlag ω).isRightContinuous) T).trans ?_
    rw [hZ.lintegral_sq_eq_of_martingale hI hA hMA h5,
      ← hA.lintegral_doleans T (hθK.eNorm.pow_const 2)]
    calc 4 * ∫⁻ z, ‖(θ * K) z‖ₑ ^ 2 ∂hA.doleans T P ≤ 4 * (ε ^ 3 / 4) := by
          gcongr
          exact (lintegral_mono h3).trans hN.le
      _ = ε ^ 3 := ENNReal.mul_div_cancel (by simp) (by simp)
  have h7 := meas_ge_le_lintegral_div (μ := P) (f := fun ω ↦ supUpTo T Z ω ^ 2) (ε := ε ^ 2)
    (((measurable_supUpTo hZ.adapted (fun ω ↦ (hZ.cadlag ω).isRightContinuous) T).mono (𝓕.le T)
      le_rfl).pow_const 2).aemeasurable (pow_ne_zero _ hε.ne') (by finiteness)
  calc P {ω | ε ≤ supUpTo T Z ω} ≤ P {ω | ε ^ 2 ≤ supUpTo T Z ω ^ 2} :=
        measure_mono fun ω h ↦ pow_le_pow_left₀ zero_le h 2
    _ ≤ ε ^ 3 / ε ^ 2 := h7.trans (ENNReal.div_le_div_right h6 _)
    _ = ε := by
        rw [pow_succ ε 2, ENNReal.mul_div_right_comm, ENNReal.div_self (pow_ne_zero _ hε.ne')
          (by finiteness), one_mul]

end SecondMoment

/-! ### Integrals and the predictable bracket -/

section Bracket

variable [IsFiniteMeasure P] [𝓕.IsComplete P]

omit [𝓕.IsComplete P] in
/-- The predictable bracket of two local martingales is the compensator of every adapted càdlàg
version `A` of `[M, N]`. -/
theorem isPredictableBracket_iff_of_covariation_ae_eq (hM : IsLocalMartingale M 𝓕 P)
    (hMa : StronglyAdapted 𝓕 M) (hMc : ∀ ω, IsCadlag (M · ω)) (hN : IsLocalMartingale N 𝓕 P)
    (hNa : StronglyAdapted 𝓕 N) (hNc : ∀ ω, IsCadlag (N · ω)) (hI : IsIntegralOperator 𝓕 P M I)
    (hJ : IsIntegralOperator 𝓕 P N J) (hAa : StronglyAdapted 𝓕 A) (hAc : ∀ ω, IsCadlag (A · ω))
    (h : ∀ᵐ ω ∂P, ∀ t, covariation I J M N t ω = A t ω) :
    IsPredictableBracket 𝓕 P M N B ↔ IsCompensator 𝓕 P A B := by
  have ha := stronglyAdapted_covariation hI hJ hMa hMc hNa hNc
  have hc := isCadlag_covariation hI hJ hMa hMc hNa hNc
  rw [isPredictableBracket_iff_covariation hM hMa hMc hN hNa hNc hI hJ]
  refine ⟨fun hB ↦ hB.of_isLocalMartingale_sub (isLocalMartingale_of_ae_eq_zero
    (fun t ↦ (hAa t).sub (ha t)) (fun ω ↦ (hAc ω).sub (hc ω)) (h.mono fun ω h t ↦ ?_)),
    fun hB ↦ hB.of_isLocalMartingale_sub (isLocalMartingale_of_ae_eq_zero
      (fun t ↦ (ha t).sub (hAa t)) (fun ω ↦ (hc ω).sub (hAc ω)) (h.mono fun ω h t ↦ ?_))⟩
  · rw [Pi.sub_apply, Pi.sub_apply, h, sub_self]
  · rw [Pi.sub_apply, Pi.sub_apply, h, sub_self]

variable [𝓕.IsRightContinuous] (hB : IsPredictableBracket 𝓕 P M M B)
  (hBi : IsCadlagIncreasing 𝓕 B) (hM : IsLocalMartingale M 𝓕 P) (hMa : StronglyAdapted 𝓕 M)
  (hMc : ∀ ω, IsCadlag (M · ω))

omit [𝓕.IsRightContinuous] in
include hB hM hMa hMc in
/-- `[M, M]` has an increasing version whose compensator is `⟨M⟩`. -/
private theorem IsPredictableBracket.exists_isCompensator : ∃ A, IsCadlagIncreasing 𝓕 A ∧
    (∀ᵐ ω ∂P, ∀ t, covariation (stochInt 𝓕 P M) (stochInt 𝓕 P M) M M t ω = A t ω) ∧
      IsCompensator 𝓕 P A B := by
  have hI := (isIntegrator_of_isLocalMartingale hM hMa hMc).isIntegralOperator_stochInt
  obtain ⟨A, hA, h⟩ := exists_isCadlagIncreasing_covariation_self hI hMa hMc
  exact ⟨A, hA, h, (isPredictableBracket_iff_of_covariation_ae_eq hM hMa hMc hM hMa hMc hI hI
    hA.adapted hA.cadlag h).1 hB⟩

include hB hM hMa hMc in
/-- **An integral whose integrand has a finite second moment for `⟨M⟩` is a martingale with values
in `L²`.** Here `E ∫_(0,T] K² d⟨M⟩ < ∞` for all `T`. -/
theorem IsPredictableBracket.martingale_of_lintegral_ne_top
    (hY : IsVectorIntegral 𝓕 P (fun _ : Unit ↦ M) (fun _ ↦ K) Y)
    (hT : ∀ T, ∫⁻ ω, ∫⁻ s, ‖K (s, ω)‖ₑ ^ 2 ∂hBi.pathMeasure T ω ∂P ≠ ∞) :
    Martingale Y 𝓕 P ∧ ∀ T, MemLp (Y T) 2 P := by
  obtain ⟨A, hA, h, hAB⟩ := hB.exists_isCompensator hM hMa hMc
  exact hY.martingale_of_lintegral_ne_top (isSigmaMartingale_of_isLocalMartingale hM hMa hMc)
    (isIntegrator_of_isLocalMartingale hM hMa hMc).isIntegralOperator_stochInt hA h fun T ↦
      (hAB.lintegral_lintegral_eq hA hBi ((hY.predictable ()).eNorm.pow_const 2) T).trans_ne (hT T)

include hB hM hMa hMc in
/-- **The isometry of the stochastic integral.** Let `M` be a local martingale with the bracket
`B = ⟨M⟩`, `K` predictable and integrable, bounded or not, and let `Y = ∫ K dM` be a martingale.
Then `E Y_T² = E ∫_(0,T] K² d⟨M⟩`, both sides finite or not. If `Y` is only a local martingale, the
left side may be smaller. -/
theorem IsPredictableBracket.lintegral_sq_eq
    (hY : IsVectorIntegral 𝓕 P (fun _ : Unit ↦ M) (fun _ ↦ K) Y) (hm : Martingale Y 𝓕 P)
    (T : ℝ≥0) :
    ∫⁻ ω, ‖Y T ω‖ₑ ^ 2 ∂P = ∫⁻ ω, ∫⁻ s, ‖K (s, ω)‖ₑ ^ 2 ∂hBi.pathMeasure T ω ∂P := by
  obtain ⟨A, hA, h, hAB⟩ := hB.exists_isCompensator hM hMa hMc
  rw [hY.lintegral_sq_eq_of_martingale
    (isIntegrator_of_isLocalMartingale hM hMa hMc).isIntegralOperator_stochInt hA h hm]
  exact hAB.lintegral_lintegral_eq hA hBi ((hY.predictable ()).eNorm.pow_const 2) T

include hB hM hMa hMc in
/-- **A predictable `K` with `∫_(0,T] K² d⟨M⟩ < ∞` for all `T`, almost surely, is integrable** with
respect to the local martingale `M`. -/
theorem IsPredictableBracket.isVectorIntegrable (hK : StronglyMeasurable[𝓕.predictable] K)
    (h : ∀ᵐ ω ∂P, ∀ T, ∫⁻ s, ‖K (s, ω)‖ₑ ^ 2 ∂hBi.pathMeasure T ω ≠ ∞) :
    IsVectorIntegrable 𝓕 P (fun _ : Unit ↦ M) fun _ ↦ K := by
  obtain ⟨A, hA, hMA, hAB⟩ := hB.exists_isCompensator hM hMa hMc
  obtain ⟨C, hC, hCp, hCe⟩ := hBi.exists_isCadlagIncreasing_lintegral_sq hK h
  obtain ⟨ρ, c, hρ, hc⟩ := isLocallyBounded_of_isStronglyPredictable (P := P)
    (hCp hB.predictable) hC.cadlag
  refine (isVectorIntegrable_iff_cutIoc (fun _ ↦ hK) hρ.toIsPreLocalizingSequence).2 fun k ↦ ?_
  have hKc := stronglyMeasurable_cutIoc (hρ.isStoppingTime k) hK
  refine (isSigmaMartingale_of_isLocalMartingale hM hMa hMc).isVectorIntegrable_of_lintegral_ne_top
    (isIntegrator_of_isLocalMartingale hM hMa hMc).isIntegralOperator_stochInt hA hMA hKc fun T ↦ ?_
  rw [hAB.lintegral_lintegral_eq hA hBi (hKc.eNorm.pow_const 2) T]
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (c k) * P univ) (by finiteness) ?_
  rw [← lintegral_const]
  exact lintegral_mono_ae (hCe.mono fun ω h ↦ lintegral_cutIoc_sq_le hBi h
    (fun t ht hτ ↦ hc k ω t ht hτ) T)

include hB hM hMa hMc in
/-- **The bracket of an integral with itself.** Let `Y = ∫ K dM` and let `C = ∫ K² d⟨M⟩` be finite.
Then `Y` is a local martingale and `⟨Y⟩ = C`. Here `C` is an increasing predictable version of the
path integral. -/
theorem IsPredictableBracket.isPredictableBracket_integral_self
    (hY : IsVectorIntegral 𝓕 P (fun _ : Unit ↦ M) (fun _ ↦ K) Y) (hC : IsCadlagIncreasing 𝓕 C)
    (hCp : IsStronglyPredictable 𝓕 C)
    (h : ∀ᵐ ω ∂P, ∀ T, ∫⁻ s, ‖K (s, ω)‖ₑ ^ 2 ∂hBi.pathMeasure T ω = ENNReal.ofReal (C T ω)) :
    IsLocalMartingale Y 𝓕 P ∧ IsPredictableBracket 𝓕 P Y Y C := by
  obtain ⟨A, hA, hMA, hAB⟩ := hB.exists_isCompensator hM hMa hMc
  have hI := (isIntegrator_of_isLocalMartingale hM hMa hMc).isIntegralOperator_stochInt
  have hJ := hY.isIntegrator.isIntegralOperator_stochInt
  obtain ⟨D, hD, hDe⟩ := exists_isCadlagIncreasing_covariation_self hJ hY.adapted hY.cadlag
  have hDC : IsCompensator 𝓕 P D C := hAB.lintegral hA hBi hD hC
    ((hY.predictable ()).eNorm.pow_const 2) hCp (by
      filter_upwards [hY.lintegral_sq_ae_eq hA hI hMA hJ, hDe] with ω h1 h2 T
      rw [h1, h2]) h
  have hYl := (hY.isSigmaMartingale fun _ ↦ isSigmaMartingale_of_isLocalMartingale hM hMa
    hMc).isLocalMartingale_of_isLocallyDominated hJ hD hDe
      (hD.isCadlagFiniteVariation.exists_isCompensator_iff.1 ⟨C, hDC⟩)
  exact ⟨hYl, (isPredictableBracket_iff_of_covariation_ae_eq hYl hY.adapted hY.cadlag hYl
    hY.adapted hY.cadlag hJ hJ hD.adapted hD.cadlag hDe).2 hDC⟩

include hB hM hMa hMc in
/-- **If `Y = ∫ K dM` is a local martingale with a bracket, then `⟨Y⟩ = ∫ K² d⟨M⟩`**, and the path
integral is finite, almost surely. -/
theorem IsPredictableBracket.ae_lintegral_sq_eq
    (hY : IsVectorIntegral 𝓕 P (fun _ : Unit ↦ M) (fun _ ↦ K) Y) (hYl : IsLocalMartingale Y 𝓕 P)
    (hD : IsPredictableBracket 𝓕 P Y Y D) :
    ∀ᵐ ω ∂P, ∀ T, ∫⁻ s, ‖K (s, ω)‖ₑ ^ 2 ∂hBi.pathMeasure T ω = ENNReal.ofReal (D T ω) := by
  obtain ⟨A, hA, hMA, hAB⟩ := hB.exists_isCompensator hM hMa hMc
  have hI := (isIntegrator_of_isLocalMartingale hM hMa hMc).isIntegralOperator_stochInt
  have hJ := hY.isIntegrator.isIntegralOperator_stochInt
  obtain ⟨E, hE, hEb⟩ := exists_isCadlagIncreasing_isPredictableBracket
    ((exists_isPredictableBracket_self_iff hYl hY.adapted hY.cadlag).1 ⟨D, hD⟩) hY.adapted hY.cadlag
  obtain ⟨G, hG, hGe⟩ := exists_isCadlagIncreasing_covariation_self hJ hY.adapted hY.cadlag
  have hGE := (isPredictableBracket_iff_of_covariation_ae_eq hYl hY.adapted hY.cadlag hYl
    hY.adapted hY.cadlag hJ hJ hG.adapted hG.cadlag hGe).1 hEb
  have hK := hY.predictable ()
  have hKm : Measurable[𝓕.predictable] fun z ↦ ‖K z‖ₑ ^ 2 := hK.eNorm.pow_const 2
  have hAG : ∀ᵐ ω ∂P, ∀ T, ∫⁻ s, ‖K (s, ω)‖ₑ ^ 2 ∂hA.pathMeasure T ω
      = ENNReal.ofReal (G T ω) := by
    filter_upwards [hY.lintegral_sq_ae_eq hA hI hMA hJ, hGe] with ω h1 h2 T
    rw [h1, h2]
  -- the integral of `K²` up to a time to which `⟨Y⟩` is bounded has a finite mean
  obtain ⟨ρ, c, hρ, hc⟩ := isLocallyBounded_of_isStronglyPredictable (P := P) hEb.predictable
    hE.cadlag
  have h1 (n : ℕ) (T : ℝ≥0) : ∫⁻ ω, ∫⁻ s, ‖cutIoc (ρ n) K (s, ω)‖ₑ ^ 2 ∂hBi.pathMeasure T ω ∂P
      ≤ ENNReal.ofReal (c n) * P univ := by
    have h2 : StronglyMeasurable[𝓕.predictable] (cutIoc (ρ n) (1 : ℝ≥0 × Ω → ℝ)) :=
      stronglyMeasurable_cutIoc (hρ.isStoppingTime n) stronglyMeasurable_one
    have h2' : Measurable[𝓕.predictable] fun z ↦ ‖cutIoc (ρ n) (1 : ℝ≥0 × Ω → ℝ) z‖ₑ ^ 2 :=
      h2.eNorm.pow_const 2
    have h3 (ω : Ω) : ∫⁻ s, ‖cutIoc (ρ n) K (s, ω)‖ₑ ^ 2 ∂hBi.pathMeasure T ω
        = ∫⁻ s, ‖K (s, ω)‖ₑ ^ 2 * ‖cutIoc (ρ n) (1 : ℝ≥0 × Ω → ℝ) (s, ω)‖ₑ ^ 2
          ∂hBi.pathMeasure T ω := by
      refine lintegral_congr_ae ?_
      filter_upwards [hBi.ae_mem_Ioc_pathMeasure T ω] with s hs
      rcases le_or_gt (s : WithTop ℝ≥0) (ρ n ω) with h | h
      · simp [cutIoc_of_le hs.1 h]
      · simp [cutIoc_of_lt h]
    simp only [h3]
    refine (hAB.lintegral_lintegral_eq hA hBi (hKm.mul h2') T).symm.trans_le ?_
    refine (hA.lintegral_pathMeasure_mul hG (hKm.mono 𝓕.predictable_le_prod le_rfl) hAG
      (h2'.mono 𝓕.predictable_le_prod le_rfl) T).symm.trans_le ?_
    rw [hGE.lintegral_lintegral_eq hG hE h2' T, ← lintegral_const]
    refine lintegral_mono fun ω ↦ lintegral_cutIoc_sq_le hE (C := E) (fun T ↦ ?_)
      (fun t ht hτ ↦ hc n ω t ht hτ) T
    simp [hE.pathMeasure_univ]
  have h2 : ∀ᵐ ω ∂P, ∀ n N : ℕ,
      ∫⁻ s, ‖cutIoc (ρ n) K (s, ω)‖ₑ ^ 2 ∂hBi.pathMeasure N ω < ∞ :=
    ae_all_iff.2 fun n ↦ ae_all_iff.2 fun N ↦ ae_lt_top (hBi.measurable_lintegral_pathMeasure N
      (((stronglyMeasurable_cutIoc (hρ.isStoppingTime n) hK).eNorm.pow_const 2).mono
        𝓕.predictable_le_prod le_rfl)) (ne_top_of_le_ne_top (by finiteness) (h1 n N))
  have h3 : ∀ᵐ ω ∂P, ∀ T, ∫⁻ s, ‖K (s, ω)‖ₑ ^ 2 ∂hBi.pathMeasure T ω ≠ ∞ := by
    filter_upwards [h2, hρ.tendsto_top] with ω h2 h3 T
    obtain ⟨n, hn⟩ := (h3.eventually (Ioi_mem_nhds (WithTop.coe_lt_top T))).exists
    obtain ⟨N, hN⟩ := exists_nat_ge T
    refine ne_top_of_le_ne_top (h2 n N).ne ?_
    rw [hBi.pathMeasure_eq_restrict hN]
    refine le_trans (lintegral_mono_ae ?_) (setLIntegral_le_lintegral (Iic T) _)
    rw [← hBi.pathMeasure_eq_restrict hN]
    filter_upwards [hBi.ae_mem_Ioc_pathMeasure T ω] with s hs
    rw [cutIoc_of_le hs.1 ((WithTop.coe_le_coe.2 hs.2).trans hn.le)]
  obtain ⟨C, hC, hCp, hCe⟩ := hBi.exists_isCadlagIncreasing_lintegral_sq hK h3
  filter_upwards [hCe, (hB.isPredictableBracket_integral_self hBi hM hMa hMc hY hC
    (hCp hB.predictable) hCe).2.ae_eq hD] with ω h4 h5 T
  rw [h4, h5]

include hB hM hMa hMc in
/-- **When is an integral locally square integrable?** Let `M` be a local martingale with the
bracket `⟨M⟩` and `K` predictable. Then `K` is integrable with a locally square-integrable
`∫ K dM` if and only if `∫_(0,T] K² d⟨M⟩ < ∞` for all `T`, almost surely. -/
theorem IsPredictableBracket.exists_isVectorIntegral_isLocallySquareIntegrable_iff
    (hK : StronglyMeasurable[𝓕.predictable] K) :
    (∃ Y, IsVectorIntegral 𝓕 P (fun _ : Unit ↦ M) (fun _ ↦ K) Y ∧ IsLocallySquareIntegrable Y 𝓕 P)
      ↔ ∀ᵐ ω ∂P, ∀ T, ∫⁻ s, ‖K (s, ω)‖ₑ ^ 2 ∂hBi.pathMeasure T ω ≠ ∞ := by
  constructor
  · rintro ⟨Y, hY, hYl⟩
    obtain ⟨D, -, hD⟩ := exists_isCadlagIncreasing_isPredictableBracket hYl hY.adapted hY.cadlag
    filter_upwards [hB.ae_lintegral_sq_eq hBi hM hMa hMc hY
      (hYl.mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩) hD] with ω h T
    rw [h]
    exact ENNReal.ofReal_ne_top
  · intro h
    obtain ⟨Y, hY⟩ := hB.isVectorIntegrable hBi hM hMa hMc hK h
    obtain ⟨C, hC, hCp, hCe⟩ := hBi.exists_isCadlagIncreasing_lintegral_sq hK h
    obtain ⟨h1, h2⟩ := hB.isPredictableBracket_integral_self hBi hM hMa hMc hY hC
      (hCp hB.predictable) hCe
    exact ⟨Y, hY, (exists_isPredictableBracket_self_iff h1 hY.adapted hY.cadlag).1 ⟨C, h2⟩⟩

omit [𝓕.IsRightContinuous] in
/-- **The bracket of a locally bounded integral**: `⟨∫ K dM, N⟩ = ∫ K d⟨M, N⟩`, along the paths. -/
theorem IsPredictableBracket.stochInt {C : ℝ≥0 → Ω → ℝ}
    (hC : IsPredictableBracket 𝓕 P M N C) (hM : IsLocalMartingale M 𝓕 P)
    (hMa : StronglyAdapted 𝓕 M) (hMc : ∀ ω, IsCadlag (M · ω)) (hN : IsLocalMartingale N 𝓕 P)
    (hNa : StronglyAdapted 𝓕 N) (hNc : ∀ ω, IsCadlag (N · ω))
    (hK : StronglyMeasurable[𝓕.predictable] K) (hb : IsLocallyBounded 𝓕 P K) :
    IsPredictableBracket 𝓕 P (stochInt 𝓕 P M K) N (hC.finiteVariation.stieltjesOperator K) := by
  have hI := (isIntegrator_of_isLocalMartingale hM hMa hMc).isIntegralOperator_stochInt
  have hJ := (isIntegrator_of_isLocalMartingale hN hNa hNc).isIntegralOperator_stochInt
  obtain ⟨A, hA, h⟩ := exists_isCadlagFiniteVariation_covariation hI hJ hMa hMc hNa hNc
  have hL := hA.isIntegralOperator (P := P)
  have hL' : IsIntegralOperator 𝓕 P (covariation (MathFinLib.stochInt 𝓕 P M)
      (MathFinLib.stochInt 𝓕 P N) M N) hA.stieltjesOperator :=
    hL.iff_of_sub_zero.2 (h.mono fun ω h t ↦ by rw [h, h])
  have hAK := hA.isCadlagFiniteVariation_stieltjesOperator (P := P) hK hb
  refine (isPredictableBracket_iff_of_covariation_ae_eq (hI.isLocalMartingale hM hK hb)
    (hI.adapted K hK hb) (hI.cadlag K hK hb) hN hNa hNc (hI.assoc hK hb) hJ hAK.adapted hAK.cadlag
      (covariation_integral_left_ae_eq hI hJ hL' hMa hMc hNa hNc hK hb)).2 ?_
  exact ((isPredictableBracket_iff_of_covariation_ae_eq hM hMa hMc hN hNa hNc hI hJ hA.adapted
    hA.cadlag h).1 hC).integral hA hK hb

include hB hM hMa hMc in
/-- **Integrands which agree almost everywhere for `d⟨M⟩` have the same integral.** -/
theorem IsPredictableBracket.isVectorIntegral_congr
    (hY : IsVectorIntegral 𝓕 P (fun _ : Unit ↦ M) (fun _ ↦ K) Y)
    (hH : StronglyMeasurable[𝓕.predictable] H)
    (h : ∀ᵐ ω ∂P, ∀ T, ∀ᵐ s ∂hBi.pathMeasure T ω, H (s, ω) = K (s, ω)) :
    IsVectorIntegral 𝓕 P (fun _ : Unit ↦ M) (fun _ ↦ H) Y := by
  have hK := hY.predictable ()
  have h1 : ∀ᵐ ω ∂P, ∀ T, ∫⁻ s, ‖(H - K) (s, ω)‖ₑ ^ 2 ∂hBi.pathMeasure T ω = 0 := by
    filter_upwards [h] with ω h1 T
    refine (lintegral_congr_ae ((h1 T).mono fun s h2 ↦ ?_)).trans lintegral_zero
    simp [h2]
  obtain ⟨Z, hZ⟩ := hB.isVectorIntegrable hBi hM hMa hMc (hH.sub hK)
    (h1.mono fun ω h2 T ↦ (h2 T).trans_ne ENNReal.zero_ne_top)
  have h2 (T : ℝ≥0) : ∫⁻ ω, ∫⁻ s, ‖(H - K) (s, ω)‖ₑ ^ 2 ∂hBi.pathMeasure T ω ∂P = 0 :=
    (lintegral_congr_ae (h1.mono fun ω h3 ↦ h3 T)).trans lintegral_zero
  have hZm := (hB.martingale_of_lintegral_ne_top hBi hM hMa hMc hZ fun T ↦
    (h2 T).trans_ne ENNReal.zero_ne_top).1
  have h3 (T : ℝ≥0) : ∀ᵐ ω ∂P, Z T ω = 0 := by
    have h4 := (hB.lintegral_sq_eq hBi hM hMa hMc hZ hZm T).trans (h2 T)
    rw [lintegral_eq_zero_iff' ((hZm.integrable T).aestronglyMeasurable.eNorm.pow_const 2)] at h4
    filter_upwards [h4] with ω h5
    simpa using h5
  have h4 : ∀ᵐ ω ∂P, ∀ t, Z t ω = 0 :=
    (ae_forall_mem_eq_of_isRightContinuousOn (s := univ) (Y := fun _ _ ↦ 0)
      (.of_forall fun ω ↦ (hZ.cadlag ω).isRightContinuous.isRightContinuousOn)
      (.of_forall fun _ _ _ ↦ continuousWithinAt_const) fun T _ ↦ h3 T).mono
        fun ω h t ↦ h t (mem_univ t)
  have h5 := (hY.add_smul hZ 1).congr_ae (Z := Y) hY.adapted hY.cadlag
    (h4.mono fun ω h6 t ↦ by simp [h6 t])
  rwa [show ((fun _ : Unit ↦ K) + (1 : ℝ) • fun _ : Unit ↦ H - K) = fun _ ↦ H by
    ext i z; simp] at h5

omit [𝓕.IsComplete P] [𝓕.IsRightContinuous] in
/-- The bracket of a finite sum. -/
theorem isPredictableBracket_sum {κ : Type*} (s : Finset κ) {X C : κ → ℝ≥0 → Ω → ℝ}
    (h : ∀ k ∈ s, IsPredictableBracket 𝓕 P (X k) N (C k)) :
    IsPredictableBracket 𝓕 P (∑ k ∈ s, X k) N (∑ k ∈ s, C k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨⟨fun t ↦ stronglyMeasurable_const, fun _ ↦ .const, fun _ ↦ rfl,
      fun _ ↦ (monotone_const.monotoneOn _).locallyBoundedVariationOn⟩,
      show StronglyMeasurable[𝓕.predictable] _ from stronglyMeasurable_const, ?_⟩
    simpa using isLocalMartingale_const (𝓕 := 𝓕) (P := P) (ξ := fun _ ↦ 0) stronglyMeasurable_const
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    simpa using (h k (Finset.mem_insert_self k s)).add_smul_left
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)) 1

omit [𝓕.IsComplete P] [𝓕.IsRightContinuous] in
/-- Indistinguishable processes have the same brackets. -/
theorem IsPredictableBracket.congr_left {C : ℝ≥0 → Ω → ℝ} (hC : IsPredictableBracket 𝓕 P X N C)
    (h : ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω) (hXa : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω))
    (hYa : StronglyAdapted 𝓕 Y) (hYc : ∀ ω, IsCadlag (Y · ω)) (hNa : StronglyAdapted 𝓕 N)
    (hNc : ∀ ω, IsCadlag (N · ω)) : IsPredictableBracket 𝓕 P Y N C := by
  have ha {Z : ℝ≥0 → Ω → ℝ} (hZ : StronglyAdapted 𝓕 Z) :
      StronglyAdapted 𝓕 fun t ω ↦ Z t ω * N t ω - Z 0 ω * N 0 ω := fun t ↦
    ((hZ t).mul (hNa t)).sub (((hZ 0).mul (hNa 0)).mono (𝓕.mono zero_le))
  have hc {Z : ℝ≥0 → Ω → ℝ} (hZ : ∀ ω, IsCadlag (Z · ω)) (ω : Ω) :
      IsCadlag fun t ↦ Z t ω * N t ω - Z 0 ω * N 0 ω := ((hZ ω).mul (hNc ω)).sub .const
  exact hC.of_isLocalMartingale_sub (isLocalMartingale_of_ae_eq_zero
    (fun t ↦ (ha hYa t).sub (ha hXa t)) (fun ω ↦ (hc hYc ω).sub (hc hXc ω)) (h.mono fun ω h t ↦ by
      simp only [Pi.sub_apply, h, sub_self]))

omit [𝓕.IsRightContinuous] in
/-- **The bracket of a stochastic integral**: `⟨∫ H dS, N⟩ = ∫ H d⟨S, N⟩`. Let `S¹, …, Sᵈ` and `N`
be local martingales with the brackets `Bᵢ = ⟨Sⁱ, N⟩`, let `H` be integrable with respect to `S`,
bounded or not, and let `Y = ∫ H dS` be a local martingale with the bracket `D = ⟨Y, N⟩`. Then `D`
is the integral of `H` with respect to `B`. For one `S` it is a path integral, see
`IsPredictableBracket.ae_eq_integral`. For a finite measure and a complete filtration. -/
theorem IsPredictableBracket.isVectorIntegral {H : ι → ℝ≥0 × Ω → ℝ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsPredictableBracket 𝓕 P (S i) N (B i)) (hD : IsPredictableBracket 𝓕 P Y N D)
    (hS : ∀ i, IsLocalMartingale (S i) 𝓕 P) (hSa : ∀ i, StronglyAdapted 𝓕 (S i))
    (hSc : ∀ i ω, IsCadlag (S i · ω)) (hN : IsLocalMartingale N 𝓕 P) (hNa : StronglyAdapted 𝓕 N)
    (hNc : ∀ ω, IsCadlag (N · ω)) (hY : IsVectorIntegral 𝓕 P S H Y)
    (hYl : IsLocalMartingale Y 𝓕 P) : IsVectorIntegral 𝓕 P B H D := by
  have hφ := stronglyMeasurable_normalizer hY.predictable
  have hφb : IsLocallyBounded 𝓕 P (normalizer H) :=
    isLocallyBounded_of_bounded (abs_normalizer_le H)
  have hφHb (i : ι) : IsLocallyBounded 𝓕 P (normalizer H * H i) :=
    isLocallyBounded_of_bounded (abs_normalizer_mul_le H i)
  have hφH (i : ι) := hφ.mul (hY.predictable i)
  refine (isVectorIntegral_iff_of_ne_zero (fun i ↦ (hB i).finiteVariation.isIntegrator)
    hY.predictable hφ (fun z ↦ (normalizer_pos H z).ne') hφb hφHb).2
      ⟨hD.finiteVariation.isIntegrator, .of_forall hD.finiteVariation.zero, ?_⟩
  have h1 := hD.stochInt hYl hY.adapted hY.cadlag hN hNa hNc hφ hφb
  have h2 := isPredictableBracket_sum Finset.univ fun i _ ↦
    (hB i).stochInt (hS i) (hSa i) (hSc i) hN hNa hNc (hφH i) (hφHb i)
  have hI := hY.isIntegrator.isIntegralOperator_stochInt
  have hZ := isIntegrator_sumInt hY.integrator hφH hφHb
  have h3 := (h1.congr_left (hY.stochInt_ae_eq hφ hφb hφHb) (hI.adapted _ hφ hφb)
    (hI.cadlag _ hφ hφb) hZ.adapted hZ.cadlag hNa hNc).ae_eq h2
  filter_upwards [h3, hD.finiteVariation.isIntegrator.isIntegralOperator_stochInt.ae_eq
    hD.finiteVariation.isIntegralOperator hφ hφb, ae_all_iff.2 fun i ↦
      (hB i).finiteVariation.isIntegrator.isIntegralOperator_stochInt.ae_eq
        (hB i).finiteVariation.isIntegralOperator (hφH i) (hφHb i)] with ω h3 h4 h5 t
  rw [h4, h3, sumInt, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ (h5 i t).symm

omit [𝓕.IsRightContinuous] in
/-- **The bracket `⟨∫ K dM, N⟩` as a path integral**: with `B = ⟨M, N⟩` and `D = ⟨∫ K dM, N⟩`,
almost surely `∫_(0,T] |K| |dB| < ∞` and `D_T = ∫_(0,T] K dB` for all `T`. -/
theorem IsPredictableBracket.ae_eq_integral (hB : IsPredictableBracket 𝓕 P M N B)
    (hD : IsPredictableBracket 𝓕 P Y N D) (hM : IsLocalMartingale M 𝓕 P)
    (hMa : StronglyAdapted 𝓕 M) (hMc : ∀ ω, IsCadlag (M · ω)) (hN : IsLocalMartingale N 𝓕 P)
    (hNa : StronglyAdapted 𝓕 N) (hNc : ∀ ω, IsCadlag (N · ω))
    (hY : IsVectorIntegral 𝓕 P (fun _ : Unit ↦ M) (fun _ ↦ K) Y)
    (hYl : IsLocalMartingale Y 𝓕 P) : ∀ᵐ ω ∂P, ∀ T,
      ∫⁻ s, ‖K (s, ω)‖ₑ ∂hB.finiteVariation.variation.pathMeasure T ω ≠ ∞ ∧
        D T ω = hB.finiteVariation.integral K T ω := by
  have h := IsPredictableBracket.isVectorIntegral (fun _ : Unit ↦ hB) hD (fun _ ↦ hM)
    (fun _ ↦ hMa) (fun _ ↦ hMc) hN hNa hNc hY hYl
  have h1 := (hB.finiteVariation.isVectorIntegrable_iff hB.predictable (hY.predictable ())).1 ⟨D, h⟩
  obtain ⟨D', hD', h2⟩ := hB.finiteVariation.exists_isVectorIntegral (hY.predictable ()) h1
  filter_upwards [h1, h2, h.ae_eq hD'] with ω h1 h2 h3 T
  exact ⟨h1 T, (h3 T).trans (h2 T)⟩

end Bracket

end MathFinLib
