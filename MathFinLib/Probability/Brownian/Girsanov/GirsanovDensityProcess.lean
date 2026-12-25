/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Brownian.Girsanov.NovikovIto
public import MathFinLib.Probability.Brownian.LevyCharacterization
public import MathFinLib.Probability.Martingales.Semimartingale.BrownianIntegral
public import MathFinLib.Probability.Martingales.Semimartingale.GirsanovMeyer
public import MathFinLib.Probability.Martingales.Semimartingale.MartingaleGains
public import MathFinLib.Probability.Martingales.Semimartingale.PredictableBracket

/-!
# Girsanov's theorem for Brownian motion from the theorem for semimartingales

The library proves Girsanov's theorem for a Brownian motion with the exponential martingale of the
Itô integral (`Btheta_isFilteredPreBrownian_predictable_of_bdd`,
`isFilteredPreBrownian_of_novikov`). This file obtains it from the theorem of Girsanov and Meyer for
semimartingales (`IsDensityProcess.isLocalMartingale_sub_iff_isCompensator`) and Lévy's
characterisation of Brownian motion.

Let `W` be a Brownian motion of a filtration `𝓕` under the usual conditions, let `P` and `Q` be
equivalent, and let `Z = Z₀ ℰ(L)` be the density process.

* `W - [W, L]` is a Brownian motion of `𝓕` for `Q`
  (`IsDensityProcess.isFilteredPreBrownian_sub_covariation`). The density may be any, also with
  jumps: a change of measure adds a drift to a Brownian motion and does nothing else. The bracket of
  `W` is `t` for `P` and hence for `Q`, and `W - [W, L]` is a continuous local martingale for `Q`.
* If `L = L₀ - ∫ θ dW`, this is `W_t + ∫₀ᵗ θ_s ds`
  (`IsDensityProcess.isFilteredPreBrownian_add_integral`).
* On a finite horizon `T` the measure with the density
  `exp (-∫₀ᵀ θ dW - ½ ∫₀ᵀ θ² ds)` is a probability measure as soon as this density has a mean of at
  least `1` (`isProbabilityMeasure_withDensity_contDoleansExp_of_one_le`), and
  `W_t + ∫₀^{t ∧ T} θ_s ds` is a Brownian motion for it
  (`isFilteredPreBrownian_withDensity_contDoleansExp`).

The last theorem has the density `contDoleansExp` of the library, with the integral `I (uncurry θ)`
of the integral operator. For `θ` in `L²` this is the Itô integral `itoIntegralCLM` of
`isFilteredPreBrownian_of_novikov` (`IsIntegralOperator.ae_eq_itoIntegralCLM`). So Novikov's
condition gives the mean of the density, and with it the theorem without a hypothesis on the mean
(`isFilteredPreBrownian_withDensity_contDoleansExp_of_novikov`). Neither this theorem nor
`isFilteredPreBrownian_of_novikov` contains the other: here `θ` is locally bounded, the filtration
is complete and right-continuous and the paths of `W` are continuous; there `θ` need not be locally
bounded, the filtration is any filtration of `W` and no path of `W` need be continuous.

## Main results

* `IsDensityProcess.isFilteredPreBrownian_sub_covariation`: the theorem for every equivalent
  measure.
* `IsDensityProcess.isFilteredPreBrownian_add_integral`: the drift `∫ θ ds`.
* `isProbabilityMeasure_withDensity_contDoleansExp_of_one_le`,
  `isFilteredPreBrownian_withDensity_contDoleansExp`: the finite horizon.
* `IsIntegralOperator.ae_eq_itoIntegralCLM`: the integral of the operator is the `L²` Itô integral.
* `isFilteredPreBrownian_withDensity_contDoleansExp_of_novikov`: the finite horizon under Novikov's
  condition.

## References

* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapter III
* [Jacod and Shiryaev, *Limit Theorems for Stochastic Processes*][JacodShiryaev2003], section III.3
* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  section 3.5

## Tags

Girsanov theorem, Brownian motion, change of measure, density process, stochastic exponential,
Lévy characterisation, MSC 60H05, MSC 60J65, MSC 60G44
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal Topology
open ItoIntegralL2 (timeMeasure)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P Q : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {L W Z : ℝ≥0 → Ω → ℝ} {I K : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ} {θ : ℝ≥0 → Ω → ℝ}

/-- **Girsanov's theorem for Brownian motion**, for every equivalent measure. Let `P` and `Q` be
equivalent probability measures with the density process `Z = Z₀ ℰ(L)`, let `𝓕` be complete and
right-continuous, and let `W` be a Brownian motion of `𝓕` for `P` with continuous paths. Then
`W - [W, L]` is a Brownian motion of `𝓕` for `Q`. The density process may jump. -/
theorem IsDensityProcess.isFilteredPreBrownian_sub_covariation [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [𝓕.IsComplete P] [𝓕.IsRightContinuous]
    (hZ : IsDensityProcess 𝓕 P Q Z) (hPQ : P ≪ Q)
    (hW : IsFilteredPreBrownian W 𝓕 P) (hWc : ∀ ω, Continuous (W · ω))
    (hI : IsIntegralOperator 𝓕 P W I) (hK : IsIntegralOperator 𝓕 P L K)
    (hL : StronglyAdapted 𝓕 L) (hLc : ∀ ω, IsCadlag (L · ω))
    (h : ∀ᵐ ω ∂P, ∀ t, Z t ω = Z 0 ω * stochasticExp K L t ω) :
    IsFilteredPreBrownian (W - covariation I K W L) 𝓕 Q := by
  have hQP := hZ.absolutelyContinuous
  have hWa := hW.stronglyAdapted
  have hWl (ω : Ω) : IsCadlag (W · ω) := (hWc ω).isCadlag
  have hVa := stronglyAdapted_covariation hI hK hWa hWl hL hLc
  have hVc := isCadlag_covariation hI hK hWa hWl hL hLc
  -- a version of the bracket with continuous paths of finite variation
  obtain ⟨C, hCa, hCp, hCe⟩ := exists_stronglyAdapted_forall_of_ae (P := P) hVa
    (p := fun a ↦ Continuous a ∧ a 0 = 0 ∧ LocallyBoundedVariationOn a univ) (c := fun _ ↦ 0)
    ⟨continuous_const, rfl, (monotone_const.monotoneOn _).locallyBoundedVariationOn⟩ (by
      filter_upwards [ae_covariation_zero hI hK hWa hWl hL hLc,
        ae_locallyBoundedVariationOn_covariation hI hK hWa hWl hL hLc,
        jump_covariation_ae_eq hI hK hWa hWl hL hLc] with ω h1 h2 h3
      refine ⟨(continuous_iff_sub_leftLim_eq_zero (hVc ω)).2 fun t ↦ ?_, h1, h2⟩
      rw [h3 t, (hWc ω).continuousWithinAt.leftLim_eq, sub_self, zero_mul])
  have hC : IsCadlagFiniteVariation 𝓕 C :=
    ⟨hCa, fun ω ↦ (hCp ω).1.isCadlag, fun ω ↦ (hCp ω).2.1, fun ω ↦ (hCp ω).2.2⟩
  have hCpr : IsStronglyPredictable 𝓕 C :=
    StronglyAdapted.isStronglyPredictable_of_leftContinuous hCa fun ω a ↦
      (hCp ω).1.continuousWithinAt
  -- `W - W₀` is a local martingale for `P` with the bracket `t`
  set W₀ : ℝ≥0 → Ω → ℝ := fun t ω ↦ W t ω - W 0 ω with hW₀
  have h0a : StronglyAdapted 𝓕 W₀ := fun t ↦ (hWa t).sub ((hWa 0).mono (𝓕.mono zero_le))
  have h0c (ω : Ω) : IsCadlag (W₀ · ω) := (hWl ω).sub .const
  have h0m : IsLocalMartingale W₀ 𝓕 P := isLocalMartingale_sub
    (Locally.of_prop ⟨IsPreBrownianReal.isMartingale W 𝓕 P, hWl⟩) (isLocalMartingale_const (hWa 0))
  have hinc (t : ℝ≥0) (ω : Ω) : W t ω - W 0 ω = W₀ t ω - W₀ 0 ω := by simp [hW₀]
  have h0I : IsIntegralOperator 𝓕 P W₀ I := hI.iff_of_sub_zero.2 (.of_forall fun ω t ↦ hinc t ω)
  have h0L := covariation_ae_eq_of_sub_zero hI h0I hK hK hWa hWl h0a h0c hL hLc hL hLc
    (.of_forall fun ω t ↦ hinc t ω) (.of_forall fun _ _ ↦ rfl)
  have h0W := covariation_ae_eq_of_sub_zero hI h0I hI h0I hWa hWl h0a h0c hWa hWl h0a h0c
    (.of_forall fun ω t ↦ hinc t ω) (.of_forall fun ω t ↦ hinc t ω)
  have h1 : IsCompensator 𝓕 P (covariation I K W₀ L) C := ⟨hC, hCpr, isLocalMartingale_of_ae_eq_zero
    ((stronglyAdapted_covariation h0I hK h0a h0c hL hLc).sub hCa)
    (fun ω ↦ (isCadlag_covariation h0I hK h0a h0c hL hLc ω).sub (hC.cadlag ω)) (by
      filter_upwards [h0L, hCe] with ω h2 h3 t
      rw [Pi.sub_apply, Pi.sub_apply, ← h2 t, h3 t, sub_self])⟩
  have h2 := (hZ.isLocalMartingale_sub_iff_isCompensator hPQ h0m h0a h0c h0I hK hL hLc h hC
    hCpr).2 h1
  -- the bracket of `W - W₀ - C` is `t` as well
  have hB := (isIntegralOperator_drift_brownian (Y := W) (b := 0) (σ := 1) hW hWc (by simp)).2 I hI
  have hF := hC.const_smul (-1)
  have hFo := hF.isIntegralOperator (P := P)
  have hMo := hFo.add (h0I.const_smul 1)
  set M : ℝ≥0 → Ω → ℝ := (-1 : ℝ) • C + (1 : ℝ) • W₀ with hM
  have e : W₀ - C = M := by
    rw [hM]
    module
  rw [e] at h2
  have hMa : StronglyAdapted 𝓕 M := fun t ↦ (hF.adapted t).add ((h0a t).const_smul (1 : ℝ))
  have hMc (ω : Ω) : IsCadlag (M · ω) := (hF.cadlag ω).add ((h0c ω).const_smul (1 : ℝ))
  have hF' : ∀ᵐ ω ∂P, Continuous (((-1 : ℝ) • C) · ω) ∧
      LocallyBoundedVariationOn (((-1 : ℝ) • C) · ω) univ :=
    .of_forall fun ω ↦ ⟨(hCp ω).1.const_smul (-1 : ℝ), hF.boundedVariation ω⟩
  have h3 := covariation_add_smul_of_continuous_ae_eq hMo hFo h0I hMo hF.adapted hF.cadlag hF' h0a
    h0c hMa hMc
  have h4 := covariation_add_smul_of_continuous_ae_eq hMo hFo h0I h0I hF.adapted hF.cadlag hF' h0a
    h0c h0a h0c
  have hMQ := hMo.of_absolutelyContinuous hQP hPQ
  have h5 := isLocalMartingale_mul_sub_covariation h2 hMa hMc h2 hMa hMc hMQ hMQ
  have hM0 (ω : Ω) : M 0 ω = 0 := by simp [← e, hW₀, hC.zero]
  have hMcont (ω : Ω) : Continuous (M · ω) := by
    rw [← e]
    exact ((hWc ω).sub continuous_const).sub (hCp ω).1
  refine (LevyCharacterization.isFilteredPreBrownian_of_localMartingale hMa hMcont hM0 h2
    (isLocalMartingale_congr_ae h5 (fun t ↦ ((hMa t).pow 2).sub stronglyMeasurable_const)
      (fun ω ↦ (((hMcont ω).pow 2).sub NNReal.continuous_coe).isCadlag) ?_)).congr
    (hWa.sub hVa) fun t ↦ ?_
  · filter_upwards [hQP.ae_le h0W, hQP.ae_le hB, hQP.ae_le h3, hQP.ae_le h4] with ω h6 h7 h8 h9 t
    simp only [Pi.sub_apply]
    rw [h8 t, covariation_comm, h9 t, ← h6 t, h7 t, hM0]
    ring
  · filter_upwards [hQP.ae_le hCe, hQP.ae_le hW.eval_zero_ae_eq_zero] with ω h6 h7
    rw [← e, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, h6 t]
    simp [hW₀, h7]

/-- **Girsanov's theorem for Brownian motion**, with the drift. Let the hypotheses of
`isFilteredPreBrownian_sub_covariation` hold, and let `L = L₀ - ∫ θ dW` for a predictable locally
bounded `θ`. Then `W_t + ∫₀ᵗ θ_s ds` is a Brownian motion of `𝓕` for `Q`. -/
theorem IsDensityProcess.isFilteredPreBrownian_add_integral [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [𝓕.IsComplete P] [𝓕.IsRightContinuous]
    (hZ : IsDensityProcess 𝓕 P Q Z) (hPQ : P ≪ Q)
    (hW : IsFilteredPreBrownian W 𝓕 P) (hWc : ∀ ω, Continuous (W · ω))
    (hI : IsIntegralOperator 𝓕 P W I) (hK : IsIntegralOperator 𝓕 P L K)
    (hL : StronglyAdapted 𝓕 L) (hLc : ∀ ω, IsCadlag (L · ω))
    (h : ∀ᵐ ω ∂P, ∀ t, Z t ω = Z 0 ω * stochasticExp K L t ω)
    (hθ : IsStronglyPredictable 𝓕 θ) (hb : IsLocallyBounded 𝓕 P (uncurry θ))
    (hLθ : ∀ᵐ ω ∂P, ∀ t, L t ω = L 0 ω - I (uncurry θ) t ω) :
    IsFilteredPreBrownian (fun t ω ↦ W t ω + ∫ s in Ioc 0 t, θ s ω ∂timeMeasure) 𝓕 Q := by
  have hWa := hW.stronglyAdapted
  have hWl (ω : Ω) : IsCadlag (W · ω) := (hWc ω).isCadlag
  have h1 := hZ.isFilteredPreBrownian_sub_covariation hPQ hW hWc hI hK hL hLc h
  obtain ⟨D, hD⟩ := exists_isIntegralOperator_covariation hI hI hWa hWl hWa hWl
  have hB := (isIntegralOperator_drift_brownian (Y := W) (b := 0) (σ := 1) hW hWc (by simp)).2 I hI
  have h2 : ∀ᵐ ω ∂P, ∀ t, (W - covariation I K W L) t ω
      = W t ω + ∫ s in Ioc 0 t, θ s ω ∂timeMeasure := by
    filter_upwards [covariation_ae_eq_neg_integral hI hI hK hD hWa hWl hWa hWl hL hLc hθ hb hLθ,
      hD.time_ae_eq (hB.mono fun ω h t ↦ (h t).trans (by ring)) hθ hb] with ω h3 h4 t
    rw [Pi.sub_apply, Pi.sub_apply, covariation_comm, h3 t, h4 t, sub_neg_eq_add]
    rfl
  -- in a complete filtration a process equal to an adapted one almost surely is adapted
  refine h1.congr (fun t ↦ Measurable.stronglyMeasurable fun S hS ↦ ?_) fun t ↦
    hZ.absolutelyContinuous.ae_le (h2.mono fun ω h ↦ h t)
  exact Filtration.IsComplete.measurableSet_of_ae_eq (μ := P)
    ((h1.stronglyAdapted t).measurable hS)
    (Filter.EventuallyEq.preimage (h2.mono fun ω h ↦ (h t).symm) S)

/-- A version `Z` of the exponential `exp (-∫ θ dW - ½ ∫ θ² ds)` for a predictable locally bounded
`θ`: adapted, nonnegative and càdlàg on every path, and equal to the stochastic exponential of
`-∫ θ dW`. It is a supermartingale; if the mean at the time `T` is at least `1`, it is a martingale
up to `T`. -/
private lemma exists_version_contDoleansExp [IsProbabilityMeasure P] [𝓕.IsComplete P]
    (hW : IsFilteredPreBrownian W 𝓕 P) (hWc : ∀ ω, Continuous (W · ω))
    (hI : IsIntegralOperator 𝓕 P W I) (hθ : IsStronglyPredictable 𝓕 θ)
    (hb : IsLocallyBounded 𝓕 P (uncurry θ)) {T : ℝ≥0}
    (h1 : 1 ≤ ∫ ω, contDoleansExp (I (uncurry θ) T) θ T ω ∂P) :
    ∃ Z, StronglyAdapted 𝓕 Z ∧ (∀ ω, IsCadlag (Z · ω) ∧ ∀ t, 0 ≤ Z t ω) ∧
      (∀ᵐ ω ∂P, Z 0 ω = 1) ∧ Z T =ᵐ[P] contDoleansExp (I (uncurry θ) T) θ T ∧
      (∀ᵐ ω ∂P, ∀ t, Z t ω = Z 0 ω * stochasticExp (fun G ↦ I (G * ((-1 : ℝ) • uncurry θ)))
        (I ((-1 : ℝ) • uncurry θ)) t ω) ∧ Martingale (fun t ↦ Z (min t T)) 𝓕 P := by
  have hWa := hW.stronglyAdapted
  have hWl (ω : Ω) : IsCadlag (W · ω) := (hWc ω).isCadlag
  have hWm : IsLocalMartingale W 𝓕 P :=
    Locally.of_prop ⟨IsPreBrownianReal.isMartingale W 𝓕 P, hWl⟩
  have hθ' : StronglyMeasurable[𝓕.predictable] ((-1 : ℝ) • uncurry θ) := hθ.const_smul (-1)
  have hb' : IsLocallyBounded 𝓕 P ((-1 : ℝ) • uncurry θ) := hb.const_mul (-1)
  set L := I ((-1 : ℝ) • uncurry θ)
  have hK := hI.assoc hθ' hb'
  have hLa : StronglyAdapted 𝓕 L := hI.adapted _ hθ' hb'
  have hLc (ω : Ω) : IsCadlag (L · ω) := hI.cadlag _ hθ' hb' ω
  obtain ⟨D, hD⟩ := exists_isIntegralOperator_covariation hI hI hWa hWl hWa hWl
  have hB := (isIntegralOperator_drift_brownian (Y := W) (b := 0) (σ := 1) hW hWc (by simp)).2 I hI
  have hE : ∀ᵐ ω ∂P, ∀ t, stochasticExp (fun G ↦ I (G * ((-1 : ℝ) • uncurry θ))) L t ω
      = contDoleansExp (I (uncurry θ) t) θ t ω := by
    filter_upwards [hI.jump_ae_eq hθ' hb', hI.neg_ae_eq hθ hb, hI.zero_ae_eq hθ' hb',
      covariation_integral_ae_eq hI hI hD hWa hWl hWa hWl hθ' hb' hθ' hb',
      hD.time_ae_eq (hB.mono fun ω h t ↦ (h t).trans (by ring)) (hθ'.mul hθ')
        (hb'.mul hb')] with ω h2 h3 h4 h5 h6 t
    have hc : Continuous (L · ω) := (continuous_iff_sub_leftLim_eq_zero (hLc ω)).2 fun t ↦ by
      rw [h2 t, (hWc ω).continuousWithinAt.leftLim_eq, sub_self, mul_zero]
    rw [stochasticExp_of_continuous hc, h5 t, h6 t, show L 0 ω = 0 from h4,
      show L t ω = -I (uncurry θ) t ω from h3 t, contDoleansExp]
    simp only [Pi.mul_apply, Pi.smul_apply, uncurry_apply_pair, smul_eq_mul]
    congr 1
    have e (s : ℝ≥0) : -1 * θ s ω * (-1 * θ s ω) = θ s ω ^ 2 := by ring
    simp only [e]
    ring
  obtain ⟨E, hEa, hEc, hEe, -⟩ := exists_eq_stochasticExp hK hLa hLc
  obtain ⟨Z, hZa, hZp, hZe⟩ := exists_stronglyAdapted_forall_of_ae (P := P) hEa
    (p := fun a ↦ IsCadlag a ∧ ∀ t, 0 ≤ a t) (c := fun _ ↦ 0) ⟨.const, fun _ ↦ le_rfl⟩ (by
      filter_upwards [hE, hEe] with ω h2 h3
      exact ⟨hEc ω, fun t ↦ by rw [h3 t, h2 t]; exact (contDoleansExp_pos _ _ _ _).le⟩)
  have hZE : ∀ᵐ ω ∂P, ∀ t,
      Z t ω = stochasticExp (fun G ↦ I (G * ((-1 : ℝ) • uncurry θ))) L t ω := by
    filter_upwards [hEe, hZe] with ω h2 h3 t
    rw [← h3 t, h2 t]
  have hZ0 : ∀ᵐ ω ∂P, Z 0 ω = 1 := by
    filter_upwards [hZE, stochasticExp_zero_ae_eq hK hLa hLc] with ω h2 h3
    rw [h2 0, h3]
  have hZT : Z T =ᵐ[P] contDoleansExp (I (uncurry θ) T) θ T := by
    filter_upwards [hZE, hE] with ω h2 h3
    rw [h2 T, h3 T]
  have hZs : ∀ᵐ ω ∂P, ∀ t, Z t ω = Z 0 ω
      * stochasticExp (fun G ↦ I (G * ((-1 : ℝ) • uncurry θ))) L t ω := by
    filter_upwards [hZE, hZ0] with ω h2 h3 t
    rw [h2 t, h3, one_mul]
  have hZsup := supermartingale_of_isLocalMartingale_of_integrable_le
    (isLocalMartingale_of_eq_mul_stochasticExp hK hLa hLc (hI.isLocalMartingale hWm hθ' hb') hZa
      (fun ω ↦ (hZp ω).1) hZs) hZa ((integrable_congr hZ0).2 (integrable_const 1))
    fun _ ↦ ⟨0, integrable_zero _ _ _, .of_forall fun ω t _ ↦ (hZp ω).2 t⟩
  refine ⟨Z, hZa, hZp, hZ0, hZT, hZs, hZsup.martingale_min_of_integral_le ?_⟩
  rw [bot_eq_zero, integral_congr_ae hZ0, integral_congr_ae hZT]
  simpa using h1

/-- **The density of Girsanov's theorem is a probability density if its mean is at least `1`.** Let
`P` be a probability measure, `𝓕` complete, `W` a Brownian motion of `𝓕` with continuous paths and
`θ` predictable and locally bounded. If the density `exp (-∫₀ᵀ θ dW - ½ ∫₀ᵀ θ² ds)` has a mean of at
least `1`, then the measure with this density is a probability measure. -/
theorem isProbabilityMeasure_withDensity_contDoleansExp_of_one_le [IsProbabilityMeasure P]
    [𝓕.IsComplete P] (hW : IsFilteredPreBrownian W 𝓕 P)
    (hWc : ∀ ω, Continuous (W · ω)) (hI : IsIntegralOperator 𝓕 P W I)
    (hθ : IsStronglyPredictable 𝓕 θ) (hb : IsLocallyBounded 𝓕 P (uncurry θ)) {T : ℝ≥0}
    (h1 : 1 ≤ ∫ ω, contDoleansExp (I (uncurry θ) T) θ T ω ∂P) :
    IsProbabilityMeasure
      (P.withDensity fun ω ↦ ENNReal.ofReal (contDoleansExp (I (uncurry θ) T) θ T ω)) := by
  obtain ⟨Z, -, -, hZ0, hZT, -, hZm⟩ := exists_version_contDoleansExp hW hWc hI hθ hb h1
  have h2 := hZm.setIntegral_eq (zero_le (a := T)) .univ
  simp only [setIntegral_univ, min_self, min_eq_left (zero_le (a := T))] at h2
  refine ⟨?_⟩
  rw [withDensity_apply _ .univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal
    ((integrable_congr hZT).1 (by simpa using hZm.integrable T))
    (.of_forall fun ω ↦ (contDoleansExp_pos _ _ _ _).le), ← integral_congr_ae hZT, ← h2,
    integral_congr_ae hZ0]
  simp

/-- **Girsanov's theorem on a finite horizon.** Let `P` be a probability measure, `𝓕` complete and
right-continuous, `W` a Brownian motion of `𝓕` with continuous paths and `θ` predictable and locally
bounded. If the density `exp (-∫₀ᵀ θ dW - ½ ∫₀ᵀ θ² ds)` has a mean of at least `1`, then
`W_t + ∫₀^{t ∧ T} θ_s ds` is a Brownian motion of `𝓕` for the measure with this density. The mean is
then `1`, see `isProbabilityMeasure_withDensity_contDoleansExp_of_one_le`. -/
theorem isFilteredPreBrownian_withDensity_contDoleansExp [IsProbabilityMeasure P]
    [𝓕.IsComplete P] [𝓕.IsRightContinuous] (hW : IsFilteredPreBrownian W 𝓕 P)
    (hWc : ∀ ω, Continuous (W · ω)) (hI : IsIntegralOperator 𝓕 P W I)
    (hθ : IsStronglyPredictable 𝓕 θ) (hb : IsLocallyBounded 𝓕 P (uncurry θ)) {T : ℝ≥0}
    (h1 : 1 ≤ ∫ ω, contDoleansExp (I (uncurry θ) T) θ T ω ∂P) :
    IsFilteredPreBrownian (fun t ω ↦ W t ω + ∫ s in Ioc 0 (min t T), θ s ω ∂timeMeasure) 𝓕
      (P.withDensity fun ω ↦ ENNReal.ofReal (contDoleansExp (I (uncurry θ) T) θ T ω)) := by
  obtain ⟨Z, hZa, hZp, -, hZT, hZs, hZm⟩ := exists_version_contDoleansExp hW hWc hI hθ hb h1
  have hprob := isProbabilityMeasure_withDensity_contDoleansExp_of_one_le hW hWc hI hθ hb h1
  have hθ' : StronglyMeasurable[𝓕.predictable] ((-1 : ℝ) • uncurry θ) := hθ.const_smul (-1)
  have hb' : IsLocallyBounded 𝓕 P ((-1 : ℝ) • uncurry θ) := hb.const_mul (-1)
  have hK := hI.assoc hθ' hb'
  have hLa := hI.adapted _ hθ' hb'
  have hLc := hI.cadlag _ hθ' hb'
  -- the density process of the new law
  have hQe : (P.withDensity fun ω ↦ ENNReal.ofReal (contDoleansExp (I (uncurry θ) T) θ T ω))
      = P.withDensity fun ω ↦ ENNReal.ofReal (Z T ω) :=
    withDensity_congr_ae (hZT.mono fun ω h ↦ congrArg ENNReal.ofReal h.symm)
  have hden := isDensityProcess_min hZm (fun ω ↦ (hZp ω).1.comp_of_monotone_of_continuous
    (fun _ _ h ↦ min_le_min_right T h) (continuous_id.min continuous_const))
    (fun t ω ↦ (hZp ω).2 _) T
  simp only [min_self, min_assoc] at hden
  rw [hQe] at hprob ⊢
  -- the integrand up to the horizon
  set τ : Ω → WithTop ℝ≥0 := fun _ ↦ T
  have hτs : IsStoppingTime 𝓕 τ := isStoppingTime_const 𝓕 T
  have e (X : ℝ≥0 → Ω → ℝ) : stoppedProcess X τ = fun t ↦ X (min t T) :=
    stoppedProcess_coe_const X T
  rw [← e Z] at hden
  have key := hden.isFilteredPreBrownian_add_integral (withDensity_absolutelyContinuous'
    ((hZa T).measurable.mono (𝓕.le T) le_rfl).ennreal_ofReal.aemeasurable (by
      filter_upwards [hZT] with ω h2
      rw [h2]
      exact (ENNReal.ofReal_pos.2 (contDoleansExp_pos _ _ _ _)).ne')) hW hWc hI
    (hK.stopped hτs) (stronglyAdapted_stoppedProcess hLa (fun ω ↦ (hLc ω).isRightContinuous) hτs)
    (fun ω ↦ (hLc ω).stoppedProcess τ)
    (stoppedProcess_eq_mul_stochasticExp hK hLa hLc hZa (fun ω ↦ (hZp ω).1) hZs hτs)
    (θ := curry (cutIoc τ (uncurry θ))) (stronglyMeasurable_cutIoc hτs hθ)
    (hb.of_abs_le (abs_cutIoc_le τ _)) ?_
  · convert key using 1
    ext t ω
    congr 1
    have e (s : ℝ≥0) (hs : 0 < s) :
        cutIoc τ (uncurry θ) (s, ω) = (Ioc 0 T).indicator (θ · ω) s := by
      by_cases h2 : s ≤ T
      · rw [indicator_of_mem (show s ∈ Ioc 0 T from ⟨hs, h2⟩),
          cutIoc_of_le (τ := τ) (ω := ω) hs (WithTop.coe_le_coe.2 h2), uncurry_apply_pair]
      · rw [indicator_of_notMem (show s ∉ Ioc 0 T from fun h3 ↦ h2 h3.2), cutIoc_congr
          (G := (Iic T ×ˢ (univ : Set Ω)).indicator (uncurry θ)) fun ω r _ hr ↦ by
            have hr' : r ≤ T := WithTop.coe_le_coe.1 hr
            exact (indicator_of_mem (show (r, ω) ∈ Iic T ×ˢ (univ : Set Ω) from
              ⟨hr', mem_univ ω⟩) _).symm]
        refine abs_nonpos_iff.1 ((abs_cutIoc_le _ _ _).trans_eq ?_)
        rw [indicator_of_notMem (show (s, ω) ∉ Iic T ×ˢ (univ : Set Ω) from fun h3 ↦ h2 h3.1),
          abs_zero]
    refine Eq.symm ((setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ e s hs.1).trans ?_)
    rw [setIntegral_indicator measurableSet_Ioc, Ioc_inter_Ioc, max_self]
  · filter_upwards [hI.neg_ae_eq hθ hb, hI.zero_ae_eq hθ' hb', hI.stoppedProcess_ae_eq hτs hθ hb]
      with ω h2 h3 h4 t
    rw [show uncurry (curry (cutIoc τ (uncurry θ))) = cutIoc τ (uncurry θ) from rfl, h4 t, e, e]
    simp only [min_eq_left (zero_le (a := T))]
    rw [h3, zero_sub]
    exact h2 _

/-! ### Novikov's condition -/

open MathFinLib.FilteredIto.CommonIntegral (itoIntegralCLM)
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT)

/-- **The integral of the operator is the `L²` Itô integral.** Let `W` be a Brownian motion with
continuous paths of a complete filtration, `I` an integral operator of `W`, and `θ` predictable,
locally bounded and in `L²` of `[0, T] × Ω`, with the class `φ`. Then `∫₀ᵀ θ dW` in the sense of `I`
is `itoIntegralCLM` of `φ`. -/
theorem IsIntegralOperator.ae_eq_itoIntegralCLM [IsProbabilityMeasure P] [𝓕.IsComplete P]
    (hI : IsIntegralOperator 𝓕 P W I) (hW : IsFilteredPreBrownian W 𝓕 P)
    (hWc : ∀ ω, Continuous (W · ω)) (hθ : IsStronglyPredictable 𝓕 θ)
    (hb : IsLocallyBounded 𝓕 P (uncurry θ)) {T : ℝ≥0} (φ : Lp ℝ 2 (trimMeasureT (μ := P) T 𝓕))
    (hφ : φ =ᵐ[trimMeasureT (μ := P) T 𝓕] uncurry θ) :
    I (uncurry θ) T =ᵐ[P] itoIntegralCLM hW T φ := by
  obtain ⟨v, hv, hvb, hvθ⟩ := hb.exists_pathwiseSquareIntegrable hθ
  have hvφ : ⇑φ =ᵐ[trimMeasureT (μ := P) T 𝓕] uncurry v := by
    have hm : MeasurableSet[𝓕.predictable] {z : ℝ≥0 × Ω | v z.1 z.2 = θ z.1 z.2} := by
      let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
      exact measurableSet_eq_fun (hv T).predictable.measurable hθ.measurable
    have h1 : ∀ᵐ z ∂trimMeasureT (μ := P) T 𝓕, z ∈ {z : ℝ≥0 × Ω | v z.1 z.2 = θ z.1 z.2} :=
      MathFinLib.FilteredIto.LocalIto.ae_trimMeasureT_of_ae_ae hm
        (hvθ.mono fun ω h ↦ .of_forall fun s ↦ h s)
    filter_upwards [hφ, h1] with z h2 h3
    exact h2.trans h3.symm
  filter_upwards [hI.ae_eq_of_indistinguishable (hv T).predictable hvb hθ hb
      (hvθ.mono fun ω h t _ ↦ h t), hI.localItoMod_ae_eq hW hWc hvb (hv T),
    MathFinLib.FilteredIto.LocalIto.localItoMod_eq_continuousMod hW hWc (hv T) φ hvφ,
    MathFinLib.FilteredIto.CommonContinuous.itoContinuousMod_modification hW T hWc φ le_rfl]
    with ω h1 h2 h3 h4
  rw [← h1 T, ← h2 T le_rfl, h3 T le_rfl, h4,
    MathFinLib.FilteredIto.CommonProcessGeneral.itoProcessCLM_terminal_eq hW T φ]

/-- **Girsanov's theorem on a finite horizon under Novikov's condition.** Let `P` be a probability
measure, `𝓕` complete and right-continuous, `W` a Brownian motion of `𝓕` with continuous paths and
`θ` predictable and locally bounded with `E exp (½∫₀ᵀ θ² ds) < ∞`. Then
`W_t + ∫₀^{t ∧ T} θ_s ds` is a Brownian motion of `𝓕` for the measure with the density
`exp (-∫₀ᵀ θ dW - ½ ∫₀ᵀ θ² ds)`. A bounded `θ` satisfies the condition
(`lintegral_exp_sq_ne_top_of_bdd`). -/
theorem isFilteredPreBrownian_withDensity_contDoleansExp_of_novikov [IsProbabilityMeasure P]
    [𝓕.IsComplete P] [𝓕.IsRightContinuous] (hW : IsFilteredPreBrownian W 𝓕 P)
    (hWc : ∀ ω, Continuous (W · ω)) (hI : IsIntegralOperator 𝓕 P W I)
    (hθ : IsStronglyPredictable 𝓕 θ) (hb : IsLocallyBounded 𝓕 P (uncurry θ)) {T : ℝ≥0}
    (hNov : ∫⁻ ω, ENNReal.ofReal (Real.exp (2⁻¹ *
      ∫ s in Ioc 0 T, θ s ω ^ 2 ∂timeMeasure)) ∂P ≠ ⊤) :
    IsFilteredPreBrownian (fun t ω ↦ W t ω + ∫ s in Ioc 0 (min t T), θ s ω ∂timeMeasure) 𝓕
      (P.withDensity fun ω ↦ ENNReal.ofReal (contDoleansExp (I (uncurry θ) T) θ T ω)) := by
  obtain ⟨v, hv, -, hvθ⟩ := hb.exists_pathwiseSquareIntegrable hθ
  have hslice : ∀ᵐ ω ∂P,
      Integrable (fun s ↦ θ s ω ^ 2) (timeMeasure.restrict (Ioc (0 : ℝ≥0) T)) :=
    hvθ.mono fun ω h ↦ ((hv T).integrable_sq ω).congr (.of_forall fun s ↦ by simp only [h s])
  obtain ⟨φ, hφ, h1⟩ := exists_integral_contDoleansExp_eq_one_of_novikov hW T hθ hslice hNov
  refine isFilteredPreBrownian_withDensity_contDoleansExp hW hWc hI hθ hb (h1.symm.le.trans_eq
    (integral_congr_ae ?_))
  filter_upwards [hI.ae_eq_itoIntegralCLM hW hWc hθ hb φ hφ] with ω h
  simp only [contDoleansExp, h]

end MathFinLib
