/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Martingales.Semimartingale.CovariationOfIntegral
public import MathFinLib.Probability.Martingales.Semimartingale.EmeryTopology
public import MathFinLib.Probability.Martingales.Semimartingale.ItoFormulaComplete
public import MathFinLib.Probability.Martingales.Semimartingale.StochasticExponential
public import MathFinLib.Probability.Martingales.Semimartingale.LocalMartingaleIntegral
public import MathFinLib.Probability.Martingales.LowerBoundedLimit
public import MathFinLib.Probability.Analysis.BoundedVariationPath
public import MathFinLib.Probability.Martingales.OptionalSection
public import BrownianMotion.StochasticIntegral.Quasimartingale.CadlagModification

/-!
# Predictable local martingales, predictable times and predictable càdlàg processes

A local martingale can jump at a predictable time, but the direction of such a jump cannot be
predicted. This module proves the consequences of this principle which are needed for special
semimartingales. The root is one statement about a local martingale `M` and a predictable `H` that
differs from `0` at countably many times only: if all the products `H ΔM` are nonnegative and
summable, they are `0`. Its proof uses the exponential of `∫ H dM`, and neither the section theorem
nor the predictable projection.

The first two results need a finite measure and a complete filtration, the third a finite measure
only, the others the usual conditions; the last one holds for every filtration.

## Main results

* `ae_continuous_of_isLocalMartingale_of_isStronglyPredictable`: a predictable càdlàg local
  martingale is continuous.
* `ae_eq_zero_of_isLocalMartingale_of_isStronglyPredictable`: if it has finite variation, it is `0`.
* `ae_eq_zero_of_covariation_self_ae_eq_zero`: a local martingale from `0` with quadratic variation
  `0` is `0`.
* `exists_announcing_of_measurableSet_graph`: a stopping time with a predictable graph is announced
  by a sequence of strictly smaller stopping times.
* `isLocallyBounded_of_isStronglyPredictable`: predictable càdlàg processes are locally bounded.
* `ae_mul_jump_mul_jump_eq_zero_of_nonneg`: a local martingale does not jump in a predictable
  direction.
* `ae_jump_le_of_isLocalMartingale_add`, `ae_abs_jump_le_of_isLocalMartingale_add`: bounds for the
  jumps of `M + A` are bounds for the jumps of the predictable part `A`.
* `IsCadlagFiniteVariation.isStronglyPredictable_variationProcess`: the total variation of a
  predictable process is predictable.

## References

* [J. Jacod and A. Shiryaev, *Limit Theorems for Stochastic Processes*][JacodShiryaev2003],
  chapter I
* [C. Dellacherie and P.-A. Meyer, *Probabilities and Potential*][DellacherieMeyer1978], chapter IV
* [C. Dellacherie and P.-A. Meyer, *Probabilities and Potential B*][DellacherieMeyer1982]
* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapter III

## Tags

predictable process, predictable stopping time, announcing sequence, local martingale, finite
variation, locally bounded process, MSC 60G07, MSC 60G44, MSC 60H05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {A B C M X Y : ℝ≥0 → Ω → ℝ} {H G : ℝ≥0 × Ω → ℝ} {τ : Ω → WithTop ℝ≥0}
  {I J : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ}

/-! ### Processes of finite variation -/

/-- **The integral of a process which differs from `0` at countably many times only**, against a
process of finite variation, is the sum `∑_{0 < s ≤ t} H_s ΔA_s`. -/
theorem IsIntegralOperator.ae_hasSum_of_countable [IsFiniteMeasure P] [𝓕.IsComplete P]
    (hI : IsIntegralOperator 𝓕 P A I) (hA : IsCadlagFiniteVariation 𝓕 A)
    (hH : StronglyMeasurable[𝓕.predictable] H) (hb : IsLocallyBounded 𝓕 P H)
    (hs : ∀ᵐ ω ∂P, {s | H (s, ω) ≠ 0}.Countable) : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      HasSum (fun s : Ioc 0 t ↦ H (s, ω) * (A s ω - leftProcess A (s, ω))) (I H t ω) := by
  filter_upwards [hI.ae_eq_setIntegral_vectorMeasure hA hH hb, hb.ae_isPathBounded, hs]
    with ω h1 h2 h3 t
  have hv := hA.boundedVariationOn_stopped (t + 1) ω
  have hc : IsCadlag fun s ↦ A (min s (t + 1)) ω :=
    (hA.cadlag ω).comp_of_monotone_of_continuous (fun _ _ h ↦ min_le_min h le_rfl)
      (continuous_id.min continuous_const)
  have hr (s : ℝ≥0) := continuousWithinAt_Ioi_iff_Ici.1 (hc.isRightContinuous s)
  rw [h1 (t + 1) t le_self_add]
  have hi : hv.vectorMeasure.IntegrableOn (fun s ↦ H (s, ω)) (Ioc 0 t) := by
    obtain ⟨c, hc⟩ := h2 t
    have hm : StronglyMeasurable fun s ↦ H (s, ω) :=
      (hH.mono 𝓕.predictable_le_prod).comp_measurable measurable_prodMk_right
    rw [VectorMeasure.IntegrableOn, VectorMeasure.Integrable,
      VectorMeasure.variation_restrict measurableSet_Ioc]
    exact Measure.integrableOn_of_bounded (measure_ne_top _ _) hm.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono hc)
  have h4 := hasSum_mul_singleton hi (h3.union (countable_leftJumpSet hv)) fun s _ h ↦ by
    rw [vectorMeasure_singleton_eq_jump hv hr]
    exact by_contra fun h' ↦ h (.inr (mem_leftJumpSet_iff.2 h'))
  rw [VectorMeasure.setIntegral_eq_zero_of_forall_eq_zero (t := Ioc 0 t \ _), sub_zero] at h4
  · refine h4.congr_fun fun s ↦ ?_
    rw [vectorMeasure_singleton_eq_jump hv hr, jump_eq_sub_leftLim]
    have h5 : (s : ℝ≥0) < t + 1 := s.2.2.trans_lt (lt_add_one t)
    rw [min_eq_left h5.le, leftProcess]
    congr 2
    have h6 := tendsto_nhdsLT_comp_min (hA.cadlag ω) (t + 1) s
    rw [ite_eq_left h5.le] at h6
    have : (𝓝[<] (s : ℝ≥0)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, s.2.1⟩
    exact ((leftLim_eq_of_tendsto (h6.congr fun r ↦ by rw [min_comm]))).symm
  · intro s hs
    exact by_contra fun h ↦ hs.2 (.inl h)

/-- A càdlàg path is continuous if and only if it has no jumps. -/
theorem continuous_iff_sub_leftLim_eq_zero {x : ℝ≥0 → ℝ} (hx : IsCadlag x) :
    Continuous x ↔ ∀ t, x t - leftLim x t = 0 := by
  refine ⟨fun h t ↦ ?_, fun h ↦ continuous_iff_continuousAt.2 fun t ↦
    continuousAt_iff_continuous_left'_right'.2 ⟨?_, hx.isRightContinuous t⟩⟩
  · rw [h.continuousWithinAt.leftLim_eq, sub_self]
  · have h1 := hx.tendsto_nhdsLT_leftLim t
    rwa [← sub_eq_zero.1 (h t)] at h1

/-- The data of the key lemma: `N = ∫ H dM`, and `B` is the sum of the jumps of `N`. -/
private structure IsJumpPart (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (M : ℝ≥0 → Ω → ℝ)
    (H : ℝ≥0 × Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) (J : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ) : Prop where
  predictable : StronglyMeasurable[𝓕.predictable] H
  locallyBounded : IsLocallyBounded 𝓕 P H
  countable : ∀ᵐ ω ∂P, {s | H (s, ω) ≠ 0}.Countable
  nonneg : ∀ᵐ ω ∂P, ∀ s, 0 ≤ H (s, ω) * (M s ω - leftProcess M (s, ω))
  adapted : StronglyAdapted 𝓕 B
  cadlag : ∀ ω, IsCadlag (B · ω)
  zero : ∀ᵐ ω ∂P, B 0 ω = 0
  isIntegralOperator : IsIntegralOperator 𝓕 P B J
  hasSum : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
    HasSum (fun s : Ioc 0 t ↦ H (s, ω) * (M s ω - leftProcess M (s, ω))) (B t ω - B 0 ω)

private lemma IsJumpPart.mul (h : IsJumpPart 𝓕 P M H B J)
    (hG : StronglyMeasurable[𝓕.predictable] G) (hGb : IsLocallyBounded 𝓕 P G) (h0 : ∀ z, 0 ≤ G z) :
    IsJumpPart 𝓕 P M (G * H) (J G) fun K ↦ J (K * G) where
  predictable := hG.mul h.predictable
  locallyBounded := hGb.mul h.locallyBounded
  countable := h.countable.mono fun ω hω ↦ hω.mono fun s hs ↦ right_ne_zero_of_mul hs
  nonneg := h.nonneg.mono fun ω hω s ↦ by
    rw [Pi.mul_apply, mul_assoc]
    exact mul_nonneg (h0 _) (hω s)
  adapted := h.isIntegralOperator.adapted G hG hGb
  cadlag := h.isIntegralOperator.cadlag G hG hGb
  zero := h.isIntegralOperator.zero_ae_eq hG hGb
  isIntegralOperator := h.isIntegralOperator.assoc hG hGb
  hasSum := by
    have h1 := h.isIntegralOperator.ae_hasSum_of_hasSum
      (a := fun s ω ↦ H (s, ω) * (M s ω - leftProcess M (s, ω))) h.hasSum hG hGb
    filter_upwards [h1, h.isIntegralOperator.zero_ae_eq hG hGb] with ω h1 h2 t
    rw [h2, sub_zero]
    exact (h1 t).congr_fun fun s ↦ mul_assoc _ _ _

section Key

variable [IsFiniteMeasure P] [𝓕.IsComplete P]

omit [IsFiniteMeasure P] [𝓕.IsComplete P] in
private lemma IsJumpPart.jump_ae_eq (h : IsJumpPart 𝓕 P M H B J) : ∀ᵐ ω ∂P, ∀ s, 0 < s →
    B s ω - leftProcess B (s, ω) = H (s, ω) * (M s ω - leftProcess M (s, ω)) := by
  filter_upwards [h.hasSum] with ω h1 s hs
  exact sub_leftLim_of_hasSum (w := fun s ↦ H (s, ω) * (M s ω - leftProcess M (s, ω))) h1 hs

omit [𝓕.IsComplete P] in
/-- If `N - B` is continuous, `B` has finite variation and `[N, N] = [B, N]`, then the bracket of
`N - B` is `0`. -/
private lemma covariation_sub_ae_eq_zero {N : ℝ≥0 → Ω → ℝ} (hI : IsIntegralOperator 𝓕 P N I)
    (hJ : IsIntegralOperator 𝓕 P B J) (hN : StronglyAdapted 𝓕 N) (hNc : ∀ ω, IsCadlag (N · ω))
    (hB : StronglyAdapted 𝓕 B) (hBc : ∀ ω, IsCadlag (B · ω))
    (hv : ∀ᵐ ω ∂P, LocallyBoundedVariationOn (B · ω) univ)
    (hc : ∀ᵐ ω ∂P, Continuous ((N + (-1 : ℝ) • B) · ω))
    (h : ∀ᵐ ω ∂P, ∀ t, covariation I I N N t ω = covariation J I B N t ω) : ∀ᵐ ω ∂P, ∀ t,
      covariation (fun K ↦ I K + (-1 : ℝ) • J K) (fun K ↦ I K + (-1 : ℝ) • J K)
        (N + (-1 : ℝ) • B) (N + (-1 : ℝ) • B) t ω = 0 := by
  have hK := hI.add (hJ.const_smul (-1))
  have hKa : StronglyAdapted 𝓕 (N + (-1 : ℝ) • B) := hN.add fun t ↦ (hB t).const_smul (-1 : ℝ)
  have hKc (ω : Ω) : IsCadlag ((N + (-1 : ℝ) • B) · ω) := (hNc ω).add ((hBc ω).const_smul (-1 : ℝ))
  filter_upwards [covariation_add_smul_ae_eq hK hI hJ hK hN hNc hB hBc hKa hKc,
    covariation_ae_eq_zero hJ hK hB hBc hv hKa hKc (hc.mono fun ω h t ↦ .inr h.continuousAt),
    covariation_add_smul_ae_eq hK hI hJ hI hN hNc hB hBc hN hNc, h] with ω e1 e2 e3 e4 t
  rw [e1, e2, covariation_comm, e3, e4]
  ring

omit [IsFiniteMeasure P] [𝓕.IsComplete P] in
private lemma IsJumpPart.ae_continuous (h : IsJumpPart 𝓕 P M H B J)
    (hI : IsIntegralOperator 𝓕 P M I) : ∀ᵐ ω ∂P, Continuous ((I H + (-1 : ℝ) • B) · ω) := by
  have hNc := hI.cadlag H h.predictable h.locallyBounded
  filter_upwards [h.jump_ae_eq, hI.jump_ae_eq h.predictable h.locallyBounded] with ω h1 h2
  refine (continuous_iff_sub_leftLim_eq_zero (x := ((I H + (-1 : ℝ) • B) · ω))
    ((hNc ω).add ((h.cadlag ω).const_smul (-1 : ℝ)))).2 fun t ↦ ?_
  rcases eq_or_ne t 0 with rfl | ht
  · rw [leftLim_eq_of_isBot fun _ ↦ zero_le, sub_self]
  replace ht := pos_iff_ne_zero.2 ht
  have h3 : leftLim ((I H + (-1 : ℝ) • B) · ω) t
      = leftLim (I H · ω) t + (-1 : ℝ) * leftLim (B · ω) t := by
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
    exact leftLim_eq_of_tendsto (((hNc ω).tendsto_nhdsLT_leftLim t).add
      (((h.cadlag ω).tendsto_nhdsLT_leftLim t).const_mul (-1)))
  have h4 := h1 t ht
  have h5 := h2 t
  simp only [leftProcess] at h4
  rw [h3]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination h5 - h4

private lemma IsJumpPart.covariation_self_ae_eq (h : IsJumpPart 𝓕 P M H B J)
    (hI : IsIntegralOperator 𝓕 P M I) (ha : StronglyAdapted 𝓕 M) (hc : ∀ ω, IsCadlag (M · ω)) :
    ∀ᵐ ω ∂P, ∀ t, covariation (fun K ↦ I (K * H)) (fun K ↦ I (K * H)) (I H) (I H) t ω
      = covariation J (fun K ↦ I (K * H)) B (I H) t ω := by
  have hN := hI.assoc h.predictable h.locallyBounded
  have hNa := hI.adapted H h.predictable h.locallyBounded
  have hNc := hI.cadlag H h.predictable h.locallyBounded
  obtain ⟨L, hL⟩ := exists_isIntegralOperator_covariation hI hI ha hc ha hc
  obtain ⟨V, hV, hMV⟩ := exists_isCadlagFiniteVariation_covariation hI hI ha hc ha hc
  have hLV : IsIntegralOperator 𝓕 P V L := (hL.iff_of_sub_zero).2 (hMV.mono fun ω h t ↦ by
    rw [h, h])
  have hHH := h.predictable.mul h.predictable
  have e7 := hLV.ae_hasSum_of_countable hV hHH (h.locallyBounded.mul h.locallyBounded)
    (h.countable.mono fun ω hω ↦ hω.mono fun s hs ↦ right_ne_zero_of_mul hs)
  have e5 := ae_hasSum_covariation_of_hasSum
    (a := fun s ω ↦ H (s, ω) * (M s ω - leftProcess M (s, ω))) h.isIntegralOperator hN h.adapted
    h.cadlag hNa hNc h.hasSum
  have e6 := covariation_integral_ae_eq hI hI hL ha hc ha hc h.predictable h.locallyBounded
    h.predictable h.locallyBounded
  filter_upwards [e5, e6, e7, hMV, jump_covariation_ae_eq hI hI ha hc ha hc,
    hI.jump_ae_eq h.predictable h.locallyBounded] with ω e5 e6 e7 e8 e9 e10 t
  rw [e6]
  refine (e7 t).unique ((e5 t).congr_fun fun s ↦ ?_)
  have h1 : leftProcess V (s, ω) = leftLim (covariation I I M M · ω) s := by
    rw [leftProcess, show (V · ω) = (covariation I I M M · ω) from funext fun r ↦ (e8 r).symm]
  have h2 := e9 s
  have h3 := e10 s
  rw [h1, ← e8 s, h2]
  simp only [leftProcess, Pi.mul_apply] at h3 ⊢
  rw [h3]
  ring

/-- The exponential of a continuous integrator with bracket `0`. -/
private lemma exp_ae_eq_of_covariation_eq_zero (hI : IsIntegralOperator 𝓕 P X I)
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω))
    (hc : ∀ᵐ ω ∂P, Continuous (X · ω)) (h0 : ∀ᵐ ω ∂P, ∀ t, covariation I I X X t ω = 0) :
    ∀ᵐ ω ∂P, ∀ t, Real.exp (X t ω)
      = Real.exp (X 0 ω) + I (leftProcess fun t ω ↦ Real.exp (X t ω)) t ω := by
  obtain ⟨L, hL⟩ := exists_isIntegralOperator_covariationContinuousPart hI hI hX hXc hX hXc
  obtain ⟨J, hJ⟩ := (isIntegrator_const (𝓕 := 𝓕) (P := P) (ξ := fun _ ↦ 0)
    stronglyMeasurable_const).exists_isIntegralOperator
  have hz : ∀ᵐ ω ∂P, ∀ s, X s ω - leftProcess X (s, ω) = 0 := hc.mono fun ω h s ↦
    sub_eq_zero.2 h.continuousWithinAt.leftLim_eq.symm
  have hea : StronglyAdapted 𝓕 fun t ω ↦ Real.exp (X t ω) := fun t ↦
    Real.continuous_exp.comp_stronglyMeasurable (hX t)
  have hec (ω : Ω) : IsCadlag fun t ↦ Real.exp (X t ω) :=
    (hXc ω).continuous_comp Real.continuous_exp
  have hG := stronglyMeasurable_leftProcess hea hec
  have hGb := isLocallyBounded_leftProcess (P := P) hea hec
  have h1 : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, HasSum (fun _ : Ioc 0 t ↦ (0 : ℝ))
      (covariationContinuousPart I I X X t ω - covariationContinuousPart I I X X 0 ω) := by
    filter_upwards [hz, h0] with ω h1 h2 t
    simp only [covariationContinuousPart, h1, h2, mul_zero, tsum_zero, sub_zero]
    exact hasSum_zero
  filter_upwards [exp_ae_eq_add_integral hI hX hXc hL hJ (hz.mono fun ω h t ↦ by
      simp only [h, Real.exp_zero, sub_self]
      exact hasSum_zero),
    hL.ae_hasSum_of_hasSum (a := fun _ _ ↦ 0) h1 hG hGb,
    hJ.ae_hasSum_of_hasSum (a := fun _ _ ↦ 0) (ae_of_all _ fun ω t ↦ by
      rw [sub_self]
      exact hasSum_zero) hG hGb] with ω e1 e2 e3 t
  have e4 := e2 t
  have e5 := e3 t
  simp only [mul_zero] at e4 e5
  rw [e1, ← hasSum_zero.unique e4, ← hasSum_zero.unique e5]
  ring

omit [IsFiniteMeasure P] [𝓕.IsComplete P] in
private lemma IsJumpPart.ae_nonneg (h : IsJumpPart 𝓕 P M H B J) : ∀ᵐ ω ∂P, ∀ t, 0 ≤ B t ω := by
  filter_upwards [h.nonneg, h.hasSum, h.zero] with ω h1 h2 h3 t
  have h4 := HasSum.nonneg (fun s : Ioc 0 t ↦ h1 s) (h2 t)
  rwa [h3, sub_zero] at h4

private lemma IsJumpPart.lintegral_exp_le (h : IsJumpPart 𝓕 P M H B J)
    (hI : IsIntegralOperator 𝓕 P M I) (hM : IsLocalMartingale M 𝓕 P) (ha : StronglyAdapted 𝓕 M)
    (hc : ∀ ω, IsCadlag (M · ω)) (t : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (I H t ω - B t ω)) ∂P ≤ P univ := by
  have hN := hI.assoc h.predictable h.locallyBounded
  have hNa := hI.adapted H h.predictable h.locallyBounded
  have hNc := hI.cadlag H h.predictable h.locallyBounded
  set X : ℝ≥0 → Ω → ℝ := I H + (-1 : ℝ) • B with hXdef
  have hXa : StronglyAdapted 𝓕 X := hNa.add fun t ↦ (h.adapted t).const_smul (-1 : ℝ)
  have hXc (ω : Ω) : IsCadlag (X · ω) := (hNc ω).add ((h.cadlag ω).const_smul (-1 : ℝ))
  have hv : ∀ᵐ ω ∂P, LocallyBoundedVariationOn (B · ω) univ :=
    h.hasSum.mono fun ω h ↦ locallyBoundedVariationOn_of_hasSum
      (w := fun s ↦ H (s, ω) * (M s ω - leftProcess M (s, ω))) h
  have hcont := h.ae_continuous hI
  have hexp := exp_ae_eq_of_covariation_eq_zero (hN.add (h.isIntegralOperator.const_smul (-1)))
    hXa hXc hcont (covariation_sub_ae_eq_zero hN h.isIntegralOperator hNa hNc h.adapted h.cadlag hv
      hcont (h.covariation_self_ae_eq hI ha hc))
  set G := leftProcess fun t ω ↦ Real.exp (X t ω) with hGdef
  have hea : StronglyAdapted 𝓕 fun t ω ↦ Real.exp (X t ω) := fun t ↦
    Real.continuous_exp.comp_stronglyMeasurable (hXa t)
  have hec (ω : Ω) : IsCadlag fun t ↦ Real.exp (X t ω) :=
    (hXc ω).continuous_comp Real.continuous_exp
  have hG := stronglyMeasurable_leftProcess hea hec
  have hGb := isLocallyBounded_leftProcess (P := P) hea hec
  have hG0 (z : ℝ≥0 × Ω) : 0 ≤ G z := by
    rw [hGdef, leftProcess_comp hXc Real.continuous_exp]
    exact (Real.exp_pos _).le
  have hpair := h.mul hG hGb hG0
  have hGH := hG.mul h.predictable
  have hGHb := hGb.mul h.locallyBounded
  have hle : ∀ᵐ ω ∂P, ∀ t, Real.exp (I H t ω - B t ω) ≤ 1 + I (G * H) t ω := by
    filter_upwards [hexp, hpair.ae_nonneg, h.zero, hI.zero_ae_eq h.predictable h.locallyBounded]
      with ω h1 h2 h3 h4 t
    have h5 := h1 t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h3, h4, mul_zero, add_zero,
      Real.exp_zero] at h5
    rw [sub_eq_add_neg, ← neg_one_mul, h5]
    linarith [h2 t]
  have hL : Supermartingale (I (G * H)) 𝓕 P := supermartingale_of_isLocalMartingale_of_le
    (hI.isLocalMartingale hM hGH hGHb) (hI.adapted _ hGH hGHb) (hI.zero_ae_eq hGH hGHb) (b := -1)
    (hle.mono fun ω h t ↦ by linarith [h t, Real.exp_pos (I H t ω - B t ω)])
  have hi : Integrable (fun ω ↦ 1 + I (G * H) t ω) P := (integrable_const _).add (hL.integrable t)
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (I H t ω - B t ω)) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (1 + I (G * H) t ω) ∂P :=
        lintegral_mono_ae (hle.mono fun ω h ↦ ENNReal.ofReal_le_ofReal (h t))
    _ = ENNReal.ofReal (∫ ω, (1 + I (G * H) t ω) ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hi (hle.mono fun ω h ↦
          (Real.exp_pos _).le.trans (h t))).symm
    _ ≤ ENNReal.ofReal (P.real univ) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_add (integrable_const _) (hL.integrable t), integral_const, smul_eq_mul,
          mul_one]
        linarith [hL.integral_nonpos_of_bot (hI.zero_ae_eq hGH hGHb) t]
    _ = P univ := ENNReal.ofReal_toReal (measure_ne_top _ _)

private lemma IsJumpPart.integral_le (h : IsJumpPart 𝓕 P M H B J)
    (hI : IsIntegralOperator 𝓕 P M I) (hM : IsLocalMartingale M 𝓕 P) (ha : StronglyAdapted 𝓕 M)
    (hc : ∀ ω, IsCadlag (M · ω)) : ∀ᵐ ω ∂P, ∀ t, I H t ω ≤ B t ω := by
  have hHa := hI.adapted H h.predictable h.locallyBounded
  have h1 (t : ℝ≥0) : ∀ᵐ ω ∂P, I H t ω ≤ B t ω := by
    have hone : StronglyMeasurable[𝓕.predictable] (1 : ℝ≥0 × Ω → ℝ) := stronglyMeasurable_const
    have honeb : IsLocallyBounded 𝓕 P (1 : ℝ≥0 × Ω → ℝ) :=
      isLocallyBounded_of_bounded (c := 1) fun _ ↦ by simp
    have hzero : StronglyMeasurable[𝓕.predictable] (0 : ℝ≥0 × Ω → ℝ) := stronglyMeasurable_const
    have hzerob : IsLocallyBounded 𝓕 P (0 : ℝ≥0 × Ω → ℝ) :=
      isLocallyBounded_of_bounded (c := 0) fun _ ↦ by simp
    -- the estimate for the multiples `n H`
    have h2 (n : ℕ) : ∫⁻ ω, ENNReal.ofReal (Real.exp (n * (I H t ω - B t ω))) ∂P ≤ P univ := by
      have h3 := (h.mul (G := fun _ ↦ (n : ℝ)) stronglyMeasurable_const
        (isLocallyBounded_of_bounded (c := n) fun _ ↦ by simp)
          fun _ ↦ n.cast_nonneg).lintegral_exp_le hI hM ha hc t
      refine (lintegral_congr_ae ?_).trans_le h3
      have e1 : (fun _ ↦ (n : ℝ)) * H = 0 + (n : ℝ) • H := by
        ext z
        simp
      have e2 : (fun _ : ℝ≥0 × Ω ↦ (n : ℝ)) = 0 + (n : ℝ) • 1 := by
        ext z
        simp
      filter_upwards [hI.add_smul n 0 H hzero hzerob h.predictable h.locallyBounded,
        hI.zero_integrand_ae_eq, h.isIntegralOperator.add_smul n 0 1 hzero hzerob hone honeb,
        h.isIntegralOperator.zero_integrand_ae_eq, h.isIntegralOperator.one_ae_eq, h.zero]
        with ω h4 h5 h6 h7 h8 h9
      rw [e1, e2, h4, h5, h6, h7, h8, h9]
      ring_nf
    have hm : Measurable fun ω ↦ I H t ω - B t ω :=
      ((hHa t).mono (𝓕.le t)).measurable.sub ((h.adapted t).mono (𝓕.le t)).measurable
    have hm' (n : ℕ) : Measurable fun ω ↦ ENNReal.ofReal (Real.exp (n * (I H t ω - B t ω))) :=
      (Real.measurable_exp.comp (hm.const_mul _)).ennreal_ofReal
    have h3 : ∫⁻ ω, liminf (fun n : ℕ ↦
        ENNReal.ofReal (Real.exp (n * (I H t ω - B t ω)))) atTop ∂P ≤ P univ :=
      (lintegral_liminf_le hm').trans (liminf_le_of_le (by isBoundedDefault) fun b hb ↦
        let ⟨n, hn⟩ := hb.exists
        hn.trans (h2 n))
    filter_upwards [ae_lt_top (.liminf hm') (h3.trans_lt (measure_lt_top _ _)).ne] with ω h4
    by_contra! h5
    refine h4.ne (Tendsto.liminf_eq ?_)
    exact ENNReal.tendsto_ofReal_atTop.comp (Real.tendsto_exp_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 h5)))
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  filter_upwards [(ae_ball_iff hDc).2 fun t _ ↦ h1 t] with ω h2 t
  exact sub_nonneg.1 (nonneg_of_isRightContinuous_of_dense (x := fun t ↦ B t ω - I H t ω)
    ((h.cadlag ω).sub (hI.cadlag H h.predictable h.locallyBounded ω)).isRightContinuous hD
    (fun t ht ↦ sub_nonneg.2 (h2 t ht)) t)

/-- **The key lemma**: a local martingale has no jumps of one sign at the times at which a
predictable process with countable sections differs from `0`. -/
private lemma IsJumpPart.ae_eq_zero (h : IsJumpPart 𝓕 P M H B J)
    (hI : IsIntegralOperator 𝓕 P M I) (hM : IsLocalMartingale M 𝓕 P) (ha : StronglyAdapted 𝓕 M)
    (hc : ∀ ω, IsCadlag (M · ω)) :
    ∀ᵐ ω ∂P, ∀ s, H (s, ω) * (M s ω - leftProcess M (s, ω)) = 0 := by
  have hN := hI.assoc h.predictable h.locallyBounded
  have hNa := hI.adapted H h.predictable h.locallyBounded
  have hNc := hI.cadlag H h.predictable h.locallyBounded
  have hNz := hI.zero_ae_eq h.predictable h.locallyBounded
  set E : ℝ≥0 → Ω → ℝ := I H + (-1 : ℝ) • B with hE
  have hEa : StronglyAdapted 𝓕 E := hNa.add fun t ↦ (h.adapted t).const_smul (-1 : ℝ)
  have hEc (ω : Ω) : IsCadlag (E · ω) := (hNc ω).add ((h.cadlag ω).const_smul (-1 : ℝ))
  have hEcont := h.ae_continuous hI
  have hK := hN.add (h.isIntegralOperator.const_smul (-1))
  -- `E` is decreasing
  have hanti : ∀ᵐ ω ∂P, Antitone (E · ω) := by
    obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
    have h1 (s : ℝ≥0) : ∀ᵐ ω ∂P, ∀ t, s ≤ t → E t ω ≤ E s ω := by
      have hη : Measurable[𝓕 s] fun _ : Ω ↦ (1 : ℝ) := measurable_const
      have h2 := hN.afterTime_ae_eq (P := P) hη
      have h3 := h.isIntegralOperator.afterTime_ae_eq (P := P) hη
      have h4 := (h.mul h2.1 (isLocallyBounded_afterTime hη) fun z ↦
        indicator_nonneg (fun _ _ ↦ zero_le_one) _).integral_le hI hM ha hc
      filter_upwards [h2.2, h3.2, h4] with ω h5 h6 h7 t hst
      have h8 := h7 t
      rw [h5, h6, min_eq_left hst] at h8
      simp only [hE, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    filter_upwards [(ae_ball_iff hDc).2 fun s _ ↦ h1 s, hEcont] with ω h2 h3 s t hst
    have h4 := nonneg_of_isRightContinuous_of_dense (x := fun s ↦ E s ω - E (max s t) ω)
      (h3.sub (h3.comp (continuous_id.max continuous_const))).isRightContinuous hD
      (fun s hs ↦ sub_nonneg.2 (h2 s hs _ (le_max_left _ _))) s
    rw [max_eq_right hst] at h4
    exact sub_nonneg.1 h4
  obtain ⟨C, hCa, hC, hEC⟩ := exists_stronglyAdapted_forall_of_ae (P := P) hEa
    (p := fun a ↦ Continuous a ∧ a 0 = 0 ∧ LocallyBoundedVariationOn a univ) (c := fun _ ↦ 0)
    ⟨continuous_const, rfl, (monotone_const.monotoneOn _).locallyBoundedVariationOn⟩ (by
      filter_upwards [hanti, hEcont, h.zero, hNz] with ω h1 h2 h3 h4
      refine ⟨h2, by simp [hE, h3, h4], ?_⟩
      have h5 := locallyBoundedVariationOn_sub
        ((monotone_const (c := (0 : ℝ))).monotoneOn univ).locallyBoundedVariationOn
        (h1.neg.monotoneOn univ).locallyBoundedVariationOn
      exact (funext fun t ↦ by simp : (fun t ↦ (0 : ℝ) - (-(E · ω)) t) = (E · ω)) ▸ h5)
  have hCv : IsCadlagFiniteVariation 𝓕 C := ⟨hCa, fun ω ↦ (hC ω).1.isCadlag, fun ω ↦ (hC ω).2.1,
    fun ω ↦ (hC ω).2.2⟩
  have hKC : IsIntegralOperator 𝓕 P C fun K ↦ I (K * H) + (-1 : ℝ) • J K :=
    hK.iff_of_sub_zero.2 (hEC.mono fun ω h t ↦ congrArg₂ (· - ·) (h t) (h 0))
  -- `E` lives on the set `{H ≠ 0}`
  set S : Set (ℝ≥0 × Ω) := {z | H z ≠ 0} with hS
  have hSm : MeasurableSet[𝓕.predictable] S :=
    h.predictable.measurable (measurableSet_singleton 0).compl
  set G : ℝ≥0 × Ω → ℝ := S.indicator 1 with hG
  have hGm : StronglyMeasurable[𝓕.predictable] G := stronglyMeasurable_one.indicator hSm
  have hG0 (z : ℝ≥0 × Ω) : 0 ≤ G z := indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hGb : IsLocallyBounded 𝓕 P G := isLocallyBounded_of_bounded (c := 1) fun z ↦ by
    rw [abs_of_nonneg (hG0 z)]
    exact indicator_le_self' (fun _ _ ↦ zero_le_one) _
  have hGH : G * H = H := by
    ext z
    by_cases hz : H z = 0 <;> simp [hG, hS, hz]
  have hpair := h.mul hGm hGb hG0
  have h1 := hKC.ae_hasSum_of_countable hCv hGm hGb (h.countable.mono fun ω hω ↦ hω.mono fun s hs ↦
    show H (s, ω) ≠ 0 from fun h0 ↦ hs (by simp [hG, hS, h0]))
  have hEz : ∀ᵐ ω ∂P, ∀ t, I H t ω = B t ω := by
    filter_upwards [h1, h.hasSum, hpair.hasSum, h.zero, hpair.zero] with ω e1 e2 e3 e4 e5 t
    rw [hGH] at e3
    have e6 := (e2 t).unique (e3 t)
    have e7 := (e1 t).unique (hasSum_zero.congr_fun fun s ↦ by
      rw [leftProcess, (hC ω).1.continuousWithinAt.leftLim_eq, sub_self, mul_zero])
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hGH] at e7
    rw [e4, e5] at e6
    linarith
  have hsup : Supermartingale (I H) 𝓕 P := supermartingale_of_isLocalMartingale_of_le
    (hI.isLocalMartingale hM h.predictable h.locallyBounded) hNa hNz (b := 0) (by
      filter_upwards [hEz, h.ae_nonneg] with ω h1 h2 t
      exact (h2 t).trans_eq (h1 t).symm)
  have hz (t : ℝ≥0) : ∀ᵐ ω ∂P, B t ω = 0 := by
    filter_upwards [hEz, hsup.ae_eq_zero_of_nonneg hNz (t := t) (by
      filter_upwards [hEz, h.ae_nonneg] with ω h1 h2
      exact (h2 t).trans_eq (h1 t).symm)] with ω h1 h2
    rw [← h1, h2]
    rfl
  filter_upwards [ae_all_iff.2 fun n : ℕ ↦ hz n, h.hasSum, h.zero, h.nonneg] with ω h1 h2 h3 h4 s
  rcases eq_or_ne s 0 with rfl | hs
  · rw [leftProcess_zero, sub_self, mul_zero]
  obtain ⟨n, hn⟩ := exists_nat_ge s
  have h5 := h2 n
  rw [h1, h3, sub_zero] at h5
  exact congrFun ((hasSum_zero_iff_of_nonneg (f := fun s : Ioc 0 (n : ℝ≥0) ↦
    H (s, ω) * (M s ω - leftProcess M (s, ω))) fun s ↦ h4 s).1 h5) ⟨s, pos_iff_ne_zero.2 hs, hn⟩

/-- **A predictable càdlàg local martingale is continuous**, for a finite measure and a complete
filtration. -/
theorem ae_continuous_of_isLocalMartingale_of_isStronglyPredictable
    (hM : IsLocalMartingale M 𝓕 P) (hc : ∀ ω, IsCadlag (M · ω))
    (hp : IsStronglyPredictable 𝓕 M) : ∀ᵐ ω ∂P, Continuous (M · ω) := by
  have ha := hp.stronglyAdapted
  obtain ⟨I, hI⟩ := (isIntegrator_of_isLocalMartingale hM ha hc).exists_isIntegralOperator
  -- the jumps, cut off at `1`
  set φ : ℝ → ℝ := fun y ↦ max (-1) (min y 1) with hφ
  have hφc : Continuous φ := continuous_const.max (continuous_id.min continuous_const)
  have hφ1 (y : ℝ) : |φ y| ≤ 1 :=
    abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have hφ2 (y : ℝ) : 0 ≤ φ y * y ∧ φ y * y ≤ y ^ 2 ∧ (φ y * y = 0 → y = 0) := by
    simp only [hφ]
    rcases le_total y 1 with h1 | h1 <;> rcases le_total (-1) y with h2 | h2
    · rw [min_eq_left h1, max_eq_right h2]
      exact ⟨mul_self_nonneg y, (sq y).ge, fun h ↦ mul_self_eq_zero.1 h⟩
    · rw [min_eq_left h1, max_eq_left h2]
      exact ⟨by linarith, by nlinarith, fun h ↦ by linarith⟩
    · rw [min_eq_right h1, max_eq_right (by norm_num)]
      exact ⟨by linarith, by nlinarith, fun h ↦ by linarith⟩
    · linarith
  obtain ⟨B, hB, hBs⟩ := exists_isCadlagFiniteVariation_jumpSum hI ha hc
    (g := fun y ↦ φ y * y) (hφc.measurable.mul measurable_id)
    (Asymptotics.IsBigO.of_bound 1 (.of_forall fun y ↦ by
      rw [one_mul, Real.norm_of_nonneg (hφ2 y).1, Real.norm_of_nonneg (sq_nonneg y)]
      exact (hφ2 y).2.1))
  obtain ⟨J, hJ⟩ := hB.isIntegrator (P := P) |>.exists_isIntegralOperator
  have h : IsJumpPart 𝓕 P M (fun z ↦ φ (uncurry M z - leftProcess M z)) B J := by
    refine ⟨hφc.comp_stronglyMeasurable
      (StronglyMeasurable.sub (f := uncurry M) hp (stronglyMeasurable_leftProcess ha hc)),
      isLocallyBounded_of_bounded fun z ↦ hφ1 _, .of_forall fun ω ↦
        (countable_leftJumpSet_of_isCadlag (hc ω)).mono fun s hs ↦ ?_,
      .of_forall fun ω s ↦ (hφ2 _).1, hB.adapted, hB.cadlag, .of_forall hB.zero, hJ, ?_⟩
    · rw [mem_leftJumpSet_iff, jump_eq_sub_leftLim]
      intro h0
      refine hs ?_
      simp only [uncurry_apply_pair, leftProcess, h0, hφ]
      norm_num
    · filter_upwards [hBs] with ω h1 t
      rw [hB.zero, sub_zero]
      exact h1 t
  filter_upwards [h.ae_eq_zero hI hM ha hc] with ω h1
  exact (continuous_iff_sub_leftLim_eq_zero (hc ω)).2 fun t ↦ (hφ2 _).2.2 (h1 t)

omit [𝓕.IsComplete P] in
/-- **A local martingale from `0` with quadratic variation `0` is `0`**, up to
indistinguishability. -/
theorem ae_eq_zero_of_covariation_self_ae_eq_zero (hI : IsIntegralOperator 𝓕 P M I)
    (hM : IsLocalMartingale M 𝓕 P) (ha : StronglyAdapted 𝓕 M) (hc : ∀ ω, IsCadlag (M · ω))
    (h0 : ∀ᵐ ω ∂P, M 0 ω = 0) (h : ∀ᵐ ω ∂P, ∀ t, covariation I I M M t ω = 0) :
    ∀ᵐ ω ∂P, ∀ t, M t ω = 0 := by
  have hG := stronglyMeasurable_leftProcess ha hc
  have hGb := isLocallyBounded_leftProcess (P := P) ha hc
  have hcont : ∀ᵐ ω ∂P, Continuous (M · ω) := by
    filter_upwards [h, jump_covariation_ae_eq hI hI ha hc ha hc] with ω h1 h2
    refine (continuous_iff_sub_leftLim_eq_zero (hc ω)).2 fun t ↦ mul_self_eq_zero.1 ?_
    rw [← h2 t, funext h1, h1 t, continuous_const.continuousWithinAt.leftLim_eq, sub_self]
  have h1 : ∀ᵐ ω ∂P, ∀ t, M t ω ^ 2 = 2 * I (leftProcess M) t ω := by
    filter_upwards [h, h0] with ω h h0 t
    have h2 := h t
    rw [covariation, h0] at h2
    linarith
  have hsup : Supermartingale (I (leftProcess M)) 𝓕 P := supermartingale_of_isLocalMartingale_of_le
    (hI.isLocalMartingale hM hG hGb) (hI.adapted _ hG hGb) (hI.zero_ae_eq hG hGb) (b := 0)
    (h1.mono fun ω h t ↦ by linarith [h t, sq_nonneg (M t ω)])
  have h2 (t : ℝ≥0) : M t =ᵐ[P] 0 := by
    filter_upwards [h1, hsup.ae_eq_zero_of_nonneg (hI.zero_ae_eq hG hGb) (t := t)
      (h1.mono fun ω h ↦ show 0 ≤ I (leftProcess M) t ω by linarith [h t, sq_nonneg (M t ω)])]
      with ω h3 h4
    have h5 := h3 t
    rw [h4, Pi.zero_apply, mul_zero] at h5
    exact pow_eq_zero_iff two_ne_zero |>.1 h5
  exact indistinguishable_of_modification (Y := fun _ _ ↦ 0) hcont
    (.of_forall fun _ ↦ continuous_const) h2

/-- **A predictable local martingale of finite variation is constant**: if it starts at `0`, it is
`0` up to indistinguishability. -/
theorem ae_eq_zero_of_isLocalMartingale_of_isStronglyPredictable
    (hM : IsLocalMartingale M 𝓕 P) (hp : IsStronglyPredictable 𝓕 M)
    (hv : IsCadlagFiniteVariation 𝓕 M) : ∀ᵐ ω ∂P, ∀ t, M t ω = 0 := by
  obtain ⟨I, hI⟩ := (hv.isIntegrator (P := P)).exists_isIntegralOperator
  exact ae_eq_zero_of_covariation_self_ae_eq_zero hI hM hv.adapted hv.cadlag (.of_forall hv.zero)
    (covariation_ae_eq_zero hI hI hv.adapted hv.cadlag (.of_forall hv.boundedVariation) hv.adapted
      hv.cadlag ((ae_continuous_of_isLocalMartingale_of_isStronglyPredictable hM hv.cadlag hp).mono
        fun ω h t ↦ .inl h.continuousAt))

end Key

/-! ### Predictable times -/

section PredictableTime

/-- `1 / (1 + s)`, with the value `0` at `∞`. -/
private noncomputable def decay (s : WithTop ℝ≥0) : ℝ :=
  if s = ⊤ then 0 else (1 + (s.untopA : ℝ))⁻¹

private lemma decay_coe (t : ℝ≥0) : decay t = (1 + (t : ℝ))⁻¹ := ite_eq_right WithTop.coe_ne_top

private lemma decay_top : decay ⊤ = 0 := ite_eq_left rfl

private lemma decay_strictAnti : StrictAnti decay := fun s t h ↦ by
  lift s to ℝ≥0 using h.ne_top
  have hs : (0 : ℝ) < 1 + (s : ℝ) := by positivity
  induction t with
  | top =>
    rw [decay_top, decay_coe]
    exact inv_pos.2 hs
  | coe t =>
    rw [decay_coe, decay_coe]
    exact inv_strictAnti₀ hs (by simpa using WithTop.coe_lt_coe.1 h)

private lemma decay_nonneg (s : WithTop ℝ≥0) : 0 ≤ decay s :=
  decay_top.symm.trans_le (decay_strictAnti.antitone le_top)

private lemma decay_le_one (s : WithTop ℝ≥0) : decay s ≤ 1 := by
  refine (decay_strictAnti.antitone (zero_le (a := s))).trans_eq ?_
  exact (decay_coe 0).trans (by simp)

private lemma measurable_decay : Measurable decay := decay_strictAnti.antitone.measurable

private lemma integrable_decay [IsFiniteMeasure P] (hτ : Measurable τ) :
    Integrable (fun ω ↦ decay (τ ω)) P :=
  .of_bound (measurable_decay.comp hτ).aestronglyMeasurable 1 (.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (decay_nonneg _)]
    exact decay_le_one _)

private lemma continuous_decay : Continuous decay := continuous_iff_continuousAt.2 fun s ↦ by
  induction s with
  | top =>
    refine tendsto_order.2 ⟨fun a ha ↦ .of_forall fun s ↦
      (ha.trans_eq decay_top).trans_le (decay_nonneg s), fun a ha ↦ ?_⟩
    rw [decay_top] at ha
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt ha
    filter_upwards [lt_mem_nhds (WithTop.coe_lt_top (n : ℝ≥0))] with s hs
    refine (decay_strictAnti hs).trans ?_
    rw [decay_coe]
    simpa [add_comm] using hn
  | coe t =>
    rw [ContinuousAt, WithTop.nhds_coe, tendsto_map'_iff]
    have h1 : Continuous fun t : ℝ≥0 ↦ (1 + (t : ℝ))⁻¹ :=
      (continuous_const.add NNReal.continuous_coe).inv₀ fun t ↦
        (add_pos_of_pos_of_nonneg one_pos t.2).ne'
    rw [decay_coe]
    exact (h1.tendsto t).congr fun u ↦ (decay_coe u).symm

/-- The martingale of the conditional expectations of `1 / (1 + τ)`. -/
private lemma exists_martingale_decay [IsFiniteMeasure P] [𝓕.IsComplete P] [𝓕.IsRightContinuous]
    (hτ : IsStoppingTime 𝓕 τ) : ∃ U : ℝ≥0 → Ω → ℝ, StronglyAdapted 𝓕 U ∧
      (∀ ω, IsCadlag (U · ω)) ∧ Martingale U 𝓕 P ∧
      (∫ ω, U 0 ω ∂P = ∫ ω, decay (τ ω) ∂P) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (if τ ω ≤ t then decay (τ ω) else 0) ≤ U t ω ∧
        U t ω ≤ decay (min (τ ω) t) := by
  set ξ : Ω → ℝ := fun ω ↦ decay (τ ω) with hξ
  have hξi : Integrable ξ P := integrable_decay hτ.measurable'
  have hN₀ : Martingale (fun t ↦ P[ξ | 𝓕 t]) 𝓕 P := martingale_condExp ξ 𝓕 P
  set U := cadlagModifReal fun t ↦ P[ξ | 𝓕 t] with hU
  have hUe (t : ℝ≥0) : U t =ᵐ[P] P[ξ | 𝓕 t] := hN₀.cadlagModifReal_ae_eq t
  have hUc (ω : Ω) : IsCadlag (U · ω) := isCadlag_cadlagModifReal ω
  have hUa : StronglyAdapted 𝓕 U := stronglyAdapted_cadlagModifReal hN₀.isRealQuasimartingale
  refine ⟨U, hUa, hUc, ⟨hUa, fun s t hst ↦ ?_⟩, ?_, ?_⟩
  · exact (condExp_congr_ae (hUe t)).trans ((hN₀.2 s t hst).trans (hUe s).symm)
  · rw [integral_congr_ae (hUe 0), integral_condExp (𝓕.le 0)]
  · have hD (t : ℝ≥0) : StronglyMeasurable[𝓕 t] fun ω ↦ decay (min (τ ω) t) :=
      (measurable_decay.comp ((hτ.min_const t).measurable_of_le fun _ ↦
        min_le_right _ _)).stronglyMeasurable
    have hDi (t : ℝ≥0) : Integrable (fun ω ↦ decay (min (τ ω) t)) P :=
      integrable_decay (hτ.min_const t).measurable'
    have hL (t : ℝ≥0) : (fun ω ↦ if τ ω ≤ t then decay (τ ω) else 0)
        = {ω | τ ω ≤ t}.indicator fun ω ↦ decay (min (τ ω) t) := by
      ext ω
      by_cases h : τ ω ≤ t
      · rw [indicator_of_mem h, ite_eq_left h, min_eq_left h]
      · rw [indicator_of_notMem h, ite_eq_right h]
    have h1 (t : ℝ≥0) : ∀ᵐ ω ∂P, (if τ ω ≤ t then decay (τ ω) else 0) ≤ U t ω ∧
        U t ω ≤ decay (min (τ ω) t) := by
      have h2 : P[ξ | 𝓕 t] ≤ᵐ[P] fun ω ↦ decay (min (τ ω) t) := by
        have := condExp_mono (m := 𝓕 t) hξi (hDi t) (.of_forall fun ω ↦
          decay_strictAnti.antitone (min_le_left (τ ω) t))
        rwa [condExp_of_stronglyMeasurable (𝓕.le t) (hD t) (hDi t)] at this
      have h3 : (fun ω ↦ if τ ω ≤ t then decay (τ ω) else 0) ≤ᵐ[P] P[ξ | 𝓕 t] := by
        have hm : StronglyMeasurable[𝓕 t] fun ω ↦ if τ ω ≤ t then decay (τ ω) else 0 := by
          rw [hL]
          exact (hD t).indicator (hτ t)
        have hi : Integrable (fun ω ↦ if τ ω ≤ t then decay (τ ω) else 0) P := by
          rw [hL]
          exact (hDi t).indicator (𝓕.le t _ (hτ t))
        have := condExp_mono (m := 𝓕 t) hi hξi (.of_forall fun ω ↦ by
          dsimp only
          split_ifs
          exacts [le_rfl, decay_nonneg _])
        rwa [condExp_of_stronglyMeasurable (𝓕.le t) hm hi] at this
      filter_upwards [h2, h3, hUe t] with ω h4 h5 h6
      rw [h6]
      exact ⟨h5, h4⟩
    obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
    filter_upwards [(ae_ball_iff hDc).2 fun t _ ↦ h1 t] with ω h2 t
    have hr1 : IsRightContinuous fun t : ℝ≥0 ↦ if τ ω ≤ t then decay (τ ω) else 0 := fun t ↦ by
      have h3 := ((isCadlag_ite_le (τ ω)).isRightContinuous t).const_mul (decay (τ ω))
      simpa only [mul_ite, mul_one, mul_zero] using h3
    have hr2 : IsRightContinuous fun t : ℝ≥0 ↦ decay (min (τ ω) t) := fun t ↦
      (continuous_decay.comp (continuous_const.min
        WithTop.continuous_coe)).continuousAt.continuousWithinAt
    exact ⟨sub_nonneg.1 (nonneg_of_isRightContinuous_of_dense (x := fun t ↦ U t ω - _)
      ((hUc ω).isRightContinuous.sub hr1) hDd (fun t ht ↦ sub_nonneg.2 (h2 t ht).1) t),
      sub_nonneg.1 (nonneg_of_isRightContinuous_of_dense (x := fun t ↦ _ - U t ω)
      (hr2.sub (hUc ω).isRightContinuous) hDd (fun t ht ↦ sub_nonneg.2 (h2 t ht).2) t)⟩

section Key

variable [IsFiniteMeasure P] [𝓕.IsComplete P]

/-- **A local martingale does not jump upwards at a predictable time.** Let the graph of the
stopping time `τ > 0` be predictable. If the jump of `M` at `τ` is almost surely nonnegative, then
it is almost surely `0`. -/
private lemma ae_jump_eq_zero_of_nonneg (hτ : IsStoppingTime 𝓕 τ) (h0 : ∀ ω, 0 < τ ω)
    (hg : MeasurableSet[𝓕.predictable] {z : ℝ≥0 × Ω | (z.1 : WithTop ℝ≥0) = τ z.2})
    (hM : IsLocalMartingale M 𝓕 P) (ha : StronglyAdapted 𝓕 M) (hc : ∀ ω, IsCadlag (M · ω))
    (h : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t = τ ω → 0 ≤ M t ω - leftProcess M (t, ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t = τ ω → M t ω = leftProcess M (t, ω) := by
  obtain ⟨I, hI⟩ := (isIntegrator_of_isLocalMartingale hM ha hc).exists_isIntegralOperator
  -- the indicator process of `[τ, ∞)`
  set A : ℝ≥0 → Ω → ℝ := fun t ω ↦ if τ ω ≤ t then 1 else 0 with hA
  have hAa : StronglyAdapted 𝓕 A := fun t ↦
    (stronglyMeasurable_const (b := (1 : ℝ))).ite (hτ t) stronglyMeasurable_const
  have hAv : IsCadlagFiniteVariation 𝓕 A := by
    refine isCadlagFiniteVariation_of_single_jump hAa
      (a := fun ω ↦ if τ ω = ⊤ then 1 else (τ ω).untopA) (c := fun ω ↦ if τ ω = ⊤ then 0 else 1)
      (fun ω ↦ ?_) fun t ω ↦ ?_
    · split_ifs with h1
      · exact one_pos
      · have h2 := h0 ω
        lift τ ω to ℝ≥0 using h1 with r
        exact WithTop.coe_lt_coe.1 h2
    · by_cases h1 : τ ω = ⊤
      · have h2 : ¬τ ω ≤ t := h1 ▸ (WithTop.coe_lt_top t).not_ge
        simp only [hA, ite_eq_right h2, ite_eq_left h1, ite_self]
      · simp only [hA, ite_eq_right h1]
        exact if_congr (WithTop.untopA_le_iff h1).symm rfl rfl
  obtain ⟨J, hJ⟩ := (hAv.isIntegrator (P := P)).exists_isIntegralOperator
  obtain ⟨L, hL⟩ := exists_isIntegralOperator_covariation hJ hI hAv.adapted hAv.cadlag ha hc
  set H : ℝ≥0 × Ω → ℝ := {z : ℝ≥0 × Ω | (z.1 : WithTop ℝ≥0) = τ z.2}.indicator 1 with hH
  have hHeq (t : ℝ≥0) (ω : Ω) : H (t, ω) = if (t : WithTop ℝ≥0) = τ ω then 1 else 0 := by
    by_cases h1 : (t : WithTop ℝ≥0) = τ ω
    · rw [ite_eq_left h1]
      exact indicator_of_mem (s := {z : ℝ≥0 × Ω | (z.1 : WithTop ℝ≥0) = τ z.2}) h1 _
    · rw [ite_eq_right h1]
      exact indicator_of_notMem (s := {z : ℝ≥0 × Ω | (z.1 : WithTop ℝ≥0) = τ z.2}) h1 _
  have hjump (s : ℝ≥0) (hs : 0 < s) (ω : Ω) : A s ω - leftLim (A · ω) s = H (s, ω) := by
    have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
    have h0 : leftLim (A · ω) s = if τ ω < s then 1 else 0 := by
      refine leftLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
      split_ifs with h
      · filter_upwards [nhdsWithin_le_nhds
          ((isOpen_Ioi.preimage WithTop.continuous_coe).mem_nhds h)] with r hr
        exact (ite_eq_left (le_of_lt hr)).symm
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact (ite_eq_right fun h2 ↦ h (h2.trans_lt (WithTop.coe_lt_coe.2 hr))).symm
    rw [h0, hHeq]
    simp only [hA]
    rcases lt_trichotomy (τ ω) s with h1 | h1 | h1
    · rw [ite_eq_left h1.le, ite_eq_left h1, ite_eq_right h1.ne', sub_self]
    · rw [ite_eq_left h1.le, ite_eq_right h1.not_lt, ite_eq_left h1.symm, sub_zero]
    · rw [ite_eq_right h1.not_ge, ite_eq_right h1.not_gt, ite_eq_right h1.ne, sub_self]
  have hpart : IsJumpPart 𝓕 P M H (covariation J I A M) L := by
    refine ⟨stronglyMeasurable_one.indicator hg, isLocallyBounded_of_bounded (c := 1) fun z ↦ ?_,
      .of_forall fun ω ↦ ?_, h.mono fun ω h1 s ↦ ?_,
      stronglyAdapted_covariation hJ hI hAv.adapted hAv.cadlag ha hc,
      isCadlag_covariation hJ hI hAv.adapted hAv.cadlag ha hc,
      (ae_covariation_zero hJ hI hAv.adapted hAv.cadlag ha hc), hL, ?_⟩
    · rw [hHeq z.1 z.2]
      split_ifs <;> simp
    · refine Subsingleton.countable fun s hs t ht ↦ ?_
      have h1 : (s : WithTop ℝ≥0) = τ ω := by_contra fun h ↦ hs (by rw [hHeq, ite_eq_right h])
      have h2 : (t : WithTop ℝ≥0) = τ ω := by_contra fun h ↦ ht (by rw [hHeq, ite_eq_right h])
      exact WithTop.coe_injective (h1.trans h2.symm)
    · rw [hHeq]
      split_ifs with h2
      · rw [one_mul]
        exact h1 s h2
      · rw [zero_mul]
    · filter_upwards [ae_hasSum_covariation hJ hI hAv.adapted hAv.cadlag
        (.of_forall hAv.boundedVariation) ha hc, ae_covariation_zero hJ hI hAv.adapted hAv.cadlag
          ha hc] with ω h1 h2 t
      rw [h2, sub_zero]
      exact (h1 t).congr_fun fun s ↦ by rw [hjump s s.2.1, leftProcess]
  filter_upwards [hpart.ae_eq_zero hI hM ha hc] with ω h1 t ht
  have h2 := h1 t
  rw [hHeq, ite_eq_left ht, one_mul] at h2
  exact sub_eq_zero.1 h2

/-- **Predictable times are announced**, under the usual conditions: if the graph of the stopping
time `τ > 0` is predictable, then there are stopping times `ρₙ < τ` which increase to `τ`, almost
surely. -/
theorem exists_announcing_of_measurableSet_graph [𝓕.IsRightContinuous] (hτ : IsStoppingTime 𝓕 τ)
    (h0 : ∀ ω, 0 < τ ω)
    (hg : MeasurableSet[𝓕.predictable] {z : ℝ≥0 × Ω | (z.1 : WithTop ℝ≥0) = τ z.2}) :
    ∃ ρ : ℕ → Ω → WithTop ℝ≥0, (∀ n, IsStoppingTime 𝓕 (ρ n)) ∧ (∀ ω, Monotone (ρ · ω)) ∧
      ∀ᵐ ω ∂P, (∀ n, ρ n ω < τ ω) ∧ Tendsto (ρ · ω) atTop (𝓝 (τ ω)) := by
  obtain ⟨U, hUa, hUc, hUm, hU0, hU⟩ := exists_martingale_decay (P := P) hτ
  -- there is no jump at `τ`
  have hjump : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t = τ ω → leftProcess U (t, ω) = decay t := by
    have h1 := ae_jump_eq_zero_of_nonneg hτ h0 hg (.of_prop ⟨hUm, hUc⟩) hUa hUc
      (hU.mono fun ω h t ht ↦ ?_)
    · filter_upwards [h1, hU] with ω h2 h3 t ht
      have h4 := h3 t
      rw [← ht, ite_eq_left le_rfl, min_self] at h4
      rw [← h2 t ht]
      exact le_antisymm h4.2 h4.1
    · have h2 := (h t).1
      rw [← ht, ite_eq_left le_rfl] at h2
      refine sub_nonneg.2 (le_trans ?_ h2)
      have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, WithTop.coe_lt_coe.1 (ht ▸ h0 ω)⟩
      have h3 : Tendsto (fun r : ℝ≥0 ↦ (1 + (r : ℝ))⁻¹) (𝓝[<] t) (𝓝 (1 + (t : ℝ))⁻¹) :=
        ((continuous_const.add NNReal.continuous_coe).inv₀ fun t : ℝ≥0 ↦
          (add_pos_of_pos_of_nonneg one_pos t.2).ne').continuousWithinAt
      rw [decay_coe]
      refine le_of_tendsto_of_tendsto ((hUc ω).tendsto_nhdsLT_leftLim t) h3 ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      have h4 := (h r).2
      rwa [← ht, min_eq_right (WithTop.coe_le_coe.2 (mem_Iio.1 hr).le), decay_coe] at h4
  -- the times at which `U` is close to `1 / (1 + t)`
  set c : ℕ → ℝ := fun n ↦ 1 - 1 / (n + 2) with hcdef
  have hc1 (n : ℕ) : c n < 1 := sub_lt_self _ (by positivity)
  have hc0 (n : ℕ) : 0 < c n := sub_pos.2 (by
    rw [div_lt_one (by positivity)]
    linarith [n.cast_nonneg (α := ℝ)])
  have hcm : Monotone c := fun m n hmn ↦ by
    have : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
    simp only [hcdef]
    gcongr
  have hclim : Tendsto c atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa [hcdef] using h1.const_sub 1
  set W : ℝ≥0 → Ω → ℝ := fun t ω ↦ U t ω * (1 + (t : ℝ)) with hW
  have hWr (ω : Ω) : IsRightContinuous (W · ω) := fun t ↦ ((hUc ω).isRightContinuous t).mul
    (continuous_const.add NNReal.continuous_coe).continuousWithinAt
  have hWp : IsStronglyProgressive 𝓕 W := StronglyAdapted.isStronglyProgressive_of_rightContinuous
    (fun t ↦ (hUa t).mul_const _) hWr
  set σ : ℕ → Ω → WithTop ℝ≥0 := fun n ↦ hittingAfter W (Ici (c n)) 0 with hσ
  have hσs (n : ℕ) : IsStoppingTime 𝓕 (σ n) :=
    hWp.isStoppingTime_hittingAfter P measurableSet_Ici 0
  have hσm (ω : Ω) : Monotone (σ · ω) := fun m n hmn ↦
    hittingAfter_anti W 0 (Ici_subset_Ici.2 (hcm hmn)) ω
  -- `W` is at least `c n` at the time `σ n`
  have hσW (n : ℕ) (ω : Ω) (t : ℝ≥0) (ht : σ n ω = t) : c n ≤ W t ω := by
    have h1 : ∃ r ≥ 0, (r, ω) ∈ {p : ℝ≥0 × Ω | W p.1 p.2 ∈ Ici (c n)} :=
      debut_ne_top_iff.1 (ht.trans_ne WithTop.coe_ne_top)
    simp only [hσ] at ht
    rw [hittingAfter_eq_debut, debut_eq_ite] at ht
    simp only [ite_eq_left h1] at ht
    have h2 : IsRightClosed {r : ℝ≥0 | r ≥ 0 ∧ (r, ω) ∈ {p : ℝ≥0 × Ω | W p.1 p.2 ∈ Ici (c n)}} :=
      fun a ha ↦ ⟨zero_le, ge_of_tendsto_of_frequently (hWr ω a) (ha.mono fun r hr ↦ hr.2)⟩
    exact WithTop.coe_injective ht ▸ (h2.csInf_mem h1).2
  have hσlt : ∀ᵐ ω ∂P, τ ω ≠ ⊤ → ∀ n, σ n ω < τ ω := by
    filter_upwards [hjump] with ω h1 h2 n
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 h2
    have ht0 : 0 < t := WithTop.coe_lt_coe.1 (ht ▸ h0 ω)
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht0⟩
    have h3 : Tendsto (W · ω) (𝓝[<] t) (𝓝 1) := by
      have h4 := ((hUc ω).tendsto_nhdsLT_leftLim t).mul
        ((continuous_const (y := (1 : ℝ))).add NNReal.continuous_coe).continuousWithinAt
      have h5 : leftLim (U · ω) t = decay t := h1 t ht
      rw [h5, decay_coe] at h4
      exact h4.trans_eq (congrArg 𝓝 (inv_mul_cancel₀ (add_pos_of_pos_of_nonneg one_pos t.2).ne'))
    obtain ⟨r, h4, h5⟩ := ((h3.eventually (lt_mem_nhds (hc1 n))).and self_mem_nhdsWithin).exists
    rw [← ht]
    exact (hittingAfter_le_of_mem zero_le h4.le).trans_lt (WithTop.coe_lt_coe.2 h5)
  -- optional stopping at `σ n`
  have hint (n : ℕ) : c n * ∫ ω, decay (σ n ω) ∂P ≤ ∫ ω, decay (τ ω) ∂P := by
    have hstop := hUm.stoppedProcess (fun ω ↦ (hUc ω).isRightContinuous) (hσs n)
    have h1 (T : ℝ≥0) : c n * (∫ ω, decay (σ n ω) ∂P - P.real univ * decay T)
        ≤ ∫ ω, decay (τ ω) ∂P := by
      have h2 := hstop.setIntegral_eq (zero_le : 0 ≤ T) MeasurableSet.univ
      simp only [setIntegral_univ] at h2
      have h3 (ω : Ω) : stoppedProcess U (σ n) 0 ω = U 0 ω := by
        rw [stoppedProcess, untopA_min_zero]
      have hi := integrable_decay (P := P) (hσs n).measurable'
      rw [← hU0, ← integral_congr_ae (.of_forall h3), h2]
      calc c n * (∫ ω, decay (σ n ω) ∂P - P.real univ * decay T)
          = ∫ ω, c n * (decay (σ n ω) - decay T) ∂P := by
            rw [integral_const_mul, integral_sub hi (integrable_const _), integral_const,
              smul_eq_mul]
        _ ≤ ∫ ω, stoppedProcess U (σ n) T ω ∂P := by
            refine integral_mono_ae ((hi.sub (integrable_const _)).const_mul _)
              (hstop.integrable T) ?_
            filter_upwards [hU] with ω h4
            rw [stoppedProcess]
            by_cases h5 : σ n ω ≤ T
            · obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 (h5.trans_lt (WithTop.coe_lt_top T)).ne
              have h6 := hσW n ω s hs.symm
              rw [min_eq_right h5, ← hs, decay_coe, show (s : WithTop ℝ≥0).untopA = s from rfl]
              have h7 : 0 < 1 + (s : ℝ) := add_pos_of_pos_of_nonneg one_pos s.2
              have h8 : c n * (1 + (s : ℝ))⁻¹ ≤ U s ω := by
                rwa [← div_eq_mul_inv, div_le_iff₀ h7]
              nlinarith [decay_nonneg (T : WithTop ℝ≥0), hc0 n]
            · have h6 := (not_le.1 h5).le
              rw [min_eq_left h6, show (T : WithTop ℝ≥0).untopA = T from rfl]
              refine (mul_nonpos_of_nonneg_of_nonpos (hc0 n).le
                (sub_nonpos.2 (decay_strictAnti.antitone h6))).trans (le_trans ?_ (h4 T).1)
              split_ifs
              exacts [decay_nonneg _, le_rfl]
    have h2 : Tendsto (fun m : ℕ ↦ decay ((m : ℝ≥0) : WithTop ℝ≥0)) atTop (𝓝 0) := by
      simp only [decay_coe]
      exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ (by
        simpa using tendsto_natCast_atTop_atTop (R := ℝ)))
    have h3 := ((h2.const_mul (P.real univ)).const_sub (∫ ω, decay (σ n ω) ∂P)).const_mul (c n)
    rw [mul_zero, sub_zero] at h3
    exact le_of_tendsto' h3 fun m ↦ h1 m
  have hlim (ω : Ω) : Tendsto (σ · ω) atTop (𝓝 (⨆ n, σ n ω)) := tendsto_atTop_iSup (hσm ω)
  have hsup : ∀ᵐ ω ∂P, ⨆ n, σ n ω = τ ω := by
    have hm : Measurable fun ω ↦ ⨆ n, σ n ω := .iSup fun n ↦ (hσs n).measurable'
    have h1 : ∀ᵐ ω ∂P, ⨆ n, σ n ω ≤ τ ω := hσlt.mono fun ω h ↦ iSup_le fun n ↦ by
      by_cases h2 : τ ω = ⊤
      · exact h2 ▸ le_top
      · exact (h h2 n).le
    have h2 : ∀ᵐ ω ∂P, decay (τ ω) ≤ decay (⨆ n, σ n ω) := h1.mono fun ω h ↦
      decay_strictAnti.antitone h
    have h3 : ∫ ω, decay (⨆ n, σ n ω) ∂P ≤ ∫ ω, decay (τ ω) ∂P := by
      refine le_of_tendsto' (one_mul (∫ ω, decay (⨆ n, σ n ω) ∂P) ▸ hclim.mul_const _) fun n ↦ ?_
      refine (mul_le_mul_of_nonneg_left ?_ (hc0 n).le).trans (hint n)
      exact integral_mono (integrable_decay hm) (integrable_decay (hσs n).measurable') fun ω ↦
        decay_strictAnti.antitone (le_iSup (σ · ω) n)
    have h4 := (integral_eq_iff_of_ae_le (integrable_decay hτ.measurable') (integrable_decay hm)
      h2).1 (le_antisymm (integral_mono_ae (integrable_decay hτ.measurable')
        (integrable_decay hm) h2) h3)
    exact h4.mono fun ω h ↦ decay_strictAnti.injective h.symm
  refine ⟨fun n ω ↦ min (σ n ω) (n : ℝ≥0), fun n ↦ (hσs n).min_const _, fun ω m n hmn ↦
    min_le_min (hσm ω hmn) (WithTop.coe_le_coe.2 (Nat.cast_le.2 hmn)), ?_⟩
  filter_upwards [hσlt, hsup] with ω h1 h2
  refine ⟨fun n ↦ ?_, ?_⟩
  · by_cases h3 : τ ω = ⊤
    · rw [h3]
      exact (min_le_right _ _).trans_lt (WithTop.coe_lt_top _)
    · exact (min_le_left _ _).trans_lt (h1 h3 n)
  · have h3 : Tendsto (fun n : ℕ ↦ ((n : ℝ≥0) : WithTop ℝ≥0)) atTop (𝓝 ⊤) :=
      WithTop.tendsto_coe_atTop.comp tendsto_natCast_atTop_atTop
    have h4 := (h2 ▸ hlim ω).min h3
    rwa [min_top_right] at h4

/-- The time at which the running supremum of a predictable càdlàg process reaches a level has a
predictable graph. -/
private lemma measurableSet_graph_supReachTime (hp : IsStronglyPredictable 𝓕 X)
    (hc : ∀ ω, IsCadlag (X · ω)) (h0 : ∀ ω, X 0 ω = 0) (n : ℕ) :
    MeasurableSet[𝓕.predictable]
      {z : ℝ≥0 × Ω | (z.1 : WithTop ℝ≥0) = supReachTime X (n + 1 : ℕ) z.2} := by
  have ha := hp.stronglyAdapted
  have hτ : IsStoppingTime 𝓕 (supReachTime X (n + 1 : ℕ)) :=
    isStoppingTime_supReachTime ha (fun ω ↦ (hc ω).isRightContinuous) _
  have h1 : MeasurableSet[𝓕.predictable] (cutIoc (supReachTime X (n + 1 : ℕ)) 1 ⁻¹' {1}) :=
    (stronglyMeasurable_cutIoc hτ stronglyMeasurable_one).measurable (measurableSet_singleton 1)
  have h2 : MeasurableSet[𝓕.predictable] {z | ((n + 1 : ℕ) : ℝ) ≤ |uncurry X z|} :=
    (continuous_abs.measurable.comp hp.measurable) measurableSet_Ici
  have h3 : MeasurableSet[𝓕.predictable] {z | ((n + 1 : ℕ) : ℝ) ≤ |leftProcess X z|} :=
    (continuous_abs.measurable.comp (stronglyMeasurable_leftProcess ha hc).measurable)
      measurableSet_Ici
  convert h1.inter (h2.union h3) using 1
  ext ⟨t, ω⟩
  have hr := (hc ω).isRightContinuous
  have hbd {x : ℝ} : ((n + 1 : ℕ) : ℝ) ≤ |x| ↔ ((n + 1 : ℕ) : ℝ≥0∞) ≤ ‖x‖ₑ := by
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_natCast,
      ENNReal.ofReal_le_ofReal_iff (abs_nonneg x)]
  have hlim : Tendsto (fun s ↦ ‖X s ω‖ₑ) (𝓝[<] t) (𝓝 ‖leftProcess X (t, ω)‖ₑ) :=
    (tendsto_leftLim_of_tendsto ((hc ω).tendsto_nhdsLT t)).eNorm
  simp only [mem_ofPred_eq, mem_inter_iff, mem_union, mem_preimage, mem_singleton_iff,
    uncurry_apply_pair, hbd]
  constructor
  · intro ht
    have h0t : 0 < t := by
      refine pos_iff_ne_zero.2 fun h ↦ ?_
      have h4 := (supReachTime_le_iff hr).1 (ht.symm.le.trans_eq (congrArg _ h))
      rw [supUpTo_zero_left, h0, eNorm_zero] at h4
      exact absurd h4 (by simp)
    refine ⟨cutIoc_of_le h0t ht.le, ?_⟩
    by_contra! h4
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h0t⟩
    obtain ⟨r, h5, h6⟩ := exists_between h4.2
    obtain ⟨v, hv, h7⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' h0t).1
      (hlim.eventually (gt_mem_nhds h5))
    have h8 : supUpTo v X ω < (n + 1 : ℕ) :=
      not_le.1 (mt (supReachTime_le_iff hr).2 (not_le.2 (ht ▸ WithTop.coe_lt_coe.2 hv)))
    have h9 : supUpTo t X ω ≤ max (max (supUpTo v X ω) r) ‖X t ω‖ₑ := supUpTo_le_iff.2 fun s hs ↦ by
      rcases hs.eq_or_lt with rfl | hs
      · exact le_max_right _ _
      · refine le_max_of_le_left ?_
        rcases le_or_gt s v with hsv | hsv
        · exact le_max_of_le_left (enorm_le_supUpTo X hsv ω)
        · exact le_max_of_le_right (h7 ⟨hsv, hs⟩).le
    exact (((supReachTime_le_iff hr).1 ht.symm.le).trans h9).not_gt (max_lt (max_lt h8 h6) h4.1)
  · rintro ⟨h4, h5⟩
    have h6 : 0 < t ∧ (t : WithTop ℝ≥0) ≤ supReachTime X (n + 1 : ℕ) ω := by
      by_contra h
      rw [cutIoc_of_notMem (mt mem_stochIoc_zero.1 h)] at h4
      exact zero_ne_one h4
    refine h6.2.antisymm ((supReachTime_le_iff hr).2 ?_)
    rcases h5 with h5 | h5
    · exact h5.trans (enorm_le_supUpTo X le_rfl ω)
    · have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h6.1⟩
      exact h5.trans (le_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun s hs ↦
        enorm_le_supUpTo X (le_of_lt hs) ω))

end Key

end PredictableTime

/-! ### Predictable càdlàg processes -/

section Usual

variable [IsFiniteMeasure P] [𝓕.IsComplete P] [𝓕.IsRightContinuous]

/-- **Predictable càdlàg processes are locally bounded**, under the usual conditions. -/
theorem isLocallyBounded_of_isStronglyPredictable (hp : IsStronglyPredictable 𝓕 X)
    (hc : ∀ ω, IsCadlag (X · ω)) : IsLocallyBounded 𝓕 P (uncurry X) := by
  classical
  -- it is enough to treat a process from `0`
  have ha := hp.stronglyAdapted
  wlog h0 : ∀ ω, X 0 ω = 0 generalizing X
  · have h1 : StronglyAdapted 𝓕 fun _ : ℝ≥0 ↦ X 0 := fun t ↦ (ha 0).mono (𝓕.mono zero_le)
    have h2 (ω : Ω) : IsCadlag fun _ : ℝ≥0 ↦ X 0 ω := IsCadlag.const
    have h3 : leftProcess (fun _ : ℝ≥0 ↦ X 0) = uncurry fun _ : ℝ≥0 ↦ X 0 := by
      ext ⟨t, ω⟩
      exact continuous_const.continuousWithinAt.leftLim_eq
    have h4 := h3 ▸ isLocallyBounded_leftProcess (P := P) h1 h2
    have h5 : StronglyMeasurable[𝓕.predictable] (uncurry fun _ : ℝ≥0 ↦ X 0) :=
      h3 ▸ stronglyMeasurable_leftProcess h1 h2
    have h7 : IsStronglyPredictable 𝓕 fun t ω ↦ X t ω - X 0 ω := StronglyMeasurable.sub hp h5
    have h6 := (this h7 (fun ω ↦ (hc ω).sub (h2 ω)) h7.stronglyAdapted fun ω ↦ sub_self _).add h4
    convert h6 using 1
    ext ⟨t, ω⟩
    simp
  set S : ℕ → Ω → WithTop ℝ≥0 := fun n ↦ supReachTime X (n + 1 : ℕ) with hS
  have hSs (n : ℕ) : IsStoppingTime 𝓕 (S n) :=
    isStoppingTime_supReachTime ha (fun ω ↦ (hc ω).isRightContinuous) _
  have hS0 (n : ℕ) (ω : Ω) : 0 < S n ω := by
    refine not_le.1 fun h ↦ ?_
    have h4 := (supReachTime_le_iff (t := 0) (hc ω).isRightContinuous).1 h
    rw [supUpTo_zero_left, h0, eNorm_zero] at h4
    exact absurd h4 (by simp)
  choose ρ hρs hρm hρ using fun n ↦ exists_announcing_of_measurableSet_graph (P := P) (hSs n)
    (hS0 n) (measurableSet_graph_supReachTime hp hc h0 n)
  -- one member of each announcing sequence
  have hk (n : ℕ) :
      ∃ k, P {ω | (2⁻¹ : ℝ≥0∞) ^ n ≤ ‖decay (ρ n k ω) - decay (S n ω)‖ₑ} ≤ 2⁻¹ ^ n := by
    have h1 : TendstoInMeasure P (fun k ω ↦ decay (ρ n k ω)) atTop fun ω ↦ decay (S n ω) :=
      tendstoInMeasure_of_tendsto_ae (fun k ↦
        (measurable_decay.comp (hρs n k).measurable').aestronglyMeasurable)
        ((hρ n).mono fun ω h ↦ (continuous_decay.tendsto _).comp h.2)
    have h2 : (0 : ℝ≥0∞) < 2⁻¹ ^ n := ENNReal.pow_pos (by simp) n
    have h3 := (ENNReal.tendsto_nhds_zero.1 (h1 _ h2) _ h2).exists
    simpa only [eDist_eq_eNorm_sub] using h3
  choose k hk using hk
  set σ : ℕ → Ω → WithTop ℝ≥0 := fun n ↦ ρ n (k n) with hσ
  have hσS : ∀ᵐ ω ∂P, ∀ n, σ n ω < S n ω := ae_all_iff.2 fun n ↦ (hρ n).mono fun ω h ↦ h.1 _
  have hσtop : ∀ᵐ ω ∂P, Tendsto (σ · ω) atTop (𝓝 ⊤) := by
    filter_upwards [ae_eventually_lt_two_inv_pow hk,
      (isLocalizingSequence_supReachTime (P := P) ha hc).tendsto_top] with ω h1 h2
    have h3 : Tendsto (fun n ↦ decay (S n ω)) atTop (𝓝 0) :=
      decay_top ▸ (continuous_decay.tendsto ⊤).comp ((tendsto_add_atTop_iff_nat 1).2 h2)
    have h4 : Tendsto (fun n ↦ decay (σ n ω) - decay (S n ω)) atTop (𝓝 0) :=
      tendsto_zero_iff_eNorm_tendsto_zero.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by simp))
        (.of_forall fun _ ↦ zero_le) (h1.mono fun _ h ↦ h.le))
    have h5 : Tendsto (fun n ↦ decay (σ n ω)) atTop (𝓝 0) := by simpa using h4.add h3
    refine nhds_top_basis.tendsto_right_iff.2 fun a ha ↦ ?_
    filter_upwards [h5.eventually (gt_mem_nhds (decay_top.symm.trans_lt (decay_strictAnti ha)))]
      with n hn
    exact decay_strictAnti.lt_iff_gt.1 hn
  have hloc := IsPreLocalizingSequence.isLocalizingSequence_biInf' (𝓕 := 𝓕) (P := P) (τ := σ)
    ⟨fun n ↦ hρs n _, hσtop⟩
  refine IsLocallyBounded.congr_ae (H := fun z ↦ if ∀ n, σ n z.2 < S n z.2 then uncurry X z else 0)
    ⟨_, fun n ↦ (n + 1 : ℕ), hloc, fun n ω t _ ht ↦ ?_⟩ (hσS.mono fun ω h t ↦ ite_eq_left h)
  dsimp only
  split_ifs with h
  · exact abs_le_of_lt_supReachTime (hc ω).isRightContinuous
      ((ht.trans ((iInf_le _ n).trans (iInf_le _ le_rfl))).trans_lt (h n))
  · rw [abs_zero]
    positivity

/-- The jumps of a predictable càdlàg process are predictable and locally bounded. -/
theorem stronglyMeasurable_jump_and_isLocallyBounded (hp : IsStronglyPredictable 𝓕 X)
    (hc : ∀ ω, IsCadlag (X · ω)) :
    StronglyMeasurable[𝓕.predictable] (uncurry X - leftProcess X) ∧
      IsLocallyBounded 𝓕 P (uncurry X - leftProcess X) := by
  have ha := hp.stronglyAdapted
  refine ⟨StronglyMeasurable.sub hp (stronglyMeasurable_leftProcess ha hc), ?_⟩
  rw [sub_eq_add_neg, ← neg_one_smul ℝ]
  exact (isLocallyBounded_of_isStronglyPredictable hp hc).add
    ((isLocallyBounded_leftProcess ha hc).const_mul (-1))

/-- **A local martingale does not jump in a predictable direction**: if `A` is a predictable process
of finite variation, `H` is predictable and locally bounded, and all the products `H ΔA ΔM` are
nonnegative, then they are `0`. -/
theorem ae_mul_jump_mul_jump_eq_zero_of_nonneg (hM : IsLocalMartingale M 𝓕 P)
    (ha : StronglyAdapted 𝓕 M) (hc : ∀ ω, IsCadlag (M · ω)) (hA : IsCadlagFiniteVariation 𝓕 A)
    (hp : IsStronglyPredictable 𝓕 A) (hH : StronglyMeasurable[𝓕.predictable] H)
    (hb : IsLocallyBounded 𝓕 P H) (h : ∀ᵐ ω ∂P, ∀ s,
      0 ≤ H (s, ω) * (A s ω - leftProcess A (s, ω)) * (M s ω - leftProcess M (s, ω))) :
    ∀ᵐ ω ∂P, ∀ s,
      H (s, ω) * (A s ω - leftProcess A (s, ω)) * (M s ω - leftProcess M (s, ω)) = 0 := by
  obtain ⟨I, hI⟩ := (isIntegrator_of_isLocalMartingale hM ha hc).exists_isIntegralOperator
  obtain ⟨J, hJ⟩ := (hA.isIntegrator (P := P)).exists_isIntegralOperator
  obtain ⟨L, hL⟩ := exists_isIntegralOperator_covariation hJ hI hA.adapted hA.cadlag ha hc
  obtain ⟨h1, h2⟩ := stronglyMeasurable_jump_and_isLocallyBounded (P := P) hp hA.cadlag
  have h3 := hL.ae_hasSum_of_hasSum
    (a := fun s ω ↦ (A s ω - leftProcess A (s, ω)) * (M s ω - leftProcess M (s, ω)))
    ((ae_hasSum_covariation hJ hI hA.adapted hA.cadlag (.of_forall hA.boundedVariation) ha hc).mp
      ((ae_covariation_zero hJ hI hA.adapted hA.cadlag ha hc).mono fun ω h h' t ↦ by
        rw [h, sub_zero]
        exact h' t)) hH hb
  have h4 : IsJumpPart 𝓕 P M (H * (uncurry A - leftProcess A)) (L H) fun K ↦ L (K * H) := by
    refine ⟨hH.mul h1, hb.mul h2, .of_forall fun ω ↦
      (countable_leftJumpSet_of_isCadlag (hA.cadlag ω)).mono fun s hs ↦ ?_, h,
      hL.adapted H hH hb, hL.cadlag H hH hb, hL.zero_ae_eq hH hb, hL.assoc hH hb, ?_⟩
    · rw [mem_leftJumpSet_iff, jump_eq_sub_leftLim]
      exact right_ne_zero_of_mul hs
    · filter_upwards [h3, hL.zero_ae_eq hH hb] with ω h5 h6 t
      rw [h6, sub_zero]
      exact (h5 t).congr_fun fun s ↦ mul_assoc _ _ _
  exact h4.ae_eq_zero hI hM ha hc

/-- **An upper bound for the jumps of the predictable part**: let `M` be a local martingale and `A`
a predictable process of finite variation. If the jumps of `M + A` are at most `K`, for a
predictable `K ≥ 0`, so are the jumps of `A`. -/
theorem ae_jump_le_of_isLocalMartingale_add (hM : IsLocalMartingale M 𝓕 P)
    (ha : StronglyAdapted 𝓕 M) (hc : ∀ ω, IsCadlag (M · ω)) (hA : IsCadlagFiniteVariation 𝓕 A)
    (hp : IsStronglyPredictable 𝓕 A) {K : ℝ≥0 × Ω → ℝ} (hK : StronglyMeasurable[𝓕.predictable] K)
    (h0 : ∀ᵐ ω ∂P, ∀ s, 0 ≤ K (s, ω)) (h : ∀ᵐ ω ∂P, ∀ s,
      M s ω - leftProcess M (s, ω) + (A s ω - leftProcess A (s, ω)) ≤ K (s, ω)) :
    ∀ᵐ ω ∂P, ∀ s, A s ω - leftProcess A (s, ω) ≤ K (s, ω) := by
  obtain ⟨h1, -⟩ := stronglyMeasurable_jump_and_isLocallyBounded (P := P) hp hA.cadlag
  set S : Set (ℝ≥0 × Ω) := {z | K z < (uncurry A - leftProcess A) z} with hS
  have hSm : MeasurableSet[𝓕.predictable] S := measurableSet_lt hK.measurable h1.measurable
  have h2 := ae_mul_jump_mul_jump_eq_zero_of_nonneg (H := S.indicator fun _ ↦ -1) hM ha hc hA hp
    (stronglyMeasurable_const.indicator hSm) (isLocallyBounded_of_bounded (c := 1) fun z ↦ by
      by_cases hz : z ∈ S <;> simp [hz]) (by
    filter_upwards [h0, h] with ω h0 h s
    by_cases hz : (s, ω) ∈ S
    · have h3 : K (s, ω) < A s ω - leftProcess A (s, ω) := hz
      rw [indicator_of_mem hz]
      nlinarith [h0 s, h s]
    · rw [indicator_of_notMem hz, zero_mul, zero_mul])
  filter_upwards [h0, h, h2] with ω h0 h h2 s
  by_contra! h3
  have h4 := h2 s
  rw [indicator_of_mem (show (s, ω) ∈ S from h3)] at h4
  nlinarith [h0 s, h s]

/-- **A bound for the jumps of the predictable part**: let `M` be a local martingale and `A` a
predictable process of finite variation. If the jumps of `M + A` have absolute value at most `K`,
for a predictable `K`, so have the jumps of `A`. -/
theorem ae_abs_jump_le_of_isLocalMartingale_add (hM : IsLocalMartingale M 𝓕 P)
    (ha : StronglyAdapted 𝓕 M) (hc : ∀ ω, IsCadlag (M · ω)) (hA : IsCadlagFiniteVariation 𝓕 A)
    (hp : IsStronglyPredictable 𝓕 A) {K : ℝ≥0 × Ω → ℝ} (hK : StronglyMeasurable[𝓕.predictable] K)
    (h : ∀ᵐ ω ∂P, ∀ s,
      |M s ω - leftProcess M (s, ω) + (A s ω - leftProcess A (s, ω))| ≤ K (s, ω)) :
    ∀ᵐ ω ∂P, ∀ s, |A s ω - leftProcess A (s, ω)| ≤ K (s, ω) := by
  have h0 : ∀ᵐ ω ∂P, ∀ s, 0 ≤ K (s, ω) := h.mono fun ω h s ↦ (abs_nonneg _).trans (h s)
  have hn {Z : ℝ≥0 → Ω → ℝ} (hZ : ∀ ω, IsCadlag (Z · ω)) (s : ℝ≥0) (ω : Ω) :
      leftProcess (-Z) (s, ω) = -leftProcess Z (s, ω) :=
    congrFun (leftProcess_comp hZ continuous_neg) (s, ω)
  have hM' : IsLocalMartingale (-M) 𝓕 P := by
    have h3 : IsLocalMartingale (0 : ℝ≥0 → Ω → ℝ) 𝓕 P :=
      .of_prop ⟨martingale_zero _ _ _, fun _ ↦ IsCadlag.const⟩
    convert isLocalMartingale_sub h3 hM using 1
    exact (zero_sub M).symm
  have h2 := ae_jump_le_of_isLocalMartingale_add hM' ha.neg (fun ω ↦ (hc ω).neg) hA.neg
    hp.neg hK h0 (h.mono fun ω h s ↦ by
      rw [hn hc, hn hA.cadlag]
      have := (abs_le.1 (h s)).1
      simp only [Pi.neg_apply]
      linarith)
  filter_upwards [ae_jump_le_of_isLocalMartingale_add hM ha hc hA hp hK h0
    (h.mono fun ω h s ↦ (le_abs_self _).trans (h s)), h2] with ω h3 h4 s
  have h5 := h4 s
  rw [hn hA.cadlag] at h5
  simp only [Pi.neg_apply] at h5
  exact abs_le.2 ⟨by linarith, h3 s⟩

omit [IsFiniteMeasure P] [𝓕.IsComplete P] [𝓕.IsRightContinuous] in
/-- **The jumps of the total variation** are the absolute values of the jumps. -/
theorem IsCadlagFiniteVariation.variationProcess_sub_leftLim (hA : IsCadlagFiniteVariation 𝓕 A)
    (t : ℝ≥0) (ω : Ω) : variationProcess A 0 t ω - leftLim (variationProcess A 0 · ω) t =
      |A t ω - leftLim (A · ω) t| := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [leftLim_eq_of_isBot fun _ ↦ zero_le, leftLim_eq_of_isBot fun _ ↦ zero_le, sub_self,
      sub_self, abs_zero]
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 ht⟩
  have h1 := variationOnFromTo.tendsto_left (f := (A · ω)) (s := univ) (mem_univ 0) (mem_univ t)
    (hA.boundedVariation ω) (l := leftLim (A · ω) t)
  simp only [univ_inter] at h1
  rw [show leftLim (variationProcess A 0 · ω) t = _ from
    leftLim_eq_of_tendsto (h1 ((hA.cadlag ω).tendsto_nhdsLT_leftLim t)), ← Real.dist_eq]
  exact sub_sub_cancel _ _

omit [IsFiniteMeasure P] [𝓕.IsComplete P] [𝓕.IsRightContinuous] in
/-- **The total variation of a predictable process of finite variation is predictable.** -/
theorem IsCadlagFiniteVariation.isStronglyPredictable_variationProcess
    (hA : IsCadlagFiniteVariation 𝓕 A) (hp : IsStronglyPredictable 𝓕 A) :
    IsStronglyPredictable 𝓕 (variationProcess A 0) := by
  have h1 := stronglyMeasurable_leftProcess hA.variation.adapted hA.variation.cadlag
  have h2 := continuous_abs.comp_stronglyMeasurable (StronglyMeasurable.sub (f := uncurry A) hp
    (stronglyMeasurable_leftProcess hA.adapted hA.cadlag))
  have h3 : uncurry (variationProcess A 0) = leftProcess (variationProcess A 0) +
      fun z ↦ |(uncurry A - leftProcess A) z| := by
    ext ⟨t, ω⟩
    have := hA.variationProcess_sub_leftLim t ω
    simp only [Pi.add_apply, Pi.sub_apply, uncurry_apply_pair, leftProcess]
    linarith
  rw [IsStronglyPredictable, h3]
  exact h1.add h2

/-- The total variation of a predictable process of finite variation is locally bounded. -/
theorem IsCadlagFiniteVariation.isLocallyBounded_variationProcess
    (hA : IsCadlagFiniteVariation 𝓕 A) (hp : IsStronglyPredictable 𝓕 A) :
    IsLocallyBounded 𝓕 P (uncurry (variationProcess A 0)) :=
  isLocallyBounded_of_isStronglyPredictable (hA.isStronglyPredictable_variationProcess hp)
    hA.variation.cadlag

end Usual

end MathFinLib
