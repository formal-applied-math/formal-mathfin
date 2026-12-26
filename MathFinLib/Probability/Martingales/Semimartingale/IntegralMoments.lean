/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Martingales.BurkholderDavisGundy
public import MathFinLib.Probability.Martingales.Semimartingale.Integral
public import MathFinLib.Probability.Martingales.Semimartingale.QuadraticCovariation
public import MathFinLib.Probability.Martingales.Semimartingale.CovariationOfIntegral

/-!
# The first moment of a semimartingale integral

The stochastic integral `N = ∫ H dM` against a continuous local martingale has bracket
`∫ H² d[M]`. With the Burkholder-Davis-Gundy inequality this bounds the first moment of the
integral against a continuous semimartingale `X = X₀ + M + A`.

## Main results

* `MathFinLib.IsLocalMartingaleIntegral.exists_isLocalBracket_sq`: `[∫ H dM] = ∫ H² d[M]`.
* `MathFinLib.IsSemimartingaleIntegral.lintegral_enorm_le`:
  `E |∫_0^T H dX| ≤ 16 E (∫_0^T H² d[M])^{1/2} + E ∫_0^T |H| |dA|`.

## References

* [D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*][RevuzYor], IV.2 and IV.4.

## Tags

stochastic integral, quadratic variation, Burkholder-Davis-Gundy, MSC 60H05, MSC 60G44
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {X M A B Y N : ℝ≥0 → Ω → ℝ} {H : ℝ≥0 × Ω → ℝ}
  [IsProbabilityMeasure P] [𝓕.IsComplete P]

/-- **The bracket of a stochastic integral**: `[∫ H dM] = ∫ H² d[M]`. -/
theorem IsLocalMartingaleIntegral.exists_isLocalBracket_sq {hI : IsIntegrandFor 𝓕 P M A H}
    (hN : IsLocalMartingaleIntegral hI N) :
    ∃ D, IsLocalBracket 𝓕 P N D ∧
      ∀ᵐ ω ∂P, ∀ t, D t ω = hI.bracket.pathIntegral (fun z ↦ H z ^ 2) t ω := by
  have h0 : IsFiniteVariationProcess 𝓕 (0 : ℝ≥0 → Ω → ℝ) :=
    { adapted := fun _ ↦ stronglyMeasurable_const
      continuous := fun _ ↦ continuous_const
      zero := fun _ ↦ rfl
      boundedVariation := fun _ ↦ (monotone_const.monotoneOn _).locallyBoundedVariationOn }
  have hM : IsSemimartingaleDecomposition 𝓕 P M M 0 :=
    ⟨hI.localMartingale, hI.adapted, hI.continuous, hI.zero, h0, fun t ω ↦ by simp [hI.zero]⟩
  obtain ⟨IM, hIM, -⟩ := hM.exists_isIntegralOperator
  have hH := hI.predictable
  have hHb := hI.locallyBounded
  have hNZ := hN.ae_eq_of_isIntegralOperator hIM
  set J : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ := fun G ↦ IM (G * H) with hJdef
  have hJ : IsIntegralOperator 𝓕 P (IM H) J := hIM.assoc hH hHb
  have hJN : IsIntegralOperator 𝓕 P N J := by
    refine ⟨hJ.adapted, hJ.cadlag, fun V ↦ ?_, hJ.add_smul, hJ.tendsto⟩
    filter_upwards [hJ.simple V, hNZ] with ω h1 h2 t
    rw [h1 t]
    simp only [simpleInt, simpleIntegral_apply, h2]
  obtain ⟨D, hD, -⟩ := exists_isLocalBracket hN.isLocalMartingale hN.adapted hN.continuous hN.zero
  have hA := hI.bracket.toIsCadlagIncreasing.isCadlagFiniteVariation
  have hqv := hI.bracket.covariation_ae_eq hI.localMartingale hI.adapted hI.continuous hI.zero hIM
  have hL : IsIntegralOperator 𝓕 P (covariation IM IM M M) hA.stieltjesOperator := by
    have h := hA.isIntegralOperator (P := P)
    refine ⟨h.adapted, h.cadlag, fun V ↦ ?_, h.add_smul, h.tendsto⟩
    filter_upwards [h.simple V, hqv] with ω h1 h2 t
    rw [h1 t]
    simp only [simpleInt, simpleIntegral_apply, h2]
  have hsq : StronglyMeasurable[𝓕.predictable] (H * H) := hH.mul hH
  have hsqb : IsLocallyBounded 𝓕 P (H * H) := hHb.mul hHb
  refine ⟨D, hD, ?_⟩
  filter_upwards [hD.covariation_ae_eq hN.isLocalMartingale hN.adapted hN.continuous hN.zero hJN,
    covariation_ae_eq hJN hJ hJN hJ hN.adapted (fun ω ↦ (hN.continuous ω).isCadlag)
      (hIM.adapted H hH hHb) (hIM.cadlag H hH hHb) hN.adapted
      (fun ω ↦ (hN.continuous ω).isCadlag) (hIM.adapted H hH hHb) (hIM.cadlag H hH hHb) hNZ hNZ,
    covariation_integral_ae_eq hIM hIM hL hI.adapted (fun ω ↦ (hI.continuous ω).isCadlag)
      hI.adapted (fun ω ↦ (hI.continuous ω).isCadlag) hH hHb hH hHb,
    hA.stieltjesOperator_ae_eq hsqb] with ω h1 h2 h3 h4 t
  rw [← h1 t, h2 t, h3 t, h4 t, hI.bracket.toIsCadlagIncreasing.integral_eq_pathIntegral]
  simp only [sq]
  rfl

/-- **The first moment of a semimartingale integral**:
`E |∫_0^T H dX| ≤ 16 E (∫_0^T H² d[M])^{1/2} + E ∫_0^T |H| |dA|`. -/
theorem IsSemimartingaleIntegral.lintegral_enorm_le (hY : IsSemimartingaleIntegral 𝓕 P X H Y)
    (hX : IsSemimartingaleDecomposition 𝓕 P X M A) (hB : IsLocalBracket 𝓕 P M B) (T : ℝ≥0) :
    ∫⁻ ω, ‖Y T ω‖ₑ ∂P
      ≤ bdgConst 1 * ∫⁻ ω, (∫⁻ s, ‖H (s, ω)‖ₑ ^ 2 ∂hB.pathMeasure T ω) ^ (1 / 2 : ℝ) ∂P
        + ∫⁻ ω, ∫⁻ s, ‖H (s, ω)‖ₑ ∂hX.finiteVariation.variation.pathMeasure T ω ∂P := by
  have hH := hY.predictable
  have hI : IsIntegrandFor 𝓕 P M B H :=
    ⟨hX.localMartingale, hX.adapted, hX.continuous, hX.zero, hB, hH, hY.locallyBounded⟩
  obtain ⟨N, hN⟩ := hI.exists_isLocalMartingaleIntegral
  obtain ⟨D, hD, hDe⟩ := hN.exists_isLocalBracket_sq
  have hNm : Measurable fun ω ↦ ‖N T ω‖ₑ := ((hN.adapted T).mono (𝓕.le T)).eNorm
  have h1 : ∫⁻ ω, ‖Y T ω‖ₑ ∂P ≤ ∫⁻ ω, ‖N T ω‖ₑ ∂P
      + ∫⁻ ω, ∫⁻ s, ‖H (s, ω)‖ₑ ∂hX.finiteVariation.variation.pathMeasure T ω ∂P := by
    rw [← lintegral_add_left hNm]
    refine lintegral_mono_ae ?_
    filter_upwards [hY.eq_add_of_decomposition hX hN] with ω h
    rw [h T]
    exact (eNorm_add_le _ _).trans (add_le_add le_rfl
      (hX.finiteVariation.toIsCadlagFiniteVariation.eNorm_integral_le hH T ω))
  refine h1.trans (add_le_add ?_ le_rfl)
  have h2 := hD.lintegral_runningSup_rpow_le hN.isLocalMartingale hN.adapted hN.continuous hN.zero
    one_pos T
  simp only [ENNReal.rpow_one] at h2
  refine (lintegral_mono fun ω ↦ enorm_le_runningSup (fun t ↦ N t ω) le_rfl).trans
    (h2.trans (mul_le_mul_right (le_of_eq (lintegral_congr_ae ?_)) _))
  filter_upwards [hDe, hY.locallyBounded.ae_isPathBounded] with ω h hb
  have hsq : StronglyMeasurable[𝓕.predictable] fun z ↦ H z ^ 2 := by
    simpa only [sq] using hH.fun_mul hH
  have hbsq : IsPathBounded (fun z ↦ H z ^ 2) ω := fun t ↦ (hb t).imp' (· ^ 2) fun C hC s hs ↦ by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC s hs) 2
  rw [h T, IsCadlagIncreasing.pathIntegral,
    ofReal_integral_eq_lintegral_ofReal
      (hB.toIsCadlagIncreasing.integrable_pathMeasure hsq hbsq T)
      (.of_forall fun _ ↦ sq_nonneg _)]
  simp only [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
    sq_abs]

end MathFinLib
