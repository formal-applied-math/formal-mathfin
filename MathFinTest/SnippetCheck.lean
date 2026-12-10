module

public import MathFin.Risk.DistortionRisk

open MeasureTheory Set
open MathFin

/-- A concave distortion function `g` (increasing, concave on `[0, 1]`, `g 0 = 0`, `g 1 = 1`)
gives a coherent risk measure on a finite probability space: `ρ_g(X) = ∫ X d(g ∘ P)`, the
Choquet integral, is monotone, cash invariant, positively homogeneous and subadditive. -/
theorem distortion_risk_coherent_thm {Ω : Type*} [Fintype Ω] {mΩ : MeasurableSpace Ω}
    [MeasurableSingletonClass Ω] {P : Measure Ω} [IsProbabilityMeasure P] {g : ℝ → ℝ}
    (hc : ConcaveOn ℝ (Icc 0 1) g) (hm : MonotoneOn g (Icc 0 1)) (h0 : g 0 = 0) (h1 : g 1 = 1) :
    IsCoherentRiskMeasure P (distortionRisk g P) :=
  isCoherentRiskMeasure_distortionRisk ⟨hc, hm, h0, h1⟩

/-- The Wang transform `g_λ(u) = Φ(Φ⁻¹(u) + λ)` is an increasing concave distortion for `λ ≥ 0`:
continuous on `[0, 1]` with `g 0 = 0` and `g 1 = 1`, with derivative
`exp (−λ Φ⁻¹(u) − λ² / 2)` on `(0, 1)`. -/
theorem wang_transform_distortion_thm {lam : ℝ} (hlam : 0 ≤ lam) :
    ConcaveOn ℝ (Icc 0 1) (wangTransform lam) ∧ MonotoneOn (wangTransform lam) (Icc 0 1) ∧
      wangTransform lam 0 = 0 ∧ wangTransform lam 1 = 1 ∧
      ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt (wangTransform lam)
        (Real.exp (-(lam * PhiInv u) - lam ^ 2 / 2)) u :=
  ⟨(isConcaveDistortion_wangTransform hlam).concaveOn,
    (isConcaveDistortion_wangTransform hlam).monotoneOn, wangTransform_zero lam,
    wangTransform_one lam, fun _ hu ↦ hasDerivAt_wangTransform hu⟩

/-- The Wang distortion risk measure of a finite loss is a coherent risk measure for `λ ≥ 0`. -/
theorem wang_risk_coherent_thm {Ω : Type*} [Fintype Ω] {mΩ : MeasurableSpace Ω}
    [MeasurableSingletonClass Ω] {P : Measure Ω} [IsProbabilityMeasure P] {lam : ℝ}
    (hlam : 0 ≤ lam) : IsCoherentRiskMeasure P (distortionRisk (wangTransform lam) P) :=
  isCoherentRiskMeasure_distortionRisk_wangTransform hlam

/-- **The Choquet integral of a submodular set function** on a finite set is the largest pairing
`∑ q X` with a vector `q` of its core, and is therefore subadditive. -/
theorem choquet_submodular_thm {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {ν : Finset Ω → ℝ} (hν : IsSubmodular ν) (h0 : ν ∅ = 0) (X Y : Ω → ℝ) :
    IsGreatest ((fun q ↦ ∑ ω, q ω * X ω) '' core ν) (choquet ν X) ∧
      choquet ν (fun ω ↦ X ω + Y ω) ≤ choquet ν X + choquet ν Y :=
  ⟨isGreatest_choquet hν h0 X, choquet_add_le hν h0 X Y⟩

