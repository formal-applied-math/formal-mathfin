/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# Paying at default: the compensator of a default time

A default time `τ > 0` is a stopping time, with no further assumption: it need not have an
intensity, and it may be announced or come as a surprise. Protection up to `T` pays `Z_τ` at the
default if `τ ≤ T`, where `Z ≥ 0` is a predictable (already discounted) amount. What is it worth?

The process `1_{τ ≤ t}` has a predictable compensator `Λ`. The protection is worth

`E[Z_τ 1_{τ ≤ T}] = E ∫_{(0, T]} Z dΛ`,

for every maturity `T` and every amount `Z`, and up to indistinguishability `Λ` is the only
predictable increasing process with this property. With `Z = 1`: the probability of default up to
`T` is `E Λ_T`.

Up to indistinguishability `Λ` does not grow after the default. In the Cox model of
`Models/Credit/CoxConstruction` with a continuous hazard process `Γ` it is `Γ` stopped at `τ`, for
the market information enlarged by the default history. Neither is proved here. If `Λ_t = ∫₀ᵗ λ_s
1_{s ≤ τ} ds`, the formula is the usual pricing rule with the default intensity `λ`.

The mean is taken under one given law, which has to be a pricing law if the result is to be a price.
The filtration satisfies the usual conditions. How `Λ` is calibrated to quoted spreads is not part
of the example.

## Main results

* `isCompensator_defaultProcess_iff`: the compensator of the default is what prices protection.
* `exists_compensator_defaultProcess`: every default time has a compensator.
* `measure_default_eq_lintegral`: the probability of default is the mean of the compensator.
* `compensator_defaultProcess_ae_eq`: the compensator is unique.

## References

* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapter III

## Tags

default time, default intensity, credit protection, predictable compensator, hazard process,
JEL G12, MSC 60G07, MSC 91G40
-/

@[expose] public section

namespace MathFinLib.Examples.DefaultCompensator

open MeasureTheory ProbabilityTheory Filter Set
open MathFinLib.Cox
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {Λ Λ' : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0}

/-- The measure of the path is the unit mass at the default, if it happens up to `T`. -/
private lemma lintegral_pathMeasure (hτ : IsStoppingTime 𝓕 τ) (h0 : ∀ ω, 0 < τ ω) (T : ℝ≥0)
    {f : ℝ≥0 → ℝ≥0∞} (hf : Measurable f) (ω : Ω) :
    ∫⁻ t, f t ∂(isCadlagIncreasing_defaultProcess hτ h0).pathMeasure T ω =
      {ω | τ ω ≤ T}.indicator (fun ω ↦ f (τ ω).untopA) ω := by
  have hN := isCadlagIncreasing_defaultProcess hτ h0
  rcases le_or_gt (τ ω) T with h | h
  · rw [indicator_of_mem (s := {ω | τ ω ≤ T}) h]
    have h1 : ((τ ω).untopA : WithTop ℝ≥0) = τ ω := by
      rw [WithTop.untopA_eq_untop (ne_top_of_le_ne_top WithTop.coe_ne_top h), WithTop.coe_untop]
    set u := (τ ω).untopA
    have h2 : hN.pathMeasure T ω = Measure.dirac u := by
      refine Measure.ext_of_Iic _ _ fun x ↦ ?_
      rw [hN.pathMeasure_Iic, Measure.dirac_apply' _ measurableSet_Iic]
      have huT : u ≤ T := WithTop.coe_le_coe.1 (h1.trans_le h)
      rcases le_or_gt u x with h3 | h3
      · rw [indicator_of_mem (mem_Iic.2 h3), defaultProcess_of_le
          (h1.symm.trans_le (WithTop.coe_le_coe.2 (le_min h3 huT))), ENNReal.ofReal_one,
          Pi.one_apply]
      · rw [indicator_of_notMem (notMem_Iic.2 h3), defaultProcess_of_lt
          ((WithTop.coe_lt_coe.2 ((min_le_left _ _).trans_lt h3)).trans_eq h1),
          ENNReal.ofReal_zero]
    rw [h2, lintegral_dirac' _ hf]
  · rw [indicator_of_notMem (s := {ω | τ ω ≤ T}) (not_le.2 h)]
    have h2 : hN.pathMeasure T ω = 0 := by
      rw [← Measure.measure_univ_eq_zero, hN.pathMeasure_univ, defaultProcess_of_lt h,
        ENNReal.ofReal_zero]
    rw [h2, lintegral_zero_measure]

/-- The Doléans measure of `1_{τ ≤ t}` prices the protection. -/
private lemma lintegral_doleans_defaultProcess [IsFiniteMeasure P] (hτ : IsStoppingTime 𝓕 τ)
    (h0 : ∀ ω, 0 < τ ω) (T : ℝ≥0) {Z : ℝ≥0 × Ω → ℝ≥0∞} (hZ : Measurable[𝓕.predictable] Z) :
    ∫⁻ z, Z z ∂(isCadlagIncreasing_defaultProcess hτ h0).doleans T P =
      ∫⁻ ω in {ω | τ ω ≤ T}, Z ((τ ω).untopA, ω) ∂P := by
  rw [IsCadlagIncreasing.lintegral_doleans _ T hZ, ← lintegral_indicator (𝓕.le T _ (hτ T))]
  exact lintegral_congr fun ω ↦ lintegral_pathMeasure hτ h0 T
    ((hZ.mono 𝓕.predictable_le_prod le_rfl).comp measurable_prodMk_right) ω

variable [IsFiniteMeasure P] [𝓕.IsComplete P] [𝓕.IsRightContinuous]

/-- **The compensator is what prices protection.** A predictable increasing process `Λ` is the
compensator of `1_{τ ≤ t}` if and only if `E[Z_τ 1_{τ ≤ T}] = E ∫_{(0, T]} Z dΛ` for all maturities
`T` and all predictable amounts `Z ≥ 0`. -/
theorem isCompensator_defaultProcess_iff (hτ : IsStoppingTime 𝓕 τ) (h0 : ∀ ω, 0 < τ ω)
    (hΛ : IsCadlagIncreasing 𝓕 Λ) (hp : IsStronglyPredictable 𝓕 Λ) :
    IsCompensator 𝓕 P (defaultProcess τ) Λ ↔
      ∀ (T : ℝ≥0) (Z : ℝ≥0 × Ω → ℝ≥0∞), Measurable[𝓕.predictable] Z →
        ∫⁻ ω in {ω | τ ω ≤ T}, Z ((τ ω).untopA, ω) ∂P =
          ∫⁻ ω, ∫⁻ t, Z (t, ω) ∂hΛ.pathMeasure T ω ∂P := by
  rw [isCompensator_iff_doleans_eq (isCadlagIncreasing_defaultProcess hτ h0) hΛ hp]
  refine forall_congr' fun T ↦ ⟨fun h Z hZ ↦ ?_, fun h ↦ ?_⟩
  · rw [← lintegral_doleans_defaultProcess hτ h0 T hZ, h, hΛ.lintegral_doleans T hZ]
  · refine @Measure.ext _ 𝓕.predictable _ _ fun S hS ↦ ?_
    have hZ : Measurable[𝓕.predictable] (S.indicator (1 : ℝ≥0 × Ω → ℝ≥0∞)) :=
      (@measurable_const _ _ _ 𝓕.predictable (1 : ℝ≥0∞)).indicator hS
    have h1 := h _ hZ
    rw [← lintegral_doleans_defaultProcess hτ h0 T hZ, ← hΛ.lintegral_doleans T hZ] at h1
    simpa only [@lintegral_indicator_one _ 𝓕.predictable _ _ hS] using h1

/-- **Every default time has a compensator**, and it prices protection for all maturities and all
predictable amounts at once. -/
theorem exists_compensator_defaultProcess (hτ : IsStoppingTime 𝓕 τ) (h0 : ∀ ω, 0 < τ ω) :
    ∃ (Λ : ℝ≥0 → Ω → ℝ) (hΛ : IsCadlagIncreasing 𝓕 Λ), IsCompensator 𝓕 P (defaultProcess τ) Λ ∧
      ∀ (T : ℝ≥0) (Z : ℝ≥0 × Ω → ℝ≥0∞), Measurable[𝓕.predictable] Z →
        ∫⁻ ω in {ω | τ ω ≤ T}, Z ((τ ω).untopA, ω) ∂P =
          ∫⁻ ω, ∫⁻ t, Z (t, ω) ∂hΛ.pathMeasure T ω ∂P := by
  have hN := isCadlagIncreasing_defaultProcess hτ h0
  have hb : IsLocallyBounded 𝓕 P (Function.uncurry (defaultProcess τ)) :=
    isLocallyBounded_of_bounded (c := 1) fun ⟨t, ω⟩ ↦ by
      rcases le_or_gt (τ ω) t with h | h
      · simp [defaultProcess_of_le h]
      · simp [defaultProcess_of_lt h]
  obtain ⟨Λ, hΛ, h⟩ := hN.exists_isCompensator
    (hb.isLocallyDominated hN.adapted hN.isCadlagFiniteVariation.cadlag)
  exact ⟨Λ, hΛ, h, (isCompensator_defaultProcess_iff hτ h0 hΛ h.predictable).1 h⟩

/-- The probability of default up to `T` is the mean of the compensator. -/
theorem measure_default_eq_lintegral (hτ : IsStoppingTime 𝓕 τ) (h0 : ∀ ω, 0 < τ ω)
    (h : IsCompensator 𝓕 P (defaultProcess τ) Λ) (T : ℝ≥0) :
    P {ω | τ ω ≤ T} = ∫⁻ ω, ENNReal.ofReal (Λ T ω) ∂P := by
  rw [← h.lintegral_eq (isCadlagIncreasing_defaultProcess hτ h0) T,
    ← lintegral_indicator_one (𝓕.le T _ (hτ T))]
  refine lintegral_congr fun ω ↦ ?_
  rcases le_or_gt (τ ω) T with h1 | h1
  · rw [defaultProcess_of_le h1, indicator_of_mem (s := {ω | τ ω ≤ T}) h1, ENNReal.ofReal_one,
      Pi.one_apply]
  · rw [defaultProcess_of_lt h1, indicator_of_notMem (s := {ω | τ ω ≤ T}) (not_le.2 h1),
      ENNReal.ofReal_zero]

omit [𝓕.IsRightContinuous] in
/-- The compensator of the default is unique up to indistinguishability. -/
theorem compensator_defaultProcess_ae_eq (h : IsCompensator 𝓕 P (defaultProcess τ) Λ)
    (h' : IsCompensator 𝓕 P (defaultProcess τ) Λ') : ∀ᵐ ω ∂P, ∀ t, Λ t ω = Λ' t ω :=
  h.ae_eq h'

end MathFinLib.Examples.DefaultCompensator
