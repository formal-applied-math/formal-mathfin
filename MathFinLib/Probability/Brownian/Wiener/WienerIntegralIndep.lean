/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Wiener.WienerIntegralFiltration
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# Wiener integrals against independent Brownian motions are independent

Each pre-Brownian motion `B` generates the σ-algebra `processSigma B` on `Ω`, the pullback of
the product σ-algebra on the path space. A Wiener integral against `B` of a deterministic kernel
is measurable for it (the step increments are, and `mem_lpMeas_of_stepIndicator` closes), so
the Doob–Dynkin lemma (`StronglyMeasurable.exists_eq_measurable_comp`) factors it through the
path, and `IndepFun.comp` transports the assumed independence of the two motions' paths.

## Main definitions

* `processSigma`: the σ-algebra a process generates, as a pullback of the path-space σ-algebra.

## Main results

* `indepFun_wienerIntegral_of_indepFun`: for pre-Brownian motions `B₁`, `B₂` whose path maps are
  independent and deterministic kernels `f`, `g`, the Wiener integrals `∫₀ᵀ f dB¹` and
  `∫₀ᵀ g dB²` are independent.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  section 3.2

## Tags

Wiener integral, independent Brownian motions, Doob–Dynkin lemma, path σ-algebra, deterministic
kernel, MSC 60H05, MSC 60G15
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory
open scoped NNReal
open WienerIntegralL2

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B B₁ B₂ : ℝ≥0 → Ω → ℝ}

/-- The σ-algebra a process `B` generates, as the pullback of the product σ-algebra on the
path space. -/
abbrev processSigma (B : ℝ≥0 → Ω → ℝ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω s' ↦ B s' ω) (inferInstanceAs (MeasurableSpace (ℝ≥0 → ℝ)))

/-- Each coordinate `B s` is measurable for the σ-algebra the process generates: it is the path
map followed by evaluation at `s`. -/
lemma measurable_processSigma (B : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) :
    Measurable[processSigma B] (B s) :=
  fun t ht ↦ ⟨(fun f : ℝ≥0 → ℝ ↦ f s) ⁻¹' t, measurable_pi_apply s ht, rfl⟩

/-- Each coordinate `B s` of a process with measurable coordinates is strongly measurable for the
σ-algebra the process generates. -/
lemma stronglyMeasurable_processSigma (B : ℝ≥0 → Ω → ℝ)
    (hBm : ∀ s, Measurable (B s)) (s : ℝ≥0) :
    StronglyMeasurable[processSigma B] (B s) := by
  rw [stronglyMeasurable_iff_measurable_separable]
  exact ⟨measurable_processSigma B s,
    StronglyMeasurable.isSeparable_range (Measurable.stronglyMeasurable (hBm s))⟩

lemma aestronglyMeasurable_wienerIntegral_processSigma (hB : IsPreBrownianReal B μ)
    (hBm : ∀ s, Measurable (B s)) (T : ℝ≥0)
    (f : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)))) :
    AEStronglyMeasurable[processSigma B] (fun ω ↦ (wienerIntegralLp B hB T f) ω) μ := by
  have hΦ : (wienerIntegralLp B hB T f) ∈ lpMeas ℝ ℝ (processSigma B) 2 μ := by
    have hm : processSigma B ≤ mΩ := (measurable_pi_iff.2 hBm).comap_le
    refine mem_lpMeas_of_stepIndicator hm (wienerIntegralLp B hB T) (fun i ↦ ?_) f
    rw [wienerIntegralLp_stepIndicator]
    exact wienerIncrementLp_mem_lpMeas hB i
      (stronglyMeasurable_processSigma B hBm i.1.1)
      (stronglyMeasurable_processSigma B hBm i.1.2)
  exact mem_lpMeas_iff_aestronglyMeasurable.1 hΦ

/-- **Wiener integrals against independent motions are independent.** For pre-Brownian
motions `B₁`, `B₂` whose path maps are independent, and deterministic kernels `f`, `g` over
`(0, T]`, the Wiener integrals `∫₀ᵀ f dB¹` and `∫₀ᵀ g dB²` are independent. -/
theorem indepFun_wienerIntegral_of_indepFun (hB₁ : IsPreBrownianReal B₁ μ)
    (hB₂ : IsPreBrownianReal B₂ μ) (h₁m : ∀ s, Measurable (B₁ s)) (h₂m : ∀ s, Measurable (B₂ s))
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) μ) (T : ℝ≥0)
    (f : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))))
    (g : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)))) :
    IndepFun (fun ω ↦ (wienerIntegralLp B₁ hB₁ T f) ω)
      (fun ω ↦ (wienerIntegralLp B₂ hB₂ T g) ω) μ := by
  obtain ⟨p₁, hp₁m, hp₁e⟩ :=
    aestronglyMeasurable_wienerIntegral_processSigma hB₁ h₁m T f
  obtain ⟨p₂, hp₂m, hp₂e⟩ :=
    aestronglyMeasurable_wienerIntegral_processSigma hB₂ h₂m T g
  obtain ⟨q₁, hq₁m, hq₁c⟩ := hp₁m.exists_eq_measurable_comp
  obtain ⟨q₂, hq₂m, hq₂c⟩ := hp₂m.exists_eq_measurable_comp
  have hind' := hind.comp hq₁m.measurable hq₂m.measurable
  refine hind'.congr ?_ ?_
  · rw [← hq₁c]
    exact hp₁e.symm
  · rw [← hq₂c]
    exact hp₂e.symm

end MathFinLib
