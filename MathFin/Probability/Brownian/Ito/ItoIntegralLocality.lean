/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Probability.Brownian.Ito.IntegralBase
public import MathFin.Probability.Brownian.Ito.ItoIntegralBrownian
public import MathFin.Probability.Brownian.Ito.Filtered.CommonLift
public import MathFin.Probability.Brownian.Ito.Filtered.CommonLocality

/-!
# Locality of the Itô integral for the natural filtration

The Itô integral is linear over the `𝓕_a`-measurable random scalars, provided the integrand lives
on `(a, T]` (`∫₀ᵀ Z·φ dB = Z·∫₀ᵀ φ dB`), and an integrand on one side of a time `u` has an
integral on that side too. The proofs, for an arbitrary filtration `ℱ` against which `B` is a
Brownian motion, are in `MathFin.FilteredIto.CommonLocality`, together with the scaling operator
`smulAdaptedCLM`, the integrand `smulAdapted`, the restriction `restrictAfterCLM` and the
restarted simple process `afterStepSP`.

This file states the results for the natural filtration, about the natural `itoIntegralCLM` and
`itoProcessCLM`. These are equal to the filtered ones at `natFiltration hBmeas`
(`CommonLift.integral_natural_eq`, `CommonLift.process_natural_eq`), and each theorem is the
corresponding filtered theorem read through that equality.

## Main results

* `itoIntegralCLM_smulAdapted` — **`𝓕_a`-linearity** for a bounded factor.
* `itoIntegralCLM_smulAdapted_of_memLp` — the same for an unbounded factor, under the
  integrand-side hypothesis `Z·φ ∈ L²(trim)`.
* `itoIntegralCLM_smul_of_memLp` — and under the sample-side hypothesis
  `Z·∫₀ᵀ φ dB ∈ L²(μ)` instead.
* `itoProcessCLM_eq_zero_of_vanishes_before` — an integrand switched on only after `u` has
  `(φ●B)_u = 0`.
* `itoIntegralCLM_eq_itoProcessCLM_of_vanishes_after` — one switched off after `u` has
  `∫₀ᵀ φ dB = (φ●B)_u`, hence a `𝓕_u`-measurable integral.
* `itoIntegralCLM_restrictAfterCLM` — restricting an integrand to `(u,T]` subtracts exactly
  `(φ●B)_u` from its integral.

## References

* [I. Karatzas and S. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991]

## Tags

locality of stochastic integral, Itô integral, adapted scalar, predictable process,
time locality, MSC 60H05, MSC 60G07
-/

@[expose] public section

open MathFin.ItoIntegralL2 (natFiltration)
open MathFin.FilteredIto.CommonPredictable (trimMeasureT)
open MathFin.FilteredIto.CommonLift (integral_natural_eq process_natural_eq)
open MathFin.FilteredIto.CommonLocality (smulAdapted restrictAfterCLM)
namespace MathFin

open MeasureTheory ProbabilityTheory ItoIntegralCLM ItoIntegralL2 ItoIntegralProcessGeneral
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)

/-- **`𝓕_a`-linearity of the Itô integral.** A bounded `𝓕_a`-measurable factor
passes through the stochastic integral of an integrand supported on `(a, T]`. -/
theorem itoIntegralCLM_smulAdapted (T a : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (Z : Ω → ℝ) (hZm : Measurable[ItoIntegralL2.natFiltration hBmeas a] Z)
    (C : ℝ) (hZb : ∀ ω, |Z ω| ≤ C)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)))
    (hφ : ∀ᵐ p ∂(trimMeasureT (μ := μ) T (natFiltration hBmeas)), p.1 ≤ a → φ p = 0) :
    ⇑(itoIntegralCLM hB T hBmeas (smulAdapted T a hBmeas Z hZm C hZb φ))
      =ᵐ[μ] fun ω ↦ Z ω * itoIntegralCLM hB T hBmeas φ ω := by
  simp only [← integral_natural_eq hB hBmeas T]
  exact FilteredIto.CommonLocality.itoIntegralCLM_T_smulAdapted (hB.isFilteredPreBrownian hBmeas)
    T a hBmeas Z hZm C hZb φ hφ

/-- **Unbounded `Z`.** The hypothesis is exactly that the *product* `Z·φ` is a
legitimate `L²` integrand; nothing is assumed about the moments of `Z` alone.
Localise on the `𝓕_a`-sets `{|Z| ≤ M}`: on each of them the bounded theorem
applies twice — with factor `𝟙_{|Z|≤M}` against the integrand `Z·φ`, and with
factor `𝟙_{|Z|≤M}·Z` against `φ` — and the two scaled integrands coincide. The
sets exhaust `Ω`, so the a.e. identities glue. -/
theorem itoIntegralCLM_smulAdapted_of_memLp (T a : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (Z : Ω → ℝ) (hZm : Measurable[ItoIntegralL2.natFiltration hBmeas a] Z)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)))
    (hφ : ∀ᵐ p ∂(trimMeasureT (μ := μ) T (natFiltration hBmeas)), p.1 ≤ a → φ p = 0)
    (hZφ : MemLp (fun p : ℝ≥0 × Ω ↦ Z p.2 * φ p) 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)))
        :
    ⇑(itoIntegralCLM hB T hBmeas (hZφ.toLp _))
      =ᵐ[μ] fun ω ↦ Z ω * itoIntegralCLM hB T hBmeas φ ω := by
  simp only [← integral_natural_eq hB hBmeas T]
  exact FilteredIto.CommonLocality.itoIntegralCLM_T_smulAdapted_of_memLp
    (hB.isFilteredPreBrownian hBmeas) T a hBmeas Z hZm φ hφ hZφ

/-- **The hypothesis in its sample-side form.** `itoIntegralCLM_smulAdapted_of_memLp`
asks for `Z·φ ∈ L²(trim)`; a caller whose `φ` came out of an Itô formula knows nothing
about it, but does know `∫φ dB`, and so can offer `Z·∫φ dB ∈ L²(μ)` instead. The Itô
isometry makes these the same requirement: truncating `Z` at level `M` gives genuine
integrands `𝟙_{|Z|≤M}·Z·φ` whose energies *are* the sample-side energies
`‖𝟙_{|Z|≤M}·Z·∫φ dB‖ ≤ ‖Z·∫φ dB‖`, uniformly bounded; they converge pointwise to `Z·φ`,
so Fatou bounds its energy too. The extra `⇑ψ =ᵐ Z·φ` conclusion is what lets a caller
inherit the *support* of `φ`. -/
theorem itoIntegralCLM_smul_of_memLp (T a : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (Z : Ω → ℝ) (hZm : Measurable[ItoIntegralL2.natFiltration hBmeas a] Z)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)))
    (hφ : ∀ᵐ p ∂(trimMeasureT (μ := μ) T (natFiltration hBmeas)), p.1 ≤ a → φ p = 0)
    (hZI : MemLp (fun ω ↦ Z ω * itoIntegralCLM hB T hBmeas φ ω) 2 μ) :
    ∃ ψ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)),
      (⇑ψ =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)] fun p ↦ Z p.2 * φ p) ∧
      ⇑(itoIntegralCLM hB T hBmeas ψ)
        =ᵐ[μ] fun ω ↦ Z ω * itoIntegralCLM hB T hBmeas φ ω := by
  simp only [← integral_natural_eq hB hBmeas T] at hZI ⊢
  exact FilteredIto.CommonLocality.itoIntegralCLM_T_smul_of_memLp (hB.isFilteredPreBrownian hBmeas)
    T a hBmeas Z hZm φ hφ hZI

/-- **An integrand switched on only after `u` has not yet moved at `u`.** By the
time-indexed Itô isometry the energy of `(φ●B)_u` is `∫_{(0,u]} φ²`, which vanishes
when `φ` does. -/
theorem itoProcessCLM_eq_zero_of_vanishes_before (T u : ℝ≥0) (huT : u ≤ T)
    (hBmeas : ∀ t, Measurable (B t)) (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)))
    (hφ : ∀ᵐ p ∂(trimMeasureT (μ := μ) T (natFiltration hBmeas)), p.1 ≤ u → φ p = 0) :
    itoProcessCLM hB T u hBmeas φ = 0 := by
  rw [← process_natural_eq hB hBmeas T u]
  exact FilteredIto.CommonLocality.itoProcessCLM_eq_zero_of_vanishes_before
    (hB.isFilteredPreBrownian hBmeas) T u huT hBmeas φ hφ

/-- **An integrand switched off after `u` has already finished at `u`**: its Itô
integral over `[0,T]` is the Itô-integral *process* at time `u`, hence
`𝓕_u`-measurable. The energy of `(φ●B)_u` is `∫_{(0,u]} φ² = ‖φ‖² = ‖∫₀ᵀ φ dB‖²`, so
the `𝓕_u`-projection of `∫₀ᵀ φ dB` has full norm — and an orthogonal projection that
preserves the norm is the identity on that vector. -/
theorem itoIntegralCLM_eq_itoProcessCLM_of_vanishes_after (T u : ℝ≥0) (huT : u ≤ T)
    (hBmeas : ∀ t, Measurable (B t)) (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)))
    (hφ : ∀ᵐ p ∂(trimMeasureT (μ := μ) T (natFiltration hBmeas)), u < p.1 → φ p = 0) :
    itoIntegralCLM hB T hBmeas φ = itoProcessCLM hB T u hBmeas φ := by
  rw [← integral_natural_eq hB hBmeas T, ← process_natural_eq hB hBmeas T u]
  exact FilteredIto.CommonLocality.itoIntegralCLM_T_eq_itoProcessCLM_of_vanishes_after
    (hB.isFilteredPreBrownian hBmeas) T u huT hBmeas φ hφ

/-- **Restricting an integrand to `(u,T]` removes exactly the past of the integral.**
`∫₀ᵀ 𝟙_{(u,T]}·φ dB = ∫₀ᵀ φ dB − (φ●B)_u`: the complementary piece `𝟙_{(0,u]}·φ` is
switched off after `u`, so its integral is the process value at `u`
(`itoIntegralCLM_eq_itoProcessCLM_of_vanishes_after`), and the restriction itself
contributes nothing at `u` (`itoProcessCLM_eq_zero_of_vanishes_before`). This is the
lemma that converts a terminal Itô identity into one for an inner increment. -/
theorem itoIntegralCLM_restrictAfterCLM (T u : ℝ≥0) (huT : u ≤ T)
    (hBmeas : ∀ t, Measurable (B t)) (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))) :
    itoIntegralCLM hB T hBmeas (restrictAfterCLM T u hBmeas φ)
      = itoIntegralCLM hB T hBmeas φ - itoProcessCLM hB T u hBmeas φ := by
  simp only [← integral_natural_eq hB hBmeas T, ← process_natural_eq hB hBmeas T u]
  exact FilteredIto.CommonLocality.itoIntegralCLM_T_restrictAfterCLM
    (hB.isFilteredPreBrownian hBmeas) T u huT hBmeas φ

end MathFin
