/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoDifferential
public import MathFinLib.Probability.Brownian.SDE.WeakSolution

/-!
# Solutions of a stochastic differential equation as Itô processes

For coefficients that can be integrated along continuous paths, `X` solves
`dX = b(t, X) dt + σ(t, X) dB` on `[0, T]` from `y` exactly when it is continuous and adapted,
starts from `y` almost surely, and each coordinate has the Itô differential that the equation
prescribes. With this the rules for Itô
differentials apply to solutions: Itô's formula, the product rule, comparison.

## Main results

* `IsSDESolution.hasItoDifferential`: the coordinates of a solution have Itô differentials.
* `isSDESolution_iff_hasItoDifferential`: the two forms of the equation are equivalent, for
  coefficients that are integrable along continuous paths.
* `IsSDESolution.of_nullAugmentation`: a solution on the filtration with the null sets added, if it
  is adapted to the filtration itself, is a solution there.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Definition 5.2.1

## Tags

stochastic differential equation, Itô process, MSC 60H10
-/

@[expose] public section

noncomputable section

namespace MathFinLib.FilteredIto

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.AdaptedDrift (driftPath)
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.LocalIto
open MathFinLib.FilteredIto.CommonPredictable (timeMeasureT)
open scoped NNReal ENNReal

variable {Ω ι J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [Finite ι] [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianFamily B ℱ μ} {b : ℝ≥0 → (ι → ℝ) → ι → ℝ} {σ : ℝ≥0 → (ι → ℝ) → ι → J → ℝ}
  {T : ℝ≥0} {y : Ω → ι → ℝ} {X : ℝ≥0 → Ω → ι → ℝ}

/-- **The coordinates of a solution have Itô differentials**: `dXⁱ = bⁱ(t, X) dt + ∑ⱼ σⁱʲ(t, X) dBʲ`
on `[0, T]`. Of the coefficients only the measurability of the drift is used. -/
theorem IsSDESolution.hasItoDifferential (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hb : Measurable (Function.uncurry b)) (h : IsSDESolution hB b σ T y X) (i : ι) :
    HasItoDifferential hB T (fun t ω ↦ X t ω i) (fun s ω ↦ b s (X s ω) i)
      fun j s ω ↦ σ s (X s ω) i j := by
  refine .of_eq (x := fun ω ↦ X 0 ω i) ((measurable_pi_apply i).comp (h.adapted 0).measurable)
    ⟨_, isStronglyPredictable_comp (f := fun s x ↦ b s x i) ((measurable_pi_apply i).comp hb)
      h.adapted h.continuous, fun ω ↦ memLp_one_iff_integrable.2 (h.drift i ω),
      ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl⟩ (h.diffusion i)
    (fun j ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl) ?_
  filter_upwards [h.equation, h.zero_ae hBc] with ω h1 h2 t ht
  have h3 := h1 t ht i
  rw [← h2] at h3
  exact h3

/-- **The two forms of the equation.** For coefficients that are integrable along continuous paths,
a process solves the equation on `[0, T]` from `y` exactly when it is adapted with continuous paths,
starts from `y` almost surely, and its coordinates have the Itô differentials of the equation. -/
theorem isSDESolution_iff_hasItoDifferential (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hc : PathIntegrableCoeff b σ T) :
    IsSDESolution hB b σ T y X ↔ StronglyAdapted ℱ X ∧ (∀ ω, Continuous fun t ↦ X t ω) ∧
      X 0 =ᵐ[μ] y ∧ ∀ i, HasItoDifferential hB T (fun t ω ↦ X t ω i) (fun s ω ↦ b s (X s ω) i)
        fun j s ω ↦ σ s (X s ω) i j := by
  refine ⟨fun h ↦ ⟨h.adapted, h.continuous, h.zero_ae hBc,
    h.hasItoDifferential hBc hc.measurable_drift⟩, ?_⟩
  rintro ⟨hX, hXc, h0, h⟩
  have hσ := hc.pathwiseSquareIntegrable hX hXc
  have h1 (i : ι) : ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω i = y ω i
      + ∫ s in Ioc 0 t, b s (X s ω) i ∂timeMeasure
      + ∑ j, localItoMod (hB.filtered j) (hσ i j) t ω := by
    obtain ⟨x, a', σ', hσ', -, -, -, hae, hσe, he⟩ := h i
    filter_upwards [he, hae, h0,
      ae_all_iff.2 fun j ↦ localItoMod_zero_ae (hB.filtered j) (hBc j) (hσ' j),
      ae_all_iff.2 fun j ↦ localItoMod_congr (hB.filtered j) (hBc j) (hσ i j) (hσ' j) (hσe j)]
      with ω h1 h2 h3 h4 h5 t ht
    have h6 : X 0 ω i = x ω := by
      have h7 := h1 0 zero_le
      rwa [Finset.sum_eq_zero fun j _ ↦ h4 j, driftPath, Ioc_self, setIntegral_empty, add_zero,
        add_zero] at h7
    have h8 := h1 t ht
    rw [driftPath_congr_ae (v := fun s ω ↦ b s (X s ω) i) h2 ht, ← h6, h3,
      Finset.sum_congr rfl fun j _ ↦ h5 j t ht] at h8
    exact h8
  exact ⟨hX, hXc, fun i ω ↦ hc.drift (hXc ω) i, hσ,
    (ae_all_iff.2 h1).mono fun ω h t ht i ↦ h i t ht⟩

/-- **A solution on the filtration with the null sets added is a solution on the filtration
itself**, if it is adapted there. Existence theorems ask for the null sets, to have a version that
is continuous on every path. A solution that is given by a formula does not need them. -/
theorem IsSDESolution.of_nullAugmentation (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hc : PathIntegrableCoeff b σ T) (hX : StronglyAdapted ℱ X)
    (h : IsSDESolution hB.nullAugmentation b σ T y X) : IsSDESolution hB b σ T y X where
  adapted := hX
  continuous := h.continuous
  drift := h.drift
  diffusion := hc.pathwiseSquareIntegrable hX h.continuous
  equation := by
    filter_upwards [h.equation, ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦
      localItoMod_eq_of_le_filtration (fun _ ↦ le_sup_left) (hB.filtered j)
        (hB.nullAugmentation.filtered j) (hBc j) (hc.pathwiseSquareIntegrable hX h.continuous i j)
        (h.diffusion i j)] with ω h1 h2 t ht i
    rw [h1 t ht i, Finset.sum_congr rfl fun j _ ↦ h2 i j t ht]

end MathFinLib.FilteredIto
