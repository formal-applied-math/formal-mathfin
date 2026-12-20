/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Probability.Martingale.Basic

/-!
# Coordinates of a martingale

A finite vector of real processes is a martingale exactly when each coordinate is a martingale.
Integrability is coordinatewise, and conditional expectation commutes with each projection.

## Main results

* `MeasureTheory.stronglyMeasurable_toLp_pi` assembles a measurable Euclidean vector.
* `MeasureTheory.martingale_euclidean_iff` tests a Euclidean martingale coordinatewise.

## References

* [D. Williams, *Probability with Martingales*][Williams1991]

## Tags

martingale, conditional expectation, finite-dimensional processes, MSC 60G44
-/

@[expose] public section

namespace MeasureTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω}

/-- A finite vector is strongly measurable when its coordinates are strongly measurable. -/
theorem stronglyMeasurable_toLp_pi [Finite ι] {f : ι → Ω → ℝ}
    (hf : ∀ i, StronglyMeasurable (f i)) :
    StronglyMeasurable (fun ω ↦ (WithLp.toLp 2 (fun i ↦ f i ω) : EuclideanSpace ℝ ι)) := by
  let _ := Fintype.ofFinite ι
  exact (EuclideanSpace.equiv ι ℝ).symm.continuous.comp_stronglyMeasurable
    ((measurable_pi_iff.mpr fun i ↦ (hf i).measurable).stronglyMeasurable)

/-- A finite-dimensional Euclidean process is a martingale exactly when every coordinate is. -/
theorem martingale_euclidean_iff [Fintype ι] {κ : Type*} [Preorder κ] {𝓕 : Filtration κ mΩ}
    {μ : Measure Ω} {f : κ → Ω → EuclideanSpace ℝ ι} :
    Martingale f 𝓕 μ ↔ ∀ i, Martingale (fun t ω ↦ f t ω i) 𝓕 μ := by
  constructor
  · intro hf i
    let p := EuclideanSpace.proj (𝕜 := ℝ) i
    refine ⟨fun t ↦ p.continuous.comp_stronglyMeasurable (hf.stronglyMeasurable t),
      fun s t hst ↦ ?_⟩
    exact (p.comp_condExp_comm (m := 𝓕 s) (hf.integrable t)).symm.trans
      ((hf.condExp_ae_eq hst).fun_comp p)
  · intro hf
    refine ⟨fun t ↦ ?_, fun s t hst ↦ ?_⟩
    · simpa using stronglyMeasurable_toLp_pi (fun i ↦ (hf i).stronglyMeasurable t)
    · have hint : Integrable (f t) μ :=
        (EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap.integrable_comp
          (Integrable.of_eval fun i ↦ (hf i).integrable t)
      have hp (i : ι) : (fun ω ↦ μ[f t | 𝓕 s] ω i) =ᵐ[μ] fun ω ↦ f s ω i :=
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_condExp_comm (m := 𝓕 s) hint).trans
          ((hf i).condExp_ae_eq hst)
      filter_upwards [ae_all_iff.mpr hp] with ω hω
      ext i
      exact hω i

end MeasureTheory
