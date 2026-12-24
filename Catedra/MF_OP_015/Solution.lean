/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Models.StochVol.SABR.RightTail

/-!
# MF-OP-015, the comparator's solution

The statement of `Catedra/MF_OP_015/Challenge.lean`, repeated verbatim and proved from the library:
`MathFinLib.SABR.exists_space_isAbsorbedSABR` gives the process, and
`MathFinLib.SABR.sabr_right_tail_ge` is the expansion for every process.
-/

@[expose] public section

open MeasureTheory Filter Asymptotics
open MathFinLib.SABR MathFinLib.FilteredIto.CommonNoise
open scoped NNReal

/-- **MF-OP-015: the `k ^ (3 / 2)` correction to the right tail of absorbed SABR** (Conjecture 8.1
of Cao and Huang 2026). Let `β ∈ (0, 1)`, `ρ ∈ (-1, 0)` and `ν, α, f₀, T > 0`. Some filtered
probability space with two independent Brownian motions with continuous paths carries a SABR process
`F` absorbed at zero, and for every such process on any such space, as `k → ∞`,

`-log P(F_T ≥ f₀ eᵏ) = c₋ k² + c_{3/2} k ^ (3 / 2) + o(k ^ (3 / 2))`,

where `c₋ = (1 - β)² / (2 ν² T (1 - ρ²))` and
`c_{3/2} = √(2 β) (1 - β) |ρ| / (ν (1 - ρ²) √T)`. -/
theorem MathFinLibFrontier.sabr_rightTail_correction {β ν ρ α f₀ : ℝ} {T : ℝ≥0} (hβ : 0 < β)
    (hβ1 : β < 1) (hρ1 : -1 < ρ) (hρ0 : ρ < 0) (hν : 0 < ν) (hα : 0 < α) (hf₀ : 0 < f₀)
    (hT : 0 < T) (hρ : |ρ| ≤ 1) :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (Z Z' F : ℝ≥0 → Ω → ℝ)
      (h : IsBrownianFamily ![Z, Z'] ℱ μ) (hZc : ∀ ω, Continuous fun t ↦ Z t ω),
      (∀ ω, Continuous fun t ↦ Z' t ω) ∧ IsAbsorbedSABR h hZc hβ.le hρ ν α f₀ T F) ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {Z Z' F : ℝ≥0 → Ω → ℝ}
      (h : IsBrownianFamily ![Z, Z'] ℱ μ) (hZc : ∀ ω, Continuous fun t ↦ Z t ω),
      (∀ ω, Continuous fun t ↦ Z' t ω) → IsAbsorbedSABR h hZc hβ.le hρ ν α f₀ T F →
      (fun k : ℝ ↦ -Real.log (μ.real {ω | f₀ * Real.exp k ≤ F T ω})
          - ((1 - β) ^ 2 / (2 * ν ^ 2 * T * (1 - ρ ^ 2)) * k ^ 2
            + √(2 * β) * (1 - β) * |ρ| / (ν * (1 - ρ ^ 2) * √T) * k ^ (3 / 2 : ℝ)))
        =o[atTop] fun k ↦ k ^ (3 / 2 : ℝ) := by
  refine ⟨?_, fun h hZc hZc' hF ↦ sabr_right_tail_ge h hZc hZc' hβ hβ1 hρ1 hρ0.le hν hα hf₀ hT hF⟩
  obtain ⟨Ω, mΩ, μ, hμ, ℱ, Z, Z', F, h, hZc, hZc', hF⟩ :=
    exists_space_isAbsorbedSABR hβ.le hβ1 hρ ν α hf₀ T
  exact ⟨Ω, mΩ, μ, hμ, ℱ, Z, Z', F, h, hZc, hZc', hF⟩
