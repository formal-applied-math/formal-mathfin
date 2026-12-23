/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Models.StochVol.SABR.Model

/-!
# MF-OP-015: the statement

The statement `MathFinLibFrontier.sabr_rightTail_correction`, closed by `sorry`.
`Catedra/MF_OP_015/Solution.lean` restates it and proves it, and `lake comparator`
(`comparator/MF-OP-015.json`) checks that the two state the same theorem.

Cao and Huang (*The Right Wing of the SABR Smile with an Absorbing Boundary*, Conjecture 8.1)
support the second term of the right tail by two formal calculations and leave it as a conjecture.
The constants are written out here. The statement was written together with the proof and was not
pinned before it. The hypothesis `|ρ| ≤ 1` follows from `-1 < ρ < 0`; it is listed because
`IsAbsorbedSABR` takes it as an argument.

The statement uses two definitions of the library. `IsBrownianFamily ![Z, Z'] ℱ μ` says that `Z` and
`Z'` are independent Brownian motions of the filtration `ℱ`. `IsAbsorbedSABR` says that `F` is
continuous, adapted and nonnegative, starts at `f₀`, solves `dF = σ F ^ β d(ρ Z + √(1 - ρ²) Z')`
with `σ_t = α exp (ν Z_t - ν² t / 2)` until it hits zero, and stays at zero afterwards. The
stochastic integral in it is the localised Itô integral of the library.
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
  sorry
