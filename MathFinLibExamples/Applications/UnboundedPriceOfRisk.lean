/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# A price of risk which is bounded only in mean

The density of a pricing measure is `exp (M_1 − ⟨M⟩_1 / 2)`, where `M` is the integral of the price
of risk against the noise and `⟨M⟩_1 = ∫₀¹ θ² ds`. A desk cannot bound `θ`. It knows that at every
time the expected value of what remains, `E[⟨M⟩_1 − ⟨M⟩_t | 𝓕_t]`, is at most `4`. Is the density
still a probability density, that is, is its mean `1`?

It is, by Kazamaki's theorem for martingales of bounded mean oscillation. Novikov's condition asks
for `E exp (⟨M⟩_1 / 2) < ∞`. The energy inequality gives exponential moments `E exp (l ⟨M⟩_1)` from
the bound `4` only for `l < 1/4`, so it does not give Novikov's condition. No example in which
Novikov's condition fails is constructed here.

## Main results

* `integral_density_eq_one`: the density has mean `1`.

## References

* [Kazamaki, *Continuous Exponential Martingales and BMO*][Kazamaki1994], Chapter 2

## Tags

Kazamaki condition, bounded mean oscillation, market price of risk, change of measure, MSC 60G44,
JEL G12
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MathFinLib
open scoped NNReal ENNReal

namespace MathFinLib.Examples.UnboundedPriceOfRisk

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsComplete P] {M A : ℝ≥0 → Ω → ℝ}

/-- Let `M` be a continuous local martingale from `0` with bracket `A` and suppose that
`E[A_1 − A_t | 𝓕_t] ≤ 4` for all `t ≤ 1`. Then `E exp (M_1 − A_1 / 2) = 1`. -/
theorem integral_density_eq_one (hA : IsLocalBracket 𝓕 P M A) (hM : IsLocalMartingale M 𝓕 P)
    (had : StronglyAdapted 𝓕 M) (hc : ∀ ω, Continuous (M · ω)) (h0 : ∀ ω, M 0 ω = 0)
    (h : CondMeanLE 𝓕 P 1 (fun t ω ↦ ENNReal.ofReal (A 1 ω - A t ω)) 4) :
    ∫ ω, Real.exp (M 1 ω - A 1 ω / 2) ∂P = 1 := by
  have hm := (hA.martingale_exp_of_condMeanLE hM had hc h0 ENNReal.ofNat_ne_top h).1
  have h1 := hm.setIntegral_eq (zero_le (a := (1 : ℝ≥0))) MeasurableSet.univ
  simp only [setIntegral_univ, min_self, min_eq_left (zero_le (a := (1 : ℝ≥0)))] at h1
  simpa [h0, hA.zero] using h1.symm

end MathFinLib.Examples.UnboundedPriceOfRisk
