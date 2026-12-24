/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Jumps.PoissonCounting

/-!
# Superposition of Poisson streams: merging two arrival-time constructions

Two counting processes built from independent families of i.i.d. `Exp(r₁)` and `Exp(r₂)`
interarrival times (`Probability/Jumps/PoissonCounting`) merge into a count with
`Poisson((r₁ + r₂)·t)`
law at every time `t`. The marginal laws are derived by `map_count_eq_poissonMeasure`, and the
independence of the two counts is derived from that of the interarrival families; the
convolution is Mathlib's `IndepFun.hasLaw_add_poissonMeasure` (the sum of independent Poisson
variables is Poisson), consumed directly. This is the one-time marginal of the merged stream;
that the merged count is a Poisson process (independent increments, exponential merged
interarrival times) is not proved.

## Main results

* `PoissonSuperposition.map_add_count_eq_poissonMeasure` — the merged count has
  `Poisson((r₁ + r₂)·t)` law at every time `t`.

## References

* [Y. F. Saporito, *Stochastic Processes*][Saporito], Theorem 3.3.9

## Tags

superposition of Poisson processes, merged arrival stream, sum of independent Poisson,
counting process, interarrival times, MSC 60G55, MSC 60E05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PoissonSuperposition

/-! ### Merging two arrival-time constructions -/

/-- **Superposition of two arrival-time constructions.** Let `ξ` and `η` be families of i.i.d.
`Exp(r₁)` and `Exp(r₂)` interarrival times, independent of each other, and `N₁`, `N₂` the
counts of their arrivals (`IsArrivalCount`). Then at every time `t` the merged count `N₁ t + N₂ t`
has the `Poisson((r₁ + r₂)·t)` law.

The marginals `Poisson(r₁ t)` and `Poisson(r₂ t)` are derived from the constructions
(`PoissonCounting.map_count_eq_poissonMeasure`); the two counts are independent because each is
almost surely a function of its own interarrival family (`IsArrivalCount.indepFun`); the
convolution is `IndepFun.hasLaw_add_poissonMeasure`. Only the one-time marginal of the merged stream
is stated. -/
theorem map_add_count_eq_poissonMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {r₁ r₂ : ℝ≥0} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) {ξ η : ℕ → Ω → ℝ}
    (hξm : ∀ i, Measurable (ξ i)) (hηm : ∀ i, Measurable (η i))
    (hξlaw : ∀ i, μ.map (ξ i) = expMeasure r₁) (hηlaw : ∀ i, μ.map (η i) = expMeasure r₂)
    (hξind : iIndepFun ξ μ) (hηind : iIndepFun η μ)
    (hξη : IndepFun (fun ω i ↦ ξ i ω) (fun ω i ↦ η i ω) μ)
    {N₁ N₂ : ℝ≥0 → Ω → ℕ} (hN₁ : IsArrivalCount ξ N₁ μ) (hN₂ : IsArrivalCount η N₂ μ) (t : ℝ≥0) :
    μ.map (fun ω ↦ N₁ t ω + N₂ t ω) = poissonMeasure ((r₁ + r₂) * t) := by
  have hind : IndepFun (N₁ t) (N₂ t) μ := (hN₂.indepFun t (hN₁.indepFun t hξη).symm).symm
  have h := hind.hasLaw_add_poissonMeasure
    ⟨hN₁.aemeasurable_count hξm t,
      PoissonCounting.map_count_eq_poissonMeasure hr₁ hξm hξlaw hξind hN₁ t⟩
    ⟨hN₂.aemeasurable_count hηm t,
      PoissonCounting.map_count_eq_poissonMeasure hr₂ hηm hηlaw hηind hN₂ t⟩
  exact h.map_eq.trans (congrArg _ (add_mul r₁ r₂ _).symm)

end PoissonSuperposition

end MathFinLib
