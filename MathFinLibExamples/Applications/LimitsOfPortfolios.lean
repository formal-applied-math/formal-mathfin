/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# Limits of self-financing portfolios are self-financing

A market has finitely many assets. Their prices `S i`, in units of the bank account, are
integrators, for example semimartingales. A portfolio value `V` is self-financing if
`V t - V 0 = ∫₀ᵗ H dS` for a vector `H` of holdings. A desk computes better and better
approximations of a portfolio. Is the limit a portfolio at all?

If the values converge to an adapted càdlàg process `W` in the semimartingale topology, then `W` is
self-financing. Its holdings are the limit, at every time and in every state, of holdings that
finance a subsequence of the given values.

The given holdings need not converge themselves: if one asset is a copy of another, holdings can be
moved between the two without a change of the value. So the theorem speaks of other holdings with
the same values. Convergence in the semimartingale topology is a strong hypothesis. Convergence of
the final values alone is not enough for this theorem.

## Main results

* `exists_finances_of_tendstoEmery`: the limit is self-financing, with holdings which are limits.

## References

* [J. Mémin, *Espaces de semi martingales et changement de probabilité*][Memin1980]

## Tags

self-financing portfolio, holdings, semimartingale topology, vector stochastic integral, JEL G11,
MSC 60H05
-/

@[expose] public section

namespace MathFinLib.Examples.LimitsOfPortfolios

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {S : ι → ℝ≥0 → Ω → ℝ}

/-- The holdings `H` finance the value `V`: its changes are the gains `∫ H dS`. That the prices are
integrators is part of this. -/
def Finances (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (S : ι → ℝ≥0 → Ω → ℝ)
    (H : ι → ℝ≥0 × Ω → ℝ) (V : ℝ≥0 → Ω → ℝ) : Prop :=
  IsVectorIntegral 𝓕 P S H fun t ω ↦ V t ω - V 0 ω

/-- **Limits of self-financing portfolios are self-financing**, and their holdings are limits of
holdings with the given values. The limit is the one of the semimartingale topology. -/
theorem exists_finances_of_tendstoEmery [IsFiniteMeasure P] [𝓕.IsComplete P]
    {V : ℕ → ℝ≥0 → Ω → ℝ} {W : ℝ≥0 → Ω → ℝ}
    (hV : ∀ n, ∃ H, Finances 𝓕 P S H (V n)) (h : TendstoEmery 𝓕 P V atTop W)
    (ha : StronglyAdapted 𝓕 W) (hc : ∀ ω, IsCadlag (W · ω)) :
    ∃ (G : ℕ → ι → ℝ≥0 × Ω → ℝ) (H : ι → ℝ≥0 × Ω → ℝ) (φ : ℕ → ℕ),
      (∀ n, Finances 𝓕 P S (G n) (V n)) ∧ StrictMono φ ∧
      (∀ i z, Tendsto (fun k ↦ G (φ k) i z) atTop (𝓝 (H i z))) ∧ Finances 𝓕 P S H W := by
  choose H hH using hV
  exact exists_isVectorIntegral_tendsto_of_tendstoEmery hH h.sub_initial
    (fun t ↦ (ha t).sub ((ha 0).mono (𝓕.mono zero_le))) fun ω ↦ (hc ω).sub .const

end MathFinLib.Examples.LimitsOfPortfolios
