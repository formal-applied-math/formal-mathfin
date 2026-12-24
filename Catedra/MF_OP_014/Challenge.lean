/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Models.Binomial.RobustDuality

/-!
# MF-OP-014: the statement

The statement `MathFinLibFrontier.robustBinomial_hasLInftyDuality`, closed by `sorry`.
`Catedra/MF_OP_014/Solution.lean` restates it and proves it, and `lake comparator`
(`comparator/MF-OP-014.json`) checks that the two state the same theorem.

Cuchiero, Klein, Köstenberger and Schmidt (*Quantitative Halmos-Savage theorems and robust large
financial markets*, Remark 4.8) ask whether the robust binomial model with more than one step
satisfies `l(L^∞) = E'`. The answer depends on the σ-algebra and on the factor maps, so the
statement decides both cases: some extension of the Borel σ-algebra, and the Borel σ-algebra itself.

The statement uses these definitions of the library. `RobustBinomialModel` and its `laws` are the
model of Blanchard and Carassus (*No-arbitrage with multiple-priors in discrete time*, Section 4.1,
with Assumption 4.2). `HasLInftyDuality` says that every bounded linear functional on `E` is
`μ ↦ ∫ h dμ` for a bounded measurable `h`. `IsExtension` and `completedFamily` are an extension of a
family of laws to a larger σ-algebra, and its completion. `reachable` are the histories whose
factors all lie in the box, and `moves` are the factors that the box allows next.
-/

@[expose] public section

open MeasureTheory MathFinLib

/-- **MF-OP-014: the duality `l(L^∞) = E'` in the robust multi-period binomial model** (Cuchiero,
Klein, Köstenberger and Schmidt 2026, Remark 4.8). For every horizon `T`:

* the duality holds on some extension of the Borel σ-algebra if and only if it holds on the
  completion for the laws, if and only if each factor that the box allows at a reachable history is
  taken at countably many outcomes;
* it holds on the Borel σ-algebra if and only if, in addition, the box leaves one up move and one
  down move at every reachable history. -/
theorem MathFinLibFrontier.robustBinomial_hasLInftyDuality {X : ℕ → Type*}
    [∀ t, MeasurableSpace (X t)] [∀ t, StandardBorelSpace (X t)] (M : RobustBinomialModel X)
    (T : ℕ) :
    List.TFAE [∃ (m' : MeasurableSpace (History X T)) (𝒬' : Set (Measure[m'] (History X T))),
        IsExtension (M.laws T) 𝒬' ∧ HasLInftyDuality 𝒬',
      HasLInftyDuality (completedFamily (M.laws T)),
      ∀ t < T, ∀ ω ∈ M.reachable t, ∀ y ∈ M.moves t ω, (M.factor t ⁻¹' {y}).Countable] ∧
    (HasLInftyDuality (M.laws T) ↔
      (∀ t < T, ∀ ω ∈ M.reachable t, M.uLo t ω = M.uHi t ω ∧ M.dLo t ω = M.dHi t ω) ∧
      ∀ t < T, ∀ ω ∈ M.reachable t, ∀ y ∈ M.moves t ω, (M.factor t ⁻¹' {y}).Countable) := by
  sorry
