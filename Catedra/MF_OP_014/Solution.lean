/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Models.Binomial.RobustDuality

/-!
# MF-OP-014, the comparator's solution

The statement of `Catedra/MF_OP_014/Challenge.lean`, repeated verbatim and proved from the library:
`RobustBinomialModel.hasLInftyDuality_tfae` is the first part, with pure atomicity of all laws as a
fourth equivalent condition, and `RobustBinomialModel.hasLInftyDuality_laws_iff` is the second.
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
  have h := RobustBinomialModel.hasLInftyDuality_tfae M T
  refine ⟨?_, RobustBinomialModel.hasLInftyDuality_laws_iff M T⟩
  tfae_have 1 ↔ 2 := h.out 1 2
  tfae_have 2 ↔ 3 := h.out 2 4
  tfae_finish
