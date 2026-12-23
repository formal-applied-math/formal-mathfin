/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Pricing.AmericanPrice
public import MathFinLib.Probability.Martingales.RobustSnell.Aggregation

/-!
# The American price under a family of laws

A seller of an American claim who does not trust one pricing measure computes the American price
under each law of a family and takes the supremum. This file says what that number is: the supremum
over the laws of the expectations of `V_0`, where `V` is *one* process, the Snell envelope of the
deflated exercise values for the family (`Market.exists_isSnellEnvelope_exerciseValue`). At every
later stopping time the same process is the largest amount that the holder can still expect,
whatever law of the family has been true until then. The exercise value need not have regular paths,
so the claim may be payable on some dates only.

The family has to satisfy the rules of dynamic programming (`ConditionalLaws`). All martingale laws
of countably many nonnegative right-continuous prices do (`ConditionalLaws.ofMartingale`), and no
law need dominate them.

## Scope

The theorem gives the value of the optimal stopping problem. That a seller can hedge the claim for
this value under every law of the family is not shown here. A preprint of Liu states it, with a
hedge that attains the least capital, for a family that contains every σ-martingale law equivalent
to one of its members, under a further condition on the characteristics ([Liu2026IrregularAmerican],
Theorem 1.2). The minimality in `Market.exists_isSnellEnvelope_exerciseValue` is the easy half: an
optional process that is a strong supermartingale under every law, such as the deflated wealth of a
hedge when it is right-continuous and adapted to `A.𝓕`, and that stays above the exercise value lies
above the envelope.

## Main results

* `Market.exists_isSnellEnvelope_exerciseValue`: one process is the Snell envelope of an American
  claim under every law of the family, and the supremum over the laws of its initial expectations is
  the supremum of the American prices.

## References

* [M. Rodrigues, *arXiv:2506.14553*][Rodrigues2025]
* [Z. Liu, *Robust hedging of American options with irregular payoffs*][Liu2026IrregularAmerican]
* [A. Neufeld and M. Nutz, *Superreplication under volatility uncertainty for measurable
  claims*][NeufeldNutz2013]

## Tags

American option, robust pricing, model uncertainty, nondominated model, Snell envelope, optimal
stopping, MSC 91G20, MSC 60G40, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set MathFinLib.Contracts
open scoped NNReal ENNReal MeasureTheory.Filtration

namespace MathFinLib

variable {ι Ω : Type*} [mΩ : MeasurableSpace Ω]

variable [StandardBorelSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}

/-- **One process is the Snell envelope of an American claim under every law of the family.** Let
the information in the market `A` be the right-continuous version of a filtration `𝓕` of countably
generated σ-algebras, and `M` a nonempty family of laws for `𝓕`. Let the deflated exercise values
of the claim `g` satisfy `IsReward`: they are optional, integrable at each stopping time under each
law, and bounded in expectation. Then there is a process `V` with these properties.

* `V` lies above the exercise values, and it is their Snell envelope for the family: at each
  stopping time, under each law, `V` is the essential supremum of what can still be expected.
* `V` is optional for the completed filtration `𝓖₊` of the family
  (`ConditionalLaws.completedFiltration`).
* `V` is a strong supermartingale under every law, and every optional strong supermartingale above
  the exercise values lies above `V` up to `T`, almost surely under every law.
* The supremum over the laws of the American prices is the supremum over the laws of the
  expectations of `V_0`. -/
theorem Market.exists_isSnellEnvelope_exerciseValue (A : Market ι Ω) (hA : A.𝓕 = 𝓕₊)
    (h𝓕 : ∀ t, @MeasurableSpace.CountablyGenerated Ω (𝓕 t)) (M : ConditionalLaws 𝓕)
    (hne : M.laws.Nonempty) {T : ℝ≥0} {g : ℝ≥0 → Payoff ι}
    (hg : M.IsReward T (A.exerciseValue g)) :
    ∃ V : ℝ≥0 → Ω → ℝ, (∀ t ω, A.exerciseValue g t ω ≤ V t ω) ∧
      IsSnellEnvelope A.𝓕 M.laws T (A.exerciseValue g) V ∧
      IsOptionalProcess M.completedFiltration₊ V ∧
      (∀ Q ∈ M.laws, IsStrongSupermartingale A.𝓕 T V Q) ∧
      (∀ U, IsOptionalProcess A.𝓕 U →
        (∀ Q ∈ M.laws, IsStrongSupermartingale A.𝓕 T U Q ∧
          ∀ᵐ ω ∂Q, ∀ t ≤ T, A.exerciseValue g t ω ≤ U t ω) →
        ∀ Q ∈ M.laws, ∀ᵐ ω ∂Q, ∀ t ≤ T, V t ω ≤ U t ω) ∧
      IsLUB ((fun Q ↦ A.americanPrice Q g T) '' M.laws) (M.value T (A.exerciseValue g)) ∧
      IsLUB ((fun Q ↦ ∫ ω, V 0 ω ∂Q) '' M.laws) (M.value T (A.exerciseValue g)) := by
  obtain ⟨V, W, hVW, -, -, -, hVo, hV, -, hS, -, hmin, hval⟩ := exists_isSnellEnvelope M h𝓕 hne hg
  have hprice := hg.isLUB_stoppingValue hne
  rw [← hA] at hprice hV hS hmin
  simp only [Market.americanPrice_eq_stoppingValue]
  exact ⟨V, fun t ω ↦ hVW ▸ le_max_left _ _, hV, hVo, fun Q hQ ↦ (hS Q hQ).1,
    fun U hU ↦ hmin U (hU.mono fun t ↦ (hA ▸ le_rfl : A.𝓕 t ≤ 𝓕₊ t).trans
      (M.rightCont_le_completedFiltration t)), hprice, hval⟩

end MathFinLib
