/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.FatouSeparation

/-!
# Upper prices and adding a bounded claim

For a subspace with at least one equivalent pricing law, the upper bounds on
expectations of a claim are exactly the cash amounts covering it after completion
by lower-bounded limits. This statement does not require attainment of the
largest expectation.

For an asset available at arbitrary dates, insert the net payoff of a static
claim into the span of elementary gains. Absence of a nonzero positive payoff
after completion tests whether a candidate quote is realized by an equivalent
martingale law. There is a unique such quote precisely for claims approximable in
mean under every equivalent martingale law.

## Main definitions

* `MathFinLib.NoFreeLunchWithQuotes` tests a family of static prices jointly.

## Main results

* `exists_equivalent_probability_with_prices_iff` gives a single calibrating law.

* `fatouClosure_sub_const_iff_le` characterizes upper bounds on a claim's valuations.
* `exists_equivalent_martingale_with_price_iff` tests a proposed quote by extending the market.
* `existsUnique_issuePrice_iff_mem_closure_tradingSpan` characterizes a unique quote by
  approximation under each pricing law.

## References

* [F. Delbaen and W. Schachermayer, *A general version of the fundamental theorem of asset
  pricing*][DelbaenSchachermayer1994]
* [F. Delbaen and W. Schachermayer, *The Mathematics of Arbitrage*][DelbaenSchachermayer]

## Tags

issue price, superhedging, martingale measures, JEL G13, MSC 60G44
-/

@[expose] public section

open Filter Set
open scoped ENNReal

open MeasureTheory in
/-- Finite static positions at prices `p` augment the dynamic gains `G`.
The Fatou closure of all bounded claims dominated by these portfolios must
contain no nonzero nonnegative claim. -/
def MathFinLib.NoFreeLunchWithQuotes {Ω κ : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (G : Set (Lp ℝ ∞ P)) (F : κ → Lp ℝ ∞ P) (p : κ → ℝ) : Prop :=
  ∀ x : Lp ℝ ∞ P, 0 ≤ x → Lp.FatouClosure
    {y | ∃ g ∈ Submodule.span ℝ (range (fun k ↦ F k - Lp.const ∞ P (p k)) ∪ G), y ≤ g} x →
    x = 0

namespace MeasureTheory

variable {Ω J ι : Type*} {m : MeasurableSpace Ω} [Preorder ι]
    {P Q : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ι m} {X : J → ι → Ω → ℝ}

omit [IsProbabilityMeasure P] in
/-- Subtracting a deterministic initial cost from a bounded claim subtracts that
cost from its valuation under any absolutely continuous probability. -/
lemma MemLp.integral_sub_const_of_ac [IsProbabilityMeasure Q] {f : Ω → ℝ}
    (hf : MemLp f ∞ P) (h : Q ≪ P) (a : ℝ) :
    (∫ ω, f ω - a ∂Q) = (∫ ω, f ω ∂Q) - a := by
  rw [integral_sub (hf.integrable_of_ac_top h) (integrable_const _), integral_const,
    probReal_univ, one_smul]

/-- Subtracting cash in `L∞` gives the net payoff almost surely. -/
lemma Lp.coeFn_sub_const (f : Lp ℝ ∞ P) (a : ℝ) :
    (f - Lp.const ∞ P a : Lp ℝ ∞ P) =ᵐ[P] fun ω ↦ f ω - a := by
  filter_upwards [Lp.coeFn_sub f (Lp.const ∞ P a), Lp.coeFn_const ∞ P a] with ω h₁ h₂
  rw [h₁, Pi.sub_apply, h₂, Function.const_apply]

/-- The same identity using the representative of the net payoff in `L∞`. -/
lemma Lp.integral_sub_Lp_const_of_ac [IsProbabilityMeasure Q] (h : Q ≪ P)
    (f : Lp ℝ ∞ P) (a : ℝ) :
    (∫ ω, (f - Lp.const ∞ P a : Lp ℝ ∞ P) ω ∂Q) = (∫ ω, f ω ∂Q) - a := by
  rw [integral_congr_ae (h.ae_eq (Lp.coeFn_sub_const f a)),
    (Lp.memLp f).integral_sub_const_of_ac h]

/-- **Upper pricing duality with Fatou closure.** A cash amount covers a claim
in the completed lower cone exactly when it bounds all equivalent valuations. -/
theorem fatouClosure_sub_const_iff_le
    (K : Submodule ℝ (Lp ℝ ∞ P))
    (hex : ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      ∀ g ∈ K, ∫ ω, g ω ∂Q = 0) (f : Lp ℝ ∞ P) (a : ℝ) :
    Lp.FatouClosure {x | ∃ g ∈ K, x ≤ g} (f - Lp.const ∞ P a) ↔
    ∀ Q : Measure Ω, IsProbabilityMeasure Q → Q ≪ P → P ≪ Q →
      (∀ g ∈ K, ∫ ω, g ω ∂Q = 0) → (∫ ω, f ω ∂Q) ≤ a := by
  rw [Lp.fatouClosure_lower_iff, mem_weakStarClosure_lower_iff K hex]
  constructor
  · intro h Q hQ hr hp hg
    have hi := h Q hQ hr hp hg
    rwa [Lp.integral_sub_Lp_const_of_ac hr, sub_nonpos] at hi
  · intro h Q hQ hr hp hg
    rw [Lp.integral_sub_Lp_const_of_ac hr, sub_nonpos]
    exact h Q hQ hr hp hg

/-- **Simultaneous issue prices.** A single law prices every claim in the family
exactly when their net payoffs can be added to the traded gains without a free
lunch in the Fatou closure. Finite portfolios may hold any of the claims. -/
theorem exists_equivalent_probability_with_prices_iff {κ : Type*}
    (G : Set (Lp ℝ ∞ P)) (F : κ → Lp ℝ ∞ P) (p : κ → ℝ) :
    (∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      (∀ g ∈ G, ∫ ω, g ω ∂Q = 0) ∧ ∀ k, (∫ ω, F k ω ∂Q) = p k) ↔
    MathFinLib.NoFreeLunchWithQuotes G F p := by
  unfold MathFinLib.NoFreeLunchWithQuotes
  rw [← exists_equivalent_probability_iff_fatouClosure]
  refine exists_congr fun Q ↦ and_congr_right fun hQ ↦ and_congr_right fun hr ↦
    and_congr_right fun hp ↦ ?_
  rw [integral_zero_on_span_iff hr hp, forall_mem_union, forall_mem_range, and_comm]
  simp only [Lp.integral_sub_Lp_const_of_ac hr, sub_eq_zero]

/-- **Issue-price criterion.** Add one bounded claim at price `a` to an
arbitrary family of trading gains. A pricing law realizes the price exactly
when the augmented space passes the lower-bounded limit test. -/
theorem exists_equivalent_probability_with_price_iff
    (G : Set (Lp ℝ ∞ P)) (f : Lp ℝ ∞ P) (a : ℝ) :
    (∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      (∀ g ∈ G, ∫ ω, g ω ∂Q = 0) ∧ (∫ ω, f ω ∂Q) = a) ↔
    ∀ x : Lp ℝ ∞ P, 0 ≤ x → Lp.FatouClosure
      {y | ∃ g ∈ Submodule.span ℝ (insert (f - Lp.const ∞ P a) G), y ≤ g} x → x = 0 := by
  simpa only [MathFinLib.NoFreeLunchWithQuotes, forall_const, Set.range_const, singleton_union]
    using exists_equivalent_probability_with_prices_iff G (fun _ : Unit ↦ f) (fun _ ↦ a)

/-- A static claim priced in a market with arbitrary trading dates. -/
theorem exists_equivalent_martingale_with_price_iff
    (ha : ∀ j, StronglyAdapted 𝓕 (X j))
    (hb : ∀ j t, ∃ C : ℝ, ∀ᵐ ω ∂P, ‖X j t ω‖ ≤ C)
    (f : Lp ℝ ∞ P) (a : ℝ) :
    (∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      (∀ j, Martingale (X j) 𝓕 Q) ∧ (∫ ω, f ω ∂Q) = a) ↔
    ∀ x : Lp ℝ ∞ P, 0 ≤ x → Lp.FatouClosure
      {y | ∃ g ∈ Submodule.span ℝ (insert (f - Lp.const ∞ P a)
        (𝓕.elementaryIncrements X P)), y ≤ g} x → x = 0 := by
  rw [← exists_equivalent_probability_with_price_iff]
  refine exists_congr fun Q ↦ and_congr_right fun hQ ↦ and_congr_right fun hr ↦
    and_congr_right fun _ ↦ ?_
  rw [martingale_iff_integral_elementaryIncrements_eq_zero hr ha hb]

/-- **A unique quote for one bounded claim.** Given existence, exactly one
issue price passes the test if and only if cash and elementary gains approximate
that claim in every consistent law's `L¹` norm. -/
theorem existsUnique_issuePrice_iff_mem_closure_tradingSpan
    (ha : ∀ j, StronglyAdapted 𝓕 (X j))
    (hb : ∀ j t, ∃ C : ℝ, ∀ᵐ ω ∂P, ‖X j t ω‖ ≤ C)
    (hex : ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      ∀ j, Martingale (X j) 𝓕 Q) (f : Lp ℝ ∞ P) :
    (∃! a : ℝ, ∀ x : Lp ℝ ∞ P, 0 ≤ x → Lp.FatouClosure
      {y | ∃ g ∈ Submodule.span ℝ (insert (f - Lp.const ∞ P a)
        (𝓕.elementaryIncrements X P)), y ≤ g} x → x = 0) ↔
    ∀ (Q : Measure Ω) (_ : IsProbabilityMeasure Q), Q ≪ P → P ≪ Q →
      (∀ j, Martingale (X j) 𝓕 Q) →
        ∃ g ∈ closure (𝓕.tradingSpan X Q : Set (Lp ℝ 1 Q)), g =ᵐ[Q] f := by
  rw [← existsUnique_price_iff_mem_closure_tradingSpan hex]
  have h := exists_equivalent_martingale_with_price_iff ha hb f
  constructor
  · rintro ⟨a, h₁, hu⟩
    obtain ⟨R, hR, hr, hp, hm, he⟩ := (h a).mpr h₁
    refine ⟨a, fun Q hQ hq hpq hn ↦ ⟨(Lp.memLp f).integrable_of_ac_top hq, ?_⟩, ?_⟩
    · exact hu _ ((h _).mp ⟨Q, hQ, hq, hpq, hn, rfl⟩)
    · exact fun b hb' ↦ (hb' R hR hr hp hm).2.symm.trans he
  · rintro ⟨a, h₁, _⟩
    obtain ⟨R, hR, hr, hp, hm⟩ := hex
    refine ⟨a, (h a).mp ⟨R, hR, hr, hp, hm, (h₁ R hR hr hp hm).2⟩, ?_⟩
    intro b hb'
    obtain ⟨Q, hQ, hq, hpq, hn, he⟩ := (h b).mpr hb'
    exact he.symm.trans (h₁ Q hQ hq hpq hn).2

end MeasureTheory
