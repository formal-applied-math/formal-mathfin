/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.ValuationTest
public import MathFinLib.Pricing.FTAP.Continuous.IntegrableClaims

/-!
# The endpoints of the price interval for claims bounded below

When the upper price of a bounded claim is attained, it is the only price.
A lower bound on the payoff still suffices to draw this conclusion from
attainment of the minimum. The proof uses two pricing laws whose average
is the minimizing law and whose valuations would lie on opposite sides of
the minimum if approximation failed.

At the upper endpoint, approximation under one law gives exact delivery
by an admissible gain. The gain is a martingale under a maximizing law.
Other pricing laws give a supermartingale.

## Main results

* `exists_admissibleGain_iff_bounded_changes` tests exact hedging at the given valuation.
* `isLeast_localMartingaleValues_iff_singleton` settles the lower endpoint.
* `sSup_mem_localMartingaleValues_iff` characterizes attainment of the upper endpoint.
* `localMartingaleValues_eq_Ioo_or_Ioc` describes the nonsingleton price set.

## References

* [J. M. Harrison and S. R. Pliska, *Martingales and stochastic integrals in the theory of
  continuous trading*][HarrisonPliska1981]
* [F. Delbaen and W. Schachermayer, *A general version of the fundamental theorem of asset
  pricing*][DelbaenSchachermayer1994]
* [F. Delbaen and W. Schachermayer, *The Mathematics of Arbitrage*][DelbaenSchachermayer]
* [J. Jacod and M. Yor, *Étude des solutions extrémales et représentation intégrale des
  solutions pour certains problèmes de martingales*][JacodYor1977]

## Tags

price interval, superhedging, maximal valuation, JEL G13, MSC 91G20, MSC 60G44
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace MathFinLib

variable {Ω I J : Type*} {m : MeasurableSpace Ω} [ConditionallyCompleteLinearOrderBot I]
    [OrderTop I] [TopologicalSpace I] [OrderTopology I] [SecondCountableTopology I]
    [DenselyOrdered I] {𝓕 : Filtration I m} {S : J → I → Ω → ℝ}
    {P Q : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} {a b : ℝ}
    (ha : ∀ j, StronglyAdapted 𝓕 (S j)) (hc : ∀ j ω, Continuous (fun t ↦ S j t ω))
    (hf : Measurable f) (hb : ∀ᵐ ω ∂P, b ≤ f ω)

include ha hc hf hb

/-- **Exact hedging at a given law's valuation.** Agreement under bounded
changes is equivalent to delivery at the `Q` price by an admissible gain
which is a martingale under `Q`. Only integrability under `Q` is assumed. -/
theorem exists_admissibleGain_iff_bounded_changes
    (hQ : Q ∈ localMartingaleLaws 𝓕 P S) (hi : Integrable f Q) :
    (∃ X, IsAdmissibleGain 𝓕 P (localizedGains 𝓕 S) X ∧
      X ⊤ =ᵐ[P] (fun ω ↦ f ω - ∫ ω, f ω ∂Q) ∧ Martingale X 𝓕 Q) ↔
    ∀ R ∈ localMartingaleLaws 𝓕 P S, R ≤ (2 : ℝ≥0∞) • Q →
      (∫ ω, f ω ∂R) = ∫ ω, f ω ∂Q := by
  have := hQ.1.isProb
  have he := mem_closure_tradingSpan_iff_bounded_changes ha hc hQ hi
  have hm := mem_closure_tradingSpan_iff_maximal_valuation ha hc hQ hf hb hi
  constructor
  · rintro ⟨X, hx, hxT, _⟩
    have hn := (exists_equivalent_local_martingale_iff_noFreeLunchVanishingRisk ha hc).mp
      ⟨Q, hQ⟩
    exact he.mp (hm.mpr ((covered_sub_const_iff_of_bddBelow ha hc hf hb hn _).mp
      (hx.covered hxT.symm.le)))
  intro h
  obtain ⟨X, hx, hxT, hv⟩ := exists_admissibleGain_of_maximal_valuation ha hc hf hb hQ
    rfl (hm.mp (he.mpr h))
  exact ⟨X, hx, hxT, hv Q hQ rfl⟩

variable (hi : ∀ R ∈ localMartingaleLaws 𝓕 P S, Integrable f R)

include hi

/-- **An attained minimum forces a single valuation.** At a minimizing law,
a failure of approximation would produce a still lower price. Approximation
makes that same law a maximizing law. -/
theorem isLeast_localMartingaleValues_iff_singleton :
    IsLeast (localMartingaleValues 𝓕 P S f) a ↔
      localMartingaleValues 𝓕 P S f = {a} := by
  constructor
  · rintro ⟨⟨Q, hQ, rfl⟩, hl⟩
    have := hQ.1.isProb
    have hmem : (hi Q hQ).toL1 f ∈
        closure (𝓕.tradingSpan (exitFamily S) Q : Set (Lp ℝ 1 Q)) := by
      by_contra hd
      obtain ⟨_, _, U, hU, _, hlo, _⟩ :=
        exists_localMartingaleLaws_of_notMem_closure_tradingSpan ha hc hQ (hi Q hQ) hd
      exact hlo.not_ge (hl ⟨U, hU, rfl⟩)
    have hu := (mem_closure_tradingSpan_iff_maximal_valuation ha hc hQ hf hb (hi Q hQ)).mp hmem
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨Q, hQ, rfl⟩)
    rintro _ ⟨R, hR, rfl⟩
    exact le_antisymm (hu R hR).2 (hl ⟨R, hR, rfl⟩)
  · intro h
    rw [h]
    exact isLeast_singleton

/-- **Upper endpoint test.** The highest price is realized if and only if
one equivalent law allows approximation of the claim in its own `L¹` norm. -/
theorem sSup_mem_localMartingaleValues_iff :
    sSup (localMartingaleValues 𝓕 P S f) ∈ localMartingaleValues 𝓕 P S f ↔
    ∃ (Q : Measure Ω) (hQ : Q ∈ localMartingaleLaws 𝓕 P S),
      let _ := hQ.1.isProb
      (hi Q hQ).toL1 f ∈ closure (𝓕.tradingSpan (exitFamily S) Q : Set (Lp ℝ 1 Q)) := by
  have hu := bddAbove_localMartingaleValues ha hc hi
  constructor
  · rintro ⟨Q, hQ, he⟩
    refine ⟨Q, hQ, (mem_closure_tradingSpan_iff_maximal_valuation ha hc hQ hf hb (hi Q hQ)).mpr
      fun R hR ↦ ⟨hi R hR, ?_⟩⟩
    exact (le_csSup hu ⟨R, hR, rfl⟩).trans_eq he.symm
  rintro ⟨Q, hQ, hd⟩
  have he := (mem_closure_tradingSpan_iff_maximal_valuation ha hc hQ hf hb (hi Q hQ)).mp hd
  have hx : (∫ ω, f ω ∂Q) ∈ localMartingaleValues 𝓕 P S f := ⟨Q, hQ, rfl⟩
  refine ⟨Q, hQ, le_antisymm (le_csSup hu hx) (csSup_le ⟨_, hx⟩ ?_)⟩
  rintro _ ⟨R, hR, rfl⟩
  exact (he R hR).2

/-- **Price interval for claims with a lower bound.** If two valuations
differ, the interval excludes its lower endpoint. The upper endpoint is
included exactly in the case described by `sSup_mem_localMartingaleValues_iff`. -/
theorem localMartingaleValues_eq_Ioo_or_Ioc
    (h : (localMartingaleValues 𝓕 P S f).Nontrivial) :
    let V := localMartingaleValues 𝓕 P S f
    V = Ioo (sInf V) (sSup V) ∨ V = Ioc (sInf V) (sSup V) := by
  intro V
  have hl : BddBelow V := by
    refine ⟨b, ?_⟩
    rintro _ ⟨Q, hQ, rfl⟩
    have := hQ.1.isProb
    simpa using integral_mono_ae (integrable_const b) (hi Q hQ) (hQ.1.ac.ae_le hb)
  have hu : BddAbove V := bddAbove_localMartingaleValues ha hc hi
  have hlt (x) (hx : x ∈ V) : sInf V < x := by
    refine (csInf_le hl hx).lt_of_ne fun he ↦ (nontrivial_iff_ne_singleton hx).mp h ?_
    exact (isLeast_localMartingaleValues_iff_singleton ha hc hf hb hi).mp
      ⟨hx, he ▸ (isGLB_csInf h.nonempty hl).1⟩
  have hsub := Ioo_subset_localMartingaleValues ha hc hi h.nonempty hl hu
  by_cases he : sSup V ∈ V
  · refine Or.inr (Subset.antisymm (fun x hx ↦ ⟨hlt x hx, le_csSup hu hx⟩) ?_)
    rintro x ⟨hx, hy⟩
    rcases hy.eq_or_lt with rfl | hy
    · exact he
    exact hsub ⟨hx, hy⟩
  · refine Or.inl (Subset.antisymm (fun x hx ↦ ⟨hlt x hx, ?_⟩) hsub)
    exact (le_csSup hu hx).lt_of_ne fun h' ↦ he (h' ▸ hx)

end MathFinLib
