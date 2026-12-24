/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.MarketFTAP
public import MathFinLib.Pricing.FTAP.MartingaleRepresentation
public import MathFinLib.Pricing.FTAP.TerminalClaim

/-!
# Completeness and pricing on a sampled market

A grid observes the same information as the original market at its trading dates. The
relevant uniqueness statement concerns the law at the final date. A pricing measure need
only be equivalent to the reference law on that information. For the discrete martingale
representation, extend its restriction to a globally equivalent probability.

## Main results

* `noArbitrage_and_isCompleteMarket_iff_existsUnique_pricingLaw` characterises no arbitrage
  and completeness by a unique terminal pricing law on the sampled market.
* `IsPricingMeasure.replicates_terminalClaim_onGrid` gives the actual capital for a terminal
  claim in a complete sampled market. Under a pricing measure of the original market the
  discounted payoff is integrable and replicated on the grid at `Market.price`.

## References

* [H. Föllmer and A. Schied, *Stochastic Finance*][FollmerSchied], Chapter 5
* [J. M. Harrison and S. R. Pliska, *Martingales and stochastic integrals in the theory of
  continuous trading*][HarrisonPliska1981]

## Tags

complete market, martingale representation, pricing measure, terminal claim, JEL G13,
MSC 91G20, MSC 60G42
-/

@[expose] public section

open MeasureTheory MathFinLib.Contracts
open scoped NNReal

namespace MathFinLib.Market

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {M : Market ι Ω} {t : ℕ → ℝ≥0} (ht : Monotone t) {N : ℕ}

/-- Information on the sampled market at an integer time agrees with the information at
the corresponding grid date. -/
@[simp] theorem onGrid_filtration_natCast (M : Market ι Ω) (N n : ℕ) :
    (M.onGrid ht N).𝓕 n = M.𝓕 (t n) := by
  change M.𝓕 (t ⌊(n : ℝ≥0)⌋₊) = _
  rw [Nat.floor_natCast]

variable [Fintype ι]

/-- **The two fundamental theorems on a grid.** The sampled market has no arbitrage and
spans all bounded claims exactly when its pricing measures induce a unique law on the
information at the last grid date. -/
theorem noArbitrage_and_isCompleteMarket_iff_existsUnique_pricingLaw
    [IsProbabilityMeasure M.P] :
    M.NoArbitrage ht N ∧ IsCompleteMarket (ContinuousMarket.sampledFiltration M.𝓕 ht)
        M.P (fun n ↦ M.deflatedVector (t n)) N ↔
      ∃! ν, ∃ Q, (M.onGrid ht N).IsPricingMeasure N Q ∧ Q.trim (M.𝓕.le (t N)) = ν := by
  refine (noArbitrage_and_isCompleteMarket_iff_existsUnique_trim_isEMM
    (𝓕 := ContinuousMarket.sampledFiltration M.𝓕 ht)
    (S := fun n ↦ M.deflatedVector (t n)) (P := M.P) (T := N)
    (fun n _ ↦ stronglyMeasurable_toLp_pi fun i ↦
      M.stronglyAdapted_deflated i (t n))).trans (existsUnique_congr fun ν ↦ ?_)
  constructor
  · rintro ⟨Q, hQ, he⟩
    exact ⟨Q, (isPricingMeasure_onGrid_iff_of_isEquivProbMeasure ht
      hQ.toIsEquivProbMeasure).2 hQ, he⟩
  · rintro ⟨Q, hQ, rfl⟩
    have : IsFiniteMeasure (M.onGrid ht N).P := inferInstanceAs (IsFiniteMeasure M.P)
    obtain ⟨R, hRP, hR, he⟩ := hQ.exists_isEquivProbMeasure
    refine ⟨R, (isPricingMeasure_onGrid_iff_of_isEquivProbMeasure (M := M) ht hRP).1 hR,
      @Measure.ext _ (M.𝓕 (t N)) _ _ fun A hA ↦ ?_⟩
    have hA' : MeasurableSet[(M.onGrid ht N).𝓕 N] A := by
      rw [onGrid_filtration_natCast]
      exact hA
    change R.trim (M.𝓕.le (t N)) A = Q.trim (M.𝓕.le (t N)) A
    rw [trim_measurableSet_eq _ hA, trim_measurableSet_eq _ hA,
      ← trim_measurableSet_eq ((M.onGrid ht N).𝓕.le N) hA', he,
      trim_measurableSet_eq _ hA']

/-- **A terminal claim is replicated at its market price on a complete grid.** Neither a
payoff bound nor integrability is assumed. The represented cash flow is in numéraire units,
including the initial numéraire factor in `Market.deflator`. -/
theorem IsPricingMeasure.replicates_terminalClaim_onGrid [IsFiniteMeasure M.P]
    {Q : Measure Ω} (hQ : M.IsPricingMeasure (t N) Q)
    (hc : IsCompleteMarket (ContinuousMarket.sampledFiltration M.𝓕 ht)
      M.P (fun n ↦ M.deflatedVector (t n)) N)
    (c : TerminalClaim ι) (hT : c.maturity = t N) :
    let H := fun ω ↦ M.deflator c.maturity ω * c.payoff (fun i ↦ M.asset i c.maturity ω)
    Integrable H Q ∧ ∃ g ∈ tradedGains (ContinuousMarket.sampledFiltration M.𝓕 ht)
        (fun n ↦ M.deflatedVector (t n)) N, H =ᵐ[M.P] fun ω ↦ M.price Q c + g ω := by
  intro H
  obtain ⟨R, hRP, hR, he⟩ := hQ.exists_isEquivProbMeasure
  have hEMM : IsEMM M.𝓕 M.P M.deflatedVector (t N) R :=
    ⟨hRP, martingale_euclidean_iff.2 hR.martingale⟩
  have hH : Measurable[M.𝓕 (t N)] H := by
    rw [← hT]
    exact M.measurable_deflated_terminalClaim c
  obtain ⟨hi, g, hg, hr⟩ :=
    (hEMM.sampled ht N le_rfl).exists_gain_of_isCompleteMarket hc (H := H) hH
  refine ⟨integrable_of_integrable_trim (M.𝓕.le (t N)) ?_, g, hg, ?_⟩
  · rw [← he]
    exact hi.trim _ hH.stronglyMeasurable
  · have hprice : M.price Q c = M.price R c := by
      apply M.price_terminalClaim_eq_of_trim_eq
      rw [hT]
      exact he.symm
    rw [hprice, price_terminalClaim]
    exact hr

end MathFinLib.Market
