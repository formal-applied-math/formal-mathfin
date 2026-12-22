/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.GeneralAttainability
public import MathFinLib.Pricing.FTAP.MarketFTAP
public import MathFinLib.Pricing.FTAP.TerminalClaim
public import MathFinLib.Pricing.FTAP.TradedGainsSubmodule
public import MathFinLib.Pricing.UpperPrice

/-!
# Claim price intervals and replication on a finite grid

When all equivalent martingale measures integrate a claim, their expectations form an interval.
If it is bounded and the claim is unattainable, every expectation lies strictly inside the
interval. If the prices agree, the common price is the cash capital for replication. In that
case it is also the greatest subhedging capital and the least superhedging capital.

For a terminal claim in a sampled market, its prices under the market's terminal-information
pricing measures give the same range as the equivalent martingale measures of the vector of
deflated prices. Agreement on terminal information preserves the claim's integrability and
expectation. This identifies both `Market.lowerPrice` and `Market.superPrice` with the endpoints
of the discrete price range.

## Main results

* `isOpen_emmPriceRange_of_not_predictablyReplicates`: the prices of an unattainable claim form
  an open set, with no bound assumed on them.
* `emmPriceRange_eq_Ioo_of_not_predictablyReplicates`: the entire open range for an unattainable
  claim with a bounded set of prices.
* `PredictablyReplicates.isGreatest_subhedge_and_isLeast_superhedge`: the actual trading bounds
  for a replicable claim.
* `Market.priceRange_onGrid_terminalClaim_eq_emmPriceRange`: the public market price range.
* `Market.predictablyReplicates_onGrid_iff_lowerPrice_eq_superPrice`: equality of the two public
  market prices characterises replication.

## References

* [M. R. Tehranchi, *Characterizing attainable claims: a new proof*][Tehranchi2010], Theorem 1.1.
* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  §1.3.

## Tags

arbitrage-free prices, attainable claims, incomplete market, superhedging, MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped ENNReal InnerProductSpace NNReal

namespace MathFinLib

variable {Ω F : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℕ mΩ} {P Q R : Measure Ω}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {S : ℕ → Ω → F} {T : ℕ} {X : Ω → ℝ} {c : ℝ}

/-- A probability mixture of equivalent martingale measures is an equivalent martingale measure. -/
theorem IsEMM.smul_add (hQ : IsEMM 𝓕 P S T Q) (hR : IsEMM 𝓕 P S T R)
    {a b : ℝ≥0∞} (hab : a + b = 1) : IsEMM 𝓕 P S T (a • Q + b • R) := by
  by_cases ha : a = 0
  · rw [ha, zero_add] at hab
    simpa [ha, hab] using hR
  have := hQ.isProb
  have := hR.isProb
  have haT := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_self_add : a ≤ 1)
  have hbT := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_add_self : b ≤ 1)
  have hprob : IsProbabilityMeasure (a • Q + b • R) := ⟨by simp [hab]⟩
  exact ⟨⟨hprob, (hQ.ac.smul_left a).add_left (hR.ac.smul_left b),
    (hQ.ac'.smul_right ha).add_right _⟩, hQ.martingale.smul_add_measure haT hbT hR.martingale⟩

/-- When every equivalent martingale measure integrates the claim, convex combinations
of claim prices are themselves prices. -/
theorem convex_emmPriceRange_of_integrable
    (hi : ∀ Q, IsEMM 𝓕 P S T Q → Integrable X Q) :
    Convex ℝ (emmPriceRange 𝓕 P S T X) := by
  rintro _ ⟨Q, hQ, rfl⟩ _ ⟨R, hR, rfl⟩ u v hu hv huv
  change IsEMM 𝓕 P S T Q at hQ
  change IsEMM 𝓕 P S T R at hR
  refine ⟨ENNReal.ofReal u • Q + ENNReal.ofReal v • R, hQ.smul_add hR ?_, ?_⟩
  · rw [← ENNReal.ofReal_add hu hv, huv, ENNReal.ofReal_one]
  · dsimp only
    rw [integral_add_measure ((hi Q hQ).smul_measure ENNReal.ofReal_ne_top)
      ((hi R hR).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hu,
      ENNReal.toReal_ofReal hv]

/-- A replicated claim attains both primal hedging bounds. The superhedge may use different
predictable positions from the subhedge, and both may use unbounded positions. -/
theorem PredictablyReplicates.isGreatest_subhedge_and_isLeast_superhedge
    (hrep : PredictablyReplicates 𝓕 P S T X c) (hQ : IsEMM 𝓕 P S T Q) (hX : Integrable X Q) :
    IsGreatest {d : ℝ | ∃ φ : ℕ → Ω → F, (∀ t < T, StronglyMeasurable[𝓕 t] (φ (t + 1))) ∧
      (fun ω ↦ d + martingaleTransform φ S T ω) ≤ᵐ[P] X} c ∧
    IsLeast {d : ℝ | ∃ φ : ℕ → Ω → F, (∀ t < T, StronglyMeasurable[𝓕 t] (φ (t + 1))) ∧
      X ≤ᵐ[P] fun ω ↦ d + martingaleTransform φ S T ω} c := by
  obtain ⟨φ, hφ, hr⟩ := hrep
  have hc := hQ.integral_eq_of_predictable_replication hφ hX hr
  constructor
  · refine ⟨⟨φ, hφ, hr.symm.le⟩, ?_⟩
    rintro d ⟨a, ha, hle⟩
    have hneg : -X ≤ᵐ[P] fun ω ↦ -d + martingaleTransform (-a) S T ω := by
      filter_upwards [hle] with ω hω
      change d + martingaleTransform a S T ω ≤ X ω at hω
      simpa [martingaleTransform, inner_neg_left, Finset.sum_neg_distrib, add_comm] using
        neg_le_neg hω
    have h := hQ.integral_le_of_predictable_superhedge (fun t ht ↦ (ha t ht).neg) hX.neg hneg
    change (∫ ω, -X ω ∂Q) ≤ -d at h
    rw [integral_neg, hc] at h
    exact neg_le_neg_iff.mp h
  · exact ⟨⟨φ, hφ, hr.le⟩, fun d ⟨a, ha, hle⟩ ↦
      hc ▸ hQ.integral_le_of_predictable_superhedge ha hX hle⟩

variable [FiniteDimensional ℝ F]

/-- Every martingale price of an unreplicable claim lies strictly between two others. -/
private theorem exists_mem_emmPriceRange_lt_and_gt (hXm : Measurable X)
    (hi : ∀ Q, IsEMM 𝓕 P S T Q → Integrable X Q)
    (hnot : ¬ ∃ c, PredictablyReplicates 𝓕 P S T X c) {p : ℝ} (hp : p ∈ emmPriceRange 𝓕 P S T X) :
    ∃ a ∈ emmPriceRange 𝓕 P S T X, ∃ b ∈ emmPriceRange 𝓕 P S T X, a < p ∧ p < b := by
  obtain ⟨Q, hQ, rfl⟩ := hp
  change IsEMM 𝓕 P S T Q at hQ
  obtain ⟨z, ε, hQlow, hQhigh, -, -, hlo, hhi⟩ := hQ.exists_price_split_of_not_predictablyReplicates
    hXm (hi _ hQ) fun hrep ↦ hnot ⟨_, hrep⟩
  exact ⟨_, ⟨_, hQlow, rfl⟩, _, ⟨_, hQhigh, rfl⟩, hlo, hhi⟩

/-- **The martingale prices of an unreplicable claim form an open set**, bounded or not. With
`convex_emmPriceRange_of_integrable` they form an open interval, possibly empty, a half-line or
the whole line. -/
theorem isOpen_emmPriceRange_of_not_predictablyReplicates (hXm : Measurable X)
    (hi : ∀ Q, IsEMM 𝓕 P S T Q → Integrable X Q)
    (hnot : ¬ ∃ c, PredictablyReplicates 𝓕 P S T X c) : IsOpen (emmPriceRange 𝓕 P S T X) := by
  refine isOpen_iff_mem_nhds.2 fun p hp ↦ ?_
  obtain ⟨a, ha, b, hb, hap, hpb⟩ := exists_mem_emmPriceRange_lt_and_gt hXm hi hnot hp
  exact Filter.mem_of_superset (Ioo_mem_nhds hap hpb)
    (Set.Ioo_subset_Icc_self.trans ((convex_emmPriceRange_of_integrable hi).ordConnected.out ha hb))

/-- A nonempty, bounded range of martingale prices of an unreplicable claim is the open
interval between its infimum and supremum. The endpoints cannot be realised by equivalent
martingale measures. -/
theorem emmPriceRange_eq_Ioo_of_not_predictablyReplicates
    (hXm : Measurable X) (hi : ∀ Q, IsEMM 𝓕 P S T Q → Integrable X Q)
    (hne : (emmPriceRange 𝓕 P S T X).Nonempty)
    (hl : BddBelow (emmPriceRange 𝓕 P S T X)) (hu : BddAbove (emmPriceRange 𝓕 P S T X))
    (hnot : ¬ ∃ c, PredictablyReplicates 𝓕 P S T X c) :
    emmPriceRange 𝓕 P S T X =
      Set.Ioo (sInf (emmPriceRange 𝓕 P S T X)) (sSup (emmPriceRange 𝓕 P S T X)) := by
  refine Set.Subset.antisymm (fun p hp ↦ ?_)
    (((convex_emmPriceRange_of_integrable hi).isConnected hne).Ioo_csInf_csSup_subset hl hu)
  obtain ⟨a, ha, b, hb, hap, hpb⟩ := exists_mem_emmPriceRange_lt_and_gt hXm hi hnot hp
  exact ⟨(csInf_le hl ha).trans_lt hap, hpb.trans_le (le_csSup hu hb)⟩

section Market

open Contracts

namespace Market

variable {ι : Type*} [Fintype ι] (M : Market ι Ω) {t : ℕ → ℝ≥0}
  (ht : Monotone t) {N : ℕ} (C : TerminalClaim ι)

local notation "G" => M.onGrid ht N
local notation "ℱg" => ContinuousMarket.sampledFiltration M.𝓕 ht
local notation "Sg" => fun n ↦ M.deflatedVector (t n)
local notation "Yg" => fun ω ↦ TerminalClaim.payoff C (fun i ↦ Market.asset (G) i N ω)

/-- For a terminal payoff of the grid assets, the price range of the sampled market is the
range of expectations under equivalent martingale measures for its deflated price vector.
The claim is in units of the numéraire and is paid at the last grid date. -/
theorem priceRange_onGrid_terminalClaim_eq_emmPriceRange [IsFiniteMeasure M.P]
    (hC : C.maturity = N) :
    (G).priceRange N C = emmPriceRange ℱg M.P Sg N Yg := by
  have : IsFiniteMeasure (G).P := inferInstanceAs (IsFiniteMeasure M.P)
  have hvalue (Q : Measure Ω) : (G).price Q C = ∫ ω, Yg ω ∂Q := by
    rw [Market.price_terminalClaim, hC]
    simp [Market.deflator]
  ext p
  constructor
  · rintro ⟨Q, ⟨hQ, -⟩, rfl⟩
    obtain ⟨R, hRP, hR, htrim⟩ := hQ.exists_isEquivProbMeasure
    exact ⟨R,
      (Market.isPricingMeasure_onGrid_iff_of_isEquivProbMeasure (M := M) (N := N) ht hRP).1 hR,
      (hvalue R).symm.trans ((G).price_terminalClaim_eq_of_trim_eq C (by rwa [hC]))⟩
  · rintro ⟨Q, hQ, rfl⟩
    change IsEMM ℱg M.P Sg N Q at hQ
    exact ⟨Q, ⟨(Market.isPricingMeasure_onGrid_iff_of_isEquivProbMeasure (M := M) (N := N) ht
      hQ.toIsEquivProbMeasure).2 hQ, Set.mem_univ _⟩, hvalue Q⟩

/-- The market's lower and upper prices of a terminal claim on an arbitrage-free grid, the infimum
and supremum over pricing measures, coincide exactly when it is replicated from the lower price
by a predictable strategy. Boundedness
of the price range gives finite real endpoints. Integrability is required under all equivalent
martingale measures of the grid. -/
theorem predictablyReplicates_onGrid_iff_lowerPrice_eq_superPrice [IsProbabilityMeasure M.P]
    (hC : C.maturity = N) (hNA : M.NoArbitrage ht N)
    (hi : ∀ Q, IsEMM ℱg M.P Sg N Q → Integrable Yg Q)
    (hl : BddBelow ((G).priceRange N C)) (hu : BddAbove ((G).priceRange N C)) :
    PredictablyReplicates ℱg M.P Sg N Yg ((G).lowerPrice N C) ↔
      (G).lowerPrice N C = (G).superPrice N C := by
  have hS (n : ℕ) (hn : n ≤ N) : StronglyMeasurable[ℱg n] (Sg n) :=
    stronglyMeasurable_toLp_pi fun i ↦ M.stronglyAdapted_deflated i (t n)
  have hYm : Measurable Yg := C.measurable.comp
    (measurable_pi_iff.mpr fun i ↦ (G).measurable_asset i N)
  have hr := M.priceRange_onGrid_terminalClaim_eq_emmPriceRange ht C hC
  obtain ⟨Q, hQ⟩ := (noArbitrage_iff_exists_isEMM hS).1 hNA
  rw [predictablyReplicates_iff_forall_isEMM_integral_eq hS hNA hYm]
  constructor
  · intro h
    have hs : (G).priceRange N C = {(G).lowerPrice N C} := by
      rw [hr]
      refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.2 ⟨Q, hQ, h Q hQ (hi Q hQ)⟩)
      rintro _ ⟨R, hR, rfl⟩
      exact Set.mem_singleton_iff.2 (h R hR (hi R hR))
    change (G).lowerPrice N C = sSup ((G).priceRange N C)
    rw [hs, csSup_singleton]
  · intro he R hR _
    have hmem : (∫ ω, Yg ω ∂R) ∈ (G).priceRange N C := hr ▸ ⟨R, hR, rfl⟩
    exact le_antisymm ((le_csSup hu hmem).trans_eq he.symm) (csInf_le hl hmem)

end Market

end Market

end MathFinLib
