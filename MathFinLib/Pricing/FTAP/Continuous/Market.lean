/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.LocalizedGains
public import MathFinLib.Pricing.Market
public import MathFinLib.Pricing.ContinuousMarket
public import Mathlib.Order.CompleteLatticeIntervals

/-!
# Continuous trading in a market up to maturity

Restrict the market filtration and its prices in numéraire units to `[0,T]`.
The admissible completion starts from trades in the stopped prices, with
a common lower wealth bound along each approximating sequence. For continuous
deflated prices the absence of free lunches with vanishing risk is equivalent
to a common equivalent local martingale law.

A `Market.IsPricingMeasure` imposes true martingales and asks for equivalence
only on the terminal information. Each such measure has an equivalent extension.
In the other direction an integrable envelope turns each local martingale
into a martingale. A deterministic bound for each asset suffices.

## Main definitions

* `Market.intervalFiltration` samples the market filtration at all dates up to maturity.
* `Market.continuousGains` generates trades in the stopped deflated assets.
* `Market.localPricingLaws` uses globally equivalent local martingale laws.

## Main results

* `Market.localPricingLaws_nonempty_iff` is the first FTAP for continuous deflated prices.
* `Market.IsPricingMeasure.noFreeLunchVanishingRisk` works without a price bound.
* `Market.noFreeLunchVanishingRisk_iff_exists_isPricingMeasure` gives both directions
  for bounded deflated prices.

## References

* [C. Cuchiero and J. Teichmann, *A convergence result for the Emery topology and a variant of
  the proof of the fundamental theorem of asset pricing*][CuchieroTeichmann2015], Sections 2–3
* [F. Delbaen and W. Schachermayer, *A general version of the fundamental theorem of asset
  pricing*][DelbaenSchachermayer1994]
* [J. M. Harrison and S. R. Pliska, *Martingales and stochastic integrals in the theory of
  continuous trading*][HarrisonPliska1981]

## Tags

market, pricing measure, no free lunch with vanishing risk, FTAP, JEL G13, MSC 60G44
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace MathFinLib.Market

variable {ι Ω : Type*} {m : MeasurableSpace Ω} {M : Market ι Ω} {T : ℝ≥0} {Q : Measure Ω}

/-- Every nonnegative trading horizon yields a nonempty closed time interval.
Open `MathFinLib.Market` for the order instances on `Icc 0 T`. -/
scoped instance instFactZeroLe (T : ℝ≥0) : Fact (0 ≤ T) := ⟨zero_le⟩

/-- The market information on the closed time interval up to maturity. -/
def intervalFiltration (M : Market ι Ω) (T : ℝ≥0) : Filtration (Icc 0 T) m :=
  ContinuousMarket.sampledFiltration M.𝓕 (Subtype.mono_coe _)

/-- Simple gains after localization of the deflated prices on `[0,T]`. -/
noncomputable def continuousGains (M : Market ι Ω) (T : ℝ≥0) :
    Submodule ℝ (Icc 0 T → Ω → ℝ) :=
  localizedGains (M.intervalFiltration T) (fun i t ↦ M.deflated i t)

/-- Equivalent probabilities making all the deflated assets local martingales up to `T`. -/
noncomputable def localPricingLaws (M : Market ι Ω) (T : ℝ≥0) : Set (Measure Ω) :=
  localMartingaleLaws (M.intervalFiltration T) M.P (fun i t ↦ M.deflated i t)

/-- A positive continuous numéraire preserves continuity of prices after deflation. -/
theorem continuousOn_deflated
    (hS : ∀ i ω, ContinuousOn (fun t ↦ M.asset i t ω) (Icc 0 T))
    (hN : ∀ ω, ContinuousOn (fun t ↦ M.numeraire t ω) (Icc 0 T)) (i : ι) (ω : Ω) :
    ContinuousOn (fun t ↦ M.deflated i t ω) (Icc 0 T) :=
  (hS i ω).div (hN ω) fun t _ ↦ (M.numeraire_pos t ω).ne'

/-- Restricting the market clock preserves adaptedness. -/
lemma stronglyAdapted_interval (M : Market ι Ω) (T : ℝ≥0) (i : ι) :
    StronglyAdapted (M.intervalFiltration T) (fun t ↦ M.deflated i t) :=
  fun t ↦ M.stronglyAdapted_deflated i t

/-- A martingale on the restricted filtration is exactly a martingale frozen
at maturity on the original filtration. -/
theorem martingale_interval_iff [IsFiniteMeasure Q] {X : ℝ≥0 → Ω → ℝ} :
    Martingale (fun t : Icc 0 T ↦ X t) (M.intervalFiltration T) Q ↔
      Martingale (fun t ↦ X (min t T)) M.𝓕 Q := by
  constructor
  · intro h
    refine martingale_min_iff.mpr ⟨fun t ht ↦ h.1 ⟨t, zero_le, ht⟩,
      fun t ht ↦ h.integrable ⟨t, zero_le, ht⟩, ?_⟩
    intro s t hst ht
    exact (h.2 ⟨s, zero_le, hst.trans ht⟩ ⟨t, zero_le, ht⟩ hst).symm
  · intro h
    have hm := ContinuousMarket.martingale_comp_monotone h
      (Subtype.mono_coe (· ∈ Icc 0 T))
    have ht (t : Icc 0 T) : min t.val T = t.val := min_eq_left t.2.2
    simpa only [ht, intervalFiltration] using hm

/-- Local martingales with an integrable bound on the interval are true martingales.
The bounds may depend on the asset and the law. -/
theorem isPricingMeasure_of_mem_localPricingLaws_of_dominated (hQ : Q ∈ M.localPricingLaws T)
    (hb : ∀ i, ∃ B : Ω → ℝ, Integrable B Q ∧
      ∀ᵐ ω ∂Q, ∀ t ≤ T, ‖M.deflated i t ω‖ ≤ B ω) :
    M.IsPricingMeasure T Q := by
  have := hQ.1.isProb
  refine IsPricingMeasure.of_isEquivProbMeasure hQ.1 fun i ↦ martingale_interval_iff.mp ?_
  obtain ⟨B, hi, hu⟩ := hb i
  refine Locally.martingale_of_dominated (Locally.mono (fun _ h ↦ h.1) (hQ.2 i))
    (M.stronglyAdapted_interval T i) fun _ ↦ ⟨B, hi, ?_⟩
  exact hu.mono fun _ hω t _ ↦ hω t t.2.2

/-- An almost sure deterministic bound for each deflated asset suffices. -/
theorem isPricingMeasure_of_mem_localPricingLaws (hQ : Q ∈ M.localPricingLaws T)
    (hb : ∀ i, ∃ C : ℝ, ∀ᵐ ω ∂M.P, ∀ t ≤ T, ‖M.deflated i t ω‖ ≤ C) :
    M.IsPricingMeasure T Q := by
  have := hQ.1.isProb
  apply isPricingMeasure_of_mem_localPricingLaws_of_dominated hQ
  intro i
  obtain ⟨C, hu⟩ := hb i
  exact ⟨fun _ ↦ C, integrable_const _, hQ.1.ac.ae_le hu⟩

/-- A globally equivalent pricing measure is a local pricing law, for deflated prices with càdlàg
paths on `[0, T]`. -/
theorem IsPricingMeasure.mem_localPricingLaws_of_isCadlag
    (hc : ∀ i ω, IsCadlag fun t : Icc 0 T ↦ M.deflated i t ω) (hQ : M.IsPricingMeasure T Q)
    (hq : IsEquivProbMeasure M.P Q) : Q ∈ M.localPricingLaws T := by
  have := hq.isProb
  exact ⟨hq, fun i ↦ ProbabilityTheory.Martingale.IsLocalMartingale
    (martingale_interval_iff.mpr (hQ.martingale i)) (hc i)⟩

variable (hc : ∀ i ω, ContinuousOn (fun t ↦ M.deflated i t ω) (Icc 0 T))

include hc

/-- A globally equivalent pricing measure is a local pricing law. -/
theorem IsPricingMeasure.mem_localPricingLaws (hQ : M.IsPricingMeasure T Q)
    (hq : IsEquivProbMeasure M.P Q) : Q ∈ M.localPricingLaws T :=
  hQ.mem_localPricingLaws_of_isCadlag
    (fun i ω ↦ (continuousOn_iff_continuous_domRestrict.mp (hc i ω)).isCadlag) hq

/-- Every pricing measure has a globally equivalent local martingale extension
with the same probabilities on events known by maturity. -/
theorem IsPricingMeasure.exists_mem_localPricingLaws [IsFiniteMeasure M.P]
    (hQ : M.IsPricingMeasure T Q) :
    ∃ R ∈ M.localPricingLaws T, R.trim (M.𝓕.le T) = Q.trim (M.𝓕.le T) := by
  obtain ⟨R, hRP, hR, he⟩ := hQ.exists_isEquivProbMeasure
  exact ⟨R, hR.mem_localPricingLaws hc hRP, he⟩

variable [IsProbabilityMeasure M.P]

/-- **First FTAP for a continuous market.** The assets may be unbounded and no moment
condition is imposed under `M.P`. -/
theorem localPricingLaws_nonempty_iff :
    (M.localPricingLaws T).Nonempty ↔
      NoFreeLunchVanishingRisk (M.intervalFiltration T) M.P (M.continuousGains T) :=
  exists_equivalent_local_martingale_iff_noFreeLunchVanishingRisk
    (M.stronglyAdapted_interval T) fun i ω ↦ continuousOn_iff_continuous_domRestrict.mp (hc i ω)

/-- A pricing measure rules out free lunches even for the admissible limit class. -/
theorem IsPricingMeasure.noFreeLunchVanishingRisk (hQ : M.IsPricingMeasure T Q) :
    NoFreeLunchVanishingRisk (M.intervalFiltration T) M.P (M.continuousGains T) := by
  obtain ⟨R, hR, _⟩ := hQ.exists_mem_localPricingLaws hc
  exact (localPricingLaws_nonempty_iff hc).mp ⟨R, hR⟩

/-- **First FTAP with a true pricing measure** for continuous deflated assets
with a deterministic bound for each asset on the horizon. -/
theorem noFreeLunchVanishingRisk_iff_exists_isPricingMeasure
    (hb : ∀ i, ∃ C : ℝ, ∀ᵐ ω ∂M.P, ∀ t ≤ T, ‖M.deflated i t ω‖ ≤ C) :
    NoFreeLunchVanishingRisk (M.intervalFiltration T) M.P (M.continuousGains T) ↔
      ∃ Q, M.IsPricingMeasure T Q := by
  constructor
  · intro hn
    obtain ⟨R, hR⟩ := (localPricingLaws_nonempty_iff hc).mpr hn
    exact ⟨R, isPricingMeasure_of_mem_localPricingLaws hR hb⟩
  · rintro ⟨R, hR⟩
    exact hR.noFreeLunchVanishingRisk hc

end MathFinLib.Market
