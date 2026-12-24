/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Pricing.Market
public import MathFinLib.Probability.Brownian.SDE.YamadaWatanabe

/-!
# Prices in a market whose state solves a stochastic differential equation

A local or a stochastic volatility model is usually given by an equation for a state `X`, not by a
process on a named space. Let the assets and the numéraire of a market be measurable functions of
the path of `X`. If the equation has uniqueness in law, the price of a contract that pays at fixed
dates depends only on the coefficients, on the law of the start, on these functions and on the
contract. The sample space, the filtration and the driving Brownian family play no role
(`Market.price_eq_of_sdeUniqueInLawOn`).

The price is `Market.price Q c`, for any probability measure `Q` under which `X` solves the
equation. It is a price in the financial sense if `Q` is a pricing measure of the market and the
deflated cash flows are integrable; the theorem does not assume this, and does not give it.

## Main results

* `Market.price_eq_of_map_path_eq`: two markets whose state has one law of the path give one price.
* `Market.price_eq_of_sdeUniqueInLawOn`: the case of two weak solutions of one equation.

## References

* [P. Bilokon, *The Contract Is Not the Model*][Bilokon2026]
* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Section 5.3

## Tags

pricing functional, law invariance, weak solution, uniqueness in law, local volatility, stochastic
volatility, MSC 91G20, MSC 60H10, JEL G13
-/

@[expose] public section

open MeasureTheory MathFinLib.Contracts Filter
open MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonNoise
open scoped NNReal

namespace MathFinLib.Market

variable {ι κ J Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {Q : Measure Ω} {Q' : Measure Ω'} {M : Market κ Ω} {M' : Market κ Ω'}
  {S : κ → ℝ≥0 → C(ℝ≥0, ι → ℝ) → ℝ} {N : ℝ≥0 → C(ℝ≥0, ι → ℝ) → ℝ}
  {X : Ω → C(ℝ≥0, ι → ℝ)} {X' : Ω' → C(ℝ≥0, ι → ℝ)} {c : Contract κ}

/-- What a contract reads from the market is a function of the path of the state. -/
theorem observation_ae_eq_comp_path (hS : ∀ i t, M.asset i t =ᵐ[Q] fun ω ↦ S i t (X ω))
    (hN : ∀ t, M.numeraire t =ᵐ[Q] fun ω ↦ N t (X ω)) (c : Contract κ) :
    c.observation M.deflator M.asset =ᵐ[Q]
      fun ω ↦ c.observation (fun t x ↦ N 0 x / N t x) S (X ω) := by
  have : Countable {p // p ∈ c.obsList} := c.obsList.finite_toSet.countable.to_subtype
  have h1 : ∀ᵐ ω ∂Q, ∀ p : {p // p ∈ c.obsList}, M.asset p.1.1 p.1.2 ω = S p.1.1 p.1.2 (X ω) :=
    ae_all_iff.2 fun p ↦ hS p.1.1 p.1.2
  have h2 : ∀ᵐ ω ∂Q, ∀ t : {t // t ∈ c.dates}, M.numeraire t.1 ω = N t.1 (X ω) :=
    ae_all_iff.2 fun t ↦ hN t.1
  filter_upwards [h1, h2, hN 0] with ω h1 h2 h3
  exact Prod.ext (funext h1) (funext fun t ↦ by
    change M.numeraire 0 ω / M.numeraire t.1 ω = _
    rw [h3, h2 t]
    rfl)

/-- **One law of the state, one price.** Let the assets and the numéraire of two markets, on two
sample spaces, be the same measurable functions `S` and `N` of the path of a state, almost surely at
each date. If the paths have one law under `Q` and under `Q'`, a contract that pays at fixed dates
has one price in the two markets. -/
theorem price_eq_of_map_path_eq (hSm : ∀ i t, Measurable (S i t))
    (hNm : ∀ t, Measurable (N t)) (hX : Measurable X) (hX' : Measurable X')
    (hS : ∀ i t, M.asset i t =ᵐ[Q] fun ω ↦ S i t (X ω))
    (hN : ∀ t, M.numeraire t =ᵐ[Q] fun ω ↦ N t (X ω))
    (hS' : ∀ i t, M'.asset i t =ᵐ[Q'] fun ω ↦ S i t (X' ω))
    (hN' : ∀ t, M'.numeraire t =ᵐ[Q'] fun ω ↦ N t (X' ω)) (h : Q.map X = Q'.map X')
    (hc : c.FixedDated) : M.price Q c = M'.price Q' c := by
  have hm : Measurable (c.observation (fun t x ↦ N 0 x / N t x) S) :=
    c.measurable_observation (fun t ↦ (hNm 0).div (hNm t)) hSm
  refine price_eq_of_map_observation_eq M M' c hc ?_
  calc Q.map (c.observation M.deflator M.asset)
      = (Q.map X).map (c.observation (fun t x ↦ N 0 x / N t x) S) :=
        (Measure.map_congr (observation_ae_eq_comp_path hS hN c)).trans
          (Measure.map_map hm hX).symm
    _ = (Q'.map X').map (c.observation (fun t x ↦ N 0 x / N t x) S) := by rw [h]
    _ = Q'.map (c.observation M'.deflator M'.asset) :=
        (Measure.map_map hm hX').trans
          (Measure.map_congr (observation_ae_eq_comp_path hS' hN' c)).symm

/-- **The price does not depend on the space or on the driver.** Let `X` and `X'` solve
`dX = b(t, X) dt + σ(t, X) dB` on two filtered probability spaces, each for a Brownian family of its
own, with paths in `𝒞` and with one law of the start. Let the assets and the numéraire of two
markets on these spaces be the same measurable functions of the paths. If the equation has
uniqueness in law among the solutions with paths in the Borel set `𝒞`, and the coefficients are
jointly measurable, and path-integrable (`IsPathIntegrableCoeff`), then a contract that pays at
fixed dates has one price in the two markets. -/
theorem price_eq_of_sdeUniqueInLawOn [Finite ι] [Fintype J] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure Q'] {b : ℝ≥0 → (ι → ℝ) → ι → ℝ} {σ : ℝ≥0 → (ι → ℝ) → ι → J → ℝ}
    {𝒞 : Set C(ℝ≥0, ι → ℝ)} (hu : SDEUniqueInLawOn b σ 𝒞) (hbσ : IsPathIntegrableCoeff b σ)
    (h𝒞 : MeasurableSet 𝒞)
    {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ} {hB : IsBrownianFamily B ℱ Q}
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hX : SolvesSDE hB b σ X) (hX𝒞 : ∀ᵐ ω ∂Q, X ω ∈ 𝒞)
    {ℱ' : Filtration ℝ≥0 mΩ'} {B' : J → ℝ≥0 → Ω' → ℝ} {hB' : IsBrownianFamily B' ℱ' Q'}
    (hBc' : ∀ j ω, Continuous fun t ↦ B' j t ω) (hX' : SolvesSDE hB' b σ X')
    (hX'𝒞 : ∀ᵐ ω ∂Q', X' ω ∈ 𝒞) (h0 : Q.map (fun ω ↦ X ω 0) = Q'.map fun ω ↦ X' ω 0)
    (hSm : ∀ i t, Measurable (S i t)) (hNm : ∀ t, Measurable (N t))
    (hS : ∀ i t, M.asset i t =ᵐ[Q] fun ω ↦ S i t (X ω))
    (hN : ∀ t, M.numeraire t =ᵐ[Q] fun ω ↦ N t (X ω))
    (hS' : ∀ i t, M'.asset i t =ᵐ[Q'] fun ω ↦ S i t (X' ω))
    (hN' : ∀ t, M'.numeraire t =ᵐ[Q'] fun ω ↦ N t (X' ω)) (hc : c.FixedDated) :
    M.price Q c = M'.price Q' c :=
  price_eq_of_map_path_eq hSm hNm hX.measurable hX'.measurable hS hN hS' hN'
    (hu.map_eq hbσ h𝒞 hBc hX hX𝒞 hBc' hX' hX'𝒞 h0) hc

end MathFinLib.Market
