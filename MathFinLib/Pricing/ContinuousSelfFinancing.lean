/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Pricing.Market
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoDifferential

/-!
# Self-financing trading in continuous time

Holdings are self-financing when the value of the portfolio changes only through the prices. For
prices with Itô differentials `dSⁱ = bⁱ dt + ∑ⱼ σⁱʲ dBʲ` this is `dV = ∑ᵢ φⁱ dSⁱ`, where
`V = ∑ᵢ φⁱ Sⁱ`. What has to be integrable is the gain of the whole portfolio, not the gain of each
position. This is the one notion of the library for a market driven by Brownian motions: a position
in a market (`IsSelfFinancing`) is the case in which the prices are those of the assets and of the
numéraire.

`MathFinLib.Pricing.SelfFinancingNumeraire` proves that the notion does not depend on the numéraire,
and `MathFinLib.Pricing.DeltaHedging` that the delta hedge of a pricing function is self-financing.

## Main definitions

* `IsSelfFinancingPortfolio`: self-financing holdings in finitely many Itô prices.
* `portfolioValue`, `Admissible`: the value of holdings in the assets and in the numéraire of a
  market, and a lower bound for it in units of the numéraire.
* `IsSelfFinancing`: self-financing holdings in the assets and in the numéraire of a market.

## Main results

* `isSelfFinancingPortfolio_iff`: the equation with any Itô differentials of the prices.
* `isSelfFinancingPortfolio_const`: constant holdings.
* `isSelfFinancingPortfolio_elim_iff`: the equation for holdings in assets and in a numéraire.

## References

* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], §4.5
* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991]
* [J. M. Harrison and S. R. Pliska, *Martingales and Stochastic Integrals in the Theory of
  Continuous Trading*][HarrisonPliska1981]

## Tags

self-financing strategy, market, stochastic integral, admissible trading, MSC 91G20, MSC 60H05,
JEL G13
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open MathFinLib.FilteredIto.CommonNoise
open scoped NNReal

namespace MathFinLib.ContinuousMarket

section Portfolio

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {J ι : Type*} [Fintype J] [Fintype ι] {B : J → ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianFamily B ℱ μ} {T : ℝ≥0} {S S' φ : ι → ℝ≥0 → Ω → ℝ}

/-- **Self-financing holdings in finitely many Itô prices.** The holdings `φⁱ` are predictable, the
prices have Itô differentials `dSⁱ = bⁱ dt + ∑ⱼ σⁱʲ dBʲ`, and the value `V = ∑ᵢ φⁱ Sⁱ` moves only
through the prices: `dV = ∑ᵢ φⁱ dSⁱ = (∑ᵢ φⁱ bⁱ) dt + ∑ⱼ (∑ᵢ φⁱ σⁱʲ) dBʲ` on `[0, T]`.

What has to be integrable is the gain of the whole portfolio, along almost every path:
`∑ᵢ φⁱ bⁱ` in `L¹(0, T]` and `∑ᵢ φⁱ σⁱʲ` in `L²(0, T]` for each `j`. The products `φⁱ bⁱ` and
`φⁱ σⁱʲ` of one asset need not be integrable, and no moment is asked. -/
structure IsSelfFinancingPortfolio (hB : IsBrownianFamily B ℱ μ) (T : ℝ≥0)
    (S φ : ι → ℝ≥0 → Ω → ℝ) : Prop where
  predictable : ∀ i, IsStronglyPredictable ℱ (φ i)
  exists_gain : ∃ (b : ι → ℝ≥0 → Ω → ℝ) (σ : ι → J → ℝ≥0 → Ω → ℝ),
    (∀ i, HasItoDifferential hB T (S i) (b i) (σ i)) ∧
    HasItoDifferential hB T (fun t ω ↦ ∑ i, φ i t ω * S i t ω)
      (fun s ω ↦ ∑ i, φ i s ω * b i s ω) fun j s ω ↦ ∑ i, φ i s ω * σ i j s ω

/-- Prices that agree on `[0, T]` along almost every path have the same self-financing
holdings. -/
theorem IsSelfFinancingPortfolio.congr (h : IsSelfFinancingPortfolio hB T S φ)
    (hS : ∀ᵐ ω ∂μ, ∀ t ≤ T, ∀ i, S i t ω = S' i t ω) : IsSelfFinancingPortfolio hB T S' φ := by
  obtain ⟨hφ, b, σ, hb, hV⟩ := h
  refine ⟨hφ, b, σ, fun i ↦ (hb i).congr (hS.mono fun ω h t ht ↦ h t ht i)
    (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl)
    fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl, hV.congr (hS.mono fun ω h t ht ↦ ?_)
    (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl)
    fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl⟩
  exact Finset.sum_congr rfl fun i _ ↦ by rw [h t ht i]

variable (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {b : ι → ℝ≥0 → Ω → ℝ}
  {σ : ι → J → ℝ≥0 → Ω → ℝ}
include hBc

/-- The self-financing equation may be tested with any Itô differentials of the prices, if the
Brownian paths are continuous: the coefficients are unique up to a null set
(`HasItoDifferential.unique`). -/
theorem isSelfFinancingPortfolio_iff
    (hS : ∀ i, HasItoDifferential hB T (S i) (b i) (σ i)) :
    IsSelfFinancingPortfolio hB T S φ ↔ (∀ i, IsStronglyPredictable ℱ (φ i)) ∧
      HasItoDifferential hB T (fun t ω ↦ ∑ i, φ i t ω * S i t ω)
        (fun s ω ↦ ∑ i, φ i s ω * b i s ω) fun j s ω ↦ ∑ i, φ i s ω * σ i j s ω := by
  refine ⟨fun ⟨hφ, b', σ', hS', hV⟩ ↦ ⟨hφ, ?_⟩, fun ⟨hφ, hV⟩ ↦ ⟨hφ, b, σ, hS, hV⟩⟩
  have hu := fun i ↦ (hS' i).unique hBc (hS i)
  refine hV.congr (ae_of_all _ fun ω t _ ↦ rfl) ?_ fun j ↦ ?_
  · filter_upwards [ae_all_iff.mpr fun i ↦ (hu i).1] with ω h
    filter_upwards [ae_all_iff.mpr h] with s hs
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hs i]
  · filter_upwards [ae_all_iff.mpr fun i ↦ (hu i).2 j] with ω h
    filter_upwards [ae_all_iff.mpr h] with s hs
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hs i]

/-- **Constant holdings are self-financing**, whatever the prices. -/
theorem isSelfFinancingPortfolio_const (hS : ∀ i, HasItoDifferential hB T (S i) (b i) (σ i))
    (c : ι → ℝ) : IsSelfFinancingPortfolio hB T S fun i _ _ ↦ c i :=
  ⟨fun _ ↦ stronglyMeasurable_const, b, σ, hS,
    HasItoDifferential.sum hBc Finset.univ fun i _ ↦ (hS i).const_mul hBc (c i)⟩

/-- **Holdings in assets and in a numéraire.** The self-financing equation of `ψ` units of the
numéraire `N` and `φⁱ` units of the assets `Sⁱ`: the value `ψ N + ∑ᵢ φⁱ Sⁱ` changes by
`ψ dN + ∑ᵢ φⁱ dSⁱ`. -/
theorem isSelfFinancingPortfolio_elim_iff {N ν ψ : ℝ≥0 → Ω → ℝ} {η : J → ℝ≥0 → Ω → ℝ}
    (hN : HasItoDifferential hB T N ν η) (hS : ∀ i, HasItoDifferential hB T (S i) (b i) (σ i)) :
    IsSelfFinancingPortfolio hB T (fun k : Option ι ↦ k.elim N S) (fun k ↦ k.elim ψ φ) ↔
      (IsStronglyPredictable ℱ ψ ∧ ∀ i, IsStronglyPredictable ℱ (φ i)) ∧
        HasItoDifferential hB T (fun t ω ↦ ψ t ω * N t ω + ∑ i, φ i t ω * S i t ω)
          (fun s ω ↦ ψ s ω * ν s ω + ∑ i, φ i s ω * b i s ω)
          fun j s ω ↦ ψ s ω * η j s ω + ∑ i, φ i s ω * σ i j s ω := by
  have hprice (k : Option ι) : HasItoDifferential hB T (k.elim N S : ℝ≥0 → Ω → ℝ) (k.elim ν b)
      (k.elim η σ) := by
    cases k with
    | none => exact hN
    | some i => exact hS i
  rw [isSelfFinancingPortfolio_iff hBc hprice, Option.forall]
  simp only [Fintype.sum_option, Option.elim_none, Option.elim_some]

end Portfolio

/-! ### The assets and the numéraire of a market -/

section Market

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ι : Type*} [Fintype ι]

/-- The value of `φⁱ` units of the assets and `ψ` units of the numéraire. -/
def portfolioValue (M : Market ι Ω) (φ : ι → ℝ≥0 → Ω → ℝ) (ψ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ψ t ω * M.numeraire t ω + ∑ i, φ i t ω * M.asset i t ω

/-- The value of the portfolio has a deterministic lower bound in units of the numéraire, on one
full-measure set of scenarios for the whole horizon. -/
def Admissible (M : Market ι Ω) (T : ℝ≥0) (φ : ι → ℝ≥0 → Ω → ℝ) (ψ : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ a : ℝ, ∀ᵐ ω ∂M.P, ∀ t ≤ T, a ≤ portfolioValue M φ ψ t ω / M.numeraire t ω

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J]
  {B : J → ℝ≥0 → Ω → ℝ}

/-- **Self-financing holdings in a market**: `φⁱ` units of the assets and `ψ` units of the
numéraire, as holdings in finitely many Itô prices. The Brownian family has its own measure and its
own filtration, so that the null events may be added to the information of the market, and so that
the prices may be read under a pricing measure. -/
abbrev IsSelfFinancing (M : Market ι Ω) (hB : IsBrownianFamily B ℱ μ) (T : ℝ≥0)
    (φ : ι → ℝ≥0 → Ω → ℝ) (ψ : ℝ≥0 → Ω → ℝ) : Prop :=
  IsSelfFinancingPortfolio hB T (fun k : Option ι ↦ k.elim M.numeraire M.asset)
    fun k ↦ k.elim ψ φ

end Market

end MathFinLib.ContinuousMarket
