/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Pricing.ContinuousSelfFinancing
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoDifferential
public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonLift

/-!
# Self-financing trading does not depend on the numéraire

Holdings are self-financing in the prices `Sⁱ` if and only if they are self-financing in the prices
`Sⁱ / N`, for an Itô process `N` that almost surely has no zero on `[0, T]`. The market has finitely
many assets and a finite Brownian family; `N` may be a bank account, a bond, a stock, or a process
that is not traded.

The reason is the product rule. If `dV = ∑ᵢ φⁱ dSⁱ` and `V = ∑ᵢ φⁱ Sⁱ`, then for every Itô process
`M` the rule for `d(VM)` is the sum of `φⁱ` times the rule for `d(SⁱM)`, with the covariation terms
included. The quotient is the case `M = 1/N`, and the converse is the case `M = N`.

## Which gains have to be integrable

`IsSelfFinancingPortfolio` asks that the gain of the whole portfolio be integrable along almost
every path: `∑ᵢ φⁱ bⁱ` in `L¹(0, T]` and `∑ᵢ φⁱ σⁱʲ` in `L²(0, T]`. In this form nothing has to be
assumed on the other side: the integrability is carried over by the product rule, in both
directions.

`IsSelfFinancing`, the notion of `MathFinLib.Pricing.ContinuousSelfFinancing` for one stock and a
bank account, asks more: the gain of each position is integrable on its own, and the diffusion of
the stock position is square integrable in time and scenario. These conditions can depend on the
numéraire. Discounted by itself the bank account does not move, and nothing is asked of the bank
holdings; in currency their gain has to be integrable. `isSelfFinancing_iff_portfolio` states
exactly what separates the two notions, and `isSelfFinancing_deflated_iff` is the change of
numéraire for `IsSelfFinancing`. In general its last condition cannot be left out: a market without
noise shows it in `MathFinLibExamples.Applications.NumeraireChange`. In the Black–Scholes market
with `σ ≠ 0` it holds by itself, and `IsSelfFinancing` does not depend on the unit
(`isSelfFinancing_itoMarket_iff_discounted_of_ne_zero` in
`MathFinLib.Models.BlackScholes.CallSettlementFinancing`).

## Main definitions

* `IsSelfFinancingPortfolio`: self-financing holdings in finitely many Itô prices.

## Main results

* `isSelfFinancingPortfolio_div_iff`: invariance under a change of numéraire.
* `isSelfFinancingPortfolio_option_iff`: with holdings in the numéraire, the deflated wealth moves
  only through the other deflated assets.
* `isSelfFinancingPortfolio_bank_iff`: the bank account as numéraire.
* `isSelfFinancing_iff_portfolio`: the comparison with `IsSelfFinancing`.
* `isSelfFinancing_deflated_iff`: the change of numéraire for `IsSelfFinancing`.

## References

* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII],
  §4.5 (the discounted portfolio value) and §9.2 (numéraires)
* [H. Geman, N. El Karoui and J.-C. Rochet, *Changes of Numéraire, Changes of Probability Measure
  and Option Pricing*][GemanElKarouiRochet1995]
* [J. M. Harrison and S. R. Pliska, *Martingales and Stochastic Integrals in the Theory of
  Continuous Trading*][HarrisonPliska1981]

## Tags

numéraire, self-financing strategy, discounting, bank account, Itô product rule, MSC 91G10,
MSC 60H05, JEL G11
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonNoise
  MathFinLib.FilteredIto.CommonPredictable
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg nullAugmentation)
open scoped NNReal ENNReal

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
`φⁱ σⁱʲ` of one asset need not be integrable, and no moment is asked.

For one stock and a bank account, `IsSelfFinancing` is this notion together with conditions on the
separate gains of the two positions (`isSelfFinancing_iff_portfolio`). -/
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

variable (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
include hBc

/-- The self-financing equation may be tested with any Itô differentials of the prices, if the
Brownian paths are continuous: the coefficients are unique up to a null set
(`HasItoDifferential.unique`). -/
theorem isSelfFinancingPortfolio_iff {b : ι → ℝ≥0 → Ω → ℝ} {σ : ι → J → ℝ≥0 → Ω → ℝ}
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

/-! The results below ask that the Brownian paths be continuous and that the null events be known at
time zero. -/

variable (h0 : nullsAlg mΩ μ ≤ ℱ 0)
include h0

/-- **A change of the unit of account keeps the holdings self-financing.** If all prices are
multiplied by one process `M` with an Itô differential, self-financing holdings stay
self-financing (continuous Brownian paths, null events known at time zero). `M` may be an exchange
rate or the reciprocal of a numéraire, and may be zero or negative. -/
theorem IsSelfFinancingPortfolio.mul {M m : ℝ≥0 → Ω → ℝ} {κ : J → ℝ≥0 → Ω → ℝ}
    (h : IsSelfFinancingPortfolio hB T S φ) (hM : HasItoDifferential hB T M m κ) :
    IsSelfFinancingPortfolio hB T (fun i t ω ↦ S i t ω * M t ω) φ := by
  obtain ⟨hφ, b, σ, hS, hV⟩ := h
  refine ⟨hφ, _, _, fun i ↦ (hS i).mul hBc h0 hM, (hV.mul hBc h0 hM).congr
    (ae_of_all _ fun ω t _ ↦ ?_) (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_)
    fun j ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_⟩
  · simp only [Finset.sum_mul, mul_assoc]
  · simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (γ := J)]
    congr 1
    · congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring
    · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  · simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Self-financing does not depend on the numéraire.** Let `N` have an Itô differential
`dN = ν dt + ∑ⱼ ηⱼ dBʲ` and, almost surely, no zero on `[0, T]`; a positive price is the case of
interest. Holdings are self-financing in the prices `Sⁱ` if and only if they are self-financing in
the prices `Sⁱ / N`. `N` may be one of the `Sⁱ`, and need not be.

Nothing is assumed about integrability on either side: that the prices `Sⁱ / N` have Itô
differentials when the `Sⁱ` have, that the gain of the portfolio is integrable in one unit when it
is in the other, and the converses, are part of the statement. The Brownian paths are continuous
and the null events are known at time zero, as for every result of this section. -/
theorem isSelfFinancingPortfolio_div_iff {N ν : ℝ≥0 → Ω → ℝ} {η : J → ℝ≥0 → Ω → ℝ}
    (hN : HasItoDifferential hB T N ν η) (hN0 : ∀ᵐ ω ∂μ, ∀ t ≤ T, N t ω ≠ 0) :
    IsSelfFinancingPortfolio hB T (fun i t ω ↦ S i t ω / N t ω) φ ↔
      IsSelfFinancingPortfolio hB T S φ := by
  refine ⟨fun h ↦ (h.mul hBc h0 hN).congr ?_, fun h ↦ ?_⟩
  · filter_upwards [hN0] with ω h t ht i
    exact div_mul_cancel₀ _ (h t ht)
  · simpa only [div_eq_mul_inv] using h.mul hBc h0 (hN.inv hBc h0 hN0)

/-- **Holdings of the assets and of the numéraire.** With `φⁱ` units of the assets `Sⁱ` and `ψ`
units of the numéraire `N`, which almost surely has no zero on `[0, T]`, the wealth
`V = ∑ᵢ φⁱ Sⁱ + ψ N` is self-financing if and only if the holdings are predictable and the
wealth in units of `N` moves only through the deflated assets: `d(V/N) = ∑ᵢ φⁱ d(Sⁱ/N)`. The
numéraire holdings have dropped out of the gain. The differentials
`d(Sⁱ/N) = bⁱ dt + ∑ⱼ σⁱʲ dBʲ` are given; `HasItoDifferential.div` computes them (continuous
Brownian paths, null events known at time zero). -/
theorem isSelfFinancingPortfolio_option_iff {N ν ψ : ℝ≥0 → Ω → ℝ} {η : J → ℝ≥0 → Ω → ℝ}
    {b : ι → ℝ≥0 → Ω → ℝ} {σ : ι → J → ℝ≥0 → Ω → ℝ}
    (hN : HasItoDifferential hB T N ν η) (hN0 : ∀ᵐ ω ∂μ, ∀ t ≤ T, N t ω ≠ 0)
    (hS : ∀ i, HasItoDifferential hB T (fun t ω ↦ S i t ω / N t ω) (b i) (σ i)) :
    IsSelfFinancingPortfolio hB T (fun k : Option ι ↦ k.elim N S) (fun k ↦ k.elim ψ φ) ↔
      ((∀ i, IsStronglyPredictable ℱ (φ i)) ∧ IsStronglyPredictable ℱ ψ) ∧
      HasItoDifferential hB T (fun t ω ↦ (∑ i, φ i t ω * S i t ω + ψ t ω * N t ω) / N t ω)
        (fun s ω ↦ ∑ i, φ i s ω * b i s ω) fun j s ω ↦ ∑ i, φ i s ω * σ i j s ω := by
  have hprice (k : Option ι) : HasItoDifferential hB T
      (fun t ω ↦ (k.elim N S : ℝ≥0 → Ω → ℝ) t ω / N t ω) (k.elim (fun _ _ ↦ 0) b)
      (k.elim (fun _ _ _ ↦ 0) σ) := by
    cases k with
    | none =>
      refine (HasItoDifferential.const hB hBc T 1).congr ?_
        (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl)
        fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl
      filter_upwards [hN0] with ω h t ht
      exact (div_self (h t ht)).symm
    | some i => exact hS i
  rw [← isSelfFinancingPortfolio_div_iff hBc h0 hN hN0, isSelfFinancingPortfolio_iff hBc hprice]
  refine and_congr ⟨fun h ↦ ⟨fun i ↦ h (some i), h none⟩, fun h k ↦ ?_⟩ ?_
  · cases k with
    | none => exact h.2
    | some i => exact h.1 i
  · simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, mul_zero, zero_add,
      add_div, Finset.sum_div, mul_div_assoc]
    simp only [add_comm]

/-- **The bank account as numéraire.** Let `dN = r N dt` be a bank account that almost surely has no
zero on `[0, T]`, with a short rate `r`, and `dSⁱ = bⁱ dt + ∑ⱼ σⁱʲ dBʲ`. Only the product `r N` is
used of the rate: it has a predictable version integrable in time. Predictable holdings `φ` of the
assets and `ψ` of the account are self-financing if and only if the discounted wealth satisfies
`d(V/N) = ∑ᵢ φⁱ (bⁱ - r Sⁱ)/N dt + ∑ⱼ (∑ᵢ φⁱ σⁱʲ/N) dBʲ`, which is `∑ᵢ φⁱ d(Sⁱ/N)` (continuous
Brownian paths, null events known at time zero). -/
theorem isSelfFinancingPortfolio_bank_iff {N r ψ : ℝ≥0 → Ω → ℝ} {b : ι → ℝ≥0 → Ω → ℝ}
    {σ : ι → J → ℝ≥0 → Ω → ℝ}
    (hN : HasItoDifferential hB T N (fun s ω ↦ r s ω * N s ω) fun _ _ _ ↦ 0)
    (hN0 : ∀ᵐ ω ∂μ, ∀ t ≤ T, N t ω ≠ 0)
    (hS : ∀ i, HasItoDifferential hB T (S i) (b i) (σ i)) :
    IsSelfFinancingPortfolio hB T (fun k : Option ι ↦ k.elim N S) (fun k ↦ k.elim ψ φ) ↔
      ((∀ i, IsStronglyPredictable ℱ (φ i)) ∧ IsStronglyPredictable ℱ ψ) ∧
      HasItoDifferential hB T (fun t ω ↦ (∑ i, φ i t ω * S i t ω + ψ t ω * N t ω) / N t ω)
        (fun s ω ↦ ∑ i, φ i s ω * ((b i s ω - r s ω * S i s ω) / N s ω))
        fun j s ω ↦ ∑ i, φ i s ω * (σ i j s ω / N s ω) := by
  refine isSelfFinancingPortfolio_option_iff hBc h0 hN hN0 fun i ↦
    ((hS i).div hBc h0 hN hN0).congr (ae_of_all _ fun _ _ _ ↦ rfl) ?_
      fun j ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ by simp
  filter_upwards [hN0] with ω h
  refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_
  have := h s hs.2
  simp only [mul_zero, Finset.sum_const_zero, zero_div, add_zero]
  field_simp

end Portfolio

/-! ### One stock and a bank account with square integrable gains -/

section OneStock

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {M : Market Unit Ω} {B : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  [IsProbabilityMeasure M.P] {Δ ψ : ℝ≥0 → Ω → ℝ}

/-- The Brownian motion of the market as a family with one member, on the information of the market
with the null events added. -/
theorem ItoMarket.family (D : ItoMarket M B T) :
    IsBrownianFamily (fun _ : Unit ↦ B) (nullAugmentation M.𝓕 M.P) M.P :=
  (IsBrownianFamily.singleton D.driver).nullAugmentation

/-- The differential of the stock: `dS = b dt + σ dB`. -/
theorem ItoMarket.hasItoDifferential_asset (D : ItoMarket M B T) :
    HasItoDifferential D.family T (M.asset ()) D.stockDrift fun _ ↦ D.stockVol :=
  (hasItoDifferential_iff_itoContinuousMod D.driver D.driver_continuous
    (M.asset_adapted () 0).measurable D.stockDrift_predictable D.stockDrift_integrable
    D.stockVol_memLp).mpr D.asset_eq

/-- The differential of the bank account: `dN = a dt`. -/
theorem ItoMarket.hasItoDifferential_numeraire (D : ItoMarket M B T) :
    HasItoDifferential D.family T M.numeraire D.bankRate fun _ _ _ ↦ 0 :=
  HasItoDifferential.of_driftPath _ (fun _ ↦ D.driver_continuous)
    ((M.numeraire_adapted 0).mono le_sup_left).measurable
    (PredictableMemLp.of_ae le_sup_right
      (CommonLift.predictable_mono (fun _ ↦ le_sup_left) D.bankRate_predictable)
      (D.bankRate_integrable.mono fun _ h ↦ memLp_one_iff_integrable.mpr h)) D.numeraire_eq

/-- **The two notions of self-financing compared.** `IsSelfFinancing D Δ ψ` is
`IsSelfFinancingPortfolio` for the bank account and the stock, on the information of the market
with the null events added, together with three conditions on the separate gains: the drift gain of
the stock and the gain of the bank account are each integrable in time, and the diffusion of the
stock position is square integrable in time and scenario. The holdings are predictable for the
market's own information. -/
theorem isSelfFinancing_iff_portfolio (D : ItoMarket M B T) :
    IsSelfFinancing D Δ ψ ↔
      (IsStronglyPredictable M.𝓕 Δ ∧ IsStronglyPredictable M.𝓕 ψ) ∧
      ((∀ᵐ ω ∂M.P, IntegrableOn (fun s ↦ Δ s ω * D.stockDrift s ω) (Ioc 0 T) timeMeasure) ∧
        (∀ᵐ ω ∂M.P, IntegrableOn (fun s ↦ ψ s ω * D.bankRate s ω) (Ioc 0 T) timeMeasure) ∧
        MemLp (Function.uncurry fun s ω ↦ Δ s ω * D.stockVol s ω) 2
          (trimMeasureT (μ := M.P) T M.𝓕)) ∧
      IsSelfFinancingPortfolio D.family T (fun k : Option Unit ↦ k.elim M.numeraire M.asset)
        (fun k ↦ k.elim ψ fun _ ↦ Δ) := by
  have hle (t : ℝ≥0) : M.𝓕 t ≤ nullAugmentation M.𝓕 M.P t := le_sup_left
  have hprice (k : Option Unit) : HasItoDifferential D.family T
      (k.elim M.numeraire M.asset : ℝ≥0 → Ω → ℝ) (k.elim D.bankRate fun _ ↦ D.stockDrift)
      (k.elim (fun _ _ _ ↦ 0) fun _ _ ↦ D.stockVol) := by
    cases k with
    | none => exact D.hasItoDifferential_numeraire
    | some i => exact D.hasItoDifferential_asset
  -- the equation of the portfolio, for predictable holdings with the three conditions
  have key (hΔ : IsStronglyPredictable M.𝓕 Δ) (hψ : IsStronglyPredictable M.𝓕 ψ)
      (h1 : ∀ᵐ ω ∂M.P, IntegrableOn (fun s ↦ Δ s ω * D.stockDrift s ω) (Ioc 0 T) timeMeasure)
      (h2 : ∀ᵐ ω ∂M.P, IntegrableOn (fun s ↦ ψ s ω * D.bankRate s ω) (Ioc 0 T) timeMeasure)
      (h3 : MemLp (Function.uncurry fun s ω ↦ Δ s ω * D.stockVol s ω) 2
        (trimMeasureT (μ := M.P) T M.𝓕)) :
      IsSelfFinancingPortfolio D.family T (fun k : Option Unit ↦ k.elim M.numeraire M.asset)
        (fun k ↦ k.elim ψ fun _ ↦ Δ) ↔
      ∀ᵐ ω ∂M.P, ∀ t ≤ T, portfolioValue M Δ ψ t ω = portfolioValue M Δ ψ 0 ω
        + D.stockGain Δ h3 t ω + D.bankGain ψ t ω := by
    rw [isSelfFinancingPortfolio_iff (fun _ ↦ D.driver_continuous) hprice]
    have hpred (k : Option Unit) : IsStronglyPredictable (nullAugmentation M.𝓕 M.P)
        (k.elim ψ fun _ ↦ Δ : ℝ≥0 → Ω → ℝ) := by
      cases k with
      | none => exact CommonLift.predictable_mono hle hψ
      | some i => exact CommonLift.predictable_mono hle hΔ
    have hinit : Measurable[M.𝓕 0] (portfolioValue M Δ ψ 0) :=
      (((hΔ.stronglyAdapted 0).mul (M.asset_adapted () 0)).add
        ((hψ.stronglyAdapted 0).mul (M.numeraire_adapted 0))).measurable
    have hadd : ∀ᵐ ω ∂M.P, IntegrableOn (fun s ↦ Δ s ω * D.stockDrift s ω
        + ψ s ω * D.bankRate s ω) (Ioc 0 T) timeMeasure := by
      filter_upwards [h1, h2] with ω h4 h5 using h4.add h5
    have hiff := hasItoDifferential_iff_itoContinuousMod (T := T) (X := portfolioValue M Δ ψ)
      (a := fun s ω ↦ Δ s ω * D.stockDrift s ω + ψ s ω * D.bankRate s ω) D.driver
      D.driver_continuous hinit ((hΔ.fun_mul D.stockDrift_predictable).fun_add
        (hψ.fun_mul D.bankRate_predictable)) hadd h3
    have hform : HasItoDifferential D.family T
        (fun t ω ↦ ∑ k : Option Unit, (k.elim ψ fun _ ↦ Δ : ℝ≥0 → Ω → ℝ) t ω *
          (k.elim M.numeraire M.asset : ℝ≥0 → Ω → ℝ) t ω)
        (fun s ω ↦ ∑ k : Option Unit, (k.elim ψ fun _ ↦ Δ : ℝ≥0 → Ω → ℝ) s ω *
          (k.elim D.bankRate fun _ ↦ D.stockDrift : ℝ≥0 → Ω → ℝ) s ω)
        (fun j s ω ↦ ∑ k : Option Unit, (k.elim ψ fun _ ↦ Δ : ℝ≥0 → Ω → ℝ) s ω *
          (k.elim (fun _ _ _ ↦ 0) fun _ _ ↦ D.stockVol : Unit → ℝ≥0 → Ω → ℝ) j s ω) ↔
        HasItoDifferential D.family T (portfolioValue M Δ ψ)
          (fun s ω ↦ Δ s ω * D.stockDrift s ω + ψ s ω * D.bankRate s ω)
          fun _ s ω ↦ Δ s ω * D.stockVol s ω := by
      simp only [Fintype.sum_option, Finset.univ_unique, Finset.sum_singleton, Option.elim_none,
        Option.elim_some, mul_zero, zero_add]
      simp only [add_comm (ψ _ _ * _)]
      rfl
    rw [hform]
    refine (and_iff_right hpred).trans (hiff.trans (eventually_congr ?_))
    filter_upwards [h1, h2] with ω h4 h5
    refine forall₂_congr fun t ht ↦ ?_
    have hs : Ioc (0 : ℝ≥0) t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht
    rw [integral_add (h4.mono_set hs) (h5.mono_set hs), ItoMarket.stockGain, ItoMarket.bankGain,
      ← add_assoc, ← add_assoc, add_right_comm (portfolioValue M Δ ψ 0 ω + _)]
  exact ⟨fun h ↦ ⟨⟨h.1, h.2⟩, ⟨h.3, h.4, h.5⟩, (key h.1 h.2 h.3 h.4 h.5).mpr h.6⟩,
    fun ⟨⟨hΔ, hψ⟩, ⟨h1, h2, h3⟩, h⟩ ↦ ⟨hΔ, hψ, h1, h2, h3, (key hΔ hψ h1 h2 h3).mp h⟩⟩

/-- **The numéraire of a one-stock market.** Let `D` describe a market with bank account `N`, and
`D'` the same market in units of `N`: the stock costs `S/N` and the bank account costs `1`. If
`c ≤ N ≤ C` on `[0, T]` for constants `0 < c ≤ C`, then holdings are self-financing in `D` if and
only if they are self-financing in `D'` and the gain `∫ ψ dN` of the bank account is integrable in
time. The coefficients of `D'` are not assumed to be those of the quotient rule: they are, up to a
null set.

The two conditions come from what `IsSelfFinancing` asks beyond the equation. In `D'` the bank
account does not move, so nothing is asked of `ψ`; in `D` the gain of the account has to be
integrable on its own. The bounds on `N` carry the square integrability of the stock position from
one unit to the other. `isSelfFinancingPortfolio_div_iff` needs neither. -/
theorem isSelfFinancing_deflated_iff {M' : Market Unit Ω} [IsProbabilityMeasure M'.P]
    (D : ItoMarket M B T) (D' : ItoMarket M' B T) (hP : M'.P = M.P) (h𝓕 : M'.𝓕 = M.𝓕)
    (hS : ∀ᵐ ω ∂M.P, ∀ t ≤ T, M'.asset () t ω = M.deflated () t ω)
    (hN : ∀ᵐ ω ∂M.P, ∀ t ≤ T, M'.numeraire t ω = 1) {c C : ℝ} (hc : 0 < c)
    (hbound : ∀ᵐ ω ∂M.P, ∀ t ≤ T, c ≤ M.numeraire t ω ∧ M.numeraire t ω ≤ C) :
    IsSelfFinancing D Δ ψ ↔ IsSelfFinancing D' Δ ψ ∧
      ∀ᵐ ω ∂M.P, IntegrableOn (fun s ↦ ψ s ω * D.bankRate s ω) (Ioc 0 T) timeMeasure := by
  obtain ⟨P', 𝓕', asset', numeraire', hpos', hSa', hNa'⟩ := M'
  dsimp only at hP h𝓕 hS hN
  subst hP h𝓕
  have hBc := fun _ : Unit ↦ D.driver_continuous
  have h0 : nullsAlg mΩ M.P ≤ nullAugmentation M.𝓕 M.P 0 := le_sup_right
  have hN0 : ∀ᵐ ω ∂M.P, ∀ t ≤ T, M.numeraire t ω ≠ 0 :=
    ae_of_all _ fun ω t _ ↦ (M.numeraire_pos t ω).ne'
  -- the coefficients of `D'` are those of the quotient rule
  obtain ⟨hdrift, hvol⟩ := (((D.hasItoDifferential_asset.div hBc h0
    D.hasItoDifferential_numeraire hN0).congr (hS.mono fun ω h t ht ↦ (h t ht).symm)
    (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl)
    fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl).unique hBc D'.hasItoDifferential_asset)
  obtain ⟨hbank, -⟩ := ((HasItoDifferential.const D.family hBc T 1).congr
    (hN.mono fun ω h t ht ↦ (h t ht).symm) (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl)
    fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl).unique hBc
      D'.hasItoDifferential_numeraire
  -- the two portfolio equations are equivalent
  have hport : IsSelfFinancingPortfolio D'.family T
      (fun k : Option Unit ↦ k.elim numeraire' asset') (fun k ↦ k.elim ψ fun _ ↦ Δ) ↔
      IsSelfFinancingPortfolio D.family T (fun k : Option Unit ↦ k.elim M.numeraire M.asset)
        (fun k ↦ k.elim ψ fun _ ↦ Δ) := by
    refine Iff.trans ?_ (isSelfFinancingPortfolio_div_iff hBc h0 D.hasItoDifferential_numeraire hN0)
    have he : ∀ᵐ ω ∂M.P, ∀ t ≤ T, ∀ k : Option Unit,
        (k.elim numeraire' asset' : ℝ≥0 → Ω → ℝ) t ω
          = (k.elim M.numeraire M.asset : ℝ≥0 → Ω → ℝ) t ω / M.numeraire t ω := by
      filter_upwards [hS, hN, hN0] with ω h1 h2 h3 t ht k
      cases k with
      | none => exact (h2 t ht).trans (div_self (h3 t ht)).symm
      | some i => exact h1 t ht
    exact ⟨fun h ↦ h.congr he, fun h ↦ h.congr (he.mono fun ω h t ht k ↦ (h t ht k).symm)⟩
  -- a continuous factor keeps a path integrable
  have hbdd {g u : ℝ≥0 → ℝ} (hg : ContinuousOn g (Icc 0 T))
      (hu : IntegrableOn u (Ioc 0 T) timeMeasure) :
      IntegrableOn (fun s ↦ g s * u s) (Ioc 0 T) timeMeasure := by
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
    exact Integrable.bdd_mul hu
      ((hg.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hK s (Ioc_subset_Icc_self hs))
  -- the facts used along one path
  have hpath (h : IsSelfFinancingPortfolio D.family T
      (fun k : Option Unit ↦ k.elim M.numeraire M.asset) (fun k ↦ k.elim ψ fun _ ↦ Δ)) :
      ∀ᵐ ω ∂M.P, ContinuousOn (fun s ↦ M.numeraire s ω) (Icc 0 T) ∧
        ContinuousOn (fun s ↦ ψ s ω * M.numeraire s ω + Δ s ω * M.asset () s ω) (Icc 0 T) := by
    obtain ⟨-, _, _, -, hV⟩ := h
    filter_upwards [D.hasItoDifferential_numeraire.ae_continuousOn hBc, hV.ae_continuousOn hBc]
      with ω h1 h2
    exact ⟨h1, by simpa [Fintype.sum_option] using h2⟩
  have hcomp {u v : ℝ≥0 → Ω → ℝ} (hu : IsStronglyPredictable M.𝓕 u)
      (hv : IsStronglyPredictable M.𝓕 v) {K : ℝ}
      (huv : ∀ᵐ ω ∂M.P, ∀ᵐ s ∂timeMeasureT T, ‖u s ω‖ ≤ K * ‖v s ω‖)
      (hv2 : MemLp (Function.uncurry v) 2 (trimMeasureT (μ := M.P) T M.𝓕)) :
      MemLp (Function.uncurry u) 2 (trimMeasureT (μ := M.P) T M.𝓕) := by
    refine hv2.of_le_mul (c := K) hu.aestronglyMeasurable
      (LocalIto.ae_trimMeasureT_of_ae_ae (S := {z | ‖u z.1 z.2‖ ≤ K * ‖v z.1 z.2‖}) ?_ huv)
    let : MeasurableSpace (ℝ≥0 × Ω) := M.𝓕.predictable
    exact measurableSet_le hu.measurable.norm (hv.measurable.norm.const_mul K)
  have hNpos (s : ℝ≥0) (ω : Ω) : M.numeraire s ω ≠ 0 := (M.numeraire_pos s ω).ne'
  rw [isSelfFinancing_iff_portfolio D, isSelfFinancing_iff_portfolio D']
  constructor
  · rintro ⟨hp, ⟨h1, h2, h3⟩, h⟩
    refine ⟨⟨hp, ⟨?_, ?_, ?_⟩, hport.mpr h⟩, h2⟩
    · filter_upwards [h1, h2, D.bankRate_integrable, hpath h, hdrift] with ω h4 h5 h6 ⟨h7, h8⟩ h9
      have hinv := h7.inv₀ fun s _ ↦ hNpos s ω
      refine (((hbdd hinv h4).sub (hbdd ((h8.mul hinv).mul hinv) h6)).add (hbdd hinv h5)).congr ?_
      filter_upwards [h9] with s h10
      have := hNpos s ω
      simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.inv_apply]
      rw [← h10]
      simp only [mul_zero, Finset.sum_const_zero, zero_div, add_zero]
      field_simp
      ring
    · filter_upwards [hbank] with ω h4
      refine (integrable_zero _ _ _).congr ?_
      filter_upwards [h4] with s h5
      rw [← h5, mul_zero, Pi.zero_apply]
    · refine hcomp (hp.1.fun_mul D'.stockVol_predictable) (hp.1.fun_mul D.stockVol_predictable)
        (K := c⁻¹) ?_ h3
      filter_upwards [hbound, hvol ()] with ω h4 h5
      filter_upwards [h5, ae_restrict_mem measurableSet_Ioc] with s h6 hs
      rw [← h6, mul_zero, sub_zero, ← mul_div_assoc, norm_div, div_eq_inv_mul,
        Real.norm_of_nonneg (M.numeraire_pos s ω).le]
      gcongr
      exact (h4 s hs.2).1
  · rintro ⟨⟨hp, ⟨h1, h2, h3⟩, h⟩, h4⟩
    have h' := hport.mp h
    refine ⟨hp, ⟨?_, h4, ?_⟩, h'⟩
    · filter_upwards [h1, h4, D.bankRate_integrable, hpath h', hdrift] with ω h4 h5 h6 ⟨h7, h8⟩ h9
      have hinv := h7.inv₀ fun s _ ↦ hNpos s ω
      refine (((hbdd h7 h4).add (hbdd (h8.mul hinv) h6)).sub h5).congr ?_
      filter_upwards [h9] with s h10
      have := hNpos s ω
      simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.inv_apply]
      rw [← h10]
      simp only [mul_zero, Finset.sum_const_zero, zero_div, add_zero]
      field_simp
      ring
    · refine hcomp (hp.1.fun_mul D.stockVol_predictable) (hp.1.fun_mul D'.stockVol_predictable)
        (K := C) ?_ h3
      filter_upwards [hbound, hvol ()] with ω h4 h5
      filter_upwards [h5, ae_restrict_mem measurableSet_Ioc] with s h6 hs
      have hpos := M.numeraire_pos s ω
      have he : Δ s ω * D.stockVol s ω
          = M.numeraire s ω * (Δ s ω * D'.stockVol s ω) := by
        rw [← h6, mul_zero, sub_zero]
        field_simp
      rw [he, norm_mul, Real.norm_of_nonneg hpos.le]
      gcongr
      exact (h4 s hs.2).2

end OneStock

end MathFinLib.ContinuousMarket
