/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# A call hedge measured in shares, and holdings that lose their financing

The driver is the canonical continuous Brownian motion on path space, the bank rate is 5%.

The first example is the hedge of a one-year call struck at 100 on a stock that starts at 100 with
volatility 20%. The holdings, with the settlement at expiry included, are self-financing in
currency. With the stock as numéraire the same holdings are self-financing, and the value of the
hedge in shares moves only through the price of the bank account in shares: `callHedge_inShares`
computes `d(V/S) = ψ (N/S) (0.04 dt - 0.2 dB)`. The stock is not bounded above or away from zero,
and no integrability is checked in the new unit.

The second example shows why the change of numéraire for `IsSelfFinancing` has a condition on the
bank holdings when the stock has no noise. Stock and bank account are the same asset `e^{0.05 t}`,
and a trader holds `1/t` shares against `1/t` units of debt. The wealth is zero at all times. In
units of the bank account nothing moves and the holdings are self-financing. In currency the
interest on the debt, `0.05 e^{0.05 t} / t`, is not integrable at time zero, so `IsSelfFinancing`
does not hold, although the interest on the shares cancels it. `IsSelfFinancingPortfolio`, which
looks at the gain of the whole portfolio, holds in both units.

## Main results

* `callHedge_inCurrency`: the hedge, through expiry, is self-financing in currency.
* `callHedge_inShares`: the financing of the call hedge with the stock as numéraire.
* `selfFinancing_inBankUnits`, `not_selfFinancing_inCurrency`, `not_iff_discounted`: invariance
  fails for `IsSelfFinancing` without the condition on the bank holdings.
* `portfolio_selfFinancing`: the same holdings for `IsSelfFinancingPortfolio`.

## References

* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], §4.5
  and §9.2

## Tags

numéraire, self-financing strategy, delta hedging, integrability, MSC 91G20, MSC 60H05, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open MathFinLib MathFinLib.Contracts.BlackScholes MathFinLib.ContinuousMarket
open MathFinLib.ItoIntegralL2 (natFiltration timeMeasure)
open MathFinLib.FilteredIto.CommonPredictable (timeMeasureT)
open scoped NNReal

namespace MathFinLib.Examples.NumeraireChange

local notation "hBrownian" => isBrownianReal_brownian.toIsPreBrownianReal

local instance (S₀ m r σ : ℝ) :
    IsProbabilityMeasure (market gaussianLimit measurable_brownian S₀ m r σ).P :=
  inferInstanceAs (IsProbabilityMeasure gaussianLimit)

/-! ### The hedge of a call with the stock as numéraire -/

/-- The market of the call: a stock at 100 with volatility 20% under the pricing law, and a bank
account at 5%. -/
noncomputable def callMarket :
    ItoMarket (market gaussianLimit measurable_brownian 100 0.05 0.05 0.2) brownian 1 :=
  itoMarket hBrownian measurable_brownian continuous_brownian 1 100 0.05 0.05 0.2

/-- The shares of the hedge. -/
noncomputable def callShares : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := settledCallShares 100 0.05 0.2 100 1 brownian

/-- The bank units of the hedge. -/
noncomputable def callUnits : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ :=
  settledCallBankUnits 100 0.05 0.2 100 1 brownian

/-- The price of the stock. -/
noncomputable def stock : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := pathAssets 100 0.05 0.2 brownian ()

/-- The hedge, with its settlement at expiry, is self-financing in currency. -/
theorem callHedge_inCurrency : IsSelfFinancing callMarket callShares callUnits :=
  settledCall_isSelfFinancing (T := 1) (S₀ := 100) (K := 100) (r := 0.05) (σ := 0.2) hBrownian
    measurable_brownian continuous_brownian (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **The call hedge with the stock as numéraire.** In shares, the value of the hedge is an Itô
process whose gain comes from the bank account only, with drift `0.04 ψ N/S` and noise
`-0.2 ψ N/S`. -/
theorem callHedge_inShares :
    HasItoDifferential callMarket.family 1
      (fun t ω ↦ settledCallValue 100 0.05 0.2 100 1 brownian t ω / stock t ω)
      (fun t ω ↦ 0.04 * (callUnits t ω * (Real.exp (0.05 * t) / stock t ω)))
      fun _ t ω ↦ -0.2 * (callUnits t ω * (Real.exp (0.05 * t) / stock t ω)) := by
  have hBc := fun _ : Unit ↦ continuous_brownian
  have h0 : ItoLocalMartingale.nullsAlg inferInstance gaussianLimit ≤
      ItoLocalMartingale.nullAugmentation (natFiltration measurable_brownian) gaussianLimit 0 :=
    le_sup_right
  have hpos (t : ℝ≥0) (ω : ℝ≥0 → ℝ) : stock t ω ≠ 0 := by
    unfold stock pathAssets
    positivity
  have hpos' : ∀ᵐ ω ∂gaussianLimit, ∀ t ≤ (1 : ℝ≥0), stock t ω ≠ 0 :=
    ae_of_all _ fun ω t _ ↦ hpos t ω
  -- the change of numéraire
  have hshares := (isSelfFinancingPortfolio_div_iff hBc h0 callMarket.hasItoDifferential_asset
    hpos').mpr ((isSelfFinancing_iff_portfolio callMarket).mp callHedge_inCurrency).2.2
  -- the coefficients of the two prices in shares
  have hprice (k : Option Unit) := HasItoDifferential.div hBc h0
    (show HasItoDifferential callMarket.family 1
      (k.elim (market gaussianLimit measurable_brownian 100 0.05 0.05 0.2).numeraire
        (market gaussianLimit measurable_brownian 100 0.05 0.05 0.2).asset)
      (k.elim callMarket.bankRate fun _ ↦ callMarket.stockDrift)
      (k.elim (fun _ _ _ ↦ 0) fun _ _ ↦ callMarket.stockVol) from by
        cases k with
        | none => exact callMarket.hasItoDifferential_numeraire
        | some i => exact callMarket.hasItoDifferential_asset)
    callMarket.hasItoDifferential_asset hpos'
  refine ((isSelfFinancingPortfolio_iff hBc hprice).mp hshares).2.congr
    (ae_of_all _ fun ω t _ ↦ ?_) (ae_of_all _ fun ω ↦ ae_of_all _ fun t ↦ ?_)
    fun j ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun t ↦ ?_
  · rw [← portfolioValue_settledCall (Q := gaussianLimit) measurable_brownian, portfolioValue,
      Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some, Finset.univ_unique, Finset.sum_singleton]
    rw [add_div, mul_div_assoc, mul_div_assoc, add_comm]
    rfl
  · have h1 : callMarket.stockDrift t ω = 0.05 * stock t ω := rfl
    have h2 : callMarket.stockVol t ω = 0.2 * stock t ω := rfl
    have h3 : callMarket.bankRate t ω = 0.05 * Real.exp (0.05 * t) := rfl
    have h4 : (market gaussianLimit measurable_brownian 100 0.05 0.05 0.2).asset () t ω
      = stock t ω := rfl
    have h5 : (market gaussianLimit measurable_brownian 100 0.05 0.05 0.2).numeraire t ω
      = Real.exp (0.05 * t) := rfl
    have h6 := hpos t ω
    simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton, h1, h2, h3, h4, h5]
    field_simp
    ring
  · have h2 : callMarket.stockVol t ω = 0.2 * stock t ω := rfl
    have h4 : (market gaussianLimit measurable_brownian 100 0.05 0.05 0.2).asset () t ω
      = stock t ω := rfl
    have h5 : (market gaussianLimit measurable_brownian 100 0.05 0.05 0.2).numeraire t ω
      = Real.exp (0.05 * t) := rfl
    have h6 := hpos t ω
    simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton, h2, h4, h5]
    field_simp
    ring

/-! ### Holdings that are self-financing only in bank units -/

/-- The market without noise: stock and bank account both cost `e^{rt}`. -/
noncomputable def quietMarket (r : ℝ) :
    ItoMarket (market gaussianLimit measurable_brownian 1 r r 0) brownian 1 :=
  itoMarket hBrownian measurable_brownian continuous_brownian 1 1 r r 0

/-- `1/t` shares, and none at time zero. -/
noncomputable def shares (t : ℝ≥0) (_ : ℝ≥0 → ℝ) : ℝ := (t : ℝ)⁻¹

/-- `1/t` units of debt. -/
noncomputable def debt (t : ℝ≥0) (_ : ℝ≥0 → ℝ) : ℝ := -(t : ℝ)⁻¹

private theorem predictable_shares
    (𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℝ≥0 → ℝ))) :
    IsStronglyPredictable 𝓕 shares := by
  let : MeasurableSpace (ℝ≥0 × (ℝ≥0 → ℝ)) := 𝓕.predictable
  exact (measurable_coe_nnreal_real.comp
    (WienerIntegralIto.measurable_fst_predictable 𝓕)).inv.stronglyMeasurable

/-- The gain of the whole portfolio is zero, so the holdings are self-financing for every rate,
in the sense that asks for the gain of the portfolio only. -/
theorem portfolio_selfFinancing (r : ℝ) :
    IsSelfFinancingPortfolio (quietMarket r).family 1
      (fun k : Option Unit ↦ k.elim (market gaussianLimit measurable_brownian 1 r r 0).numeraire
        (market gaussianLimit measurable_brownian 1 r r 0).asset)
      (fun k ↦ k.elim debt fun _ ↦ shares) := by
  have hBc := fun _ : Unit ↦ continuous_brownian
  have hprice (k : Option Unit) : HasItoDifferential (quietMarket r).family 1
      (k.elim (market gaussianLimit measurable_brownian 1 r r 0).numeraire
        (market gaussianLimit measurable_brownian 1 r r 0).asset)
      (k.elim (quietMarket r).bankRate fun _ ↦ (quietMarket r).stockDrift)
      (k.elim (fun _ _ _ ↦ 0) fun _ _ ↦ (quietMarket r).stockVol) := by
    cases k with
    | none => exact (quietMarket r).hasItoDifferential_numeraire
    | some i => exact (quietMarket r).hasItoDifferential_asset
  have hasset (t : ℝ≥0) (ω : ℝ≥0 → ℝ) : pathAssets 1 r 0 brownian () t ω = Real.exp (r * t) := by
    simp [pathAssets]
  refine (isSelfFinancingPortfolio_iff hBc hprice).mpr ⟨fun k ↦ ?_,
    (HasItoDifferential.const _ hBc 1 0).congr (ae_of_all _ fun ω t _ ↦ ?_)
      (ae_of_all _ fun ω ↦ ae_of_all _ fun t ↦ ?_)
      fun j ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun t ↦ ?_⟩
  · cases k with
    | none => exact (predictable_shares _).neg
    | some i => exact predictable_shares _
  · simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, Finset.univ_unique,
      Finset.sum_singleton]
    change 0 = -(t : ℝ)⁻¹ * Real.exp (r * t) + (t : ℝ)⁻¹ * pathAssets 1 r 0 brownian () t ω
    rw [hasset]
    ring
  · simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, Finset.univ_unique,
      Finset.sum_singleton]
    change 0 = -(t : ℝ)⁻¹ * (r * Real.exp (r * t))
      + (t : ℝ)⁻¹ * (r * pathAssets 1 r 0 brownian () t ω)
    rw [hasset]
    ring
  · simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, Finset.univ_unique,
      Finset.sum_singleton]
    change 0 = -(t : ℝ)⁻¹ * 0 + (t : ℝ)⁻¹ * (0 * pathAssets 1 r 0 brownian () t ω)
    ring

/-- In units of the bank account the holdings are self-financing. -/
theorem selfFinancing_inBankUnits : IsSelfFinancing (quietMarket 0) shares debt := by
  have h1 (t : ℝ≥0) (ω : ℝ≥0 → ℝ) : shares t ω * (quietMarket 0).stockDrift t ω = 0 := by
    change _ * (0 * _) = _
    ring
  have h2 (t : ℝ≥0) (ω : ℝ≥0 → ℝ) : debt t ω * (quietMarket 0).bankRate t ω = 0 := by
    change _ * (0 * _) = _
    ring
  have h3 (t : ℝ≥0) (ω : ℝ≥0 → ℝ) : shares t ω * (quietMarket 0).stockVol t ω = 0 := by
    change _ * (0 * _) = _
    ring
  refine (isSelfFinancing_iff_portfolio _).mpr ⟨⟨predictable_shares _, (predictable_shares _).neg⟩,
    ⟨ae_of_all _ fun ω ↦ ?_, ae_of_all _ fun ω ↦ ?_, ?_⟩, portfolio_selfFinancing 0⟩
  · simp only [h1, integrableOn_zero]
  · simp only [h2, integrableOn_zero]
  · simp only [h3]
    exact memLp_const (0 : ℝ)

/-- In currency they are not: the interest on the debt is not integrable at time zero. -/
theorem not_selfFinancing_inCurrency : ¬ IsSelfFinancing (quietMarket 0.05) shares debt := by
  intro h
  obtain ⟨ω, hω⟩ := h.bankRate_integrable.exists
  change Integrable (fun s : ℝ≥0 ↦ -(s : ℝ)⁻¹ * (0.05 * Real.exp (0.05 * s)))
    (timeMeasureT 1) at hω
  -- divide by the continuous interest rate of the account
  have hc : Continuous fun s : ℝ≥0 ↦ -(0.05 * Real.exp (0.05 * s))⁻¹ :=
    ((by fun_prop : Continuous fun s : ℝ≥0 ↦ 0.05 * Real.exp (0.05 * s)).inv₀
      fun s ↦ by positivity).neg
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ≥0) 1)
    hc.continuousOn
  have hinv : Integrable ((fun x : ℝ ↦ x⁻¹) ∘ ((↑) : ℝ≥0 → ℝ)) (timeMeasureT 1) := by
    refine (hω.bdd_mul hc.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
        hC s (Ioc_subset_Icc_self hs))).congr (ae_of_all _ fun s ↦ ?_)
    have := Real.exp_pos (0.05 * s)
    simp only [Function.comp_apply]
    field_simp
  rw [(WienerIntegralIto.measurePreserving_coe_timeMeasureHorizon 1).integrable_comp_emb
    ItoIntegralL2.measurableEmbedding_nnrealCoe] at hinv
  have h1 : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (by simpa [IntegrableOn] using hinv)
  simpa using intervalIntegrable_inv_iff.mp h1

/-- **Without noise the change of numéraire can fail for `IsSelfFinancing`.** The two sides are
those of `isSelfFinancing_itoMarket_iff_discounted_of_ne_zero`, with `σ = 0`: the market in
currency, and the same market in units of its bank account, where the drift of the stock is
`0.05 - 0.05`. -/
theorem not_iff_discounted : ¬ (IsSelfFinancing
      (itoMarket hBrownian measurable_brownian continuous_brownian 1 1 0.05 0.05 0) shares debt ↔
    IsSelfFinancing (itoMarket hBrownian measurable_brownian continuous_brownian 1 1 (0.05 - 0.05)
      0 0) shares debt) := by
  have h : ∀ m : ℝ, m = 0 → IsSelfFinancing
      (itoMarket hBrownian measurable_brownian continuous_brownian 1 1 m 0 0) shares debt := by
    rintro _ rfl
    exact selfFinancing_inBankUnits
  exact fun h' ↦ not_selfFinancing_inCurrency (h'.mpr (h _ (sub_self _)))

end MathFinLib.Examples.NumeraireChange
