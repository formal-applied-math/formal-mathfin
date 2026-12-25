/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla, Raphael Coelho
-/
module

public import MathFinLib

/-!
# A call hedge measured in shares, and gains that are integrable only together

The driver is the canonical continuous Brownian motion on path space, the bank rate is 5%.

The first example is the hedge of a one-year call struck at 100 on a stock that starts at 100 with
volatility 20%. The holdings are self-financing in currency up to and including the expiry. With the
stock as numéraire the same holdings are self-financing, and the value of the hedge in shares moves
only through the price of the bank account in shares: `callHedge_inShares` computes
`d(V/S) = ψ (N/S) (0.04 dt - 0.2 dB)`. The stock is not bounded above or away from zero, and no
integrability is checked in the new unit.

The second example shows why the self-financing condition looks at the gain of the whole portfolio.
Stock and bank account are the same asset `e^{0.05 t}`, and a trader holds `1/t` shares against
`1/t` units of debt. The wealth is zero at all times. The interest on the debt alone,
`0.05 e^{0.05 t} / t`, is not integrable at time zero, but the gain on the shares cancels it, and
the holdings are self-financing in currency as in any other unit.

## Main results

* `callHedge_inCurrency`: the hedge, through expiry, is self-financing in currency.
* `callHedge_inShares`: the financing of the call hedge with the stock as numéraire.
* `offsetting_isSelfFinancing`, `not_integrable_interest`: holdings that are self-financing although
  the interest on the debt is not integrable.

## References

* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], §4.5
  and §9.2

## Tags

numéraire, self-financing strategy, delta hedging, integrability, MSC 91G20, MSC 60H05, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open MathFinLib MathFinLib.Contracts.BlackScholes MathFinLib.ContinuousMarket
open MathFinLib.ItoIntegralL2 (natFiltration)
open MathFinLib.FilteredIto.CommonNoise (IsBrownianFamily isBrownianFamily_natFiltration)
open MathFinLib.FilteredIto.CommonPredictable (timeMeasureT)
open scoped NNReal

namespace MathFinLib.Examples.NumeraireChange

/-- The Brownian motion that drives the prices, with the null events added to its information. -/
theorem driver : IsBrownianFamily (fun _ : Unit ↦ brownian)
    (ItoLocalMartingale.nullAugmentation (natFiltration measurable_brownian) gaussianLimit)
    gaussianLimit :=
  (isBrownianFamily_natFiltration isBrownianReal_brownian.toIsPreBrownianReal
    measurable_brownian).nullAugmentation

/-! ### The hedge of a call with the stock as numéraire -/

/-- The market of the call: a stock at 100 with volatility 20% under the pricing law, and a bank
account at 5%. -/
noncomputable def callMarket : Market Unit (ℝ≥0 → ℝ) :=
  market gaussianLimit measurable_brownian 100 0.05 0.05 0.2

/-- The price of the stock. -/
noncomputable def stock : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := pathAssets 100 0.05 0.2 brownian ()

/-- The shares of the hedge. -/
noncomputable def callShares : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := hedgeDelta 100 0.05 0.2 (1 : ℝ≥0) stock

/-- The bank units of the hedge. -/
noncomputable def callUnits : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := hedgeBankUnits 100 0.05 0.2 (1 : ℝ≥0) stock

/-- The hedge is self-financing in currency, up to and including the expiry. -/
theorem callHedge_inCurrency :
    IsSelfFinancing callMarket driver 1 (fun _ ↦ callShares) callUnits :=
  europeanCall_isSelfFinancing (driver.filtered ()) continuous_brownian
    le_sup_right one_pos (by norm_num) (by norm_num) (by norm_num) 0.05 0.05

/-- **The call hedge with the stock as numéraire.** In shares, the value of the hedge is an Itô
process whose gain comes from the bank account only, with drift `0.04 ψ N/S` and noise
`-0.2 ψ N/S`. -/
theorem callHedge_inShares :
    HasItoDifferential driver 1
      (fun t ω ↦ bsCallPrice 100 0.05 0.2 (stock t ω) ((1 : ℝ≥0) - t) / stock t ω)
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
  have hN := HasItoDifferential.exp_mul driver hBc 1 0.05
  have hS : HasItoDifferential driver 1 stock (fun t ω ↦ 0.05 * stock t ω)
      fun _ t ω ↦ 0.2 * stock t ω :=
    hasItoDifferential_pathAssets (driver.filtered ()) continuous_brownian 1 100 0.05 0.2
  -- in shares, the bank account has a differential and the stock is constant
  have hbank : HasItoDifferential driver 1 (fun t ω ↦ callMarket.numeraire t ω / stock t ω)
      (fun t ω ↦ 0.04 * (Real.exp (0.05 * t) / stock t ω))
      fun _ t ω ↦ -0.2 * (Real.exp (0.05 * t) / stock t ω) := by
    refine (hN.div hBc h0 hS hpos').congr (ae_of_all _ fun _ _ _ ↦ rfl)
      (ae_of_all _ fun ω ↦ ae_of_all _ fun t ↦ ?_)
      fun _ ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun t ↦ ?_
    · simp only [Fintype.sum_unique]
      linear_combination (Real.exp (0.05 * t) / stock t ω * (0.04 * (stock t ω / stock t ω) - 0.01))
        * div_self (hpos t ω)
    · linear_combination (-0.2 * (Real.exp (0.05 * t) / stock t ω)) * div_self (hpos t ω)
  have hstock : HasItoDifferential driver 1 (fun t ω ↦ callMarket.asset () t ω / stock t ω)
      (fun _ _ ↦ 0) fun _ _ _ ↦ 0 :=
    (HasItoDifferential.const driver hBc 1 1).congr
      (ae_of_all _ fun ω t _ ↦ (div_self (hpos t ω)).symm)
      (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl)
      fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl
  -- the change of numéraire
  have hshares := (isSelfFinancingPortfolio_div_iff hBc h0 hS hpos').mpr
    callHedge_inCurrency.toIsSelfFinancingPortfolio
  have hprice (k : Option Unit) : HasItoDifferential driver 1
      (fun t ω ↦ (k.elim callMarket.numeraire callMarket.asset : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ) t ω
        / stock t ω)
      (k.elim (fun t ω ↦ 0.04 * (Real.exp (0.05 * t) / stock t ω)) fun _ _ _ ↦ 0)
      (k.elim (fun _ t ω ↦ -0.2 * (Real.exp (0.05 * t) / stock t ω)) fun _ _ _ _ ↦ 0) := by
    cases k with
    | none => exact hbank
    | some _ => exact hstock
  refine ((isSelfFinancingPortfolio_iff hBc hprice).mp hshares).2.congr
    (ae_of_all _ fun ω t _ ↦ ?_) (ae_of_all _ fun ω ↦ ae_of_all _ fun t ↦ ?_)
    fun j ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun t ↦ ?_
  · have h := portfolioValue_hedge (μ := gaussianLimit) measurable_brownian 100 100 0.05 0.05 0.2 1
      t ω
    change portfolioValue callMarket (fun _ ↦ callShares) callUnits t ω
      = bsCallPrice 100 0.05 0.2 (stock t ω) ((1 : ℝ≥0) - t) at h
    rw [← h, portfolioValue, Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some, Finset.univ_unique, Finset.sum_singleton]
    rw [add_div, mul_div_assoc, mul_div_assoc]
  · simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, mul_zero,
      Finset.sum_const_zero, add_zero]
    exact mul_left_comm _ _ _
  · simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, mul_zero,
      Finset.sum_const_zero, add_zero]
    exact mul_left_comm _ _ _

/-! ### Gains that are integrable only together -/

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

/-- **The holdings are self-financing** in the market without noise, in which stock and bank account
both cost `e^{rt}`: the gain of the whole portfolio is zero. -/
theorem offsetting_isSelfFinancing (r : ℝ) :
    IsSelfFinancing (market gaussianLimit measurable_brownian 1 r r 0) driver 1 (fun _ ↦ shares)
      debt := by
  have hBc := fun _ : Unit ↦ continuous_brownian
  have hasset (t : ℝ≥0) (ω : ℝ≥0 → ℝ) : pathAssets 1 r 0 brownian () t ω = Real.exp (r * t) := by
    simp [pathAssets]
  refine
    { toIsSelfFinancingPortfolio := ?_
      ac := Measure.AbsolutelyContinuous.rfl
      ac' := Measure.AbsolutelyContinuous.rfl
      le_filtration := fun _ ↦ le_sup_left }
  refine (isSelfFinancingPortfolio_pair_iff hBc (HasItoDifferential.exp_mul driver hBc 1 r)
    (hasItoDifferential_pathAssets (driver.filtered ()) continuous_brownian 1 1 r 0)).mpr
      ⟨⟨(predictable_shares _).neg, predictable_shares _⟩,
        (HasItoDifferential.const _ hBc 1 0).congr (ae_of_all _ fun ω t _ ↦ ?_)
          (ae_of_all _ fun ω ↦ ae_of_all _ fun t ↦ ?_)
          fun j ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun t ↦ ?_⟩
  · change 0 = -(t : ℝ)⁻¹ * Real.exp (r * t) + (t : ℝ)⁻¹ * pathAssets 1 r 0 brownian () t ω
    rw [hasset]
    ring
  · change 0 = -(t : ℝ)⁻¹ * (r * Real.exp (r * t))
      + (t : ℝ)⁻¹ * (r * pathAssets 1 r 0 brownian () t ω)
    rw [hasset]
    ring
  · change 0 = -(t : ℝ)⁻¹ * 0 + (t : ℝ)⁻¹ * (0 * pathAssets 1 r 0 brownian () t ω)
    ring

/-- **The interest on the debt alone is not integrable** at time zero, in any scenario. -/
theorem not_integrable_interest (ω : ℝ≥0 → ℝ) :
    ¬ Integrable (fun s : ℝ≥0 ↦ debt s ω * (0.05 * Real.exp (0.05 * s))) (timeMeasureT 1) := by
  intro hω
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

end MathFinLib.Examples.NumeraireChange
