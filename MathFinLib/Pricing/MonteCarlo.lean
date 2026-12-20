/-
Copyright (c) 2026 Huishu Xue. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huishu Xue
-/
module

public import MathFinLib.Pricing.Market
public import MathFinLib.Probability.Laws.MonteCarlo

/-!
# Monte Carlo estimates the market pricing functional

A simulation payoff with the law of a claim's discounted present value estimates
`Market.price`. The strong law needs an integrable present value and pairwise independent
identically distributed draws; the central limit theorem needs a square-integrable present
value and mutually independent draws. The simulation space may differ from the market space.
The limit variance is that of the actual discounted claim under the pricing measure.

The terminal-payoff result `Market.IsPricingMeasure.monteCarlo_european` specializes both limits to
`exp(-r*T) * g(S_T)` under the money-market numeraire. Every measurable `g` defines a
`TerminalClaim.onAsset`, priced by the same functional as existing contracts. Square integrability
is imposed on the undiscounted terminal payoff, and the simulation draws have the terminal
asset's law under the pricing measure. No time-discretization or numerical integration error is
included. The CLT uses the true variance, not an estimated standard error.

## Main definitions

* `MathFinLib.MonteCarlo.sampleMean`: the existing sample-mean estimator, reused unchanged.

## Main results

* `MathFinLib.Market.sampleMean_tendsto_price`: almost-sure convergence to the pricing functional.
* `MathFinLib.Market.sampleMean_clt_price`: convergence in distribution of its scaled error.
* `MathFinLib.Market.IsPricingMeasure.monteCarlo_european`: both limits for an arbitrary
  measurable European payoff, under a pricing measure and the money-market numeraire.

## References

* [P. Glasserman, *Monte Carlo Methods in Financial Engineering*][Glasserman2003], §1.1; §1.1.2

## Tags

Monte Carlo, pricing measure, European payoff, strong law, central limit theorem,
MSC 65C05, MSC 60F15, MSC 60F05, JEL C63, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function
open scoped Topology NNReal
open MathFinLib.Contracts

namespace MathFinLib.Market

variable {ι Ω Ωs E C : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs] [MeasurableSpace E]
  {M : Market ι Ω} {Q : Measure Ω} {μ : Measure Ωs} {Z : ℕ → Ωs → E} {H : E → ℝ}
  [HasCashflows ι C] {c : C}

/-- Sampling a measurable payoff with the law of an integrable claim present value converges
almost surely to `Market.price`. This is a statement about the pricing functional under any
measure; its financial interpretation additionally requires a pricing measure. -/
theorem sampleMean_tendsto_price (hH : Measurable H)
    (hint : Integrable (fun ω ↦
      HasCashflows.pathPV (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω) c) Q)
    (hlaw : IdentDistrib (H ∘ Z 0)
      (fun ω ↦ HasCashflows.pathPV (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω) c) μ Q)
    (hid : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on Z)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ MonteCarlo.sampleMean H Z n ω) atTop
      (𝓝 (M.price Q c)) := by
  have hmean : (∫ ω, H (Z 0 ω) ∂μ) = M.price Q c := hlaw.integral_eq
  simpa only [hmean] using
    MonteCarlo.sampleMean_tendsto_ae hH (hlaw.symm.integrable_snd hint) hid hindep

/-- The scaled sampling error of a claim price converges to the centered Gaussian with the
claim's discounted-payoff variance. The samples are mutually independent, not merely pairwise
independent. Square integrability excludes the Bochner integral's nonintegrable junk value. -/
theorem sampleMean_clt_price [IsProbabilityMeasure μ] (hH : Measurable H)
    (hL2 : MemLp (fun ω ↦
      HasCashflows.pathPV (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω) c) 2 Q)
    (hlaw : IdentDistrib (H ∘ Z 0)
      (fun ω ↦ HasCashflows.pathPV (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω) c) μ Q)
    (hid : ∀ i, IdentDistrib (Z i) (Z 0) μ μ) (hindep : iIndepFun Z μ) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) * (MonteCarlo.sampleMean H Z n ω - M.price Q c))
      atTop (id : ℝ → ℝ) (fun _ ↦ μ)
      (gaussianReal 0 (Var[fun ω ↦
        HasCashflows.pathPV (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω) c; Q]).toNNReal) := by
  have hmean : (∫ ω, H (Z 0 ω) ∂μ) = M.price Q c := hlaw.integral_eq
  have hvar : Var[fun ω ↦ H (Z 0 ω); μ] =
      Var[fun ω ↦ HasCashflows.pathPV (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω) c; Q] :=
    hlaw.variance_eq
  simpa only [hmean, hvar] using
    MonteCarlo.sampleMean_clt hH (hlaw.symm.memLp_snd hL2) hid hindep

/-- For any measurable terminal payoff, Monte Carlo estimates its price under the pricing
measure, with a strong law and the discounted-payoff CLT. No syntactic representability
condition is required: `TerminalClaim.onAsset` admits every measurable `g`. -/
theorem IsPricingMeasure.monteCarlo_european {T : ℝ≥0} (hQ : M.IsPricingMeasure T Q)
    [IsProbabilityMeasure μ] {r : ℝ} (hN : M.IsMoneyMarket r) {i : ι} {g : ℝ → ℝ}
    (hg : Measurable g) (hL2 : MemLp (g ∘ M.asset i T) 2 Q) {Y : ℕ → Ωs → ℝ}
    (hlaw : ∀ j, IdentDistrib (Y j) (M.asset i T) μ Q) (hindep : iIndepFun Y μ) :
    (∀ᵐ ω ∂μ, Tendsto
      (fun n ↦ MonteCarlo.sampleMean (fun x ↦ Real.exp (-r * T) * g x) Y n ω)
      atTop (𝓝 (M.price Q (TerminalClaim.onAsset i T g hg)))) ∧
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) *
        (MonteCarlo.sampleMean (fun x ↦ Real.exp (-r * T) * g x) Y n ω -
          M.price Q (TerminalClaim.onAsset i T g hg)))
      atTop (id : ℝ → ℝ) (fun _ ↦ μ)
      (gaussianReal 0 (Var[fun ω ↦ Real.exp (-r * T) * g (M.asset i T ω); Q]).toNNReal) := by
  have := hQ.isProb
  have hpay (ω : Ω) : HasCashflows.pathPV (fun t ↦ M.deflator t ω)
      (scenarioAt M.asset ω) (TerminalClaim.onAsset i T g hg) =
      Real.exp (-r * T) * g (M.asset i T ω) := by
    simp only [TerminalClaim.pathPV_eq, TerminalClaim.onAsset,
      deflator_of_numeraire_exp hN, scenarioAt]
  have hdisc : MemLp (fun ω ↦ Real.exp (-r * T) * g (M.asset i T ω)) 2 Q :=
    hL2.const_mul _
  have hactual := hdisc.ae_eq (.of_forall fun ω ↦ (hpay ω).symm)
  have hsim := ((hlaw 0).comp (measurable_const.mul hg)).trans
    (IdentDistrib.of_ae_eq hdisc.aemeasurable (.of_forall fun ω ↦ (hpay ω).symm))
  have hid (j : ℕ) := (hlaw j).trans (hlaw 0).symm
  refine ⟨sampleMean_tendsto_price (H := fun x ↦ Real.exp (-r * T) * g x)
    (measurable_const.mul hg) (hactual.integrable (by norm_num)) hsim hid
      (fun _ _ hij ↦ hindep.indepFun hij), ?_⟩
  simpa only [hpay] using sampleMean_clt_price (H := fun x ↦ Real.exp (-r * T) * g x)
    (measurable_const.mul hg) hactual hsim hid hindep

end MathFinLib.Market
