/-
Copyright (c) 2026 Huishu Xue. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huishu Xue, Yang Ye
-/
module

public import MathFinLib.Pricing.MonteCarlo
public import MathFinLib.Models.BlackScholes.Market
public import MathFinLib.Models.BlackScholes.MonteCarloPricer

/-!
# Monte Carlo pricing in the physical Black-Scholes market

Standard-normal simulation draws produce the terminal asset law of the physical Black-Scholes
market under its Girsanov pricing measure. This follows from the Brownian law of the corrected
process and the almost-sure identity of the physical and risk-neutral terminal assets. The
simulation-to-market connection is a law identity, not an assumed option-pricing formula.

Every measurable European payoff square-integrable under that simulated terminal law satisfies the
market-centered strong law and CLT. The estimator uses exact terminal simulation; there is no
Euler discretization error. The maturity is positive and no later than the Girsanov horizon.

## Main definitions

* `TerminalClaim.onAsset`: the existing measurable terminal claim, specialized to the stock.

## Main results

* `identDistrib_bsTerminal_asset`: normal simulation matches the pricing-measure terminal law.
* `monteCarlo_call_price`, `monteCarlo_put_price`: the existing call and put estimators converge
  to their market prices, with square integrability derived.
* `monteCarlo_european_price`: consistency and the CLT for an arbitrary measurable terminal
  payoff in the physical Black-Scholes market.

## References

* [P. Glasserman, *Monte Carlo Methods in Financial Engineering*][Glasserman2003], §1.1; §1.1.2
* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], ch. 5

## Tags

Monte Carlo, Black-Scholes, Girsanov, terminal payoff, MSC 91G20, MSC 65C05, JEL G13, JEL C63
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function
open scoped NNReal Topology

namespace MathFinLib.Contracts.BlackScholes

variable {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {W : ℝ≥0 → Ω → ℝ}
  (hW : IsPreBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t))
  {S₀ m r σ : ℝ} {T H : ℝ≥0}

/-- The exact normal simulation of the terminal stock has the law of the physical market's
terminal asset under its Girsanov pricing measure. -/
theorem identDistrib_bsTerminal_asset {ν : Measure Ωs} {Z : Ωs → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) ν) (hσ : σ ≠ 0) (hT : 0 < (T : ℝ)) (hTH : T ≤ H) :
    IdentDistrib (fun ω ↦ bsTerminal S₀ r σ T (Z ω))
      ((market μ hWmeas S₀ m r σ).asset () T)
      ν (constGirsanovMeasure hW hWmeas ((m - r) / σ) H) := by
  have hstd := scaled_isPreBrownian_eval_law _
    (isPreBrownianReal_constBtheta hW hWmeas ((m - r) / σ) H) hT
  simp only [Real.toNNReal_coe] at hstd
  have hsim := (hZ.identDistrib hstd).comp
    (show Measurable (bsTerminal S₀ r σ T) by unfold bsTerminal; fun_prop)
  refine hsim.trans (IdentDistrib.of_ae_eq hsim.aemeasurable_snd ?_)
  filter_upwards [pathAssets_physical_ae_eq hW hWmeas (S_0 := S₀) (m := m) (r := r)
    hσ H hTH] with ω hω
  exact (hω.trans (pathAssets_eq_bsTerminal _ hT S₀ r σ ω)).symm

/-- An arbitrary measurable payoff of the stock, square-integrable under the law of `bsTerminal`
applied to a standard normal, is estimated consistently and with the discounted-payoff CLT
by exact normal simulation.
The limit is the price in the physical market under its derived Girsanov pricing measure. -/
theorem monteCarlo_european_price {ν : Measure Ωs} [IsProbabilityMeasure ν]
    {Z : ℕ → Ωs → ℝ} (hZ : ∀ j, HasLaw (Z j) (gaussianReal 0 1) ν)
    (hindep : iIndepFun Z ν) (hσ : σ ≠ 0) (hT : 0 < (T : ℝ)) (hTH : T ≤ H)
    {g : ℝ → ℝ} (hg : Measurable g)
    (hL2 : MemLp (g ∘ bsTerminal S₀ r σ T) 2 (gaussianReal 0 1)) :
    (∀ᵐ ω ∂ν, Tendsto
      (fun n ↦ MonteCarlo.sampleMean (fun z ↦ Real.exp (-r * T) * g (bsTerminal S₀ r σ T z))
        Z n ω) atTop
      (𝓝 ((market μ hWmeas S₀ m r σ).price
        (constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
        (TerminalClaim.onAsset () T g hg)))) ∧
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) *
        (MonteCarlo.sampleMean (fun z ↦ Real.exp (-r * T) * g (bsTerminal S₀ r σ T z)) Z n ω -
          (market μ hWmeas S₀ m r σ).price
            (constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
            (TerminalClaim.onAsset () T g hg)))
      atTop (id : ℝ → ℝ) (fun _ ↦ ν)
      (gaussianReal 0 (Var[fun ω ↦ Real.exp (-r * T) *
        g ((market μ hWmeas S₀ m r σ).asset () T ω);
        constGirsanovMeasure hW hWmeas ((m - r) / σ) H]).toNNReal) := by
  have hterminal (j : ℕ) := identDistrib_bsTerminal_asset hW hWmeas
    (S₀ := S₀) (m := m) (r := r) (hZ j) hσ hT hTH
  have hmodel := identDistrib_bsTerminal_asset hW hWmeas (S₀ := S₀) (m := m) (r := r)
    (show HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) from
      ⟨measurable_id.aemeasurable, Measure.map_id⟩) hσ hT hTH
  have hstock : MemLp (g ∘ (market μ hWmeas S₀ m r σ).asset () T) 2
      (constGirsanovMeasure hW hWmeas ((m - r) / σ) H) :=
    (hmodel.comp hg).memLp_snd hL2
  exact (isPricingMeasure_constGirsanovMeasure hW hWmeas hσ hTH).monteCarlo_european
    (isMoneyMarket μ hWmeas S₀ m r σ) hg hstock hterminal
      (hindep.comp (fun _ ↦ bsTerminal S₀ r σ T) fun _ ↦ by unfold bsTerminal; fun_prop)

/-- The existing European call contract is an instance of general Monte Carlo pricing.
The payoff's square integrability is derived, and the center is its physical-market price. -/
theorem monteCarlo_call_price {ν : Measure Ωs} [IsProbabilityMeasure ν]
    {Z : ℕ → Ωs → ℝ} (hZ : ∀ j, HasLaw (Z j) (gaussianReal 0 1) ν)
    (hindep : iIndepFun Z ν) {K : ℝ} (hS₀ : 0 < S₀) (hK : 0 < K)
    (hσ : 0 < σ) (hT : 0 < (T : ℝ)) (hTH : T ≤ H) :
    (∀ᵐ ω ∂ν, Tendsto (fun n ↦ MonteCarlo.mcCallMean S₀ K r σ T Z n ω) atTop
      (𝓝 ((market μ hWmeas S₀ m r σ).price
        (constGirsanovMeasure hW hWmeas ((m - r) / σ) H) (europeanCall K T)))) ∧
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) * (MonteCarlo.mcCallMean S₀ K r σ T Z n ω -
        (market μ hWmeas S₀ m r σ).price
          (constGirsanovMeasure hW hWmeas ((m - r) / σ) H) (europeanCall K T)))
      atTop (id : ℝ → ℝ) (fun _ ↦ ν)
      (gaussianReal 0 (Var[fun ω ↦ Real.exp (-r * T) *
        max (((market μ hWmeas S₀ m r σ).asset () T ω) - K) 0;
        constGirsanovMeasure hW hWmeas ((m - r) / σ) H]).toNNReal) := by
  have hg : Measurable (fun x : ℝ ↦ max (x - K) 0) := by fun_prop
  have hbs : BSCallHyp (gaussianReal 0 1) S₀ K r σ T id :=
    ⟨⟨hS₀, hσ, hT, ⟨measurable_id.aemeasurable, Measure.map_id⟩⟩, hK⟩
  have hL2 : MemLp ((fun x : ℝ ↦ max (x - K) 0) ∘ bsTerminal S₀ r σ T) 2
      (gaussianReal 0 1) := by
    simpa only [MonteCarlo.mcCallPayoff, Function.comp_def, id_eq, ← mul_assoc,
      ← Real.exp_add, neg_mul,
      add_neg_cancel, Real.exp_zero, one_mul] using
      (MonteCarlo.memLp2_mcCallPayoff hbs).const_mul (Real.exp (r * T))
  have hprice : (market μ hWmeas S₀ m r σ).price
      (constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
      (TerminalClaim.onAsset () T (fun x : ℝ ↦ max (x - K) 0) hg) =
      (market μ hWmeas S₀ m r σ).price
        (constGirsanovMeasure hW hWmeas ((m - r) / σ) H) (europeanCall K T) := by
    rw [Market.price_terminalClaim, Market.price_contract, europeanCall, Contract.value_pay]
    rfl
  have h := monteCarlo_european_price hW hWmeas (m := m) hZ hindep hσ.ne' hT hTH hg hL2
  rw [hprice] at h
  simpa only [MonteCarlo.mcCallMean, MonteCarlo.sampleMean, MonteCarlo.mcCallPayoff] using h

/-- The existing European put contract is an instance of general Monte Carlo pricing.
The payoff's square integrability is derived, and the center is its physical-market price. -/
theorem monteCarlo_put_price {ν : Measure Ωs} [IsProbabilityMeasure ν]
    {Z : ℕ → Ωs → ℝ} (hZ : ∀ j, HasLaw (Z j) (gaussianReal 0 1) ν)
    (hindep : iIndepFun Z ν) {K : ℝ} (hS₀ : 0 < S₀) (hK : 0 < K)
    (hσ : 0 < σ) (hT : 0 < (T : ℝ)) (hTH : T ≤ H) :
    (∀ᵐ ω ∂ν, Tendsto (fun n ↦ MonteCarlo.estimator S₀ K r σ T Z n ω) atTop
      (𝓝 ((market μ hWmeas S₀ m r σ).price
        (constGirsanovMeasure hW hWmeas ((m - r) / σ) H) (europeanPut K T)))) ∧
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) * (MonteCarlo.estimator S₀ K r σ T Z n ω -
        (market μ hWmeas S₀ m r σ).price
          (constGirsanovMeasure hW hWmeas ((m - r) / σ) H) (europeanPut K T)))
      atTop (id : ℝ → ℝ) (fun _ ↦ ν)
      (gaussianReal 0 (Var[fun ω ↦ Real.exp (-r * T) *
        max (K - ((market μ hWmeas S₀ m r σ).asset () T ω)) 0;
        constGirsanovMeasure hW hWmeas ((m - r) / σ) H]).toNNReal) := by
  have hg : Measurable (fun x : ℝ ↦ max (K - x) 0) := by fun_prop
  have hbs : BSCallHyp (gaussianReal 0 1) S₀ K r σ T id :=
    ⟨⟨hS₀, hσ, hT, ⟨measurable_id.aemeasurable, Measure.map_id⟩⟩, hK⟩
  have hL2 : MemLp ((fun x : ℝ ↦ max (K - x) 0) ∘ bsTerminal S₀ r σ T) 2
      (gaussianReal 0 1) := by
    simpa only [MonteCarlo.payoff, Function.comp_def, id_eq, ← mul_assoc,
      ← Real.exp_add, neg_mul,
      add_neg_cancel, Real.exp_zero, one_mul] using
      (MonteCarlo.memLp2_payoff hbs).const_mul (Real.exp (r * T))
  have hprice : (market μ hWmeas S₀ m r σ).price
      (constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
      (TerminalClaim.onAsset () T (fun x : ℝ ↦ max (K - x) 0) hg) =
      (market μ hWmeas S₀ m r σ).price
        (constGirsanovMeasure hW hWmeas ((m - r) / σ) H) (europeanPut K T) := by
    rw [Market.price_terminalClaim, Market.price_contract, europeanPut, Contract.value_pay]
    rfl
  have h := monteCarlo_european_price hW hWmeas (m := m) hZ hindep hσ.ne' hT hTH hg hL2
  rw [hprice] at h
  simpa only [MonteCarlo.estimator, MonteCarlo.sampleMean, MonteCarlo.payoff] using h

end MathFinLib.Contracts.BlackScholes
