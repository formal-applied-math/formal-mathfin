/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.DiscreteHedgeIsometry
public import MathFinLib.Risk.ContractRisk
public import MathFinLib.Risk.ExpectedShortfall

/-!
# Expected shortfall of the discretely hedged Black–Scholes call

Under the risk-neutral Black–Scholes law, the expected shortfall of the
discounted seller's loss is at most the hedge's root mean square error times
`√(α / (1 − α))`: the loss has mean zero, and the expected shortfall of any loss is at most
`√(α / (1 − α))` standard deviations above its mean. The resulting `1/√n` constant is an upper
bound and is not claimed to be sharp. It concerns a seller who receives the initial contract
premium, holds the frozen delta between rebalancings and pays the call at expiry.

The trading and cashflow identities use the same path under any choice of risk
law. The variance estimate here uses the risk-neutral Brownian law. Transport
to a different risk law requires separate control of its effect on the loss.

## Main definitions

* `discreteCallESConstant` is the coefficient of the uniform-grid bound.

## Main results

* `callGridLoss_eq_neg_contractLoss_sub_gains` expresses the loss in the contract risk API.
* `expectedShortfall_callGridLoss_le` and `tendsto_expectedShortfall_callGridLoss`
  give the risk-neutral estimate and convergence to zero.

## References

* [F. Black and M. Scholes, *The pricing of options and corporate liabilities*][BlackScholes1973]
* [A. J. McNeil, R. Frey and P. Embrechts, *Quantitative Risk Management*][McNeilFreyEmbrechts],
  §2.3

## Tags

expected shortfall, position loss, delta hedging, European call, time discretisation,
MSC 91G70, MSC 91G20, JEL G32
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.ContinuousMarket
open scoped NNReal

namespace MathFinLib

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω} {α : ℝ}

namespace Contracts.BlackScholes

variable {B : ℝ≥0 → Ω → ℝ} {S₀ K r σ : ℝ} {T : ℝ≥0} {n : ℕ}

/-- Negating the long contract's loss gives the seller's liability net of the premium.
The rebalanced stock gains further reduce this loss. -/
theorem callGridLoss_eq_neg_contractLoss_sub_gains (hBm : ∀ t, Measurable (B t))
    (K r σ S₀ : ℝ) (T : ℝ≥0) (n : ℕ) (ω : Ω) :
    let M := market Q hBm S₀ r r σ
    let c := europeanCall K T
    callGridLoss Q hBm K r σ S₀ T n ω =
      -c.loss (M.price Q c) (fun u ↦ Real.exp (-r * u)) M.asset ω -
        (uniformCallStrategy hBm K r σ S₀ T n).gains (M.deflated ()) ω := by
  dsimp only [callGridLoss]
  let M := market Q hBm S₀ r r σ
  let A : SimpleStrategy M.𝓕 ℝ := uniformCallStrategy hBm K r σ S₀ T n
  let c := europeanCall K T
  change c.pathPV (fun u ↦ Real.exp (-r * u)) (scenarioAt M.asset ω) -
      portfolioValue M (fun _ ↦ A.shares) (A.bankUnits (M.price Q c)) T ω / M.numeraire T ω =
    -c.loss (M.price Q c) (fun u ↦ Real.exp (-r * u)) M.asset ω - A.gains (M.deflated ()) ω
  rw [A.terminalValue_eq_martingaleTransform (unifPart_le_T (j := n) le_rfl),
    ← A.gains_eq_martingaleTransform]
  unfold Contract.loss
  ring

/-- The finite constant in the uniform Black–Scholes grid's expected-shortfall bound. -/
noncomputable def discreteCallESConstant (α σ S₀ : ℝ) (T : ℝ≥0) : ℝ :=
  Real.sqrt (σ ^ 2 * S₀ ^ 2 * Real.exp (σ ^ 2 * T) * T) * Real.sqrt (α / (1 - α))

variable [IsProbabilityMeasure Q]

/-- The short call's discounted loss under the risk-neutral law has expected shortfall
between zero and `discreteCallESConstant α σ S₀ T / √n` for each nonempty uniform grid. -/
theorem expectedShortfall_callGridLoss_le (hB : IsPreBrownianReal B Q)
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (hT : 0 < (T : ℝ)) (hS : 0 < S₀) (hK : 0 < K) (hσ : 0 < σ)
    (hα : α ∈ Ioo 0 1) (hn : 0 < n) :
    0 ≤ expectedShortfall (callGridLoss Q hBm K r σ S₀ T n) Q α ∧
    expectedShortfall (callGridLoss Q hBm K r σ S₀ T n) Q α
      ≤ discreteCallESConstant α σ S₀ T / Real.sqrt n := by
  obtain ⟨hL, hzero, hsq⟩ := callGridLoss_secondMoment (r := r) hB hBm hBc hT hS hK hσ hn
  refine ⟨hzero ▸ integral_le_expectedShortfall (hL.integrable one_le_two) hα, ?_⟩
  have hES := expectedShortfall_le_integral_add_sqrt_variance hL hα
  rw [hzero, zero_add, variance_of_integral_eq_zero hL.aemeasurable hzero] at hES
  refine hES.trans ?_
  calc Real.sqrt (α / (1 - α)) * Real.sqrt (∫ ω, callGridLoss Q hBm K r σ S₀ T n ω ^ 2 ∂Q)
      ≤ Real.sqrt (α / (1 - α)) *
          Real.sqrt ((σ ^ 2 * S₀ ^ 2 * Real.exp (σ ^ 2 * T)) * ((T : ℝ) / n)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq) (Real.sqrt_nonneg _)
    _ = discreteCallESConstant α σ S₀ T / Real.sqrt n := by
      rw [← mul_div_assoc, Real.sqrt_div
        (by positivity : 0 ≤ σ ^ 2 * S₀ ^ 2 * Real.exp (σ ^ 2 * T) * T), discreteCallESConstant]
      ring

/-- Under the risk-neutral law the seller's expected shortfall converges to zero as
the uniform rebalancing grid is refined. -/
theorem tendsto_expectedShortfall_callGridLoss (hB : IsPreBrownianReal B Q)
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (hT : 0 < (T : ℝ)) (hS : 0 < S₀) (hK : 0 < K) (hσ : 0 < σ) (hα : α ∈ Ioo 0 1) :
    Tendsto (fun n : ℕ ↦ expectedShortfall (callGridLoss Q hBm K r σ S₀ T n) Q α)
      atTop (𝓝 0) := by
  let C := discreteCallESConstant α σ S₀ T
  have hu : Tendsto (fun n : ℕ ↦ 2 * C * (1 / Real.sqrt ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_inv_sqrt_nat_add.const_mul (2 * C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact (expectedShortfall_callGridLoss_le (r := r) hB hBm hBc hT hS hK hσ hα hn).1
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    refine (expectedShortfall_callGridLoss_le (r := r) hB hBm hBc hT hS hK hσ hα hn).2.trans ?_
    have hc : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hm := mul_le_mul_of_nonneg_left (one_div_sqrt_le_two hn) hc
    change C / Real.sqrt n ≤ 2 * C * (1 / Real.sqrt ((n : ℝ) + 1))
    calc
      C / Real.sqrt n = C * (1 / Real.sqrt n) := by ring
      _ ≤ C * (2 / Real.sqrt ((n : ℝ) + 1)) := hm
      _ = 2 * C * (1 / Real.sqrt ((n : ℝ) + 1)) := by ring

end Contracts.BlackScholes

end MathFinLib
