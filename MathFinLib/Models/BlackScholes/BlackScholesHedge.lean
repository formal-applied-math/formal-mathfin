/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.BlackScholesChooser
public import MathFinLib.Models.BlackScholes.BlackScholesSDE
public import MathFinLib.Models.BlackScholes.DeltaHedge
public import MathFinLib.Models.BlackScholes.Price

/-!
# The Black–Scholes delta hedge of the European call contract

`Models/BlackScholes/DeltaHedge` proves that the delta hedge replicates the call price along any
stock with volatility `σ`. This file states it for the contract `europeanCall K T` in the
Black–Scholes model `BlackScholes.pathAssets` with the drift `r`, for one process, the discounted
call price `C_t = e^{−rt} C(t, S_t)`:

* it starts at the value of the contract, `bsCallPrice K r σ S₀ T`
  (`value_europeanCall_pathAssets`);
* it moves by `dC_t = Δ_t dS̃_t` on `[0, T]`, with `S̃` the discounted stock and
  `Δ_t = Φ(d₁(S_t, T − t))`;
* at `T` it is the discounted payoff of the contract.

So the value of the contract is the capital with which the delta hedge produces its payoff
(`europeanCall_deltaHedge`): the counterpart in continuous time of the hedge in the binomial tree.
`BlackScholesSelfFinancing` states the hedge as holdings in the stock and in the bank account of
`BlackScholes.market`, for any drift of the stock. `BlackScholesStockDelta` states it with the `L²`
integral, in which the holding is unique.

## Main results

* `BlackScholes.value_europeanCall_pathAssets`: under a pre-Brownian `B`, the value of
  `europeanCall K T` along the Black–Scholes path is `bsCallPrice K r σ S₀ T`.
* `BlackScholes.exp_neg_mul_bsCallPrice_maturity`: at `T` the discounted call price is the
  discounted payoff of the contract.
* `BlackScholes.europeanCall_deltaHedge`: the value of the contract is the initial capital of the
  delta hedge, which pays the contract.

## References

* [F. Black and M. Scholes, *The pricing of options and corporate liabilities*][BlackScholes1973]
* [P. Bilokon, *The Contract Is Not the Model*][Bilokon2026]
* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], 4.5
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], 15.6

## Tags

delta hedging, replication, European call, contract value, Black–Scholes path,
MSC 91G20, MSC 60H05, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathFinLib.FilteredIto.CommonNoise (IsBrownianFamily)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal

namespace MathFinLib.Contracts.BlackScholes

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- At positive maturity, Brownian scaling gives the Black–Scholes path's call its
canonical value. -/
theorem value_europeanCall_pathAssets {μ : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ) {T : ℝ≥0} (hT : 0 < (T : ℝ))
    {S_0 K r σ : ℝ} :
    (europeanCall K T).value μ (fun u _ ↦ Real.exp (-r * u)) (pathAssets S_0 r σ B)
      = bsCallPrice K r σ S_0 T := by
  have hZ : HasLaw (fun ω ↦ B T ω / Real.sqrt T) (gaussianReal 0 1) μ := by
    simpa using scaled_isPreBrownian_eval_law B hB hT
  simpa only [europeanCall, europeanCallPayoff, Contract.value_pay, Payoff.eval, scenarioAt, assets,
    pathAssets_eq_bsTerminal B hT] using value_europeanCall_eq_bsCallPrice hZ K r σ S_0 T

/-- **The hedge pays the contract.** At the maturity the discounted call price is the discounted
payoff of `europeanCall K T`, for any price path of the stock. -/
theorem exp_neg_mul_bsCallPrice_maturity (K r σ : ℝ) (T : ℝ≥0) (X : Unit → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    Real.exp (-r * T) * bsCallPrice K r σ (X () T ω) (T - T)
      = (europeanCall K T).pathPV (fun u ↦ Real.exp (-r * u)) (scenarioAt X ω) := by
  rw [sub_self, bsCallPrice_zero_tau]
  simp [Contract.pathPV, Contract.cashflows, europeanCall, europeanCallPayoff, Payoff.eval,
    scenarioAt]

/-- **The contract's value is the delta hedge's initial capital.** Let `B` be a Brownian motion of a
filtration that contains the null events at time zero, with continuous paths, let `T, S₀, K, σ > 0`
and let `S` be the Black–Scholes stock with drift `r`. The discounted call price
`C_t = e^{−rt} C(t, S_t)`

* is the value of `europeanCall K T` at time zero, almost surely,
* has the differential `dC_t = Φ(d₁(S_t, T − t)) dS̃_t` on `[0, T]`, where `dS̃ = σ S̃ dB` is the
  discounted stock, and
* is the discounted payoff of the contract at `T`. -/
theorem europeanCall_deltaHedge {μ : Measure Ω} [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} (hB : IsFilteredPreBrownian B ℱ μ)
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0) {T : ℝ≥0}
    (hT : 0 < T) {S_0 K r σ : ℝ} (hS₀ : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ) :
    let C := fun (t : ℝ≥0) ω ↦
      Real.exp (-r * t) * bsCallPrice K r σ (pathAssets S_0 r σ B () t ω) (T - t)
    (∀ᵐ ω ∂μ, C 0 ω
      = (europeanCall K T).value μ (fun u _ ↦ Real.exp (-r * u)) (pathAssets S_0 r σ B)) ∧
    HasItoDifferential (.singleton hB) T C (fun _ _ ↦ 0)
      (fun _ s ω ↦ hedgeDelta K r σ T (pathAssets S_0 r σ B ()) s ω
        * (σ * pathAssets S_0 0 σ B () s ω)) ∧
    ∀ ω, C T ω = (europeanCall K T).pathPV (fun u ↦ Real.exp (-r * u))
      (scenarioAt (pathAssets S_0 r σ B) ω) := by
  refine ⟨?_, ?_, fun ω ↦ exp_neg_mul_bsCallPrice_maturity K r σ T (pathAssets S_0 r σ B) ω⟩
  · filter_upwards [hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hω
    rw [value_europeanCall_pathAssets hB.toIsPreBrownianReal (NNReal.coe_pos.2 hT)]
    simp [pathAssets, hω]
  · have h := hasItoDifferential_discounted_bsCallPrice (r := r) (fun _ ↦ hBcont) h0 hT hK hσ
      (isStronglyPredictable_pathAssets hB.stronglyAdapted hBcont S_0 r σ)
      (hasItoDifferential_pathAssets hB hBcont T S_0 r σ)
      (ae_of_all _ fun ω t _ ↦ mul_pos hS₀ (Real.exp_pos _))
      (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ by simp)
    refine h.congr (ae_of_all _ fun _ _ _ ↦ rfl)
      (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ by rw [sub_self, mul_zero, mul_zero])
      fun _ ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_
    rw [mul_left_comm (Real.exp _), exp_neg_mul_pathAssets, sub_self]

end MathFinLib.Contracts.BlackScholes
