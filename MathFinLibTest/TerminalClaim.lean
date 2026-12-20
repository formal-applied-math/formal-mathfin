/-
Copyright (c) 2026 Huishu Xue. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huishu Xue
-/
module

public import MathFinLib

/-!
# Compatibility and generality of terminal-claim pricing

The umbrella exports one pricing functional for the existing contract language and measurable
terminal claims. These checks cover constructor inference, partial application, abstract claim
types, and a measurable payoff supplied directly as a function.
-/

@[expose] public section

open MathFinLib MathFinLib.Contracts MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

variable {ι Ω : Type*} [MeasurableSpace Ω] (M : Market ι Ω) (Q : Measure Ω)

example (T : ℝ≥0) (p : Payoff ι) :
    M.price Q (.pay T p) = (Contract.pay T p).value Q M.deflator M.asset := rfl

example (c d : Contract ι) (a : ℝ) :
    M.price Q (.both (.scale a c) d) =
      (Contract.both (.scale a c) d).value Q M.deflator M.asset := rfl

example : (M.price Q : Contract ι → ℝ) = fun c ↦ c.value Q M.deflator M.asset := rfl

example {C : Type*} [HasCashflows ι C] (c : C) :
    M.price Q c = HasCashflows.value Q M.deflator M.asset c := rfl

example : (M.price Q : TerminalClaim ι → ℝ) =
    fun c ↦ HasCashflows.value Q M.deflator M.asset c := rfl

-- Directly supplying a measurable function needs no finite expression in `Payoff`.
example (i : ι) (T : ℝ≥0) :
    M.price Q (TerminalClaim.onAsset i T Real.sin Real.measurable_sin) =
      ∫ ω, M.deflator T ω * Real.sin (M.asset i T ω) ∂Q :=
  M.price_terminalClaim Q _

-- The pricing theorem accepts arbitrary measurable functions on an independent sampling space.
example {Ωs : Type*} [MeasurableSpace Ωs] {μ : Measure Ωs} [IsProbabilityMeasure μ]
    {T : ℝ≥0} (hQ : M.IsPricingMeasure T Q) {r : ℝ} (hN : M.IsMoneyMarket r)
    {i : ι} {g : ℝ → ℝ} (hg : Measurable g) (hL2 : MemLp (g ∘ M.asset i T) 2 Q)
    {Y : ℕ → Ωs → ℝ} (hlaw : ∀ j, IdentDistrib (Y j) (M.asset i T) μ Q)
    (hindep : iIndepFun Y μ) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n ↦ MonteCarlo.sampleMean (fun x ↦ Real.exp (-r * T) * g x) Y n ω)
      atTop (𝓝 (M.price Q (TerminalClaim.onAsset i T g hg))) :=
  (hQ.monteCarlo_european hN hg hL2 hlaw hindep).1

-- The normal sampler is constructed on the existing infinite product probability space.
example {μ : Measure Ω} [IsProbabilityMeasure μ] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsPreBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t))
    {S₀ m r σ K : ℝ} {T H : ℝ≥0} (hS₀ : 0 < S₀) (hK : 0 < K)
    (hσ : 0 < σ) (hT : 0 < (T : ℝ)) (hTH : T ≤ H) :
    ∀ᵐ ω ∂MonteCarlo.canonicalEnsemble,
      Tendsto (fun n ↦ MonteCarlo.mcCallMean S₀ K r σ T (fun i ω ↦ ω i) n ω) atTop
        (𝓝 ((BlackScholes.market μ hWmeas S₀ m r σ).price
          (BlackScholes.constGirsanovMeasure hW hWmeas ((m - r) / σ) H) (europeanCall K T))) :=
  (BlackScholes.monteCarlo_call_price hW hWmeas MonteCarlo.hasLaw_canonical
    MonteCarlo.iIndepFun_canonical hS₀ hK hσ hT hTH).1
