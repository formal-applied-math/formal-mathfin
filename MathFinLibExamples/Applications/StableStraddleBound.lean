/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# The cheapest price of a forward-start straddle is stable

A forward-start straddle pays `|S₂ - S₁|`. Calls on `S₁` and `S₂` give the laws of the two prices
and nothing about their joint law, so the least price of the straddle among martingale models is
`martingaleTransportCost` of the two laws. Quotes are never exact. Does the bound move a little
when the call prices move a little?

It does (`tendsto_cheapestStraddle`): if the forwards and the call prices at every strike converge,
and each pair of quoted laws is free of calendar arbitrage (convex order), then the least prices
converge. The library supplies the stability of martingale transport on the line and the passage
from convergence of potentials to weak convergence; call prices and forwards give the potentials.
Only the forward of the later date has to be assumed to converge to that of the limit.

**Limits.** Rates are zero and every strike is quoted. No rate of convergence is given. With two
assets instead of one the statement fails.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open MathFinLib

namespace MathFinLib.Examples.StableStraddleBound

/-- Call prices and forwards give weak convergence with first absolute moments. -/
private lemma tendsto_of_calls {ρs : ℕ → ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure ℝ}
    (hρs : ∀ k, Integrable id (ρs k : Measure ℝ)) (hρ : Integrable id (ρ : Measure ℝ))
    (hm : Tendsto (fun k ↦ ∫ x, x ∂(ρs k : Measure ℝ)) atTop (𝓝 (∫ x, x ∂(ρ : Measure ℝ))))
    (hc : ∀ K, Tendsto (fun k ↦ callTransform (ρs k) K) atTop (𝓝 (callTransform ρ K))) :
    Tendsto ρs atTop (𝓝 ρ) ∧ Tendsto (fun k ↦ ∫ x, |x| ∂(ρs k : Measure ℝ)) atTop
      (𝓝 (∫ x, |x| ∂(ρ : Measure ℝ))) := by
  have e {q : ProbabilityMeasure ℝ} (hq : Integrable id (q : Measure ℝ)) (z : ℝ) :
      absPotential q z = 2 * callTransform q z - ∫ x, x ∂(q : Measure ℝ) + z := by
    rw [callTransform_eq_absPotential hq]; ring
  have h (z : ℝ) : Tendsto (fun k ↦ absPotential (ρs k) z) atTop (𝓝 (absPotential ρ z)) := by
    simp only [fun k ↦ e (hρs k) z, e hρ z]
    exact (((hc z).const_mul 2).sub hm).add_const z
  exact ⟨tendsto_of_tendsto_absPotential (.of_forall hρs) hρ h, by
    simpa only [absPotential_zero] using h 0⟩

/-- Far to the left, a call plus its strike is the forward. -/
private lemma tendsto_call_add_atBot {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : Integrable id ρ) :
    Tendsto (fun K ↦ callTransform ρ K + K) atBot (𝓝 (∫ x, x ∂ρ)) := by
  have h := ((tendsto_absPotential_sub_atBot hρ).div_const 2).add_const (∫ x, x ∂ρ)
  rw [zero_div, zero_add] at h
  exact h.congr fun K ↦ by rw [callTransform_eq_absPotential hρ]; ring

/-- **The cheapest price of the forward-start straddle is continuous in the quotes.** -/
theorem tendsto_cheapestStraddle {μs νs : ℕ → ProbabilityMeasure ℝ} {μ ν : ProbabilityMeasure ℝ}
    (hμs : ∀ k, Integrable id (μs k : Measure ℝ)) (hνs : ∀ k, Integrable id (νs k : Measure ℝ))
    (hμ : Integrable id (μ : Measure ℝ)) (hν : Integrable id (ν : Measure ℝ))
    (hcx : ∀ k, ConvexOrder (μs k : Measure ℝ) (νs k))
    (hνm : Tendsto (fun k ↦ ∫ x, x ∂(νs k : Measure ℝ)) atTop (𝓝 (∫ x, x ∂(ν : Measure ℝ))))
    (hμc : ∀ K, Tendsto (fun k ↦ callTransform (μs k) K) atTop (𝓝 (callTransform μ K)))
    (hνc : ∀ K, Tendsto (fun k ↦ callTransform (νs k) K) atTop (𝓝 (callTransform ν K))) :
    Tendsto (fun k ↦ martingaleTransportCost (fun z ↦ |z.2 - z.1|) (μs k) (νs k)) atTop
      (𝓝 (martingaleTransportCost (fun z ↦ |z.2 - z.1|) μ ν)) := by
  have hmean (k : ℕ) : ∫ x, x ∂(μs k : Measure ℝ) = ∫ x, x ∂(νs k : Measure ℝ) :=
    (hcx k).integral_id_eq (hμs k) (hνs k)
  have hlow (K : ℝ) : ∫ x, x ∂(ν : Measure ℝ) ≤ callTransform μ K + K := by
    refine le_of_tendsto_of_tendsto' hνm ((hμc K).add_const K) fun k ↦ ?_
    have h := abs_sub_le_absPotential (hμs k) K
    rw [callTransform_eq_absPotential (hμs k), ← hmean k]
    linarith [neg_le_abs (K - ∫ x, x ∂(μs k : Measure ℝ))]
  have hup (K : ℝ) : callTransform μ K + K ≤ callTransform ν K + K :=
    add_le_add (le_of_tendsto_of_tendsto' (hμc K) (hνc K) fun k ↦
      (hcx k).callTransform_le K (integrable_call (hμs k) K) (integrable_call (hνs k) K)) le_rfl
  have hμν : ∫ x, x ∂(μ : Measure ℝ) = ∫ x, x ∂(ν : Measure ℝ) :=
    le_antisymm (le_of_tendsto_of_tendsto' (tendsto_call_add_atBot hμ)
      (tendsto_call_add_atBot hν) hup)
      (ge_of_tendsto' (tendsto_call_add_atBot hμ) hlow)
  have h1 := tendsto_of_calls hμs hμ (by simpa only [hmean, hμν] using hνm) hμc
  have h2 := tendsto_of_calls hνs hν hνm hνc
  refine tendsto_martingaleTransportCost hμs hνs hμ hν h1.1 h2.1 h1.2 h2.2 hcx
    (by fun_prop) (K := 1) fun z ↦ ?_
  rw [abs_abs, one_mul]
  linarith [abs_sub z.2 z.1]

end MathFinLib.Examples.StableStraddleBound
