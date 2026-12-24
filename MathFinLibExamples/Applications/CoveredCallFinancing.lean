/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# What does it cost to deliver a covered call when the volatility is unknown?

A covered call pays the smaller of the stock price and the strike, `min S_T K`. A desk must deliver
it at `T`. The stock trades continuously, its price has continuous paths, and nobody knows its
volatility: it may be random, driven by other sources of noise, and the market may be incomplete.

The capital `min s₀ K` is enough, where `s₀` is today's price (`exists_financing`). The desk trades
the stock with some predictable strategy, its account is `min S_t K` at every time, and what the
strategy earns above that is withdrawn along the way. One strategy and one stream of withdrawals
serve all pricing laws at once. Under each of them the withdrawals have a mean of at most
`min s₀ K - E min (S_T, K)`, the time value of the claim under that law
(`integral_withdrawals_le`).

The reason is that `min S_t K` is a supermartingale under every local pricing law, because the
smaller of two supermartingales is one. The optional decomposition theorem turns this into a
strategy. The theorem gives existence: it does not write the strategy down. No lower capital is
claimed to be insufficient. Prices are in units of the numéraire, so the strike is a number of units
of the numéraire, and trading is free.

## Main results

* `exists_financing`: a strategy and a stream of withdrawals from the capital `min s₀ K`.
* `integral_withdrawals_le`: the mean of the withdrawals under each pricing law.

## References

* [D. O. Kramkov, *Optional decomposition of supermartingales and hedging contingent claims in
  incomplete security markets*][Kramkov1996]

## Tags

covered call, incomplete market, superhedging, optional decomposition, supermartingale, JEL G13,
MSC 91G20
-/

@[expose] public section

namespace MathFinLib.Examples.CoveredCallFinancing

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal

variable {ι Ω : Type*} {m : MeasurableSpace Ω} {M : Market ι Ω} {T : ℝ≥0} {i : ι} {s₀ K : ℝ}

/-- The price of the stock is a supermartingale under every local pricing law. -/
theorem supermartingale_price
    (hc : ∀ i ω, ContinuousOn (fun t ↦ M.deflated i t ω) (Icc 0 T))
    (hS : ∀ t ω, 0 ≤ M.deflated i t ω) (h0 : ∀ ω, M.deflated i 0 ω = s₀)
    {Q : Measure Ω} (hQ : Q ∈ M.localPricingLaws T) :
    Supermartingale (fun t ↦ M.deflated i (min t T)) M.𝓕 Q := by
  have := hQ.1.isProb
  have h1 := Market.isLocalMartingale_gain_of_mem_localPricingLaws hQ i fun ω ↦
    (Market.continuous_deflated_min hc i ω).isCadlag
  have h2 : Supermartingale (M.priceGain T i) M.𝓕 Q :=
    supermartingale_of_isLocalMartingale_of_integrable_le h1 (M.stronglyAdapted_priceGain T i)
      (by
        rw [show M.priceGain T i 0 = 0 from funext fun ω ↦ M.priceGain_zero T i ω]
        exact integrable_zero _ _ _)
      fun _ ↦ ⟨fun _ ↦ -s₀, integrable_const _, .of_forall fun ω t _ ↦ by
        simpa [Market.priceGain, h0] using hS (min t T) ω⟩
  have e : (fun t ↦ M.deflated i (min t T)) = M.priceGain T i + fun _ _ ↦ s₀ := by
    funext t ω
    simp [Market.priceGain, h0]
  rw [e]
  exact h2.add_martingale (martingale_const _ _ s₀)

/-- The account of the desk, `min S_t K`, is a supermartingale under every local pricing law. -/
theorem supermartingale_coveredCall
    (hc : ∀ i ω, ContinuousOn (fun t ↦ M.deflated i t ω) (Icc 0 T))
    (hS : ∀ t ω, 0 ≤ M.deflated i t ω) (h0 : ∀ ω, M.deflated i 0 ω = s₀)
    {Q : Measure Ω} (hQ : Q ∈ M.localPricingLaws T) :
    Supermartingale (fun t ω ↦ min (M.deflated i (min t T) ω) K) M.𝓕 Q := by
  have := hQ.1.isProb
  have h := ((supermartingale_price hc hS h0 hQ).neg.sup
    (martingale_const M.𝓕 Q (-K)).submartingale).neg
  convert h using 1
  funext t ω
  simp [max_neg_neg]

variable [Fintype ι] [IsProbabilityMeasure M.P] [M.𝓕.IsComplete M.P]

/-- **The covered call is financed from `min s₀ K`.** Let all prices be continuous on `[0, T]`, the
stock price right-continuous, nonnegative, and `s₀` today, let `K ≥ 0`, and let there be a local
pricing law. Then the desk has a strategy `H` with the gain `Y`, and an increasing stream of
withdrawals `C` from `0`, such that `min S_t K = min s₀ K + Y t - C t` for all `t ≤ T`. -/
theorem exists_financing
    (hc : ∀ i ω, ContinuousOn (fun t ↦ M.deflated i t ω) (Icc 0 T))
    (hQ : (M.localPricingLaws T).Nonempty) (hr : ∀ ω, IsRightContinuous (M.deflated i · ω))
    (hS : ∀ t ω, 0 ≤ M.deflated i t ω) (h0 : ∀ ω, M.deflated i 0 ω = s₀) (hK : 0 ≤ K) :
    ∃ (H : ι → ℝ≥0 × Ω → ℝ) (Y C : ℝ≥0 → Ω → ℝ),
      IsVectorIntegral M.𝓕 M.P (M.priceGain T) H Y ∧ IsCadlagIncreasing M.𝓕 C ∧
      ∀ᵐ ω ∂M.P, ∀ t ≤ T, min (M.deflated i t ω) K = min s₀ K + Y t ω - C t ω := by
  have h := ((Market.forall_supermartingale_iff_exists_optionalDecomposition (b := 0)
    (V := fun t ω ↦ min (M.deflated i t ω) K) hc hQ
    (fun t ↦ by
      let : MeasurableSpace Ω := M.𝓕 t
      exact (M.stronglyAdapted_deflated i t).inf stronglyMeasurable_const)
    (fun ω t ↦ (hr ω t).min continuousWithinAt_const)
    fun t _ ↦ .of_forall fun ω ↦ le_min (hS t ω) hK).1
      fun Q hQ ↦ supermartingale_coveredCall hc hS h0 hQ).2
  simpa only [h0] using h

/-- **What the desk may withdraw.** Under each local pricing law the withdrawals up to `T` have a
mean of at most the time value `min s₀ K - E min (S_T, K)`. -/
theorem integral_withdrawals_le
    (hc : ∀ i ω, ContinuousOn (fun t ↦ M.deflated i t ω) (Icc 0 T))
    (hS : ∀ t ω, 0 ≤ M.deflated i t ω) (h0 : ∀ ω, M.deflated i 0 ω = s₀) (hK : 0 ≤ K)
    {H : ι → ℝ≥0 × Ω → ℝ} {Y C : ℝ≥0 → Ω → ℝ}
    (hY : IsVectorIntegral M.𝓕 M.P (M.priceGain T) H Y) (hC : IsCadlagIncreasing M.𝓕 C)
    (h : ∀ᵐ ω ∂M.P, ∀ t ≤ T, min (M.deflated i t ω) K = min s₀ K + Y t ω - C t ω)
    {Q : Measure Ω} (hQ : Q ∈ M.localPricingLaws T) :
    Integrable (C T) Q ∧
      ∫ ω, C T ω ∂Q ≤ min s₀ K - ∫ ω, min (M.deflated i T ω) K ∂Q := by
  have := hQ.1.isProb
  have hC0 (t : ℝ≥0) (ω : Ω) : 0 ≤ C t ω := hC.zero ω ▸ hC.mono ω zero_le
  -- the gain is a process with a decomposition in which nothing is withdrawn
  have h1 := (Market.forall_supermartingale_iff_exists_optionalDecomposition (b := -min s₀ K) hc
    ⟨Q, hQ⟩ hY.adapted (fun ω ↦ (hY.cadlag ω).isRightContinuous) fun t ht ↦ by
      filter_upwards [h] with ω h
      linarith [h t ht, hC0 t ω, le_min (hS t ω) hK]).2 ⟨fun R hR ↦ (integrable_congr
        (hR.1.ac.ae_le hY.zero_ae_eq)).2 (integrable_zero _ _ _), H, Y, 0, hY,
        ⟨fun _ ↦ stronglyMeasurable_const, fun _ _ ↦ continuousWithinAt_const, fun _ ↦ rfl,
          fun _ ↦ monotone_const⟩, by
          filter_upwards [hY.zero_ae_eq] with ω h t _
          simp [h]⟩ Q hQ
  have hYT : Integrable (Y T) Q := by simpa using h1.integrable T
  have hV : Integrable (fun ω ↦ min (M.deflated i T ω) K) Q := by
    simpa using (supermartingale_coveredCall (K := K) hc hS h0 hQ).integrable T
  have hY0 : ∫ ω, Y T ω ∂Q ≤ 0 := by
    have h2 := h1.setIntegral_le (zero_le : 0 ≤ T) MeasurableSet.univ
    have h3 := hQ.1.ac.ae_le hY.zero_ae_eq
    simpa [integral_congr_ae h3] using h2
  have e : C T =ᵐ[Q] fun ω ↦ min s₀ K + Y T ω - min (M.deflated i T ω) K := by
    filter_upwards [hQ.1.ac.ae_le h] with ω h
    linarith [h T le_rfl]
  have hi : Integrable (fun ω ↦ min s₀ K + Y T ω) Q := (integrable_const _).add hYT
  refine ⟨(hi.sub hV).congr e.symm, ?_⟩
  rw [integral_congr_ae e, integral_sub hi hV, integral_add (integrable_const _) hYT]
  simpa using hY0

end MathFinLib.Examples.CoveredCallFinancing
