/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Models.BlackScholes.BlackScholesStockDelta
public import MathFin.Models.BlackScholes.Price
public import MathFin.Models.BlackScholes.PricingMeasureUnique

/-!
# The Black–Scholes call price, superreplication, and the delta hedge

The Girsanov driver represents the market's discounted stock up to the pricing
horizon. Its volatility gives the bracket measure for stock holdings. The
superreplication cost over such holdings is the price, and the terminal delta
hedge realizes it. Pricing measure uniqueness identifies the same call price
under any pricing measure whose density relative to the Girsanov measure is in
`L²`.

## Main results

* `price_europeanCall_eq_superReplication_and_deltaHedge`: the canonical call price
  is the common market price, the stock superreplication cost, and the initial
  capital of the stock's terminal delta hedge.

## References

* [F. Black and M. Scholes, *The Pricing of Options and Corporate Liabilities*][BlackScholes1973]
* [S. E. Shreve, *Stochastic Calculus for Finance II*][ShreveSCFII], §§4.5, 5.4.

## Tags

Black–Scholes, arbitrage-free price, superreplication, delta hedge, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.Contracts.BlackScholes

open MeasureTheory ProbabilityTheory ItoIntegralAgainstMartingale MarketCompletenessInPrice
open MathFin.ItoIntegralL2 (natFiltration)
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : ℝ≥0 → Ω → ℝ}

/-- The Black–Scholes call has one price under the pricing measures with an `L²` density
relative to the Girsanov measure. The Itô price obtained with the stock's volatility is the
market's discounted asset up to maturity. In its bracket-`L²` holding class the canonical price
is both the superreplication cost and the capital of the unique terminal replicating holding,
which equals the delta almost everywhere for the bracket measure. -/
theorem price_europeanCall_eq_superReplication_and_deltaHedge
    (hW : IsPreBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t))
    (hWcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω)
    {S_0 K m r σ : ℝ} {T H : ℝ≥0} (hTH : T ≤ H)
    (hS₀ : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ) (hT : 0 < (T : ℝ))
    {Q : Measure Ω} (hQ : (market μ hWmeas S_0 m r σ).IsPricingMeasure T Q)
    (D : Lp ℝ 2 (constGirsanovMeasure hW hWmeas ((m - r) / σ) H))
    (hD : ∀ᵐ ω ∂(constGirsanovMeasure hW hWmeas ((m - r) / σ) H), 0 ≤ D ω)
    (hQD : Q = (constGirsanovMeasure hW hWmeas ((m - r) / σ) H).withDensity
      fun ω ↦ ENNReal.ofReal (D ω)) :
    let θ := (m - r) / σ
    let Q₀ := constGirsanovMeasure hW hWmeas θ H
    letI : IsProbabilityMeasure Q₀ := constGirsanovMeasure_isProbabilityMeasure hW hWmeas θ H
    let hB := isPreBrownianReal_girsanovDriver hW hWmeas θ H
    let hBm := measurable_girsanovDriver hWmeas θ H
    let vol := stockVol hB hBm (continuous_girsanovDriver hWcont θ H) T S_0 σ
    let M := market μ hWmeas S_0 m r σ
    let call := europeanCall K T
    let claim := fun ω ↦ call.pathPV (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω)
    let C := bsCallPrice K r σ S_0 T
    let replicates := fun ψ : Lp ℝ 2 (bracketMeasure T hBm vol) ↦
      claim =ᵐ[Q₀] fun ω ↦ C + itoIntegralAgainstCLM hB T hBm vol ψ ω
    M.price Q call = C ∧
      (∀ t ≤ T, pricePath hB T hBm S_0 vol t =ᵐ[Q₀] M.deflated () t) ∧
      sInf {x | ∃ ψ : Lp ℝ 2 (bracketMeasure T hBm vol),
        claim ≤ᵐ[Q₀] fun ω ↦ x + itoIntegralAgainstCLM hB T hBm vol ψ ω} = C ∧
      ∃ ψ, replicates ψ ∧
        (⇑ψ =ᵐ[bracketMeasure T hBm vol]
          fun z ↦ hedgeDelta K r σ S_0 T (girsanovDriver W θ H) z.1 z.2) ∧
        ∀ ψ', replicates ψ' → ψ' = ψ := by
  intro θ Q₀ hQ₀ hB hBm vol M call claim C replicates
  letI : IsProbabilityMeasure Q₀ := hQ₀
  have hBc := continuous_girsanovDriver hWcont θ H
  have hdeflated (t : ℝ≥0) (ht : t ≤ T) (ω : Ω) :
      M.deflated () t ω = pathAssets S_0 0 σ (girsanovDriver W θ H) () t ω := by
    simpa [M, θ, pathAssets] using
      (deflated_market_eq_girsanovDriver (μ := μ) (S_0 := S_0) (m := m) (r := r)
        hWmeas hσ.ne' (ht.trans hTH) ω)
  have hasset (ω : Ω) : M.asset () T ω = pathAssets S_0 r σ (girsanovDriver W θ H) () T ω := by
    apply (mul_left_cancel₀ (Real.exp_pos (-r * T)).ne')
    rw [exp_neg_mul_pathAssets, ← hdeflated T le_rfl]
    change Real.exp (-r * T) * M.asset () T ω = M.asset () T ω / Real.exp (r * T)
    rw [neg_mul, Real.exp_neg, div_eq_mul_inv, mul_comm]
  have hclaim : claim = fun ω ↦ call.pathPV (fun t ↦ Real.exp (-r * t))
      (scenarioAt (pathAssets S_0 r σ (girsanovDriver W θ H)) ω) := by
    funext ω
    simp [claim, call, Contract.pathPV, Contract.cashflows, europeanCall, europeanCallPayoff,
      Payoff.eval, scenarioAt, show M.deflator T ω = Real.exp (-r * T) from
        deflator_market μ hWmeas S_0 m r σ T ω, hasset]
  have hmem : MemLp claim 2 Q₀ := by
    rw [hclaim]
    exact memLp_two_europeanCall_pathPV hB hBm hT hS₀ hK hσ
  have hmeas : AEStronglyMeasurable[natFiltration hBm T] claim Q₀ := by
    rw [hclaim]
    simpa [call, Contract.pathPV, Contract.cashflows, europeanCall, europeanCallPayoff,
      Payoff.eval, scenarioAt] using
      ((((measurable_pathAssets_natFiltration hBm S_0 r σ () T).sub_const K).max
        measurable_const).const_mul (Real.exp (-r * T))).stronglyMeasurable.aestronglyMeasurable
  have hprice : M.price Q call = C :=
    price_europeanCall_eq_bsCallPrice_of_isPricingMeasure_withDensity hW hWmeas hWcont hTH hS₀ hσ hT
      hQ D hD hQD
  have hprice₀ : M.price Q₀ call = C :=
    price_europeanCall_eq_bsCallPrice hW hWmeas hTH hσ.ne' hT
  have hfil : M.𝓕 T = natFiltration hBm T :=
    congrArg (fun F ↦ F T) (natFiltration_girsanovDriver hWmeas θ H).symm
  have hdual := (Market.superReplicationPrice_eq_price hB hBm hBc hfil
    (isPricingMeasure_constGirsanovMeasure hW hWmeas hσ.ne' hTH) call hmem hmeas
    Measure.AbsolutelyContinuous.rfl (pricesGainsAtZero_self hB T hBm)).2
  refine ⟨hprice, fun t ht ↦ ?_, ?_, ?_⟩
  · exact (pricePath_stockVol_ae_eq hB hBm hBc T S_0 σ ht).trans
      (.of_forall fun ω ↦ (hdeflated t ht ω).symm)
  · exact (superReplicationPrice_eq_sInf_in_price (hB := hB) hBm T vol
      (stockVol_ne_zero hB hBm hBc T hS₀ hσ.ne') claim).symm.trans (hdual.trans hprice₀)
  · have hform : C = bsV K r σ S_0 T := bsCallPrice_eq_formula hS₀ hK hσ hT
    dsimp only [replicates]
    rw [hclaim, hform]
    obtain ⟨ψ, hψ, huniq⟩ := (europeanCall_hedge_in_stock hB hBm hBc
      (K := K) (r := r) hT hS₀ hK hσ).2
    exact ⟨ψ, hψ, ae_eq_hedgeDelta_of_replicates hB hBm hBc hT hS₀ hK hσ ψ hψ, huniq⟩

end MathFin.Contracts.BlackScholes
