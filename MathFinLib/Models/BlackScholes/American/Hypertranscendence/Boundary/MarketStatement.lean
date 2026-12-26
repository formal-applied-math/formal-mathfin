/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.American.AmericanMarketPrice
public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Boundary.DividendSolution
public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Boundary.Statement
public import MathFinLib.Models.BlackScholes.American.Stopping.UsualFiltration.MarketPrice

/-!
# The market price of the American put solves the free-boundary problem

The usual-filtration market price equals the canonical stopping price. So the boundary of Robert
Martin's hypertranscendence theorem (`brownianUsualExerciseBoundary_hypertranscendental`) is the
exercise threshold of the market price, and the normalized market price and that boundary satisfy
the classical-solution contract. Without dividends the same holds for the put in
`BlackScholes.market`, priced under the Girsanov measure of the physical drift.

## Main results

* `canonicalMarketPrice_dividendPutSolution`: the normalized market price and boundary
  form a classical solution when `0 ≤ h ≤ k`.
* `americanPrice_market_dividendPutSolution`: for `r, σ, K > 0`, one classical solution of the
  dividend-free problem gives the price of the put in `BlackScholes.market` at every spot and every
  maturity up to the horizon.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence], for the boundary and its analyticity.
* [C. Yan, *The American Put Boundary as a Fixed Point of Inverse First
  Passage*][YanInverseFirstPassage], Conjecture 8.2.
* [H. Hedenmalm, *On the asymptotic free boundary for the American put option
  problem*][Hedenmalm2006], for the late-time asymptotics.

## Tags

American put, exercise boundary, hypertranscendence, classical solution, MSC 35R35, MSC 91G20,
JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper

open Stopping Boundary MeasureTheory ProbabilityTheory
open Contracts Contracts.BlackScholes
open scoped NNReal Stopping.TotalReturnMarket

noncomputable section

/-- The normalized market price satisfies the classical contract with the canonical boundary. -/
theorem canonicalMarketPrice_dividendPutSolution {k h : ℝ}
    (hk : 0 < k) (hh : 0 ≤ h) (hhk : h ≤ k) :
    DividendPutSolution k h (fun x t ↦
      let M := brownianUsualTotalReturnMarket (Real.exp x) k (Real.sqrt 2)
      M.americanPrice M.P (dividendPutExercisePayoff 1 h) t.toNNReal)
      (canonicalLogBoundary k h) :=
  canonicalPrice_dividendPutSolution hk hh hhk

/-- **The American put of the Black–Scholes market solves the free-boundary problem.** Let
`r, σ, K > 0` and `k = 2r/σ²`. The price surface `canonicalSurface k 0` and the boundary
`canonicalLogBoundary k 0` form a classical solution of the put problem without dividends. For any
spot `S₀ > 0` and maturity `T ≤ H`, the American price of the put in `BlackScholes.market`, under
the Girsanov measure of the drift `m`, is `K` times that surface at log-moneyness `log(S₀/K)` and
normalized time `σ²T/2`. -/
theorem americanPrice_market_dividendPutSolution {Ω : Type*} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hWmeas : ∀ t, Measurable (W t))
    (hW : IsPreBrownianReal W μ) (hpaths : ∀ ω, Continuous fun t ↦ W t ω) {m r σ K : ℝ} {H : ℝ≥0}
    (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) :
    DividendPutSolution (normalizedRate r σ) 0 (canonicalSurface (normalizedRate r σ) 0)
        (canonicalLogBoundary (normalizedRate r σ) 0) ∧
      ∀ S₀ : ℝ, 0 < S₀ → ∀ T ≤ H,
        (market μ hWmeas S₀ m r σ).americanPrice (constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
            (europeanPutPayoff K) T =
          K * canonicalSurface (normalizedRate r σ) 0 (Real.log (S₀ / K)) (σ ^ 2 / 2 * T) := by
  have hk := normalizedRate_pos hr hσ
  refine ⟨canonicalPrice_dividendPutSolution hk le_rfl hk.le, fun S₀ hS T hT ↦ ?_⟩
  have h := (americanPrice_market_europeanPutPayoff_eq_canonicalPrice (m := m) hWmeas hW hpaths hσ
    hT hK hr.le hS).2
  rwa [show normalizedRate 0 σ = 0 by simp [normalizedRate]] at h

end
end MathFinLib.BlackScholes.AmericanPut.Hyper
