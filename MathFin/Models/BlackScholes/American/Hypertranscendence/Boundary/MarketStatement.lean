/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Boundary.DividendSolution
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Boundary.Statement
public import MathFin.Models.BlackScholes.American.Stopping.UsualFiltration.MarketPrice

/-!
# The American put boundary and price in the total-return market

The usual-filtration market price equals the canonical stopping price. This identifies the
market's exercise threshold with the boundary in Robert Martin's hypertranscendence theorem
and places the normalized market price in the existing classical-solution contract.

## Main results

* `brownianUsualMarketExerciseBoundary_hypertranscendental`: the boundary and normalized
  logarithm in the market satisfy the positive-time analyticity and finite-zero conclusions.
* `canonicalMarketPrice_dividendPutSolution`: the normalized market price and boundary
  form a classical solution when `0 ≤ h ≤ k`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence] supplies the boundary theorem.
* [C. Yan, *The American Put Boundary as a Fixed Point of Inverse First
  Passage*][YanInverseFirstPassage], Conjecture 8.2.
* [H. Hedenmalm, *On the asymptotic free boundary for the American put
  option problem*][Hedenmalm2006] gives late-time asymptotic context.

## Tags

American put, exercise boundary, hypertranscendence, classical solution, MSC 35R35, MSC 91G20,
JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper

open Set MvPolynomial MeasureTheory ProbabilityTheory Stopping Boundary
open scoped NNReal

noncomputable section

local instance : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit

/-- Robert Martin's boundary theorem applied to the market price of the dividend put. -/
theorem brownianUsualMarketExerciseBoundary_hypertranscendental {K r q σ : ℝ}
    (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ) :
    (∀ τ : ℝ, 0 < τ → 0 < brownianUsualMarketExerciseBoundary K r q σ τ.toNNReal ∧
      brownianUsualMarketExerciseBoundary K r q σ τ.toNNReal < K) ∧
    ∀ f : ℝ → ℝ, (f = (fun τ ↦ brownianUsualMarketExerciseBoundary K r q σ τ.toNNReal) ∨
        f = fun τ ↦ Real.log (brownianUsualMarketExerciseBoundary K r q σ τ.toNNReal / K)) →
      AnalyticOnNhd ℝ f (Ioi 0) ∧
      ∀ (n : ℕ) (P : MvPolynomial (Option (Fin (n + 1))) ℂ), P ≠ 0 →
        ∀ S : Set ℝ, IsCompact S → S ⊆ Ioi 0 →
          {t ∈ S | eval (derivativeJet n f t) P = 0}.Finite := by
  simpa only [brownianUsualMarketExerciseBoundary_eq] using
    brownianUsualExerciseBoundary_hypertranscendental hK hr hq hσ

/-- The normalized market price satisfies the classical contract with the canonical boundary. -/
theorem canonicalMarketPrice_dividendPutSolution {k h : ℝ}
    (hk : 0 < k) (hh : 0 ≤ h) (hhk : h ≤ k) :
    DividendPutSolution k h (fun x t ↦
      let M := brownianUsualTotalReturnMarket (Real.exp x) k (Real.sqrt 2)
      M.americanPrice M.P (dividendPutExercisePayoff 1 h) t.toNNReal)
      (canonicalLogBoundary k h) := by
  have hprice : (fun x (t : ℝ) ↦
      let M := brownianUsualTotalReturnMarket (Real.exp x) k (Real.sqrt 2)
      M.americanPrice M.P (dividendPutExercisePayoff 1 h) t.toNNReal) = canonicalPrice k h := by
    funext x t
    exact (brownianUsualAmericanPut_market 1 k h (Real.sqrt 2) (Real.exp x) t.toNNReal).2
  rw [hprice]
  exact canonicalPrice_dividendPutSolution hk hh hhk

end
end MathFin.BlackScholes.AmericanPut.Hyper
