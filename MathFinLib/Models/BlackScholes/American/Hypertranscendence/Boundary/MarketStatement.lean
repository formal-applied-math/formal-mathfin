/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Boundary.DividendSolution
public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Boundary.Statement
public import MathFinLib.Models.BlackScholes.American.Stopping.UsualFiltration.MarketPrice

/-!
# The American put price of the total-return market solves the free-boundary problem

The usual-filtration market price equals the canonical stopping price. So the boundary of Robert
Martin's hypertranscendence theorem (`brownianUsualExerciseBoundary_hypertranscendental`) is the
exercise threshold of the market price, and the normalized market price and that boundary satisfy
the classical-solution contract.

## Main results

* `canonicalMarketPrice_dividendPutSolution`: the normalized market price and boundary
  form a classical solution when `0 ≤ h ≤ k`.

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

open Stopping Boundary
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

end
end MathFinLib.BlackScholes.AmericanPut.Hyper
