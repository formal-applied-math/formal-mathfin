import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Boundary.Statement
import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Boundary.MarketStatement
import MathFinLib.Models.BlackScholes.American.LateMaturity.PhysicalTailConvexity
import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Boundary.CompleteMonotonicity

namespace Scratch_mf_american_put_boundary_hypertranscendental
section

open Set MvPolynomial
open MathFinLib.BlackScholes.AmericanPut.Stopping MathFinLib.BlackScholes.AmericanPut.Hyper

theorem american_put_boundary_hypertranscendental {K r q σ : ℝ}
    (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ) :
    (∀ τ : ℝ, 0 < τ → 0 < brownianUsualExerciseBoundary K r q σ τ.toNNReal ∧
      brownianUsualExerciseBoundary K r q σ τ.toNNReal < K) ∧
    ∀ f : ℝ → ℝ, (f = (fun τ : ℝ => brownianUsualExerciseBoundary K r q σ τ.toNNReal) ∨
        f = fun τ : ℝ => Real.log (brownianUsualExerciseBoundary K r q σ τ.toNNReal / K)) →
      AnalyticOnNhd ℝ f (Ioi 0) ∧
      ∀ (n : ℕ) (P : MvPolynomial (Option (Fin (n + 1))) ℂ), P ≠ 0 →
        ∀ S : Set ℝ, IsCompact S → S ⊆ Ioi 0 →
          {t ∈ S | eval (derivativeJet n f t) P = 0}.Finite :=
  brownianUsualExerciseBoundary_hypertranscendental hK hr hq hσ

end
end Scratch_mf_american_put_boundary_hypertranscendental

namespace Scratch_mf_american_put_canonical_classical_solution
section

open scoped NNReal MathFinLib.BlackScholes.AmericanPut.Stopping.TotalReturnMarket
open MathFinLib.BlackScholes.AmericanPut.Boundary MathFinLib.BlackScholes.AmericanPut.Stopping
open MathFinLib.BlackScholes.AmericanPut.Hyper MeasureTheory ProbabilityTheory

noncomputable section


theorem american_put_canonical_classical_solution {k h : ℝ}
    (hk : 0 < k) (hh : 0 ≤ h) (hhk : h ≤ k) :
    DividendPutSolution k h (fun x t ↦
      let M := brownianUsualTotalReturnMarket (Real.exp x) k (Real.sqrt 2)
      M.americanPrice M.P (dividendPutExercisePayoff 1 h) t.toNNReal)
      (canonicalLogBoundary k h) :=
  canonicalMarketPrice_dividendPutSolution hk hh hhk

end

end
end Scratch_mf_american_put_canonical_classical_solution

namespace Scratch_mf_american_put_boundary_late_strict_convexity
section

open Set MathFinLib.BlackScholes.AmericanPut.Geometry MathFinLib.BlackScholes.AmericanPut.Stopping
open scoped NNReal

theorem american_put_boundary_strictly_convex_after_deadline {K r q σ : ℝ}
    (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ) :
    StrictConvexOn ℝ (Ioi (physicalDeadline r q σ))
      (fun τ : ℝ ↦ Real.log (brownianUsualExerciseBoundary K r q σ τ.toNNReal / K)) ∧
    StrictConvexOn ℝ (Ioi (physicalDeadline r q σ))
      (fun τ : ℝ ↦ brownianUsualExerciseBoundary K r q σ τ.toNNReal) :=
  physical_strict_recovery hK hr hq hσ

end
end Scratch_mf_american_put_boundary_late_strict_convexity

namespace Scratch_mf_american_put_boundary_gap_complete_monotonicity_obstruction
section

open MathFinLib.CompleteMonotonicity MathFinLib.BlackScholes.AmericanPut.Stopping
open MathFinLib.BlackScholes.AmericanPut.Hyper
open scoped NNReal

theorem american_put_boundary_gap_not_completely_monotone {k h T : ℝ}
    (hk : 0 < k) (hh : 0 ≤ h) (hhk : h ≤ k) (hsmall : k ≤ 1 / 529) (hT : 0 ≤ T) :
    (¬ CompletelyMonotoneFrom (fun t : ℝ ↦
      Real.log (brownianUsualExerciseBoundary 1 k h (Real.sqrt 2) t.toNNReal) -
        Real.log (floorBoundary k h)) T) ∧
    (¬ CompletelyMonotoneFrom (fun t : ℝ ↦
      brownianUsualExerciseBoundary 1 k h (Real.sqrt 2) t.toNNReal - floorBoundary k h) T) :=
  realBoundaryGaps_not_completelyMonotoneFrom_lowRate hk hh hhk hsmall hT

end
end Scratch_mf_american_put_boundary_gap_complete_monotonicity_obstruction
