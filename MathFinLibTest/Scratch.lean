import MathFinLib.Models.BlackScholes.BlackScholesSelfFinancing
import MathFinLib.Models.BlackScholes.BlackScholesTimeValue
import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Boundary.Statement
import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Boundary.MarketStatement
import MathFinLib.Models.BlackScholes.American.LateMaturity.PhysicalTailConvexity
import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Boundary.CompleteMonotonicity

namespace S_mf_bs_delta_hedge_self_financing_strategy
section

open MeasureTheory ProbabilityTheory
open MathFinLib MathFinLib.ContinuousMarket
open MathFinLib.Contracts.BlackScholes (market pathAssets)
open MathFinLib.FilteredIto.CommonNoise (IsBrownianFamily)
open scoped NNReal

/-- The delta hedge is worth the call price and is self-financing on `[0, T]`, for any drift. -/
theorem verify_delta_hedge_self_financing {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownian B ℱ μ) (hBc : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω)
    (h0 : ItoLocalMartingale.nullsAlg mΩ μ ≤ ℱ 0) {T : ℝ≥0}
    (hT : 0 < T) {S₀ K σ : ℝ} (hS₀ : 0 < S₀) (hK : 0 < K) (hσ : 0 < σ) (m r : ℝ) :
    let M := market μ hB.measurable_eval S₀ m r σ
    let Δ := hedgeDelta K r σ T (pathAssets S₀ m σ B ())
    let ψ := hedgeBankUnits K r σ T (pathAssets S₀ m σ B ())
    (∀ t ω, portfolioValue M (fun _ ↦ Δ) ψ t ω
        = bsCallPrice K r σ (M.asset () t ω) ((T : ℝ) - t)) ∧
      (∀ ω, portfolioValue M (fun _ ↦ Δ) ψ T ω = max (M.asset () T ω - K) 0) ∧
      IsSelfFinancing M (IsBrownianFamily.singleton hB) T (fun _ ↦ Δ) ψ :=
  have hV := MathFinLib.Contracts.BlackScholes.portfolioValue_hedge
      (μ := μ) hB.measurable_eval K S₀ m r σ T
  ⟨hV, fun ω ↦ (hV T ω).trans (by rw [sub_self, bsCallPrice_zero_tau]; rfl),
    MathFinLib.Contracts.BlackScholes.europeanCall_isSelfFinancing hB hBc h0 hT hS₀ hK hσ m r⟩

end
end S_mf_bs_delta_hedge_self_financing_strategy

namespace S_mf_bs_delta_hedge_stock_numeraire
section

open MeasureTheory ProbabilityTheory
open MathFinLib MathFinLib.ContinuousMarket
open MathFinLib.Contracts.BlackScholes (market pathAssets)
open MathFinLib.FilteredIto.CommonNoise (IsBrownianFamily)
open scoped NNReal

theorem verify_delta_hedge_stock_numeraire {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownian B ℱ μ) (hBc : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω)
    (h0 : ItoLocalMartingale.nullsAlg mΩ μ ≤ ℱ 0) {T : ℝ≥0}
    (hT : 0 < T) {S₀ K σ : ℝ} (hS₀ : 0 < S₀) (hK : 0 < K) (hσ : 0 < σ) (m r : ℝ) :
    IsSelfFinancing
      ((market μ hB.measurable_eval S₀ m r σ).exchangeNumeraire ()
        fun _ _ ↦ mul_pos hS₀ (Real.exp_pos _)) (IsBrownianFamily.singleton hB) T
      (fun _ ↦ hedgeBankUnits K r σ T (pathAssets S₀ m σ B ()))
      (hedgeDelta K r σ T (pathAssets S₀ m σ B ())) :=
  MathFinLib.Contracts.BlackScholes.europeanCall_isSelfFinancing_stockNumeraire hB hBc h0 hT hS₀ hK
    hσ m r

end
end S_mf_bs_delta_hedge_stock_numeraire

namespace S_mf_bs_call_time_value_local_time
section

open MathFinLib MathFinLib.Contracts MathFinLib.BlackScholes.AmericanPut.Stopping MeasureTheory
open scoped NNReal MathFinLib.BlackScholes.AmericanPut.Stopping.TotalReturnMarket

theorem verify_bs_call_time_value (S σ K : ℝ) (T : ℝ≥0) :
    let M := brownianUsualTotalReturnMarket S 0 σ
    M.IsPricingMeasure T M.P ∧ ∃ L, IsLocalTime M.𝓕 M.P (fun t ↦ M.asset () (min t T)) L ∧
      Integrable (L K T) M.P ∧
      M.price M.P (europeanCall K T) - max (S - K) 0 = (∫ ω, L K T ω ∂M.P) / 2 :=
  MathFinLib.Contracts.BlackScholes.brownianUsualMarket_price_europeanCall_sub_eq_integral_localTime
    S σ K T

end
end S_mf_bs_call_time_value_local_time

namespace S_mf_american_put_boundary_hypertranscendental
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
end S_mf_american_put_boundary_hypertranscendental

namespace S_mf_american_put_canonical_classical_solution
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
end S_mf_american_put_canonical_classical_solution

namespace S_mf_american_put_boundary_late_strict_convexity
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
end S_mf_american_put_boundary_late_strict_convexity

namespace S_mf_american_put_boundary_gap_complete_monotonicity_obstruction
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
end S_mf_american_put_boundary_gap_complete_monotonicity_obstruction
