import MathFinLib.Probability.Discrete.FiniteBellmanOptimality
import MathFinLib.Probability.Discrete.DynkinGame
import MathFinLib.Models.BlackScholes.BlackScholesSelfFinancing
import MathFinLib.Models.BlackScholes.BlackScholesTimeValue
import MathFinLib.Models.BlackScholes.PathwiseDeltaFlow
import MathFinLib.Models.LocalVol.CallTimeValue
import MathFinLib.Probability.Brownian.SDE.ScalarFlow
import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Boundary.Statement
import MathFinLib.Models.BlackScholes.American.LateMaturity.PhysicalTailConvexity
import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Boundary.CompleteMonotonicity

namespace S_mf_snell_first_contact_optimal_exercise_dates
section

open MeasureTheory ProbabilityTheory MathFinLib

theorem first_contact_optimal_exercise_dates {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℕ ‹MeasurableSpace Ω›} {E : Set ℕ}
    {Z : ℕ → Ω → ℝ} (ha : Adapted 𝓕 Z) (hi : ∀ i, Integrable (Z i) P) {N : ℕ} {τ : Ω → ℕ}
    (hτ : IsStoppingTime 𝓕 (fun ω ↦ (τ ω : WithTop ℕ))) (hb : ∀ ω, τ ω ≤ N)
    (hE : ∀ ω, τ ω ∈ E ∨ τ ω = N) :
    ∫ ω, Z (τ ω) ω ∂P ≤ ∫ ω, Z (snellContactOn P 𝓕 E Z N ω) ω ∂P :=
  snellContactOn_optimal ha hi hτ hb hE

end
end S_mf_snell_first_contact_optimal_exercise_dates

namespace S_mf_dynkin_game_saddle_point
section

open MeasureTheory ProbabilityTheory MathFinLib

theorem dynkin_game_value {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {𝓕 : Filtration ℕ ‹MeasurableSpace Ω›} {X Y : ℕ → Ω → ℝ} (hX : Adapted 𝓕 X)
    (hY : Adapted 𝓕 Y) (hXi : ∀ i, Integrable (X i) P) (hYi : ∀ i, Integrable (Y i) P) {N : ℕ}
    (hXY : ∀ i < N, ∀ ω, X i ω ≤ Y i ω) :
    ∃ τ' σ' : Ω → ℕ, (IsStoppingTime 𝓕 fun ω ↦ (τ' ω : WithTop ℕ)) ∧
      (IsStoppingTime 𝓕 fun ω ↦ (σ' ω : WithTop ℕ)) ∧ (∀ ω, τ' ω ≤ N) ∧ (∀ ω, σ' ω ≤ N) ∧
      (∀ σ : Ω → ℕ, (IsStoppingTime 𝓕 fun ω ↦ (σ ω : WithTop ℕ)) → (∀ ω, σ ω ≤ N) →
        ∫ ω, dynkinValue P 𝓕 X Y N 0 ω ∂P ≤ ∫ ω, dynkinPayoff X Y τ' σ ω ∂P) ∧
      ∀ τ : Ω → ℕ, (IsStoppingTime 𝓕 fun ω ↦ (τ ω : WithTop ℕ)) → (∀ ω, τ ω ≤ N) →
        ∫ ω, dynkinPayoff X Y τ σ' ω ∂P ≤ ∫ ω, dynkinValue P 𝓕 X Y N 0 ω ∂P :=
  (isDynkinValue_dynkinValue hX hY hXi hYi N).exists_saddle hX hY hXi hYi hXY

end
end S_mf_dynkin_game_saddle_point

namespace S_mf_dynkin_game_snell_envelope
section

open MeasureTheory ProbabilityTheory MathFinLib

theorem dynkin_game_value_snell {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℕ ‹MeasurableSpace Ω›} {X Y : ℕ → Ω → ℝ} {N : ℕ} (hX : Adapted 𝓕 X)
    (hXi : ∀ i, Integrable (X i) P)
    (hY : ∀ i < N, ∀ᵐ ω ∂P, snellEnvelope P 𝓕 Set.univ X N i ω ≤ Y i ω) :
    IsDynkinValue P 𝓕 X Y (snellEnvelope P 𝓕 Set.univ X N) N :=
  isDynkinValue_snellEnvelope hX hXi hY

end
end S_mf_dynkin_game_snell_envelope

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

namespace S_mf_bs_pathwise_delta_along_the_flow
section

open MeasureTheory ProbabilityTheory MathFinLib Real
open MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonNoise
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal

theorem bs_delta_along_the_flow {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownian B ℱ μ) (hBc : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) {T : ℝ≥0} (hT : 0 < T) {K r σ : ℝ} (hK : 0 < K) (hσ : 0 < σ) :
    ∃ X Y, IsSDEFlow (.singleton hB) (fun _ x _ ↦ r * x ()) (fun _ x _ _ ↦ σ * x ()) X ∧
      IsTangentFlow (.singleton hB) (fun _ x _ ↦ r * x ()) (fun _ x _ _ ↦ σ * x ()) X Y ∧
      ∀ s : ℝ, 0 < s →
        (HasDerivAt (fun s ↦ exp (-r * T) * ∫ ω, max (X (fun _ ↦ s) ω T () - K) 0 ∂μ)
          (exp (-r * T) * ∫ ω, deriv (fun z ↦ max (z - K) 0) (X (fun _ ↦ s) ω T ())
            * Y (fun _ ↦ s) ω T 1 () ∂μ) s ∧
        exp (-r * T) * ∫ ω, deriv (fun z ↦ max (z - K) 0) (X (fun _ ↦ s) ω T ())
            * Y (fun _ ↦ s) ω T 1 () ∂μ = Phi (bsd1 s K r σ T)) ∧
        HasDerivAt (fun s ↦ exp (-r * T) * ∫ ω, max (K - X (fun _ ↦ s) ω T ()) 0 ∂μ)
          (exp (-r * T) * ∫ ω, deriv (fun z ↦ max (K - z) 0) (X (fun _ ↦ s) ω T ())
            * Y (fun _ ↦ s) ω T 1 () ∂μ) s ∧
        exp (-r * T) * ∫ ω, deriv (fun z ↦ max (K - z) 0) (X (fun _ ↦ s) ω T ())
            * Y (fun _ ↦ s) ω T 1 () ∂μ = Phi (bsd1 s K r σ T) - 1 :=
  Contracts.BlackScholes.exists_hasDerivAt_europeanCall_europeanPut_of_tangentFlow
    hB hBc h0 hT hK hσ

end
end S_mf_bs_pathwise_delta_along_the_flow

namespace S_mf_convex_payoff_two_laws_call_prices
section

open MeasureTheory MathFinLib Set

theorem convex_means_of_two_laws {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : Integrable (fun x ↦ x) μ) (hν : Integrable (fun x ↦ x) ν)
    (hmass : μ.real univ = ν.real univ) (hmean : ∫ x, x ∂μ = ∫ x, x ∂ν) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ univ f) (hfμ : Integrable f μ) (hfν : Integrable f ν) :
    Integrable (fun K ↦ ∫ x, max (x - K) 0 ∂ν - ∫ x, max (x - K) 0 ∂μ) hf.secondDerivMeasure ∧
      ∫ x, f x ∂ν - ∫ x, f x ∂μ
        = ∫ K, (∫ x, max (x - K) 0 ∂ν - ∫ x, max (x - K) 0 ∂μ) ∂hf.secondDerivMeasure :=
  Dupire.integral_convex_sub_integral_convex hμ hν hmass hmean hf hfμ hfν

end
end S_mf_convex_payoff_two_laws_call_prices

namespace S_sc_sde_mean_derivative_start
section

open MeasureTheory ProbabilityTheory MathFinLib
open MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonNoise
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal

theorem sde_mean_derivative_start
    {Ω J : Type*} [Fintype J] [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} (h0 : nullsAlg mΩ μ ≤ ℱ 0) {B : J → ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianFamily B ℱ μ) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    {b : ℝ≥0 → ℝ → ℝ} {σ : ℝ≥0 → ℝ → J → ℝ}
    (hb : Measurable (Function.uncurry b)) (hσ : Measurable (Function.uncurry σ))
    (hb1 : ∀ t, Differentiable ℝ (b t)) (hσ1 : ∀ t, Differentiable ℝ (σ t))
    (hz : ∀ T, ∃ K : ℝ, ∀ t ≤ T, ‖b t 0‖ ≤ K ∧ ‖σ t 0‖ ≤ K)
    (h1 : ∀ T, ∃ K : ℝ, ∀ t ≤ T, ∀ x, ‖deriv (b t) x‖ ≤ K ∧ ‖deriv (σ t) x‖ ≤ K) :
    ∃ X Y, IsSDEFlow hB (fun t (x : Unit → ℝ) (_ : Unit) ↦ b t (x ())) (fun t x _ ↦ σ t (x ())) X ∧
      IsTangentFlow hB (fun t x _ ↦ b t (x ())) (fun t x _ ↦ σ t (x ())) X Y ∧
      ∀ (g : ℝ → ℝ) (L : ℝ≥0), LipschitzWith L g → ∀ T x,
        (∀ᵐ ω ∂μ, DifferentiableAt ℝ g (X (fun _ ↦ x) ω T ())) →
        HasDerivAt (fun x ↦ ∫ ω, g (X (fun _ ↦ x) ω T ()) ∂μ)
          (∫ ω, deriv g (X (fun _ ↦ x) ω T ()) * Y (fun _ ↦ x) ω T 1 () ∂μ) x := by
  have hc := isDifferentiableCoeff_scalar hb hσ hb1 hσ1 hz h1
  obtain ⟨X, hXs, hX0, hXc⟩ := IsLipschitzCoeff.exists_continuous_solutions hc.isLipschitzCoeff h0 hB hBc
  obtain ⟨Y, hY⟩ := IsDifferentiableCoeff.exists_isTangentFlow hc h0 hBc hXs
  exact ⟨X, Y, ⟨hXs, hX0, hXc⟩, hY, fun _ _ hg T x hd ↦
    IsTangentFlow.hasDerivAt_integral_comp hY hXs (fun x ↦ ae_of_all _ (hX0 x)) hc hBc hg T x hd⟩

end
end S_sc_sde_mean_derivative_start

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
