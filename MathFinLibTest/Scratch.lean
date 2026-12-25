import MathFinLib.Probability.Discrete.SnellAttainment
import MathFinLib.Probability.Discrete.FiniteBellmanOptimality
import MathFinLib.Probability.Discrete.DynkinGame
import MathFinLib.Pricing.ContinuousSimpleSelfFinancing
import MathFinLib.Pricing.IntegrableClaimCompleteness
import MathFinLib.Pricing.SelfFinancingNumeraire
import MathFinLib.Models.BlackScholes.BlackScholesSelfFinancing
import MathFinLib.Models.BlackScholes.BlackScholesTimeValue
import MathFinLib.Models.BlackScholes.PathwiseDeltaFlow
import MathFinLib.Models.LocalVol.CallTimeValue
import MathFinLib.Probability.Brownian.SDE.OUSemigroupForward
import MathFinLib.Models.Rates.HJMTrading
import MathFinLib.Pricing.ProportionalCosts
import MathFinLib.Probability.Brownian.SDE.ScalarFlow
import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Boundary.Statement
import MathFinLib.Models.BlackScholes.American.LateMaturity.PhysicalTailConvexity
import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Boundary.CompleteMonotonicity
import MathFinLib.Models.BlackScholes.American.AmericanMarketPrice
import MathFinLib.Models.Binomial.AmericanHedge
import MathFinLib.Probability.Discrete.ScheduledSnellContact
import MathFinLib.Pricing.ExerciseSuperhedge

namespace S_mf_snell_largest_optimal_time
section

open MeasureTheory ProbabilityTheory MathFinLib

/-- **The largest optimal stopping time.** The first index at which the compensator of the Snell
envelope decreases is a stopping time with values in `[0, N]` that attains the value `𝔼[U_0]` of
the optimal stopping problem, and every stopping time `τ ≤ N` that attains it is a.s. at most
that index. Re-export of `snellLargestTime_stopping`, `integral_stoppedValue_snellLargestTime`
and `ae_le_snellLargestTime`. -/
theorem snell_largest_optimal_time {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℕ ‹MeasurableSpace Ω›} {Z : ℕ → Ω → ℝ}
    (ha : Adapted 𝓕 Z) (hi : ∀ i, Integrable (Z i) P) (N : ℕ) :
    IsStoppingTime 𝓕 (fun ω ↦ ((snellLargestTime P 𝓕 Z N ω : ℕ) : ℕ∞)) ∧
      (∀ ω, snellLargestTime P 𝓕 Z N ω ≤ N) ∧
      ∫ ω, Z (snellLargestTime P 𝓕 Z N ω) ω ∂P =
        ∫ ω, snellEnvelope P 𝓕 Set.univ Z N 0 ω ∂P ∧
      ∀ τ : Ω → ℕ, IsStoppingTime 𝓕 (fun ω ↦ ((τ ω : ℕ) : ℕ∞)) → (∀ ω, τ ω ≤ N) →
        ∫ ω, Z (τ ω) ω ∂P = ∫ ω, snellEnvelope P 𝓕 Set.univ Z N 0 ω ∂P →
        ∀ᵐ ω ∂P, τ ω ≤ snellLargestTime P 𝓕 Z N ω :=
  ⟨snellLargestTime_stopping N, snellLargestTime_le N, integral_stoppedValue_snellLargestTime ha hi N,
    fun _ hτ hb hopt ↦ ae_le_snellLargestTime ha hi hτ hb hopt⟩

end
end S_mf_snell_largest_optimal_time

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

namespace S_mf_continuous_simple_self_financing
section

open MeasureTheory ProbabilityTheory
open MathFinLib MathFinLib.ContinuousMarket
open MathFinLib.FilteredIto.CommonNoise (IsBrownianFamily)
open scoped NNReal

theorem verify_simple_strategy_self_financing {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {M : Market Unit Ω} (A : SimpleStrategy M.𝓕 ℝ) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianFamily B ℱ μ) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hle : ∀ t, M.𝓕 t ≤ ℱ t) {T : ℝ≥0} {a ν : ℝ≥0 → Ω → ℝ} {σ η : J → ℝ≥0 → Ω → ℝ}
    (hS : HasItoDifferential hB T (M.asset ()) a σ) (hN : HasItoDifferential hB T M.numeraire ν η)
    (p : ℝ) :
    IsSelfFinancingPortfolio hB T (fun k : Option Unit ↦ k.elim M.numeraire M.asset)
      (fun k ↦ k.elim (A.bankUnits p) fun _ ↦ A.shares) :=
  A.isSelfFinancingPortfolio hBc hle hS hN p

end
end S_mf_continuous_simple_self_financing

namespace S_mf_integrable_claim_hedge
section

open MeasureTheory ProbabilityTheory MathFinLib MathFinLib.FilteredIto
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.CommonPredictable
open MathFinLib.ItoLocalMartingale (nullAugmentation)
open scoped NNReal ENNReal

theorem verify_integrable_claim_hedge {Ω J : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} [Fintype J] [DecidableEq J]
    {B : J → ℝ≥0 → Ω → ℝ} {hB : IsBrownianFamily B ℱ μ} {T : ℝ≥0} {Λ : J → J → ℝ≥0 → Ω → ℝ}
    (h : HasPredictableRepresentation hB T) (hBcont : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hΛ : ∀ i j, IsStronglyPredictable ℱ (Λ i j))
    (hdet : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, (Matrix.of fun i j ↦ Λ i j s ω).det ≠ 0)
    {S : J → ℝ≥0 → Ω → ℝ} (hSp : ∀ i, IsStronglyPredictable (nullAugmentation ℱ μ) (S i))
    (hS : ∀ i, HasItoDifferential hB.nullAugmentation T (S i) (fun _ _ ↦ 0) (Λ i))
    {F : Ω → ℝ} (hF : Integrable F μ) (hFm : AEStronglyMeasurable[ℱ T] F μ) :
    ∃ θ : Option J → ℝ≥0 → Ω → ℝ, ContinuousMarket.IsSelfFinancingPortfolio
        hB.nullAugmentation T (fun i ↦ i.elim (fun _ _ ↦ 1) S) θ ∧
      (fun ω ↦ θ none T ω + ∑ i, θ (some i) T ω * S i T ω) =ᵐ[μ] F ∧
      ∀ t ≤ T, (fun ω ↦ θ none t ω + ∑ i, θ (some i) t ω * S i t ω) =ᵐ[μ] μ[F | ℱ t] :=
  exists_isSelfFinancingPortfolio_of_integrable h hBcont hΛ hdet hSp hS hF hFm

end
end S_mf_integrable_claim_hedge

namespace S_mf_self_financing_numeraire_invariance
section

open MathFinLib MathFinLib.ContinuousMarket MeasureTheory ProbabilityTheory
open MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonNoise
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal

theorem verify_mf_self_financing_numeraire_invariance {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {J ι : Type*} [Fintype J]
    [Fintype ι] {B : J → ℝ≥0 → Ω → ℝ} (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0) (T : ℝ≥0)
    {S φ : ι → ℝ≥0 → Ω → ℝ} {N ν : ℝ≥0 → Ω → ℝ} {η : J → ℝ≥0 → Ω → ℝ}
    (hN : HasItoDifferential hB T N ν η) (hpos : ∀ᵐ ω ∂μ, ∀ t ≤ T, 0 < N t ω) :
    IsSelfFinancingPortfolio hB T S φ ↔
      IsSelfFinancingPortfolio hB T (fun i t ω ↦ S i t ω / N t ω) φ :=
  (isSelfFinancingPortfolio_div_iff hBc h0 hN
    (by filter_upwards [hpos] with _ h t ht using (h t ht).ne')).symm

theorem verify_mf_self_financing_bank_account {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {J ι : Type*} [Fintype J]
    [Fintype ι] {B : J → ℝ≥0 → Ω → ℝ} (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0) (T : ℝ≥0)
    {S φ b : ι → ℝ≥0 → Ω → ℝ} {σ : ι → J → ℝ≥0 → Ω → ℝ} {N r ψ : ℝ≥0 → Ω → ℝ}
    (hS : ∀ i, HasItoDifferential hB T (S i) (b i) (σ i))
    (hN : HasItoDifferential hB T N (fun s ω ↦ r s ω * N s ω) fun _ _ _ ↦ 0)
    (hpos : ∀ᵐ ω ∂μ, ∀ t ≤ T, 0 < N t ω) :
    IsSelfFinancingPortfolio hB T (fun k : Option ι ↦ k.elim N S) (fun k ↦ k.elim ψ φ) ↔
      (IsStronglyPredictable ℱ ψ ∧ ∀ i, IsStronglyPredictable ℱ (φ i)) ∧
      HasItoDifferential hB T (fun t ω ↦ (ψ t ω * N t ω + ∑ i, φ i t ω * S i t ω) / N t ω)
        (fun s ω ↦ ∑ i, φ i s ω * ((b i s ω - r s ω * S i s ω) / N s ω))
        fun j s ω ↦ ∑ i, φ i s ω * (σ i j s ω / N s ω) :=
  isSelfFinancingPortfolio_bank_iff hBc h0 hN
    (by filter_upwards [hpos] with _ h t ht using (h t ht).ne') hS

end
end S_mf_self_financing_numeraire_invariance

namespace S_mf_bs_physical_stock_premium
section

open MeasureTheory ProbabilityTheory
open MathFinLib MathFinLib.ContinuousMarket
open MathFinLib.Contracts.BlackScholes (market)
open MathFinLib.FilteredIto.CommonNoise (IsBrownianFamily)
open scoped NNReal

theorem verify_long_stock_premium {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownian B ℱ μ) (hBc : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω) (T : ℝ≥0)
    {S₀ : ℝ} (hS₀ : 0 ≤ S₀) (m r σ : ℝ) :
    let M := market μ hB.measurable_eval S₀ m r σ
    IsSelfFinancing M (IsBrownianFamily.singleton hB) T (fun _ _ _ ↦ 1) (fun _ _ ↦ 0) ∧
      Admissible M T (fun _ _ _ ↦ 1) (fun _ _ ↦ 0) ∧
      HasItoDifferential (IsBrownianFamily.singleton hB) T (M.deflated ())
        (fun s ω ↦ (m - r) * M.deflated () s ω) fun _ s ω ↦ σ * M.deflated () s ω :=
  MathFinLib.Contracts.BlackScholes.longStock_isSelfFinancing hB hBc T hS₀ m r σ

end
end S_mf_bs_physical_stock_premium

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

namespace S_mf_ou_forward_equation
section

open MeasureTheory ProbabilityTheory MathFinLib.OUSemigroup MathFinLib.FilteredIto
open MathFinLib.FilteredIto.CommonNoise
open scoped NNReal

/-- The continuity equation of the OU transition density: `∂_t p = -∂_y J[p]` with the flux
`J[p] = -κy·p - ∂_y(½σ²p)`, which is differentiable. -/
theorem ou_continuity_equation {σ κ t : ℝ} (hσ : σ ≠ 0) (hκ : 0 < κ) (ht : 0 < t) (x y : ℝ) :
    Differentiable ℝ (fun z ↦ -(κ * z) * ouDensity σ κ x t z
        - deriv (fun w ↦ 1 / 2 * σ ^ 2 * ouDensity σ κ x t w) z)
      ∧ HasDerivAt (fun s ↦ ouDensity σ κ x s y)
        (-deriv (fun z ↦ -(κ * z) * ouDensity σ κ x t z
          - deriv (fun w ↦ 1 / 2 * σ ^ 2 * ouDensity σ κ x t w) z) y) t :=
  ⟨differentiable_ouFlux_ouDensity hσ hκ ht x, ouDensity_continuity_eq hσ hκ ht x y⟩

/-- The duality of the forward and the backward evolution, for any finite initial law. -/
theorem ou_forward_backward_duality {σ κ t : ℝ} (hσ : σ ≠ 0) (hκ : 0 < κ) (ht : 0 < t)
    {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ y, |f y| ≤ C)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∫ y, f y * ∫ x, ouDensity σ κ x t y ∂μ = ∫ x, ouSemigroup f σ κ t x ∂μ :=
  integral_mul_ouMarginalDensity hσ hκ ht hf hC μ

/-- The weak forward equation `d/dt ⟨f, p_t⟩ = ⟨Lf, p_t⟩`, `Lf(y) = -κy·f'(y) + ½σ²·f''(y)`. -/
theorem ou_weak_forward_equation {σ κ t : ℝ} (hσ : σ ≠ 0) (hκ : 0 < κ) (ht : 0 < t)
    {f f' f'' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y) (hf' : ∀ y, HasDerivAt f' (f'' y) y)
    (hc : Continuous f'') {C C' C'' : ℝ} (hC : ∀ y, |f y| ≤ C) (hC' : ∀ y, |f' y| ≤ C')
    (hC'' : ∀ y, |f'' y| ≤ C'') {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable (fun x ↦ |x|) μ) :
    HasDerivAt (fun s ↦ ∫ y, f y * ∫ x, ouDensity σ κ x s y ∂μ)
      (∫ y, (-(κ * y) * f' y + σ ^ 2 / 2 * f'' y) * ∫ x, ouDensity σ κ x t y ∂μ) t :=
  hasDerivAt_integral_mul_ouMarginalDensity hσ hκ ht hf hf' hc hC hC' hC'' hμ

/-- The law of a solution of `dX = -κX dt + σ dW` from `μ` has the mixture density. -/
theorem ou_law_of_solution {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {σ κ : ℝ} (hσ : σ ≠ 0)
    (hκ : 0 < κ) (hW : IsFilteredPreBrownian W ℱ P) (hWc : ∀ ω, Continuous fun t ↦ W t ω)
    {X : Ω → C(ℝ≥0, Unit → ℝ)}
    (hX : SolvesSDE (IsBrownianFamily.singleton hW) (fun _ x _ ↦ -(κ * x ()))
      (fun _ _ _ _ ↦ σ) X) {μ : Measure ℝ} (h0 : HasLaw (fun ω ↦ X ω 0 ()) μ P) {t : ℝ≥0}
    (ht : 0 < t) :
    HasLaw (fun ω ↦ X ω t ())
      (volume.withDensity fun y ↦ ENNReal.ofReal (∫ x, ouDensity σ κ x t y ∂μ)) P :=
  hasLaw_of_solvesSDE_ou hσ hκ hW hWc hX h0 ht

/-- The forward equation on the laws of the solution: `d/dt E[f(X_t)] = E[Lf(X_t)]`. -/
theorem ou_forward_equation_of_solution {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {σ κ : ℝ} (hσ : σ ≠ 0)
    (hκ : 0 < κ) (hW : IsFilteredPreBrownian W ℱ P) (hWc : ∀ ω, Continuous fun t ↦ W t ω)
    {X : Ω → C(ℝ≥0, Unit → ℝ)}
    (hX : SolvesSDE (IsBrownianFamily.singleton hW) (fun _ x _ ↦ -(κ * x ()))
      (fun _ _ _ _ ↦ σ) X) (h0 : Integrable (fun ω ↦ X ω 0 ()) P) {f f' f'' : ℝ → ℝ}
    (hf : ∀ y, HasDerivAt f (f' y) y) (hf' : ∀ y, HasDerivAt f' (f'' y) y)
    (hc : Continuous f'') {C C' C'' : ℝ} (hC : ∀ y, |f y| ≤ C) (hC' : ∀ y, |f' y| ≤ C')
    (hC'' : ∀ y, |f'' y| ≤ C'') {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ ∫ ω, f (X ω s.toNNReal ()) ∂P)
      (∫ ω, (-(κ * X ω t.toNNReal ()) * f' (X ω t.toNNReal ())
        + σ ^ 2 / 2 * f'' (X ω t.toNNReal ())) ∂P) t :=
  hasDerivAt_integral_comp_solvesSDE_ou hσ hκ hW hWc hX h0 hf hf' hc hC hC' hC'' ht

end
end S_mf_ou_forward_equation

namespace S_mf_hjm_holee_bond_financed
section

open MeasureTheory ProbabilityTheory Set
open MathFinLib MathFinLib.HJM MathFinLib.ContinuousMarket
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.FilteredIto.CommonNoise (IsBrownianFamily isBrownianFamily_natFiltration)
open scoped NNReal

theorem verify_hoLee_bond_financed {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω) (H : ℝ≥0) (σ : ℝ)
    (f₀ : ℝ≥0 → ℝ) (hf₀ : Continuous f₀) {T : ℝ≥0} (hT : T ≤ H) :
    let h := hoLee_isRegular hB hBm hBc H σ f₀ hf₀
    let M := h.bondMarket T
    let p := Real.exp (-∫ u in Ioc 0 T, f₀ u ∂timeMeasure)
    let V := portfolioValue M (fun _ _ _ ↦ 1) (fun _ _ ↦ -p)
    IsSelfFinancing M (IsBrownianFamily.nullAugmentation (isBrownianFamily_natFiltration hB hBm)) T
        (fun _ _ _ ↦ 1) (fun _ _ ↦ -p) ∧
      ∀ t ≤ T, (∫ ω, V t ω / M.numeraire t ω ∂μ = 0) ∧
        Var[fun ω ↦ V t ω / M.numeraire t ω; μ]
          = p ^ 2 * (Real.exp (σ ^ 2 * ∫ s in (0 : ℝ)..t, ((T : ℝ) - s) ^ 2) - 1) :=
  hoLee_bond_financed hB hBm hBc H σ f₀ hf₀ hT

end
end S_mf_hjm_holee_bond_financed

namespace S_mf_transaction_costs_only_restrict
section

open MathFinLib MeasureTheory Set
open scoped NNReal

theorem transaction_costs_only_restrict {Ω : Type*} [MeasurableSpace Ω]
    (M : ProportionalCostMarket Ω) {T : ℝ≥0} {φ₀ φ₁ X : ℝ≥0 → Ω → ℝ}
    (h : M.IsSelfFinancing T φ₀ φ₁) (hX : ∀ ω, IsCadlag fun t ↦ X t ω)
    (hmem : ∀ t ω, X t ω ∈ Icc (M.bid t ω) (M.ask t ω)) :
    (∀ᵐ ω ∂M.P, ∀ s t, s < t → t ≤ T → φ₀ t ω - φ₀ s ω ≤
      -costIntegral (X · ω) (upVariation (φ₁ · ω)) s t
        + costIntegral (X · ω) (downVariation (φ₁ · ω)) s t) ∧
    ∀ t ω, M.liquidation φ₀ φ₁ t ω ≤ φ₀ t ω + φ₁ t ω * X t ω :=
  ⟨ProportionalCostMarket.IsSelfFinancing.budget_of_mem_spread h hX hmem,
    fun t ω ↦ ProportionalCostMarket.liquidation_le M (hmem t ω)⟩

end
end S_mf_transaction_costs_only_restrict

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

namespace S_mf_bs_market_american_put_price
section

open MeasureTheory ProbabilityTheory
open scoped NNReal
open MathFinLib MathFinLib.Contracts MathFinLib.Contracts.BlackScholes MathFinLib.BlackScholes.AmericanPut.Stopping
  MathFinLib.BlackScholes.AmericanPut.Boundary

/-- **The Black–Scholes market's American put is the canonical American put.** For `σ > 0`,
`T ≤ H`, `W` with continuous paths, `K > 0`, `r ≥ 0` and `S₀ > 0`, the Girsanov measure is a
pricing measure up to `T`, and the American price of the put in
`BlackScholes.market` under the Girsanov pricing measure of `θ = (m − r)/σ` is
`K · canonicalPrice` at the normalized rate `2r/σ²`, log-moneyness `log(S₀/K)` and time `σ²T/2`.
Re-export of `americanPrice_market_europeanPutPayoff_eq_canonicalPrice`. -/
theorem bs_market_american_put_price {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {W : ℝ≥0 → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hW : IsPreBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t))
    (hpaths : ∀ ω, Continuous fun t ↦ W t ω) {S_0 m r σ K : ℝ} {T H : ℝ≥0} (hσ : 0 < σ)
    (hTH : T ≤ H) (hK : 0 < K) (hr : 0 ≤ r) (hS : 0 < S_0) :
    (market μ hWmeas S_0 m r σ).IsPricingMeasure T
        (constGirsanovMeasure hW hWmeas ((m - r) / σ) H) ∧
      (market μ hWmeas S_0 m r σ).americanPrice (constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
          (europeanPutPayoff K) T =
        K * canonicalPrice (normalizedRate r σ) (normalizedRate 0 σ) (Real.log (S_0 / K))
          (σ ^ 2 / 2 * (T : ℝ)).toNNReal :=
  americanPrice_market_europeanPutPayoff_eq_canonicalPrice hWmeas hW hpaths hσ hTH hK hr hS

end
end S_mf_bs_market_american_put_price

namespace S_mf_binomial_bermudan_hedge_consumption
section

open MathFinLib MathFinLib.Contracts MeasureTheory
open scoped NNReal

/-- The Bermudan binomial hedge funds the discounted envelope and pays the reward exactly
at first permitted contact. -/
theorem bermudan_binomial_hedge_with_consumption {u d r S₀ : ℝ} (h : BinomialNoArb u d r)
    (hS₀ : S₀ ≠ 0) {q : ℝ≥0} (hq : q ≤ 1) (hqcrr : crrUpProb u d r = q)
    (g : ℝ → ℝ) (E : Set ℕ) (N : ℕ) :
    let Q := coinFlipMeasure q hq
    let Z := binomialExerciseReward S₀ u d r g
    let dates : Set ℕ := {n | N - n ∈ E}
    let U := snellEnvelope Q flipFiltration dates Z N
    let v := bermudanPrice E u d r g N S₀
    ∃ (φ : ℕ → (ℕ → Bool) → ℝ) (C : ℕ → (ℕ → Bool) → ℝ),
      IsExerciseSuperhedge flipFiltration (discountedSpot S₀ u d r) dates Z N v φ C ∧
      (∀ n ≤ N, ∀ ω, v + martingaleTransform φ (discountedSpot S₀ u d r) n ω - C n ω = U n ω) ∧
      ∀ ω, let τ := snellContactOn Q flipFiltration dates Z N ω
        (∀ n ≤ τ, C n ω = 0) ∧
        v + martingaleTransform φ (discountedSpot S₀ u d r) τ ω = Z τ ω :=
  bermudanPrice_hedgeWithConsumption h hS₀ hq hqcrr g E N

end
end S_mf_binomial_bermudan_hedge_consumption

namespace S_mf_scheduled_snell_compensator
section

open MathFinLib MeasureTheory ProbabilityTheory Filter

/-- The scheduled Snell compensator is nonincreasing and is zero through first contact. -/
theorem scheduled_exercise_compensator {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {𝓕 : Filtration ℕ ‹MeasurableSpace Ω›}
    {E : Set ℕ} {Z : ℕ → Ω → ℝ} (hZ : Adapted 𝓕 Z) (hi : ∀ n, Integrable (Z n) Q) (N : ℕ) :
    let A := predictablePart (snellEnvelope Q 𝓕 E Z N) 𝓕 Q
    (∀ᵐ ω ∂Q, Antitone fun n ↦ A n ω) ∧
    ∀ᵐ ω ∂Q, ∀ n ≤ snellContactOn Q 𝓕 E Z N ω, A n ω = 0 :=
  ⟨predictablePart_scheduledSnell_antitone hZ hi N,
    predictablePart_eq_zero_through_snellContactOn hZ hi N⟩

end
end S_mf_scheduled_snell_compensator

namespace S_mf_complete_market_scheduled_exercise_hedge
section

open MathFinLib MeasureTheory ProbabilityTheory

/-- In a complete market with full support on terminal information, the scheduled Snell
value funds an exact consuming hedge and exact payment at first eligible contact. -/
theorem scheduled_exercise_complete_market_hedge {Ω F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    {P Q : Measure Ω} {𝓕 : Filtration ℕ ‹MeasurableSpace Ω›}
    {S : ℕ → Ω → F} {E : Set ℕ} {Z : ℕ → Ω → ℝ} {N : ℕ} {v : ℝ}
    (hQ : IsEMM 𝓕 P S N Q) (hc : IsCompleteMarket 𝓕 P S N)
    (hZ : Adapted 𝓕 Z) (hi : ∀ n, Integrable (Z n) Q)
    (hfull : ∀ A, MeasurableSet[𝓕 N] A → Q A = 0 → A = ∅)
    (hzero : snellEnvelope Q 𝓕 E Z N 0 = fun _ ↦ v) :
    let U := snellEnvelope Q 𝓕 E Z N
    let C := -predictablePart U 𝓕 Q
    ∃ φ : ℕ → Ω → F, IsExerciseSuperhedge 𝓕 S E Z N v φ C ∧
      (∀ n ≤ N, ∀ ω, v + martingaleTransform φ S n ω - C n ω = U n ω) ∧
      ∀ ω, let τ := snellContactOn Q 𝓕 E Z N ω
        (∀ n ≤ τ, C n ω = 0) ∧ v + martingaleTransform φ S τ ω = Z τ ω :=
  IsEMM.exists_exerciseSuperhedge_of_isCompleteMarket hQ hc hZ hi hfull hzero

end
end S_mf_complete_market_scheduled_exercise_hedge
