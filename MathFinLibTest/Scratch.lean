import MathFinLib.Probability.Jumps.PoissonInterarrivalIID
import MathFinLib.Models.Forwards.SchwartzOneFactor
import MathFinLib.Models.Forwards.AR1OUCalibration
import MathFinLib.Models.Forwards.SchwartzSmith
import MathFinLib.Models.Forwards.LogPriceFuturesCalibration
import MathFinLib.Models.StochVol.SABR.WellPosedness
import MathFinLib.Models.StochVol.SABR.RightTail
import MathFinLib.Models.LocalVol.CEV.CallPrice
import MathFinLib.Probability.Brownian.Girsanov.NovikovIto
import MathFinLib.Probability.Martingales.ChangeOfMeasure
import MathFinLib.Probability.Martingales.ContinuousExit
import MathFinLib.Models.Rates.VasicekBond
import MathFinLib.Models.Rates.HullWhiteBond
import MathFinLib.Models.Rates.VasicekSDEGaussian
import MathFinLib.Models.Rates.CIRSquaredOU
import MathFinLib.Models.Rates.OUHermiteVasicek
import MathFinLib.Models.Rates.VasicekMarketPriceOfRisk
import MathFinLib.Models.Rates.TimingAdjustment
import MathFinLib.Models.Rates.Inflation
import MathFinLib.Models.Rates.VasicekBondPriceAt
import MathFinLib.Models.Rates.HullWhiteBondPriceAt
import MathFinLib.Models.Rates.VasicekOUSemigroup
import MathFinLib.Probability.Brownian.QuadraticVariationL2
import MathFinLib.Probability.Brownian.SDE.FlowSecondDerivative
import MathFinLib.Probability.Brownian.SDE.TransitionRegularity
import MathFinLib.Probability.Brownian.SDE.ScalarFlow
import MathFinLib.Probability.Martingales.Semimartingale.StochasticFubini
import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoFormulaScalar
import MathFinLib.Probability.Brownian.SDE.HJBVerificationDiscounted
import MathFinLib.Models.ModelFree.VarianceSwapEquivalence

namespace S_pp_thm_3_3_8
section

open MeasureTheory ProbabilityTheory
open scoped NNReal

theorem sum_iid_exponentials_is_erlang {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {r : ℝ} (hr : 0 < r)
    {n : ℕ} (hn : n ≠ 0) {X : Fin n → Ω → ℝ} (hmeas : ∀ i, Measurable (X i))
    (hlaw : ∀ i, Measure.map (X i) μ = expMeasure r)
    (hindep : iIndepFun X μ) :
    Measure.map (fun ω => ∑ i, X i ω) μ = gammaMeasure n r :=
  MathFinLib.ErlangSum.sum_iidExp_law_gammaMeasure hr hn hmeas hlaw hindep

/-- The `n`-th arrival time of a Poisson process of rate `rate > 0`, `n ≥ 1`, is
`Erlang(n, rate)`, and `P(n ≤ N t)` is the probability that this law gives to `(-∞, t]`. -/
theorem poisson_arrival_time_is_erlang {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {rate : ℝ≥0} (hP : MathFinLib.IsPoissonProcess N rate μ) (hr : 0 < rate)
    {n : ℕ} (hn : n ≠ 0) :
    μ.map (MathFinLib.arrivalTime (MathFinLib.interarrival N) n) = gammaMeasure n rate ∧
      ∀ t : ℝ≥0, μ {ω | n ≤ N t ω} = gammaMeasure n rate (Set.Iic (t : ℝ)) :=
  hP.map_arrivalTime_interarrival hr hn

end
end S_pp_thm_3_3_8

namespace S_mf_schwartz_futures_price
section

open MeasureTheory ProbabilityTheory Real MathFinLib
open scoped NNReal
open WienerIntegralL2

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}

/-- Schwartz one-factor futures price equals the expected terminal spot. -/
theorem schwartz_futures_price_eq_expected_spot
    (hB : IsPreBrownianReal B μ) (x₀ θ σ : ℝ) {κ : ℝ} (hκ : 0 < κ) (T : ℝ≥0) :
    ∫ ω, Real.exp (vasicekSDEMean x₀ θ κ (T : ℝ)
        + σ * (wienerIntegralLp B hB T (ouKernelLp κ T) ω)) ∂μ
      = schwartzFuturesPrice x₀ θ κ σ T ∧
    schwartzFuturesPrice x₀ θ κ σ T
      = Real.exp (vasicekSDEMean x₀ θ κ T + vasicekSDEVariance σ κ T / 2) :=
  ⟨MathFinLib.schwartzFuturesPrice_eq_integral hB x₀ θ σ hκ.ne' T,
    MathFinLib.schwartzFuturesPrice_eq_formula x₀ θ σ hκ.ne' T.coe_nonneg⟩

end
end S_mf_schwartz_futures_price

namespace S_mf_ar1_ou_one_step_residual
section

open MeasureTheory ProbabilityTheory
open scoped NNReal
open MathFinLib

/-- **One OU step is an AR(1) step.** The residual `(r_Δt − θ) − φ·(r₀ − θ)`, `φ = e^{−kΔt}`, is
`N(0, vasicekSDEVariance σ k Δt)`, and `ouSigmaSqFromVar` applied to its variance returns `σ²`
for `Δt > 0`. Re-exports `MathFinLib.ouStepResidual_hasLaw` and
`MathFinLib.ouSigmaSqFromVar_variance_ouStepResidual`. -/
theorem ou_one_step_is_ar1
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ) (r₀ θ σ : ℝ) {k : ℝ} (hk : 0 < k)
    {Δt : ℝ≥0} (hΔt : 0 < (Δt : ℝ)) :
    HasLaw (ouStepResidual hB r₀ θ σ k Δt)
        (gaussianReal 0 (vasicekSDEVariance σ k Δt).toNNReal) μ ∧
      ouSigmaSqFromVar k (Var[ouStepResidual hB r₀ θ σ k Δt; μ]) Δt = σ ^ 2 :=
  ⟨ouStepResidual_hasLaw hB r₀ θ σ hk Δt,
    ouSigmaSqFromVar_variance_ouStepResidual hB r₀ θ σ hk hΔt⟩

end
end S_mf_ar1_ou_one_step_residual

namespace S_mf_schwartz_smith_two_factor
section

open MeasureTheory ProbabilityTheory Real MathFinLib
open scoped NNReal
open WienerIntegralL2

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B₁ B₂ : ℝ≥0 → Ω → ℝ}

/-- Schwartz-Smith log-spot law, covariance and expected spot; the deviation is the OU
integral `HullWhite.shortRate` at zero forcing (the kernel-form projection of the
one-factor Schwartz law), and the equilibrium level the drifted two-Brownian sum; the
covariance and the law's variance are written through `vasicekBondB κ t = (1 − e^{−κt})/κ`.
The last two conjuncts identify the pricing measure and the price of spot delivery. -/
theorem schwartz_smith_log_spot_law
    (hB₁ : IsPreBrownianReal B₁ μ) (hB₂ : IsPreBrownianReal B₂ μ)
    (h₁m : ∀ s, Measurable (B₁ s)) (h₂m : ∀ s, Measurable (B₂ s))
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) μ)
    {κ σ₁ σ₂ x₀ ξ₀ ν ρ : ℝ} (hκ : 0 < κ) (hρ : ρ ^ 2 ≤ 1) (t : ℝ≥0) :
    HasLaw (schwartzSmithChi hB₁ κ σ₁ x₀ t)
      (gaussianReal (x₀ * Real.exp (-(κ * (t : ℝ))))
        (vasicekSDEVariance σ₁ κ (t : ℝ)).toNNReal) μ ∧
    HasLaw (schwartzSmithLogSpot hB₁ hB₂ κ σ₁ x₀ ξ₀ ν ρ σ₂ t)
      (gaussianReal (x₀ * Real.exp (-(κ * (t : ℝ))) + (ξ₀ + ν * (t : ℝ)))
        ((vasicekSDEVariance σ₁ κ (t : ℝ)
            + 2 * (ρ * σ₁ * σ₂ * vasicekBondB κ (t : ℝ))
            + σ₂ ^ 2 * (t : ℝ)).toNNReal)) μ ∧
    cov[schwartzSmithChi hB₁ κ σ₁ x₀ t, schwartzSmithXi hB₁ hB₂ ξ₀ ν ρ σ₂ t; μ]
      = ρ * σ₁ * σ₂ * vasicekBondB κ (t : ℝ) ∧
    ∫ ω, Real.exp (schwartzSmithLogSpot hB₁ hB₂ κ σ₁ x₀ ξ₀ ν ρ σ₂ t ω) ∂μ
      = Real.exp (x₀ * Real.exp (-(κ * (t : ℝ))) + (ξ₀ + ν * (t : ℝ))
        + schwartzSmithTotalVariance κ σ₁ σ₂ ρ t / 2) ∧
    (schwartzSmithMarket κ σ₁ σ₂ x₀ ξ₀ ν ρ t).IsPricingMeasure t
      (gaussianReal (schwartzSmithLogSpotMean κ x₀ ξ₀ ν (t : ℝ))
        (schwartzSmithTotalVariance κ σ₁ σ₂ ρ t).toNNReal) ∧
    (schwartzSmithMarket κ σ₁ σ₂ x₀ ξ₀ ν ρ t).price
      (gaussianReal (schwartzSmithLogSpotMean κ x₀ ξ₀ ν (t : ℝ))
        (schwartzSmithTotalVariance κ σ₁ σ₂ ρ t).toNNReal)
      (.pay t (.obs () t)) = schwartzSmithSpotMean κ σ₁ σ₂ x₀ ξ₀ ν ρ t :=
  ⟨schwartzSmithChi_hasLaw hB₁ hκ.ne' t, schwartzSmithLogSpot_hasLaw hB₁ hB₂ h₁m h₂m hind hκ.ne' hρ t,
    schwartzSmithChiXi_covariance hB₁ hB₂ h₁m h₂m hind hκ.ne' hρ t,
    schwartzSmithExpectedSpot hB₁ hB₂ h₁m h₂m hind hκ.ne' hρ t,
    schwartzSmithMarket_isPricingMeasure κ σ₁ σ₂ x₀ ξ₀ ν ρ hκ.ne' hρ t,
    schwartzSmithFuturesPrice_eq_spotMean κ σ₁ σ₂ x₀ ξ₀ ν ρ hκ.ne' hρ t⟩

end
end S_mf_schwartz_smith_two_factor

namespace S_mf_log_price_futures_calibration
section

open MeasureTheory ProbabilityTheory Real MathFinLib
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}

/-- The time-dependent-level log price reprices the futures curve: the expected spot
and the T-forward-measure mean at the constant bank account e^{ρT} both equal exp(L T). -/
theorem log_price_reprices_futures_curve
    (hB : IsPreBrownianReal B μ) (L : ℝ → ℝ) (hL : ContDiff ℝ 1 L) (a s ρ : ℝ)
    (ha : 0 < a) (𝕋 : ℝ≥0) :
    (∫ ω, Real.exp (HullWhite.shortRate hB (levelTheta L a s) a s (L 0) 𝕋 ω) ∂μ
        = Real.exp (L 𝕋)) ∧
    (∫ ω, Real.exp (HullWhite.shortRate hB (levelTheta L a s) a s (L 0) 𝕋 ω)
        ∂(forwardMeasure μ (fun _ ↦ Real.exp (ρ * (𝕋 : ℝ)))) = Real.exp (L 𝕋)) :=
  ⟨expectedSpot_eq_futures hB L hL a s ha 𝕋,
   futures_repriced_by_forwardMeasure hB L hL a s ρ ha 𝕋⟩

end
end S_mf_log_price_futures_calibration

namespace S_mf_sabr_absorbed_exists_unique
section

open MeasureTheory
open MathFinLib.SABR MathFinLib.FilteredIto.CommonNoise
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal

theorem sabr_absorbed_exists_unique {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {Z Z' : ℝ≥0 → Ω → ℝ} {β ρ f₀ : ℝ}
    (h : IsBrownianFamily ![Z, Z'] ℱ μ) (hZc : ∀ ω, Continuous fun t ↦ Z t ω)
    (hZc' : ∀ ω, Continuous fun t ↦ Z' t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hβ : 0 ≤ β) (hβ1 : β < 1) (hρ : |ρ| ≤ 1) (ν α : ℝ) (hf₀ : 0 < f₀) (T : ℝ≥0) :
    (∃ F, IsAbsorbedSABR h hZc hβ hρ ν α f₀ T F) ∧
    ∀ F G, IsAbsorbedSABR h hZc hβ hρ ν α f₀ T F → IsAbsorbedSABR h hZc hβ hρ ν α f₀ T G →
      ∀ᵐ ω ∂μ, ∀ t ≤ T, F t ω = G t ω :=
  ⟨exists_isAbsorbedSABR h hZc hZc' h0 hβ hβ1 hρ ν α hf₀ T,
    fun _ _ hF hG ↦ MathFinLib.SABR.IsAbsorbedSABR.ae_eq hF hG hZc' hβ1 hf₀⟩

end
end S_mf_sabr_absorbed_exists_unique

namespace S_mf_sabr_absorbed_right_tail
section

open MeasureTheory Filter Asymptotics
open MathFinLib.SABR MathFinLib.FilteredIto.CommonNoise
open scoped NNReal

theorem sabr_absorbed_right_tail {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {Z Z' F : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    {β ν ρ α f₀ : ℝ} (h : IsBrownianFamily ![Z, Z'] ℱ μ)
    (hZc : ∀ ω, Continuous fun t ↦ Z t ω) (hZc' : ∀ ω, Continuous fun t ↦ Z' t ω)
    (hβ : 0 < β) (hβ1 : β < 1) (hρ1 : -1 < ρ) (hρ0 : ρ ≤ 0) (hν : 0 < ν) (hα : 0 < α)
    (hf₀ : 0 < f₀) (hT : 0 < T)
    (hF : IsAbsorbedSABR h hZc hβ.le (abs_le.2 ⟨hρ1.le, by linarith⟩ : |ρ| ≤ 1) ν α f₀ T F) :
    (fun k : ℝ ↦ -Real.log (μ.real {ω | f₀ * Real.exp k ≤ F T ω})
        - ((1 - β) ^ 2 / (2 * ν ^ 2 * T * (1 - ρ ^ 2)) * k ^ 2
          + √(2 * β) * (1 - β) * |ρ| / (ν * (1 - ρ ^ 2) * √T) * k ^ (3 / 2 : ℝ)))
      =o[atTop] (fun k ↦ k ^ (3 / 2 : ℝ)) ∧
    (fun k : ℝ ↦ -Real.log (μ.real {ω | f₀ * Real.exp k < F T ω})
        - ((1 - β) ^ 2 / (2 * ν ^ 2 * T * (1 - ρ ^ 2)) * k ^ 2
          + √(2 * β) * (1 - β) * |ρ| / (ν * (1 - ρ ^ 2) * √T) * k ^ (3 / 2 : ℝ)))
      =o[atTop] (fun k ↦ k ^ (3 / 2 : ℝ)) :=
  ⟨sabr_right_tail_ge h hZc hZc' hβ hβ1 hρ1 hρ0 hν hα hf₀ hT hF,
    sabr_right_tail h hZc hZc' hβ hβ1 hρ1 hρ0 hν hα hf₀ hT hF⟩

end
end S_mf_sabr_absorbed_right_tail

namespace S_mf_cev_european_call
section

open MeasureTheory ProbabilityTheory MathFinLib MathFinLib.Contracts MathFinLib.CEV
open MathFinLib.FilteredIto
open scoped NNReal

theorem cev_call_price {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {W S : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    {β r σ s₀ K k : ℝ} {hW : IsFilteredPreBrownian W ℱ μ} {hβ : 0 ≤ β}
    (h : IsAbsorbedCEV hW hβ r σ s₀ T S) (hWc : ∀ ω, Continuous fun t ↦ W t ω) (hβ1 : β < 1)
    (hσ : σ ≠ 0) (hs₀ : 0 < s₀) (hT : 0 < T) (hK : 0 ≤ K) (hr : r ≠ 0) {x y : ℝ≥0}
    (hk : k = r / (σ ^ 2 * (1 - β) * (Real.exp (2 * r * (1 - β) * T) - 1)))
    (hx : x = k * s₀ ^ (2 * (1 - β)) * Real.exp (2 * r * (1 - β) * T))
    (hy : y = k * K ^ (2 * (1 - β))) :
    (market h).IsPricingMeasure T μ ∧
    (market h).price μ (europeanCall K T)
      = s₀ * (1 - cdf (noncentralChiSquaredMeasure (2 + 1 / (1 - β)) (2 * x)) (2 * y))
        - K * Real.exp (-r * T)
          * cdf (noncentralChiSquaredMeasure (1 / (1 - β)) (2 * y)) (2 * x) :=
  ⟨isPricingMeasure_market h hWc hβ1 hσ hs₀ hT,
    price_europeanCall_of_rate_ne_zero h hWc hβ1 hσ hs₀ hT hK hr hk hx hy⟩

/-- The model exists: the hypotheses can be met. -/
theorem cev_exists {β s₀ : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1) (r σ : ℝ) (hs₀ : 0 < s₀) (T : ℝ≥0) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℝ≥0 mΩ) (W S : ℝ≥0 → Ω → ℝ) (hW : IsFilteredPreBrownian W ℱ μ),
      (∀ ω, Continuous fun t ↦ W t ω) ∧ IsAbsorbedCEV hW hβ r σ s₀ T S :=
  exists_space_isAbsorbedCEV hβ hβ1 r σ hs₀ T

/-- For `0 < β` the process solves the equation at all times, past its first zero. -/
theorem cev_equation_all {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {W S : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    {β r σ s₀ : ℝ} {hW : IsFilteredPreBrownian W ℱ μ} {hβ : 0 ≤ β}
    (h : IsAbsorbedCEV hW hβ r σ s₀ T S) (hβ0 : 0 < β) (hWc : ∀ ω, Continuous fun t ↦ W t ω) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, S t ω = s₀ + MathFinLib.AdaptedDrift.driftPath (fun s ω ↦ r * S s ω) t ω
      + MathFinLib.FilteredIto.LocalIto.localItoMod hW
        (pathwiseSquareIntegrable_cev (T := T) hβ σ h.adapted h.continuous) t ω :=
  h.equation_all hβ0 hWc

/-- The absorbed SABR forward without volatility of volatility is the CEV process at rate zero. -/
theorem cev_of_sabr_without_volvol {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {Z Z' F : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    {β ρ α f₀ : ℝ} {h : MathFinLib.FilteredIto.CommonNoise.IsBrownianFamily ![Z, Z'] ℱ μ}
    {hZc : ∀ ω, Continuous fun t ↦ Z t ω} {hβ : 0 ≤ β} {hρ : |ρ| ≤ 1} :
    MathFinLib.SABR.IsAbsorbedSABR h hZc hβ hρ 0 α f₀ T F
      ↔ IsAbsorbedCEV (h.correlated_brownian hρ) hβ 0 α f₀ T F :=
  isAbsorbedSABR_zero_iff_isAbsorbedCEV

end
end S_mf_cev_european_call

namespace S_gir_thm_9_1_7
section

open MathFinLib.FilteredIto.CommonIntegral (itoIntegralCLM)
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT)

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open MathFinLib MathFinLib.ItoIntegralL2

/-- Theorem 9.1.7 (Novikov), unit mean of the Doléans exponential at the horizon. For a predictable
    `θ` (for a filtration `𝓕` relative to which `B` is a Brownian motion) whose slices `θ_·(ω)²` are almost surely
    integrable on `(0, T]` and with `E[exp(½∫₀ᵀ θ² ds)] < ∞`, `θ` has a class `φ` in
    `L²((0,T] × Ω)` and the Doléans exponential of its `L²` Itô integral has unit mean,
    `E[exp(−∫₀ᵀ θ dB − ½∫₀ᵀ θ² ds)] = 1`. The martingale property of `t ↦ Z_t` is not part of this
    statement. -/
theorem novikov_unit_mean
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} (hB : IsFilteredPreBrownian B ℱ μ)
    (T : ℝ≥0) {θ : ℝ≥0 → Ω → ℝ}
    (hpred : IsStronglyPredictable ℱ θ)
    (hslice : ∀ᵐ ω ∂μ,
      Integrable (fun s => θ s ω ^ 2) (timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) T)))
    (hNov : ∫⁻ ω, ENNReal.ofReal (Real.exp (2⁻¹ *
      ∫ s in Set.Ioc (0 : ℝ≥0) T, θ s ω ^ 2 ∂timeMeasure)) ∂μ ≠ ⊤) :
    ∃ φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ),
      φ =ᵐ[trimMeasureT (μ := μ) T ℱ] Function.uncurry θ ∧
        ∫ ω, Real.exp (-(⇑(itoIntegralCLM hB T φ) ω)
          - 2⁻¹ * ∫ s in Set.Ioc (0 : ℝ≥0) T, θ s ω ^ 2 ∂timeMeasure) ∂μ = 1 :=
  exists_integral_contDoleansExp_eq_one_of_novikov hB T hpred hslice hNov

end
end S_gir_thm_9_1_7

namespace S_gir_change_of_measure_engine
section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- **Bayes change-of-measure martingale engine** (Girsanov's abstract kernel). Let `Z` and `M`
    be `P`-martingales with `Z_T ≥ 0`, `D` adapted, and `Z · D` equal to `M` almost everywhere up
    to `T`. Then `D` frozen at `T` is a martingale under `Q = P.withDensity Z_T`. -/
theorem change_of_measure_martingale
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [SigmaFiniteFiltration P 𝓕]
    {Z D M : ℝ≥0 → Ω → ℝ} (T : ℝ≥0)
    (hZmeasT : Measurable (Z T)) (hZpos : ∀ ω, 0 ≤ Z T ω)
    (hDsm : ∀ u, StronglyMeasurable[𝓕 u] (D u))
    (hZ : Martingale Z 𝓕 P) (hM : Martingale M 𝓕 P)
    (hZDM : ∀ u, u ≤ T → (fun ω => Z u ω * D u ω) =ᵐ[P] M u)
    (hmix : ∀ u, u ≤ T → Integrable (fun ω => D u ω * Z T ω) P) :
    Martingale (fun t => D (min t T)) 𝓕 (P.withDensity fun ω => ENNReal.ofReal (Z T ω)) :=
  MathFinLib.martingale_min_withDensity_of_ae_martingale T hZmeasT hZpos hDsm hZ hM hZDM hmix

end
end S_gir_change_of_measure_engine

namespace S_cm_prop_4_3_6
section

open MeasureTheory ProbabilityTheory
open MathFinLib

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Proposition 4.3.6: for a right-continuous filtration, the hitting time of an open set by an
adapted process with continuous paths is a stopping time. The library theorem asks only for
right-continuous paths. -/
theorem hitting_time_open_is_stopping_time
    {β : Type*} [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β]
    {𝓕 : Filtration ℝ mΩ} [𝓕.IsRightContinuous]
    {X : ℝ → Ω → β} {A : Set β}
    (hX_cont : ∀ ω, Continuous (fun t => X t ω)) (hX_adapted : Adapted 𝓕 X)
    (hA_open : IsOpen A) :
    IsStoppingTime 𝓕 (hittingAfter X A 0) :=
  isStoppingTime_hittingAfter_of_open hX_adapted (fun ω => (hX_cont ω).isRightContinuous) hA_open 0

end
end S_cm_prop_4_3_6

namespace S_mf_contract_bond_price_vasicek
section

open MeasureTheory ProbabilityTheory
open scoped NNReal
open MathFinLib MathFinLib.Contracts

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The Vasicek bond price at `t`: `bondPrice` is `A(T − t)·exp(−B(T − t)·r_t)` almost surely. -/
theorem bondPrice_vasicek' {μ : Measure Ω} [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B μ) (hBm : ∀ s, Measurable (B s))
    (r₀ θ σ : ℝ) {κ : ℝ} (hκ : 0 < κ) {t T : ℝ≥0} (htT : t ≤ T) :
    bondPrice μ (Filtration.natural B fun s ↦ (hBm s).stronglyMeasurable)
        (shortRateDiscount (vasicekIntegratedRate hB r₀ θ σ hκ)) t T
      =ᵐ[μ] fun ω ↦ vasicekBondA θ σ κ ((T - t : ℝ≥0) : ℝ)
        * Real.exp (-(vasicekBondB κ ((T - t : ℝ≥0) : ℝ)
          * (vasicekSDEMean r₀ θ κ t + vasicekDiffusionTerm hB κ σ t ω))) :=
  MathFinLib.Contracts.bondPrice_vasicek hB hBm r₀ θ σ hκ htT

end
end S_mf_contract_bond_price_vasicek

namespace S_mf_contract_bond_price_hullwhite
section

open MeasureTheory ProbabilityTheory
open scoped NNReal
open MathFinLib MathFinLib.Contracts

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The Hull–White bond price at `t`: `bondPrice` is `A_t(T − t)·exp(−B(T − t)·r_t)` a.s. -/
theorem bondPrice_hullWhite' {μ : Measure Ω} [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B μ) (hBm : ∀ s, Measurable (B s)) {θ : ℝ → ℝ}
    (hθ : Continuous θ) (κ σ r₀ : ℝ) (hκ : 0 < κ) {t T : ℝ≥0} (htT : t ≤ T) :
    bondPrice μ (Filtration.natural B fun s ↦ (hBm s).stronglyMeasurable)
        (shortRateDiscount (HullWhite.integratedRate hB θ κ σ r₀ hκ)) t T
      =ᵐ[μ] fun ω ↦ HullWhite.bondA (fun s ↦ θ ((t : ℝ) + s)) σ κ ((T - t : ℝ≥0) : ℝ)
        * Real.exp (-(vasicekBondB κ ((T - t : ℝ≥0) : ℝ)
          * HullWhite.shortRate hB θ κ σ r₀ t ω)) :=
  MathFinLib.Contracts.bondPrice_hullWhite hB hBm hθ κ σ r₀ hκ htT

end
end S_mf_contract_bond_price_hullwhite

namespace S_mf_vasicek_sde_terminal_gaussian
section

open MeasureTheory ProbabilityTheory
open scoped NNReal
open MathFinLib MathFinLib.WienerIntegralL2

theorem vasicek_sde_terminal_gaussian
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)
    (r₀ θ σ : ℝ) {κ : ℝ} (hκ : 0 < κ) (T : ℝ≥0) :
    HasLaw (fun ω => vasicekSDEMean r₀ θ κ (T : ℝ)
        + σ * (wienerIntegralLp B hB T (ouKernelLp κ T) ω))
      (gaussianReal (vasicekSDEMean r₀ θ κ (T : ℝ))
        (vasicekSDEVariance σ κ (T : ℝ)).toNNReal) μ :=
  MathFinLib.vasicekShortRate_hasLaw_gaussian hB r₀ θ σ hκ.ne' T

end
end S_mf_vasicek_sde_terminal_gaussian

namespace S_mf_cir_squared_ou_mean
section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MathFinLib
open _root_.MathFinLib.CIRSquaredOU

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {B1 B2 : ℝ≥0 → Ω → ℝ}

/-- The mean of the sum of two squared OU fluctuations, the Feller-borderline CIR mean. -/
theorem cir_squared_ou_mean (hB1 : IsPreBrownianReal B1 μ)
    (hB2 : IsPreBrownianReal B2 μ) {k : ℝ} (hk : 0 < k) (s x10 x20 : ℝ)
    (t : ℝ≥0) :
    ∫ ω, cirVariance hB1 hB2 k s x10 x20 t ω ∂μ
      = cirTheta s k * (1 - Real.exp (-(k * (t : ℝ))))
        + (x10 ^ 2 + x20 ^ 2) * Real.exp (-(k * (t : ℝ))) :=
  MathFinLib.CIRSquaredOU.cirVariance_mean hB1 hB2 hk s x10 x20 t

end MathFinLib

end
end S_mf_cir_squared_ou_mean

namespace S_mf_ou_hermite_modes_decay
section

open MeasureTheory ProbabilityTheory
open scoped NNReal
open MathFinLib MathFinLib.OUSpectral MathFinLib.WienerIntegralL2

/-- **All OU Hermite modes decay at their eigenvalues under the Vasicek law.** For
`κ > 0`, `s ≠ 0`, `2κs² = σ²` and any degree `n`, `𝔼[q_n(r_T − θ)] = e^{−nκT}·q_n(r₀ − θ)` with
`q_n = scaledHermite s n`. Re-exports `MathFinLib.integral_scaledHermite_vasicekShortRate`. -/
theorem ou_hermite_modes_decay_vasicek
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ) (r₀ θ σ : ℝ) {κ : ℝ} (hκ : 0 < κ)
    (T : ℝ≥0) {s : ℝ} (hs : s ≠ 0) (h : 2 * κ * s ^ 2 = σ ^ 2) (n : ℕ) :
    ∫ ω, (scaledHermite s n).eval
        (vasicekSDEMean r₀ θ κ T + σ * wienerIntegralLp B hB T (ouKernelLp κ T) ω - θ)
        ∂μ
      = Real.exp (-(n * κ * T)) * (scaledHermite s n).eval (r₀ - θ) :=
  integral_scaledHermite_vasicekShortRate hB r₀ θ σ hκ T hs h n

end
end S_mf_ou_hermite_modes_decay

namespace S_mf_vasicek_girsanov_short_rate_law
section

open MeasureTheory ProbabilityTheory
open scoped NNReal
open MathFinLib MathFinLib.WienerIntegralL2

/-- **Vasicek `r_T` under the Girsanov measure**: `r_T ~ N(mean_θ − λσ·B(T), var)` under
`Q_λ = μ.withDensity(exp(−λB_T − λ²T/2))`. -/
theorem vasicek_short_rate_law_girsanov
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)
    (r₀ θ σ lam : ℝ) {κ : ℝ} (hκ : 0 < κ) (T : ℝ≥0) :
    HasLaw (fun ω ↦ vasicekSDEMean r₀ θ κ T
        + σ * wienerIntegralLp B hB T (ouKernelLp κ T) ω)
      (gaussianReal (vasicekSDEMean r₀ θ κ T - lam * σ * vasicekBondB κ T)
        (vasicekSDEVariance σ κ T).toNNReal)
      (μ.withDensity fun ω ↦ ENNReal.ofReal (Real.exp (-lam * B T ω - lam ^ 2 * (T : ℝ) / 2))) :=
  vasicekShortRate_hasLaw_girsanov hB r₀ θ σ lam hκ.ne' T

end
end S_mf_vasicek_girsanov_short_rate_law

namespace S_mf_hull_white_futures_forward_gap
section

open MeasureTheory ProbabilityTheory
open scoped NNReal
open MathFinLib MathFinLib.WienerIntegralL2

/-- **The futures–forward gap of the Hull–White short rate**:
`𝔼[r_S] − 𝔼^{Q^S}[r_S] = σ²B(S)²/2`. -/
theorem hull_white_futures_forward_gap
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)
    (θ : ℝ → ℝ) (κ σ r₀ : ℝ) (hκ : 0 < κ) (S : ℝ≥0) :
    ∫ ω, HullWhite.shortRate hB θ κ σ r₀ S ω ∂μ
        - ∫ ω, HullWhite.shortRate hB θ κ σ r₀ S ω
            ∂(forwardMeasure μ fun ω ↦ Real.exp (HullWhite.integratedRate hB θ κ σ r₀ hκ S ω))
      = σ ^ 2 * vasicekBondB κ S ^ 2 / 2 :=
  HullWhite.integral_shortRate_sub_forwardMeasure hB θ κ σ r₀ hκ S

end
end S_mf_hull_white_futures_forward_gap

namespace S_mf_hull_white_forward_measure_short_rate
section

open MeasureTheory ProbabilityTheory
open scoped NNReal
open MathFinLib MathFinLib.WienerIntegralL2

/-- **The forward curve is the `S`-forward mean of the calibrated Hull–White short rate**. -/
theorem hull_white_forward_measure_short_rate_mean
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)
    (f0 : ℝ → ℝ) (hf0 : ContDiff ℝ 1 f0) (κ σ : ℝ) (hκ : 0 < κ) (S : ℝ≥0) :
    ∫ ω, HullWhite.shortRate hB (HullWhite.theta f0 κ σ) κ σ (f0 0) S ω
        ∂(forwardMeasure μ fun ω ↦ Real.exp
          (HullWhite.integratedRate hB (HullWhite.theta f0 κ σ) κ σ (f0 0) hκ S ω))
      = f0 S :=
  HullWhite.forwardMeasure_shortRate_mean_eq_forwardCurve hB f0 hf0 κ σ hκ S

end
end S_mf_hull_white_forward_measure_short_rate

namespace S_mf_inflation_hw_reconstitution_normaliser
section

open MeasureTheory ProbabilityTheory
open scoped NNReal
open MathFinLib MathFinLib.WienerIntegralL2

/-- **The reconstitution deterministic normalises the factor under the forward measure**. -/
theorem hw_reconstitution_normaliser
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)
    (f0 : ℝ → ℝ) (hf0 : ContDiff ℝ 1 f0) (κ σ : ℝ) (hκ : 0 < κ) (S : ℝ≥0) (b : ℝ) :
    ∫ ω, Real.exp (Inflation.Convexity.hwD b (vasicekSDEVariance σ κ S)
        - b * (HullWhite.shortRate hB (HullWhite.theta f0 κ σ) κ σ (f0 0) S ω - f0 S))
      ∂(forwardMeasure μ fun ω ↦ Real.exp
          (HullWhite.integratedRate hB (HullWhite.theta f0 κ σ) κ σ (f0 0) hκ S ω)) = 1 :=
  Inflation.Convexity.integral_exp_hwD_forwardMeasure hB f0 hf0 κ σ hκ S b

end
end S_mf_inflation_hw_reconstitution_normaliser

namespace S_mf_vasicek_bond_price_at_t
section

open MeasureTheory ProbabilityTheory
open scoped NNReal
open MathFinLib MathFinLib.WienerIntegralL2

/-- **The Vasicek bond price at time `t`**: the conditional mean of the discount factor given
the past is `exp(−∫₀ᵗ r)·A(T − t)·exp(−B(T − t)·r_t)`. -/
theorem vasicek_bond_price_cond_exp
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ) (hBm : ∀ s, Measurable (B s))
    (r₀ θ σ : ℝ) {κ : ℝ} (hκ : 0 < κ) {t T : ℝ≥0} (htT : t ≤ T) :
    μ[fun ω ↦ Real.exp (-vasicekIntegratedRate hB r₀ θ σ hκ T ω)
        | Filtration.natural B (fun s ↦ (hBm s).stronglyMeasurable) t]
      =ᵐ[μ] fun ω ↦ Real.exp (-vasicekIntegratedRate hB r₀ θ σ hκ t ω)
        * (vasicekBondA θ σ κ ((T - t : ℝ≥0) : ℝ)
          * Real.exp (-(vasicekBondB κ ((T - t : ℝ≥0) : ℝ)
            * (vasicekSDEMean r₀ θ κ t + vasicekDiffusionTerm hB κ σ t ω)))) :=
  MathFinLib.vasicekBondPrice_condExp hB hBm r₀ θ σ hκ htT

end
end S_mf_vasicek_bond_price_at_t

namespace S_mf_hullwhite_bond_price_at_t
section

open MeasureTheory ProbabilityTheory
open scoped NNReal
open MathFinLib MathFinLib.WienerIntegralL2

/-- **The Hull–White bond price at time `t`**: the conditional mean of the discount factor given
the past is `exp(−∫₀ᵗ r)·A_t(T − t)·exp(−B(T − t)·r_t)`. -/
theorem hullWhite_bond_price_cond_exp
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ) (hBm : ∀ s, Measurable (B s))
    {θ : ℝ → ℝ} (hθ : Continuous θ) (κ σ r₀ : ℝ) (hκ : 0 < κ) {t T : ℝ≥0} (htT : t ≤ T) :
    μ[fun ω ↦ Real.exp (-HullWhite.integratedRate hB θ κ σ r₀ hκ T ω)
        | Filtration.natural B (fun s ↦ (hBm s).stronglyMeasurable) t]
      =ᵐ[μ] fun ω ↦ Real.exp (-HullWhite.integratedRate hB θ κ σ r₀ hκ t ω)
        * (HullWhite.bondA (fun s ↦ θ ((t : ℝ) + s)) σ κ ((T - t : ℝ≥0) : ℝ)
          * Real.exp (-(vasicekBondB κ ((T - t : ℝ≥0) : ℝ)
            * HullWhite.shortRate hB θ κ σ r₀ t ω))) :=
  MathFinLib.HullWhite.integratedRate_condExp hB hBm hθ κ σ r₀ hκ htT

end
end S_mf_hullwhite_bond_price_at_t

namespace S_mf_vasicek_ou_semigroup
section

open MeasureTheory ProbabilityTheory MathFinLib MathFinLib.OUSemigroup WienerIntegralL2
open scoped NNReal

/-- The Vasicek short rate carries the OU semigroup: `𝔼[f(r_T − θ)] = P_T f(r₀ − θ)` for
continuous `f`, and the OU terminal variance is the Vasicek SDE variance. -/
theorem vasicek_ou_semigroup {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ) (r₀ θ : ℝ)
    {σ κ : ℝ} (hσ : σ ≠ 0) (hκ : 0 < κ) {T : ℝ≥0} (hT : 0 < (T : ℝ)) {f : ℝ → ℝ}
    (hfc : Continuous f) :
    ∫ ω, f (vasicekSDEMean r₀ θ κ T
        + σ * wienerIntegralLp B hB T (ouKernelLp κ T) ω - θ) ∂μ
      = ouSemigroup f σ κ T (r₀ - θ) ∧
    ouVar σ κ T = vasicekSDEVariance σ κ T :=
  ⟨MathFinLib.OUSemigroup.integral_vasicekShortRate_eq_ouSemigroup hB r₀ θ hσ hκ hT hfc,
    MathFinLib.OUSemigroup.ouVar_eq_vasicekSDEVariance σ κ T⟩

end
end S_mf_vasicek_ou_semigroup

namespace S_sc_thm_6_1_1
section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

/-- Theorem 6.1.1 (quadratic variation of Brownian motion): along the uniform partitions of
`[0, T]` the sums of squared increments converge to `T` in mean square and in measure. -/
theorem brownian_quadratic_variation
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t)) (T : ℝ≥0) :
    Tendsto (fun n : ℕ => ∫ ω, (∑ k ∈ Finset.range n,
        (B (MathFinLib.unifPart T n (k + 1)) ω - B (MathFinLib.unifPart T n k) ω) ^ 2
          - (T : ℝ)) ^ 2 ∂μ) atTop (𝓝 0) ∧
      TendstoInMeasure μ
        (fun n ω => ∑ k ∈ Finset.range n,
          (B (MathFinLib.unifPart T n (k + 1)) ω - B (MathFinLib.unifPart T n k) ω) ^ 2)
        atTop (fun _ => (T : ℝ)) :=
  ⟨MathFinLib.QuadraticVariationL2.tendsto_qv hB hBmeas T,
    MathFinLib.QuadraticVariationL2.tendstoInMeasure_qv hB hBmeas T⟩

end
end S_sc_thm_6_1_1

namespace S_sc_sde_flow_derivative
section

open MeasureTheory ProbabilityTheory MathFinLib
open MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonNoise
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal

theorem sde_flow_derivative
    {Ω ι J : Type*} [Fintype ι] [Fintype J] [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    {B : J → ℝ≥0 → Ω → ℝ} (hB : IsBrownianFamily B ℱ μ) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    {b : ℝ≥0 → (ι → ℝ) → ι → ℝ} {σ : ℝ≥0 → (ι → ℝ) → ι → J → ℝ}
    (hb : Measurable (Function.uncurry b)) (hσ : Measurable (Function.uncurry σ))
    (hb2 : ∀ t, ContDiff ℝ 2 (b t)) (hσ2 : ∀ t, ContDiff ℝ 2 (σ t))
    (hz : ∀ T, ∃ K : ℝ, ∀ t ≤ T, ‖b t 0‖ ≤ K ∧ ‖σ t 0‖ ≤ K)
    (h1 : ∀ T, ∃ K : ℝ, ∀ t ≤ T, ∀ x, ‖fderiv ℝ (b t) x‖ ≤ K ∧ ‖fderiv ℝ (σ t) x‖ ≤ K)
    (h2 : ∀ T, ∃ K : ℝ, ∀ t ≤ T, ∀ x,
      ‖fderiv ℝ (fderiv ℝ (b t)) x‖ ≤ K ∧ ‖fderiv ℝ (fderiv ℝ (σ t)) x‖ ≤ K) :
    ∃ X Y Z, IsSDEFlow hB b σ X ∧ IsTangentFlow hB b σ X Y ∧ IsSecondTangentFlow hB b σ X Y Z ∧
      (∀ ω, Continuous fun x ↦ Y x ω) ∧
      (∀ ω x t, HasFDerivAt (fun y ↦ X y ω t) (Y x ω t) x) ∧
      (∀ p : ℝ, 0 < p → ∀ T x, HasLpFDerivAt μ p T X (Y x) x ∧ HasLpFDerivAt μ p T Y (Z x) x) ∧
      (∀ p : ℝ, 0 < p → ∀ T, ∃ M : ℝ≥0, ∀ x, ∫⁻ ω, runningSup (fun t ↦ Y x ω t) T ^ p ∂μ ≤ M) ∧
      (∀ x h k, ∀ᵐ ω ∂μ, ∀ t, Z x ω t h k = Z x ω t k h) ∧
      ∃ hL : IsLipschitzCoeff b σ, ∀ (g : (ι → ℝ) → ℝ) (L : ℝ≥0), Differentiable ℝ g → LipschitzWith L g →
        ∀ t x, HasFDerivAt (fun y ↦ ∫ z, g z ∂transitionKernel hL 0 t y)
          (∫ ω, (fderiv ℝ g (X x ω t)).comp (Y x ω t) ∂μ) x := by
  have hc := isTwiceDifferentiableCoeff_of_contDiff hb hσ hb2 hσ2 hz h1 h2
  obtain ⟨X, Y, Z, hX, hY, hZ, hYc, hd, hp⟩ :=
    IsTwiceDifferentiableCoeff.exists_isSDEFlow_isTangentFlow_isSecondTangentFlow hc h0 hB hBc
  refine ⟨X, Y, Z, hX, hY, hZ, hYc, hd, hp, fun p h T ↦
    IsTangentFlow.exists_lintegral_runningSup_rpow_le hY hBc hc.isLipschitzCoeff h T,
    fun x h k ↦ hZ.ae_forall_apply_comm hc hBc x h k, hc.isLipschitzCoeff, fun g L hg hgL t x ↦ ?_⟩
  have hY0 : IsTangentFlow hB (fun t ↦ b (0 + t)) (fun t ↦ σ (0 + t)) X Y := by
    simpa only [zero_add] using hY
  have hX0 : ∀ y, SolvesSDE hB (fun t ↦ b (0 + t)) (fun t ↦ σ (0 + t)) (X y) := fun y ↦ by
    simpa only [zero_add] using hX.solves y
  simpa only [tsub_zero] using hY0.hasFDerivAt_integral_transitionKernel hX0
    (fun y ↦ ae_of_all _ fun ω ↦ hX.start y ω) hc.toIsDifferentiableCoeff hBc hg hgL t x

end
end S_sc_sde_flow_derivative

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
    ∃ X Y : ℝ → Ω → C(ℝ≥0, ℝ),
      (∀ x T, IsScalarSDESolution hB b σ T (fun _ ↦ x) fun t ω ↦ X x ω t) ∧
      (∀ x ω, X x ω 0 = x) ∧ (∀ ω, Continuous fun x ↦ X x ω) ∧
      (∀ x, StronglyAdapted ℱ fun t ω ↦ Y x ω t) ∧ (∀ x ω, Y x ω 0 = 1) ∧
      (∀ x T, HasItoDifferential hB T (fun t ω ↦ Y x ω t)
        (fun s ω ↦ deriv (b s) (X x ω s) * Y x ω s)
        fun j s ω ↦ deriv (fun z ↦ σ s z j) (X x ω s) * Y x ω s) ∧
      ∀ g : ℝ → ℝ, Differentiable ℝ g → (∃ A, ∀ s, |deriv g s| ≤ A) → ∀ T x,
        HasDerivAt (fun x ↦ ∫ ω, g (X x ω T) ∂μ) (∫ ω, deriv g (X x ω T) * Y x ω T ∂μ) x :=
  exists_isScalarSDESolution_hasDerivAt_integral_comp h0 hB hBc hb hσ hb1 hσ1 hz h1

end
end S_sc_sde_mean_derivative_start

namespace S_sc_stochastic_fubini_integrator
section

open MathFinLib MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω α : Type*} {mΩ : MeasurableSpace Ω} {mα : MeasurableSpace α} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ}

theorem stochastic_fubini_integrator [IsFiniteMeasure P] {X : ℝ≥0 → Ω → ℝ}
    {I : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ} (hI : IsIntegralOperator 𝓕 P X I)
    (hX : IsIntegrator 𝓕 P X) {μ : Measure α} [IsFiniteMeasure μ] {H : α × (ℝ≥0 × Ω) → ℝ}
    (hH : Measurable[mα.prod 𝓕.predictable] H) {c : ℝ} (hc : ∀ p, |H p| ≤ c) {t : ℝ≥0}
    {Y : α → Ω → ℝ} (hYm : Measurable fun p : α × Ω ↦ Y p.1 p.2)
    (hY : ∀ᵐ a ∂μ, ∀ᵐ ω ∂P, Y a ω = I (fun z ↦ H (a, z)) t ω)
    (hi : ∀ᵐ ω ∂P, Integrable (fun a ↦ max (Y a ω) 0) μ) :
    ∀ᵐ ω ∂P, Integrable (Y · ω) μ ∧
      ∫ a, Y a ω ∂μ = I (fun z ↦ ∫ a, H (a, z) ∂μ) t ω :=
  IsIntegralOperator.stochFubini hI hX hH hc hYm hY hi

/-- The jointly measurable version exists. -/
theorem stochastic_fubini_version [IsFiniteMeasure P] {X : ℝ≥0 → Ω → ℝ}
    {I : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ} (hI : IsIntegralOperator 𝓕 P X I)
    {H : α × (ℝ≥0 × Ω) → ℝ} (hH : Measurable[mα.prod 𝓕.predictable] H) {c : ℝ}
    (hc : ∀ p, |H p| ≤ c) :
    ∃ Y : α → ℝ≥0 → Ω → ℝ, (∀ t, Measurable fun p : α × Ω ↦ Y p.1 t p.2) ∧
      (∀ a ω, IsRightContinuous (Y a · ω)) ∧
      ∀ a, ∀ᵐ ω ∂P, ∀ t, Y a t ω = I (fun z ↦ H (a, z)) t ω :=
  hI.exists_measurable_version hH hc

end
end S_sc_stochastic_fubini_integrator

namespace S_sc_ito_formula_scalar_c12
section

open MeasureTheory ProbabilityTheory Filter Topology MathFinLib
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.LocalIto
open MathFinLib.FilteredIto.CommonIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal ENNReal Topology

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
  {x : Ω → ℝ} {B a σ : ℝ≥0 → Ω → ℝ} {f f_t f_x f_xx : ℝ → ℝ → ℝ}

theorem verify_ito_formula_scalar (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hB : IsFilteredPreBrownian B ℱ μ) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (hx : Measurable[ℱ 0] x) (ha : StronglyAdapted ℱ a) (haCont : ∀ ω, Continuous fun t ↦ a t ω)
    (hσ : StronglyAdapted ℱ σ) (hσCont : ∀ ω, Continuous fun t ↦ σ t ω)
    {D : Set ℝ} (hD : IsOpen D) (hf : HasC12OnReal f f_t f_x f_xx (Set.Icc 0 (T : ℝ) ×ˢ D))
    {g : ℝ≥0 → Ω → ℝ} (hg : PathwiseSquareIntegrable ℱ T g) :
    let X := localState (IsBrownianFamily.singleton hB) (fun _ : Unit ↦ x) (fun _ ↦ a)
      (T := T) (b := fun _ _ ↦ σ) (fun _ _ ↦ PathwiseSquareIntegrable.ofContinuous hσ hσCont) ()
    (∀ᵐ ω ∂μ, ∀ s ≤ T, X s ω ∈ D) → (∀ᵐ ω ∂μ, ∀ s ≤ T, g s ω = f_x s (X s ω) * σ s ω) →
      ∀ᵐ ω ∂μ, ∀ t ≤ T, f t (X t ω) = f 0 (x ω)
        + ∫ s in Set.Ioc 0 t, (f_t s (X s ω) + f_x s (X s ω) * a s ω
            + 1 / 2 * (f_xx s (X s ω) * σ s ω ^ 2)) ∂timeMeasure
        + localItoMod hB hg t ω :=
  ito_formula_localState_scalar h0 hB hBc hx ha haCont hσ hσCont hD hf hg

theorem verify_ito_formula_brownian (hB : IsFilteredPreBrownian B ℱ μ) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (hf_t : ∀ t z, HasDerivAt (fun s ↦ f s z) (f_t t z) t)
    (hf_x : ∀ t z, HasDerivAt (fun u ↦ f t u) (f_x t z) z)
    (hf_xx : ∀ t z, HasDerivAt (fun u ↦ f_x t u) (f_xx t z) z)
    (hfc : Continuous fun p : ℝ × ℝ ↦ f p.1 p.2)
    (hf_tc : Continuous fun p : ℝ × ℝ ↦ f_t p.1 p.2)
    (hf_xc : Continuous fun p : ℝ × ℝ ↦ f_x p.1 p.2)
    (hf_xxc : Continuous fun p : ℝ × ℝ ↦ f_xx p.1 p.2) {g : ℝ≥0 → Ω → ℝ}
    (hg : PathwiseSquareIntegrable ℱ T g)
    (hgEq : ∀ᵐ ω ∂μ, ∀ s ≤ T, g s ω = f_x s (B s ω)) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, f t (B t ω) = f 0 (B 0 ω)
      + ∫ s in Set.Ioc 0 t, (f_t s (B s ω) + 1 / 2 * f_xx s (B s ω)) ∂timeMeasure
      + localItoMod hB hg t ω :=
  ito_formula_brownian_localItoMod hB hBc hf_t hf_x hf_xx hfc hf_tc hf_xc hf_xxc hg hgEq

end
end S_sc_ito_formula_scalar_c12

namespace S_sc_hjb_verification_infinite_horizon
section

open MeasureTheory Set MathFinLib MathFinLib.StochasticControl
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.CommonIto MathFinLib.ItoIntegralL2
open scoped NNReal ENNReal

theorem verify_hjb_verification_infinite_horizon {ι J A Ω : Type*} [Fintype ι] [Fintype J]
    [DecidableEq ι] [MeasurableSpace A] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianFamily B ℱ μ) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (P : ControlProblem ι J A) {δ : ℝ} {v : (ι → ℝ) → ℝ}
    (hv : ContDiffOn ℝ 2 v P.domain) (hvc : ContinuousOn v P.states)
    (heq : ∀ t, ∀ y ∈ P.domain, ∀ a,
      P.hamiltonian (fun i p ↦ pd v i p.2) (fun i k p ↦ pd2 v i k p.2) t y a ≤ δ * v y)
    (hexit : ∀ t, ∀ y ∈ P.states, y ∉ P.domain → P.payoff t y ≤ v y)
    {x : ι → ℝ} (hx : x ∈ P.domain) {𝒜 : (ℝ≥0 → Ω → A) → (ι → ℝ≥0 → Ω → ℝ) → Prop}
    (h𝒜 : ∀ u X, 𝒜 u X → P.IsPerpetualControl hB 0 x u X ∧
      P.IsTransversal ℱ μ (fun p ↦ max (-(Real.exp (-(δ * p.1)) * v p.2)) 0) 0 X) :
    let J := (P.discount δ).expectedReward μ 0
    let Attains (u : ℝ≥0 → Ω → A) (X : ι → ℝ≥0 → Ω → ℝ) : Prop :=
      ∀ᵐ p ∂(timeMeasure.prod μ).restrict (P.activeSet 0 X),
        P.hamiltonian (fun i p ↦ pd v i p.2) (fun i k p ↦ pd2 v i k p.2) p.1
          (fun k ↦ X k p.1 p.2) (u p.1 p.2) = δ * v fun k ↦ X k p.1 p.2
    (∀ u X, 𝒜 u X → J u X ≤ v x ∧ (J u X = v x → Attains u X)) ∧
      ∀ u X, 𝒜 u X → Attains u X →
        (∀ᵐ ω ∂μ, ∀ τ : ℝ≥0, P.lifetime X ω = τ →
          v (fun k ↦ X k τ ω) ≤ P.payoff τ fun k ↦ X k τ ω) →
        P.IsTransversal ℱ μ (fun p ↦ max (Real.exp (-(δ * p.1)) * v p.2) 0) 0 X → J u X ≠ ⊥ →
        IsGreatest {r | ∃ w Y, 𝒜 w Y ∧ r = J w Y} (v x : EReal) := by
  intro J Attains
  have hs : P.IsStationarySupersolution δ v := ⟨hv, hvc, heq, hexit⟩
  exact ⟨fun u X h ↦
      ⟨ControlProblem.IsStationarySupersolution.expectedReward_le hs (h𝒜 u X h).1 hBc hx
          (h𝒜 u X h).2,
        ControlProblem.IsStationarySupersolution.hamiltonian_ae_eq hs (h𝒜 u X h).1 hBc hx
          (h𝒜 u X h).2⟩,
    fun u X h hu hpay hT hJ ↦ ControlProblem.IsStationarySupersolution.isGreatest hs hBc hx h𝒜 h hu
      hpay hT hJ⟩

end
end S_sc_hjb_verification_infinite_horizon

namespace S_mf_variance_swap_equivalence
section

open MeasureTheory ProbabilityTheory Real

/-- **The two variance-swap characterisations agree** (Phase 45). For Brownian
    dynamics `B` (a `BrownianQuadraticVariation`), the two distinct functionals of
    the BS log-price both recover the model variance: the log-payoff
    static-replication integral `(2/T)·E[log(F/S_T)]` equals `σ²`, AND the
    realised-variance equipartition functional `E[Σₖ (Δlog S)²]` converges to
    `σ²·T`. Both conjuncts are genuine functionals (the second is the honest
    `Tendsto` of the squared-increment sum). Re-exports
    `MathFinLib.varianceSwap_log_eq_QV_limit_value`. -/
theorem variance_swap_log_eq_qv_limit
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ → Ω → ℝ} (hB : MathFinLib.BrownianQuadraticVariation μ B)
    {S_0 : ℝ} (hS : 0 < S_0) (r σ : ℝ) {T : ℝ} (hT : 0 < T) :
    (2 / T) * (∫ z, Real.log ((S_0 * Real.exp (r * T)) /
        (S_0 * Real.exp ((r - σ^2/2) * T + σ * Real.sqrt T * z))) ∂(gaussianReal 0 1))
      = σ ^ 2 ∧
    Filter.Tendsto
      (fun n : ℕ => ∫ ω, ∑ k ∈ Finset.range (n + 1),
        (MathFinLib.bsLogPrice S_0 r σ B (((k : ℝ) + 1) * T / ((n : ℝ) + 1)) ω -
         MathFinLib.bsLogPrice S_0 r σ B ((k : ℝ) * T / ((n : ℝ) + 1)) ω) ^ 2 ∂μ)
      Filter.atTop (nhds (σ ^ 2 * T)) :=
  MathFinLib.varianceSwap_log_eq_QV_limit_value hB hS r σ hT

end
end S_mf_variance_swap_equivalence
