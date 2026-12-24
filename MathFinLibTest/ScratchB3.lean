import MathFinLib.Models.Credit.MertonCalibrationUniqueness
import MathFinLib.Models.Rates.HJMTrading
import MathFinLib.Pricing.Girsanov
import MathFinLib.Probability.Brownian.ExitTime
import MathFinLib.Probability.Brownian.Girsanov.NovikovGirsanov
import MathFinLib.Probability.Brownian.Ito.Filtered.BrownianItoLocalMartingale
import MathFinLib.Probability.Brownian.Ito.Filtered.ItoDifferential
import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoFormulaScalar

namespace S_gir_emm_predictable_novikov
section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open MathFinLib.ItoIntegralL2 (natFiltration)
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT)
open MathFinLib MathFinLib.ItoIntegralL2 MathFinLib.ItoIntegralCLM MathFinLib.ItoIsometryAdapted
  MathFinLib.ItoIntegralBrownian MathFinLib.ItoIntegralRiemannBridge MathFinLib.SimpleDoleansMoments
  MathFinLib.ItoIntegralProcessContinuousModification MathFinLib.ItoIntegralLocalised
open Filter Topology

/-- **Girsanov EMM for a predictable market price of risk.** Re-exports
    `MathFinLib.discounted_isEMM_of_novikov`. -/
theorem emm_predictable_novikov {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) (T : ℝ≥0) {θ : ℝ≥0 → Ω → ℝ}
    (hpred : IsStronglyPredictable (natFiltration hBmeas) θ)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)))
    (hφ : φ =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)] Function.uncurry θ)
    (hNov : ∫⁻ ω, ENNReal.ofReal (Real.exp (2⁻¹ *
      ∫ s in Set.Ioc (0 : ℝ≥0) T, θ s ω ^ 2 ∂timeMeasure)) ∂μ ≠ ⊤) (S_0 σ : ℝ) :
    IsEMM (natFiltration hBmeas) μ
      (fun (t : ℝ≥0) ω => S_0 * Real.exp
        (σ * BthetaPred B θ T t ω - σ ^ 2 * (t : ℝ) / 2)) T
      (μ.withDensity fun ω =>
        ENNReal.ofReal (contDoleansExp (⇑(itoIntegralCLM hB T hBmeas φ)) θ T ω)) :=
  discounted_isEMM_of_novikov hB hBmeas T hpred φ hφ hNov S_0 σ

end
end S_gir_emm_predictable_novikov

namespace S_gir_novikov_filtered_brownian
section

open MathFinLib MeasureTheory ProbabilityTheory
open MathFinLib.ItoIntegralL2 (natFiltration)
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT timeMeasureT)
open MathFinLib.ItoIntegralL2 MathFinLib.ItoIntegralCLM MathFinLib.ItoIsometryAdapted
  MathFinLib.ItoIntegralBrownian MathFinLib.ItoIntegralRiemannBridge
  MathFinLib.SimpleDoleansMoments MathFinLib.ItoIntegralProcessContinuousModification
  MathFinLib.ItoIntegralLocalised
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}

theorem verify_gir_novikov_filtered_brownian (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) (T : ℝ≥0) {θ : ℝ≥0 → Ω → ℝ}
    (hpred : IsStronglyPredictable (natFiltration hBmeas) θ)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)))
    (hφ : φ =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)] Function.uncurry θ)
    (hNov : ∫⁻ ω, ENNReal.ofReal (Real.exp (2⁻¹ *
      ∫ s in Set.Ioc (0 : ℝ≥0) T, θ s ω ^ 2 ∂timeMeasure)) ∂μ ≠ ⊤) :
    IsFilteredPreBrownian (BthetaPred B θ T)
      (natFiltration hBmeas) (μ.withDensity fun ω ↦
        ENNReal.ofReal (contDoleansExp (⇑(itoIntegralCLM hB T hBmeas φ)) θ T ω)) :=
  isFilteredPreBrownian_of_novikov hB hBmeas T hpred φ hφ hNov

end
end S_gir_novikov_filtered_brownian

namespace S_mf_hjm_bond_market_pricing_measure
section

open MeasureTheory ProbabilityTheory Set
open MathFinLib MathFinLib.HJM MathFinLib.ItoIntegralL2 MathFinLib.ItoIntegralLocalised
  MathFinLib.AdaptedDrift MathFinLib.ContinuousMarket
  MathFinLib.ItoIntegralProcessGeneral MathFinLib.ItoIntegralProcessLocalMartingaleGeneral
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsPreBrownianReal B μ} {hBm : ∀ t, Measurable (B t)} {H : ℝ≥0}
  {M : HJMModel μ hB hBm H} {T : ℝ≥0}

theorem verify_hjm_pricing_measure (h : M.IsRegular) (hT : T ≤ H)
    (hcond : ∀ᵐ ω ∂μ, ∀ s ≤ T, M.starDrift s T ω = M.starVol s T ω ^ 2 / 2) {C : ℝ}
    (hC : ∀ s ω, |M.starVol s T ω| ≤ C) : (h.bondMarket T).IsPricingMeasure T μ :=
  HJM.HJMModel.IsRegular.isPricingMeasure_bondMarket h hT hcond hC

end
end S_mf_hjm_bond_market_pricing_measure

namespace S_mf_hjm_drift_condition
section

open MeasureTheory ProbabilityTheory Set
open MathFinLib MathFinLib.HJM MathFinLib.ItoIntegralL2 MathFinLib.ItoIntegralLocalised
  MathFinLib.AdaptedDrift MathFinLib.ContinuousMarket
  MathFinLib.ItoIntegralProcessGeneral MathFinLib.ItoIntegralProcessLocalMartingaleGeneral
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsPreBrownianReal B μ} {hBm : ∀ t, Measurable (B t)} {H : ℝ≥0}
  {M : HJMModel μ hB hBm H} {T : ℝ≥0}

theorem verify_hjm_drift_condition (h : M.IsRegular)
    (hα : ∀ s ω, ContinuousOn (fun u ↦ M.drift s u ω) (Ici s))
    (hσ : ∀ s ω, ContinuousOn (fun u ↦ M.vol s u ω) (Ici s)) :
    (∀ T ≤ H, IsLocalMartingale
        (fun t ω ↦ M.discountedBond (min t T) T ω - M.discountedBond 0 T ω)
        (augFiltration (μ := μ) hBm) μ) ↔
      ∀ᵐ ω ∂μ, ∀ s u, s < H → s ≤ u → u ≤ H →
        M.drift s u ω = M.vol s u ω * M.starVol s u ω :=
  HJM.HJMModel.IsRegular.forall_isLocalMartingale_discountedBond_iff_drift_eq h hα hσ

end
end S_mf_hjm_drift_condition

namespace S_mf_ito_drift_expectation_constructed
section

open MeasureTheory ProbabilityTheory MathFinLib
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.CommonPredictable
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal

/-- **The integrated Itô–drift identity**
`E f(X_τ) = E f(X_0) + ∫₀^τ (E[f′(X_s) β_s] + ½ E[f″(X_s) ∑ⱼ δⱼ²]) ds` for `dX = β dt + ∑ⱼ δⱼ dBʲ`
with bounded coefficients. -/
theorem ito_drift_expectation {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J]
    {B : J → ℝ≥0 → Ω → ℝ} (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0) {T : ℝ≥0}
    {X β : ℝ≥0 → Ω → ℝ} {δ : J → ℝ≥0 → Ω → ℝ} (hX : HasItoDifferential hB T X β δ)
    (hXp : IsStronglyPredictable ℱ X) (hβ : IsStronglyPredictable ℱ β)
    (hδ : ∀ j, IsStronglyPredictable ℱ (δ j)) {Cb Cd : ℝ} (hβC : ∀ s ω, |β s ω| ≤ Cb)
    (hδC : ∀ j s ω, |δ j s ω| ≤ Cd) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {C1 C2 : ℝ}
    (h1 : ∀ x, |deriv f x| ≤ C1) (h2 : ∀ x, |deriv (deriv f) x| ≤ C2)
    (hX0 : Integrable (fun ω ↦ f (X 0 ω)) μ) {τ : ℝ≥0} (hτ : τ ≤ T) :
    ∫ ω, f (X τ ω) ∂μ = ∫ ω, f (X 0 ω) ∂μ
      + ∫ s in Set.Ioc 0 τ, ((∫ ω, deriv f (X s ω) * β s ω ∂μ)
        + 1 / 2 * ∫ ω, deriv (deriv f) (X s ω) * ∑ j, δ j s ω * δ j s ω ∂μ) ∂timeMeasure :=
  HasItoDifferential.integral_comp_eq hBc h0 hX hXp hβ hδ hβC hδC hf h1 h2 hX0 hτ

end
end S_mf_ito_drift_expectation_constructed

namespace S_mf_merton_two_equation_calibration
section

open MeasureTheory ProbabilityTheory MathFinLib MathFinLib.Contracts MathFinLib.Contracts.BlackScholes
  MathFinLib.Contracts.Merton MathFinLib.ItoIntegralL2 MathFinLib.ItoIntegralLocalised Set
open scoped NNReal

/-- The actual market equity price and its initial relative diffusion coefficient identify
exactly one positive firm-value and firm-volatility pair. -/
theorem merton_two_equation_calibration {Ω : Type*} [MeasurableSpace Ω]
    {W : ℝ≥0 → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] (hW : IsPreBrownianReal W μ)
    (hWmeas : ∀ t, Measurable (W t)) {F m r σ_E E₀ : ℝ} {T H : ℝ≥0} (hTH : T ≤ H)
    (hF : 0 < F) (hE : 0 < E₀) (hσE : 0 < σ_E) (hT : 0 < (T : ℝ)) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧
      (market μ hWmeas p.1 m r p.2).price
        (constGirsanovMeasure hW hWmeas ((m - r) / p.2) H) (europeanCall F T) = E₀ ∧
      equityVolatility F r p.2 p.1 T = σ_E :=
  Merton.calibration_existsUnique_market_equityVolatility hW hWmeas hTH hF hE hσE hT

end
end S_mf_merton_two_equation_calibration

namespace S_sc_exit_times_localizing_sequence
section

open MeasureTheory ProbabilityTheory MathFinLib
open scoped NNReal

/-- **Exit times form a localizing sequence**: for an adapted process with continuous paths, the
times `τ_N = inf {t : N ≤ |B_t|}` are a localizing sequence. -/
theorem exit_times_localizing_sequence {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} (hBmeas : ∀ t, Measurable[ℱ t] (B t))
    (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) :
    IsLocalizingSequence ℱ (fun N ↦ exitTime B N) μ :=
  isLocalizingSequence_exitTime_of_measurable hBmeas hBcont

end
end S_sc_exit_times_localizing_sequence

namespace S_sc_ito_formula_adapted
section

open MeasureTheory ProbabilityTheory MathFinLib
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.LocalIto MathFinLib.FilteredIto.CommonIto
open MathFinLib.FilteredIto.CommonIntegral (itoIntegralCLMT)
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT timeMeasureT)
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal

/-- **Itô's formula with an `L²` stochastic term.** If `f_x(t,X_t) σ_t` is bounded on `(0, T]`,
the stochastic term of Itô's formula at time `T` is its `L²` Itô integral. -/
theorem ito_formula_bounded_diffusion {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B a σ : ℝ≥0 → Ω → ℝ} {x : Ω → ℝ}
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hx : Measurable[ℱ 0] x) (ha : StronglyAdapted ℱ a)
    (haCont : ∀ ω, Continuous fun t ↦ a t ω) (hσ : StronglyAdapted ℱ σ)
    (hσCont : ∀ ω, Continuous fun t ↦ σ t ω) {f f_t f_x f_xx : ℝ → ℝ → ℝ}
    (hf_t : ∀ t z, HasDerivAt (fun s ↦ f s z) (f_t t z) t)
    (hf_x : ∀ t z, HasDerivAt (fun u ↦ f t u) (f_x t z) z)
    (hf_xx : ∀ t z, HasDerivAt (fun u ↦ f_x t u) (f_xx t z) z)
    (hfc : Continuous fun p : ℝ × ℝ ↦ f p.1 p.2)
    (hf_tc : Continuous fun p : ℝ × ℝ ↦ f_t p.1 p.2)
    (hf_xc : Continuous fun p : ℝ × ℝ ↦ f_x p.1 p.2)
    (hf_xxc : Continuous fun p : ℝ × ℝ ↦ f_xx p.1 p.2) {T : ℝ≥0} {g : ℝ≥0 → Ω → ℝ}
    (hg : PathwiseSquareIntegrable ℱ T g) {C : ℝ} (hgC : ∀ s ω, |g s ω| ≤ C) :
    let X := localState (IsBrownianFamily.singleton hB) (fun _ : Unit ↦ x) (fun _ ↦ a)
      (T := T) (b := fun _ _ ↦ σ) (fun _ _ ↦ PathwiseSquareIntegrable.ofContinuous hσ hσCont) ()
    (∀ᵐ ω ∂μ, ∀ s ≤ T, g s ω = f_x s (X s ω) * σ s ω) →
      ∃ gfx : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ),
        (⇑gfx =ᵐ[trimMeasureT (μ := μ) T ℱ] Function.uncurry g) ∧
        ∀ᵐ ω ∂μ, f T (X T ω) = f 0 (x ω)
          + ∫ s in Set.Ioc 0 T, (f_t s (X s ω) + f_x s (X s ω) * a s ω
              + 1 / 2 * (f_xx s (X s ω) * σ s ω ^ 2)) ∂timeMeasure
          + itoIntegralCLMT hB T gfx ω :=
  ito_formula_localState_itoIntegralCLMT h0 hB hBc hx ha haCont hσ hσCont hf_t hf_x hf_xx hfc
    hf_tc hf_xc hf_xxc hg hgC

end
end S_sc_ito_formula_adapted

namespace S_sc_ito_formula_localized
section

open MeasureTheory ProbabilityTheory MathFinLib
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.LocalIto MathFinLib.FilteredIto.CommonIto
open MathFinLib.FilteredIto.CommonProcessGeneral (itoProcessCLM)
open MathFinLib.FilteredIto.CommonContinuous (itoContinuousMod itoContinuousMod_modification)
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT)
open MathFinLib.ItoIntegralL2 (timeMeasure)
open scoped NNReal

/-- **Itô's formula with exponential growth.** If `f_x` grows at most exponentially in `x`
uniformly on `[0, T]`, then `f_x(·,B)` is square integrable and the stochastic term of Itô's
formula at each `t ≤ T` is its `L²` Itô integral. -/
theorem ito_formula_exp_growth {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownian B ℱ μ) (hBc : ∀ ω, Continuous fun t ↦ B t ω) (T : ℝ≥0)
    {f f_t f_x f_xx : ℝ → ℝ → ℝ}
    (hf_t : ∀ t x, HasDerivAt (fun s ↦ f s x) (f_t t x) t)
    (hf_x : ∀ t x, HasDerivAt (fun u ↦ f t u) (f_x t x) x)
    (hf_xx : ∀ t x, HasDerivAt (fun u ↦ f_x t u) (f_xx t x) x)
    (hfc : Continuous fun p : ℝ × ℝ ↦ f p.1 p.2)
    (hf_tc : Continuous fun p : ℝ × ℝ ↦ f_t p.1 p.2)
    (hf_xc : Continuous fun p : ℝ × ℝ ↦ f_x p.1 p.2)
    (hf_xxc : Continuous fun p : ℝ × ℝ ↦ f_xx p.1 p.2)
    {C c : ℝ} (hgx : ∀ s ≤ T, ∀ x : ℝ, |f_x s x| ≤ C * Real.exp (c * |x|)) :
    ∃ gfx : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ),
      (⇑gfx =ᵐ[trimMeasureT (μ := μ) T ℱ] fun z ↦ f_x z.1 (B z.1 z.2)) ∧
      ∀ t ≤ T, (fun ω ↦ f t (B t ω) - f 0 (B 0 ω)) =ᵐ[μ] fun ω ↦ itoProcessCLM hB T t gfx ω
        + ∫ s in Set.Ioc 0 t, (f_t s (B s ω) + 1 / 2 * f_xx s (B s ω)) ∂timeMeasure :=
  ito_formula_brownian_itoProcessCLM hB hBc hf_t hf_x hf_xx hfc hf_tc hf_xc hf_xxc hgr

end
end S_sc_ito_formula_localized

namespace S_sc_ito_formula_unrestricted_islocalmartingale
section

open MeasureTheory ProbabilityTheory MathFinLib
open MathFinLib.FilteredIto.CommonNoise
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullAugmentation)
open scoped NNReal

/-- **Itô's formula as a local martingale.** `f(t,B_t) − f(0,B_0) − ∫₀ᵗ (f_t + ½ f_xx) ds` is a
local martingale, with no growth condition on `f`. -/
theorem ito_formula_unrestricted_islocalmartingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownian B ℱ μ) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    {f f_t f_x f_xx : ℝ → ℝ → ℝ}
    (hf_t : ∀ t x, HasDerivAt (fun s ↦ f s x) (f_t t x) t)
    (hf_x : ∀ t x, HasDerivAt (fun u ↦ f t u) (f_x t x) x)
    (hf_xx : ∀ t x, HasDerivAt (fun u ↦ f_x t u) (f_xx t x) x)
    (hfc : Continuous fun p : ℝ × ℝ ↦ f p.1 p.2)
    (hf_tc : Continuous fun p : ℝ × ℝ ↦ f_t p.1 p.2)
    (hf_xc : Continuous fun p : ℝ × ℝ ↦ f_x p.1 p.2)
    (hf_xxc : Continuous fun p : ℝ × ℝ ↦ f_xx p.1 p.2) :
    IsLocalMartingale (fun (t : ℝ≥0) ω ↦ f t (B t ω) - f 0 (B 0 ω)
        - ∫ s in Set.Ioc 0 t, (f_t s (B s ω) + 1 / 2 * f_xx s (B s ω)) ∂timeMeasure)
      (nullAugmentation ℱ μ) μ :=
  IsFilteredPreBrownian.isLocalMartingale_ito hB hBc hf_t hf_x hf_xx hfc hf_tc hf_xc hf_xxc

end
end S_sc_ito_formula_unrestricted_islocalmartingale

namespace S_sc_ito_integral_continuous_adapted_unbounded
section

open MeasureTheory ProbabilityTheory Filter MathFinLib
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.LocalIto MathFinLib.FilteredIto.CommonIto
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B σ : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

/-- **The Itô integral of a continuous adapted integrand is the limit in probability of its
left-point sums** over the dyadic grids `T i 2⁻ᵐ`, with no bound on the integrand. -/
theorem ito_integral_unbounded_riemann_sums (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hσ : StronglyAdapted ℱ σ)
    (hσc : ∀ ω, Continuous fun t ↦ σ t ω) (hT : 0 < T) {t : ℝ≥0} (ht : t ≤ T) :
    TendstoInMeasure μ (fun (m : ℕ) ω ↦ pathLeftSum (σ · ω) (B · ω)
        (fun i ↦ T * ((i : ℝ≥0) / 2 ^ m)) (m * 2 ^ m) t) atTop
      (localItoMod hB (PathwiseSquareIntegrable.ofContinuous (T := T) hσ hσc) t) :=
  tendstoInMeasure_pathLeftSum_brownian hB hBc hσ hσc _ hT ht

/-- **The integral is predictable**, and almost every path of it is continuous on `[0, T]`. -/
theorem ito_integral_unbounded_regularity (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hσ : StronglyAdapted ℱ σ)
    (hσc : ∀ ω, Continuous fun t ↦ σ t ω) :
    IsStronglyPredictable ℱ (localItoMod hB (PathwiseSquareIntegrable.ofContinuous (T := T) hσ hσc))
      ∧ ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ localItoMod hB
          (PathwiseSquareIntegrable.ofContinuous (T := T) hσ hσc) t ω) (Set.Icc 0 T) :=
  ⟨localItoMod_isStronglyPredictable hB hBc _, localItoMod_continuousOn hB hBc _⟩

/-- **The sums against an Itô integral.** For `N = ∫ b dB`, the sums `∑ σ(tₖ) ΔN` converge in
probability to `∫₀ᵗ σ b dB`. -/
theorem ito_integral_riemann_sums_against_integral (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hσ : StronglyAdapted ℱ σ)
    (hσc : ∀ ω, Continuous fun t ↦ σ t ω) {b : ℝ≥0 → Ω → ℝ} (hb : StronglyAdapted ℱ b)
    (hbc : ∀ ω, Continuous fun t ↦ b t ω) (hbL : PathwiseSquareIntegrable ℱ T b)
    (h : PathwiseSquareIntegrable ℱ T fun s ω ↦ σ s ω * b s ω) (hT : 0 < T) {t : ℝ≥0}
    (ht : t ≤ T) :
    TendstoInMeasure μ (fun (m : ℕ) ω ↦ pathLeftSum (σ · ω) (localItoMod hB hbL · ω)
        (fun i ↦ T * ((i : ℝ≥0) / 2 ^ m)) (m * 2 ^ m) t) atTop (localItoMod hB h t) :=
  tendstoInMeasure_pathLeftSum_localItoMod hB hBc hσ hσc hb hbc hbL h hT ht

end
end S_sc_ito_integral_continuous_adapted_unbounded

namespace S_sc_ito_integral_predictable_ae_continuous
section

open MeasureTheory ProbabilityTheory Filter MathFinLib
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.LocalIto MathFinLib.FilteredIto.CommonIto
open scoped NNReal

/-- **Left-point sums of an adapted integrand with almost surely continuous paths** converge in
probability to the Itô integral of a continuous adapted version of it. -/
theorem ito_integral_predictable_riemann_sums {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsComplete μ] {B σ : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownian B ℱ μ) (hBc : ∀ ω, Continuous fun t ↦ B t ω) {T : ℝ≥0}
    (hσ : StronglyAdapted ℱ σ) (hσc : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ σ t ω) (Set.Icc 0 T))
    (hT : 0 < T) {t : ℝ≥0} (ht : t ≤ T) :
    ∃ g : ℝ≥0 → Ω → ℝ, ∃ hg : PathwiseSquareIntegrable ℱ T g,
      (∀ᵐ ω ∂μ, ∀ s ≤ T, σ s ω = g s ω) ∧
      IsStronglyPredictable ℱ (localItoMod hB hg) ∧
      (∀ᵐ ω ∂μ, ContinuousOn (fun s ↦ localItoMod hB hg s ω) (Set.Icc 0 T)) ∧
      TendstoInMeasure μ (fun (m : ℕ) ω ↦ pathLeftSum (σ · ω) (B · ω)
        (fun i ↦ T * ((i : ℝ≥0) / 2 ^ m)) (m * 2 ^ m) t) atTop (localItoMod hB hg t) ∧
      ∀ b : ℝ≥0 → Ω → ℝ, StronglyAdapted ℱ b → (∀ ω, Continuous fun s ↦ b s ω) →
        ∀ (hbL : PathwiseSquareIntegrable ℱ T b)
          (h : PathwiseSquareIntegrable ℱ T fun s ω ↦ g s ω * b s ω),
          TendstoInMeasure μ (fun (m : ℕ) ω ↦ pathLeftSum (σ · ω) (localItoMod hB hbL · ω)
            (fun i ↦ T * ((i : ℝ≥0) / 2 ^ m)) (m * 2 ^ m) t) atTop (localItoMod hB h t) :=
  exists_tendstoInMeasure_pathLeftSum_brownian hB hBc hσ hσc hT ht

end
end S_sc_ito_integral_predictable_ae_continuous

namespace S_sc_ito_product_rule
section

open MeasureTheory ProbabilityTheory MathFinLib
open MathFinLib.FilteredIto.CommonNoise
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal

/-- **Itô's product rule** `d(XY) = X dY + Y dX + (∑ⱼ σⱼ τⱼ) dt`. -/
theorem ito_product_rule {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J]
    {B : J → ℝ≥0 → Ω → ℝ} (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0) {T : ℝ≥0}
    {X Y a b : ℝ≥0 → Ω → ℝ} {σ τ : J → ℝ≥0 → Ω → ℝ}
    (hX : HasItoDifferential hB T X a σ) (hY : HasItoDifferential hB T Y b τ) :
    HasItoDifferential hB T (fun t ω ↦ X t ω * Y t ω)
      (fun s ω ↦ X s ω * b s ω + Y s ω * a s ω + ∑ j, σ j s ω * τ j s ω)
      fun j s ω ↦ X s ω * τ j s ω + Y s ω * σ j s ω :=
  HasItoDifferential.mul hBc h0 hX hY

end
end S_sc_ito_product_rule

namespace S_sc_thm_7_1_1
section

open MeasureTheory ProbabilityTheory MathFinLib
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.LocalIto MathFinLib.FilteredIto.CommonIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open scoped NNReal

/-- The integrand `f′(B)` of Itô's formula is square integrable in time on every path. -/
theorem pathwiseSquareIntegrable_deriv_comp {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownian B ℱ μ) (hBc : ∀ ω, Continuous fun t ↦ B t ω) (T : ℝ≥0)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    PathwiseSquareIntegrable ℱ T fun s ω ↦ deriv f (B s ω) :=
  pathwiseSquareIntegrable_comp_brownian hB hBc (g := fun _ x ↦ deriv f x)
    (by have := ContDiff.continuous_deriv hf one_le_two; fun_prop) T

/-- **Theorem 7.1.1 (Itô's formula).** For `f` of class `C²`, almost surely, at all `t ≤ T`,
`f(B_t) = f(B_0) + ∫₀ᵗ f′(B_s) dB_s + ½ ∫₀ᵗ f″(B_s) ds`. -/
theorem ito_formula_7_1_1 {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownian B ℱ μ) (hBc : ∀ ω, Continuous fun t ↦ B t ω) (T : ℝ≥0)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, f (B t ω) = f (B 0 ω)
        + localItoMod hB (pathwiseSquareIntegrable_deriv_comp hB hBc T hf) t ω
        + 1 / 2 * ∫ s in Set.Ioc 0 t, deriv (deriv f) (B s ω) ∂timeMeasure :=
  ito_formula_brownian_contDiff hB hBc hf _

end
end S_sc_thm_7_1_1

namespace S_sc_thm_7_1_2
section

open MeasureTheory ProbabilityTheory MathFinLib
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.LocalIto MathFinLib.FilteredIto.CommonIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open scoped NNReal

/-- **Theorem 7.1.2 (time-dependent Itô formula).** For `f(t,x)` with continuous `f_t`, `f_x`,
`f_xx`, almost surely, at all `t ≤ T`,
`f(t,B_t) = f(0,B_0) + ∫₀ᵗ (f_t + ½ f_xx)(s,B_s) ds + ∫₀ᵗ f_x(s,B_s) dB_s`. -/
theorem ito_formula_7_1_2 {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownian B ℱ μ) (hBc : ∀ ω, Continuous fun t ↦ B t ω) (T : ℝ≥0)
    {f f_t f_x f_xx : ℝ → ℝ → ℝ}
    (hf_t : ∀ t x, HasDerivAt (fun s ↦ f s x) (f_t t x) t)
    (hf_x : ∀ t x, HasDerivAt (fun u ↦ f t u) (f_x t x) x)
    (hf_xx : ∀ t x, HasDerivAt (fun u ↦ f_x t u) (f_xx t x) x)
    (hfc : Continuous fun p : ℝ × ℝ ↦ f p.1 p.2)
    (hf_tc : Continuous fun p : ℝ × ℝ ↦ f_t p.1 p.2)
    (hf_xc : Continuous fun p : ℝ × ℝ ↦ f_x p.1 p.2)
    (hf_xxc : Continuous fun p : ℝ × ℝ ↦ f_xx p.1 p.2) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, f t (B t ω) = f 0 (B 0 ω)
        + ∫ s in Set.Ioc 0 t, (f_t s (B s ω) + 1 / 2 * f_xx s (B s ω)) ∂timeMeasure
        + localItoMod hB (pathwiseSquareIntegrable_comp_brownian hB hBc hf_xc T) t ω :=
  ito_formula_brownian_localItoMod hB hBc hf_t hf_x hf_xx hfc hf_tc hf_xc hf_xxc _
    (ae_of_all _ fun _ _ _ ↦ rfl)

end
end S_sc_thm_7_1_2

namespace S_sc_thm_7_5_2
section

open MeasureTheory ProbabilityTheory MathFinLib
open MathFinLib.FilteredIto.CommonNoise
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal

/-- **Theorem 7.5.2 (two-dimensional Itô formula).** `d f(t,X,Y)` for two processes with Itô
differentials against one finite Brownian family. -/
theorem ito_formula_two_dimensional {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J]
    {B : J → ℝ≥0 → Ω → ℝ} (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0) {T : ℝ≥0}
    {X Y a b : ℝ≥0 → Ω → ℝ} {σ τ : J → ℝ≥0 → Ω → ℝ}
    (hX : HasItoDifferential hB T X a σ) (hY : HasItoDifferential hB T Y b τ)
    {f f_t f_x f_y f_xx f_xy f_yx f_yy : ℝ → ℝ → ℝ → ℝ}
    (hf_t : ∀ t x y, HasDerivAt (fun s ↦ f s x y) (f_t t x y) t)
    (hf_x : ∀ t x y, HasDerivAt (fun u ↦ f t u y) (f_x t x y) x)
    (hf_y : ∀ t x y, HasDerivAt (fun v ↦ f t x v) (f_y t x y) y)
    (hf_xx : ∀ t x y, HasDerivAt (fun u ↦ f_x t u y) (f_xx t x y) x)
    (hf_xy : ∀ t x y, HasDerivAt (fun v ↦ f_x t x v) (f_xy t x y) y)
    (hf_yx : ∀ t x y, HasDerivAt (fun u ↦ f_y t u y) (f_yx t x y) x)
    (hf_yy : ∀ t x y, HasDerivAt (fun v ↦ f_y t x v) (f_yy t x y) y)
    (hfc : Continuous fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2)
    (hf_tc : Continuous fun p : ℝ × ℝ × ℝ ↦ f_t p.1 p.2.1 p.2.2)
    (hf_xc : Continuous fun p : ℝ × ℝ × ℝ ↦ f_x p.1 p.2.1 p.2.2)
    (hf_yc : Continuous fun p : ℝ × ℝ × ℝ ↦ f_y p.1 p.2.1 p.2.2)
    (hf_xxc : Continuous fun p : ℝ × ℝ × ℝ ↦ f_xx p.1 p.2.1 p.2.2)
    (hf_xyc : Continuous fun p : ℝ × ℝ × ℝ ↦ f_xy p.1 p.2.1 p.2.2)
    (hf_yxc : Continuous fun p : ℝ × ℝ × ℝ ↦ f_yx p.1 p.2.1 p.2.2)
    (hf_yyc : Continuous fun p : ℝ × ℝ × ℝ ↦ f_yy p.1 p.2.1 p.2.2) :
    HasItoDifferential hB T (fun t ω ↦ f t (X t ω) (Y t ω))
      (fun s ω ↦ f_t s (X s ω) (Y s ω) + f_x s (X s ω) (Y s ω) * a s ω
        + f_y s (X s ω) (Y s ω) * b s ω
        + (1 / 2) * (f_xx s (X s ω) (Y s ω) * ∑ j, σ j s ω * σ j s ω
          + (f_xy s (X s ω) (Y s ω) + f_yx s (X s ω) (Y s ω)) * ∑ j, σ j s ω * τ j s ω
          + f_yy s (X s ω) (Y s ω) * ∑ j, τ j s ω * τ j s ω))
      fun j s ω ↦ f_x s (X s ω) (Y s ω) * σ j s ω + f_y s (X s ω) (Y s ω) * τ j s ω :=
  HasItoDifferential.comp_time₂ hBc h0 hX hY hf_t hf_x hf_y hf_xx hf_xy hf_yx hf_yy hfc hf_tc
    hf_xc hf_yc hf_xxc hf_xyc hf_yxc hf_yyc

end
end S_sc_thm_7_5_2
