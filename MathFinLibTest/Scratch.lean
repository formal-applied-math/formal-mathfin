import MathFinLib.Risk.Credit.CreditRiskPlus
import MathFinLib.Markets.DeFi.ConstantProductAMM
import MathFinLib.Markets.Execution.AlmgrenChriss
import MathFinLib.Choice.Performance.RatiosExtended
import MathFinLib.Choice.Performance.DownsideMetrics
import MathFinLib.Choice.Portfolio.MarkowitzLagrangian
import MathFinLib.Risk.SACCRExposure
import MathFinLib.Insurance.RatingSurvival
import MathFinLib.Probability.Laws.StudentT
import MathFinLib.Probability.Dependence.ClaytonCopula
import MathFinLib.Risk.ScenarioGradient

-- mf-creditriskplus-sector-loss-mgf
namespace S0
section

open MeasureTheory ProbabilityTheory MathFinLib

/-- The CreditRisk+ sector loss MGF: the Gamma mixture of the compound-Poisson law. -/
theorem creditRiskPlus_sector_loss_mgf {a r t : ℝ} (ha : 0 < a) (hr : 0 < r) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (ht : Integrable (fun x ↦ Real.exp (t * x)) ν)
    (hM : ∫ x, Real.exp (t * x) ∂ν < r + 1) :
    ∫ lam, (∫ y, Real.exp (t * y) ∂compoundPoissonMeasure lam.toNNReal ν) ∂gammaMeasure a r =
      (r / (r - (∫ x, Real.exp (t * x) ∂ν - 1))) ^ a :=
  MathFinLib.integral_exp_mul_compoundPoissonMeasure_gammaMeasure ha hr ν ht hM

end
end S0

-- mf-cpmm-arbitrage-iff-price-divergence
namespace S1
section

open MathFinLib.DeFi

/-- The pool keeps its invariant, and it admits no profitable swap exactly at the external price
equal to its spot price; the constant-product pool is the two-token case. -/
theorem cpmm_arbitrage_iff_price_divergence {ι : Type*} [Fintype ι] [DecidableEq ι] (B w : ι → ℝ)
    (i j : ι) (hij : i ≠ j) {P : ℝ} (hBi : 0 < B i) (hBj : 0 < B j) (hwi : 0 < w i)
    (hwj : 0 < w j) (hP : 0 < P) :
    (∀ Δ > 0, ∏ k, swapReserves B w i j Δ k ^ w k = constantMeanInvariant B w) ∧
    (P ≠ spotPrice B w i j ↔
      (∃ Δ > 0, P * Δ < swapOut B w i j Δ) ∨ (∃ Δ > 0, Δ < P * swapOut B w j i Δ)) ∧
    ∀ x y : ℝ, 0 < x → 0 < y →
      (arbitragePresent x y P ↔
        (∃ Δx > 0, P * Δx < swapOutput x y Δx) ∨ (∃ Δy > 0, Δy < P * swapOutput y x Δy)) :=
  ⟨fun _ hΔ ↦ swap_preserves_constantMean B w i j hBi hBj hwj hij hΔ,
    ne_spotPrice_iff_exists_profitable_swapOut B w i j hBi hBj hwi hwj hP,
    fun _ _ hx hy ↦ arbitragePresent_iff hx hy hP⟩

end
end S1

-- mf-almgren-chriss-EL
namespace S2
section

open Real MeasureTheory ProbabilityTheory Set MathFinLib
open scoped NNReal

theorem almgrenChrissPath_satisfies_EL_thm (X_0 κ T t : ℝ) :
    HasDerivAt (deriv (MathFinLib.almgrenChrissPath X_0 κ T))
      (κ^2 * MathFinLib.almgrenChrissPath X_0 κ T t) t :=
  MathFinLib.almgrenChrissPath_satisfies_EL X_0 κ T t

/-- The closed form is the unique cost-minimizing schedule. -/
theorem almgrenChriss_optimal_schedule {η c T : ℝ} (hη : 0 < η) (hc : 0 < c) (hT : 0 < T)
    (X_0 : ℝ) :
    almgrenChrissPath X_0 (√(c / η)) T ∈ executionPaths T X_0 ∧
    IsMinOn (executionCost η c T) (executionPaths T X_0)
      (almgrenChrissPath X_0 (√(c / η)) T) ∧
    ∀ y ∈ executionPaths T X_0,
      executionCost η c T y ≤ executionCost η c T (almgrenChrissPath X_0 (√(c / η)) T) →
        EqOn y (almgrenChrissPath X_0 (√(c / η)) T) (Icc 0 T) :=
  ⟨almgrenChrissPath_mem_executionPaths X_0 _ T
      (Real.sinh_pos_iff.2 (mul_pos (Real.sqrt_pos.2 (div_pos hc hη)) hT)).ne',
    isMinOn_almgrenChrissPath hη hc hT X_0, fun _ hy hle ↦ eqOn_of_executionCost_le hη hc hT hy hle⟩

/-- The cost is the mean plus λ times the variance of the implementation shortfall. -/
theorem almgrenChriss_mean_variance_cost {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    (η σ lam : ℝ) {y : ℝ → ℝ} (hy' : MemLp (deriv y) 2 (volume.restrict (Ioc 0 (T : ℝ))))
    (f : Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) (T : ℝ))))
    (hf : f =ᵐ[volume.restrict (Ioc 0 (T : ℝ))] y) :
    let C : Ω → ℝ := fun ω ↦ η * (∫ t in (0 : ℝ)..T, deriv y t ^ 2)
      - σ * WienerIntegralL2.wienerIntegralLp B hB T f ω
    μ[C] + lam * Var[C; μ] = executionCost η (lam * σ ^ 2) T y :=
  integral_add_mul_variance_shortfall hB T η σ lam hy' f hf

end
end S2

-- mf-information-ratio-scale-invariant
namespace S3
section

open MeasureTheory ProbabilityTheory MathFinLib

/-- Sharpe, Sortino and information ratios under leverage. -/
theorem information_ratio_scale_invariant_thm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {R R_b : Ω → ℝ} (hR : Integrable R P)
    (hb : Integrable R_b P) {c : ℝ} (hc : 0 < c) (rf τ d σ : ℝ) :
    let sharpe (X : Ω → ℝ) := sharpeRatio (∫ ω, X ω ∂P) rf √(Var[X; P])
    let sortino (t : ℝ) (X : Ω → ℝ) :=
      sortinoRatio (∫ ω, X ω ∂P) t √(∫ ω, max (t - X ω) 0 ^ 2 ∂P)
    let info (X Y : Ω → ℝ) :=
      informationRatio (∫ ω, X ω ∂P) (∫ ω, Y ω ∂P) √(Var[fun ω ↦ X ω - Y ω; P])
    sharpe (fun ω ↦ rf + c * (R ω - rf)) = sharpe R ∧
    sortino τ (fun ω ↦ τ + c * (R ω - τ)) = sortino τ R ∧
    sortino (τ + d) (fun ω ↦ R ω + d) = sortino τ R ∧
    info (fun ω ↦ R_b ω + c * (R ω - R_b ω)) R_b = info R R_b ∧
    informationRatio (∫ ω, R ω ∂P) (∫ ω, R_b ω ∂P) σ
      = sharpeRatio (∫ ω, R ω - R_b ω ∂P) 0 σ :=
  performanceRatios_leverage hR hb hc rf τ d σ

end
end S3

-- mf-tracking-error-self
namespace S4
section

open MeasureTheory ProbabilityTheory MathFinLib

/-- The split of the tracking variance, when it vanishes, and its bounds. -/
theorem tracking_variance_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {R_p R_b : Ω → ℝ} (hp : MemLp R_p 2 P) (hb : MemLp R_b 2 P) :
    Var[fun ω ↦ R_p ω - R_b ω; P]
      = (beta cov[R_p, R_b; P] Var[R_b; P] - 1) ^ 2 * Var[R_b; P]
        + Var[fun ω ↦ R_p ω - beta cov[R_p, R_b; P] Var[R_b; P] * R_b ω; P] ∧
    (Var[fun ω ↦ R_p ω - R_b ω; P] = 0 ↔ ∃ c : ℝ, ∀ᵐ ω ∂P, R_p ω = R_b ω + c) ∧
    (Real.sqrt Var[R_p; P] - Real.sqrt Var[R_b; P]) ^ 2 ≤ Var[fun ω ↦ R_p ω - R_b ω; P] ∧
    Var[fun ω ↦ R_p ω - R_b ω; P]
      ≤ (Real.sqrt Var[R_p; P] + Real.sqrt Var[R_b; P]) ^ 2 :=
  ⟨variance_sub_eq_beta_sub_one_sq_add hp hb, variance_sub_eq_zero_iff hp hb,
    trackingVariance_mem_bounds hp hb⟩

end
end S4

-- mf-downside-performance-metrics
namespace S5
section

open MathFinLib MathFinLib.Contracts MeasureTheory
open scoped NNReal

theorem downside_performance_metrics_full
    {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : w ∈ stdSimplex ℝ ι) (R : ι → ℝ) (threshold : ℝ)
    (hdown : MathFinLib.omegaDownside w R threshold ≠ 0)
    {n : ℕ} (price : Fin n → ℝ) (annualReturn c : ℝ) (hc : 0 < c) :
    (0 ≤ MathFinLib.omegaRatio w R threshold ∧
      MathFinLib.omegaRatio w R threshold - 1 =
        (MathFinLib.finiteExpectedReturn w R - threshold) / MathFinLib.omegaDownside w R threshold) ∧
    (0 ≤ MathFinLib.maximumDrawdown price ∧
      MathFinLib.maximumDrawdown (fun i => c * price i) =
        c * MathFinLib.maximumDrawdown price) ∧
    MathFinLib.calmarRatio (c * annualReturn) (c * MathFinLib.maximumDrawdown price) =
      MathFinLib.calmarRatio annualReturn (MathFinLib.maximumDrawdown price) :=
  MathFinLib.downsideMetrics_bundle hw R threshold hdown price annualReturn c hc

/-- The Omega ratio is a call over a put. -/
theorem omega_ratio_call_over_put {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {w : ι → ℝ} (hw : w ∈ stdSimplex ℝ ι) (R : ι → ℝ)
    (threshold : ℝ) (T : ℝ≥0) :
    let V (a : Payoff Unit) : ℝ := (Contract.pay T a).value
      (∑ i, ENNReal.ofReal (w i) • Measure.dirac i) (fun _ _ ↦ 1) (fun _ _ ↦ R)
    let u : Payoff Unit := .obs () T
    omegaRatio w R threshold = V (u.call threshold) / V (u.put threshold) ∧
      V (u.call threshold) - V (u.put threshold) = finiteExpectedReturn w R - threshold :=
  omegaRatio_eq_value_call_div_value_put hw R threshold T

end
end S5

-- mf-tangent-portfolio-N-sufficient
namespace S6
section

open MeasureTheory ProbabilityTheory Matrix MathFinLib

/-- The tangent portfolio maximises the Sharpe ratio. -/
theorem tangent_portfolio_max_sharpe {κ Ω : Type*} [Fintype κ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (R : κ → Ω → ℝ) (hR : ∀ i, MemLp (R i) 2 P)
    {μ w v : κ → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (h : ∀ i, ((Matrix.of fun i j ↦ cov[R i, R j; P]) *ᵥ w) i = lam * μ i)
    (hw : 0 < Var[∑ i, w i • R i; P]) (hv : 0 < Var[∑ i, v i • R i; P]) :
    sharpeRatio (v ⬝ᵥ μ) 0 (Real.sqrt Var[∑ i, v i • R i; P])
      ≤ sharpeRatio (w ⬝ᵥ μ) 0 (Real.sqrt Var[∑ i, w i • R i; P]) :=
  MathFinLib.sharpe_le_of_covariance_proportional R hR hlam h hw hv

end
end S6

-- mf-saccr-ead-mono
namespace S7
section

open MathFinLib

theorem saccrEAD_mono_thm {α : ℝ} (hα : 0 ≤ α) {RC₁ RC₂ PFE₁ PFE₂ : ℝ}
    (hRC : RC₁ ≤ RC₂) (hPFE : PFE₁ ≤ PFE₂) :
    MathFinLib.saccrEAD α RC₁ PFE₁ ≤ MathFinLib.saccrEAD α RC₂ PFE₂ :=
  MathFinLib.saccrEAD_mono hα hRC hPFE

theorem saccrEAD_netted_le_sum_thm {α sf : ℝ} (hα : 0 ≤ α) (hsf : 0 ≤ sf) (V D : Fin 3 → ℝ) :
    saccrEAD α (max (∑ i, V i) 0) (sf * effNotionalIR (D 0) (D 1) (D 2))
      ≤ ∑ i, saccrEAD α (max (V i) 0) (sf * |D i|) :=
  MathFinLib.saccrEAD_netted_le_sum hα hsf V D

end
end S7

-- qrm-creditmetrics-default-absorbing-monotone
namespace S8
section

open Matrix MathFinLib MathFinLib.SurvivalModel

theorem monotone_pow_apply_absorbing_thm {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) {d : ι} (hd : P d d = 1) (i : ι) :
    Monotone fun k : ℕ ↦ (P ^ k) i d :=
  MathFinLib.monotone_pow_apply_absorbing hP hd i

theorem survivalFunction_lifeTable_rating_thm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) {d : ι} (hd : P d d = 1) {i : ι}
    (hi : i ≠ d) {n m : ℕ} (hm : m ≤ n) :
    survivalFunction (lifeTableMeasure n fun k ↦ 1 - (P ^ k) i d) (lifeTableLifetime n) m
      = 1 - (P ^ m) i d :=
  MathFinLib.survivalFunction_lifeTable_rating hP hd hi hm

end
end S8

-- qrm-student-t-density
namespace S9
section

open MeasureTheory ProbabilityTheory

theorem studentTPDFReal_eq_thm {ν : ℝ} (hν : 0 < ν) :
    IsProbabilityMeasure (studentT ν) ∧
    studentT ν = volume.withDensity (fun x ↦ ENNReal.ofReal
      (Real.Gamma ((ν + 1) / 2) / (√(ν * Real.pi) * Real.Gamma (ν / 2)) *
        (1 + x ^ 2 / ν) ^ (-(ν + 1) / 2))) ∧
    ∀ x : ℝ, studentTPDFReal ν x = Real.Gamma ((ν + 1) / 2) / (√(ν * Real.pi) * Real.Gamma (ν / 2)) *
      (1 + x ^ 2 / ν) ^ (-(ν + 1) / 2) :=
  ⟨isProbabilityMeasure_studentT hν, studentT_eq_withDensity hν,
    ProbabilityTheory.studentTPDFReal_eq hν⟩

end
end S9

-- qrm-clayton-copula
namespace S10
section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open MathFinLib

theorem claytonCopula_thm {θ : ℝ} (hθ : 0 < θ) :
    IsCopula (claytonCopula θ) ∧
    (∀ u : Fin 2 → ℝ, (∀ i, u i ∈ Ioc (0 : ℝ) 1) →
      (claytonCopula θ).real (Iic u) = claytonCopulaFun θ (u 0) (u 1)) ∧
    (∀ v : ℝ, 0 < v → v < 1 → 0 < claytonCopulaFun θ 0 v) ∧
    HasLowerTailDependence (claytonCopula θ) 0 1 (2 ^ (-1 / θ)) :=
  ⟨MathFinLib.isCopula_claytonCopula hθ, MathFinLib.claytonCopula_real_Iic hθ,
    fun _ hv hv1 ↦ MathFinLib.claytonCopulaFun_zero_coord hθ hv hv1,
    MathFinLib.hasLowerTailDependence_claytonCopula hθ⟩


end
end S10

-- mf-es-contribution-derivative-zero
namespace S11
section

open MeasureTheory MathFinLib Matrix Set WithLp

/-- The derivative of the expected-shortfall contributions is zero almost everywhere. -/
theorem es_contribution_derivative_zero {ι κ : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (P : Measure ι) [IsProbabilityMeasure P] {α : ℝ}
    (hα : α ∈ Ioo 0 1) (X : Matrix κ ι ℝ) :
    ∀ᵐ w : EuclideanSpace ℝ κ, ∃ c : EuclideanSpace ℝ κ,
      HasSecondOrderExpansionAt
        (fun v : EuclideanSpace ℝ κ ↦ expectedShortfall (v ᵥ* X) P α) c 0 w ∧
      (∀ q ∈ worstScenarios (fun L ↦ expectedShortfall L P α) (w ᵥ* X), X *ᵥ q = c) ∧
      ∀ s : EuclideanSpace ℝ κ → ι → ℝ,
        (∀ v : EuclideanSpace ℝ κ,
          s v ∈ worstScenarios (fun L ↦ expectedShortfall L P α) (v ᵥ* X)) →
        HasFDerivAt
          (fun v : EuclideanSpace ℝ κ ↦ (toLp 2 (X *ᵥ s v) : EuclideanSpace ℝ κ))
          (0 : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ) w :=
  ae_exists_contribution_eq_expectedShortfall P hα X

end
end S11
