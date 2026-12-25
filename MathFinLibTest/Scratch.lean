import MathFinLib.Insurance.SurvivalForce
import MathFinLib.Insurance.Insurance
import MathFinLib.Insurance.AnnuityValue
import MathFinLib.Insurance.SurvivalUnification
import MathFinLib.Models.BlackScholes.StrikeGreeks
import MathFinLib.Pricing.Market
import MathFinLib.Models.BlackScholes.NewtonConvergence
import MathFinLib.Models.StochVol.SABRFlochKennedyLimits
import MathFinLib.Models.Binomial.AmericanParity
import MathFinLib.Pricing.ParityBounds
import MathFinLib.Models.Credit.DefaultTime
import MathFinLib.Models.Credit.DefaultTimeMesh
import MathFinLib.Models.Credit.HazardCurve
import MathFinLib.Models.Credit.CVA
import MathFinLib.Models.Credit.DVA
import MathFinLib.Models.Credit.MixedHazardJensen
import MathFinLib.Models.Credit.Recovery
import MathFinLib.Models.Credit.JointCVA
import MathFinLib.Models.Credit.LiModel
import MathFinLib.Models.BlackScholes.AsianMarket
import MathFinLib.Models.BlackScholes.MargrabeGrounding
import MathFinLib.Models.BlackScholes.GapOption
import MathFinLib.Models.BlackScholes.CompoundOption
import MathFinLib.Models.Rates.Immunization
import MathFinLib.Models.Rates.YieldCurve
import MathFinLib.Models.Rates.VasicekMarket
import MathFinLib.Models.Rates.BondForward
import MathFinLib.Models.Jumps.JumpDiffusionDensity
import MathFinLib.Models.Bachelier.BachelierMarket
import MathFinLib.Models.BlackScholes.BisectionIV

set_option autoImplicit true

-- mf-gompertz-cumulative-force
namespace S0

open MeasureTheory ProbabilityTheory Real
open scoped NNReal
open MathFinLib

theorem gompertz_cumulative_force_thm (B c t : ℝ) (hc : c ≠ 0) :
    ∫ u in (0:ℝ)..t, B * Real.exp (c * u) =
      (B / c) * (Real.exp (c * t) - 1) ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}, Measurable X →
      (∀ s, 0 ≤ s → SurvivalModel.survivalFunction P X s
        = survivalFromIntensity (fun u ↦ B * Real.exp (c * u)) s) →
      ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → SurvivalModel.survive P X y x
        = Real.exp (-((B / c) * (Real.exp (c * (x + y)) - Real.exp (c * x)))) :=
  ⟨MathFinLib.gompertz_cumulative_force B c t hc, fun hX hS _ _ hx hy ↦
    MathFinLib.survive_gompertz hX hc hS hx hy⟩

end S0

-- mf-life-annuity-due-constant-force
namespace S1

open MathFinLib

/-- Under a constant force of mortality `m`, the life annuity-due is the annuity-certain at the
discount factor `e^{−(r + m)}`. -/
theorem life_annuity_due_constant_force_thm {r m : ℝ} (n : ℕ)
    (hv : Real.exp (-(r + m)) ≠ 1) :
    lifeAnnuityDue r (fun _ ↦ m) n =
      (1 - Real.exp (-(r + m)) ^ n) / (1 - Real.exp (-(r + m))) ∧
    ∀ v : ℝ, v ≠ 1 → ∑ k ∈ Finset.range n, v ^ k = (1 - v ^ n) / (1 - v) :=
  ⟨lifeAnnuityDue_const n hv, fun v ↦ annuityDue_closed_form v n⟩

end S1

-- mf-life-annuity-due-is-contract-value
namespace S2

open MeasureTheory MathFinLib MathFinLib.Contracts
open scoped NNReal

/-- The life annuity-due is the value, on the flat-rate discount, of the payments of one made
while the default indicator of the lifetime is zero. -/
theorem life_annuity_due_is_contract_value {Ω : Type*} {mΩ : MeasurableSpace Ω} (Q : Measure Ω) [IsProbabilityMeasure Q]
    {τ : Ω → ℝ} (hτ : Measurable τ) (r : ℝ) (μ : ℝ → ℝ) (n : ℕ)
    (hS : ∀ k < n, SurvivalModel.survivalFunction Q τ k = survivalFromIntensity μ k) :
    lifeAnnuityDue r μ n =
      (payFlows (fun k ↦ (k : ℝ≥0)) (fun k ↦ (.sub (.const 1) (.obs () k) : Payoff Unit)) n).value
        Q (fun t _ ↦ zcbPrice r 0 t) (defaultIndicator τ) :=
  lifeAnnuityDue_eq_value Q hτ r μ n hS

end S2

-- mf-force-of-mortality-hazard-rate
namespace S3

open MeasureTheory ProbabilityTheory
open MathFinLib

/-- The force of mortality of a lifetime with hazard rate `h` is `h`. -/
theorem force_of_mortality_hazard_rate
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : ℝ → ℝ} {τ : Ω → ℝ}
    (hh : Continuous h) (hnn : ∀ s, 0 ≤ h s) (hτ : Measurable τ)
    (hcdf : ∀ a, 0 ≤ a → P {ω | τ ω ≤ a} = 1 - ENNReal.ofReal (survivalFromIntensity h a)) {t : ℝ}
    (ht : 0 < t) : forceOfMortality P τ t = h t :=
  forceOfMortality_eq_hazard hh hnn hτ hcdf ht

end S3

-- mf-cash-digital-strike
namespace S4

open MathFinLib ProbabilityTheory

theorem cash_digital_strike_thm {S r σ : ℝ} (hS : 0 < S) (hσ : 0 < σ)
    {K τ : ℝ} (hK : 0 < K) (hτ : 0 < τ) :
    HasDerivAt (fun k => MathFinLib.bsCashDigitalPrice k r σ S τ)
      (-(Real.exp (-(r * τ)) * gaussianPDFReal 0 1 (MathFinLib.bsd2 S K r σ τ) /
        (K * σ * Real.sqrt τ))) K :=
  MathFinLib.hasDerivAt_bsCashDigitalPrice_K hS hσ hK hτ

/-- The chain-rule steps: `d₁` and `d₂` have the same derivative in the strike. -/
theorem bsd_strike_deriv_thm (S r σ τ : ℝ) (hS : 0 < S) (hσ : 0 < σ) (hτ : 0 < τ)
    {K : ℝ} (hK : 0 < K) :
    HasDerivAt (fun k => MathFinLib.bsd1 S k r σ τ) (-(1 / (K * σ * Real.sqrt τ))) K ∧
      HasDerivAt (fun k => MathFinLib.bsd2 S k r σ τ) (-(1 / (K * σ * Real.sqrt τ))) K :=
  ⟨MathFinLib.hasDerivAt_bsd1_K S r σ τ hS hσ hτ hK,
    MathFinLib.hasDerivAt_bsd2_K S r σ τ hS hσ hτ hK⟩
end S4

-- mf-bull-call-spread-payoff-le
namespace S5

open MeasureTheory MathFinLib MathFinLib.Contracts
open scoped NNReal

theorem bull_call_spread_price_nonneg_thm {Ω : Type*} [MeasurableSpace Ω] {M : Market Unit Ω}
    {T : ℝ≥0} {Q : Measure Ω} {r : ℝ} (hQ : M.IsPricingMeasure T Q) (hN : M.IsMoneyMarket r)
    {K₁ K₂ : ℝ} (h : K₁ ≤ K₂) :
    M.price Q (europeanCall K₂ T) ≤ M.price Q (europeanCall K₁ T) :=
  MathFinLib.Market.IsPricingMeasure.antitone_price_europeanCall hQ hN h

end S5

-- mf-newton-raphson-fixed-at-root
namespace S6

open Filter Topology MathFinLib

theorem newton_quadratic_error_and_tendsto_thm {f f' : ℝ → ℝ} {r δ m L x₀ : ℝ}
    (hroot : f r = 0) (hm0 : 0 < m) (hL : 0 ≤ L)
    (hd : ∀ y ∈ Set.Icc (r - δ) (r + δ), HasDerivAt f (f' y) y)
    (hlip : ∀ y ∈ Set.Icc (r - δ) (r + δ), ∀ w ∈ Set.Icc (r - δ) (r + δ),
      |f' y - f' w| ≤ L * |y - w|)
    (hm : ∀ y ∈ Set.Icc (r - δ) (r + δ), m ≤ |f' y|)
    (hx₀ : |x₀ - r| ≤ δ) (hbasin : L * δ ≤ m) :
    (∀ x ∈ Set.Icc (r - δ) (r + δ),
        |MathFinLib.newtonStep f f' x - r| ≤ L / (2 * m) * (x - r) ^ 2) ∧
      Tendsto (MathFinLib.newtonSeq f f' x₀) atTop (𝓝 r) ∧
      ∀ (K rate S σ T C : ℝ), 0 < K → 0 < S → 0 < σ → 0 < T → bsCallFormula K rate σ S T = C →
        ∃ ε > 0, ∃ M ≥ 0, ∀ y₀, |y₀ - σ| ≤ ε →
          Tendsto (newtonSeq (fun v ↦ bsCallFormula K rate v S T - C) (bsVega K rate S T) y₀)
            atTop (𝓝 σ) ∧
          ∀ n, |newtonSeq (fun v ↦ bsCallFormula K rate v S T - C)
                (bsVega K rate S T) y₀ (n + 1) - σ|
            ≤ M * (newtonSeq (fun v ↦ bsCallFormula K rate v S T - C)
                (bsVega K rate S T) y₀ n - σ) ^ 2 :=
  ⟨fun _ hx => MathFinLib.newtonStep_quadratic_error hroot hm0 hL hd hlip hm hx,
    MathFinLib.newtonSeq_tendsto_root hroot hm0 hL hd hlip hm hx₀ hbasin,
    fun _ _ _ _ _ _ hK hS hσ hT hC => impliedVol_newton_converges hK hS hσ hT hC⟩

end S6

-- mf-sabr-fk-y-beta-one-limit
namespace S7

open MathFinLib Filter Topology

theorem sabr_fk_y_beta_one_thm {F k : ℝ} (hF : 0 < F) (hk : 0 < k) :
    Tendsto (fun β ↦ sabrFKY F k β) (𝓝[≠] 1) (𝓝 (-Real.log (F / k))) ∧
      ∀ α ρ ν : ℝ, F ≠ k → α ≠ 0 → |ρ| < 1 → ν ≠ 0 →
        Tendsto (fun β ↦ sabrFKOmega0 F k α ρ ν (sabrFKY F k β)) (𝓝[≠] 1)
          (𝓝 (sabrImpliedVol k F α 1 ρ ν 0)) :=
  ⟨tendsto_sabrFKY_beta_one hF hk, fun _ _ _ hFk hα hρ hν ↦
    tendsto_sabrFKOmega0_beta_one hF hk hFk hα hρ hν⟩

end S7

-- mf-sabr-fk-omega0-nu-zero-limit
namespace S8

open MathFinLib Filter Topology

theorem sabr_fk_omega0_nu_zero_thm {F k α ρ β : ℝ} (hα : α ≠ 0) (hρ : ρ ≠ 1)
    (hy : sabrFKY F k β ≠ 0) :
    Tendsto (fun ν ↦ sabrFKOmega0 F k α ρ ν (sabrFKY F k β)) (𝓝[≠] 0)
      (𝓝 (-α * Real.log (F / k) / sabrFKY F k β)) ∧
      (0 < F → β ≠ 1 →
        Tendsto (fun k' ↦ -α * Real.log (F / k') / sabrFKY F k' β) (𝓝[≠] F)
          (𝓝 (sabrBackbone F α β))) :=
  ⟨tendsto_sabrFKOmega0_nu_zero hα hρ hy, fun hF hβ ↦
    tendsto_sabrFKOmega0_nu_zero_atm hF hβ α⟩

end S8

-- mf-parity-corollaries
namespace S9

open MeasureTheory
open scoped NNReal
open MathFinLib MathFinLib.Contracts

/-- **Corollaries of put–call parity, in every model with a dividend yield `q`**: the lower bounds
of the call and the put, the forward from one strike and the discount factor from two. -/
theorem parity_corollaries {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω}
    [IsProbabilityMeasure Q] {𝓕 : Filtration ℝ≥0 mΩ} {D : ℝ≥0 → ℝ} {X : Unit → ℝ≥0 → Ω → ℝ}
    {S₀ q : ℝ} {T : ℝ≥0} (hD : 0 < D T) (hD₀ : D 0 = 1) (hX₀ : ∀ ω, X () 0 ω = S₀)
    (hM : Martingale (fun (t : ℝ≥0) ω ↦ Real.exp (q * t) * D t * X () t ω) 𝓕 Q)
    (C P : ℝ → ℝ) (hC : ∀ K, C K = (europeanCall K T).value Q (fun t _ ↦ D t) X)
    (hP : ∀ K, P K = (europeanPut K T).value Q (fun t _ ↦ D t) X) :
    (∀ K, max (S₀ * Real.exp (-(q * T)) - K * D T) 0 ≤ C K) ∧
    (∀ K, max (K * D T - S₀ * Real.exp (-(q * T))) 0 ≤ P K) ∧
    (∀ K F, (forward F T).value Q (fun t _ ↦ D t) X = 0 ↔ F = K + (C K - P K) / D T) ∧
    ∀ K₁ K₂, K₁ ≠ K₂ → D T = ((C K₁ - P K₁) - (C K₂ - P K₂)) / (K₂ - K₁) := by
  have hX := (integrable_integral_discounted_of_yield_martingale (T := T) hM hD₀ hX₀).1
  simp only [hC, hP]
  exact ⟨fun _ ↦ value_europeanCall_ge_of_yield_martingale hD.le hM hD₀ hX₀,
    fun _ ↦ value_europeanPut_ge_of_yield_martingale hD.le hM hD₀ hX₀,
    value_forward_eq_zero_iff_of_integral hD.ne' hX, fun _ _ ↦ discount_eq_of_two_strikes hX⟩

/-- **Model-free bounds in a market**, under every pricing measure, for a call and a put paid at
`T` on an asset quoted at `x₀`; `Z` is the price of the zero-coupon bond paying at `T`. -/
theorem market_price_bounds {Ω : Type*} {mΩ : MeasurableSpace Ω} {M : Market Unit Ω} {T : ℝ≥0}
    {Q : Measure Ω} (hQ : M.IsPricingMeasure T Q) {n₀ x₀ K : ℝ} (hN₀ : ∀ ω, M.numeraire 0 ω = n₀)
    (h0 : ∀ᵐ ω ∂Q, M.asset () 0 ω = x₀) (hD : Integrable (M.deflator T) Q)
    (hS : ∀ᵐ ω ∂Q, 0 ≤ M.asset () T ω) (hK : 0 ≤ K) :
    M.price Q (europeanCall K T)
        ∈ Set.Icc (max (x₀ - K * M.price Q (zeroCouponBond T)) 0) x₀ ∧
      M.price Q (europeanPut K T)
        ∈ Set.Icc (max (K * M.price Q (zeroCouponBond T) - x₀) 0)
          (K * M.price Q (zeroCouponBond T)) :=
  have hl := MathFinLib.Market.IsPricingMeasure.le_price_european hQ hN₀ h0 hD K
  have hu := MathFinLib.Market.IsPricingMeasure.price_european_le hQ hN₀ h0 hD hS hK
  ⟨⟨hl.1, hu.1⟩, hl.2, hu.2⟩

/-- **American put–call parity bounds in the binomial tree**: `S − K ≤ C − P ≤ S − K e^{−nr}`. -/
theorem american_parity_bounds {u d r K : ℝ} (h : BinomialNoArb u d r) (hr : 0 ≤ r) (hK : 0 ≤ K)
    (n : ℕ) (S : ℝ) :
    S - K ≤ americanPrice u d r (fun x ↦ max (x - K) 0) n S
        - americanPrice u d r (fun x ↦ max (K - x) 0) n S ∧
      americanPrice u d r (fun x ↦ max (x - K) 0) n S
        - americanPrice u d r (fun x ↦ max (K - x) 0) n S ≤ S - K * Real.exp (-(n : ℝ) * r) :=
  americanPrice_call_sub_put_mem_Icc h hr hK n S

end S9

-- mf-contract-cds-cox-default-time
namespace S10

open MeasureTheory ProbabilityTheory
open scoped NNReal
open MathFinLib MathFinLib.Contracts MathFinLib.Cox

/-- The protection buyer's CDS on a payment grid, priced against the Cox default time. -/
theorem value_cdsBuyer_coxDefaultTime' {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {h : ℝ → ℝ} (hh : Continuous h) (hpos : ∀ s, 0 < h s)
    (hdiv : Filter.Tendsto (cumHazard h) Filter.atTop Filter.atTop) {ξ : Ω → ℝ}
    (hξmeas : Measurable ξ) (hξlaw : Measure.map ξ μ = expMeasure 1) (D : ℝ≥0 → ℝ)
    (t : ℕ → ℝ≥0) (s R : ℝ) (n : ℕ) :
    (cdsBuyer t s R n).value μ (fun t _ ↦ D t) (defaultIndicator (coxDefaultTime h ξ))
      = (1 - R) * ∑ i ∈ Finset.range n,
            D (t (i + 1)) * (survivalFromIntensity h (t i) - survivalFromIntensity h (t (i + 1)))
        - s * ∑ i ∈ Finset.range n,
            D (t (i + 1)) * (((t (i + 1) : ℝ) - t i) * survivalFromIntensity h (t (i + 1))) :=
  value_cdsBuyer_coxDefaultTime hh hpos hdiv hξmeas hξlaw D t s R n

end S10

-- mf-contract-cds-losses-mesh-limit
namespace S11

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
open MathFinLib MathFinLib.Contracts

/-- The grid CDS losses converge to the continuous protection-leg kernel as the mesh vanishes. -/
theorem tendsto_cdsLossesGrid' {h : ℝ → ℝ} (hh : Continuous h) (hpos : ∀ s, 0 < h s) (r T : ℝ)
    {t : ℕ → ℕ → ℝ≥0} {n : ℕ → ℕ} {δ : ℕ → ℝ}
    (hgrid : ∀ k, IsGridOfMesh (t k) (n k) T (δ k)) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun k ↦ cdsLossesGrid (fun u : ℝ≥0 ↦ Real.exp (-(r * u))) (survivalFromIntensity h)
      (t k) (n k)) atTop (𝓝 (Cox.cdsLosses r h T)) :=
  tendsto_cdsLossesGrid hh hpos r T hgrid hδ

end S11

-- mf-hazard-survival-const
namespace S12

open MeasureTheory ProbabilityTheory Real
open scoped NNReal
open MathFinLib

theorem hazardSurvival_eq_const_survival_thm (h_0 T : ℝ) :
    MathFinLib.survivalFromIntensity (fun _ => h_0) T =
      MathFinLib.survivalProbability h_0 0 T :=
  MathFinLib.survivalFromIntensity_const_eq_survivalProbability h_0 T

end S12

-- mf-credit-spread-time-avg-hazard
namespace S13

open MeasureTheory ProbabilityTheory Real
open scoped NNReal
open MathFinLib

/-- **Credit spread = time-averaged hazard** — definitional given
    `S := exp(−H)` (`Real.log_exp`); paired below with the substantive FTC
    recovery that grounds the model. -/
theorem creditSpread_eq_time_avg_hazard_thm {h : ℝ → ℝ} {T : ℝ} (hT : 0 < T) :
    -Real.log (MathFinLib.survivalFromIntensity h T) / T = MathFinLib.cumHazard h T / T :=
  MathFinLib.creditSpread_eq_time_avg_hazard hT

/-- **Hazard recovered from the survival curve** (the substantive direction):
    `h(t) = −d/dt log S(t)` for continuous `h`, by the FTC through the
    `ExponentialDiscount` principle. -/
theorem hazard_recovers_from_survival_thm {h : ℝ → ℝ} (t : ℝ)
    (hh : Continuous h) :
    HasDerivAt (fun s => -(Real.log (MathFinLib.survivalFromIntensity h s))) (h t) t :=
  MathFinLib.hasDerivAt_neg_log_survivalFromIntensity hh t
end S13

-- mf-cva-gaussian-exposure
namespace S14

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open MathFinLib

/-- CVA with a Gaussian exposure profile under independence of exposure and default. -/
theorem cva_gaussian_exposure {Ω₁ Ω₂ : Type*} {m₁ : MeasurableSpace Ω₁}
    {m₂ : MeasurableSpace Ω₂} {ν : Measure Ω₁} {μ : Measure Ω₂} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] {h : ℝ → ℝ} (hh : Continuous h) (hnn : ∀ s, 0 ≤ h s)
    {τ : Ω₂ → ℝ} (hτ : Measurable τ)
    (hcdf : ∀ a, 0 ≤ a → μ {ω | τ ω ≤ a} = 1 - ENNReal.ofReal (survivalFromIntensity h a))
    {D : ℝ → ℝ} (hD : Measurable D) {C : ℝ} (hDb : ∀ s, |D s| ≤ C) {m σ : ℝ → ℝ}
    (hm : Measurable m) (hσ : Measurable σ) {M S : ℝ} (hmb : ∀ s, |m s| ≤ M)
    (hσpos : ∀ s, 0 < σ s) (hσb : ∀ s, σ s ≤ S) {Z : Ω₁ → ℝ} (hZm : Measurable Z)
    (hZ : HasLaw Z (gaussianReal 0 1) ν) (LGD : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    CVA.cva LGD D (fun s ω ↦ m s + σ s * √s * Z ω) τ T.toNNReal ν μ
      = LGD * ∫ s in (0:ℝ)..T, D s * (m s * Phi (m s / (σ s * √s))
          + σ s * √s * gaussianPDFReal 0 1 (m s / (σ s * √s))) * DefaultDensity.defaultDensity h s :=
  MathFinLib.CVA.cva_gaussian hh hnn hτ hcdf hD hDb hm hσ hmb hσpos hσb hZm hZ LGD hT


end S14

-- mf-survival-tpx-hazard
namespace S15

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open MathFinLib

/-- `ₜpₓ = exp(−∫ₓ^{x+t} h)` for a lifetime with hazard `h`. -/
theorem survive_hazard {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : ℝ → ℝ} {τ : Ω → ℝ} (hh : Continuous h) (hnn : ∀ s, 0 ≤ h s)
    (hτ : Measurable τ)
    (hcdf : ∀ a, 0 ≤ a → P {ω | τ ω ≤ a} = 1 - ENNReal.ofReal (survivalFromIntensity h a)) {x t : ℝ}
    (hx : 0 ≤ x) (ht : 0 ≤ t) :
    SurvivalModel.survive P τ t x = Real.exp (-∫ s in x..x + t, h s) :=
  MathFinLib.survive_eq_exp_neg_integral hh hnn hτ hcdf hx ht


end S15

-- mf-dva-cva-mirror
namespace S16

open MeasureTheory ProbabilityTheory
open MathFinLib

/-- DVA is the integral of the expected negative exposure against the bank's default density. -/
theorem dva_eq_integral_expected_negative_exposure {Ω₁ Ω₂ : Type*} {m₁ : MeasurableSpace Ω₁}
    {m₂ : MeasurableSpace Ω₂} {ν : Measure Ω₁} {μ : Measure Ω₂} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] {h : ℝ → ℝ} (hh : Continuous h) (hnn : ∀ s, 0 ≤ h s)
    {τBank : Ω₂ → ℝ} (hτ : Measurable τBank)
    (hcdf : ∀ a, 0 ≤ a → μ {ω | τBank ω ≤ a} = 1 - ENNReal.ofReal (survivalFromIntensity h a))
    {D : ℝ → ℝ} (hD : Measurable D) {V : ℝ → Ω₁ → ℝ} (hV : Measurable (Function.uncurry V))
    (LGDBank : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hint : Integrable (fun p : Ω₁ × Ω₂ ↦
      (Set.Iic T).indicator D (τBank p.2) * max (-V (τBank p.2) p.1) 0) (ν.prod μ)) :
    CVA.dva LGDBank D V τBank T.toNNReal ν μ
      = LGDBank * ∫ s in (0:ℝ)..T,
          D s * CVA.expectedNegativeExposure V ν s * DefaultDensity.defaultDensity h s :=
  CVA.dva_eq_integral_expectedNegativeExposure hh hnn hτ hcdf hD hV LGDBank hT hint

end S16

-- mf-mixed-hazard-jensen
namespace S17

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal
open MathFinLib

/-- Jensen for the mixed survival: a random intensity survives better than its own average. -/
theorem mixed_survival_jensen {Ω₁ : Type*} [MeasurableSpace Ω₁] {μ₁ : Measure Ω₁}
    [IsProbabilityMeasure μ₁] {h : ℝ → Ω₁ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hmeas : Measurable fun p : Ω₁ × ℝ ↦ h p.2 p.1) (hnn : ∀ s ω, 0 ≤ h s ω)
    (hωint : ∀ᵐ ω ∂μ₁, IntervalIntegrable (fun s ↦ h s ω) volume 0 T)
    (hΛint : Integrable (fun ω ↦ ∫ s in (0)..T, h s ω) μ₁) :
    ENNReal.ofReal (survivalFromIntensity (fun s ↦ ∫ ω : Ω₁, h s ω ∂μ₁) T)
      ≤ ∫⁻ ω : Ω₁, ENNReal.ofReal (Real.exp (-(∫ s in (0)..T, h s ω))) ∂μ₁ :=
  MathFinLib.Cox.cox_mixingSurvival_ge_meanIntensitySurvival hT hmeas hnn hωint hΛint

/-- The strict dichotomy of Bagaria's Calc. 16.10: strict unless the integrated intensity is a.s. its mean. -/
theorem mixed_survival_strict_or_const {Ω₁ : Type*} [MeasurableSpace Ω₁] {μ₁ : Measure Ω₁}
    [IsProbabilityMeasure μ₁] {h : ℝ → Ω₁ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hmeas : Measurable fun p : Ω₁ × ℝ ↦ h p.2 p.1) (hnn : ∀ s ω, 0 ≤ h s ω)
    (hωint : ∀ᵐ ω ∂μ₁, IntervalIntegrable (fun s ↦ h s ω) volume 0 T)
    (hΛint : Integrable (fun ω ↦ ∫ s in (0)..T, h s ω) μ₁) :
    (∀ᵐ ω ∂μ₁, (∫ s in (0)..T, h s ω) = ∫ s in (0)..T, ∫ ω' : Ω₁, h s ω' ∂μ₁)
    ∨ ENNReal.ofReal (survivalFromIntensity (fun s ↦ ∫ ω : Ω₁, h s ω ∂μ₁) T)
        < ∫⁻ ω : Ω₁, ENNReal.ofReal (Real.exp (-(∫ s in (0)..T, h s ω))) ∂μ₁ :=
  MathFinLib.Cox.cox_mixingSurvival_gt_or_intensityConst hT hmeas hnn hωint hΛint

/-- The Cox default time's survival probability obeys the same lower bound. -/
theorem mixed_survival_cox_prob {Ω₁ : Type*} [MeasurableSpace Ω₁] {μ₁ : Measure Ω₁}
    [IsProbabilityMeasure μ₁] {h : ℝ → Ω₁ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hmeas : Measurable fun p : Ω₁ × ℝ ↦ h p.2 p.1) (hnn : ∀ s ω, 0 ≤ h s ω)
    (hωint : ∀ᵐ ω ∂μ₁, IntervalIntegrable (fun s ↦ h s ω) volume 0 T)
    (hΛint : Integrable (fun ω ↦ ∫ s in (0)..T, h s ω) μ₁) {τ : Ω₁ × ℝ → ℝ}
    (hτ : ∀ p : Ω₁ × ℝ, T < τ p ↔ (∫ s in (0)..T, h s p.1) < p.2) :
    (μ₁.prod (ProbabilityTheory.expMeasure 1)) {p : Ω₁ × ℝ | T < τ p}
      ≥ ENNReal.ofReal (survivalFromIntensity (fun s ↦ ∫ ω : Ω₁, h s ω ∂μ₁) T) :=
  MathFinLib.Cox.cox_mixedSurvival_ge_meanIntensitySurvival hT hmeas hnn hωint hΛint hτ

end S17

-- mf-recovery-conventions
namespace S18

open MeasureTheory
open scoped NNReal

theorem rmv_split {r lam L : ℝ → ℝ} (T : ℝ) (hr : IntervalIntegrable r volume 0 T)
    (hlamL : IntervalIntegrable (fun s ↦ lam s * L s) volume 0 T) :
    MathFinLib.survivalFromIntensity (fun s ↦ r s + lam s * L s) T
      = Real.exp (-(∫ s in (0:ℝ)..T, r s)) * MathFinLib.survivalFromIntensity (fun s ↦ lam s * L s) T :=
  MathFinLib.hazardSurvival_lossHazard_split T hr hlamL

theorem rtv_value {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω}
    [IsProbabilityMeasure Q] {τ : Ω → ℝ} {S : ℝ → ℝ} (hτ : Measurable τ)
    (hS : ∀ u : ℝ≥0, Q.real {ω | τ ω ≤ u} = 1 - S u) (D : ℝ≥0 → ℝ) (T : ℝ≥0) (R : ℝ) :
    (MathFinLib.Contracts.treasuryRecoveryBond T R).value Q (fun t _ ↦ D t)
        (MathFinLib.Contracts.defaultIndicator τ)
      = D T * (R + (1 - R) * S T) :=
  MathFinLib.Contracts.value_treasuryRecoveryBond hτ hS D T R

end S18

-- mf-joint-cva-independent-density-specialization
namespace S19

open MathFinLib MathFinLib.Contracts MathFinLib.CVA MeasureTheory ProbabilityTheory Set
open scoped NNReal

variable {Ω₁ Ω₂ : Type*} {m₁ : MeasurableSpace Ω₁} {m₂ : MeasurableSpace Ω₂}
  {ν : Measure Ω₁} {μ : Measure Ω₂}

theorem joint_cva_independent_density_specialization [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {h : ℝ → ℝ} (hh : Continuous h) (hnn : ∀ s, 0 ≤ h s)
    {τ : Ω₂ → ℝ} (hτ : Measurable τ)
    (hcdf : ∀ a, 0 ≤ a → μ {ω | τ ω ≤ a} = 1 - ENNReal.ofReal (survivalFromIntensity h a))
    {D : ℝ → ℝ} (hD : Measurable D) {V : ℝ → Ω₁ → ℝ}
    (hV : Measurable (Function.uncurry V)) (T : ℝ≥0) (LGD : ℝ)
    (hint : Integrable
      (fun p : Ω₁ × Ω₂ ↦ (Iic (T : ℝ)).indicator D (τ p.2) * max (V (τ p.2) p.1) 0)
      (ν.prod μ)) :
    valueOfDefaultLoss (ν.prod μ) (fun t _ ↦ D t) (fun t p ↦ V t p.1)
      (fun p ↦ (τ p.2).toNNReal) T LGD =
      LGD * ∫ s in (0 : ℝ)..(T : ℝ), D s * expectedExposure V ν s *
        DefaultDensity.defaultDensity h s :=
  CVA.valueOfDefaultLoss_prod_eq_density hh hnn hτ hcdf hD hV T LGD hint

end S19

-- mf-li-default-times-gaussian-copula
namespace S20

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open MathFinLib

/-- The percentile-to-percentile transformation and the survival function of each default time. -/
theorem li_default_time_margin {n : ℕ} {ρ : ℝ} {h : ℝ → ℝ} (hh : Continuous h)
    (hpos : ∀ s, 0 < h s) (hdiv : Tendsto (cumHazard h) atTop atTop) (hρ : ρ ∈ Icc (-1) 1) :
    (∀ x t, liDefaultTime h x ≤ t ↔ Phi x ≤ 1 - survivalFromIntensity h t) ∧
    ∀ (i : Fin n) (t : ℝ), 0 ≤ t →
      stdNormalFactors n {z | t < liDefaultTime h (gaussianFactorVec ρ z i)} =
        ENNReal.ofReal (survivalFromIntensity h t) :=
  ⟨MathFinLib.liDefaultTime_le_iff hh hpos hdiv,
    fun i _ ht ↦ MathFinLib.measure_lt_liDefaultTime_gaussianFactorVec hh hpos hdiv hρ i ht⟩

/-- The copula and the joint distribution function of the default times. -/
theorem li_default_times_joint {n : ℕ} {ρ : ℝ} {h : Fin n → ℝ → ℝ} (hh : ∀ i, Continuous (h i))
    (hpos : ∀ i s, 0 < h i s) (hdiv : ∀ i, Tendsto (cumHazard (h i)) atTop atTop)
    (hρ : ρ ∈ Icc (-1) 1) :
    copulaOf (fun z i ↦ liDefaultTime (h i) (gaussianFactorVec ρ z i)) (stdNormalFactors n) =
      gaussianFactorCopula n ρ ∧
    ∀ t : Fin n → ℝ,
      (stdNormalFactors n).real {z | ∀ i, liDefaultTime (h i) (gaussianFactorVec ρ z i) ≤ t i} =
        (gaussianFactorCopula n ρ).real (Iic fun i ↦ 1 - survivalFromIntensity (h i) (t i)) :=
  ⟨MathFinLib.copulaOf_liDefaultTime hh hpos hdiv ρ,
    MathFinLib.measureReal_liDefaultTime_le hh hpos hdiv hρ⟩


end S20

-- mf-asian-geom-price-le-arith
namespace S21

open MeasureTheory ProbabilityTheory Real
open scoped NNReal
open MathFinLib

/-- **The arithmetic Asian call is bounded below by the geometric-Asian closed form.**
Re-exports `MathFinLib.geomAsianN_bsCallPrice_le_arith`. -/
theorem asian_geom_price_le_arith
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ) (T : ℝ≥0) {n : ℕ} (hn : 0 < n)
    (τ : Fin n → ℝ≥0) (hτT : ∀ i, τ i ≤ T)
    (S₀ K r σ Tmat : ℝ) (hS₀ : 0 < S₀) (hK : 0 < K) (hσ : 0 < σ) (hTmat : 0 < Tmat)
    (hV : 0 < geomAsianVar τ) :
    bsCallPrice K r (geomAsianEffVol σ Tmat τ) (geomAsianEffSpot S₀ r σ Tmat τ) Tmat ≤
      ∫ ω, Real.exp (-r * Tmat) *
        max ((∑ i, S₀ * Real.exp ((r - σ ^ 2 / 2) * (τ i : ℝ) + σ * B (τ i) ω)) / n - K) 0
        ∂μ ∧
    ∀ (m : ℕ) (x : Fin m → ℝ) (L : ℝ), (∀ i, 0 ≤ x i) → 0 < m →
      max ((∏ i, x i ^ ((m : ℝ)⁻¹)) - L) 0 ≤ max ((∑ i, x i) / m - L) 0 :=
  ⟨MathFinLib.geomAsianN_bsCallPrice_le_arith hB T hn τ hτT S₀ K r σ Tmat hS₀ hK hσ hTmat hV,
    fun _ x L hx hm ↦ MathFinLib.asian_payoff_geom_le_arith_n x hx hm L⟩


open MeasureTheory ProbabilityTheory
open scoped NNReal
open MathFinLib MathFinLib.AsianAverageStrike MathFinLib.Contracts MathFinLib.Contracts.BlackScholes

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W μ) (hm : ∀ t, Measurable (W t))

include hW

example {T : ℝ≥0} {n : ℕ} (hn : 0 < n) (τ : Fin n → ℝ≥0)
    (hτ : ∀ i, τ i ≤ T) {S K r σ : ℝ} (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ)
    (hT : 0 < (T : ℝ)) (hV : 0 < geomAsianVar τ) :
    bsCallPrice K r (geomAsianEffVol σ T τ) (geomAsianEffSpot S r σ T τ) T ≤
      (market μ hm S r r σ).price μ (arithAsianCall K T τ) :=
  MathFinLib.Contracts.BlackScholes.geomAsian_le_arithAsian_price hW hm hn τ hτ hS hK hσ hT hV

end S21

-- mf-margrabe-normalized-spread-normal
namespace S22

open MeasureTheory ProbabilityTheory
open MathFinLib

/-- **The Margrabe spread driver is standard normal, and the tilted ratio call is the Margrabe
price.** -/
theorem margrabe_normalized_spread_std {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {W₁ W₂ : Ω → ℝ} {σ₁ σ₂ ρ σeff S1 S2 r T c : ℝ}
    (hjoint : HasGaussianLaw (fun ω ↦ (W₁ ω, W₂ ω)) P)
    (hW₁meas : Measurable W₁) (hW₂meas : Measurable W₂)
    (hW₁ : HasLaw W₁ (gaussianReal 0 1) P) (hW₂ : HasLaw W₂ (gaussianReal 0 1) P)
    (hcov : cov[W₁, W₂; P] = ρ) (hS1 : 0 < S1) (hS2 : 0 < S2) (hσeff : 0 < σeff) (hT : 0 < T)
    (hσeff_sq : σeff ^ 2 = σ₁ ^ 2 + σ₂ ^ 2 - 2 * ρ * σ₁ * σ₂)
    (hc : c = (ρ * σ₁ * σ₂ - σ₂ ^ 2) * Real.sqrt T / σeff) :
    HasLaw (fun ω ↦ (σ₁ * W₁ ω - σ₂ * W₂ ω) / σeff) (gaussianReal 0 1) P ∧
    ∃ (Q : Measure Ω) (_ : IsProbabilityMeasure Q),
      Q = P.withDensity (fun ω ↦
        ENNReal.ofReal (Real.exp (c * ((σ₁ * W₁ ω - σ₂ * W₂ ω) / σeff) - c ^ 2 / 2))) ∧
      S2 * ∫ ω, max (bsTerminal S1 r σ₁ T (W₁ ω) / bsTerminal S2 r σ₂ T (W₂ ω) - 1) 0 ∂Q
        = margrabeFormula S1 S2 σeff T :=
  ⟨MathFinLib.normalizedSpread_hasLaw_std hjoint hW₁meas hW₂meas hW₁ hW₂ hcov hσeff hσeff_sq,
    MathFinLib.margrabe_price_of_gaussian hjoint hW₁meas hW₂meas hW₁ hW₂ hcov hS1 hS2 hσeff hT
      hσeff_sq hc⟩

end S22

-- mf-gap-option-price
namespace S23

open MeasureTheory ProbabilityTheory MathFinLib MathFinLib.Contracts
open MathFinLib.Contracts.BlackScholes
open scoped NNReal

/-- **The gap option in the Black–Scholes market**, under every pricing measure up to a horizon
`U ≥ T` and with a dividend yield `q`: the call (`η = 1`) or put (`η = −1`) formula with `d₁, d₂` at
the trigger `K₂` and the cash leg at the strike `K₁`. Re-exports
`price_gapOption_of_isPricingMeasure`. -/
theorem gap_option_price {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal W μ) (hW : ∀ t, Measurable (W t))
    (hWc : ∀ ω, Continuous fun s : ℝ≥0 ↦ W s ω) {S K₂ m r σ : ℝ} {T U : ℝ≥0} {R : Measure Ω}
    (hR : (market μ hW S m r σ).IsPricingMeasure U R) (isCall : Bool) (K₁ q : ℝ) (hS : 0 < S)
    (hK₂ : 0 < K₂) (hσ : 0 < σ) (hT : 0 < T) (hU : T ≤ U) :
    (market μ hW S m r σ).price R (ExDividendClaim.mk q (bif isCall then gapCall K₁ K₂ T else gapPut K₁ K₂ T)) =
      (exerciseSide isCall).eta *
        (S * Real.exp (-q * T) * Phi ((exerciseSide isCall).eta * bsd1 S K₂ (r - q) σ T) -
          K₁ * Real.exp (-r * T) * Phi ((exerciseSide isCall).eta * bsd2 S K₂ (r - q) σ T)) :=
  price_gapOption_of_isPricingMeasure hB hW hWc hR isCall K₁ q hS hK₂ hσ hT hU

/-- **The price of the contract `gapCall`.** Re-exports `price_gapCall_of_isPricingMeasure`. -/
theorem gap_call_price {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal W μ) (hW : ∀ t, Measurable (W t))
    (hWc : ∀ ω, Continuous fun s : ℝ≥0 ↦ W s ω) {S K₂ m r σ : ℝ} {T U : ℝ≥0} {R : Measure Ω}
    (hR : (market μ hW S m r σ).IsPricingMeasure U R) (K₁ q : ℝ) (hS : 0 < S)
    (hK₂ : 0 < K₂) (hσ : 0 < σ) (hT : 0 < T) (hU : T ≤ U) :
    (market μ hW S m r σ).price R (ExDividendClaim.mk q (gapCall K₁ K₂ T)) =
      S * Real.exp (-q * T) * Phi (bsd1 S K₂ (r - q) σ T) -
        K₁ * Real.exp (-r * T) * Phi (bsd2 S K₂ (r - q) σ T) :=
  price_gapCall_of_isPricingMeasure hB hW hWc hR K₁ q hS hK₂ hσ hT hU

/-- **The price of the contract `gapPut`.** Re-exports `price_gapPut_of_isPricingMeasure`. -/
theorem gap_put_price {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal W μ) (hW : ∀ t, Measurable (W t))
    (hWc : ∀ ω, Continuous fun s : ℝ≥0 ↦ W s ω) {S K₂ m r σ : ℝ} {T U : ℝ≥0} {R : Measure Ω}
    (hR : (market μ hW S m r σ).IsPricingMeasure U R) (K₁ q : ℝ) (hS : 0 < S)
    (hK₂ : 0 < K₂) (hσ : 0 < σ) (hT : 0 < T) (hU : T ≤ U) :
    (market μ hW S m r σ).price R (ExDividendClaim.mk q (gapPut K₁ K₂ T)) =
      K₁ * Real.exp (-r * T) * Phi (-bsd2 S K₂ (r - q) σ T) -
        S * Real.exp (-q * T) * Phi (-bsd1 S K₂ (r - q) σ T) :=
  price_gapPut_of_isPricingMeasure hB hW hWc hR K₁ q hS hK₂ hσ hT hU

end S23

-- mf-compound-option-geske
namespace S24

open MeasureTheory ProbabilityTheory MathFinLib MathFinLib.Contracts
open MathFinLib.Contracts.BlackScholes
open scoped NNReal

/-- **Geske's formula for a call on a call** under every pricing measure, with a dividend yield `q`,
at the critical price `L` where the underlying call is worth `K₁`. Re-exports
`price_callOnCall_of_isPricingMeasure`. -/
theorem geske_call_on_call {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal W μ) (hW : ∀ t, Measurable (W t))
    (hWc : ∀ ω, Continuous fun s : ℝ≥0 ↦ W s ω) {S K₁ K₂ m r σ : ℝ} {T₁ T₂ U : ℝ≥0}
    {R : Measure Ω} (hR : (market μ hW S m r σ).IsPricingMeasure U R) (q : ℝ) (hS : 0 < S)
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hσ : 0 < σ) (hT₁ : 0 < T₁) (hT : T₁ < T₂) (hU : T₁ ≤ U) :
    ∃ L, 0 < L ∧ bsDivCallFormula K₂ r q σ L (T₂ - T₁) = K₁ ∧
      (market μ hW S m r σ).price R
          (ExDividendClaim.mk q (compoundOption true true K₁ K₂ r q σ T₁ T₂)) =
        S * Real.exp (-q * T₂) * bivariateNormalCDF (bsd1 S L (r - q) σ T₁)
            (bsd1 S K₂ (r - q) σ T₂) √(T₁ / T₂) -
          K₂ * Real.exp (-r * T₂) * bivariateNormalCDF (bsd2 S L (r - q) σ T₁)
            (bsd2 S K₂ (r - q) σ T₂) √(T₁ / T₂) -
          Real.exp (-r * T₁) * K₁ * Phi (bsd2 S L (r - q) σ T₁) :=
  price_callOnCall_of_isPricingMeasure hB hW hWc hR q hS hK₁ hK₂ hσ hT₁ hT hU

/-- **The four compound options**, at a given critical price `L`: `φ = 1` buys and `φ = −1` sells
the underlying option, which is a call for `ψ = 1` and a put for `ψ = −1`. Re-exports
`price_compoundOption_of_isPricingMeasure`. -/
theorem compound_option_price {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal W μ)
    (hW : ∀ t, Measurable (W t)) (hWc : ∀ ω, Continuous fun s : ℝ≥0 ↦ W s ω)
    {S K₁ K₂ m r q σ L : ℝ} {T₁ T₂ U : ℝ≥0} {R : Measure Ω}
    (hR : (market μ hW S m r σ).IsPricingMeasure U R) (isCall₁ isCall₂ : Bool) (hS : 0 < S)
    (hK₂ : 0 < K₂) (hσ : 0 < σ) (hT₁ : 0 < T₁) (hT : T₁ < T₂) (hU : T₁ ≤ U) (hL : 0 < L)
    (hLK : bsDivOptionFormula isCall₂ K₂ r q σ L (T₂ - T₁) = K₁) :
    (market μ hW S m r σ).price R
        (ExDividendClaim.mk q (compoundOption isCall₁ isCall₂ K₁ K₂ r q σ T₁ T₂)) =
      let φ := (exerciseSide isCall₁).eta
      let ψ := (exerciseSide isCall₂).eta
      φ * ψ * (S * Real.exp (-q * T₂) * bivariateNormalCDF (φ * ψ * bsd1 S L (r - q) σ T₁)
            (ψ * bsd1 S K₂ (r - q) σ T₂) (φ * √(T₁ / T₂)) -
          K₂ * Real.exp (-r * T₂) * bivariateNormalCDF (φ * ψ * bsd2 S L (r - q) σ T₁)
            (ψ * bsd2 S K₂ (r - q) σ T₂) (φ * √(T₁ / T₂))) -
        φ * K₁ * Real.exp (-r * T₁) * Phi (φ * ψ * bsd2 S L (r - q) σ T₁) :=
  price_compoundOption_of_isPricingMeasure hB hW hWc hR isCall₁ isCall₂ hS hK₂ hσ hT₁ hT hU hL hLK

/-- **Parity of compound options**: the right to buy less the right to sell is worth the underlying
option less the discounted strike `K₁`, with no critical price. Re-exports
`price_compoundOption_sub_of_isPricingMeasure`. -/
theorem compound_option_parity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal W μ)
    (hW : ∀ t, Measurable (W t)) (hWc : ∀ ω, Continuous fun s : ℝ≥0 ↦ W s ω)
    {S K₂ m r σ : ℝ} {T₁ T₂ U : ℝ≥0} {R : Measure Ω}
    (hR : (market μ hW S m r σ).IsPricingMeasure U R) (isCall₂ : Bool) (K₁ q : ℝ) (hS : 0 < S)
    (hK₂ : 0 < K₂) (hσ : 0 < σ) (hT : T₁ < T₂) (hU : T₁ ≤ U) :
    (market μ hW S m r σ).price R
          (ExDividendClaim.mk q (compoundOption true isCall₂ K₁ K₂ r q σ T₁ T₂)) -
        (market μ hW S m r σ).price R
          (ExDividendClaim.mk q (compoundOption false isCall₂ K₁ K₂ r q σ T₁ T₂)) =
      bsDivOptionFormula isCall₂ K₂ r q σ S T₂ - K₁ * Real.exp (-r * T₁) :=
  price_compoundOption_sub_of_isPricingMeasure hB hW hWc hR isCall₂ K₁ q hS hK₂ hσ hT hU

/-- **The payoff is an option on the market price of the underlying option.** Without dividends, at
`T₁` the claim pays the call or put struck at `K₁` on `Market.priceAt` of the European option, almost
surely under every pricing measure. Re-exports `compoundOption_payoff_ae_eq_priceAt`. -/
theorem compound_option_payoff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal W μ)
    (hW : ∀ t, Measurable (W t)) (hWc : ∀ ω, Continuous fun s : ℝ≥0 ↦ W s ω) {S K₂ m r σ : ℝ}
    {T₁ T₂ : ℝ≥0} {R : Measure Ω} (hR : (market μ hW S m r σ).IsPricingMeasure T₂ R)
    (isCall₁ isCall₂ : Bool) (K₁ : ℝ) (hS : 0 < S) (hK₂ : 0 < K₂) (hσ : 0 < σ) (hT : T₁ < T₂) :
    (fun ω ↦ (compoundOption isCall₁ isCall₂ K₁ K₂ r 0 σ T₁ T₂).payoff
        fun i ↦ (market μ hW S m r σ).asset i T₁ ω) =ᵐ[R]
      fun ω ↦ max ((exerciseSide isCall₁).eta * ((market μ hW S m r σ).priceAt R T₁
        (bif isCall₂ then europeanCall K₂ T₂ else europeanPut K₂ T₂) ω - K₁)) 0 :=
  compoundOption_payoff_ae_eq_priceAt hB hW hWc hR isCall₁ isCall₂ K₁ hS hK₂ hσ hT

/-- **The critical price of an option on a put** exists and is unique when `K₁` is positive and
below the discounted strike. Re-exports `existsUnique_criticalPrice_put`. -/
theorem critical_price_put {K₁ K₂ σ τ : ℝ} (r q : ℝ) (hK₁ : 0 < K₁)
    (hK : K₁ < K₂ * Real.exp (-(r * τ))) (hK₂ : 0 < K₂) (hσ : 0 < σ) (hτ : 0 < τ) :
    ∃! L, 0 < L ∧ bsDivPutFormula K₂ r q σ L τ = K₁ :=
  existsUnique_criticalPrice_put r q hK₁ hK hK₂ hσ hτ

end S24

-- mf-coupon-bond-strict-anti
namespace S25

open MathFinLib

theorem coupon_bond_strict_anti_thm
    {ι : Type*} (s : Finset ι) (c T : ι → ℝ) (t : ℝ)
    (h_pos : ∀ i ∈ s, 0 < c i)
    (h_future : ∀ i ∈ s, t < T i)
    (h_nonempty : s.Nonempty) :
    StrictAnti (fun r => ∑ i ∈ s, c i * Real.exp (-(r * (T i - t)))) :=
  MathFinLib.strictAnti_bondPortfolioValue c T t h_pos h_future h_nonempty

end S25

-- mf-bootstrap-solve-second
namespace S26

open MeasureTheory MathFinLib MathFinLib.Contracts
open scoped NNReal

theorem bootstrap_second_thm {m : ℕ} (c F P : Fin m → ℝ) (h : ∀ k, c k + F k ≠ 0) :
    (∃! B : Fin m → ℝ, ∀ k, P k = c k * ∑ j ∈ Finset.Iic k, B j + F k * B k) ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} {D : ℝ≥0 → Ω → ℝ}
      (X : Unit → ℝ≥0 → Ω → ℝ) (t : ℕ → ℝ≥0) (cpn face price : ℕ → ℝ),
      (∀ n, cpn n + face n ≠ 0) → (∀ i, Integrable (D (t i)) Q) →
      ((∀ n, (fixedFlows t (fun i ↦ cpn n + if i = n then face n else 0) (n + 1) :
          Contract Unit).value Q D X = price n) ↔
        (fun i ↦ zeroCurve Q D (t i))
          = stripDiscount (fun n i ↦ cpn n + if i = n then face n else 0) price) :=
  ⟨existsUnique_discount_of_couponBonds c F P h, fun X t cpn face price hcf hD ↦
    value_fixedFlows_strip_iff X t (fun n i ↦ cpn n + if i = n then face n else 0) price
      (fun n ↦ by simpa using hcf n) hD⟩

end S26

-- mf-vasicek-deterministic-ode
namespace S27

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped NNReal
open MathFinLib MathFinLib.Rates

theorem vasicekDeterministic_solves_ODE_thm
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B μ) (hBm : ∀ s, Measurable (B s)) (r₀ θ σ : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    (∀ t : ℝ, 0 < t →
      HasDerivAt (fun s : ℝ ↦ ∫ ω, vasicekShortRate hB hBm r₀ θ σ hκ s.toNNReal ω ∂μ)
        (κ * (θ - ∫ ω, vasicekShortRate hB hBm r₀ θ σ hκ t.toNNReal ω ∂μ)) t) ∧
    ∀ t : ℝ, HasDerivAt (vasicekSDEMean r₀ θ κ) (κ * (θ - vasicekSDEMean r₀ θ κ t)) t := by
  refine ⟨fun t ht ↦ ?_, hasDerivAt_vasicekSDEMean r₀ θ κ⟩
  rw [integral_vasicekShortRate, Real.coe_toNNReal t ht.le]
  refine (Filter.EventuallyEq.hasDerivAt_iff ?_).2 (hasDerivAt_vasicekSDEMean r₀ θ κ t)
  filter_upwards [eventually_gt_nhds ht] with s hs
  rw [integral_vasicekShortRate, Real.coe_toNNReal s hs.le]

end S27

-- mf-vasicek-half-life
namespace S28

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped NNReal
open MathFinLib MathFinLib.Rates

theorem vasicekDeterministic_at_halfLife_thm
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B μ) (hBm : ∀ s, Measurable (B s)) (r₀ θ σ : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    (∫ ω, vasicekShortRate hB hBm r₀ θ σ hκ (meanReversionHalfLife κ).toNNReal ω ∂μ) - θ
        = (r₀ - θ) / 2 ∧
      vasicekSDEMean r₀ θ κ (meanReversionHalfLife κ) - θ = (r₀ - θ) / 2 := by
  have h := vasicekSDEMean_at_halfLife r₀ θ hκ
  have h0 : 0 ≤ meanReversionHalfLife κ := div_nonneg (Real.log_nonneg one_le_two) hκ.le
  exact ⟨by rw [integral_vasicekShortRate, Real.coe_toNNReal _ h0, h], h⟩

end S28

-- mf-bond-forward-from-no-arbitrage
namespace S29

open MeasureTheory MathFinLib MathFinLib.Contracts
open scoped NNReal

/-- The forward price of a coupon bond in a market. -/
theorem bond_forward_price {κ Ω : Type*} {mΩ : MeasurableSpace Ω} {M : Market κ Ω}
    {Q : Measure Ω} [IsFiniteMeasure Q] {T : ℝ≥0} {i : κ} (s' : ℕ → ℝ≥0) (a : ℕ → ℝ) (m : ℕ)
    (t : ℕ → ℝ≥0) (c : ℕ → ℝ) (n : ℕ)
    (hV : ∀ᵐ ω ∂Q, M.asset i T ω = M.priceAt Q T (fixedFlows s' a m) ω)
    (hD : Integrable (M.deflator T) Q)
    (h0 : zeroCurve Q M.deflator T ≠ 0) (P0 X : ℝ)
    (hP0 : P0 = (∑ k ∈ Finset.range n, zeroCurve Q M.deflator (t k) * c k)
      + M.price Q (fixedFlows s' a m : Contract κ)) :
    M.price Q (.pay T (.sub (.obs i T) (.const X))) = 0 ↔
      X = bondForwardPrice (Finset.range n) (fun k ↦ zeroCurve Q M.deflator (t k)) c P0
        (zeroCurve Q M.deflator T) :=
  MathFinLib.price_bond_forward_eq_zero_iff s' a m t c n hV hD h0 P0 X hP0

end S29

-- mf-jump-diffusion-price-law
namespace S30

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

/-- **The law of the jump-diffusion price**: `f(log(K/S))/K dK` on `(0, ∞)`. -/
theorem jump_diffusion_price_law_thm (b : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (Λ : ℝ≥0) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] {τ : ℝ≥0} (hτ : 0 < τ) {S : ℝ} (hS : 0 < S) :
    ((MathFinLib.jumpDiffusionIncrementLaw b σ Λ ν τ).map (fun y ↦ S * Real.exp y)
      = (volume.restrict (Ioi 0)).withDensity fun K ↦
          ENNReal.ofReal (MathFinLib.jumpDiffusionDensity b σ Λ ν τ (Real.log (K / S)) / K))
    ∧ ∀ f : ℝ → ℝ,
      (volume.withDensity fun y ↦ ENNReal.ofReal (f y)).map (fun y ↦ S * Real.exp y)
        = (volume.restrict (Ioi 0)).withDensity
            fun K ↦ ENNReal.ofReal (f (Real.log (K / S)) / K) :=
  ⟨MathFinLib.jumpDiffusionIncrementLaw_map_mul_exp b hσ Λ ν hτ hS,
    fun f ↦ MathFinLib.map_mul_exp_withDensity f hS⟩

end S30

-- mf-gaussian-mean-abs-deviation
namespace S31

open MeasureTheory ProbabilityTheory Real
open scoped NNReal
open MathFinLib MathFinLib.Contracts

/-- **Mean absolute value of a centred Gaussian.** -/
theorem gaussian_mean_abs_deviation_thm (v : ℝ≥0) :
    ∫ x, |x| ∂(gaussianReal 0 v) = √(2 * v / π) ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
      (_ : IsPreBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t)) (S₀ σ : ℝ) (T : ℝ≥0),
      0 ≤ σ → (Bachelier.market μ hWmeas S₀ σ).price μ (straddle S₀ T) = σ * √(2 * T / π) :=
  ⟨MathFinLib.integral_abs_gaussianReal v, fun hW hWmeas _ _ T hσ ↦
    Bachelier.price_straddle_atm hW hWmeas hσ T⟩

end S31

-- mf-impliedvol-bisection
namespace S32

open Filter Topology
open MathFinLib

theorem impliedVol_bisection_converges_thm {K r T S σ_lo σ_hi C_obs : ℝ}
    (hK : 0 < K) (hT : 0 < T) (hS : 0 < S) (h_lo : 0 < σ_lo) (h_lo_hi : σ_lo < σ_hi)
    (h_brkt : bsCallPrice K r σ_lo S T < C_obs ∧ C_obs < bsCallPrice K r σ_hi S T) :
    (∃ σ ∈ Set.Ioo σ_lo σ_hi, bsCallPrice K r σ S T = C_obs ∧
      (∀ σ' > 0, bsCallPrice K r σ' S T = C_obs → σ' = σ) ∧
      (∀ n, |bisectMid (fun v ↦ bsCallPrice K r v S T) C_obs σ_lo σ_hi n - σ| ≤
        (σ_hi - σ_lo) / 2 ^ (n + 1)) ∧
      Tendsto (bisectMid (fun v ↦ bsCallPrice K r v S T) C_obs σ_lo σ_hi) atTop (𝓝 σ)) ∧
    ∀ (f : ℝ → ℝ) (a b c : ℝ), a < b → ContinuousOn f (Set.Icc a b) →
      StrictMonoOn f (Set.Icc a b) → f a < c ∧ c < f b → ∃! x : ℝ, x ∈ Set.Ioo a b ∧ f x = c :=
  ⟨MathFinLib.impliedVol_bisection_price_converges hK hT hS h_lo h_lo_hi h_brkt,
    fun _ _ _ _ hab hcont hmono hc ↦
      MathFinLib.existsUnique_root_Ioo_of_strictMonoOn hab hcont hmono hc⟩

end S32
