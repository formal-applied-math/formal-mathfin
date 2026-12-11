/-
Copyright (c) 2026 Huishu Xue. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huishu Xue
-/
module

public import MathFin.Models.Credit.MertonMarket
public import MathFin.Models.BlackScholes.BlackScholesSelfFinancing
public import MathFin.Models.BlackScholes.ImpliedVolExistence
public import MathFin.Models.BlackScholes.PricingMeasureUnique

/-!
# Equity volatility from the dynamics of Merton's equity

The equity in the Merton market is a European call on the firm's assets. Its call value along
the actual market asset has the risk-neutral dynamics

`E_t = E_0 + ∫₀ᵗ r E_s ds + ∫₀ᵗ σ_E(s) E_s dB_s`,

where `B` is the market's existing `girsanovDriver`, and the Brownian integral is the genuine
`predItoIntegral`. The coefficient follows from `europeanCall_selfFinancing`: the delta hedge
has diffusion `Φ(d₁) σ_V V`, and the strictly positive call value permits normalization by `E`.
Thus `σ_E E = σ_V V Φ(d₁)`, including the initial-time equation used in Merton calibration.
The initial value is the price of `europeanCall` in `BlackScholes.market`, under its Girsanov
pricing measure; neither that price nor a target equity SDE is assumed.

Both measures are distinguished explicitly. Under the physical measure, the same actual
equity process has drift `r E + (m - r) V Φ(d₁)` and the same normalized diffusion coefficient.
That equation is proved by applying Itô's formula to the undiscounted call value along the
existing Itô process `W_t + ((m - r)/σ)t`, using the proved Black–Scholes derivatives. The
identities hold, for each fixed `T' < T ≤ H`, almost surely for all `t ≤ T'` simultaneously.

## Main definitions

* `equityVolatility`: the relative diffusion coefficient of the positive equity value.

## Main results

* `equity_dynamics_constGirsanovMeasure`: the actual market call value solves the risk-neutral
  integral equation with `equityVolatility * E` inside `predItoIntegral`.
* `equity_dynamics_physical`: under the physical measure, the actual equity has drift
  `r E + (m - r) V Φ(d₁)` and Brownian coefficient `equityVolatility * E`.
* `equityVolatility_mul_market_price`: the initial Merton calibration volatility equation.
* `equity_initial_eq_market_price`: the equity process starts at the actual market call price.

## References

* [R. C. Merton, *On the pricing of corporate debt: the risk structure of interest
  rates*][Merton1974]
* [F. Black and M. Scholes, *The pricing of options and corporate liabilities*][BlackScholes1973]
* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], §4.5

## Tags

Merton model, structural credit model, equity volatility, delta hedging, Itô formula,
MSC 91G40, MSC 91G20, JEL G12, JEL G33
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFin MathFin.Contracts MathFin.Contracts.BlackScholes MathFin.ItoIntegralL2
  MathFin.ItoIntegralLocalised MathFin.ItoFormulaAdapted MathFin.AdaptedDrift
open scoped NNReal

namespace MathFin.Contracts.Merton

/-- The equity's relative diffusion coefficient, normalized by the Black–Scholes call value.
Its physical-measure interpretation is proved by `equity_dynamics_physical`; the pricing-measure
equation is `equity_dynamics_constGirsanovMeasure`. The financial
interpretation requires positive firm value, debt face, asset volatility and remaining maturity;
the definition is total outside that domain. -/
noncomputable def equityVolatility (F r σ V τ : ℝ) : ℝ :=
  σ * V * Phi (bsd1 V F r σ τ) / bsV F r σ V τ

/-- The equity value is strictly positive before maturity for positive firm value, debt face
and asset volatility. -/
theorem equityValue_pos {F r σ V τ : ℝ} (hF : 0 < F) (hσ : 0 < σ) (hV : 0 < V)
    (hτ : 0 < τ) : 0 < bsV F r σ V τ :=
  (le_max_right _ _).trans_lt (bsV_gt_intrinsic hF hτ hV hσ)

/-- The relative equity diffusion is positive in the financial domain. -/
theorem equityVolatility_pos {F r σ V τ : ℝ} (hF : 0 < F) (hσ : 0 < σ) (hV : 0 < V)
    (hτ : 0 < τ) : 0 < equityVolatility F r σ V τ :=
  div_pos (mul_pos (mul_pos hσ hV) (Phi_pos _)) (equityValue_pos hF hσ hV hτ)

/-- Normalization of the equity diffusion by its positive value. The coefficient on the right
is the one in the proved dynamics `equity_dynamics_constGirsanovMeasure`. -/
theorem equityVolatility_mul_value {F r σ V τ : ℝ} (hF : 0 < F) (hσ : 0 < σ)
    (hV : 0 < V) (hτ : 0 < τ) :
    equityVolatility F r σ V τ * bsV F r σ V τ = σ * V * Phi (bsd1 V F r σ τ) :=
  div_mul_cancel₀ _ (equityValue_pos hF hσ hV hτ).ne'

variable {Ω : Type*} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ} {μ : Measure Ω}

/-- The normalized equity gain is predictable for the actual asset's natural filtration.
No positivity is needed for this measurability statement about the total functions. -/
theorem equityGain_isStronglyPredictable (hWmeas : ∀ t, Measurable (W t))
    (hWcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (F r σ V₀ m T : ℝ) :
    IsStronglyPredictable (natFiltration hWmeas) fun (s : ℝ≥0) ω ↦
      equityVolatility F r σ ((market μ hWmeas V₀ m r σ).asset () s ω) (T - s) *
        bsV F r σ ((market μ hWmeas V₀ m r σ).asset () s ω) (T - s) := by
  refine isStronglyPredictable_comp_path hWmeas hWcont
    (h := fun s x ↦ equityVolatility F r σ (gbmValue V₀ m σ s x) (T - s) *
      bsV F r σ (gbmValue V₀ m σ s x) (T - s)) ?_
  have hPhi := continuous_Phi.measurable
  unfold equityVolatility bsV bsd2 bsd1 gbmValue
  fun_prop

private theorem market_asset_eq_girsanovDriver (hWmeas : ∀ t, Measurable (W t))
    {V₀ m r σ : ℝ} (hσ : σ ≠ 0) {H s : ℝ≥0} (hs : s ≤ H) (ω : Ω) :
    (market μ hWmeas V₀ m r σ).asset () s ω =
      pathAssets V₀ r σ (girsanovDriver W ((m - r) / σ) H) () s ω := by
  simp only [market, pathAssets, girsanovDriver, min_eq_left hs]
  congr 2
  field_simp [hσ]
  ring

omit [MeasurableSpace Ω] in
private theorem continuousOn_equity_data (hWcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω)
    {F r σ V₀ m T : ℝ} (hF : 0 < F) (hσ : 0 < σ) (hV₀ : 0 < V₀)
    {T' : ℝ≥0} (hT' : (T' : ℝ) < T) (ω : Ω) :
    ContinuousOn (fun s : ℝ≥0 ↦ bsV F r σ (pathAssets V₀ m σ W () s ω) (T - s))
        (Icc 0 T') ∧
      ContinuousOn (fun s : ℝ≥0 ↦ Phi (bsd1 (pathAssets V₀ m σ W () s ω) F r σ (T - s)))
        (Icc 0 T') := by
  have hWω := hWcont ω
  have cV : Continuous fun s : Icc (0 : ℝ≥0) T' ↦ pathAssets V₀ m σ W () s ω := by
    unfold pathAssets
    fun_prop
  have cτ : Continuous fun s : Icc (0 : ℝ≥0) T' ↦ T - (s : ℝ≥0) := by fun_prop
  have hd := continuous_bsd1_comp (r := r) hF hσ cV
    (fun _ ↦ mul_pos hV₀ (Real.exp_pos _)) cτ
    (fun s ↦ sub_pos.2 ((NNReal.coe_le_coe.2 s.property.2).trans_lt hT'))
  have hd₂ := hd.sub ((Real.continuous_sqrt.comp cτ).const_mul σ)
  have cdisc : Continuous fun s : Icc (0 : ℝ≥0) T' ↦ F * Real.exp (-(r * (T - (s : ℝ≥0)))) :=
    by fun_prop
  refine ⟨continuousOn_iff_continuous_domRestrict.2 ?_,
    continuousOn_iff_continuous_domRestrict.2 (continuous_Phi.comp hd)⟩
  exact (cV.mul (continuous_Phi.comp hd)).sub (cdisc.mul (continuous_Phi.comp hd₂))

variable [IsProbabilityMeasure μ] (hW : IsPreBrownianReal W μ)
  (hWmeas : ∀ t, Measurable (W t))

/-- The initial volatility equation uses the actual price of the equity contract in the Merton
market. Its stochastic coefficient interpretation is `equity_dynamics_constGirsanovMeasure`.
The price and its positivity are derived from the model inputs. -/
theorem equityVolatility_mul_market_price {V₀ F m r σ : ℝ} {T H : ℝ≥0}
    (hTH : T ≤ H) (hV₀ : 0 < V₀) (hF : 0 < F) (hσ : 0 < σ) (hT : 0 < (T : ℝ)) :
    equityVolatility F r σ V₀ T *
        (market μ hWmeas V₀ m r σ).price
          (constGirsanovMeasure hW hWmeas ((m - r) / σ) H) (europeanCall F T)
      = σ * V₀ * Phi (bsd1 V₀ F r σ T) := by
  rw [price_europeanCall_eq_bsV hW hWmeas hTH hV₀ hF hσ hT]
  exact equityVolatility_mul_value hF hσ hV₀ hT

/-- At time zero the call-value process on the actual market asset is almost surely the
market's equity price under its Girsanov pricing measure. -/
theorem equity_initial_eq_market_price {V₀ F m r σ : ℝ} {T H : ℝ≥0}
    (hTH : T ≤ H) (hV₀ : 0 < V₀) (hF : 0 < F) (hσ : 0 < σ) (hT : 0 < (T : ℝ)) :
    ∀ᵐ ω ∂(constGirsanovMeasure hW hWmeas ((m - r) / σ) H),
      bsV F r σ ((market μ hWmeas V₀ m r σ).asset () 0 ω) (T - (0 : ℝ≥0)) =
        (market μ hWmeas V₀ m r σ).price
          (constGirsanovMeasure hW hWmeas ((m - r) / σ) H) (europeanCall F T) := by
  filter_upwards [ae_asset_zero_eq hW hWmeas (S_0 := V₀) (m := m) (r := r) (σ := σ)
    (withDensity_absolutelyContinuous _ _)] with ω hω
  rw [hω, price_europeanCall_eq_bsV hW hWmeas hTH hV₀ hF hσ hT]
  simp

/-- **The actual Merton equity's risk-neutral dynamics.** The call value on the market's asset
solves `dE = r E dt + σ_E E dB` under the Girsanov measure, where `B` is `girsanovDriver` and
`σ_E` is `equityVolatility`. This is an integral identity with the normalized product inside
`predItoIntegral`, derived from the existing call's self-financing theorem. It holds almost
surely for all `t ≤ T'` simultaneously, for every `T' < T ≤ H`. The theorem concerns the pricing
measure; it does not assert that the physical-measure drift is `r E`. -/
theorem equity_dynamics_constGirsanovMeasure
    (hWcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω)
    {V₀ F m r σ : ℝ} {T H : ℝ≥0} (hTH : T ≤ H) (hV₀ : 0 < V₀) (hF : 0 < F)
    (hσ : 0 < σ) (hT : 0 < (T : ℝ)) (T' : ℝ≥0) (hT' : T' < T) :
    let Q := constGirsanovMeasure hW hWmeas ((m - r) / σ) H
    let _ : IsProbabilityMeasure Q := constGirsanovMeasure_isProbabilityMeasure hW hWmeas _ H
    let M := market μ hWmeas V₀ m r σ
    let E := fun (s : ℝ≥0) ω ↦ bsV F r σ (M.asset () s ω) (T - s)
    let σE := fun (s : ℝ≥0) ω ↦ equityVolatility F r σ (M.asset () s ω) (T - s)
    ∀ᵐ ω ∂Q, ∀ t ∈ Icc (0 : ℝ≥0) T',
      E t ω = M.price Q (europeanCall F T) + (∫ s in Ioc 0 t, r * E s ω ∂timeMeasure) +
        predItoIntegral (μ := Q) (σ := fun s ω ↦ σE s ω * E s ω) T'
          (measurable_girsanovDriver hWmeas ((m - r) / σ) H)
          (by
            rw [natFiltration_girsanovDriver]
            exact equityGain_isStronglyPredictable hWmeas hWcont F r σ V₀ m T) t ω := by
  let Q := constGirsanovMeasure hW hWmeas ((m - r) / σ) H
  let B := girsanovDriver W ((m - r) / σ) H
  let M := market μ hWmeas V₀ m r σ
  let E := fun (s : ℝ≥0) ω ↦ bsV F r σ (M.asset () s ω) (T - s)
  let σE := fun (s : ℝ≥0) ω ↦ equityVolatility F r σ (M.asset () s ω) (T - s)
  have hQ : IsProbabilityMeasure Q := constGirsanovMeasure_isProbabilityMeasure hW hWmeas _ H
  have hB : IsPreBrownianReal B Q := isPreBrownianReal_girsanovDriver hW hWmeas _ H
  have hBmeas : ∀ t, Measurable (B t) := measurable_girsanovDriver hWmeas _ H
  have hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω := continuous_girsanovDriver hWcont _ H
  have hpred : IsStronglyPredictable (natFiltration hBmeas) fun s ω ↦ σE s ω * E s ω := by
    rw [show natFiltration hBmeas = natFiltration hWmeas from
      natFiltration_girsanovDriver hWmeas _ H]
    exact equityGain_isStronglyPredictable hWmeas hWcont F r σ V₀ m T
  change ∀ᵐ ω ∂Q, ∀ t ∈ Icc (0 : ℝ≥0) T',
    E t ω = M.price Q (europeanCall F T) + (∫ s in Ioc 0 t, r * E s ω ∂timeMeasure) +
      predItoIntegral (μ := Q) T' hBmeas hpred t ω
  have hasset (s : ℝ≥0) (hs : s ≤ T') (ω : Ω) :
      M.asset () s ω = pathAssets V₀ r σ B () s ω :=
    market_asset_eq_girsanovDriver hWmeas hσ.ne' (hs.trans (hT'.le.trans hTH)) ω
  have hE (s : ℝ≥0) (hs : s ≤ T') (ω : Ω) :
      hedgeValue F r σ V₀ T B s ω = E s ω := by
    simp only [hedgeValue, E, hasset s hs ω]
  have hV (s : ℝ≥0) (ω : Ω) : 0 < M.asset () s ω := mul_pos hV₀ (Real.exp_pos _)
  have hτ (s : ℝ≥0) (hs : s ≤ T') : 0 < (T : ℝ) - s :=
    sub_pos.2 (NNReal.coe_lt_coe.2 (hs.trans_lt hT'))
  have hgain (s : ℝ≥0) (hs : s ≤ T') (ω : Ω) :
      hedgeDelta F r σ V₀ T B s ω * (σ * pathAssets V₀ r σ B () s ω) = σE s ω * E s ω := by
    rw [show σE s ω * E s ω = σ * M.asset () s ω *
      Phi (bsd1 (M.asset () s ω) F r σ (T - s)) from
        equityVolatility_mul_value hF hσ (hV s ω) (hτ s hs)]
    rw [hasset s hs ω]
    unfold hedgeDelta
    ring
  have cS (ω : Ω) : Continuous fun s : ℝ≥0 ↦ M.asset () s ω := by
    have hWω := hWcont ω
    unfold M market pathAssets
    fun_prop
  have cE (ω : Ω) : ContinuousOn (fun s ↦ E s ω) (Icc 0 T') :=
    (continuousOn_equity_data hWcont hF hσ hV₀ (NNReal.coe_lt_coe.2 hT') ω).1
  have cΔ (ω : Ω) : ContinuousOn (fun s : ℝ≥0 ↦
      Phi (bsd1 (M.asset () s ω) F r σ (T - s))) (Icc 0 T') :=
    (continuousOn_equity_data hWcont hF hσ hV₀ (NNReal.coe_lt_coe.2 hT') ω).2
  have cG (ω : Ω) : ContinuousOn (fun s : ℝ≥0 ↦
      hedgeDelta F r σ V₀ T B s ω * (σ * pathAssets V₀ r σ B () s ω)) (Icc 0 T') :=
    ((cΔ ω).mul ((cS ω).continuousOn.const_mul σ)).congr fun s hs ↦ by
      simp only [Pi.mul_apply, hedgeDelta, hasset s hs.2 ω]
  have hcongr := ae_predItoIntegral_congr hB T' hBmeas hBcont
    (hedgeGain_isStronglyPredictable hBmeas hBcont F r σ V₀ T)
    (.of_forall cG) hpred
    (.of_forall fun ω ↦ (cG ω).congr fun s hs ↦ (hgain s hs.2 ω).symm)
    (.of_forall fun ω s hs ↦ hgain s hs.2 ω)
  have hself := europeanCall_selfFinancing (r := r) hB hBmeas hBcont hT hV₀ hF hσ T' hT'
  rw [value_europeanCall_pathAssets hB hT hV₀ hF hσ] at hself
  have hprice : M.price Q (europeanCall F T) = bsV F r σ V₀ T :=
    price_europeanCall_eq_bsV hW hWmeas hTH hV₀ hF hσ hT
  filter_upwards [hself, hcongr] with ω hselfω hcongrω t ht
  have hsub : Icc (0 : ℝ≥0) t ⊆ Icc 0 T' := Icc_subset_Icc_right ht.2
  have cDS : ContinuousOn (fun s : ℝ≥0 ↦
      hedgeDelta F r σ V₀ T B s ω * pathAssets V₀ r σ B () s ω) (Icc 0 T') :=
    ((cΔ ω).mul (cS ω).continuousOn).congr fun s hs ↦ by
      simp only [Pi.mul_apply, hedgeDelta, hasset s hs.2 ω]
  have cEV : ContinuousOn (fun s : ℝ≥0 ↦ hedgeValue F r σ V₀ T B s ω) (Icc 0 T') :=
    (cE ω).congr fun s hs ↦ hE s hs.2 ω
  have hi₁ : IntegrableOn (fun s : ℝ≥0 ↦
      hedgeDelta F r σ V₀ T B s ω * (r * pathAssets V₀ r σ B () s ω))
      (Ioc 0 t) timeMeasure :=
    integrableOn_Ioc_of_continuousOn
      (((cDS.const_mul r).congr fun s _ ↦ mul_left_comm _ _ _).mono hsub)
  have hi₂ : IntegrableOn (fun s : ℝ≥0 ↦ r * hedgeBank F r σ V₀ T B s ω)
      (Ioc 0 t) timeMeasure :=
    integrableOn_Ioc_of_continuousOn (((cEV.sub cDS).const_mul r).mono hsub)
  have hsplit : (∫ s in Ioc 0 t, hedgeDelta F r σ V₀ T B s ω *
        (r * pathAssets V₀ r σ B () s ω) ∂timeMeasure) +
      (∫ s in Ioc 0 t, r * hedgeBank F r σ V₀ T B s ω ∂timeMeasure) =
        ∫ s in Ioc 0 t, r * E s ω ∂timeMeasure := by
    rw [← integral_add hi₁ hi₂]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [hedgeBank, hE s (hs.2.trans ht.2) ω]
    ring
  have hresult := hselfω t ht
  rw [hE t ht.2 ω, hcongrω t ht, ← hprice] at hresult
  linarith

/-- **The actual Merton equity's physical-measure dynamics.** With physical asset drift `m`,
the call value on the market asset solves
`dE = (r E + (m - r) V Φ(d₁)) dt + σ_E E dW`. The Brownian integral is `predItoIntegral`
under the original measure `μ`, with the explicit normalized product `σ_E E`. The proof
applies the existing Itô formula to the undiscounted call value along
`W_t + ((m - r)/σ)t`; neither an equity SDE nor an empirical-volatility identity is assumed.
The initial capital is the actual equity contract price under the Girsanov pricing measure. -/
theorem equity_dynamics_physical
    (hWcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω)
    {V₀ F m r σ : ℝ} {T H : ℝ≥0} (hTH : T ≤ H) (hV₀ : 0 < V₀) (hF : 0 < F)
    (hσ : 0 < σ) (hT : 0 < (T : ℝ)) (T' : ℝ≥0) (hT' : T' < T) :
    let Q := constGirsanovMeasure hW hWmeas ((m - r) / σ) H
    let M := market μ hWmeas V₀ m r σ
    let E := fun (s : ℝ≥0) ω ↦ bsV F r σ (M.asset () s ω) (T - s)
    let σE := fun (s : ℝ≥0) ω ↦ equityVolatility F r σ (M.asset () s ω) (T - s)
    ∀ᵐ ω ∂μ, ∀ t ∈ Icc (0 : ℝ≥0) T',
      E t ω = M.price Q (europeanCall F T) +
        (∫ s in Ioc 0 t, (r * E s ω + (m - r) * M.asset () s ω *
          Phi (bsd1 (M.asset () s ω) F r σ (T - s))) ∂timeMeasure) +
        predItoIntegral (μ := μ) (σ := fun s ω ↦ σE s ω * E s ω) T' hWmeas
          (equityGain_isStronglyPredictable hWmeas hWcont F r σ V₀ m T) t ω := by
  let Q := constGirsanovMeasure hW hWmeas ((m - r) / σ) H
  let M := market μ hWmeas V₀ m r σ
  let E := fun (s : ℝ≥0) ω ↦ bsV F r σ (M.asset () s ω) (T - s)
  let σE := fun (s : ℝ≥0) ω ↦ equityVolatility F r σ (M.asset () s ω) (T - s)
  let β := (m - r) / σ
  let ψ := timeCap (T' : ℝ) (T : ℝ)
  have hT'' : (T' : ℝ) < T := NNReal.coe_lt_coe.2 hT'
  have hψc : Continuous ψ := (contDiff_timeCap 1).continuous
  have hψT (t : ℝ) : ψ t < T := timeCap_lt hT'' t
  have hψid (t : ℝ) (ht : t ≤ T') : ψ t = t := timeCap_of_le hT'' ht
  have hψ' (t : ℝ) (ht : t ≤ T') : deriv ψ t = 1 := deriv_timeCap_of_le hT'' ht
  have hψd (t : ℝ) : HasDerivAt ψ (deriv ψ t) t :=
    ((contDiff_timeCap 1).differentiable one_ne_zero t).hasDerivAt
  let f := fun t x ↦ Real.exp (r * ψ t) * discountedCallBrownian F r σ V₀ T (ψ t) x
  let f_x := fun t x ↦ Real.exp (r * ψ t) * deltaHedgeIntegrand F r σ V₀ T (ψ t) x
  let f_xx := fun t x ↦ Real.exp (r * ψ t) * deltaHedgeIntegrandDeriv F r σ V₀ T (ψ t) x
  let f_t := fun t x ↦ (r * f t x - 1 / 2 * f_xx t x) * deriv ψ t
  have hf_t (t x : ℝ) : HasDerivAt (fun s ↦ f s x) (f_t t x) t := by
    have he : HasDerivAt (fun s ↦ Real.exp (r * s)) (Real.exp (r * ψ t) * r) (ψ t) := by
      simpa only [mul_one] using ((hasDerivAt_id' (ψ t)).const_mul r).exp
    exact ((he.mul (hasDerivAt_discountedCallBrownian_t hF hσ hV₀ (hψT t) x)).comp t
      (hψd t)).congr_deriv (by dsimp [f, f_t, f_xx]; ring)
  have hf_x (t x : ℝ) : HasDerivAt (fun y ↦ f t y) (f_x t x) x :=
    (hasDerivAt_discountedCallBrownian_x hF hσ hV₀ (hψT t) x).const_mul (Real.exp (r * ψ t))
  have hf_xx (t x : ℝ) : HasDerivAt (fun y ↦ f_x t y) (f_xx t x) x :=
    (hasDerivAt_deltaHedgeIntegrand_x hF hσ hV₀ (hψT t) x).const_mul (Real.exp (r * ψ t))
  have hfvalue (t x : ℝ) : f t x = bsV F r σ (gbmValue V₀ r σ (ψ t) x) (T - ψ t) := by
    dsimp [f, discountedCallBrownian]
    rw [← mul_assoc, ← Real.exp_add]
    simp
  have cS : Continuous fun p : ℝ × ℝ ↦ gbmValue V₀ r σ (ψ p.1) p.2 := by
    unfold gbmValue
    fun_prop
  have cτ : Continuous fun p : ℝ × ℝ ↦ (T : ℝ) - ψ p.1 :=
    continuous_const.sub (hψc.comp continuous_fst)
  have cd₁ := continuous_bsd1_comp (r := r) hF hσ cS
    (fun _ ↦ mul_pos hV₀ (Real.exp_pos _)) cτ (fun p ↦ sub_pos.2 (hψT p.1))
  have cd₂ := cd₁.sub ((Real.continuous_sqrt.comp cτ).const_mul σ)
  have cdisc : Continuous fun p : ℝ × ℝ ↦ F * Real.exp (-(r * (T - ψ p.1))) := by fun_prop
  have cf : Continuous fun p : ℝ × ℝ ↦ f p.1 p.2 := by
    have cv := (cS.mul (continuous_Phi.comp cd₁)).sub (cdisc.mul (continuous_Phi.comp cd₂))
    convert cv using 1
    funext p
    exact hfvalue p.1 p.2
  have ce : Continuous fun p : ℝ × ℝ ↦ Real.exp (r * ψ p.1) := by fun_prop
  have cf_x : Continuous fun p : ℝ × ℝ ↦ f_x p.1 p.2 :=
    ce.mul (continuous_deltaHedgeIntegrand_comp hF hσ hV₀ hψc hψT)
  have cf_xx : Continuous fun p : ℝ × ℝ ↦ f_xx p.1 p.2 :=
    ce.mul (continuous_deltaHedgeIntegrandDeriv_comp hF hσ hV₀ hψc hψT)
  have cf_t : Continuous fun p : ℝ × ℝ ↦ f_t p.1 p.2 :=
    ((continuous_const.mul cf).sub (continuous_const.mul cf_xx)).mul
      (((contDiff_timeCap 1).continuous_deriv le_rfl).comp continuous_fst)
  let X := localItoProcess (μ := μ) T' hWmeas
    (σ := fun _ _ ↦ (1 : ℝ)) (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ continuous_const) 0
    (fun _ _ ↦ β)
  have hIto := ito_formula_adapted_unbounded_process hW T' hWmeas hWcont
    (σ := fun _ _ ↦ (1 : ℝ)) (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ continuous_const)
    (b := fun _ _ ↦ β) (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ continuous_const) 0
    hf_t hf_x hf_xx cf_t cf_x cf_xx
  have hX : ∀ᵐ ω ∂μ, ∀ s ∈ Icc (0 : ℝ≥0) T', X s ω = β * s + W s ω := by
    filter_upwards [ae_localItoIntegral_one_eq hW T' hWmeas hWcont] with ω hω s hs
    have hd : driftPath (fun (_ : ℝ≥0) (_ : Ω) ↦ β) s ω = β * s := by
      rw [driftPath, setIntegral_const, smul_eq_mul, measureReal_def, timeMeasure_Ioc,
        NNReal.coe_zero, sub_zero, ENNReal.toReal_ofReal s.coe_nonneg]
      ring
    simp only [X, localItoProcess, zero_add, hd, hω s hs]
  have hXc := ae_continuousOn_localItoProcess hW T' hWmeas hWcont
    (σ := fun _ _ ↦ (1 : ℝ)) (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ continuous_const)
    (b := fun _ _ ↦ β) (fun _ ↦ continuous_const) 0
  have hpredX := itoIntegrand_isStronglyPredictable hW T' hWmeas hWcont
    (σ := fun _ _ ↦ (1 : ℝ)) (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ continuous_const)
    (b := fun _ _ ↦ β) (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ continuous_const) 0 cf_x
  have hcX : ∀ᵐ ω ∂μ, ContinuousOn (fun s : ℝ≥0 ↦ f_x s (X s ω) * 1) (Icc 0 T') :=
    hXc.mono fun ω h ↦ (cf_x.comp_continuousOn
      (NNReal.continuous_coe.continuousOn.prodMk h)).mul continuousOn_const
  have hshift (s : ℝ≥0) (ω : Ω) :
      gbmValue V₀ r σ s (β * s + W s ω) = M.asset () s ω := by
    dsimp [gbmValue, M, market, pathAssets, β]
    congr 2
    field_simp [hσ.ne']
    ring
  have hfpath (s : ℝ≥0) (hs : s ≤ T') (ω : Ω) : f s (β * s + W s ω) = E s ω := by
    rw [hfvalue, hψid s (NNReal.coe_le_coe.2 hs), hshift]
  have hfxpath (s : ℝ≥0) (hs : s ≤ T') (ω : Ω) :
      f_x s (β * s + W s ω) = σ * M.asset () s ω *
        Phi (bsd1 (M.asset () s ω) F r σ (T - s)) := by
    dsimp only [f_x]
    rw [hψid s (NNReal.coe_le_coe.2 hs)]
    rw [← delta_mul_diffusion, hshift]
    ring
  have hnorm (s : ℝ≥0) (hs : s ≤ T') (ω : Ω) :
      σE s ω * E s ω = σ * M.asset () s ω *
        Phi (bsd1 (M.asset () s ω) F r σ (T - s)) :=
    equityVolatility_mul_value hF hσ (mul_pos hV₀ (Real.exp_pos _))
      (sub_pos.2 (NNReal.coe_lt_coe.2 (hs.trans_lt hT')))
  have casset (ω : Ω) : Continuous fun s : ℝ≥0 ↦ M.asset () s ω := by
    have hWω := hWcont ω
    unfold M market pathAssets
    fun_prop
  have cΔ (ω : Ω) : ContinuousOn (fun s : ℝ≥0 ↦
      Phi (bsd1 (M.asset () s ω) F r σ (T - s))) (Icc 0 T') :=
    (continuousOn_equity_data hWcont hF hσ hV₀ hT'' ω).2
  have hcG : ∀ᵐ ω ∂μ, ContinuousOn (fun s : ℝ≥0 ↦ σE s ω * E s ω) (Icc 0 T') :=
    .of_forall fun ω ↦ (((casset ω).continuousOn.const_mul σ).mul (cΔ ω)).congr
      fun s hs ↦ hnorm s hs.2 ω
  have hcongr := ae_predItoIntegral_congr hW T' hWmeas hWcont hpredX hcX
    (equityGain_isStronglyPredictable hWmeas hWcont F r σ V₀ m T) hcG (by
      filter_upwards [hX] with ω hω s hs
      change f_x s (X s ω) * 1 = σE s ω * E s ω
      rw [hω s hs, mul_one, hfxpath s hs.2 ω, hnorm s hs.2 ω])
  have hprice : M.price Q (europeanCall F T) = bsV F r σ V₀ T :=
    price_europeanCall_eq_bsV hW hWmeas hTH hV₀ hF hσ hT
  have hzero : f 0 0 = bsV F r σ V₀ T := by
    rw [hfvalue, hψid 0 T'.coe_nonneg]
    simp [gbmValue]
  change ∀ᵐ ω ∂μ, ∀ t ∈ Icc (0 : ℝ≥0) T',
    E t ω = M.price Q (europeanCall F T) +
      (∫ s in Ioc 0 t, (r * E s ω + (m - r) * M.asset () s ω *
        Phi (bsd1 (M.asset () s ω) F r σ (T - s))) ∂timeMeasure) +
      predItoIntegral (μ := μ) T' hWmeas
        (equityGain_isStronglyPredictable hWmeas hWcont F r σ V₀ m T) t ω
  filter_upwards [hIto, hX, hcongr] with ω hItoω hXω hcongrω t ht
  have hdrift : (∫ s in Ioc 0 t, (f_t s (X s ω) + f_x s (X s ω) * β +
        1 / 2 * (f_xx s (X s ω) * 1 ^ 2)) ∂timeMeasure) =
      ∫ s in Ioc 0 t, (r * E s ω + (m - r) * M.asset () s ω *
        Phi (bsd1 (M.asset () s ω) F r σ (T - s))) ∂timeMeasure := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hs' : s ∈ Icc (0 : ℝ≥0) T' := ⟨zero_le, hs.2.trans ht.2⟩
    calc
      _ = r * f s (X s ω) + β * f_x s (X s ω) := by
        dsimp only [f_t]
        rw [hψ' s (NNReal.coe_le_coe.2 hs'.2)]
        ring
      _ = _ := by
        rw [hXω s hs', hfpath s hs'.2 ω, hfxpath s hs'.2 ω]
        dsimp [β]
        field_simp [hσ.ne']
  have hresult := hItoω t ht
  change f t (X t ω) = f 0 0 + _ + _ at hresult
  rw [hXω t ht, hfpath t ht.2 ω, hzero, hdrift, hcongrω t ht, ← hprice] at hresult
  exact hresult

end MathFin.Contracts.Merton
