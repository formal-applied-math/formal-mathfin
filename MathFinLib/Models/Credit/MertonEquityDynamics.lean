/-
Copyright (c) 2026 Huishu Xue. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huishu Xue, Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.BlackScholesSDE
public import MathFinLib.Models.BlackScholes.DeltaHedge
public import MathFinLib.Models.BlackScholes.ImpliedVolExistence
public import MathFinLib.Models.BlackScholes.GirsanovDriver
public import MathFinLib.Models.Credit.MertonMarket

/-!
# Equity volatility from the dynamics of Merton's equity

The equity of a firm in Merton's model is a European call on the assets `V` of the firm, struck at
the face value `F` of its debt. When `dV = m V dt + σ V dB`, the equity `E_t = C(V_t, T − t)` has
the differential

  `dE = (r E + (m − r) V Φ(d₁)) dt + σ_E E dB`, `σ_E E = σ V Φ(d₁)`,

on `[0, T]`, up to and including the maturity of the debt (`hasItoDifferential_equity`). It is the
differential of the call price along its stock (`hasItoDifferential_bsCallPrice`) with the
coefficient of the noise divided by the value of the equity, which is positive before the maturity.
The relative coefficient `σ_E` is the volatility of the equity, the second equation of the
calibration of Merton's model.

The market `BlackScholes.market` has two laws. Under the physical law the assets have the drift `m`
and the noise of the market (`hasItoDifferential_equity_physical`). Under the pricing measure their
drift is `r` and their noise is the Girsanov driver, so the drift of the equity is `r E`
(`hasItoDifferential_equity_constGirsanovMeasure`). In both cases the initial value of the equity is
the market's price of the contract (`equity_initial_eq_market_price`).

## Main definitions

* `equityVolatility`: the relative diffusion coefficient of the positive equity value.

## Main results

* `hasItoDifferential_equity`: the differential of the equity, for a Brownian motion of any
  filtration and any drift of the assets.
* `hasItoDifferential_equity_physical`, `hasItoDifferential_equity_constGirsanovMeasure`: the same
  in the market, under the physical law and under the pricing measure.
* `equityVolatility_mul_market_price`: the equation for the volatility in Merton's calibration, at
  time zero.
* `equity_initial_eq_market_price`: the equity starts at the market's price of the call.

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

open MeasureTheory ProbabilityTheory
open MathFinLib.Contracts MathFinLib.Contracts.BlackScholes
open MathFinLib.FilteredIto.CommonNoise (IsBrownianFamily)
open MathFinLib.FilteredIto.CommonPredictable (ae_lt_timeMeasureT)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal

namespace MathFinLib.Contracts.Merton

/-- The volatility of the equity, `σ V Φ(d₁) / E`: the coefficient of the noise in the relative
change of the equity (`hasItoDifferential_equity`). It is meant for positive `V`, `F`, `σ` and `τ`,
where `E` is positive. -/
noncomputable def equityVolatility (F r σ V τ : ℝ) : ℝ :=
  σ * V * Phi (bsd1 V F r σ τ) / bsCallFormula F r σ V τ

/-- The equity value is strictly positive before maturity for positive firm value, debt face
and asset volatility. -/
theorem equityValue_pos {F r σ V τ : ℝ} (hF : 0 < F) (hσ : 0 < σ) (hV : 0 < V)
    (hτ : 0 < τ) : 0 < bsCallFormula F r σ V τ :=
  (le_max_right _ _).trans_lt (bsCallFormula_gt_intrinsic hF hτ hV hσ)

/-- The relative equity diffusion is positive in the financial domain. -/
theorem equityVolatility_pos {F r σ V τ : ℝ} (hF : 0 < F) (hσ : 0 < σ) (hV : 0 < V)
    (hτ : 0 < τ) : 0 < equityVolatility F r σ V τ :=
  div_pos (mul_pos (mul_pos hσ hV) (Phi_pos _)) (equityValue_pos hF hσ hV hτ)

/-- The noise of the equity: `σ_E E = σ V Φ(d₁)`. -/
theorem equityVolatility_mul_value {F r σ V τ : ℝ} (hF : 0 < F) (hσ : 0 < σ)
    (hV : 0 < V) (hτ : 0 < τ) :
    equityVolatility F r σ V τ * bsCallFormula F r σ V τ = σ * V * Phi (bsd1 V F r σ τ) :=
  div_mul_cancel₀ _ (equityValue_pos hF hσ hV hτ).ne'

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **The dynamics of Merton's equity.** Let the assets of the firm be `dV = m V dt + σ V dB`, for a
Brownian motion `B` of a filtration that contains the null events at time zero, and let
`E_t = C(V_t, T − t)` be the call on them struck at the face value `F` of the debt. On `[0, T]`

  `dE = (r E + (m − r) V Φ(d₁)) dt + σ_E E dB`,

with the volatility `σ_E` of the equity. At `T` the value `E_T` is the payoff `(V_T − F)⁺`. -/
theorem hasItoDifferential_equity {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
    (hB : IsFilteredPreBrownian B ℱ μ) (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) {V₀ F σ : ℝ} {T : ℝ≥0} (hT : 0 < T) (hV₀ : 0 < V₀)
    (hF : 0 < F) (hσ : 0 < σ) (m r : ℝ) :
    let V := pathAssets V₀ m σ B ()
    let E := fun (t : ℝ≥0) ω ↦ bsCallPrice F r σ (V t ω) (T - t)
    HasItoDifferential (.singleton hB) T E
      (fun s ω ↦ r * E s ω + (m - r) * V s ω * Phi (bsd1 (V s ω) F r σ (T - s)))
      fun _ s ω ↦ equityVolatility F r σ (V s ω) (T - s) * E s ω := by
  intro V E
  have hV (t : ℝ≥0) (ω : Ω) : 0 < V t ω := mul_pos hV₀ (Real.exp_pos _)
  refine (hasItoDifferential_bsCallPrice (S := V) (r := r) (fun _ ↦ hBcont) h0 hT hF hσ
    (isStronglyPredictable_pathAssets hB.stronglyAdapted hBcont V₀ m σ)
    (hasItoDifferential_pathAssets hB hBcont T V₀ m σ) (ae_of_all _ fun ω t _ ↦ hV t ω)
    (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ by simp [V])).congr (ae_of_all _ fun _ _ _ ↦ rfl)
    (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_) fun _ ↦ ae_of_all _ fun ω ↦ ?_
  · simp only [hedgeDelta, V, E]
    ring
  · filter_upwards [ae_lt_timeMeasureT T] with s hs
    have hs' : 0 < (T : ℝ) - s := sub_pos.2 (NNReal.coe_lt_coe.2 hs)
    simp only [E]
    rw [bsCallPrice_eq_formula (hV s ω) hF hσ hs',
      equityVolatility_mul_value hF hσ (hV s ω) hs', hedgeDelta, mul_comm]

variable {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t))

/-- **The equation for the volatility in Merton's calibration**: `σ_E E₀ = σ V₀ Φ(d₁)`, with `E₀`
the market's price of the equity. -/
theorem equityVolatility_mul_market_price {V₀ F m r σ : ℝ} {T H : ℝ≥0}
    (hTH : T ≤ H) (hV₀ : 0 < V₀) (hF : 0 < F) (hσ : 0 < σ) (hT : 0 < (T : ℝ)) :
    equityVolatility F r σ V₀ T *
        (market μ hWmeas V₀ m r σ).price
          (constGirsanovMeasure hW hWmeas ((m - r) / σ) H) (europeanCall F T)
      = σ * V₀ * Phi (bsd1 V₀ F r σ T) := by
  rw [price_europeanCall_eq_bsCallFormula hW hWmeas hTH hV₀ hF hσ hT]
  exact equityVolatility_mul_value hF hσ hV₀ hT

/-- The equity starts, almost surely, at the market's price of the call under the pricing
measure. -/
theorem equity_initial_eq_market_price {V₀ F m r σ : ℝ} {T H : ℝ≥0} (hTH : T ≤ H) (hσ : σ ≠ 0)
    (hT : 0 < (T : ℝ)) :
    ∀ᵐ ω ∂μ, bsCallPrice F r σ ((market μ hWmeas V₀ m r σ).asset () 0 ω) (T - (0 : ℝ≥0)) =
      (market μ hWmeas V₀ m r σ).price
        (constGirsanovMeasure hW hWmeas ((m - r) / σ) H) (europeanCall F T) := by
  filter_upwards [ae_asset_zero_eq hW hWmeas (S_0 := V₀) (m := m) (r := r) (σ := σ)
    Measure.AbsolutelyContinuous.rfl] with ω hω
  rw [hω, price_europeanCall_eq_bsCallPrice hW hWmeas hTH hσ hT, NNReal.coe_zero, sub_zero]

/-- **The dynamics of the equity under the physical law.** In the market with the asset drift `m`,
`dE = (r E + (m − r) V Φ(d₁)) dt + σ_E E dW` on `[0, T]`. The filtration is the one generated by `W`
with the null events. -/
theorem hasItoDifferential_equity_physical (hWcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω)
    {V₀ F σ : ℝ} {T : ℝ≥0} (hT : 0 < T) (hV₀ : 0 < V₀) (hF : 0 < F) (hσ : 0 < σ) (m r : ℝ) :
    let V := (market μ hWmeas V₀ m r σ).asset ()
    let E := fun (t : ℝ≥0) ω ↦ bsCallPrice F r σ (V t ω) (T - t)
    HasItoDifferential
      (IsBrownianFamily.singleton (hW.isFilteredPreBrownian hWmeas)).nullAugmentation T E
      (fun s ω ↦ r * E s ω + (m - r) * V s ω * Phi (bsd1 (V s ω) F r σ (T - s)))
      fun _ s ω ↦ equityVolatility F r σ (V s ω) (T - s) * E s ω :=
  hasItoDifferential_equity
    ((IsBrownianFamily.singleton (hW.isFilteredPreBrownian hWmeas)).nullAugmentation.filtered ())
    hWcont le_sup_right hT hV₀ hF hσ m r

/-- **The dynamics of the equity under the pricing measure.** Under the Girsanov measure of the
market at a horizon `H ≥ T` the equity earns the rate, `dE = r E dt + σ_E E dB` on `[0, T]`, where
`B` is the Girsanov driver and `σ_E` is the volatility of the equity under the physical law. -/
theorem hasItoDifferential_equity_constGirsanovMeasure
    (hWcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω)
    {V₀ F m r σ : ℝ} {T H : ℝ≥0} (hTH : T ≤ H) (hT : 0 < T) (hV₀ : 0 < V₀) (hF : 0 < F)
    (hσ : 0 < σ) :
    let Q := constGirsanovMeasure hW hWmeas ((m - r) / σ) H
    let _ : IsProbabilityMeasure Q := constGirsanovMeasure_isProbabilityMeasure hW hWmeas _ H
    let V := (market μ hWmeas V₀ m r σ).asset ()
    let E := fun (t : ℝ≥0) ω ↦ bsCallPrice F r σ (V t ω) (T - t)
    HasItoDifferential (IsBrownianFamily.singleton
        ((isPreBrownianReal_girsanovDriver hW hWmeas ((m - r) / σ) H).isFilteredPreBrownian
          (measurable_girsanovDriver hWmeas ((m - r) / σ) H))).nullAugmentation
      T E (fun s ω ↦ r * E s ω)
      fun _ s ω ↦ equityVolatility F r σ (V s ω) (T - s) * E s ω := by
  intro Q _ V E
  have hB := isPreBrownianReal_girsanovDriver hW hWmeas ((m - r) / σ) H
  have hBm := measurable_girsanovDriver hWmeas ((m - r) / σ) H
  have hV {t : ℝ≥0} (ht : t ≤ T) (ω : Ω) :
      pathAssets V₀ r σ (girsanovDriver W ((m - r) / σ) H) () t ω = V t ω :=
    (pathAssets_eq_girsanovDriver hσ.ne' (ht.trans hTH) ω).symm
  have h := hasItoDifferential_equity
    ((IsBrownianFamily.singleton (hB.isFilteredPreBrownian hBm)).nullAugmentation.filtered ())
    (fun ω ↦ continuous_girsanovDriver (hWcont ω) _ H) le_sup_right hT hV₀ hF hσ r r
  refine h.congr (ae_of_all _ fun ω t ht ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
    fun _ ↦ ae_of_all _ fun ω ↦ ?_
  · simp only [E, hV ht ω]
  · filter_upwards [ae_lt_timeMeasureT T] with s hs
    simp only [E, hV hs.le ω, sub_self, zero_mul, add_zero]
  · filter_upwards [ae_lt_timeMeasureT T] with s hs
    simp only [E, hV hs.le ω]

end MathFinLib.Contracts.Merton
