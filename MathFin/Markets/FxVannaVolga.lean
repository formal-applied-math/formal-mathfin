/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Markets.FxSmileQuotes
public import MathFin.Probability.Analysis.DerivOfDeriv
public import MathFin.Models.BlackScholes.PriceGreeks
public import MathFin.Probability.Gaussian.NormalTail
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The vanna-volga replication legs, the 3x3 weight system and the broker strangle

The FX vanna-volga method adjusts the Black-Scholes price of an instrument by the market
cost of a portfolio that replicates the instrument's three volatility Greeks - vega, vanna
and volga - with three liquid FX strategies: the ATM straddle, the risk reversal and the
broker butterfly (Bossens-Rayee-Skantzos-Deelstra, section 4.1; Castagna-Mercurio 2007).
Following Bossens-Rayee-Skantzos-Deelstra eq. (14), the legs are portfolios of Black-Scholes
contract values struck at the `Δ`-level strikes solved at the ATM volatility, read in the
driftless forward model (`r = 0`) on the same flat slice on which
`MathFin/Markets/FxSmileQuotes.lean` proves the quote algebra. This file gives the legs their
contract-value Greeks, states the weighted smile-cost price, proves the ATM cancellation that
turns it into the paper's eq. (19), proves the uniqueness of the weights of eq. (17) through
the invertibility of the 3x3 Greek matrix at unit spot, and proves the existence and
uniqueness of the 1-vol broker strangle of eq. (11).

## Main definitions

* `vvAtmValue`, `vvRiskReversal`, `vvButterfly` - the three legs as functions of the
  volatility slot `v`; `vvAtmValue` is proved equal to half the canonical value of the
  reified `straddle`.
* `vvPrice` - the vanna-volga price: the Black-Scholes price plus the three legs' weighted
  smile costs (eq. (16), (19)).
* `vvGreekMatrix` - the 3x3 matrix whose rows are (vega, vanna, volga) and whose columns
  are the legs (eq. (17)-(18), the Greeks at the base volatility).
* `vvVegaWeightedBlend` - the vega-weighted strangle vol of eq. (13).

## Main results

* Leg Greeks (`hasDerivAt_vvAtmValue_sigma`, `hasDerivAt_S_deriv_vvAtmValue_sigma`,
  `hasDerivAt_deriv_vvAtmValue_sigma`, and the risk reversal and butterfly companions):
  each leg's vega, vanna and volga as explicit closed forms. At symmetric strikes the ATM
  leg's volga vanishes (`d₁ = 0` at the ATM strike) and the risk reversal's vega vanishes
  (the Gaussian density is even in the wing argument).
* `vvPrice_eq` - the headline: when the smile's ATM pillar is the flat volatility, the ATM
  smile cost vanishes (the paper's "zero by construction" note on eq. (19)) and
  `X^VV = X^BS + w_RR (RR^mkt - RR^BS) + w_BF (BF^mkt - BF^BS)`.
* `vvGreekMatrix_mulVec_eq_zero_iff_eq_zero`, `existsUnique_vvWeights` - at unit spot with
  symmetric wings off the ATM, the Greek matrix kills no nonzero weight vector, hence is
  invertible, and every target Greek vector of eq. (17) is matched by exactly one weight
  vector.
* `vvFlatStrikesGreek_relations` - the flat-slice `Δ`-strikes of
  `MathFin/Markets/FxSmileQuotes.lean` satisfy the system's structural hypotheses, so the
  weight system applies to the market's quoting convention.
* `vvVegaWeightedBlend_eq_half_sum` - on the symmetric flat slice the two wing vegas
  coincide, so the vega weighting collapses to the arithmetic mean of the wing vols.
* `existsUnique_brokerStrangleVol` - at out-of-the-money wings the strangle value is
  continuous and strictly increasing in the volatility, tends to `0` at `0⁺` and to
  `S + K_p` at `∞`, so the equality of eq. (11) pins exactly one volatility.

## Scope

What is **not** proved: the Itô justification of the method and the quadratic-smile
Taylor equivalence (BRSD §4.2-§4.3); the attenuation factors of eq. (20)-(21); no-arbitrage
content of the prices; the premium-included delta conventions; and the strikes of eq. (11)
are fixed at the ATM-volatility `Δ`-strikes of eq. (14), while the paper's broker strangle
solves the strikes at the strangle vol itself (its pseudo-algorithm 1) - the fixed point here
is in the volatility only, at the fixed strikes. The invertibility of the Greek matrix is
proved at unit spot (`S = 1`): at general spot the determinant carries an `S`-dependent
factor and the matrix need not be invertible.

## References

* [F. Bossens, G. Rayée, N. S. Skantzos and G. Deelstra, *Vanna-Volga methods applied to FX
  derivatives: from theory to market practice*][BossensRayeeSkantzosDeelstra2010], §3.3, §4.1
* [A. Castagna and F. Mercurio, *The Vanna-Volga method for implied
  volatilities*][CastagnaMercurio2007]
* [U. Wystup, *Vanilla Options*][Wystup2002]

## Tags

vanna, volga, vanna-volga, overhedge, replicating portfolio, broker strangle, risk reversal,
butterfly, FX smile, MSC 91G15, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin

open Real MeasureTheory ProbabilityTheory Filter Topology
open MathFin.ForwardSmile (dpl)

/-! ## The three replication legs -/

/-- **The ATM straddle leg** (Bossens-Rayee-Skantzos-Deelstra eq. (14), `ATM =
½Straddle(K_ATM)`): half the value of the straddle struck at `K`, read as a function of the
volatility slot `v`, in the driftless forward model (`r = 0`). Half the straddle is a
portfolio of contract values: half the reified `straddle`'s canonical value
(`vvAtmValue_eq_value_scale_straddle`). -/
noncomputable def vvAtmValue (K v S T : ℝ) : ℝ :=
  (bsCallPrice K 0 v S T + bsPutPrice K 0 v S T) / 2

/-- **The risk reversal leg** (eq. (14), `RR = Call(K_c, σ(K_c)) − Put(K_p, σ(K_p))`):
long the call struck at `K_c`, short the put struck at `K_p`, as a function of the
volatility slot `v` - the leg the market reads through the quoted risk reversal. -/
noncomputable def vvRiskReversal (K_c K_p v S T : ℝ) : ℝ :=
  bsCallPrice K_c 0 v S T - bsPutPrice K_p 0 v S T

/-- **The broker butterfly leg** (eq. (14), `BF = ½Strangle(K_c, K_p) − ½Straddle(K_ATM)`):
half the wing strangle minus half the ATM straddle, as a function of the volatility slot
`v` - the leg the market reads through the quoted butterfly. -/
noncomputable def vvButterfly (K_c K_p K_atm v S T : ℝ) : ℝ :=
  (bsCallPrice K_c 0 v S T + bsPutPrice K_p 0 v S T
      - (bsCallPrice K_atm 0 v S T + bsPutPrice K_atm 0 v S T)) / 2

/-- The ATM leg is half the canonical value of the reified straddle `Contracts.straddle`:
the leg is a portfolio of Black-Scholes contract values, through
`Contracts.Contract.value_both` and `Contracts.Contract.value_scale`. -/
theorem vvAtmValue_eq_value_scale_straddle (K v S T : ℝ) :
    vvAtmValue K v S T
      = (Contracts.Contract.scale (1 / 2) (Contracts.straddle K T.toNNReal)).value
          (gaussianReal 0 1) (fun _ _ ↦ Real.exp (-0 * T.toNNReal))
          (Contracts.BlackScholes.assets S 0 v T.toNNReal id) := by
  rw [Contracts.Contract.value_scale]
  simp only [Contracts.straddle]
  rw [Contracts.Contract.value_both (gaussianReal 0 1) (fun _ _ ↦ Real.exp (-0 * T.toNNReal))
    (Contracts.BlackScholes.assets S 0 v T.toNNReal id)
    (Contracts.europeanCall K T.toNNReal) (Contracts.europeanPut K T.toNNReal)
    (integrable_bsCallPrice_pathPV K 0 v S T) (integrable_bsPutPrice_pathPV K 0 v S T)]
  simp [vvAtmValue, bsCallPrice, bsPutPrice]
  ring

/-! ## Greeks of the legs -/

/-- The put's volatility-derivative is the vega closed form `bsVega` (the public
`hasDerivAt_bsPutPrice_sigma` states it as the explicit product; this is the `bsVega`
form the leg algebra consumes). -/
private lemma hasDerivAt_bsPutPrice_vega {K r : ℝ} (hK : 0 < K) {S σ τ : ℝ}
    (hS : 0 < S) (hσ : 0 < σ) (hτ : 0 < τ) :
    HasDerivAt (fun v ↦ bsPutPrice K r v S τ) (bsVega K r S τ σ) σ :=
  (hasDerivAt_bsPutPrice_sigma hK hS hσ hτ).congr_deriv rfl

/-- The vega function's spot-derivative is the vanna: near a positive spot, the
spot-derivative of `bsVega` is the closed-form vanna `-ϕ(d₁) d₂ / σ` - the transfer used to
read the legs' vannas as spot-derivatives of their vegas. -/
private lemma hasDerivAt_bsVega_S {K : ℝ} (hK : 0 < K) (hσ : 0 < σ) {S τ : ℝ} (hS : 0 < S)
    (hτ : 0 < τ) :
    HasDerivAt (fun s ↦ bsVega K 0 s τ σ)
      (-(gaussianPDFReal 0 1 (bsd1 S K 0 σ τ) * bsd2 S K 0 σ τ / σ)) S := by
  refine (hasDerivAt_S_deriv_bsCallPrice_sigma (r := 0) hK hσ hS hτ).congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hS] with s _
  show bsVega K 0 s τ σ = deriv (fun σ' ↦ bsCallPrice K 0 σ' s τ) σ
  exact (hasDerivAt_bsCallPrice_sigma (r := 0) hK (by positivity : (0:ℝ) < s) hσ hτ).deriv.symm

/-- The vega function's volatility-derivative is the volga: `bsVega` read as a function of
the volatility has derivative `bsVolga` - the transfer used to read the legs' volgas as
derivatives of their vegas. -/
private lemma hasDerivAt_bsVega_sigma {K r : ℝ} (hK : 0 < K) {S σ τ : ℝ} (hS : 0 < S)
    (hσ : 0 < σ) (hτ : 0 < τ) :
    HasDerivAt (fun v ↦ bsVega K r S τ v) (bsVolga K r S τ σ) σ := by
  refine (hasDerivAt_deriv_bsCallPrice_sigma hK hS hσ hτ).congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hσ] with v _
  show bsVega K r S τ v = deriv (fun σ' ↦ bsCallPrice K r σ' S τ) v
  exact (hasDerivAt_bsCallPrice_sigma hK hS (by positivity) hτ).deriv.symm

/-- **Vega of the ATM straddle leg**: the volatility-derivative of `vvAtmValue` is the
single-option vega `bsVega` at the leg's strike - the straddle doubles the vega and the leg
halves it. -/
theorem hasDerivAt_vvAtmValue_sigma {K : ℝ} (hK : 0 < K) {S σ τ : ℝ} (hS : 0 < S)
    (hσ : 0 < σ) (hτ : 0 < τ) :
    HasDerivAt (fun v ↦ vvAtmValue K v S τ) (bsVega K 0 S τ σ) σ := by
  refine ((hasDerivAt_bsCallPrice_sigma (r := 0) hK hS hσ hτ).add
    (hasDerivAt_bsPutPrice_vega (r := 0) hK hS hσ hτ)).div_const 2 |>.congr_deriv ?_
  ring

/-- **Vanna of the ATM straddle leg**: the spot-derivative of the leg's vega is the
single-option vanna `-ϕ(d₁) d₂ / σ` at the leg's strike. -/
theorem hasDerivAt_S_deriv_vvAtmValue_sigma {K : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    {S τ : ℝ} (hS : 0 < S) (hτ : 0 < τ) :
    HasDerivAt (fun s ↦ deriv (fun v ↦ vvAtmValue K v s τ) σ)
      (-(gaussianPDFReal 0 1 (bsd1 S K 0 σ τ) * bsd2 S K 0 σ τ / σ)) S := by
  have hF : ∀ᶠ s in 𝓝 S, HasDerivAt (fun v ↦ vvAtmValue K v s τ) (bsVega K 0 s τ σ) σ := by
    filter_upwards [eventually_gt_nhds hS] with s hs
    exact ((hasDerivAt_bsCallPrice_sigma (r := 0) hK (by positivity : (0:ℝ) < s) hσ hτ).add
      (hasDerivAt_bsPutPrice_vega (r := 0) hK (by positivity : (0:ℝ) < s) hσ hτ)).div_const 2 |>
      fun h => h.congr_deriv (by ring)
  exact hasDerivAt_deriv_param_of_eventually hF (hasDerivAt_bsVega_S hK hσ hS hτ)

/-- **Volga of the ATM straddle leg**: the second volatility-derivative of `vvAtmValue` is
the single-option volga `bsVolga` at the leg's strike. -/
theorem hasDerivAt_deriv_vvAtmValue_sigma {K : ℝ} (hK : 0 < K) {S σ τ : ℝ} (hS : 0 < S)
    (hσ : 0 < σ) (hτ : 0 < τ) :
    HasDerivAt (deriv fun v ↦ vvAtmValue K v S τ) (bsVolga K 0 S τ σ) σ := by
  have hf : ∀ᶠ y in 𝓝 σ, HasDerivAt (fun v ↦ vvAtmValue K v S τ) (bsVega K 0 S τ y) y := by
    filter_upwards [eventually_gt_nhds hσ] with y hy
    exact hasDerivAt_vvAtmValue_sigma hK hS hy hτ
  exact hasDerivAt_deriv_of_eventually hf (hasDerivAt_bsVega_sigma (r := 0) hK hS hσ hτ)

/-- **Vega of the risk reversal leg**: the volatility-derivative of `vvRiskReversal` is the
difference of the call and put vegas at the two wing strikes. -/
theorem hasDerivAt_vvRiskReversal_sigma {K_c K_p : ℝ} (hKc : 0 < K_c) (hKp : 0 < K_p)
    {S σ τ : ℝ} (hS : 0 < S) (hσ : 0 < σ) (hτ : 0 < τ) :
    HasDerivAt (fun v ↦ vvRiskReversal K_c K_p v S τ)
      (bsVega K_c 0 S τ σ - bsVega K_p 0 S τ σ) σ :=
  (hasDerivAt_bsCallPrice_sigma (r := 0) hKc hS hσ hτ).sub
    (hasDerivAt_bsPutPrice_vega (r := 0) hKp hS hσ hτ)

/-- **Vanna of the risk reversal leg**: the spot-derivative of the leg's vega is the
difference of the call and put vannas at the two wing strikes. -/
theorem hasDerivAt_S_deriv_vvRiskReversal_sigma {K_c K_p : ℝ} (hKc : 0 < K_c)
    (hKp : 0 < K_p) (hσ : 0 < σ) {S τ : ℝ} (hS : 0 < S) (hτ : 0 < τ) :
    HasDerivAt (fun s ↦ deriv (fun v ↦ vvRiskReversal K_c K_p v s τ) σ)
      ((-(gaussianPDFReal 0 1 (bsd1 S K_c 0 σ τ) * bsd2 S K_c 0 σ τ / σ))
        - (-(gaussianPDFReal 0 1 (bsd1 S K_p 0 σ τ) * bsd2 S K_p 0 σ τ / σ))) S := by
  have hF : ∀ᶠ s in 𝓝 S, HasDerivAt (fun v ↦ vvRiskReversal K_c K_p v s τ)
      (bsVega K_c 0 s τ σ - bsVega K_p 0 s τ σ) σ := by
    filter_upwards [eventually_gt_nhds hS] with s hs
    exact (hasDerivAt_bsCallPrice_sigma (r := 0) hKc (by positivity : (0:ℝ) < s) hσ hτ).sub
      (hasDerivAt_bsPutPrice_vega (r := 0) hKp (by positivity : (0:ℝ) < s) hσ hτ)
  exact hasDerivAt_deriv_param_of_eventually hF
    ((hasDerivAt_bsVega_S hKc hσ hS hτ).sub (hasDerivAt_bsVega_S hKp hσ hS hτ))

/-- **Volga of the risk reversal leg**: the second volatility-derivative of
`vvRiskReversal` is the difference of the call and put volgas at the two wing strikes. -/
theorem hasDerivAt_deriv_vvRiskReversal_sigma {K_c K_p : ℝ} (hKc : 0 < K_c)
    (hKp : 0 < K_p) {S σ τ : ℝ} (hS : 0 < S) (hσ : 0 < σ) (hτ : 0 < τ) :
    HasDerivAt (deriv fun v ↦ vvRiskReversal K_c K_p v S τ)
      (bsVolga K_c 0 S τ σ - bsVolga K_p 0 S τ σ) σ := by
  have hf : ∀ᶠ y in 𝓝 σ, HasDerivAt (fun v ↦ vvRiskReversal K_c K_p v S τ)
      (bsVega K_c 0 S τ y - bsVega K_p 0 S τ y) y := by
    filter_upwards [eventually_gt_nhds hσ] with y hy
    exact (hasDerivAt_bsCallPrice_sigma (r := 0) hKc hS hy hτ).sub
      (hasDerivAt_bsPutPrice_vega (r := 0) hKp hS hy hτ)
  exact hasDerivAt_deriv_of_eventually hf
    ((hasDerivAt_bsVega_sigma (r := 0) hKc hS hσ hτ).sub
      (hasDerivAt_bsVega_sigma (r := 0) hKp hS hσ hτ))

/-- **Vega of the broker butterfly leg**: the volatility-derivative of `vvButterfly` is
half the wing strangle's vega minus the ATM leg's vega. -/
theorem hasDerivAt_vvButterfly_sigma {K_c K_p K_atm : ℝ} (hKc : 0 < K_c) (hKp : 0 < K_p)
    (hKatm : 0 < K_atm) {S σ τ : ℝ} (hS : 0 < S) (hσ : 0 < σ) (hτ : 0 < τ) :
    HasDerivAt (fun v ↦ vvButterfly K_c K_p K_atm v S τ)
      ((bsVega K_c 0 S τ σ + bsVega K_p 0 S τ σ) / 2 - bsVega K_atm 0 S τ σ) σ := by
  have h := ((((hasDerivAt_bsCallPrice_sigma (r := 0) hKc hS hσ hτ).add
    (hasDerivAt_bsPutPrice_vega (r := 0) hKp hS hσ hτ)).div_const 2).sub
    (hasDerivAt_vvAtmValue_sigma hKatm hS hσ hτ))
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall ?_) |>.congr_deriv ?_
  · intro v
    show vvButterfly K_c K_p K_atm v S τ
      = (bsCallPrice K_c 0 v S τ + bsPutPrice K_p 0 v S τ) / 2 - vvAtmValue K_atm v S τ
    simp only [vvButterfly, vvAtmValue]
    ring
  · ring

/-- **Vanna of the broker butterfly leg**: the spot-derivative of the leg's vega is half
the wing strangle's vanna minus the ATM leg's vanna. -/
theorem hasDerivAt_S_deriv_vvButterfly_sigma {K_c K_p K_atm : ℝ} (hKc : 0 < K_c)
    (hKp : 0 < K_p) (hKatm : 0 < K_atm) (hσ : 0 < σ) {S τ : ℝ} (hS : 0 < S) (hτ : 0 < τ) :
    HasDerivAt (fun s ↦ deriv (fun v ↦ vvButterfly K_c K_p K_atm v s τ) σ)
      (((-(gaussianPDFReal 0 1 (bsd1 S K_c 0 σ τ) * bsd2 S K_c 0 σ τ / σ))
          - (gaussianPDFReal 0 1 (bsd1 S K_p 0 σ τ) * bsd2 S K_p 0 σ τ / σ)) / 2
        + gaussianPDFReal 0 1 (bsd1 S K_atm 0 σ τ) * bsd2 S K_atm 0 σ τ / σ) S := by
  have hF : ∀ᶠ s in 𝓝 S, HasDerivAt (fun v ↦ vvButterfly K_c K_p K_atm v s τ)
      ((bsVega K_c 0 s τ σ + bsVega K_p 0 s τ σ) / 2 - bsVega K_atm 0 s τ σ) σ := by
    filter_upwards [eventually_gt_nhds hS] with s hs
    refine ((((hasDerivAt_bsCallPrice_sigma (r := 0) hKc (by positivity : (0:ℝ) < s) hσ hτ).add
      (hasDerivAt_bsPutPrice_vega (r := 0) hKp (by positivity : (0:ℝ) < s) hσ hτ)).div_const 2).sub
      (hasDerivAt_vvAtmValue_sigma hKatm (by positivity : (0:ℝ) < s) hσ hτ))
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall ?_) |>.congr_deriv ?_
    · intro v
      show vvButterfly K_c K_p K_atm v s τ
        = (bsCallPrice K_c 0 v s τ + bsPutPrice K_p 0 v s τ) / 2 - vvAtmValue K_atm v s τ
      simp only [vvButterfly, vvAtmValue]
      ring
    · ring
  refine hasDerivAt_deriv_param_of_eventually hF
    ((((hasDerivAt_bsVega_S hKc hσ hS hτ).add (hasDerivAt_bsVega_S hKp hσ hS hτ)).div_const 2).sub
      (hasDerivAt_bsVega_S hKatm hσ hS hτ)) |>.congr_deriv ?_
  ring

/-- **Volga of the broker butterfly leg**: the second volatility-derivative of
`vvButterfly` is half the wing strangle's volga minus the ATM leg's volga. -/
theorem hasDerivAt_deriv_vvButterfly_sigma {K_c K_p K_atm : ℝ} (hKc : 0 < K_c)
    (hKp : 0 < K_p) (hKatm : 0 < K_atm) {S σ τ : ℝ} (hS : 0 < S) (hσ : 0 < σ) (hτ : 0 < τ) :
    HasDerivAt (deriv fun v ↦ vvButterfly K_c K_p K_atm v S τ)
      ((bsVolga K_c 0 S τ σ + bsVolga K_p 0 S τ σ) / 2 - bsVolga K_atm 0 S τ σ) σ := by
  have hf : ∀ᶠ y in 𝓝 σ, HasDerivAt (fun v ↦ vvButterfly K_c K_p K_atm v S τ)
      ((bsVega K_c 0 S τ y + bsVega K_p 0 S τ y) / 2 - bsVega K_atm 0 S τ y) y := by
    filter_upwards [eventually_gt_nhds hσ] with y hy
    refine ((((hasDerivAt_bsCallPrice_sigma (r := 0) hKc hS hy hτ).add
      (hasDerivAt_bsPutPrice_vega (r := 0) hKp hS hy hτ)).div_const 2).sub
      (hasDerivAt_vvAtmValue_sigma hKatm hS hy hτ))
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall ?_) |>.congr_deriv ?_
    · intro v
      show vvButterfly K_c K_p K_atm v S τ
        = (bsCallPrice K_c 0 v S τ + bsPutPrice K_p 0 v S τ) / 2 - vvAtmValue K_atm v S τ
      simp only [vvButterfly, vvAtmValue]
      ring
    · ring
  exact hasDerivAt_deriv_of_eventually hf
    ((((hasDerivAt_bsVega_sigma (r := 0) hKc hS hσ hτ).add
      (hasDerivAt_bsVega_sigma (r := 0) hKp hS hσ hτ)).div_const 2).sub
      (hasDerivAt_bsVega_sigma (r := 0) hKatm hS hσ hτ))

/-! ## The vanna-volga price -/

/-- **The vanna-volga price** (Bossens-Rayee-Skantzos-Deelstra eq. (16) and (19)): the
Black-Scholes price `bs` of an instrument, plus the three legs' **smile costs** - market
value minus flat-volatility value - weighted by `w_atm`, `w_rr`, `w_bf`. The market values
read the smile: the ATM pillar `v_a`, the call wing `v_c`, the put wing `v_p`; the
flat values read the base volatility `v_0`. The legs are struck at `K_atm`, `K_c`, `K_p`. -/
noncomputable def vvPrice (K_atm K_c K_p v_0 v_a v_c v_p S T bs w_atm w_rr w_bf : ℝ) : ℝ :=
  bs
    + w_atm * (vvAtmValue K_atm v_a S T - vvAtmValue K_atm v_0 S T)
    + w_rr * ((bsCallPrice K_c 0 v_c S T - bsPutPrice K_p 0 v_p S T)
        - vvRiskReversal K_c K_p v_0 S T)
    + w_bf * (((bsCallPrice K_c 0 v_c S T + bsPutPrice K_p 0 v_p S T
          - 2 * vvAtmValue K_atm v_a S T) / 2)
        - vvButterfly K_c K_p K_atm v_0 S T)

/-- **The headline identity** (eq. (19)): when the smile's ATM pillar is the flat
volatility, the ATM smile cost vanishes - the paper's note "the ATM smile cost is zero by
construction" - and the vanna-volga price reduces to the Black-Scholes price plus the
weighted overhedges of the two wing legs:
`X^VV = X^BS + w_RR (RR^mkt - RR^BS) + w_BF (BF^mkt - BF^BS)`. -/
theorem vvPrice_eq (K_atm K_c K_p v_0 v_a v_c v_p S T bs w_atm w_rr w_bf : ℝ)
    (ha : v_a = v_0) :
    vvPrice K_atm K_c K_p v_0 v_a v_c v_p S T bs w_atm w_rr w_bf
      = bs + w_rr * ((bsCallPrice K_c 0 v_c S T - bsPutPrice K_p 0 v_p S T)
          - vvRiskReversal K_c K_p v_0 S T)
        + w_bf * (((bsCallPrice K_c 0 v_c S T + bsPutPrice K_p 0 v_p S T
            - 2 * vvAtmValue K_atm v_0 S T) / 2)
          - vvButterfly K_c K_p K_atm v_0 S T) := by
  unfold vvPrice
  rw [ha]
  ring

/-- On the flat slice (`v_a = v_c = v_p = v_0`) every smile cost vanishes and the
vanna-volga price is the Black-Scholes price. -/
theorem vvPrice_eq_of_flat (K_atm K_c K_p v_0 v_a v_c v_p S T bs w_atm w_rr w_bf : ℝ)
    (ha : v_a = v_0) (hc : v_c = v_0) (hp : v_p = v_0) :
    vvPrice K_atm K_c K_p v_0 v_a v_c v_p S T bs w_atm w_rr w_bf = bs := by
  rw [vvPrice_eq K_atm K_c K_p v_0 v_a v_c v_p S T bs w_atm w_rr w_bf ha, hc, hp]
  simp only [vvRiskReversal, vvButterfly, vvAtmValue]
  ring

/-! ## The 3x3 Greek system -/

/-- **The vanna-volga Greek matrix** (Bossens-Rayee-Skantzos-Deelstra eq. (17)-(18)): row
`i` is the Greek - vega, vanna, volga in that order - and column `j` is the leg - ATM
straddle, risk reversal, broker butterfly - the `i`-th Greek of leg `j`, evaluated at the
base volatility `v` and spot `S` and maturity `T`, in the driftless forward model. The
system of eq. (17) is `x = A * w`: matching a target Greek vector `x` by the weights `w`. -/
noncomputable def vvGreekMatrix (S v T K_atm K_c K_p : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![bsVega K_atm 0 S T v, bsVega K_c 0 S T v - bsVega K_p 0 S T v,
      (bsVega K_c 0 S T v + bsVega K_p 0 S T v) / 2 - bsVega K_atm 0 S T v;
     -(gaussianPDFReal 0 1 (bsd1 S K_atm 0 v T) * bsd2 S K_atm 0 v T) / v,
      -(gaussianPDFReal 0 1 (bsd1 S K_c 0 v T) * bsd2 S K_c 0 v T) / v
        + gaussianPDFReal 0 1 (bsd1 S K_p 0 v T) * bsd2 S K_p 0 v T / v,
      ((-(gaussianPDFReal 0 1 (bsd1 S K_c 0 v T) * bsd2 S K_c 0 v T) / v
          - gaussianPDFReal 0 1 (bsd1 S K_p 0 v T) * bsd2 S K_p 0 v T / v)) / 2
        + gaussianPDFReal 0 1 (bsd1 S K_atm 0 v T) * bsd2 S K_atm 0 v T / v;
     bsVolga K_atm 0 S T v, bsVolga K_c 0 S T v - bsVolga K_p 0 S T v,
      (bsVolga K_c 0 S T v + bsVolga K_p 0 S T v) / 2 - bsVolga K_atm 0 S T v]

/-- At the flat slice the Black-Scholes `d₁` of the strike `F * e^k` is the smile's `d₊`
in `(k, w)` coordinates (the flat total variance `w = v²T`) - the bridge between the
quoting geometry of `MathFin/Markets/FxSmileQuotes.lean` and the Greeks. -/
private theorem bsd1_exp_eq_dpl {F v T k : ℝ} (hF : 0 < F) (hv : 0 < v) :
    bsd1 F (F * Real.exp k) 0 v T = dpl k (v ^ 2 * T) := by
  rw [bsd1, dpl]
  have hlog : Real.log (F / (F * Real.exp k)) = -k := by
    rw [Real.log_div hF.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_exp]
    ring
  rw [hlog]
  have hsqrt : Real.sqrt (v ^ 2 * T) = v * Real.sqrt T := by
    rw [Real.sqrt_mul (by positivity) T, Real.sqrt_sq hv.le]
  rw [hsqrt]
  ring

/-- **The flat-slice `Δ`-strikes satisfy the weight system's structural hypotheses**: the
ATM strike carries `d₁ = 0`, the two wings carry opposite `d₁`, and (for `Δ ≠ ½`) the call
wing is off the ATM - so the 3x3 system of eq. (17) applies to the market's quoting
convention. -/
theorem vvFlatStrikesGreek_relations (F v T Δ : ℝ) (hF : 0 < F) (hv : 0 < v) (hT : 0 < T)
    (hΔ : Δ ∈ Set.Ioo 0 1) (hΔ2 : Δ ≠ 1 / 2) :
    bsd1 F (F * Real.exp (fxDeltaStrike (v ^ 2 * T) 0)) 0 v T = 0
      ∧ bsd1 F (F * Real.exp (fxDeltaStrike (v ^ 2 * T) (PhiInv Δ))) 0 v T
          = -(bsd1 F (F * Real.exp (fxDeltaStrike (v ^ 2 * T) (PhiInv (1 - Δ)))) 0 v T)
      ∧ bsd1 F (F * Real.exp (fxDeltaStrike (v ^ 2 * T) (PhiInv Δ))) 0 v T ≠ 0 := by
  have hw : 0 < v ^ 2 * T := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [bsd1_exp_eq_dpl hF hv, dpl_fxDeltaStrike hw]
  · rw [bsd1_exp_eq_dpl hF hv, dpl_fxDeltaStrike hw, bsd1_exp_eq_dpl hF hv,
      dpl_fxDeltaStrike hw, PhiInv_one_sub hΔ]
    ring
  · rw [bsd1_exp_eq_dpl hF hv, dpl_fxDeltaStrike hw]
    intro h0
    apply hΔ2
    rw [← Phi_PhiInv hΔ, h0, Phi_zero]

/-- **The Greek matrix kills no nonzero weight vector** at unit spot with symmetric wings
off the ATM: the back-substitution on eq. (17)'s homogeneous system uses `d₁(K_ATM) = 0`
(the ATM leg carries no volga), `d₁(K_p) = −d₁(K_c)` (the wing symmetry, which also zeroes
the risk reversal's vega) and the unit-spot coincidence `V − V₀ = (φ(d_c) − φ(0)) · √T`.
At general spot the determinant carries an `S`-dependent factor and the matrix need not be
invertible. -/
theorem vvGreekMatrix_mulVec_eq_zero_iff_eq_zero
    {S v T K_atm K_c K_p : ℝ} (hS : S = 1) (hv : 0 < v) (hT : 0 < T)
    (hatm : bsd1 S K_atm 0 v T = 0) (hsum : bsd1 S K_p 0 v T = -(bsd1 S K_c 0 v T))
    (hne : bsd1 S K_c 0 v T ≠ 0) (w : Fin 3 → ℝ) :
    (vvGreekMatrix S v T K_atm K_c K_p).mulVec w = 0 ↔ w = 0 := by
  have hd1 : 0 < gaussianPDFReal 0 1 (bsd1 S K_c 0 v T) :=
    gaussianPDFReal_pos 0 1 (bsd1 S K_c 0 v T) one_ne_zero
  have hd0 : 0 < gaussianPDFReal 0 1 0 := gaussianPDFReal_pos 0 1 0 one_ne_zero
  have hrt : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  subst hS
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, vvGreekMatrix,
      bsVega, bsVolga, hatm, hsum, gaussianPDFReal_zero_one_neg] at h0 h1 h2
    have hb2a : bsd2 1 K_atm 0 v T = -(v * Real.sqrt T) := by rw [bsd2, hatm]; ring
    have hb2c : bsd2 1 K_c 0 v T = bsd1 1 K_c 0 v T - v * Real.sqrt T := rfl
    have hb2p : bsd2 1 K_p 0 v T = -(bsd1 1 K_c 0 v T) - v * Real.sqrt T := by
      rw [bsd2, hsum]
    simp only [hb2a, hb2c, hb2p] at h1 h2
    -- clear the volatility denominators: multiply each row equation by `v`
    have hv0 : v ≠ 0 := hv.ne'
    have h0v := congrArg (fun t => t * v) h0
    have h1v := congrArg (fun t => t * v) h1
    have h2v := congrArg (fun t => t * v) h2
    field_simp at h0v
    field_simp at h1v
    field_simp at h2v
    have hkey : -4 * gaussianPDFReal 0 1 (bsd1 1 K_c 0 v T)
        * bsd1 1 K_c 0 v T * w 1 = 0 := by
      linear_combination h1v - 2 * v * h0v
    have hw1 : w 1 = 0 := by
      rcases mul_eq_zero.mp hkey with h | h
      · exfalso
        have hgd : 0 < gaussianPDFReal 0 1 (bsd1 1 K_c 0 v T) :=
          gaussianPDFReal_pos 0 1 (bsd1 1 K_c 0 v T) one_ne_zero
        rcases mul_eq_zero.mp h with h4 | hd0
        · exact absurd h4 (by linarith [hgd])
        · exact hne hd0
      · exact h
    have h2c : gaussianPDFReal 0 1 (bsd1 1 K_c 0 v T) * Real.sqrt T * bsd1 1 K_c 0 v T
        * (-4 * (v * Real.sqrt T) * w 1 + 2 * bsd1 1 K_c 0 v T * w 2) = 0 := by
      linear_combination h2v
    rw [hw1, mul_zero, zero_add] at h2c
    have hw2 : w 2 = 0 := by
      rcases mul_eq_zero.mp h2c with h | h
      · exfalso
        have hgd : 0 < gaussianPDFReal 0 1 (bsd1 1 K_c 0 v T) :=
          gaussianPDFReal_pos 0 1 (bsd1 1 K_c 0 v T) one_ne_zero
        exact absurd h
          (mul_ne_zero (mul_ne_zero hgd.ne' (Real.sqrt_pos.mpr hT).ne') hne)
      rcases mul_eq_zero.mp h with h2' | hw
      · exfalso
        exact absurd h2' (mul_ne_zero two_ne_zero hne)
      · exact hw
    simp only [hw2, mul_zero] at h0v
    have hw0 : w 0 = 0 := by
      rcases mul_eq_zero.mp h0v with h | h
      · exact absurd h (Real.sqrt_pos.mpr hT).ne'
      have h' : gaussianPDFReal 0 1 0 * w 0 = 0 := by linarith
      rcases mul_eq_zero.mp h' with hg | hw
      · exfalso
        have hgd0 : 0 < gaussianPDFReal 0 1 0 := gaussianPDFReal_pos 0 1 0 one_ne_zero
        linarith
      · exact hw
    funext i
    fin_cases i
    · exact hw0
    · exact hw1
    · exact hw2
  · intro h
    rw [h]
    simp

/-- **The weights of eq. (17) exist and are unique**: at unit spot with symmetric wings off
the ATM, every target Greek vector `x` is matched by exactly one weight vector `w` with
`(vvGreekMatrix ...).mulVec w = x` - the weight vector is the inverse-times-`x`, and the
overhedge identity prices the instrument at the smile cost of that replication. -/
theorem existsUnique_vvWeights
    {S v T K_atm K_c K_p : ℝ} (hS : S = 1) (hv : 0 < v) (hT : 0 < T)
    (hatm : bsd1 S K_atm 0 v T = 0) (hsum : bsd1 S K_p 0 v T = -(bsd1 S K_c 0 v T))
    (hne : bsd1 S K_c 0 v T ≠ 0) (x : Fin 3 → ℝ) :
    ∃! w : Fin 3 → ℝ, (vvGreekMatrix S v T K_atm K_c K_p).mulVec w = x := by
  subst hS
  have hU : IsUnit (vvGreekMatrix 1 v T K_atm K_c K_p) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    by_contra hdet
    obtain ⟨u, hu0, hum⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hdet
    exact absurd
      ((vvGreekMatrix_mulVec_eq_zero_iff_eq_zero rfl hv hT hatm hsum hne u).mp hum) hu0
  have hdet : IsUnit (vvGreekMatrix 1 v T K_atm K_c K_p).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hU
  refine ⟨(vvGreekMatrix 1 v T K_atm K_c K_p)⁻¹.mulVec x, ?_, fun w' h' ↦ ?_⟩
  · dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  · apply Matrix.mulVec_injective_iff_isUnit.mpr hU
    rw [h', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-! ## The broker strangle and the vega-weighted blend -/

/-- The vega-weighted strangle vol (Bossens-Rayee-Skantzos-Deelstra eq. (13), the
first-order approximation of eq. (11)): the wing vols averaged with weights the vegas at
the ATM volatility. -/
noncomputable def vvVegaWeightedBlend (K_c K_p S T v_0 v_c v_p : ℝ) : ℝ :=
  (v_c * bsVega K_c 0 S T v_0 + v_p * bsVega K_p 0 S T v_0)
    / (bsVega K_c 0 S T v_0 + bsVega K_p 0 S T v_0)

/-- On the symmetric flat slice the two wing vegas coincide (the Gaussian density is even
in the wing argument), so the vega weighting collapses to the arithmetic mean of the wing
vols. -/
theorem vvVegaWeightedBlend_eq_half_sum (K_c K_p S T v_0 v_c v_p : ℝ)
    (hS : 0 < S) (hT : 0 < T)
    (hsum : bsd1 S K_p 0 v_0 T = -(bsd1 S K_c 0 v_0 T)) :
    vvVegaWeightedBlend K_c K_p S T v_0 v_c v_p = (v_c + v_p) / 2 := by
  unfold vvVegaWeightedBlend
  have hve : bsVega K_c 0 S T v_0 = bsVega K_p 0 S T v_0 := by
    unfold bsVega
    rw [hsum, gaussianPDFReal_zero_one_neg]
  have hV : 0 < bsVega K_c 0 S T v_0 := by
    unfold bsVega
    exact mul_pos (mul_pos hS (gaussianPDFReal_pos 0 1 _ one_ne_zero))
      (Real.sqrt_pos.mpr hT)
  rw [hve]
  have hV0 : bsVega K_p 0 S T v_0 ≠ 0 := by
    rw [← hve]
    exact hV.ne'
  field_simp
  ring

/-- The split of `d₁` at zero rate: the log-moneyness term plus the deterministic tilt. -/
private lemma bsd1_split {S K T : ℝ} (hT : 0 < T) (σ : ℝ) (hσ : σ ≠ 0) :
    bsd1 S K 0 σ T = Real.log (S / K) / (σ * Real.sqrt T) + σ * Real.sqrt T / 2 := by
  rw [bsd1]
  field_simp [hT.ne']
  rw [sq_sqrt hT.le]
  ring

/-- `d₁` of an out-of-the-money call (`K > S`) tends to `−∞` as the volatility tends to
`0⁺`. -/
private lemma tendsto_bsd1_nhdsGT_atBot {S K T : ℝ} (hS : 0 < S) (hK : S < K) (hT : 0 < T) :
    Tendsto (fun σ ↦ bsd1 S K 0 σ T) (𝓝[>] 0) atBot := by
  have hlog : Real.log (S / K) < 0 :=
    (Real.log_neg_iff (div_pos hS (hS.trans hK))).mpr ((div_lt_one (hS.trans hK)).mpr hK)
  have hr : Real.log (S / K) / Real.sqrt T < 0 := by
    rw [div_neg_iff]
    exact Or.inr ⟨hlog, Real.sqrt_pos.mpr hT⟩
  have key : Tendsto (fun σ ↦ Real.log (S / K) / Real.sqrt T * σ⁻¹
      + σ * Real.sqrt T / 2) (𝓝[>] 0) atBot := by
    have hmain : Tendsto (fun σ : ℝ ↦ Real.log (S / K) / Real.sqrt T * σ⁻¹)
        (𝓝[>] 0) atBot := by
      have hat : Tendsto (fun σ : ℝ ↦ -(Real.log (S / K) / Real.sqrt T) * σ⁻¹)
          (𝓝[>] 0) atTop :=
        Filter.Tendsto.const_mul_atTop (neg_pos.mpr hr) tendsto_inv_nhdsGT_zero
      exact (tendsto_neg_atBot_iff.mpr hat).congr'
        (Filter.Eventually.of_forall fun σ => by ring)
    have hzero : Tendsto (fun σ : ℝ ↦ σ * Real.sqrt T / 2) (𝓝[>] 0) (𝓝 0) := by
      have hid : Tendsto (fun σ : ℝ ↦ (σ:ℝ)) (𝓝[>] 0) (𝓝 0) :=
        Filter.Tendsto.mono_left tendsto_id nhdsWithin_le_nhds
      simpa [mul_div_assoc] using hid.mul (tendsto_const_nhds (x := Real.sqrt T / 2))
    exact Filter.Tendsto.atBot_add hmain hzero
  refine key.congr' ?_
  filter_upwards [(self_mem_nhdsWithin (s := Set.Ioi (0:ℝ)))] with σ hσ
  rw [bsd1_split hT σ (Set.mem_Ioi.mp hσ).ne']
  ring

/-! ### The broker strangle fixed point (BRSD eq. (11))

The one-vol broker strangle of a risk reversal and a butterfly is the common volatility
`σ` at which the two legs, repriced together, reproduce the market's combined wing value.
The fixed point exists and is unique whenever the two wing strikes straddle the spot,
because the strangle value is a strictly increasing function of `σ` that runs from `0`
to `S + K_p`. -/

/-- The deterministic tilt `σ√T/2` tends to `0` at `0⁺`. -/
private lemma tendsto_tilt_nhdsGT_zero {T : ℝ} :
    Tendsto (fun σ : ℝ ↦ σ * Real.sqrt T / 2) (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (fun σ : ℝ ↦ (σ:ℝ)) (𝓝[>] 0) (𝓝 0) :=
    Filter.Tendsto.mono_left tendsto_id nhdsWithin_le_nhds
  simpa [mul_div_assoc] using hid.mul (tendsto_const_nhds (x := Real.sqrt T / 2))

/-- The deterministic tilt `σ√T/2` tends to `+∞` along `σ → ∞`. -/
private lemma tendsto_tilt_atTop {T : ℝ} (hT : 0 < T) :
    Tendsto (fun σ : ℝ ↦ σ * Real.sqrt T / 2) atTop atTop :=
  (Filter.Tendsto.const_mul_atTop (div_pos (Real.sqrt_pos.mpr hT) two_pos)
    tendsto_id).congr' (Filter.Eventually.of_forall fun σ => by simp only [id_eq]; ring)

/-- The log-moneyness ratio `log(S/K)/(σ√T)` tends to `0` along `σ → ∞`. -/
private lemma tendsto_logmoneyness_atTop {S K T : ℝ} (hT : 0 < T) :
    Tendsto (fun σ : ℝ ↦ Real.log (S / K) / (σ * Real.sqrt T)) atTop (𝓝 0) := by
  have hsig : Tendsto (fun σ : ℝ ↦ σ * Real.sqrt T) atTop atTop :=
    (Filter.Tendsto.const_mul_atTop (Real.sqrt_pos.mpr hT) tendsto_id).congr'
      (Filter.Eventually.of_forall fun σ => by simp only [id_eq]; ring)
  have hinv : Tendsto (fun σ : ℝ ↦ (σ * Real.sqrt T)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_nhdsGT_zero).mono_right nhdsWithin_le_nhds |>.comp hsig
  have hzero : Tendsto (fun σ : ℝ ↦ Real.log (S / K) * (σ * Real.sqrt T)⁻¹) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_const_nhds (x := Real.log (S / K))).mul hinv
  exact hzero.congr' (Filter.Eventually.of_forall fun σ => by ring)

/-- `d₁` tends to `+∞` along `σ → ∞`, at any positive spot and strike: the tilt
dominates the vanishing log-moneyness term. -/
private lemma tendsto_bsd1_atTop {S K T : ℝ} (hT : 0 < T) :
    Tendsto (fun σ ↦ bsd1 S K 0 σ T) atTop atTop := by
  have hzz : Tendsto (fun σ : ℝ ↦ Real.log (S / K) / (σ * Real.sqrt T)
      + σ * Real.sqrt T / 2) atTop atTop :=
    Filter.Tendsto.add_atTop (tendsto_logmoneyness_atTop hT) (tendsto_tilt_atTop hT)
  refine hzz.congr' ?_
  filter_upwards [(Filter.eventually_gt_atTop (0:ℝ))] with σ hσ
  rw [bsd1_split hT σ (by linarith)]

/-- `d₂` tends to `−∞` along `σ → ∞`, at any positive spot and strike: it carries the
full tilt `−σ√T`, not the half tilt. -/
private lemma tendsto_bsd2_atBot {S K T : ℝ} (hT : 0 < T) :
    Tendsto (fun σ ↦ bsd2 S K 0 σ T) atTop atBot := by
  have hfun : Tendsto (fun σ : ℝ ↦ -(σ * Real.sqrt T / 2)) atTop atBot :=
    tendsto_neg_atBot_iff.mpr (tendsto_tilt_atTop hT)
  have hzz : Tendsto (fun σ : ℝ ↦ Real.log (S / K) / (σ * Real.sqrt T)
      - σ * Real.sqrt T / 2) atTop atBot :=
    Filter.Tendsto.add_atBot (tendsto_logmoneyness_atTop hT) hfun
  refine hzz.congr' ?_
  filter_upwards [(Filter.eventually_gt_atTop (0:ℝ))] with σ hσ
  rw [bsd2, bsd1_split hT σ (by linarith)]
  ring

/-- The log-moneyness ratio of an out-of-the-money call (`S < K`) tends to `−∞` at
`0⁺`. -/
private lemma tendsto_logmoneyness_nhdsGT_atBot_of_lt {S K T : ℝ} (hS : 0 < S) (hK : S < K)
    (hT : 0 < T) :
    Tendsto (fun σ : ℝ ↦ Real.log (S / K) / Real.sqrt T * σ⁻¹) (𝓝[>] 0) atBot := by
  have hlog : Real.log (S / K) < 0 :=
    (Real.log_neg_iff (div_pos hS (hS.trans hK))).mpr ((div_lt_one (hS.trans hK)).mpr hK)
  have hat : Tendsto (fun σ : ℝ ↦ -(Real.log (S / K) / Real.sqrt T) * σ⁻¹)
      (𝓝[>] 0) atTop :=
    Filter.Tendsto.const_mul_atTop (neg_pos.mpr
      (div_neg_iff.mpr (Or.inr ⟨hlog, Real.sqrt_pos.mpr hT⟩))) tendsto_inv_nhdsGT_zero
  exact (tendsto_neg_atBot_iff.mpr hat).congr'
    (Filter.Eventually.of_forall fun σ => by ring)

/-- `d₂` of an out-of-the-money call (`K > S`) tends to `−∞` at `0⁺`. -/
private lemma tendsto_bsd2_nhdsGT_atBot_of_lt {S K T : ℝ} (hS : 0 < S) (hK : S < K)
    (hT : 0 < T) : Tendsto (fun σ ↦ bsd2 S K 0 σ T) (𝓝[>] 0) atBot := by
  have hzeroNeg : Tendsto (fun σ : ℝ ↦ -(σ * Real.sqrt T / 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa [neg_zero] using (tendsto_tilt_nhdsGT_zero).neg
  have hzz : Tendsto (fun σ : ℝ ↦ Real.log (S / K) / Real.sqrt T * σ⁻¹
      - σ * Real.sqrt T / 2) (𝓝[>] 0) atBot :=
    Filter.Tendsto.atBot_add (tendsto_logmoneyness_nhdsGT_atBot_of_lt hS hK hT) hzeroNeg
  refine hzz.congr' ?_
  filter_upwards [(self_mem_nhdsWithin (s := Set.Ioi (0:ℝ)))] with σ hσ
  rw [bsd2, bsd1_split hT σ (Set.mem_Ioi.mp hσ).ne']
  ring

/-- The log-moneyness ratio of an out-of-the-money put (`K < S`) tends to `+∞` at
`0⁺`. -/
private lemma tendsto_logmoneyness_nhdsGT_atTop_of_lt {S K T : ℝ} (hS : 0 < S)
    (hK : 0 < K) (hK2 : K < S) (hT : 0 < T) :
    Tendsto (fun σ : ℝ ↦ Real.log (S / K) / Real.sqrt T * σ⁻¹) (𝓝[>] 0) atTop := by
  have hlog : 0 < Real.log (S / K) :=
    (Real.log_pos_iff (le_of_lt (div_pos hS hK))).mpr ((one_lt_div hK).mpr hK2)
  exact Filter.Tendsto.const_mul_atTop (div_pos hlog (Real.sqrt_pos.mpr hT))
    tendsto_inv_nhdsGT_zero

/-- `d₁` of an out-of-the-money put (`K < S`) tends to `+∞` at `0⁺`. -/
private lemma tendsto_bsd1_nhdsGT_atTop_of_lt {S K T : ℝ} (hS : 0 < S) (hK : 0 < K)
    (hK2 : K < S) (hT : 0 < T) : Tendsto (fun σ ↦ bsd1 S K 0 σ T) (𝓝[>] 0) atTop := by
  have hzz : Tendsto (fun σ : ℝ ↦ Real.log (S / K) / Real.sqrt T * σ⁻¹
      + σ * Real.sqrt T / 2) (𝓝[>] 0) atTop := Filter.Tendsto.atTop_add
      (tendsto_logmoneyness_nhdsGT_atTop_of_lt hS hK hK2 hT) (tendsto_tilt_nhdsGT_zero)
  refine hzz.congr' ?_
  filter_upwards [(self_mem_nhdsWithin (s := Set.Ioi (0:ℝ)))] with σ hσ
  rw [bsd1_split hT σ (Set.mem_Ioi.mp hσ).ne']
  ring

/-- `d₂` of an out-of-the-money put (`K < S`) tends to `+∞` at `0⁺`. -/
private lemma tendsto_bsd2_nhdsGT_atTop_of_lt {S K T : ℝ} (hS : 0 < S) (hK : 0 < K)
    (hK2 : K < S) (hT : 0 < T) : Tendsto (fun σ ↦ bsd2 S K 0 σ T) (𝓝[>] 0) atTop := by
  have hzeroNeg : Tendsto (fun σ : ℝ ↦ -(σ * Real.sqrt T / 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa [neg_zero] using (tendsto_tilt_nhdsGT_zero).neg
  have hzz : Tendsto (fun σ : ℝ ↦ Real.log (S / K) / Real.sqrt T * σ⁻¹
      - σ * Real.sqrt T / 2) (𝓝[>] 0) atTop := Filter.Tendsto.atTop_add
      (tendsto_logmoneyness_nhdsGT_atTop_of_lt hS hK hK2 hT) hzeroNeg
  refine hzz.congr' ?_
  filter_upwards [(self_mem_nhdsWithin (s := Set.Ioi (0:ℝ)))] with σ hσ
  rw [bsd2, bsd1_split hT σ (Set.mem_Ioi.mp hσ).ne']
  ring

/-- An out-of-the-money call (`K > S`) is worth nothing in the zero-volatility
limit. -/
private lemma tendsto_bsCallPrice_nhdsGT_zero_of_lt {S K T : ℝ} (hS : 0 < S) (hK : S < K)
    (hT : 0 < T) : Tendsto (fun σ ↦ bsCallPrice K 0 σ S T) (𝓝[>] 0) (𝓝 0) := by
  have hf : Tendsto (fun σ ↦ S * Phi (bsd1 S K 0 σ T)
      - K * Real.exp (-(0 * T)) * Phi (bsd2 S K 0 σ T)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun σ ↦ S * Phi (bsd1 S K 0 σ T)) (𝓝[>] 0) (𝓝 0) := by
      simpa [mul_zero] using (tendsto_const_nhds (x := S)).mul
        (tendsto_Phi_atBot.comp (tendsto_bsd1_nhdsGT_atBot hS hK hT))
    have h2 : Tendsto (fun σ ↦ K * Real.exp (-(0 * T)) * Phi (bsd2 S K 0 σ T))
        (𝓝[>] 0) (𝓝 0) := by
      simpa [mul_zero] using (tendsto_const_nhds
        (x := K * Real.exp (-(0 * T)))).mul
        (tendsto_Phi_atBot.comp (tendsto_bsd2_nhdsGT_atBot_of_lt hS hK hT))
    simpa [sub_zero] using Filter.Tendsto.sub h1 h2
  refine hf.congr' ?_
  filter_upwards [(self_mem_nhdsWithin (s := Set.Ioi (0:ℝ)))] with σ hσ
  exact rfl.trans (bsCallPrice_eq_formula hS (hS.trans hK) (Set.mem_Ioi.mp hσ) hT).symm

/-- A call at any positive strike tends to the spot along `σ → ∞`. -/
private lemma tendsto_bsCallPrice_atTop {S K T : ℝ} (hS : 0 < S) (hK : 0 < K) (hT : 0 < T) :
    Tendsto (fun σ ↦ bsCallPrice K 0 σ S T) atTop (𝓝 S) := by
  have hf : Tendsto (fun σ ↦ S * Phi (bsd1 S K 0 σ T)
      - K * Real.exp (-(0 * T)) * Phi (bsd2 S K 0 σ T)) atTop (𝓝 S) := by
    have h1 : Tendsto (fun σ ↦ S * Phi (bsd1 S K 0 σ T)) atTop (𝓝 (S * 1)) :=
      (tendsto_const_nhds (x := S)).mul
        (tendsto_Phi_atTop.comp (tendsto_bsd1_atTop hT))
    have h2 : Tendsto (fun σ ↦ K * Real.exp (-(0 * T)) * Phi (bsd2 S K 0 σ T)) atTop (𝓝 0) := by
      simpa [mul_zero] using (tendsto_const_nhds
        (x := K * Real.exp (-(0 * T)))).mul
        (tendsto_Phi_atBot.comp (tendsto_bsd2_atBot hT))
    simpa [mul_one, sub_zero] using Filter.Tendsto.sub h1 h2
  refine hf.congr' ?_
  filter_upwards [(Filter.eventually_gt_atTop (0:ℝ))] with σ hσ
  exact rfl.trans (bsCallPrice_eq_formula hS hK hσ hT).symm

/-- An out-of-the-money put (`K < S`) is worth nothing in the zero-volatility
limit. -/
private lemma tendsto_bsPutPrice_nhdsGT_zero_of_lt {S K T : ℝ} (hS : 0 < S) (hK : 0 < K)
    (hK2 : K < S) (hT : 0 < T) : Tendsto (fun σ ↦ bsPutPrice K 0 σ S T) (𝓝[>] 0) (𝓝 0) := by
  have hf : Tendsto (fun σ ↦ K * Real.exp (-(0 * T)) * Phi (-bsd2 S K 0 σ T)
      - S * Phi (-bsd1 S K 0 σ T)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun σ ↦ K * Real.exp (-(0 * T)) * Phi (-bsd2 S K 0 σ T))
        (𝓝[>] 0) (𝓝 0) := by
      simpa [mul_zero] using (tendsto_const_nhds
        (x := K * Real.exp (-(0 * T)))).mul
        (tendsto_Phi_atBot.comp (tendsto_neg_atBot_iff.mpr
          (tendsto_bsd2_nhdsGT_atTop_of_lt hS hK hK2 hT)))
    have h2 : Tendsto (fun σ ↦ S * Phi (-bsd1 S K 0 σ T)) (𝓝[>] 0) (𝓝 0) := by
      simpa [mul_zero] using (tendsto_const_nhds (x := S)).mul
        (tendsto_Phi_atBot.comp (tendsto_neg_atBot_iff.mpr
          (tendsto_bsd1_nhdsGT_atTop_of_lt hS hK hK2 hT)))
    simpa [sub_zero] using Filter.Tendsto.sub h1 h2
  refine hf.congr' ?_
  filter_upwards [(self_mem_nhdsWithin (s := Set.Ioi (0:ℝ)))] with σ hσ
  exact rfl.trans (bsPutPrice_eq_formula hS hK (Set.mem_Ioi.mp hσ) hT).symm

/-- A put at any positive strike tends to the (undiscounted) strike along
`σ → ∞`. -/
private lemma tendsto_bsPutPrice_atTop {S K T : ℝ} (hS : 0 < S) (hK : 0 < K) (hT : 0 < T) :
    Tendsto (fun σ ↦ bsPutPrice K 0 σ S T) atTop (𝓝 K) := by
  have hf : Tendsto (fun σ ↦ K * Real.exp (-(0 * T)) * Phi (-bsd2 S K 0 σ T)
      - S * Phi (-bsd1 S K 0 σ T)) atTop (𝓝 K) := by
    have h1 : Tendsto (fun σ ↦ K * Real.exp (-(0 * T)) * Phi (-bsd2 S K 0 σ T))
        atTop (𝓝 (K * Real.exp (-(0 * T)) * 1)) :=
      (tendsto_const_nhds (x := K * Real.exp (-(0 * T)))).mul
        (tendsto_Phi_atTop.comp (tendsto_neg_atTop_iff.mpr (tendsto_bsd2_atBot hT)))
    have h2 : Tendsto (fun σ ↦ S * Phi (-bsd1 S K 0 σ T)) atTop (𝓝 0) := by
      simpa [mul_zero] using (tendsto_const_nhds (x := S)).mul
        (tendsto_Phi_atBot.comp (tendsto_neg_atBot_iff.mpr (tendsto_bsd1_atTop hT)))
    simpa [mul_one, sub_zero, Real.exp_zero, zero_mul, neg_zero] using
      Filter.Tendsto.sub h1 h2
  refine hf.congr' ?_
  filter_upwards [(Filter.eventually_gt_atTop (0:ℝ))] with σ hσ
  exact rfl.trans (bsPutPrice_eq_formula hS hK hσ hT).symm

/-- **Broker-strangle fixed point.** For a call strike above the spot and a put
strike below it, there is exactly one common volatility `σ > 0` at which the two
Black–Scholes legs repriced together equal their market values: the one-vol broker
strangle of BRSD eq. (11). -/
theorem existsUnique_brokerStrangleVol {S K_c K_p T v_c v_p : ℝ}
    (hS : 0 < S) (hKc : S < K_c) (hKp : 0 < K_p) (hKp2 : K_p < S) (hT : 0 < T)
    (hvc : 0 < v_c) :
    ∃! σ, 0 < σ ∧
      bsCallPrice K_c 0 σ S T + bsPutPrice K_p 0 σ S T =
        bsCallPrice K_c 0 v_c S T + bsPutPrice K_p 0 v_p S T := by
  -- the strangle value is a strictly increasing function of the common volatility
  have hmono : StrictMonoOn (fun σ : ℝ ↦ bsCallPrice K_c 0 σ S T
      + bsPutPrice K_p 0 σ S T) (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi (0:ℝ)) ?_ ?_
    · intro σ hσ
      have hσ' : 0 < σ := Set.mem_Ioi.mp hσ
      exact ((hasDerivAt_bsCallPrice_sigma (hK := hS.trans hKc) hS hσ' hT).add
        (hasDerivAt_bsPutPrice_sigma (hK := hKp) hS hσ' hT)).continuousAt.continuousWithinAt
    · intro σ hσ
      rw [interior_Ioi] at hσ
      have hσ' : 0 < σ := Set.mem_Ioi.mp hσ
      have hd : deriv (fun σ : ℝ ↦ bsCallPrice K_c 0 σ S T
          + bsPutPrice K_p 0 σ S T) σ
          = bsVega K_c 0 S T σ
            + S * gaussianPDFReal 0 1 (bsd1 S K_p 0 σ T) * Real.sqrt T :=
        ((hasDerivAt_bsCallPrice_sigma (hK := hS.trans hKc) hS hσ' hT).add
          (hasDerivAt_bsPutPrice_sigma (hK := hKp) hS hσ' hT)).deriv
      rw [hd, bsVega]
      exact add_pos (mul_pos (mul_pos hS (gaussianPDFReal_pos 0 1 _ one_ne_zero))
        (Real.sqrt_pos.mpr hT))
        (mul_pos (mul_pos hS (gaussianPDFReal_pos 0 1 _ one_ne_zero))
          (Real.sqrt_pos.mpr hT))
  -- the call leg alone is strictly increasing, so it is strictly positive and below S
  have hCmono : StrictMonoOn (fun σ : ℝ ↦ bsCallPrice K_c 0 σ S T) (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi (0:ℝ)) ?_ ?_
    · intro σ hσ
      exact ((hasDerivAt_bsCallPrice_sigma (hK := hS.trans hKc) hS (Set.mem_Ioi.mp hσ)
        hT).continuousAt).continuousWithinAt
    · intro σ hσ
      rw [interior_Ioi] at hσ
      rw [(hasDerivAt_bsCallPrice_sigma (hK := hS.trans hKc) hS (Set.mem_Ioi.mp hσ)
        hT).deriv, bsVega]
      exact mul_pos (mul_pos hS (gaussianPDFReal_pos 0 1 _ one_ne_zero))
        (Real.sqrt_pos.mpr hT)
  have hCpos : ∀ w : ℝ, 0 ≤ bsCallPrice K_c 0 w S T := by
    intro w
    rw [bsCallPrice, Contracts.europeanCall, Contracts.Contract.value_pay]
    simp only [Contracts.europeanCallPayoff, Contracts.Payoff.eval, Contracts.scenarioAt,
      Contracts.BlackScholes.assets]
    exact integral_nonneg fun z ↦ mul_nonneg (Real.exp_pos _).le (le_max_right _ _)
  have hCv : 0 < bsCallPrice K_c 0 v_c S T :=
    lt_of_le_of_lt (hCpos (v_c / 2)) (hCmono (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr hvc)
      (show v_c / 2 < v_c by linarith))
  have hCvS : bsCallPrice K_c 0 v_c S T < S := by
    rcases lt_or_eq_of_le (bsCallPrice_le_spot K_c 0 v_c S T (le_of_lt hS)
      (le_of_lt (hS.trans hKc))) with h | h
    · exact h
    · have h2 := hCmono (Set.mem_Ioi.mpr hvc) (Set.mem_Ioi.mpr (by linarith))
        (show v_c < v_c + 1 by linarith)
      dsimp only at h2
      rw [h] at h2
      exact absurd h2 (not_lt.mpr (bsCallPrice_le_spot K_c 0 (v_c + 1) S T (le_of_lt hS)
        (le_of_lt (hS.trans hKc))))
  -- the put leg is nonnegative and bounded by its strike, through parity
  have hPv : 0 ≤ bsPutPrice K_p 0 v_p S T := by
    have h1 := bsCallPrice_sub_bsPutPrice K_p 0 v_p S T
    have h2 := bsCallPrice_ge_forward_lower_bound K_p 0 v_p S T
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at h1 h2
    linarith
  have hPvK : bsPutPrice K_p 0 v_p S T ≤ K_p := by
    have h1 := bsCallPrice_sub_bsPutPrice K_p 0 v_p S T
    have h2 := bsCallPrice_le_spot K_p 0 v_p S T (le_of_lt hS) (le_of_lt hKp)
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at h1
    linarith
  set y : ℝ := bsCallPrice K_c 0 v_c S T + bsPutPrice K_p 0 v_p S T with hy_def
  have hy0 : 0 < y := by linarith
  have hySk : y < S + K_p := by linarith
  -- small point: the strangle value dips below the target near zero volatility
  have hemem : ∀ᶠ σ in 𝓝[Set.Ioi (0:ℝ)] (0:ℝ), σ ∈ Set.Ioi (0:ℝ) :=
    nhdsWithin_le_iff.mp le_rfl
  obtain ⟨a, ha0, haf⟩ : ∃ a, 0 < a ∧ (fun σ : ℝ ↦ bsCallPrice K_c 0 σ S T
      + bsPutPrice K_p 0 σ S T) a < y := by
    have hlim0 : Tendsto (fun σ : ℝ ↦ bsCallPrice K_c 0 σ S T + bsPutPrice K_p 0 σ S T)
        (𝓝[>] 0) (𝓝 0) := by
      simpa [add_zero] using Filter.Tendsto.add
        (tendsto_bsCallPrice_nhdsGT_zero_of_lt hS hKc hT)
        (tendsto_bsPutPrice_nhdsGT_zero_of_lt hS hKp hKp2 hT)
    obtain ⟨a, ha⟩ := ((hlim0.eventually ((isOpen_Iio).mem_nhds (Set.mem_Iio.mpr hy0))).and
      hemem).exists
    exact ⟨a, Set.mem_Ioi.mp ha.2, ha.1⟩
  -- big point: it exceeds the target at large volatility
  obtain ⟨b, hb0, hba, hbf⟩ : ∃ b, 0 < b ∧ a < b ∧ y < (fun σ : ℝ ↦
      bsCallPrice K_c 0 σ S T + bsPutPrice K_p 0 σ S T) b := by
    have hlim : Tendsto (fun σ : ℝ ↦ bsCallPrice K_c 0 σ S T + bsPutPrice K_p 0 σ S T)
        Filter.atTop (𝓝 (S + K_p)) :=
      Filter.Tendsto.add (tendsto_bsCallPrice_atTop hS (hS.trans hKc) hT)
        (tendsto_bsPutPrice_atTop hS hKp hT)
    obtain ⟨b, hby, hbge⟩ :=
      ((hlim.eventually ((isOpen_Ioi).mem_nhds (Set.mem_Ioi.mpr hySk))).and
        (Filter.eventually_gt_atTop (max 0 a))).exists
    exact ⟨b, lt_of_le_of_lt (le_max_left 0 a) hbge, lt_of_le_of_lt (le_max_right 0 a) hbge,
      hby⟩
  -- intermediate value on [a, b]
  have hcont : ContinuousOn (fun σ : ℝ ↦ bsCallPrice K_c 0 σ S T
      + bsPutPrice K_p 0 σ S T) (Set.Icc a b) := by
    intro σ hσ
    have hσ' : 0 < σ := lt_of_lt_of_le ha0 hσ.1
    exact ((hasDerivAt_bsCallPrice_sigma (hK := hS.trans hKc) hS hσ' hT).add
      (hasDerivAt_bsPutPrice_sigma (hK := hKp) hS hσ' hT)).continuousAt.continuousWithinAt
  have hIcc := intermediate_value_Icc (show a ≤ b from le_of_lt hba) hcont
  have hyIn : y ∈ Set.Icc ((fun σ : ℝ ↦ bsCallPrice K_c 0 σ S T
      + bsPutPrice K_p 0 σ S T) a)
      ((fun σ : ℝ ↦ bsCallPrice K_c 0 σ S T + bsPutPrice K_p 0 σ S T) b) :=
    ⟨le_of_lt haf, le_of_lt hbf⟩
  obtain ⟨σ₀, hσ₀, hσ₀eq⟩ := hIcc hyIn
  have hσ₀pos : 0 < σ₀ := lt_of_lt_of_le ha0 hσ₀.1
  refine ⟨σ₀, ⟨hσ₀pos, hσ₀eq⟩, ?_⟩
  intro w hw
  exact (hmono.injOn (Set.mem_Ioi.mpr hσ₀pos) (Set.mem_Ioi.mpr hw.1)
    (by dsimp only at hσ₀eq; rw [hw.2, hσ₀eq])).symm

end MathFin
