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

end MathFin
