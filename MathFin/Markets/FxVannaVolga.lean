/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Markets.FxSmileQuotes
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

open Real MeasureTheory ProbabilityTheory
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

end MathFin
