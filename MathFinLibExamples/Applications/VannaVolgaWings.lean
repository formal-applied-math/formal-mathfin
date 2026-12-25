/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib

/-!
# The vanna-volga price of the two wing options of a quoted smile

A desk prices one-year FX options with the vanna-volga method. The market quotes an at-the-money
volatility of 16.85%, a risk reversal of −1.3% and a butterfly of 1.1% at 25 delta, so the smile
volatility is 17.3% at the 25-delta call strike and 18.6% at the 25-delta put strike. The method
sees the smile only through the prices of three hedges. Assign the two wing volatilities to the call
and the put whose delta at the at-the-money volatility is ±1/4, the hedge strikes of the paper's §4.
Does the method give back their prices, and what single volatility prices the two together?

* The vega, vanna and volga of the call are those of one half straddle, half a risk reversal and one
  butterfly. The method prices the call at exactly its 17.3% price (`price_call`), and the put at
  exactly its 18.6% price (`price_put`).
* Exactly one volatility prices the call and the put together, and it lies between 17.3% and 18.6%
  (`strangle_vol`). The vega-weighted rule gives 17.95% (`weighted_vol`).

## Limits

The quotes are those of USDCHF on 8 January 2009 in Table 1 of the paper, with its spot 1.0902 and
domestic rate 1.3%. This module uses `bsCallPrice` and `bsPutPrice`, which have no foreign rate, so
the foreign rate of the table, 2.03%, is set to zero. The library's two-rate (Garman–Kohlhagen)
price, `bsDivCallPrice` and `bsDivPutPrice` with `r = r_d` and `q = r_f`, is not covered here.

The two priced options are not the ones the quotes belong to. That the wing volatilities hold at the
strikes used here is an assumption. A quoted 25-delta volatility belongs to the strike whose delta
is ±1/4 at its own smile volatility, and for USDCHF the delta includes the premium and uses the
foreign rate 2.03%. The strikes here take delta at the at-the-money volatility, without the premium
and with foreign rate zero, so they are not those of the table.

## References

* [F. Bossens, G. Rayée, N. S. Skantzos and G. Deelstra, *Vanna-Volga methods applied to FX
  derivatives: from theory to market practice*][BossensRayeeSkantzosDeelstra2010], §3.3, §4.1 and
  Table 1

## Tags

vanna-volga, FX smile, 25-delta, risk reversal, butterfly, broker strangle, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.Examples.VannaVolgaWings

open Matrix Real VannaVolga

/-- The spot. -/
noncomputable def spot : ℝ := 1.0902

/-- The domestic rate. -/
noncomputable def rate : ℝ := 0.013

/-- The at-the-money volatility. -/
noncomputable def atmVol : ℝ := 0.1685

/-- The risk reversal quote. -/
noncomputable def rr : ℝ := -0.013

/-- The butterfly quote. -/
noncomputable def bf : ℝ := 0.011

/-- The smile, by delta, at the two quoted deltas: `σ_ATM + BF ± RR/2`. -/
noncomputable def smile (d : ℝ) : ℝ := atmVol + bf + (if 0 < d then rr else -rr) / 2

/-- The strike whose `d₁` at the at-the-money volatility is `z`. -/
noncomputable def strike (z : ℝ) : ℝ :=
  spot * exp (rate * 1) * exp (fxDeltaStrike (atmVol ^ 2 * 1) z)

/-- The smile has the quoted risk reversal and butterfly. -/
theorem smile_quotes :
    fxRiskReversal smile (1 / 4) = rr ∧ fxSmileButterfly smile (1 / 4) atmVol = bf := by
  constructor <;> norm_num [fxRiskReversal, fxSmileButterfly, smile, atmVol, rr, bf]

/-- The wing volatilities are 17.3% and 18.6%. -/
theorem smile_wings : smile (1 / 4) = 0.173 ∧ smile (-(1 / 4)) = 0.186 := by
  constructor <;> norm_num [smile, atmVol, rr, bf]

/-- The three strikes satisfy the conditions of the method. -/
theorem isDeltaStrikes : IsDeltaStrikes rate spot 1 atmVol (strike 0) (strike (PhiInv (1 / 4)))
    (strike (PhiInv (1 - 1 / 4))) :=
  isDeltaStrikes_flat rate (by norm_num [spot]) one_pos (by norm_num [atmVol])
    (by norm_num) (by norm_num)

/-- The vanna-volga price of an option with Black–Scholes price `bs` and Greeks `x`. -/
noncomputable def mark (bs : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  price rate spot 1 atmVol (strike 0) (strike (PhiInv (1 / 4))) (strike (PhiInv (1 - 1 / 4)))
    (smile (1 / 4)) (smile (-(1 / 4))) bs x

/-- **The method returns the market price of a combination of its hedges**: `bs` and `x` are the
combination `w` of the values and of the Greeks at the at-the-money volatility, and `v` is the
combination of the values at the quoted volatilities. -/
private lemma mark_combination {bs v : ℝ} {x : Fin 3 → ℝ} (w : Fin 3 → ℝ)
    (hbs : bs = w ⬝ᵥ strategies rate spot 1 (strike 0) (strike (PhiInv (1 / 4)))
      (strike (PhiInv (1 - 1 / 4))) atmVol atmVol atmVol)
    (hx : x = greekMatrix rate spot 1 atmVol (strike 0) (strike (PhiInv (1 / 4)))
      (strike (PhiInv (1 - 1 / 4))) *ᵥ w)
    (hv : v = w ⬝ᵥ strategies rate spot 1 (strike 0) (strike (PhiInv (1 / 4)))
      (strike (PhiInv (1 - 1 / 4))) atmVol (smile (1 / 4)) (smile (-(1 / 4)))) :
    mark bs x = v := by
  rw [mark, hbs, hx, hv]
  exact price_strategies (by norm_num [spot]) one_pos (by norm_num [atmVol]) isDeltaStrikes
    (smile (1 / 4)) (smile (-(1 / 4))) w

/-- **The call** at the strike of delta `1/4` at the at-the-money volatility gets its price at
`17.3%`. -/
theorem price_call :
    mark (bsCallPrice (strike (PhiInv (1 / 4))) rate atmVol spot 1)
      (bsVolGreeks (strike (PhiInv (1 / 4))) rate spot 1 atmVol) =
        bsCallPrice (strike (PhiInv (1 / 4))) rate 0.173 spot 1 := by
  rw [← smile_wings.1]
  refine mark_combination ![1, 1 / 2, 1] ?_ ?_ ?_
  · simp [strategies]; ring
  · ext i; simp [greekMatrix, mulVec, dotProduct, Fin.sum_univ_three]; ring
  · simp [strategies]; ring

/-- **The put** at the strike of delta `−1/4` at the at-the-money volatility gets its price at
`18.6%`. -/
theorem price_put :
    mark (bsPutPrice (strike (PhiInv (1 - 1 / 4))) rate atmVol spot 1)
      (bsVolGreeks (strike (PhiInv (1 - 1 / 4))) rate spot 1 atmVol) =
        bsPutPrice (strike (PhiInv (1 - 1 / 4))) rate 0.186 spot 1 := by
  rw [← smile_wings.2]
  refine mark_combination ![1, -1 / 2, 1] ?_ ?_ ?_
  · simp [strategies]; ring
  · ext i; simp [greekMatrix, mulVec, dotProduct, Fin.sum_univ_three]; ring
  · simp [strategies]; ring

/-- **One volatility for the two options together**: it exists, it is the only one, and it lies
between 17.3% and 18.6%. -/
theorem strangle_vol :
    ∃ σ ∈ Set.Icc (0.173 : ℝ) 0.186, ∀ u, 0 < u →
      (bsCallPrice (strike (PhiInv (1 / 4))) rate u spot 1 +
          bsPutPrice (strike (PhiInv (1 - 1 / 4))) rate u spot 1 =
        bsCallPrice (strike (PhiInv (1 / 4))) rate 0.173 spot 1 +
          bsPutPrice (strike (PhiInv (1 - 1 / 4))) rate 0.186 spot 1 ↔ u = σ) := by
  rw [← Set.uIcc_of_le (by norm_num)]
  exact exists_brokerStrangleVol rate (by norm_num [spot]) one_pos isDeltaStrikes.call_pos
    isDeltaStrikes.put_pos (by norm_num) (by norm_num)

/-- The vega-weighted rule gives 17.95%. -/
theorem weighted_vol :
    vegaWeightedVol rate spot 1 atmVol (strike (PhiInv (1 / 4))) (strike (PhiInv (1 - 1 / 4)))
      0.173 0.186 = 0.1795 := by
  rw [vegaWeightedVol_eq_half_sum (by norm_num [spot]) one_pos isDeltaStrikes.d1_put]
  norm_num

end MathFinLib.Examples.VannaVolgaWings
