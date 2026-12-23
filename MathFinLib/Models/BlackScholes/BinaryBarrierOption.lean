/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, axknxla
-/
module

public import MathFinLib.Probability.Gaussian.StandardNormal
public import MathFinLib.Models.BlackScholes.Call
public import MathFinLib.Models.BlackScholes.BlackScholes
public import MathFinLib.Models.BlackScholes.BarrierReflection
public import MathFinLib.Models.BlackScholes.BarrierClaimPrice

/-!
# Binary (digital) barrier options: Rubinstein & Reiner's closed form

A digital (cash-or-nothing / asset-or-nothing) option that is additionally knocked in or
knocked out by a single barrier `H` (Rubinstein & Reiner, *Risk* 4(9) (1991); Haug, *The Complete
Guide to Option Pricing Formulas*, 2nd ed. (2007), ch. 4, "Binary Barrier Options"). Unlike the
two-asset barriers in `HeynenKatTwoAssetBarrier.lean`, the closed form needs no bivariate normal
CDF: with the barrier monitored over the whole life the correlation is `±1`.

The payoffs are the claims `Contracts.binaryBarrier`, and every entry of the table is proved to be
the price of its claim (`value_binaryBarrier`, `price_binaryBarrier_of_isPricingMeasure`), in the
range stated under Scope.

Transcribed from QuantLib's
`ql/pricingengines/barrier/analyticbinarybarrierengine.cpp`
(`AnalyticBinaryBarrierEngine_helper::payoffAtExpiry`, upstream commit `6efc1ed`, 2026-09-23).
QuantLib computes a *drift* `mu` once (`mu = log(dividendDiscount/discount)/variance − 1/2`,
which for constant cost-of-carry `b = r − q` is `(b − σ²/2)/σ²`, i.e. the same `hkMu`-style
drift divided by `σ²`) and shares one formula shape between the **cash-or-nothing** payoff
(`K` = the fixed cash amount) and the **asset-or-nothing** payoff (`mu` shifted by `+1`, `K` =
the forward price `S·e^{bT}`, QuantLib's `spot·dividendDiscount/discount`). We keep `mu` an
explicit parameter rather than hard-wiring either case, exactly mirroring QuantLib's shared
code path — the docstrings below name which
`mu`/`K` substitution each payoff kind uses, but the lemmas hold for the shared formula shape
regardless of which substitution is made.

With `stdDev = σ√T`, `η = 1` for `Down{In,Out}` / `η = −1` for `Up{In,Out}`, `φ = 1` for a call /
`φ = −1` for a put:

  `x₁ = φ(log(S/X)/stdDev + μ·stdDev)`,  `x₂ = φ(log(S/H)/stdDev + μ·stdDev)`,
  `y₁ = η(log(H²/(SX))/stdDev + μ·stdDev)`,  `y₂ = η(log(H/S)/stdDev + μ·stdDev)`,

and, with `(H/S)^{2μ}` written as `exp(2μ·log(H/S))` (algebraically identical for `S, H > 0`;
QuantLib's own overflow guard evaluates the product `(H/S)^{2μ}·Φ(y)` as a whole in logs,
`exp(2μ·log(H/S) + log Φ(y))`, rather than this factor alone),

  `B₁ = Φ(x₁)`,  `B₂ = Φ(x₂)`,  `B₃ = (H/S)^{2μ}·Φ(y₁)`,  `B₄ = (H/S)^{2μ}·Φ(y₂)`.

QuantLib's 16-branch `switch` (barrier type × call/put × strike-vs-barrier) selects one of
`B₁, B₂, B₃, B₄` and their `±` combinations per branch; the final price is `discount·K·α`. The
16 branches are transcribed verbatim below as `bboDownInAlpha`/`bboDownOutAlpha` (both share
`η = 1`) and `bboUpInAlpha`/`bboUpOutAlpha` (both share `η = −1`).

## Main definitions

* `bboPhiOf`: the sign `φ`, equal to `1` for a call and `-1` for a put.
* `bboX1`, `bboX2`, `bboY1`, `bboY2`: the exponents of the four terms, struck at `X` (`x₁`), at the
  barrier `H` (`x₂`), at the reflected log `log (H²/(S X))` (`y₁`) and at `log (H/S)` (`y₂`).
* `barrierReflection` (`BarrierReflection.lean`): the factor `(H/S)^{2μ}`, written as
  `exp (2μ · log (H/S))`.
* `bboAlpha`: the whole table, by direction (`BarrierDirection`) and effect (`BarrierEffect`).
* `bboB1`, `bboB2`, `bboB3`, `bboB4`: the four building blocks `B₁` to `B₄` of the Rubinstein and
  Reiner binary-barrier formulas.
* `bboDownInAlpha`, `bboDownOutAlpha`, `bboUpInAlpha`, `bboUpOutAlpha`: the knock-in and knock-out
  `α`-factors for a down or up barrier (before the discount and payoff scale), each selected from
  `B₁` to `B₄` by `isCall` and the strike-barrier comparison `xGeH`.

## Main results

* `bboDownIn_add_DownOut`: knock-in + knock-out, same direction/type/regime, collapses to the
  vanilla digital α-factor `B₁`, for every `(isCall, xGeH)` combination. It is an identity of the
  formulas, the closed-form counterpart of `BarrierParity.lean`'s `knockIn_add_knockOut_eq_vanilla`.
* `bboUpIn_add_UpOut`: the same parity for the up-barrier family (`η = −1`).
* `bboB1_eq_Phi_bsd2`: at the risk-neutral drift `μ = (r − σ²/2)/σ²` the vanilla exponent
  `x₁` is Black–Scholes' `d₂` (`bsd2 S X r σ T`) — `B₁` is the standard-normal factor of the
  cash-or-nothing digital.
* `value_digitalCall_eq_bboB1`: under `BSCallHyp`, the Black–Scholes value of the digital call
  contract `Contracts.digitalCall K T` is the parity's vanilla leg `e^{−rT}·B₁` (call side),
  through `Contracts.BlackScholes.value_digitalCall`.
* `bboAlpha_knockOut_eq_barrierSurvival`: at the drift `μ = (b − σ²/2)/σ²` every knock-out entry is
  the probability that the barrier is not reached and that the option ends in the money.
* `value_binaryBarrier`: **every entry of the table is a discounted expected payoff**: the binary
  barrier option on the payoff `S_T ^ n`, on the asset with carry `b` and discounted at `r`.
  `value_binaryBarrier_cash` (`n = 0`) and `value_binaryBarrier_asset` (`n = 1`) are the
  cash-or-nothing and the asset-or-nothing option, the second at the drift `μ + 1`.
* `value_barrierOption`: the eight barrier options, down or up, in or out, call or put, as two
  entries of the table, with the strike on either side of the barrier.
* `price_exDividend_binaryBarrier_constGirsanovMeasure`,
  `price_exDividend_binaryBarrier_of_isPricingMeasure`: the binary options in the Black–Scholes
  market, on an asset with a dividend yield, under the Girsanov measure and, for continuous paths,
  under every pricing measure. `price_binaryBarrier_of_isPricingMeasure` is the case without
  dividends.
* `price_exDividend_barrierOption_of_isPricingMeasure`: the eight barrier options in the market.

## Scope

The table is transcribed from QuantLib and proved to be a table of prices. The derivation is the
image principle of `Models/BlackScholes/BarrierClaimPrice.lean`, not a cancellation of the entries.
The payment is made at the maturity `T` in every case. The options of Rubinstein and Reiner that pay
when the barrier is hit are not in the table.

The theorems on values and prices assume `0 < σ`, `0 < T`, positive spot, strike and barrier, and

* the barrier at or beyond the spot: `H ≤ S` for a down barrier, `S ≤ H` for an up barrier. If the
  spot is beyond the barrier the option has been knocked at the start, a knock-out is worth `0` and
  a knock-in is the digital option (`value_barrierClaim_of_beyond`, and in the market
  `price_exDividend_barrierClaim_of_beyond`). QuantLib handles this case before it calls the table;
* the column `xGeH` of the actual order of strike and barrier. The strike may lie on either side,
  and at `X = H` both columns are right. `decide (H ≤ X)` is always a right choice.

The in–out identities `bboDownIn_add_DownOut` and `bboUpIn_add_UpOut` hold for all real inputs, as
identities of the formulas. The edge cases of variance `0` and of an overflow of `(H/S)^{2μ}`, which
QuantLib treats numerically, are out of scope.

## References

* [Haug, *The Complete Guide to Option Pricing Formulas*][Haug2007], ch. 4
* [Rubinstein and Reiner (1991)][RubinsteinReiner1991]
* [Rubinstein and Reiner, *Breaking down the barriers*][ReinerRubinstein1991], for the barrier calls
  and puts

## Tags

digital barrier option, Rubinstein–Reiner, cash-or-nothing, knock-in knock-out, exotic option,
closed-form pricing, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory
open scoped NNReal

/-- `φ(isCall) = 1` for a call, `−1` for a put (QuantLib's `phi`). -/
noncomputable def bboPhiOf (isCall : Bool) : ℝ := if isCall then 1 else -1

/-- **`x₁`**: the `B₁`-side exponent for the payoff struck at `X`. -/
noncomputable def bboX1 (S X mu σ T phi : ℝ) : ℝ :=
  phi * (Real.log (S / X) / (σ * Real.sqrt T) + mu * σ * Real.sqrt T)

/-- **`x₂`**: the `B₂`-side exponent, struck at the barrier `H` instead of `X`. -/
noncomputable def bboX2 (S H mu σ T phi : ℝ) : ℝ :=
  phi * (Real.log (S / H) / (σ * Real.sqrt T) + mu * σ * Real.sqrt T)

/-- **`y₁`**: the `B₃`-side exponent, built from the reflected log `log(H²/(SX))`. -/
noncomputable def bboY1 (S X H mu σ T eta : ℝ) : ℝ :=
  eta * (Real.log (H ^ 2 / (S * X)) / (σ * Real.sqrt T) + mu * σ * Real.sqrt T)

/-- **`y₂`**: the `B₄`-side exponent, built from `log(H/S)`. -/
noncomputable def bboY2 (S H mu σ T eta : ℝ) : ℝ :=
  eta * (Real.log (H / S) / (σ * Real.sqrt T) + mu * σ * Real.sqrt T)

/-- **`B₁`**: the vanilla (barrier-free) digital `α`-factor for the `isCall` side — cash-or-nothing
or asset-or-nothing depending on which `mu`/`K` substitution is made (see the module docstring);
the price itself is `discount·K·B₁`, not `B₁` alone. -/
noncomputable def bboB1 (S X mu σ T : ℝ) (isCall : Bool) : ℝ :=
  Phi (bboX1 S X mu σ T (bboPhiOf isCall))

/-- **`B₂`**: `B₁` with the strike replaced by the barrier `H`. -/
noncomputable def bboB2 (S H mu σ T : ℝ) (isCall : Bool) : ℝ :=
  Phi (bboX2 S H mu σ T (bboPhiOf isCall))

/-- **`B₃`**: the reflected term paired with `B₁` across the barrier. -/
noncomputable def bboB3 (S X H mu σ T eta : ℝ) : ℝ :=
  barrierReflection S H mu * Phi (bboY1 S X H mu σ T eta)

/-- **`B₄`**: the reflected term paired with `B₂` across the barrier. -/
noncomputable def bboB4 (S H mu σ T eta : ℝ) : ℝ :=
  barrierReflection S H mu * Phi (bboY2 S H mu σ T eta)

/-- **Down-barrier knock-in value** (`η = 1`), QuantLib's `DownIn` switch case: `B₃` when
`isCall` and the strike dominates the barrier (`xGeH`), `B₁ − B₂ + B₄` when `isCall` and
`X < H`, `B₂ − B₃ + B₄` for a put with `X ≥ H`, and `B₁` for a put with `X < H`. -/
noncomputable def bboDownInAlpha (S X H mu σ T : ℝ) (isCall xGeH : Bool) : ℝ :=
  match isCall, xGeH with
  | true, true => bboB3 S X H mu σ T 1
  | true, false => bboB1 S X mu σ T true - bboB2 S H mu σ T true + bboB4 S H mu σ T 1
  | false, true => bboB2 S H mu σ T false - bboB3 S X H mu σ T 1 + bboB4 S H mu σ T 1
  | false, false => bboB1 S X mu σ T false

/-- **Down-barrier knock-out value** (`η = 1`), QuantLib's `DownOut` switch case: `B₁ − B₃`,
`B₂ − B₄`, `B₁ − B₂ + B₃ − B₄`, or `0`, selected the same way as `bboDownInAlpha`. -/
noncomputable def bboDownOutAlpha (S X H mu σ T : ℝ) (isCall xGeH : Bool) : ℝ :=
  match isCall, xGeH with
  | true, true => bboB1 S X mu σ T true - bboB3 S X H mu σ T 1
  | true, false => bboB2 S H mu σ T true - bboB4 S H mu σ T 1
  | false, true =>
      bboB1 S X mu σ T false - bboB2 S H mu σ T false + bboB3 S X H mu σ T 1 - bboB4 S H mu σ T 1
  | false, false => 0

/-- **Up-barrier knock-in value** (`η = −1`), QuantLib's `UpIn` switch case: `B₁`, `B₂ − B₃ + B₄`,
`B₁ − B₂ + B₄`, or `B₃`, selected the same way as `bboDownInAlpha` (note the branches swap
relative to `DownIn`: the `isCall ∧ xGeH` branch is `B₁` here, not `B₃`). -/
noncomputable def bboUpInAlpha (S X H mu σ T : ℝ) (isCall xGeH : Bool) : ℝ :=
  match isCall, xGeH with
  | true, true => bboB1 S X mu σ T true
  | true, false => bboB2 S H mu σ T true - bboB3 S X H mu σ T (-1) + bboB4 S H mu σ T (-1)
  | false, true => bboB1 S X mu σ T false - bboB2 S H mu σ T false + bboB4 S H mu σ T (-1)
  | false, false => bboB3 S X H mu σ T (-1)

/-- **Up-barrier knock-out value** (`η = −1`), QuantLib's `UpOut` switch case: `0`,
`B₁ − B₂ + B₃ − B₄`, `B₂ − B₄`, or `B₁ − B₃`. -/
noncomputable def bboUpOutAlpha (S X H mu σ T : ℝ) (isCall xGeH : Bool) : ℝ :=
  match isCall, xGeH with
  | true, true => 0
  | true, false =>
      bboB1 S X mu σ T true - bboB2 S H mu σ T true + bboB3 S X H mu σ T (-1)
        - bboB4 S H mu σ T (-1)
  | false, true => bboB2 S H mu σ T false - bboB4 S H mu σ T (-1)
  | false, false => bboB1 S X mu σ T false - bboB3 S X H mu σ T (-1)

/-- **In–out parity, down-barrier family**: for every call/put choice and every
strike-vs-barrier regime, the down-knock-in and down-knock-out values (QuantLib's `DownIn` and
`DownOut` switch cases, `η = 1` throughout) sum to the vanilla digital α-factor `B₁` — the
closed-form counterpart of `knockIn_add_knockOut_eq_vanilla`'s partition identity (not derived
from it here). Each of the
four `(isCall, xGeH)` branches cancels its `B₂, B₃, B₄` terms against the paired branch
independently (so a transposed sign on any one of the seven sign-bearing `Down*` branches
would break exactly that case; the eighth, the knock-out put with `X < H`, is the constant
`0`). On the call side, `value_digitalCall_eq_bboB1` identifies `e^{−rT}·B₁` with the value
of the digital call contract. -/
theorem bboDownIn_add_DownOut (S X H mu σ T : ℝ) (isCall xGeH : Bool) :
    bboDownInAlpha S X H mu σ T isCall xGeH + bboDownOutAlpha S X H mu σ T isCall xGeH
      = bboB1 S X mu σ T isCall := by
  cases isCall <;> cases xGeH <;>
    simp only [bboDownInAlpha, bboDownOutAlpha] <;> ring

/-- **In–out parity, up-barrier family**: the same parity for `UpIn`/`UpOut` (`η = −1`
throughout). -/
theorem bboUpIn_add_UpOut (S X H mu σ T : ℝ) (isCall xGeH : Bool) :
    bboUpInAlpha S X H mu σ T isCall xGeH + bboUpOutAlpha S X H mu σ T isCall xGeH
      = bboB1 S X mu σ T isCall := by
  cases isCall <;> cases xGeH <;>
    simp only [bboUpInAlpha, bboUpOutAlpha] <;> ring

/-- **The vanilla leg is Black–Scholes' cash-or-nothing factor.** At the risk-neutral drift
`μ = (r − σ²/2)/σ²`, the `B₁` exponent `x₁ = log(S/X)/(σ√T) + μσ√T` is exactly Black–Scholes'
`d₂` with the same strike/rate/vol (`bsd2 S X r σ T`, `Models/BlackScholes/Call.lean`): the two
disagree by `μσ²T − (r − σ²/2)T = 0`. -/
theorem bboB1_eq_Phi_bsd2 (S X r σ T mu : ℝ) (hσ : σ ≠ 0) (hT : 0 < T)
    (hmu : mu = (r - σ ^ 2 / 2) / σ ^ 2) :
    bboB1 S X mu σ T true = Phi (bsd2 S X r σ T) := by
  have hsqrt : σ * Real.sqrt T ≠ 0 :=
    mul_ne_zero hσ (ne_of_gt (Real.sqrt_pos.mpr hT))
  simp only [bboB1, bboX1, bboPhiOf, ite_true, one_mul, bsd2, bsd1]
  congr 1
  rw [hmu]
  field_simp
  simp only [Real.sq_sqrt (le_of_lt hT)]
  ring

/-- **The parity's vanilla leg is the price of the digital call contract.** Under `BSCallHyp`
and at the risk-neutral drift `μ = (r − σ²/2)/σ²`, the value of the contract
`Contracts.digitalCall K T` (pay `1` at `T` if `S_T > K`) in the Black–Scholes model is the
discounted vanilla leg `e^{−rT}·B₁` (call side) of both parity theorems:
`Contracts.BlackScholes.value_digitalCall` prices it at `e^{−rT}·Φ(d₂)`, and
`bboB1_eq_Phi_bsd2` identifies `Φ(d₂)` with `B₁`. -/
theorem value_digitalCall_eq_bboB1 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {Q : Measure Ω} [IsProbabilityMeasure Q] {S_0 K r σ mu : ℝ} {T : ℝ≥0} {Z : Ω → ℝ}
    (h : BSCallHyp Q S_0 K r σ T Z) (hmu : mu = (r - σ ^ 2 / 2) / σ ^ 2) :
    (Contracts.digitalCall K T).value Q (fun _ _ ↦ Real.exp (-r * T))
        (Contracts.BlackScholes.assets S_0 r σ T Z)
      = Real.exp (-r * T) * bboB1 S_0 K mu σ T true := by
  rw [Contracts.BlackScholes.value_digitalCall h,
    bboB1_eq_Phi_bsd2 S_0 K r σ T mu h.σ_pos.ne' h.T_pos hmu]

/-! ### The table as prices -/

open Contracts Contracts.BlackScholes ProbabilityTheory

/-- **The whole table**: the `α`-factor for a barrier in the direction `d` with the effect `e`. It
gives a price only for a barrier at or beyond the spot and in the column `xGeH` of the actual order
of strike and barrier (`value_binaryBarrier`). -/
noncomputable def bboAlpha (d : BarrierDirection) (e : BarrierEffect) (S X H mu σ T : ℝ)
    (isCall xGeH : Bool) : ℝ :=
  match d, e with
  | .down, .knockIn => bboDownInAlpha S X H mu σ T isCall xGeH
  | .down, .knockOut => bboDownOutAlpha S X H mu σ T isCall xGeH
  | .up, .knockIn => bboUpInAlpha S X H mu σ T isCall xGeH
  | .up, .knockOut => bboUpOutAlpha S X H mu σ T isCall xGeH

/-- In–out parity for the whole table. -/
theorem bboAlpha_knockIn_add_knockOut (d : BarrierDirection) (S X H mu σ T : ℝ)
    (isCall xGeH : Bool) :
    bboAlpha d .knockIn S X H mu σ T isCall xGeH + bboAlpha d .knockOut S X H mu σ T isCall xGeH =
      bboB1 S X mu σ T isCall := by
  cases d
  · exact bboDownIn_add_DownOut S X H mu σ T isCall xGeH
  · exact bboUpIn_add_UpOut S X H mu σ T isCall xGeH

section Exponents

variable {S X H b σ T : ℝ}

/-- The exponent `log (S/X)/(σ√T) + μσ√T` of the table is `d₂` with the carry `b`, for
`μ = (b − σ²/2)/σ²`. -/
theorem log_div_add_eq_bsd2 (S X b : ℝ) (hσ : 0 < σ) (hT : 0 < T) :
    Real.log (S / X) / (σ * √T) + (b - σ ^ 2 / 2) / σ ^ 2 * σ * √T = bsd2 S X b σ T := by
  have hT' := Real.sqrt_pos.2 hT
  rw [bsd2_eq hσ hT]
  field_simp
  rw [Real.sq_sqrt hT.le]
  ring

/-- `B₁` at the drift `μ = (b − σ²/2)/σ²`, for a call and for a put. -/
theorem bboB1_eq_Phi_exerciseSide (S X b : ℝ) (hσ : 0 < σ) (hT : 0 < T) (isCall : Bool) :
    bboB1 S X ((b - σ ^ 2 / 2) / σ ^ 2) σ T isCall =
      Phi ((exerciseSide isCall).eta * bsd2 S X b σ T) := by
  rw [bboB1, bboX1, log_div_add_eq_bsd2 S X b hσ hT]
  cases isCall <;> simp [bboPhiOf, exerciseSide]

/-- **Every knock-out entry of the table is a probability.** At the drift `μ = (b − σ²/2)/σ²` the
entry in the column of the actual order of strike and barrier is `barrierSurvival` with the barrier
monitored on the whole life. Both columns are right at `X = H`. -/
theorem bboAlpha_knockOut_eq_barrierSurvival (d : BarrierDirection) (hS : 0 < S) (hX : 0 < X)
    (hH : 0 < H) (hσ : 0 < σ) (hT : 0 < T) (isCall xGeH : Bool)
    (hXH : if xGeH then H ≤ X else X ≤ H) :
    bboAlpha d .knockOut S X H ((b - σ ^ 2 / 2) / σ ^ 2) σ T isCall xGeH =
      barrierSurvival (exerciseSide isCall) d S X H b σ T T := by
  have hd : 0 < σ * √T := mul_pos hσ (Real.sqrt_pos.2 hT)
  have hI : 0 < H ^ 2 / S := by positivity
  have h1 : H ^ 2 / (S * X) = H ^ 2 / S / X := by rw [div_div]
  have h2 : H / S = H ^ 2 / S / H := by field_simp
  have hle {s x y : ℝ} (hs : 0 < s) (hx : 0 < x) (hxy : x ≤ y) :
      bsd2 s y b σ T ≤ bsd2 s x b σ T := by
    have hy := hx.trans_le hxy
    rw [bsd2_eq hσ hT, bsd2_eq hσ hT]
    gcongr
  have hmono {x y : ℝ} (h : x ≤ y) : Phi x ≤ Phi y := strictMono_Phi.monotone h
  have hsq : √(T / T) = 1 := by rw [div_self hT.ne', Real.sqrt_one]
  simp only [bboAlpha, bboDownOutAlpha, bboUpOutAlpha, bboB1, bboB2, bboB3, bboB4, bboX1, bboX2,
    bboY1, bboY2, h1, h2, log_div_add_eq_bsd2 _ _ b hσ hT, barrierSurvival, hsq]
  cases xGeH
  · have h3 := hle hS hX (y := H) (by simpa using hXH)
    have h4 := hle hI hX (y := H) (by simpa using hXH)
    cases d <;> cases isCall <;>
      simp [exerciseSide, bboPhiOf, bivariateNormalCDF_one, bivariateNormalCDF_neg_one,
        hmono, Phi_neg, h3, h4]
    ring
  · have h3 := hle hS hH (y := X) (by simpa using hXH)
    have h4 := hle hI hH (y := X) (by simpa using hXH)
    cases d <;> cases isCall <;>
      simp [exerciseSide, bboPhiOf, bivariateNormalCDF_one, bivariateNormalCDF_neg_one,
        hmono, Phi_neg, h3, h4]
    ring

end Exponents

section Prices

variable {Ω : Type*} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ} {S X H σ : ℝ} {T : ℝ≥0}

/-- **Every entry of the Rubinstein–Reiner table is a discounted expected payoff.** On the
Black–Scholes asset with carry `b`, started at or on the live side of the barrier `H` and discounted
at the rate `r`, the binary barrier option on the payoff `S_T ^ n` is worth
`e^{−rT} · S ^ n e^{(nb + n(n−1)σ²/2)T} · α(μ + n)` with `μ = (b − σ²/2)/σ²`. The column `xGeH` is
the one of the actual order of strike and barrier; at `X = H` both columns are right. The case
`n = 0` is the cash-or-nothing option that pays `1`, the case `n = 1` the asset-or-nothing
option. -/
theorem value_binaryBarrier {Q : Measure Ω} (hB : IsBrownianReal W Q)
    (hW : ∀ t, Measurable (W t)) (d : BarrierDirection) (e : BarrierEffect) (b r : ℝ) (hS : 0 < S)
    (hX : 0 < X) (hH : 0 < H) (hσ : 0 < σ) (hT : 0 < T) (hHS : d.Beyond S H) (n : ℕ)
    (isCall xGeH : Bool) (hXH : if xGeH then H ≤ X else X ≤ H) :
    HasCashflows.value Q (fun t _ ↦ Real.exp (-r * t)) (pathAssets S b σ W)
        (binaryBarrier d e isCall n X H T) =
      Real.exp (-r * T) * (S ^ n * Real.exp ((n * b + n * (n - 1) / 2 * σ ^ 2) * T) *
        bboAlpha d e S X H ((b - σ ^ 2 / 2) / σ ^ 2 + n) σ T isCall xGeH) := by
  have : IsProbabilityMeasure Q := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hT' : 0 < (T : ℝ) := NNReal.coe_pos.2 hT
  have hmu : (b - σ ^ 2 / 2) / σ ^ 2 + n = (b + n * σ ^ 2 - σ ^ 2 / 2) / σ ^ 2 := by
    field_simp
    ring
  have hout := bboAlpha_knockOut_eq_barrierSurvival (b := b + n * σ ^ 2) d hS hX hH hσ hT' isCall
    xGeH hXH
  rw [hmu]
  cases e
  · rw [value_binaryBarrier_knockIn hB hW d r hS hX hH hσ hHS isCall n hT,
      ← bboB1_eq_Phi_exerciseSide S X _ hσ hT' isCall, ← hout,
      ← bboAlpha_knockIn_add_knockOut d S X H _ σ T isCall xGeH, add_sub_cancel_right]
  · rw [value_binaryBarrier_knockOut hB hW d r hS hX hH hσ hHS isCall n hT, hout]

/-- **The binary barrier cash-or-nothing option** pays `1`: it is worth `e^{−rT} α(μ)`.
The barrier lies at or beyond the spot (`H ≤ S` down, `S ≤ H` up) and `xGeH` is the column of the
actual order of strike and barrier. -/
theorem value_binaryBarrier_cash {Q : Measure Ω} (hB : IsBrownianReal W Q)
    (hW : ∀ t, Measurable (W t)) (d : BarrierDirection) (e : BarrierEffect) (b r : ℝ) (hS : 0 < S)
    (hX : 0 < X) (hH : 0 < H) (hσ : 0 < σ) (hT : 0 < T) (hHS : d.Beyond S H)
    (isCall xGeH : Bool) (hXH : if xGeH then H ≤ X else X ≤ H) :
    HasCashflows.value Q (fun t _ ↦ Real.exp (-r * t)) (pathAssets S b σ W)
        (binaryBarrier d e isCall 0 X H T) =
      Real.exp (-r * T) * bboAlpha d e S X H ((b - σ ^ 2 / 2) / σ ^ 2) σ T isCall xGeH := by
  simpa using value_binaryBarrier hB hW d e b r hS hX hH hσ hT hHS 0 isCall xGeH hXH

/-- **The binary barrier asset-or-nothing option** pays `S_T`: it is worth
`S e^{(b−r)T} α(μ + 1)`. The barrier lies at or beyond the spot (`H ≤ S` down, `S ≤ H` up)
and `xGeH` is the column of the actual order of strike and barrier. -/
theorem value_binaryBarrier_asset {Q : Measure Ω} (hB : IsBrownianReal W Q)
    (hW : ∀ t, Measurable (W t)) (d : BarrierDirection) (e : BarrierEffect) (b r : ℝ) (hS : 0 < S)
    (hX : 0 < X) (hH : 0 < H) (hσ : 0 < σ) (hT : 0 < T) (hHS : d.Beyond S H)
    (isCall xGeH : Bool) (hXH : if xGeH then H ≤ X else X ≤ H) :
    HasCashflows.value Q (fun t _ ↦ Real.exp (-r * t)) (pathAssets S b σ W)
        (binaryBarrier d e isCall 1 X H T) =
      S * Real.exp ((b - r) * T) *
        bboAlpha d e S X H ((b - σ ^ 2 / 2) / σ ^ 2 + 1) σ T isCall xGeH := by
  have h := value_binaryBarrier hB hW d e b r hS hX hH hσ hT hHS 1 isCall xGeH hXH
  rw [h, exp_carry_sub_rate_mul]
  simp only [Nat.cast_one, sub_self, one_mul, mul_zero, zero_div, zero_mul, add_zero, pow_one]
  ring

/-- **The eight barrier options through the table.** The call or put with a barrier monitored over
the whole life is the asset-or-nothing binary less `X` cash-or-nothing binaries, with the opposite
sign for a put: down or up, in or out, with the strike `X` on either side of the barrier.
The barrier lies at or beyond the spot (`H ≤ S` down, `S ≤ H` up) and `xGeH` is the column of the
actual order of strike and barrier. -/
theorem value_barrierOption {Q : Measure Ω} (hB : IsBrownianReal W Q) (hW : ∀ t, Measurable (W t))
    (d : BarrierDirection) (e : BarrierEffect) (b r : ℝ) (hS : 0 < S) (hX : 0 < X) (hH : 0 < H)
    (hσ : 0 < σ) (hT : 0 < T) (hHS : d.Beyond S H) (isCall xGeH : Bool)
    (hXH : if xGeH then H ≤ X else X ≤ H) :
    HasCashflows.value Q (fun t _ ↦ Real.exp (-r * t)) (pathAssets S b σ W)
        (barrierOption d e isCall X H (le_refl T)) =
      bboPhiOf isCall * (S * Real.exp ((b - r) * T) *
          bboAlpha d e S X H ((b - σ ^ 2 / 2) / σ ^ 2 + 1) σ T isCall xGeH -
        X * Real.exp (-r * T) * bboAlpha d e S X H ((b - σ ^ 2 / 2) / σ ^ 2) σ T isCall xGeH) := by
  have : IsProbabilityMeasure Q := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hφ : bboPhiOf isCall = (exerciseSide isCall).eta := by
    cases isCall <;> simp [bboPhiOf, exerciseSide]
  have ha := value_binaryBarrier_asset hB hW d e b r hS hX hH hσ hT hHS isCall xGeH hXH
  have hc := value_binaryBarrier_cash hB hW d e b r hS hX hH hσ hT hHS isCall xGeH hXH
  rw [← ha, mul_assoc X, ← hc, hφ]
  cases e
  · rw [value_barrierOption_knockIn hB hW d r hS hX hH hσ hHS isCall hT le_rfl,
      value_binaryBarrier_knockIn hB hW d r hS hX hH hσ hHS isCall 1 hT,
      value_binaryBarrier_knockIn hB hW d r hS hX hH hσ hHS isCall 0 hT, exp_carry_sub_rate_mul]
    simp only [Nat.cast_one, Nat.cast_zero, sub_self, one_mul, mul_zero, zero_mul, zero_div,
      add_zero, pow_one, pow_zero, Real.exp_zero, bsd2_add_sq S X b hσ (NNReal.coe_pos.2 hT)]
    ring
  · rw [value_barrierOption_knockOut hB hW d r hS hX hH hσ hHS isCall hT le_rfl,
      value_binaryBarrier_knockOut hB hW d r hS hX hH hσ hHS isCall 1 hT,
      value_binaryBarrier_knockOut hB hW d r hS hX hH hσ hHS isCall 0 hT, exp_carry_sub_rate_mul]
    simp only [Nat.cast_one, Nat.cast_zero, sub_self, one_mul, mul_zero, zero_mul, zero_div,
      add_zero, pow_one, pow_zero, Real.exp_zero]
    ring

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {m r : ℝ}

/-- **The table prices the binary barrier options in the Black–Scholes market**, under the Girsanov
measure at a horizon `U ≥ T`, on an asset with the dividend yield `q`. The paths of `W` are
continuous almost surely. The barrier lies at or beyond the spot (`H ≤ S` down, `S ≤ H` up) and
`xGeH` is the column of the actual order of strike and barrier. -/
theorem price_exDividend_binaryBarrier_constGirsanovMeasure (hB : IsBrownianReal W μ)
    (hW : ∀ t, Measurable (W t)) (d : BarrierDirection) (e : BarrierEffect) (q : ℝ) (hS : 0 < S)
    (hX : 0 < X) (hH : 0 < H) (hσ : 0 < σ) (hT : 0 < T) (hHS : d.Beyond S H) (n : ℕ)
    (isCall xGeH : Bool) (hXH : if xGeH then H ≤ X else X ≤ H) {U : ℝ≥0} (hU : T ≤ U) :
    (market μ hW S m r σ).price
        (constGirsanovMeasure hB.toIsPreBrownianReal hW ((m - r) / σ) U)
        (ExDividendClaim.mk q (binaryBarrier d e isCall n X H T)) =
      Real.exp (-r * T) * (S ^ n * Real.exp ((n * (r - q) + n * (n - 1) / 2 * σ ^ 2) * T) *
        bboAlpha d e S X H ((r - q - σ ^ 2 / 2) / σ ^ 2 + n) σ T isCall xGeH) := by
  rw [price_exDividend_barrierClaim_constGirsanovMeasure _ hW hσ.ne' q _ hU]
  exact value_binaryBarrier (isBrownianReal_girsanovDriver hB hW _ U)
    (measurable_girsanovDriver hW _ U) d e (r - q) r hS hX hH hσ hT hHS n isCall xGeH hXH

/-- **The table prices the binary barrier options under every pricing measure**, on an asset with
the dividend yield `q`. The market is driven by a Brownian motion with continuous paths, `R` is any
pricing measure up to a horizon `U ≥ T`, and the spot lies at or on the live side of the barrier.
The column `decide (H ≤ X)` is the one of the actual order of strike and barrier, so the strike may
lie on either side of the barrier. -/
theorem price_exDividend_binaryBarrier_of_isPricingMeasure (hB : IsPreBrownianReal W μ)
    (hW : ∀ t, Measurable (W t)) (hWc : ∀ ω, Continuous fun s : ℝ≥0 ↦ W s ω) {U : ℝ≥0}
    {R : Measure Ω} (hR : (market μ hW S m r σ).IsPricingMeasure U R) (d : BarrierDirection)
    (e : BarrierEffect) (q : ℝ) (hS : 0 < S) (hX : 0 < X) (hH : 0 < H) (hσ : 0 < σ) (hT : 0 < T)
    (hHS : d.Beyond S H) (n : ℕ) (isCall : Bool) (hU : T ≤ U) :
    (market μ hW S m r σ).price R (ExDividendClaim.mk q (binaryBarrier d e isCall n X H T)) =
      Real.exp (-r * T) * (S ^ n * Real.exp ((n * (r - q) + n * (n - 1) / 2 * σ ^ 2) * T) *
        bboAlpha d e S X H ((r - q - σ ^ 2 / 2) / σ ^ 2 + n) σ T isCall (decide (H ≤ X))) := by
  rw [price_exDividend_barrierClaim_of_isPricingMeasure hB hW hWc hS hσ hR q _ hU]
  exact value_binaryBarrier (isBrownianReal_girsanovDriver ⟨hB, .of_forall hWc⟩ hW _ U)
    (measurable_girsanovDriver hW _ U) d e (r - q) r hS hX hH hσ hT hHS n isCall _
    (by by_cases h : H ≤ X <;> simp [h, le_of_not_ge])

/-- **The table prices the binary barrier options in the Black–Scholes market**: the case without
dividends of `price_exDividend_binaryBarrier_of_isPricingMeasure`. -/
theorem price_binaryBarrier_of_isPricingMeasure (hB : IsPreBrownianReal W μ)
    (hW : ∀ t, Measurable (W t)) (hWc : ∀ ω, Continuous fun s : ℝ≥0 ↦ W s ω) {U : ℝ≥0}
    {R : Measure Ω} (hR : (market μ hW S m r σ).IsPricingMeasure U R) (d : BarrierDirection)
    (e : BarrierEffect) (hS : 0 < S) (hX : 0 < X) (hH : 0 < H) (hσ : 0 < σ) (hT : 0 < T)
    (hHS : d.Beyond S H) (n : ℕ) (isCall : Bool) (hU : T ≤ U) :
    (market μ hW S m r σ).price R (binaryBarrier d e isCall n X H T) =
      Real.exp (-r * T) * (S ^ n * Real.exp ((n * r + n * (n - 1) / 2 * σ ^ 2) * T) *
        bboAlpha d e S X H ((r - σ ^ 2 / 2) / σ ^ 2 + n) σ T isCall (decide (H ≤ X))) := by
  simpa only [price_exDividendClaim_zero, sub_zero] using
    price_exDividend_binaryBarrier_of_isPricingMeasure hB hW hWc hR d e 0 hS hX hH hσ hT hHS n
      isCall hU

/-- **The eight barrier options in the Black–Scholes market**, under every pricing measure and with
a dividend yield `q`: down or up, in or out, call or put, monitored over the whole life, with the
strike on either side of the barrier. The barrier lies at or beyond the spot, all paths of `W` are
continuous and the horizon `U` of the pricing measure is at or after `T`. For a window that ends
before `T` see `price_exDividend_barrierOption_knockOut_of_isPricingMeasure`. -/
theorem price_exDividend_barrierOption_of_isPricingMeasure (hB : IsPreBrownianReal W μ)
    (hW : ∀ t, Measurable (W t)) (hWc : ∀ ω, Continuous fun s : ℝ≥0 ↦ W s ω) {U : ℝ≥0}
    {R : Measure Ω} (hR : (market μ hW S m r σ).IsPricingMeasure U R) (d : BarrierDirection)
    (e : BarrierEffect) (q : ℝ) (hS : 0 < S) (hX : 0 < X) (hH : 0 < H) (hσ : 0 < σ) (hT : 0 < T)
    (hHS : d.Beyond S H) (isCall : Bool) (hU : T ≤ U) :
    (market μ hW S m r σ).price R
        (ExDividendClaim.mk q (barrierOption d e isCall X H (le_refl T))) =
      bboPhiOf isCall * (S * Real.exp (-q * T) *
          bboAlpha d e S X H ((r - q - σ ^ 2 / 2) / σ ^ 2 + 1) σ T isCall (decide (H ≤ X)) -
        X * Real.exp (-r * T) *
          bboAlpha d e S X H ((r - q - σ ^ 2 / 2) / σ ^ 2) σ T isCall (decide (H ≤ X))) := by
  rw [price_exDividend_barrierClaim_of_isPricingMeasure hB hW hWc hS hσ hR q _ hU]
  refine (value_barrierOption (isBrownianReal_girsanovDriver ⟨hB, .of_forall hWc⟩ hW _ U)
    (measurable_girsanovDriver hW _ U) d e (r - q) r hS hX hH hσ hT hHS isCall
    (decide (H ≤ X)) (by by_cases h : H ≤ X <;> simp [h, le_of_not_ge])).trans ?_
  rw [sub_sub_cancel_left]

end Prices

end MathFinLib
