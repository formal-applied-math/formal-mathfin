/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Analysis.DerivOfDeriv
public import MathFinLib.Probability.Analysis.ExponentialDiscount
public import MathFinLib.Pricing.Value
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Fixed-income basics under a deterministic short rate

Closed-form identities for a zero-coupon bond with continuous compounding under
a constant short rate `r`:

  `B(t, T) = exp(-(r · (T - t)))`.

## Main definitions

* `zcbPrice`: the value of a unit payment at `T` in units of the value of a unit payment at `t`,
  under a constant short rate `r`.

## Main results

* `zcbPrice_eq_formula`: `B(t, T) = exp (-(r * (T - t)))`.
* `zcbPrice_at_maturity`: `B(T, T) = 1`.
* `zcbPrice_pos`: `B(t, T) > 0`; `positivity` proves it (`evalZcbPrice`).
* `zcbPrice_zero_natCast`: at integer dates the bond is the geometric discount factor,
  `B(0, k) = (e^{-r})^k`.
* `zcbPrice_yield_eq_rate`: under a constant `r`, the yield-to-maturity equals `r`.
* `hasDerivAt_zcbPrice_r`: `∂_r B(t, T) = -(T - t) · B(t, T)` — the bond duration is
  the time-to-maturity.
* `zcbPrice_duration_eq_time_to_maturity`: `-∂_r B / B = T - t`.
* `hasDerivAt_deriv_zcbPrice_r`: `∂²_r B(t, T) = (T - t)² · B(t, T)`.
* `zcbPrice_convexity_eq_time_to_maturity_sq`: convexity `∂²_r B / B = (T - t)²`.

The model is purely deterministic; the Vasicek / CIR / HJM stochastic versions
would need Itô calculus. `zcbPrice r t T` is the library's bond price `Contracts.bondPrice` at the
curve `e^{−rs}` (`Rates.bondPrice_exp_eq_zcbPrice`), and the market's price at `t` of one unit
paid at
`T` whenever the numéraire is `e^{rt}` (`Rates.priceAt_pay_eq_zcbPrice`, both in
`Models/Rates/DeterministicMarket.lean`). Translating the earlier of the two dates to zero
allows both unit cashflows to use the library's nonnegative contract dates.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], 4.2; 4.8; 4.9

## Tags

zero-coupon bond, bond duration, bond convexity, constant short rate, yield to maturity, JEL G12,
MSC 91G30
-/

@[expose] public section

namespace MathFinLib

open Real MeasureTheory Contracts
open scoped NNReal

/-- The flat-rate unit bond at `T`, quoted in units of the unit bond at `t`. The common
origin is `min t T`, so the normalization also gives the signed-date discount factor. -/
noncomputable def zcbPrice (r t T : ℝ) : ℝ :=
  let pv (s : ℝ≥0) := (zeroCouponBond s : Contract Unit).value (Measure.dirac ())
    (fun u _ ↦ Real.exp (-(r * (u : ℝ)))) (fun _ _ _ ↦ 0)
  pv (T - min t T).toNNReal / pv (t - min t T).toNNReal

/-- The flat-rate unit bond has the continuous-compounding discount formula on real dates. -/
theorem zcbPrice_eq_formula (r t T : ℝ) : zcbPrice r t T = constantRateFactor r t T := by
  unfold zcbPrice
  dsimp only
  rw [value_zeroCouponBond, value_zeroCouponBond,
    Real.coe_toNNReal _ (sub_nonneg.mpr (min_le_right t T)),
    Real.coe_toNNReal _ (sub_nonneg.mpr (min_le_left t T)), ← Real.exp_sub]
  unfold constantRateFactor
  congr 1
  ring

/-- The bond pays `1` at maturity. -/
lemma zcbPrice_at_maturity (r T : ℝ) : zcbPrice r T T = 1 := by
  rw [zcbPrice_eq_formula, constantRateFactor_self]

/-- The bond is positive. `positivity` proves it (`evalZcbPrice`). -/
lemma zcbPrice_pos (r t T : ℝ) : 0 < zcbPrice r t T := by
  rw [zcbPrice_eq_formula]
  exact constantRateFactor_pos r t T

/-- At integer dates the bond is the geometric discount factor: `B(0, k) = (e^{-r})^k`. -/
lemma zcbPrice_zero_natCast (r : ℝ) (k : ℕ) : zcbPrice r 0 k = Real.exp (-r) ^ k := by
  rw [zcbPrice_eq_formula, constantRateFactor, sub_zero, ← Real.exp_nat_mul]
  congr 1
  ring

/-- Yield-to-maturity for a ZCB under a constant rate equals the rate. -/
lemma zcbPrice_yield_eq_rate {r t T : ℝ} (htT : t < T) :
    -Real.log (zcbPrice r t T) / (T - t) = r := by
  rw [zcbPrice_eq_formula]
  exact neg_log_constantRateFactor_div htT

/-- `∂_r B(t, T) = -(T - t) · B(t, T)`. Duration of a ZCB equals time-to-maturity. -/
lemma hasDerivAt_zcbPrice_r (t T : ℝ) (r : ℝ) :
    HasDerivAt (fun r' ↦ zcbPrice r' t T) (-(T - t) * zcbPrice r t T) r := by
  simp only [zcbPrice_eq_formula, constantRateFactor]
  have h_lin : HasDerivAt (fun r' : ℝ ↦ -(r' * (T - t))) (-(T - t)) r := by
    have h := (hasDerivAt_id r).mul_const (T - t)
    rw [one_mul] at h
    exact h.neg
  have h := h_lin.exp
  convert h using 1
  ring

/-- ZCB Macaulay duration equals time-to-maturity: `-∂_r B / B = T - t`. -/
lemma zcbPrice_duration_eq_time_to_maturity (t T r : ℝ) :
    -deriv (fun r' ↦ zcbPrice r' t T) r / zcbPrice r t T = T - t := by
  have h_ne : zcbPrice r t T ≠ 0 := (zcbPrice_pos r t T).ne'
  rw [(hasDerivAt_zcbPrice_r t T r).deriv]
  field_simp

/-- The r-derivative of the duration formula `-(T - t) · B` is `(T - t)² · B`. The second
derivative of the price itself is `hasDerivAt_deriv_zcbPrice_r`. -/
private lemma hasDerivAt_zcbPrice_r_r (t T : ℝ) (r : ℝ) :
    HasDerivAt (fun r' ↦ -(T - t) * zcbPrice r' t T) ((T - t)^2 * zcbPrice r t T) r := by
  have h := (hasDerivAt_zcbPrice_r t T r).const_mul (-(T - t))
  rw [show (T - t) ^ 2 * zcbPrice r t T = -(T - t) * (-(T - t) * zcbPrice r t T) from by ring]
  exact h

/-- `∂²_r B(t, T) = (T - t)² · B(t, T)`, for the price itself: `∂_r B = -(T - t) · B` at every
rate (`hasDerivAt_zcbPrice_r`). -/
theorem hasDerivAt_deriv_zcbPrice_r (t T r : ℝ) :
    HasDerivAt (deriv fun r' ↦ zcbPrice r' t T) ((T - t) ^ 2 * zcbPrice r t T) r :=
  hasDerivAt_deriv_of_eventually (.of_forall (hasDerivAt_zcbPrice_r t T))
    (hasDerivAt_zcbPrice_r_r t T r)

/-- ZCB convexity = squared time-to-maturity: `∂²_r B / B = (T - t)²`. -/
lemma zcbPrice_convexity_eq_time_to_maturity_sq (t T r : ℝ) :
    deriv (deriv fun r' ↦ zcbPrice r' t T) r / zcbPrice r t T = (T - t)^2 := by
  have h_ne : zcbPrice r t T ≠ 0 := (zcbPrice_pos r t T).ne'
  rw [(hasDerivAt_deriv_zcbPrice_r t T r).deriv]
  field_simp

end MathFinLib

namespace Mathlib.Meta.Positivity
open Lean.Meta Qq

/-- Extension for the `positivity` tactic: a zero-coupon bond price `zcbPrice r t T` is positive.
-/
@[positivity MathFinLib.zcbPrice _ _ _]
meta def evalZcbPrice : PositivityExt where eval {u α} _ pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(MathFinLib.zcbPrice $r $t $T) =>
    assertInstancesCommute
    pure (.positive q(MathFinLib.zcbPrice_pos $r $t $T))
  | _, _, _ => throwError "not zcbPrice"

end Mathlib.Meta.Positivity
