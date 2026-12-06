/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Probability.Analysis.DerivOfDeriv
public import MathFin.Probability.Analysis.ExponentialDiscount
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Fixed-income basics under a deterministic short rate

Closed-form identities for a zero-coupon bond with continuous compounding under
a constant short rate `r`:

  `B(t, T) = exp(-(r · (T - t)))`.

## Main definitions

* `zcbFormula`: the continuous-compounding zero-coupon bond price
  `zcbFormula r t T = exp (-(r * (T - t)))`
  under a constant short rate `r`.

## Main results

* `zcbFormula_at_maturity`: `B(T, T) = 1`.
* `zcbFormula_pos`: `B(t, T) > 0`; `positivity` proves it (`evalZcbFormula`).
* `zcbFormula_zero_natCast`: at integer dates the bond is the geometric discount factor,
  `B(0, k) = (e^{-r})^k`.
* `zcbFormula_yield_eq_rate`: under a constant `r`, the yield-to-maturity equals `r`.
* `hasDerivAt_zcbFormula_r`: `∂_r B(t, T) = -(T - t) · B(t, T)` — the bond duration is
  the time-to-maturity.
* `zcbFormula_duration_eq_time_to_maturity`: `-∂_r B / B = T - t`.
* `hasDerivAt_deriv_zcbFormula_r`: `∂²_r B(t, T) = (T - t)² · B(t, T)`.
* `zcbFormula_convexity_eq_time_to_maturity_sq`: convexity `∂²_r B / B = (T - t)²`.

The model is purely deterministic; the Vasicek / CIR / HJM stochastic versions
would need Itô calculus. `zcbFormula r t T` is the library's bond price `Contracts.bondPrice` at the
curve `e^{−rs}` (`Rates.bondPrice_exp_eq_zcbFormula`), and the market's price at `t` of one unit
paid at
`T` whenever the numéraire is `e^{rt}` (`Rates.priceAt_pay_eq_zcbFormula`, both in
`Models/Rates/DeterministicMarket.lean`). It is defined here as the formula, on real dates.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], 4.2; 4.8; 4.9

## Tags

zero-coupon bond, bond duration, bond convexity, constant short rate, yield to maturity, JEL G12,
MSC 91G30
-/

@[expose] public section

namespace MathFin

open Real

/-- Continuous-compounding zero-coupon bond price under a constant short rate: the instance of
`constantRateFactor` (`Probability/Analysis/ExponentialDiscount.lean`), `exp(−r (T − t))`, at the
risk-free rate. It keeps its domain name; its basic lemmas are that factor's. -/
noncomputable def zcbFormula (r : ℝ) (t T : ℝ) : ℝ := constantRateFactor r t T

/-- The bond pays `1` at maturity. -/
lemma zcbFormula_at_maturity (r T : ℝ) : zcbFormula r T T = 1 := constantRateFactor_self r T

/-- The bond is positive. `positivity` proves it (`evalZcbFormula`). -/
lemma zcbFormula_pos (r t T : ℝ) : 0 < zcbFormula r t T := constantRateFactor_pos r t T

/-- At integer dates the bond is the geometric discount factor: `B(0, k) = (e^{-r})^k`. -/
lemma zcbFormula_zero_natCast (r : ℝ) (k : ℕ) : zcbFormula r 0 k = Real.exp (-r) ^ k := by
  rw [zcbFormula, constantRateFactor, sub_zero, ← Real.exp_nat_mul]
  congr 1
  ring

/-- Yield-to-maturity for a ZCB under a constant rate equals the rate. -/
lemma zcbFormula_yield_eq_rate {r t T : ℝ} (htT : t < T) :
    -Real.log (zcbFormula r t T) / (T - t) = r :=
  neg_log_constantRateFactor_div htT

/-- `∂_r B(t, T) = -(T - t) · B(t, T)`. Duration of a ZCB equals time-to-maturity. -/
lemma hasDerivAt_zcbFormula_r (t T : ℝ) (r : ℝ) :
    HasDerivAt (fun r' ↦ zcbFormula r' t T) (-(T - t) * zcbFormula r t T) r := by
  unfold zcbFormula constantRateFactor
  have h_lin : HasDerivAt (fun r' : ℝ ↦ -(r' * (T - t))) (-(T - t)) r := by
    have h := (hasDerivAt_id r).mul_const (T - t)
    rw [one_mul] at h
    exact h.neg
  have h := h_lin.exp
  convert h using 1
  ring

/-- ZCB Macaulay duration equals time-to-maturity: `-∂_r B / B = T - t`. -/
lemma zcbFormula_duration_eq_time_to_maturity (t T r : ℝ) :
    -deriv (fun r' ↦ zcbFormula r' t T) r / zcbFormula r t T = T - t := by
  have h_ne : zcbFormula r t T ≠ 0 := (zcbFormula_pos r t T).ne'
  rw [(hasDerivAt_zcbFormula_r t T r).deriv]
  field_simp

/-- The r-derivative of the duration formula `-(T - t) · B` is `(T - t)² · B`. The second
derivative of the price itself is `hasDerivAt_deriv_zcbFormula_r`. -/
private lemma hasDerivAt_zcbFormula_r_r (t T : ℝ) (r : ℝ) :
    HasDerivAt (fun r' ↦ -(T - t) * zcbFormula r' t T) ((T - t)^2 * zcbFormula r t T) r := by
  have h := (hasDerivAt_zcbFormula_r t T r).const_mul (-(T - t))
  rw [show (T - t) ^ 2 * zcbFormula r t T = -(T - t) * (-(T - t) * zcbFormula r t T) from by ring]
  exact h

/-- `∂²_r B(t, T) = (T - t)² · B(t, T)`, for the price itself: `∂_r B = -(T - t) · B` at every
rate (`hasDerivAt_zcbFormula_r`). -/
theorem hasDerivAt_deriv_zcbFormula_r (t T r : ℝ) :
    HasDerivAt (deriv fun r' ↦ zcbFormula r' t T) ((T - t) ^ 2 * zcbFormula r t T) r :=
  hasDerivAt_deriv_of_eventually (.of_forall (hasDerivAt_zcbFormula_r t T))
    (hasDerivAt_zcbFormula_r_r t T r)

/-- ZCB convexity = squared time-to-maturity: `∂²_r B / B = (T - t)²`. -/
lemma zcbFormula_convexity_eq_time_to_maturity_sq (t T r : ℝ) :
    deriv (deriv fun r' ↦ zcbFormula r' t T) r / zcbFormula r t T = (T - t)^2 := by
  have h_ne : zcbFormula r t T ≠ 0 := (zcbFormula_pos r t T).ne'
  rw [(hasDerivAt_deriv_zcbFormula_r t T r).deriv]
  field_simp

end MathFin

namespace Mathlib.Meta.Positivity
open Lean.Meta Qq

/-- Extension for the `positivity` tactic: a zero-coupon bond price `zcbFormula r t T` is positive.
-/
@[positivity MathFin.zcbFormula _ _ _]
meta def evalZcbFormula : PositivityExt where eval {u α} _ pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(MathFin.zcbFormula $r $t $T) =>
    assertInstancesCommute
    pure (.positive q(MathFin.zcbFormula_pos $r $t $T))
  | _, _, _ => throwError "not zcbFormula"

end Mathlib.Meta.Positivity
