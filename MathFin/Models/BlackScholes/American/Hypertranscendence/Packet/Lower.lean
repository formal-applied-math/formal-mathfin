/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Packet.Data
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Foundation.TraceLaw
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Balance.CanonicalMaster
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Edge.Put

/-!
# Continuation from below the rate cut

Rotation by `i` takes the principal square root of `z` minus the first threshold to the
lower-bank continuation `lowerRate`. At each center `n * speed k h ^ 2`, `n ≥ 2`, this choice
gives the positive imaginary root `canonicalRoot n` used by the cut recurrence.

## Main definitions

* `lowerRate k h z`: `-speed k h + i √(z - speed k h ^ 2)`.
* `rhs k h n z`: the right-hand side of the transform identity on the `n`-th band.

## Main results

* `lower_eq`: `lowerRate` agrees with `principalRate` in the lower half-plane.
* `lower_analytic`: `lowerRate k h` is analytic at real points above `speed k h ^ 2`.
* `lower_center`: the value of `lowerRate` at `n * speed k h ^ 2` for `n ≥ 2`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

analytic continuation, square-root branch, Laplace transform, exercise boundary,
MSC 44A10, MSC 35R35, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper.Packet
open Set
open scoped ComplexOrder
noncomputable section

/-- The continuation `-speed k h + i √(z - speed k h ^ 2)` of the principal rate from below the
cut. -/
def lowerRate (k h : ℝ) (z : ℂ) : ℂ :=
  -(speed k h : ℂ) + Complex.I * Complex.sqrt (z - (speed k h : ℂ)^2)

private theorem sqrt_rotate {w : ℂ} (hw : w.im < 0) :
    Complex.I * Complex.sqrt w = Complex.sqrt (-w) := by
  have hne : w ≠ 0 := by
    intro he
    rw [he,Complex.zero_im] at hw
    exact lt_irrefl _ hw
  have hlog : Complex.log (-w)/2 = (Real.pi : ℂ)/2 * Complex.I + Complex.log w/2 := by
    unfold Complex.log
    rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg hw,norm_neg,Complex.ofReal_add]
    ring
  rw [sqrt_eq_exp hne,sqrt_eq_exp (neg_ne_zero.mpr hne),hlog,
    Complex.exp_add,Complex.exp_pi_div_two_mul_I]

theorem lower_eq (k h : ℝ) {z : ℂ} (hz : z.im < 0) :
    lowerRate k h z = principalRate k h z := by
  have him : (z - (speed k h : ℂ)^2).im < 0 := by
    rw [← Complex.ofReal_pow,Complex.sub_im,Complex.ofReal_im,sub_zero]
    exact hz
  rw [lowerRate,sqrt_rotate him,neg_sub,principalRate]

theorem lower_analytic (k h : ℝ) {x : ℝ} (hx : speed k h ^ 2 < x) :
    AnalyticAt ℂ (lowerRate k h) (x:ℂ) := by
  have hslit : (x:ℂ) - (speed k h : ℂ)^2 ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    rw [Complex.sub_re, ← Complex.ofReal_pow, Complex.ofReal_re,Complex.ofReal_re]
    exact sub_pos.mpr hx
  have hs : AnalyticAt ℂ (fun z : ℂ => z - (speed k h : ℂ)^2) (x:ℂ) :=
    analyticAt_id.sub analyticAt_const
  exact analyticAt_const.add (analyticAt_const.mul (hs.cpow analyticAt_const hslit))

theorem lower_center {k h : ℝ} (hk : 0 < k) {n : ℕ} (hn : 2 ≤ n) :
    lowerRate k h (((n:ℝ)*speed k h ^ 2):ℝ) =
      -(speed k h:ℂ) + speed k h * canonicalRoot n := by
  cases n with
  | zero => omega
  | succ j =>
    have he : ((j+1 : ℕ):ℝ)*speed k h ^ 2 - speed k h ^ 2 = (j:ℝ) * speed k h ^ 2 := by
      push_cast
      ring
    have hn0 : 0 ≤ (j:ℝ) * speed k h ^ 2 := by positivity
    rw [lowerRate,← Complex.ofReal_pow, ← Complex.ofReal_sub,he,
      Complex.sqrt_of_nonneg (by exact_mod_cast hn0),Complex.ofReal_re,
      Real.sqrt_mul (Nat.cast_nonneg j), Real.sqrt_sq (speed_pos hk h).le,
      Complex.ofReal_mul,canonicalRoot]
    ring

/-- The right-hand side `balanceEntire k h r / z - remainderTransform k h (negativeRootMagnitude
  k h) n r z`,
with `r = lowerRate k h z`, of the transform identity on the `n`-th band. -/
def rhs (k h : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  balanceEntire k h (lowerRate k h z) / z -
    remainderTransform k h (negativeRootMagnitude k h) n (lowerRate k h z) z

end
end MathFin.BlackScholes.AmericanPut.Hyper.Packet
