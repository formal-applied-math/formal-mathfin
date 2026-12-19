/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Balance.Data
public import MathFinLib.Probability.Analysis.AlgebraicSeries.CutRecurrence.YanKernel

/-!
# Exponential representation of the balance kernel

The kernel `qKernel γ r f` splits into two shifted unit-negativeRootMagnitude series. Away from
  the two
apparent poles `r + γ = 0` and `r + γ = 1` it is a combination of two exponentials, and
in coordinates relative to the perpetual log level these match the two exponential terms of
`balanceSource`. `balanceEntire` packages the resulting function of `r`, which is entire.

## Main definitions

* `balanceEntire`: an entire function of `r` built from `qKernel` at the perpetual level.

## Main results

* `balanceEntire_analytic`: `balanceEntire k h` is analytic on `ℂ`.
* `balance_kernel_split`: `qKernel` as a combination of two unit-negativeRootMagnitude kernels,
  valid for all
  arguments.
* `balance_kernel`: the closed exponential form away from the two apparent poles.
* `balance_source_shift`: `balanceSource` in coordinates relative to the perpetual level.
* `balance_kernel_gap`: `qKernel` at `r = l - γ` equals a difference of values of
  `balanceSource`, for `l > 1`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

American put, kernel, exponential series, entire function, MSC 35R35, MSC 44A10, MSC 91G20,
JEL G13
-/

@[expose] public section

open MathFinLib.BlackScholes.AmericanPut.Stopping

namespace MathFinLib.BlackScholes.AmericanPut.Hyper
noncomputable section

/-- The entire function
`exp ((r + γ) log s) / β - qKernel γ r (-log s)` of `r`, with `s = floorBoundary k h`,
`β = perpetualExponent k h` and `γ = negativeRootMagnitude k h`. -/
def balanceEntire (k h : ℝ) (r : ℂ) : ℂ :=
  Complex.exp ((r + negativeRootMagnitude k h) * (Real.log (floorBoundary k h) : ℂ)) /
    (perpetualExponent k h : ℂ) -
    qKernel (negativeRootMagnitude k h) r (-(Real.log (floorBoundary k h) : ℂ))

theorem balanceEntire_analytic (k h : ℝ) :
    AnalyticOnNhd ℂ (balanceEntire k h) Set.univ := by
  have hq : AnalyticOnNhd ℂ
      (fun r => qKernel (negativeRootMagnitude k h) r (-(Real.log (floorBoundary k h) : ℂ)))
        Set.univ := by
    simpa [qRem] using qRem_analytic (negativeRootMagnitude k h) (-(Real.log (floorBoundary k h)
      : ℂ)) 0
  intro r hr
  have he : AnalyticAt ℂ
      (fun z => Complex.exp ((z + negativeRootMagnitude k h) * (Real.log (floorBoundary k h) :
        ℂ))) r :=
    ((analyticAt_id.add analyticAt_const).mul analyticAt_const).cexp
  exact he.div_const.sub (hq r hr)

/-- The split into unit-negativeRootMagnitude series is valid even at both apparent poles. -/
theorem balance_kernel_split (g r f : ℂ) :
    qKernel g r f = g * qKernel 1 (r+g-1) f - (g-1) * qKernel 1 (r+g-1-1) f := by
  unfold qKernel
  rw [← tsum_mul_left, ← tsum_mul_left, ← Summable.tsum_sub
    ((qKernel_summable 1 (r+g-1) f).mul_left g)
    ((qKernel_summable 1 (r+g-1-1) f).mul_left (g-1))]
  apply tsum_congr
  intro n
  simp only [recurrenceCoeff, weight, Nat.add_sub_cancel, sub_add_cancel, sub_self,
    one_mul, zero_mul, sub_zero]
  ring

theorem balance_kernel (g r f : ℂ) (h0 : r+g ≠ 0) (h1 : r+g-1 ≠ 0) :
    qKernel g r f = g/(r+g)*(1-Complex.exp (-(r+g)*f)) -
      (g-1)/(r+g-1)*(1-Complex.exp (-(r+g-1)*f)) := by
  rw [balance_kernel_split, yan_kernel _ _ h0, yan_kernel _ _ h1]
  ring

variable {k h l : ℝ}

theorem balance_beta_gamma (hk : 0 < k) (h : ℝ) :
    perpetualExponent k h * negativeRootMagnitude k h = k := by
  have he := (perpetualExponent_quadratic (h := h) hk.le)
  rw [show negativeRootMagnitude k h = perpetualExponent k h - (k - h - 1) by
    unfold negativeRootMagnitude perpetualExponent positiveRoot negativeRoot
    ring]
  linarith

theorem balance_floor_gamma (hk : 0 < k) (h : ℝ) :
    h * floorBoundary k h = perpetualExponent k h * (negativeRootMagnitude k h - 1) := by
  have hb := (perpetualExponent_pos (h := h) hk)
  have he : h = (negativeRootMagnitude k h - 1) * (1 + perpetualExponent k h) := by
    have hs : perpetualExponent k h - negativeRootMagnitude k h = k - h - 1 := by
      unfold perpetualExponent negativeRootMagnitude positiveRoot negativeRoot
      ring
    linarith [balance_beta_gamma hk h]
  rw [floorBoundary, ← mul_div_assoc, div_eq_iff (by positivity)]
  linear_combination perpetualExponent k h * he

/-- In coordinates relative to the perpetual floor, the two coefficients
are negativeRootMagnitude and negativeRootMagnitude minus one. -/
theorem balance_source_shift (hk : 0 < k) (h l x : ℝ) :
    Real.exp (l*Real.log (floorBoundary k h)) / perpetualExponent k h * balanceSource k h l x =
      negativeRootMagnitude k h / l * Real.exp (-l * (x - Real.log (floorBoundary k h))) -
      (negativeRootMagnitude k h - 1) / (l - 1) * Real.exp (-(l-1) * (x - Real.log (floorBoundary
        k h))) := by
  have hb := ((perpetualExponent_pos (h := h) hk)).ne'
  let d := Real.log (floorBoundary k h)
  have h₀ : Real.exp (l*d) * Real.exp (-l*x) = Real.exp (-l*(x-d)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h₁ : Real.exp (l*d) * Real.exp (-(l-1)*x) =
      floorBoundary k h * Real.exp (-(l-1)*(x-d)) := by
    rw [← Real.exp_add, show l*d + -(l-1)*x = d + -(l-1)*(x-d) by ring,
      Real.exp_add, show Real.exp d = floorBoundary k h from Real.exp_log (floor_pos hk h)]
  calc
    _ = (k / perpetualExponent k h) / l * (Real.exp (l*d) * Real.exp (-l*x)) -
        h / perpetualExponent k h / (l-1) * (Real.exp (l*d) * Real.exp (-(l-1)*x)) := by
          unfold balanceSource d
          ring
    _ = (k / perpetualExponent k h) / l * Real.exp (-l*(x-d)) -
        (h * floorBoundary k h / perpetualExponent k h) / (l-1) * Real.exp (-(l-1)*(x-d)) := by
          rw [h₀,h₁]
          ring
    _ = _ := by
      rw [balance_floor_gamma hk h, mul_div_cancel_left₀ _ hb,
        show k / perpetualExponent k h = negativeRootMagnitude k h by
          rw [div_eq_iff hb, mul_comm, balance_beta_gamma hk h]]

theorem balance_kernel_gap (hk : 0 < k) (h : ℝ) (hl : 1 < l) (x : ℝ) :
    qKernel (negativeRootMagnitude k h) ((l : ℂ) - (negativeRootMagnitude k h : ℂ))
      ((x - Real.log (floorBoundary k h) : ℝ) : ℂ) =
      ((Real.exp (l*Real.log (floorBoundary k h)) / perpetualExponent k h *
        (balanceSource k h l (Real.log (floorBoundary k h)) - balanceSource k h l x) : ℝ) :
          ℂ) := by
  have h0 : (l : ℂ) - negativeRootMagnitude k h + negativeRootMagnitude k h ≠ 0 := by
    rw [sub_add_cancel]
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  have h1 : (l : ℂ) - negativeRootMagnitude k h + negativeRootMagnitude k h - 1 ≠ 0 := by
    rw [sub_add_cancel, sub_ne_zero]
    exact_mod_cast hl.ne'
  rw [mul_sub, balance_kernel _ _ _ h0 h1, sub_add_cancel,
    balance_source_shift hk h l, balance_source_shift hk h l]
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
  push_cast
  ring

end
end MathFinLib.BlackScholes.AmericanPut.Hyper
