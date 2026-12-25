/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.Stopping.Regularity.PositiveExerciseBoundary

/-!
# Conjugating the gap to the perpetual put

The deficit `exp (m (x - d)) (P∞ x - P x t)` compares the canonical put price `P` with the
stationary put tail `P∞ = stationaryPutTail m d`. When `m` solves
`k + (k - h - 1) m - m² = 0`, multiplication by `exp (m (x - d))` removes the killing term: in
the continuation region the deficit solves a heat equation with drift `k - h - 1 - 2 m` and no
zeroth-order term. Under the perpetual-put conditions on `m` and `d` it is nonnegative for all
`t ≥ 0`.

## Main definitions

* `deficit k h m d x t`: the conjugated gap `exp (m (x - d)) (P∞ x - P x t)`.

## Main results

* `deficit_continuous`: the deficit is jointly continuous.
* `deficit_nonneg`: for `k > 0`, `h ≥ 0`, `m > 0` with `k + (k - h - 1) m - m² = 0`, `d < 0`
  with `exp d = m / (1 + m)`, and `t ≥ 0`, the deficit is nonnegative.
* `deficit_smooth`: the deficit is `C²` at each point of the continuation region.
* `deficit_eq`: the deficit equals `(1 - exp d) - exp (m (x - d)) P x t`.
* `deficit_pde`: in the continuation region, `∂ₜ D = ∂ₓₓ D + (k - h - 1 - 2 m) ∂ₓ D`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]
## Tags

American put, perpetual put, free boundary, heat equation, MSC 35R35, MSC 35K10, MSC 91G20,
JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper

open Stopping

/-- The gap between the stationary put tail and the canonical put price, multiplied by
`exp (m (x - d))`. -/
noncomputable def deficit (k h m d x t : ℝ) :=
  Real.exp (m*(x-d)) * (stationaryPutTail m d x - canonicalPrice k h x t.toNNReal)

theorem deficit_continuous {k h m d : ℝ} (hk : 0 < k) :
    Continuous (fun z : ℝ × ℝ => deficit k h m d z.1 z.2) := by
  unfold deficit stationaryPutTail
  exact Continuous.mul (by fun_prop)
    (Continuous.sub (by fun_prop) (canonicalPrice_clamped_continuous hk.le))

theorem deficit_nonneg {k h m d x t : ℝ} (hk : 0 < k) (hh : 0 ≤ h) (hm : 0 < m)
    (he : k+(k-h-1)*m-m^2=0) (hd0 : d < 0) (hd : Real.exp d = m/(1+m)) (ht : 0 ≤ t) :
    0 ≤ deficit k h m d x t := by
  apply mul_nonneg (Real.exp_pos _).le
  exact sub_nonneg.mpr ((canonicalPrice_le_stationaryPutCap hk hh hm hd0 hd he.ge x ht).trans
    (stationaryPutCap_le_tail hm hd x))

theorem deficit_smooth {k h m d x t : ℝ} (hk : 0 < k)
    (hz : (x,t) ∈ canonicalContinuationRegion k h) :
    ContDiffAt ℝ 2 (fun z : ℝ × ℝ => deficit k h m d z.1 z.2) (x,t) := by
  have hp : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => canonicalPrice k h z.1 z.2.toNNReal) (x,t) :=
    (canonicalPrice_contDiffAt hk.le hz).of_le (WithTop.coe_le_coe.mpr le_top)
  unfold deficit stationaryPutTail
  exact ContDiffAt.mul (by fun_prop) (ContDiffAt.sub (by fun_prop) hp)

theorem deficit_eq (k h m d x t : ℝ) :
    deficit k h m d x t = (1-Real.exp d) - Real.exp (m*(x-d))*canonicalPrice k h x t.toNNReal := by
  unfold deficit stationaryPutTail
  rw [mul_sub, mul_left_comm, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]

theorem deficit_pde {k h m d x t : ℝ} (hk : 0 < k) (he : k+(k-h-1)*m-m^2=0)
    (hz : (x,t) ∈ canonicalContinuationRegion k h) :
    deriv (deficit k h m d x) t = deriv (deriv (fun y => deficit k h m d y t)) x +
      (k-h-1-2*m) * deriv (fun y => deficit k h m d y t) x := by
  have second_product {E P : ℝ → ℝ} {x : ℝ}
      (hE : ContDiffAt ℝ 2 E x) (hP : ContDiffAt ℝ 2 P x) :
      deriv (deriv (fun y => E y * P y)) x =
        E x * deriv (deriv P) x + 2 * deriv E x * deriv P x + deriv (deriv E) x * P x := by
    have h := iteratedDeriv_fun_mul (n := 2) hE hP
    simpa [Finset.sum_range_succ, iteratedDeriv_succ, Nat.choose] using h
  let E (y : ℝ) := Real.exp (m*(y-d))
  let P (y : ℝ) := canonicalPrice k h y t.toNNReal
  have hE : ContDiffAt ℝ 2 E x := by unfold E; fun_prop
  have hP : ContDiffAt ℝ 2 P x :=
    ((canonicalPrice_contDiffAt hk.le hz).of_le (WithTop.coe_le_coe.mpr le_top)).comp
      (f := fun y : ℝ => (y,t)) x (by fun_prop)
  have hd : deriv E = fun y => m * E y := by
    ext y
    simpa [E, mul_comm] using (((hasDerivAt_id' y).sub_const d).const_mul m).exp.deriv
  have hpde := canonicalPrice_pricingOperator hk.le hz
  unfold pricingOperator at hpde
  dsimp only at hpde
  rw [show deficit k h m d x = (fun s => (1-Real.exp d) - E x*canonicalPrice k h x s.toNNReal)
        from funext (deficit_eq k h m d x),
    show (fun y => deficit k h m d y t) = (fun y => (1-Real.exp d) - E y * P y)
        from funext (fun y => deficit_eq k h m d y t)]
  simp only [deriv_const_sub', deriv.fun_neg']
  rw [deriv_const_mul_field, second_product hE hP,
      deriv_fun_mul (hE.differentiableAt (by norm_num)) (hP.differentiableAt (by norm_num))]
  rw [hd, deriv_const_mul_field, hd]
  unfold P
  linear_combination -E x * hpde + (E x * canonicalPrice k h x t.toNNReal) * he

end MathFinLib.BlackScholes.AmericanPut.Hyper
