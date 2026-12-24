/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Smooth powers of the positive part

Itô's formula asks for functions of class `C²`. An upper bound of a process `X` comes from a
function that vanishes on the negative half-line, such as a power of the positive part `x⁺`. The
powers from the cube on are of class `C²`. The square is not; it has the smooth majorant
`((x + √(x² + ε²)) / 2)²`, which tends to it as `ε` tends to `0`.

## Main results

* `hasDerivAt_max_zero_pow`, `deriv_max_zero_pow`, `deriv_deriv_max_zero_pow`,
  `contDiff_two_max_zero_pow`: the powers of the positive part and their derivatives.
* `exists_contDiff_max_zero_sq_le`: a smooth majorant of the squared positive part, with the bounds
  of its derivatives.

## Tags

positive part, smooth approximation, energy estimate, MSC 26A24, MSC 60H05
-/

@[expose] public section

open Filter Topology Set

namespace MathFinLib

/-- The powers of the positive part from the square on are differentiable. -/
theorem hasDerivAt_max_zero_pow (n : ℕ) (x : ℝ) :
    HasDerivAt (fun x : ℝ ↦ max x 0 ^ (n + 2)) ((n + 2) * max x 0 ^ (n + 1)) x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [max_eq_right h.le, zero_pow (Nat.succ_ne_zero n), mul_zero]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h] with y hy
    rw [max_eq_right hy.le, zero_pow (by simp)]
  · rw [max_self, zero_pow (Nat.succ_ne_zero n), mul_zero, hasDerivAt_iff_isLittleO]
    simp only [max_self, sub_zero, smul_zero, zero_pow (Nat.succ_ne_zero (n + 1))]
    refine Asymptotics.IsBigO.trans_isLittleO (g := fun y : ℝ ↦ y ^ (n + 2)) ?_ ?_
    · refine Asymptotics.isBigO_of_le _ fun y ↦ ?_
      rw [norm_pow, norm_pow]
      gcongr
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self y) (abs_nonneg y)
    · simpa using Asymptotics.isLittleO_pow_id (𝕜 := ℝ) (n := n + 2) (by omega)
  · rw [max_eq_left h.le]
    have h1 := hasDerivAt_pow (n + 2) x
    refine (h1.congr_of_eventuallyEq ?_).congr_deriv (by push_cast; rfl)
    filter_upwards [lt_mem_nhds h] with y hy
    rw [max_eq_left hy.le]

/-- The derivative of a power of the positive part. -/
theorem deriv_max_zero_pow (n : ℕ) : deriv (fun x : ℝ ↦ max x 0 ^ (n + 2))
    = fun x : ℝ ↦ (n + 2 : ℝ) * max x 0 ^ (n + 1) :=
  funext fun x ↦ (hasDerivAt_max_zero_pow n x).deriv

/-- The second derivative of a power of the positive part, from the cube on. -/
theorem deriv_deriv_max_zero_pow (n : ℕ) : deriv (deriv fun x : ℝ ↦ max x 0 ^ (n + 3))
    = fun x : ℝ ↦ (n + 3 : ℝ) * ((n + 2) * max x 0 ^ (n + 1)) := by
  rw [deriv_max_zero_pow (n + 1)]
  ext x
  have h := (hasDerivAt_max_zero_pow n x).const_mul ((n + 1 : ℕ) + 2 : ℝ)
  rw [h.deriv]
  push_cast
  ring

/-- The powers of the positive part from the cube on are of class `C²`. -/
theorem contDiff_two_max_zero_pow (n : ℕ) : ContDiff ℝ 2 fun x : ℝ ↦ max x 0 ^ (n + 3) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_max_zero_pow (n + 1) x).differentiableAt, by simp, ?_⟩
  rw [contDiff_one_iff_deriv]
  constructor
  · rw [deriv_max_zero_pow (n + 1)]
    exact fun x ↦ ((hasDerivAt_max_zero_pow n x).const_mul _).differentiableAt
  · rw [deriv_deriv_max_zero_pow]
    fun_prop

/-- **A smooth majorant of `(x⁺)²`.** For `0 < ε ≤ 1` some function `ψ` of class `C²` satisfies
`(x⁺)² ≤ ψ x ≤ 3 (1 + x²)`, and `ψ x ≤ ε²` for `x ≤ 0`. Its first derivative is between `0` and
`3 (1 + |x|)`, its second between `0` and `3`. The last clause is the bound that Gronwall's
inequality needs in an energy estimate: a first-order term `ψ' K (|x| + z)` is at most a multiple of
`ψ` plus half of the second-order term `ψ'' z²`. -/
theorem exists_contDiff_max_zero_sq_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ 2 ψ ∧ (∀ x, 0 ≤ ψ x) ∧ (∀ x, ψ x ≤ 3 * (1 + x ^ 2)) ∧
      (∀ x, |deriv ψ x| ≤ 3 * (1 + |x|)) ∧ (∀ x, |deriv (deriv ψ) x| ≤ 3) ∧
      (∀ x, 0 ≤ deriv ψ x) ∧ (∀ x, 0 ≤ deriv (deriv ψ) x) ∧ (∀ x ≤ 0, ψ x ≤ ε ^ 2) ∧
      (∀ x, max x 0 ^ 2 ≤ ψ x) ∧
      ∀ K x z : ℝ, 0 ≤ K → 0 ≤ z → deriv ψ x * (K * (|x| + z))
        ≤ (2 * K + K ^ 2) * ψ x + 1 / 2 * (deriv (deriv ψ) x * z ^ 2) := by
  let s (x : ℝ) : ℝ := √(x ^ 2 + ε ^ 2)
  have hpos (x : ℝ) : 0 < x ^ 2 + ε ^ 2 := by positivity
  have hs (x : ℝ) : 0 < s x := Real.sqrt_pos.2 (hpos x)
  have hs2 (x : ℝ) : s x ^ 2 = x ^ 2 + ε ^ 2 := Real.sq_sqrt (hpos x).le
  have hxs (x : ℝ) : |x| ≤ s x := Real.abs_le_sqrt (by nlinarith)
  have hsx (x : ℝ) : s x ≤ |x| + ε := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [sq_abs x, mul_nonneg (abs_nonneg x) hε.le]
  have hsd (x : ℝ) : HasDerivAt s (x / s x) x := by
    have h := ((hasDerivAt_pow 2 x).add_const (ε ^ 2)).sqrt (hpos x).ne'
    convert! h using 1
    simp only [s]
    field_simp
    norm_num
    ring
  -- `u = x / s` is the slope of `s`, and `p = (1 + u) / 2 · (x + s)`
  let u (x : ℝ) : ℝ := x / s x
  have hu (x : ℝ) : |u x| ≤ 1 := by
    rw [abs_div, abs_of_pos (hs x), div_le_one (hs x)]
    exact hxs x
  have hus (x : ℝ) : u x * s x = x := div_mul_cancel₀ _ (hs x).ne'
  have hud (x : ℝ) : HasDerivAt u (ε ^ 2 / s x ^ 3) x := by
    have h := (hasDerivAt_id x).div (hsd x) (hs x).ne'
    convert! h using 1
    have := (hs x).ne'
    simp only [id]
    field_simp
    rw [hs2]
    ring
  let ψ (x : ℝ) : ℝ := ((x + s x) / 2) ^ 2
  have hψd (x : ℝ) : HasDerivAt ψ ((x + s x) / 2 * (1 + u x)) x := by
    have h := (((hasDerivAt_id x).add (hsd x)).div_const 2).pow 2
    convert! h using 1
    simp [u]
    ring
  have hψ1 : deriv ψ = fun x ↦ (x + s x) / 2 * (1 + u x) := funext fun x ↦ (hψd x).deriv
  have hψd2 (x : ℝ) : HasDerivAt (deriv ψ)
      ((1 + u x) ^ 2 / 2 + (x + s x) / 2 * (ε ^ 2 / s x ^ 3)) x := by
    rw [hψ1]
    have h := (((hasDerivAt_id x).add (hsd x)).div_const 2).mul ((hud x).const_add 1)
    convert! h using 1
    simp [u]
    ring
  have hψ2 : deriv (deriv ψ) = fun x ↦ (1 + u x) ^ 2 / 2 + (x + s x) / 2 * (ε ^ 2 / s x ^ 3) :=
    funext fun x ↦ (hψd2 x).deriv
  have hp (x : ℝ) : 0 ≤ (x + s x) / 2 := by linarith [neg_abs_le x, hxs x]
  have hu0 (x : ℝ) : 0 ≤ 1 + u x := by linarith [neg_abs_le (u x), hu x]
  have hu2 (x : ℝ) : 1 + u x ≤ 2 := by linarith [le_abs_self (u x), hu x]
  have hq (x : ℝ) : 0 ≤ (x + s x) / 2 * (ε ^ 2 / s x ^ 3) :=
    mul_nonneg (hp x) (div_nonneg (sq_nonneg _) (pow_pos (hs x) 3).le)
  have hp1 (x : ℝ) : (x + s x) / 2 ≤ |x| + ε / 2 := by linarith [le_abs_self x, hsx x]
  refine ⟨ψ, ?_, fun x ↦ sq_nonneg _, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_,
    fun x ↦ ?_, fun x hx ↦ ?_, fun x ↦ ?_, fun K x z hK hz ↦ ?_⟩
  · have : ContDiff ℝ 2 s := by
      refine ContDiff.sqrt (by fun_prop) fun x ↦ (hpos x).ne'
    fun_prop
  · have h1 : ψ x ≤ (|x| + ε / 2) ^ 2 := pow_le_pow_left₀ (hp x) (hp1 x) 2
    nlinarith [sq_abs x, abs_nonneg x, sq_nonneg (|x| - 1 / 2)]
  · rw [hψ1, abs_of_nonneg (mul_nonneg (hp x) (hu0 x))]
    calc (x + s x) / 2 * (1 + u x) ≤ (|x| + ε / 2) * 2 :=
          mul_le_mul (hp1 x) (hu2 x) (hu0 x) (by positivity)
      _ ≤ _ := by linarith [abs_nonneg x]
  · rw [hψ2]
    dsimp only
    rw [abs_of_nonneg (add_nonneg (by positivity) (hq x))]
    have h1 : (1 + u x) ^ 2 / 2 ≤ 2 := by nlinarith [hu0 x, hu2 x]
    have h2 : (x + s x) / 2 * (ε ^ 2 / s x ^ 3) ≤ 1 := by
      have h3 : (x + s x) / 2 ≤ s x := by linarith [le_abs_self x, hxs x]
      have h4 : ε ^ 2 ≤ s x ^ 2 := by nlinarith [hs2 x, sq_nonneg x]
      rw [mul_div_assoc', div_le_one (pow_pos (hs x) 3)]
      calc (x + s x) / 2 * ε ^ 2 ≤ s x * s x ^ 2 := by
            gcongr
        _ = s x ^ 3 := by ring
    linarith
  · rw [hψ1]
    exact mul_nonneg (hp x) (hu0 x)
  · rw [hψ2]
    exact add_nonneg (by positivity) (hq x)
  · refine pow_le_pow_left₀ (hp x) ?_ 2
    have := hsx x
    rw [abs_of_nonpos hx] at this
    linarith
  · refine pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ (hp x)) 2
    linarith [le_abs_self x, hxs x]
  · -- with `1 + u = 2 p / s`, where `p = (x + s) / 2`
    have h1 : 1 + u x = 2 * ((x + s x) / 2) / s x := by
      rw [eq_div_iff (hs x).ne', add_mul, hus]
      ring
    rw [hψ2, hψ1]
    dsimp only [ψ]
    set p := (x + s x) / 2 with hpdef
    have h2 : p * (1 + u x) * (K * (|x| + z))
        ≤ 2 * K * p ^ 2 + (2 * K * p ^ 2 * (z / s x)) := by
      have h3 : |x| / s x ≤ 1 := (div_le_one (hs x)).2 (hxs x)
      calc p * (1 + u x) * (K * (|x| + z))
          = 2 * K * p ^ 2 * (|x| / s x) + 2 * K * p ^ 2 * (z / s x) := by
            rw [h1]
            field_simp
        _ ≤ 2 * K * p ^ 2 * 1 + 2 * K * p ^ 2 * (z / s x) := by gcongr
        _ = _ := by ring
    have h4 : (1 + u x) ^ 2 / 2 * z ^ 2 = 2 * p ^ 2 * (z / s x) ^ 2 := by
      rw [h1]
      field_simp
    have h5 : 0 ≤ p * (ε ^ 2 / s x ^ 3) * z ^ 2 := mul_nonneg (hq x) (sq_nonneg z)
    nlinarith [mul_nonneg (sq_nonneg p) (sq_nonneg (z / s x - K))]

end MathFinLib
