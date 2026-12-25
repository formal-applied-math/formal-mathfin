/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin, axknxla, Yang Ye
-/
module

public import MathFinLib.Models.BlackScholes.American.Stopping.Classical.SmoothPricingComparison
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Topology.Sheaves.Presheaf

public import MathFinLib.Probability.Analysis.QuadraticRoots

/-! # A stationary payoff-matching upper barrier

The cap is a supersolution. Its exponential branch is tangent to the payoff at `d` and is an
upper support even at the join. With `m` the positive root of `m² + (h + 1 − k) m − k = 0`
(`perpetualExponent`) and `exp d = m / (1 + m)` (`perpetualJoin`) it is the perpetual put value,
`canonicalPerpetualPrice_eq` in `Perpetual/PerpetualPut.lean`.

## Main definitions

* `stationaryPutTail`: the exponential branch `(1 - exp d) * exp (-m*(x-d))`, taking the value
  `1 - exp d` at `x = d`.
* `stationaryPutCap`: the intrinsic value `1 - exp x` below the join `d`, and
  `stationaryPutTail m d` above it.
* `perpetualExponent k h`: the positive root `m` of `m² + (h + 1 − k) m − k = 0`.
* `perpetualJoin k h`: the join `d = log (m / (1 + m))` for that root.

## Main results

* `stationaryPutTail_at_join`, `stationaryPutCap_continuous`: the tail equals `1 - exp d` at the
  join, and the cap is continuous.
* `stationaryPutTail_ge_intrinsic`, `stationaryPutCap_le_tail`: for `m > 0` and
  `exp d = m/(1+m)`, the tail dominates the intrinsic value and the cap is below the tail;
  `stationaryPutTail_gt_intrinsic`: strictly so off the join.
* `join_neg`: `m > 0` and `exp d = m/(1+m)` give `d < 0`.
* `stationaryPutCap_ge_payoff`, `stationaryPutCap_nonneg`: for `m > 0` and `exp d = m/(1+m)`, the
  cap dominates the payoff and is nonnegative.
* `stationaryPutTail_pricingOperator`: the pricing operator applied to the tail is
  `k + (k-h-1) m - m²` times the tail.
* `stationaryPutCap_hasDerivAt_join`: for `m > 0` and `exp d = m/(1+m)` the cap is
  differentiable at the join with slope `−e^d`, that of the intrinsic value (smooth pasting).
* `stationaryPutCap_ode`: above the join the cap solves `u'' + (k − h − 1) u' − k u = 0` when
  `k + (k-h-1) m - m² = 0`.
* `stationaryPutCap_upper_support`: under `0 ≤ k`, `0 ≤ h`, `m > 0`, `exp d = m/(1+m)` and
  `0 ≤ k + (k-h-1) m - m²`, for every `z` and `ε ≥ 0` there is a function `C²`
  at `z` that equals the cap plus `ε` at `z`, dominates it nearby, and has nonnegative pricing
  operator at `z`.
* `perpetualExponent_pos`, `perpetualExponent_quadratic`, `exp_perpetualJoin`,
  `perpetualJoin_neg`: for `0 < k` the root is positive, solves the quadratic, and its join is
  negative with `exp d = m/(1+m)`.
* `exists_stationaryPutCap_parameters`: for `0 < k`, there exist `m > 0`, `d < 0` with
  `exp d = m/(1+m)` and `0 ≤ k + (k-h-1) m - m²`; the root and its join are such parameters.

## Tags

stationary supersolution, payoff-matching barrier, perpetual put, upper barrier, smooth pasting,
MSC 35R35, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Stopping

open Set Filter Boundary
open scoped Topology ContDiff

/-- The exponential branch `(1-exp d) * exp (-m*(x-d))`, taking the value `1-exp d` at `x = d`. -/
noncomputable def stationaryPutTail (m d x : ℝ) : ℝ :=
  (1-Real.exp d)*Real.exp (-m*(x-d))

/-- The intrinsic value `1-exp x` below the join `d`, and `stationaryPutTail m d` above it. -/
noncomputable def stationaryPutCap (m d x : ℝ) : ℝ :=
  if x ≤ d then 1-Real.exp x else stationaryPutTail m d x

theorem stationaryPutTail_at_join (m d : ℝ) : stationaryPutTail m d d = 1-Real.exp d := by
  simp [stationaryPutTail]

theorem stationaryPutCap_continuous (m d : ℝ) : Continuous (stationaryPutCap m d) := by
  unfold stationaryPutCap
  apply Continuous.if_le (by fun_prop) (by unfold stationaryPutTail; fun_prop)
    continuous_id continuous_const
  intro x hx
  change x = d at hx
  simpa only [hx] using (stationaryPutTail_at_join m d).symm

theorem stationaryPutTail_ge_intrinsic {m d : ℝ} (hm : 0 < m)
    (hd : Real.exp d = m / (1 + m)) (x : ℝ) : 1-Real.exp x ≤ stationaryPutTail m d x := by
  have hd0 : 0 < 1+m := by linarith
  have hdx : Real.exp x = Real.exp d * Real.exp (x-d) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have he1 := Real.add_one_le_exp (-m*(x-d))
  have he2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x-d)) hm.le
  unfold stationaryPutTail
  rw [hdx,hd]
  apply (mul_le_mul_iff_left₀ hd0).mp
  field_simp
  simp only [neg_mul] at he1
  nlinarith

/-- Off the join the tail lies strictly above the intrinsic value. -/
theorem stationaryPutTail_gt_intrinsic {m d : ℝ} (hm : 0 < m)
    (hd : Real.exp d = m / (1 + m)) {x : ℝ} (hx : x ≠ d) :
    1 - Real.exp x < stationaryPutTail m d x := by
  have hd0 : 0 < 1 + m := by linarith
  have hdx : Real.exp x = Real.exp d * Real.exp (x - d) := by
    rw [← Real.exp_add]; congr 1; ring
  have he1 := Real.add_one_le_exp (-m * (x - d))
  have he2 := mul_lt_mul_of_pos_left (Real.add_one_lt_exp (sub_ne_zero.2 hx)) hm
  unfold stationaryPutTail
  rw [hdx, hd]
  apply (mul_lt_mul_iff_left₀ hd0).mp
  field_simp
  simp only [neg_mul] at he1
  nlinarith

theorem stationaryPutTail_nonneg {m d : ℝ} (hd : d < 0) (x : ℝ) :
    0 ≤ stationaryPutTail m d x := by
  exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr hd.le)) (Real.exp_pos _).le

/-- The join `d` with `exp d = m / (1 + m)` is negative. -/
theorem join_neg {m d : ℝ} (hm : 0 < m) (hd : Real.exp d = m / (1 + m)) : d < 0 :=
  Real.exp_lt_one_iff.mp (hd.trans_lt ((div_lt_one (by linarith)).mpr (by linarith)))

theorem stationaryPutCap_ge_payoff {m d : ℝ} (hm : 0 < m)
    (hd : Real.exp d = m / (1 + m)) (x : ℝ) : putPayoff x ≤ stationaryPutCap m d x := by
  have hd0 := join_neg hm hd
  unfold stationaryPutCap putPayoff
  split_ifs with hx
  · rw [max_eq_left (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (hx.trans hd0.le)))]
  · exact max_le (stationaryPutTail_ge_intrinsic hm hd x) (stationaryPutTail_nonneg hd0 x)

theorem stationaryPutCap_nonneg {m d : ℝ} (hm : 0 < m)
    (hd : Real.exp d = m / (1 + m)) (x : ℝ) : 0 ≤ stationaryPutCap m d x :=
  (le_max_right _ _).trans (stationaryPutCap_ge_payoff hm hd x)

theorem stationaryPutCap_le_tail {m d : ℝ} (hm : 0 < m)
    (hd : Real.exp d = m / (1 + m)) (x : ℝ) : stationaryPutCap m d x ≤ stationaryPutTail m d x := by
  unfold stationaryPutCap
  split_ifs
  · exact stationaryPutTail_ge_intrinsic hm hd x
  · rfl

theorem stationaryPutTail_hasDeriv (m d x : ℝ) :
    HasDerivAt (stationaryPutTail m d) (-m*stationaryPutTail m d x) x := by
  unfold stationaryPutTail
  convert! ((((hasDerivAt_id x).sub_const d).const_mul (-m)).exp.const_mul (1-Real.exp d)) using 1
  simp only [id_eq]
  ring

theorem stationaryPutTail_pricingOperator (m d k h : ℝ) (z : ℝ × ℝ) :
    pricingOperator k h (fun w => stationaryPutTail m d w.1) z =
      (k+(k-h-1)*m-m^2)*stationaryPutTail m d z.1 := by
  have hd : deriv (stationaryPutTail m d) = fun x => -m*stationaryPutTail m d x :=
    funext fun x => (stationaryPutTail_hasDeriv m d x).deriv
  unfold pricingOperator
  dsimp only
  rw [deriv_const,hd,deriv_const_mul_field,hd]
  ring

theorem intrinsic_pricingOperator (k h : ℝ) (z : ℝ × ℝ) :
    pricingOperator k h (fun w => 1-Real.exp w.1) z = k-h*Real.exp z.1 := by
  unfold pricingOperator
  simp only [deriv_const,deriv_const_sub',Real.deriv_exp,deriv.fun_neg']
  ring

theorem pricingOperator_add_constant (F : ℝ × ℝ → ℝ) (k h ε : ℝ) (z : ℝ × ℝ) :
    pricingOperator k h (fun w => F w+ε) z = pricingOperator k h F z+k*ε := by
  unfold pricingOperator
  simp only [deriv_add_const']
  ring

theorem stationaryPutCap_upper_support {k h m d : ℝ} (hk : 0 ≤ k)
    (hh : 0 ≤ h) (hm : 0 < m) (hd : Real.exp d = m / (1 + m))
    (hmQ : 0 ≤ k + (k - h - 1) * m - m ^ 2)
    {ε : ℝ} (hε : 0 ≤ ε) (z : ℝ × ℝ) :
    ∃ F : ℝ × ℝ → ℝ, ContDiffAt ℝ 2 F z ∧ F z = stationaryPutCap m d z.1+ε ∧
      (∀ᶠ w in 𝓝 z, stationaryPutCap m d w.1+ε ≤ F w) ∧
        0 ≤ pricingOperator k h F z := by
  by_cases hx : z.1 < d
  · refine ⟨fun w => (1-Real.exp w.1)+ε,by fun_prop,?_,?_,?_⟩
    · simp only [stationaryPutCap,ite_eq_left hx.le]
    · filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hx] with w hw
      simp only [stationaryPutCap,ite_eq_left (show w.1 ≤ d from hw.le),le_refl]
    · rw [pricingOperator_add_constant,intrinsic_pricingOperator]
      have hjoin : h * (m / (1 + m)) ≤ k - m := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 1 + m)]
        nlinarith only [hmQ]
      have hspot := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx.le) hh
      rw [hd] at hspot
      linarith [mul_nonneg hk hε]
  · refine ⟨fun w => stationaryPutTail m d w.1+ε,?_,?_,?_,?_⟩
    · unfold stationaryPutTail
      fun_prop
    · by_cases he : z.1 = d
      · simp only [stationaryPutCap,he,le_refl,ite_true,stationaryPutTail_at_join]
      · simp only [stationaryPutCap,
          ite_eq_right (not_le.mpr (lt_of_le_of_ne (le_of_not_gt hx) (Ne.symm he)))]
    · exact Filter.Eventually.of_forall (fun w => by
        dsimp only
        linarith [stationaryPutCap_le_tail hm hd w.1])
    · rw [pricingOperator_add_constant,stationaryPutTail_pricingOperator]
      exact add_nonneg (mul_nonneg hmQ (stationaryPutTail_nonneg (join_neg hm hd) z.1))
        (mul_nonneg hk hε)

/-- **Smooth pasting of the cap.** When `exp d = m / (1 + m)` the cap is differentiable at the
join, with the slope `−e^d` of the intrinsic value `1 − eˣ`. -/
theorem stationaryPutCap_hasDerivAt_join {m d : ℝ} (hd : Real.exp d = m / (1 + m))
    (hm : 0 < m) : HasDerivAt (stationaryPutCap m d) (-Real.exp d) d := by
  have hl : HasDerivWithinAt (stationaryPutCap m d) (-Real.exp d) (Iic d) d :=
    ((Real.hasDerivAt_exp d).const_sub 1).hasDerivWithinAt.congr
      (fun x hx ↦ by simp [stationaryPutCap, mem_Iic.1 hx]) (by simp [stationaryPutCap])
  have hr : HasDerivWithinAt (stationaryPutCap m d) (-Real.exp d) (Ici d) d := by
    refine ((stationaryPutTail_hasDeriv m d d).congr_deriv ?_).hasDerivWithinAt.congr
      (fun x hx ↦ ?_) ?_
    · rw [stationaryPutTail_at_join, hd]
      field_simp
      ring
    · rcases (mem_Ici.1 hx).eq_or_lt with rfl | hx
      · simp [stationaryPutCap, stationaryPutTail_at_join]
      · simp [stationaryPutCap, not_le.2 hx]
    · simp [stationaryPutCap, stationaryPutTail_at_join]
  simpa [Iic_union_Ici] using hl.union hr

/-- Above the join the cap solves the stationary equation `u'' + (k − h − 1) u' − k u = 0` when `m`
solves the quadratic `k + (k − h − 1) m − m² = 0`. -/
theorem stationaryPutCap_ode {m d k h : ℝ} (hq : k + (k - h - 1) * m - m ^ 2 = 0) {x : ℝ}
    (hx : d < x) :
    deriv (deriv (stationaryPutCap m d)) x + (k - h - 1) * deriv (stationaryPutCap m d) x -
      k * stationaryPutCap m d x = 0 := by
  have heq : stationaryPutCap m d =ᶠ[𝓝 x] stationaryPutTail m d :=
    eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ by
      simp [stationaryPutCap, not_le.2 (mem_Ioi.1 hy)]
  have hD : deriv (stationaryPutTail m d) = fun y ↦ -m * stationaryPutTail m d y :=
    funext fun y ↦ (stationaryPutTail_hasDeriv m d y).deriv
  rw [heq.deriv.deriv_eq, heq.deriv_eq, heq.eq_of_nhds, hD,
    deriv_const_mul_field, hD]
  linear_combination (-stationaryPutTail m d x) * hq

/-! ### The perpetual exponent -/

/-- The positive root `m` of `m² + (h + 1 − k) m − k = 0`. -/
noncomputable def perpetualExponent (k h : ℝ) : ℝ :=
  positiveRoot (h + 1 - k) k

/-- The join `d = log (m / (1 + m))` of the stationary cap for the root `m`. -/
noncomputable def perpetualJoin (k h : ℝ) : ℝ :=
  Real.log (perpetualExponent k h / (1 + perpetualExponent k h))

theorem perpetualExponent_pos {k h : ℝ} (hk : 0 < k) : 0 < perpetualExponent k h :=
  (roots_signs (β := h + 1 - k) hk).1

theorem perpetualExponent_quadratic {k h : ℝ} (hk : 0 ≤ k) :
    k + (k - h - 1) * perpetualExponent k h - perpetualExponent k h ^ 2 = 0 := by
  have hroot := (roots_equations (β := h + 1 - k) hk).1
  unfold perpetualExponent
  nlinarith only [hroot]

theorem exp_perpetualJoin {k h : ℝ} (hk : 0 < k) :
    Real.exp (perpetualJoin k h) = perpetualExponent k h / (1 + perpetualExponent k h) :=
  Real.exp_log (by have := perpetualExponent_pos (h := h) hk; positivity)

theorem perpetualJoin_neg {k h : ℝ} (hk : 0 < k) : perpetualJoin k h < 0 :=
  join_neg (perpetualExponent_pos hk) (exp_perpetualJoin hk)

/-- **Parameters of a supersolution.** The positive root of the quadratic and its join satisfy
the hypotheses of `stationaryPutCap_upper_support`, with equality in the quadratic. -/
theorem exists_stationaryPutCap_parameters {k h : ℝ} (hk : 0 < k) :
    ∃ m d : ℝ, 0 < m ∧ d < 0 ∧ Real.exp d = m/(1+m) ∧
      0 ≤ k+(k-h-1)*m-m^2 :=
  ⟨perpetualExponent k h, perpetualJoin k h, perpetualExponent_pos hk, perpetualJoin_neg hk,
    exp_perpetualJoin hk, (perpetualExponent_quadratic hk.le).ge⟩

end MathFinLib.BlackScholes.AmericanPut.Stopping
