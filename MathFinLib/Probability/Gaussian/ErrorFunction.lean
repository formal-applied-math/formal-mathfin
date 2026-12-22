/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Gaussian.NormalTail

/-!
# The error function `erf`, `erfc` and `erfinv`

Mathlib has no error function. The library's one object for the Gaussian distribution function
is `Phi` (the CDF of `gaussianReal 0 1`), so the error function is defined through it, by the
change of scale `erf x = 2 Φ(√2 x) − 1`, and not beside it. The integral formula
`erf x = (2/√π) ∫₀ˣ e^{-t²} dt` is then a theorem (`erf_eq_integral`), a consequence of the
derivative of `Φ`. The names live in `MathFinLib`, as `Phi` does, so they cannot collide with a
later `Real.erf` of Mathlib.

## Main definitions

* `MathFinLib.erf`: the error function, `2 Φ(√2 x) − 1`.
* `MathFinLib.erfc`: the complementary error function, `2 Φ(−√2 x) = 2 (1 − Φ(√2 x))`.
* `MathFinLib.erfinv`: the inverse error function, `Φ⁻¹((y + 1)/2)/√2`, the inverse of `erf` on
  `(-1, 1)`.

## Main results

* `MathFinLib.Phi_eq_erf`, `MathFinLib.PhiInv_eq_sqrt_two_mul_erfinv`: `Φ(x) = (1 + erf(x/√2))/2`
  and
  `Φ⁻¹(p) = √2 · erfinv(2p − 1)`.
* `MathFinLib.erf_zero`, `MathFinLib.erf_neg`, `MathFinLib.erf_add_erfc`: `erf 0 = 0`, `erf` is odd,
  `erf + erfc = 1`.
* `MathFinLib.continuous_erf`, `MathFinLib.strictMono_erf`, `MathFinLib.erf_mem_Ioo`: `erf` is
  continuous,
  strictly increasing, with values in `(-1, 1)`.
* `MathFinLib.tendsto_erf_atTop`, `MathFinLib.tendsto_erf_atBot`: the limits `±1`.
* `MathFinLib.hasDerivAt_erf`: `erf' x = (2/√π) e^{-x²}`; `MathFinLib.erf_eq_integral` integrates
  it.
* `MathFinLib.erf_erfinv`, `MathFinLib.erfinv_erf`: the two inverse identities; `erfinv_neg`,
  `strictMonoOn_erfinv`.

## References

* [F. W. J. Olver et al., *NIST Handbook of Mathematical Functions*][DLMF], §7.2 and §7.17

## Tags

error function, complementary error function, inverse error function, standard normal CDF,
probit, MSC 33B20, MSC 60E05
-/

@[expose] public section

namespace MathFinLib

open Filter Topology Set

/-- The **error function** `erf x = 2 Φ(√2 x) − 1`, with `Φ` the standard normal CDF. -/
noncomputable def erf (x : ℝ) : ℝ := 2 * Phi (√2 * x) - 1

/-- The **complementary error function** `erfc x = 2 Φ(−√2 x) = 2 (1 − Φ(√2 x))`. -/
noncomputable def erfc (x : ℝ) : ℝ := 2 * Phi (-(√2 * x))

/-- The **inverse error function** `erfinv y = Φ⁻¹((y + 1)/2)/√2`, the inverse of `erf` on
`(-1, 1)` (`erf_erfinv`, `erfinv_erf`). -/
noncomputable def erfinv (y : ℝ) : ℝ := PhiInv ((y + 1) / 2) / √2

/-- `Φ(x) = (1 + erf(x/√2))/2`: the normal CDF in terms of `erf`. -/
lemma Phi_eq_erf (x : ℝ) : Phi x = (1 + erf (x / √2)) / 2 := by
  rw [erf, mul_div_cancel₀ _ (Real.sqrt_pos.2 two_pos).ne']
  ring

/-- `erf 0 = 0`. -/
lemma erf_zero : erf 0 = 0 := by
  rw [erf, mul_zero, Phi_zero]
  norm_num

/-- `erf` is odd. -/
lemma erf_neg (x : ℝ) : erf (-x) = -erf x := by
  rw [erf, erf, mul_neg, Phi_neg]
  ring

/-- `erf + erfc = 1`. -/
lemma erf_add_erfc (x : ℝ) : erf x + erfc x = 1 := by
  rw [erf, erfc]
  linarith [Phi_add_Phi_neg (√2 * x)]

lemma erfc_eq_one_sub_erf (x : ℝ) : erfc x = 1 - erf x := by linarith [erf_add_erfc x]

lemma erfc_zero : erfc 0 = 1 := by rw [erfc_eq_one_sub_erf, erf_zero, sub_zero]

/-- `erf` takes values in `(-1, 1)`. -/
lemma erf_mem_Ioo (x : ℝ) : erf x ∈ Ioo (-1) 1 := by
  have := Phi_mem_Ioo (√2 * x)
  unfold erf
  constructor <;> linarith [this.1, this.2]

lemma erfc_mem_Ioo (x : ℝ) : erfc x ∈ Ioo 0 2 := by
  have := erf_mem_Ioo x
  rw [erfc_eq_one_sub_erf]
  constructor <;> linarith [this.1, this.2]

@[fun_prop] lemma continuous_erf : Continuous erf := by
  unfold erf
  fun_prop

@[fun_prop] lemma continuous_erfc : Continuous erfc := by
  rw [show erfc = fun x ↦ 1 - erf x from funext erfc_eq_one_sub_erf]
  fun_prop

/-- `erf` is strictly increasing. -/
lemma strictMono_erf : StrictMono erf := fun a b h ↦ by
  have hs : 0 < √2 := Real.sqrt_pos.2 two_pos
  have := strictMono_Phi (mul_lt_mul_of_pos_left h hs)
  rw [erf, erf]
  linarith

lemma strictAnti_erfc : StrictAnti erfc := fun a b h ↦ by
  rw [erfc_eq_one_sub_erf, erfc_eq_one_sub_erf]
  linarith [strictMono_erf h]

lemma tendsto_erf_atTop : Tendsto erf atTop (𝓝 1) := by
  have h : Tendsto (fun x : ℝ ↦ √2 * x) atTop atTop :=
    tendsto_id.const_mul_atTop (Real.sqrt_pos.2 two_pos)
  have := ((tendsto_Phi_atTop.comp h).const_mul 2).sub_const 1
  rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num] at this
  exact this

lemma tendsto_erf_atBot : Tendsto erf atBot (𝓝 (-1)) := by
  have := (tendsto_erf_atTop.comp tendsto_neg_atBot_atTop).neg
  refine this.congr fun x ↦ ?_
  simp [erf_neg]

lemma tendsto_erfc_atTop : Tendsto erfc atTop (𝓝 0) := by
  have := tendsto_erf_atTop.const_sub 1
  rw [show erfc = fun x ↦ 1 - erf x from funext erfc_eq_one_sub_erf]
  simpa only [sub_self] using this

lemma tendsto_erfc_atBot : Tendsto erfc atBot (𝓝 2) := by
  have := tendsto_erf_atBot.const_sub 1
  rw [show erfc = fun x ↦ 1 - erf x from funext erfc_eq_one_sub_erf]
  simpa only [show (1 : ℝ) - -1 = 2 by norm_num] using this

/-- **The derivative of the error function**: `erf' x = (2/√π) e^{-x²}`. -/
lemma hasDerivAt_erf (x : ℝ) :
    HasDerivAt erf (2 / √Real.pi * Real.exp (-x ^ 2)) x := by
  have h := ((hasDerivAt_Phi (√2 * x)).comp x ((hasDerivAt_id x).const_mul √2)).const_mul 2
    |>.sub_const 1
  refine h.congr_deriv ?_
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have hπ : (0 : ℝ) < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hsq : (√2 * x) ^ 2 = 2 * x ^ 2 := by rw [mul_pow, Real.sq_sqrt two_pos.le]
  simp only [ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, hsq, id,
    Function.comp]
  rw [Real.sqrt_mul two_pos.le]
  have : -(2 * x ^ 2) / 2 = -x ^ 2 := by ring
  rw [this]
  field_simp

/-- **The integral formula**: `erf x = (2/√π) ∫₀ˣ e^{-t²} dt`. -/
theorem erf_eq_integral (x : ℝ) :
    erf x = 2 / √Real.pi * ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
    (fun t _ ↦ hasDerivAt_erf t)
    (Continuous.intervalIntegrable (by fun_prop) 0 x)
  rw [intervalIntegral.integral_const_mul, erf_zero, sub_zero] at h
  exact h.symm

/-- `erf (erfinv y) = y` on `(-1, 1)`. -/
lemma erf_erfinv {y : ℝ} (hy : y ∈ Ioo (-1) 1) : erf (erfinv y) = y := by
  have hp : (y + 1) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  rw [erf, erfinv, mul_div_cancel₀ _ (Real.sqrt_pos.2 two_pos).ne', Phi_PhiInv hp]
  ring

/-- `erfinv (erf x) = x` for every `x`. -/
lemma erfinv_erf (x : ℝ) : erfinv (erf x) = x := by
  have : (erf x + 1) / 2 = Phi (√2 * x) := by rw [erf]; ring
  rw [erfinv, this, PhiInv_Phi, mul_div_cancel_left₀ _ (Real.sqrt_pos.2 two_pos).ne']

lemma erfinv_zero : erfinv 0 = 0 := by simpa [erf_zero] using erfinv_erf 0

/-- `erfinv` is odd on `(-1, 1)`. -/
lemma erfinv_neg {y : ℝ} (hy : y ∈ Ioo (-1) 1) : erfinv (-y) = -erfinv y := by
  have hp : (y + 1) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have : (-y + 1) / 2 = 1 - (y + 1) / 2 := by ring
  rw [erfinv, erfinv, this, PhiInv_one_sub hp, neg_div]

lemma strictMonoOn_erfinv : StrictMonoOn erfinv (Ioo (-1) 1) := fun a ha b hb h ↦ by
  have hs : 0 < √2 := Real.sqrt_pos.2 two_pos
  refine div_lt_div_of_pos_right (strictMonoOn_PhiInv ?_ ?_ (by linarith)) hs
  · exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
  · exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

/-- `Φ⁻¹(p) = √2 · erfinv(2p − 1)`: the probit function in terms of `erfinv`. -/
lemma PhiInv_eq_sqrt_two_mul_erfinv (p : ℝ) :
    PhiInv p = √2 * erfinv (2 * p - 1) := by
  rw [erfinv, show (2 * p - 1 + 1) / 2 = p by ring,
    mul_div_cancel₀ _ (Real.sqrt_pos.2 two_pos).ne']

end MathFinLib
