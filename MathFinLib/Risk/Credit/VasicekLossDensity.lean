/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Risk.Credit.VasicekIRB
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# The density and the mode of the large-pool loss

In the one-factor Gaussian threshold model the loss of a very large homogeneous pool is
`p(F) = oneFactorPD π ρ F` for a standard normal factor `F`. Its distribution function is the
Vasicek curve `measureReal_oneFactorPD_le` of `Risk/Credit/VasicekIRB.lean`. This file proves that
the law of `p(F)` has the density printed in Vasicek (2002) after eq. (5),

  `f(x) = √((1 − ρ)/ρ) · exp(−(√(1 − ρ) Φ⁻¹(x) − Φ⁻¹(π))²/(2ρ) + Φ⁻¹(x)²/2)` on `(0, 1)`,

and the shape he states for it: unimodal for `ρ < 1/2`, with mode
`Φ(√(1 − ρ) Φ⁻¹(π)/(1 − 2ρ))`, monotone for `ρ = 1/2` and U-shaped for `ρ > 1/2`.

The shape follows from one identity. The exponent is quadratic in `Φ⁻¹(x)`, and for `ρ ≠ 1/2` its
completed square is `Φ⁻¹(π)²/(2(1 − 2ρ)) − (1 − 2ρ)/(2ρ) · (Φ⁻¹(x) − Φ⁻¹(m))²`, with `m` the point
above (`largePoolLossDensity_eq_exp_sub_sq`). The sign of `1 − 2ρ` decides the shape.

The statements hold for every real `π`. The credit reading needs `π ∈ (0, 1)`.

## Main definitions

* `largePoolLossDensity`: the density `f` of the large-pool loss.
* `largePoolLossMode`: the point `Φ(√(1 − ρ) Φ⁻¹(π)/(1 − 2ρ))`.

## Main results

* `hasDerivAt_measureReal_oneFactorPD_le`: `f` is the derivative of `x ↦ P(p(F) ≤ x)` on `(0, 1)`.
* `map_oneFactorPD_eq_withDensity`: the law of `p(F)` is `f` times Lebesgue measure on `(0, 1)`.
* `largePoolLossDensity_eq_exp_sub_sq`: the completed square.
* `largePoolLossDensity_lt_mode`, `strictMonoOn_largePoolLossDensity`,
  `strictAntiOn_largePoolLossDensity`: for `ρ < 1/2` the density increases up to the mode and
  decreases after it, and the mode is its unique maximizer.
* `largePoolLossDensity_half`, `strictAntiOn_largePoolLossDensity_half`,
  `strictMonoOn_largePoolLossDensity_half`: at `ρ = 1/2` the density is
  `exp(√2 Φ⁻¹(π) Φ⁻¹(x) − Φ⁻¹(π)²)`, decreasing for `π < 1/2` and increasing for `π > 1/2`.
* `strictAntiOn_largePoolLossDensity_of_half_lt`, `strictMonoOn_largePoolLossDensity_of_half_lt`:
  for `ρ > 1/2` the density decreases up to the same point and increases after it.

## References

* [O. Vasicek, *Loan portfolio value*][Vasicek2002], eq. (5) and the density and mode after it

## Tags

Vasicek loss distribution, large pool, loss density, mode, unimodal, one-factor Gaussian model,
portfolio credit risk, MSC 91G40, MSC 60E05, JEL G21, JEL G32
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {F : Ω → ℝ} {π ρ x : ℝ}

/-- The **density of the large-pool loss** (Vasicek 2002, after eq. (5)):
`√((1 − ρ)/ρ) · exp(−(√(1 − ρ) Φ⁻¹(x) − Φ⁻¹(π))²/(2ρ) + Φ⁻¹(x)²/2)`. It is the density of
`oneFactorPD π ρ F` for `ρ, x ∈ (0, 1)` (`map_oneFactorPD_eq_withDensity`) and has no meaning
elsewhere. -/
noncomputable def largePoolLossDensity (π ρ x : ℝ) : ℝ :=
  √((1 - ρ) / ρ) * Real.exp (-(√(1 - ρ) * PhiInv x - PhiInv π) ^ 2 / (2 * ρ) + PhiInv x ^ 2 / 2)

/-- The point `Φ(√(1 − ρ) Φ⁻¹(π)/(1 − 2ρ))`: the **mode of the large-pool loss** for `ρ < 1/2`
(`largePoolLossDensity_lt_mode`), and the minimizer of the density for `1/2 < ρ < 1`. At
`ρ = 1/2` it has no meaning. -/
noncomputable def largePoolLossMode (π ρ : ℝ) : ℝ :=
  Phi (√(1 - ρ) * PhiInv π / (1 - 2 * ρ))

/-! ### The density -/

private lemma largePoolLossDensity_pos (hρ : ρ ∈ Ioo 0 1) (π x : ℝ) :
    0 < largePoolLossDensity π ρ x :=
  mul_pos (Real.sqrt_pos.2 (div_pos (sub_pos.2 hρ.2) hρ.1)) (Real.exp_pos _)

/-- The Vasicek argument `(√(1 − ρ) Φ⁻¹(x) − Φ⁻¹(π))/√ρ` and its derivative. -/
private lemma hasDerivAt_vasicekArg (π ρ : ℝ) (hx : x ∈ Ioo 0 1) :
    HasDerivAt (fun y ↦ (√(1 - ρ) * PhiInv y - PhiInv π) / √ρ)
      (√(1 - ρ) * (gaussianPDFReal 0 1 (PhiInv x))⁻¹ / √ρ) x :=
  (((hasDerivAt_PhiInv hx).const_mul _).sub_const _).div_const _

/-- The density is the chain-rule derivative of the Vasicek curve. -/
private lemma pdf_mul_deriv_vasicekArg (hρ : ρ ∈ Ioo 0 1) (π x : ℝ) :
    gaussianPDFReal 0 1 ((√(1 - ρ) * PhiInv x - PhiInv π) / √ρ) *
      (√(1 - ρ) * (gaussianPDFReal 0 1 (PhiInv x))⁻¹ / √ρ) = largePoolLossDensity π ρ x := by
  have h2 : √(2 * Real.pi) ≠ 0 := by positivity
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, largePoolLossDensity,
    Real.sqrt_div (sub_pos.2 hρ.2).le, mul_inv, inv_inv, ← Real.exp_neg, div_pow,
    Real.sq_sqrt hρ.1.le, Real.exp_add]
  rw [show -(PhiInv x) ^ 2 / 2 = -(PhiInv x ^ 2 / 2) by ring, neg_neg,
    show -((√(1 - ρ) * PhiInv x - PhiInv π) ^ 2 / ρ) / 2
      = -(√(1 - ρ) * PhiInv x - PhiInv π) ^ 2 / (2 * ρ) by ring]
  field_simp

/-- **The density of the large-pool loss** (Vasicek 2002, after eq. (5)): for a standard normal
factor `F` and `ρ, x ∈ (0, 1)`, the distribution function `x ↦ P(p(F) ≤ x)` has derivative
`largePoolLossDensity π ρ x`. -/
theorem hasDerivAt_measureReal_oneFactorPD_le (hF : HasLaw F (gaussianReal 0 1) P)
    (hρ : ρ ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) :
    HasDerivAt (fun y ↦ P.real {ω | oneFactorPD π ρ (F ω) ≤ y}) (largePoolLossDensity π ρ x) x := by
  rw [← pdf_mul_deriv_vasicekArg hρ]
  refine ((hasDerivAt_Phi _).comp x (hasDerivAt_vasicekArg π ρ hx)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  exact measureReal_oneFactorPD_le hF hρ.1 hρ.2 hy

/-- **The law of the large-pool loss is absolutely continuous**: for a standard normal factor `F`
and `ρ ∈ (0, 1)`, the law of `p(F)` is Lebesgue measure on `(0, 1)` weighted by
`largePoolLossDensity π ρ`. -/
theorem map_oneFactorPD_eq_withDensity (hF : HasLaw F (gaussianReal 0 1) P) (hρ : ρ ∈ Ioo 0 1) :
    P.map (fun ω ↦ oneFactorPD π ρ (F ω)) =
      (volume.restrict (Ioo 0 1)).withDensity
        fun x ↦ ENNReal.ofReal (largePoolLossDensity π ρ x) := by
  have h1 := Real.sqrt_pos.2 (sub_pos.2 hρ.2)
  have h0 := Real.sqrt_pos.2 hρ.1
  have hG : HasLaw (fun ω ↦ -F ω) (gaussianReal 0 1) P :=
    (neg_zero : -(0:ℝ) = 0) ▸ gaussianReal_neg hF
  let g : ℝ → ℝ := fun y ↦ (√(1 - ρ) * PhiInv y - PhiInv π) / √ρ
  have hinv {y : ℝ} (hy : y ∈ Ioo 0 1) : oneFactorPD π ρ (-g y) = y := by
    rw [oneFactorPD, show (PhiInv π - √ρ * -g y) / √(1 - ρ) = PhiInv y by
      simp only [g]; field_simp; ring, Phi_PhiInv hy]
  have hinv' (z : ℝ) : g (oneFactorPD π ρ (-z)) = z := by
    simp only [g, oneFactorPD, PhiInv_Phi]
    field_simp
    ring
  ext s hs
  have ht : MeasurableSet (s ∩ Ioo 0 1) := hs.inter measurableSet_Ioo
  have himg : g '' (s ∩ Ioo 0 1) = {z | oneFactorPD π ρ (-z) ∈ s} := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [mem_ofPred_eq, hinv hy.2]
      exact hy.1
    · exact fun hz ↦ ⟨_, ⟨hz, Phi_mem_Ioo _⟩, hinv' z⟩
  have hmeas : MeasurableSet {z | oneFactorPD π ρ (-z) ∈ s} :=
    ((measurable_oneFactorPD π ρ).comp measurable_neg) hs
  have hL : AEMeasurable (fun ω ↦ oneFactorPD π ρ (F ω)) P :=
    (measurable_oneFactorPD π ρ).comp_aemeasurable hF.aemeasurable
  rw [Measure.map_apply_of_aemeasurable hL hs, withDensity_apply _ hs, Measure.restrict_restrict hs]
  calc P ((fun ω ↦ oneFactorPD π ρ (F ω)) ⁻¹' s)
      = gaussianReal 0 1 (g '' (s ∩ Ioo 0 1)) := by
        rw [himg, ← hG.map_eq, Measure.map_apply_of_aemeasurable hG.aemeasurable hmeas]
        simp only [preimage_ofPred_eq, neg_neg]
        rfl
    _ = ∫⁻ y in s ∩ Ioo 0 1, ENNReal.ofReal
          |√(1 - ρ) * (gaussianPDFReal 0 1 (PhiInv y))⁻¹ / √ρ| * gaussianPDF 0 1 (g y) := by
        rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ (himg ▸ hmeas)]
        exact lintegral_image_eq_lintegral_abs_deriv_mul ht
          (fun y hy ↦ (hasDerivAt_vasicekArg π ρ hy.2).hasDerivWithinAt)
          (LeftInvOn.injOn (f₁' := fun z ↦ oneFactorPD π ρ (-z)) fun y hy ↦ hinv hy.2) _
    _ = ∫⁻ y in s ∩ Ioo 0 1, ENNReal.ofReal (largePoolLossDensity π ρ y) := by
        refine lintegral_congr fun y ↦ ?_
        have := gaussianPDFReal_nonneg 0 1 (PhiInv y)
        rw [abs_of_nonneg (by positivity), gaussianPDF, ← ENNReal.ofReal_mul (by positivity),
          mul_comm, pdf_mul_deriv_vasicekArg hρ]

/-! ### The shape of the density -/

/-- **The completed square**: for `ρ ∈ (0, 1)`, `ρ ≠ 1/2`, and `m = largePoolLossMode π ρ`, the
density is `√((1 − ρ)/ρ) exp(Φ⁻¹(π)²/(2(1 − 2ρ)) − (1 − 2ρ)/(2ρ) (Φ⁻¹(x) − Φ⁻¹(m))²)`. -/
theorem largePoolLossDensity_eq_exp_sub_sq (hρ : ρ ∈ Ioo 0 1) (hne : ρ ≠ 1 / 2) (π x : ℝ) :
    largePoolLossDensity π ρ x = √((1 - ρ) / ρ) * Real.exp (PhiInv π ^ 2 / (2 * (1 - 2 * ρ)) -
      (1 - 2 * ρ) / (2 * ρ) * (PhiInv x - PhiInv (largePoolLossMode π ρ)) ^ 2) := by
  have h0 : ρ ≠ 0 := hρ.1.ne'
  have h2 : 1 - ρ * 2 ≠ 0 := fun h ↦ hne (by linarith)
  have hs : √(1 - ρ) ^ 2 = 1 - ρ := Real.sq_sqrt (sub_pos.2 hρ.2).le
  rw [largePoolLossDensity, largePoolLossMode, PhiInv_Phi]
  congr 2
  field_simp
  linear_combination (-(1 - 2 * ρ) * PhiInv x ^ 2 + PhiInv π ^ 2) * hs

/-- Comparing the density at two points compares the squared distances to the mode, with the sign
of `1 − 2ρ`. -/
private lemma largePoolLossDensity_lt_iff (hρ : ρ ∈ Ioo 0 1) (hne : ρ ≠ 1 / 2) (π x y : ℝ) :
    largePoolLossDensity π ρ x < largePoolLossDensity π ρ y ↔
      (1 - 2 * ρ) * (PhiInv y - PhiInv (largePoolLossMode π ρ)) ^ 2 <
        (1 - 2 * ρ) * (PhiInv x - PhiInv (largePoolLossMode π ρ)) ^ 2 := by
  have h0 : 0 < 2 * ρ := by linarith [hρ.1]
  rw [largePoolLossDensity_eq_exp_sub_sq hρ hne, largePoolLossDensity_eq_exp_sub_sq hρ hne,
    mul_lt_mul_iff_right₀ (Real.sqrt_pos.2 (div_pos (sub_pos.2 hρ.2) hρ.1)), Real.exp_lt_exp,
    sub_lt_sub_iff_left, div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_div_iff_of_pos_right h0]

/-- Below the mode the squared distance to it, in the `Φ⁻¹` scale, decreases. -/
private lemma sq_sub_mode_lt_of_le {y : ℝ} (hx : 0 < x) (hxy : x < y)
    (hy : y ≤ largePoolLossMode π ρ) :
    (PhiInv y - PhiInv (largePoolLossMode π ρ)) ^ 2 <
      (PhiInv x - PhiInv (largePoolLossMode π ρ)) ^ 2 := by
  have hm : largePoolLossMode π ρ ∈ Ioo 0 1 := Phi_mem_Ioo _
  have hy' : y ∈ Ioo 0 1 := ⟨hx.trans hxy, hy.trans_lt hm.2⟩
  have h1 := strictMonoOn_PhiInv ⟨hx, hxy.trans hy'.2⟩ hy' hxy
  have h2 := strictMonoOn_PhiInv.monotoneOn hy' hm hy
  nlinarith

/-- Above the mode the squared distance to it, in the `Φ⁻¹` scale, increases. -/
private lemma sq_sub_mode_lt_of_ge {y : ℝ} (hx : largePoolLossMode π ρ ≤ x) (hxy : x < y)
    (hy : y < 1) :
    (PhiInv x - PhiInv (largePoolLossMode π ρ)) ^ 2 <
      (PhiInv y - PhiInv (largePoolLossMode π ρ)) ^ 2 := by
  have hm : largePoolLossMode π ρ ∈ Ioo 0 1 := Phi_mem_Ioo _
  have hx' : x ∈ Ioo 0 1 := ⟨hm.1.trans_le hx, hxy.trans hy⟩
  have h1 := strictMonoOn_PhiInv hx' ⟨hx'.1.trans hxy, hy⟩ hxy
  have h2 := strictMonoOn_PhiInv.monotoneOn hm hx' hx
  nlinarith

/-- **The mode of the large-pool loss** (Vasicek 2002, after eq. (5)): for `0 < ρ < 1/2` the
density at any other level of `(0, 1)` is strictly below its value at `largePoolLossMode π ρ`. -/
theorem largePoolLossDensity_lt_mode (hρ : ρ ∈ Ioo 0 (1 / 2)) (hx : x ∈ Ioo 0 1)
    (hne : x ≠ largePoolLossMode π ρ) :
    largePoolLossDensity π ρ x < largePoolLossDensity π ρ (largePoolLossMode π ρ) := by
  have h2 : 0 < 1 - 2 * ρ := by linarith [hρ.2]
  rw [largePoolLossDensity_lt_iff ⟨hρ.1, by linarith [hρ.2]⟩ hρ.2.ne, sub_self,
    zero_pow two_ne_zero, mul_zero]
  exact mul_pos h2 (sq_pos_of_ne_zero
    (sub_ne_zero.2 fun h ↦ hne (strictMonoOn_PhiInv.injOn hx (Phi_mem_Ioo _) h)))

/-- For `0 < ρ < 1/2` the density increases strictly up to the mode. -/
theorem strictMonoOn_largePoolLossDensity (hρ : ρ ∈ Ioo 0 (1 / 2)) (π : ℝ) :
    StrictMonoOn (largePoolLossDensity π ρ) (Ioc 0 (largePoolLossMode π ρ)) :=
  fun _ hx _ hy hxy ↦ (largePoolLossDensity_lt_iff ⟨hρ.1, by linarith [hρ.2]⟩ hρ.2.ne ..).2
    (mul_lt_mul_of_pos_left (sq_sub_mode_lt_of_le hx.1 hxy hy.2) (by linarith [hρ.2]))

/-- For `0 < ρ < 1/2` the density decreases strictly after the mode. -/
theorem strictAntiOn_largePoolLossDensity (hρ : ρ ∈ Ioo 0 (1 / 2)) (π : ℝ) :
    StrictAntiOn (largePoolLossDensity π ρ) (Ico (largePoolLossMode π ρ) 1) :=
  fun _ hx _ hy hxy ↦ (largePoolLossDensity_lt_iff ⟨hρ.1, by linarith [hρ.2]⟩ hρ.2.ne ..).2
    (mul_lt_mul_of_pos_left (sq_sub_mode_lt_of_ge hx.1 hxy hy.2) (by linarith [hρ.2]))

/-- For `1/2 < ρ < 1` the density decreases strictly up to `largePoolLossMode π ρ`: the left arm of
the U shape. -/
theorem strictAntiOn_largePoolLossDensity_of_half_lt (hρ : ρ ∈ Ioo (1 / 2) 1) (π : ℝ) :
    StrictAntiOn (largePoolLossDensity π ρ) (Ioc 0 (largePoolLossMode π ρ)) :=
  fun _ hx _ hy hxy ↦ (largePoolLossDensity_lt_iff ⟨by linarith [hρ.1], hρ.2⟩ hρ.1.ne' ..).2
    (mul_lt_mul_of_neg_left (sq_sub_mode_lt_of_le hx.1 hxy hy.2) (by linarith [hρ.1]))

/-- For `1/2 < ρ < 1` the density increases strictly after `largePoolLossMode π ρ`: the right arm
of the U shape. -/
theorem strictMonoOn_largePoolLossDensity_of_half_lt (hρ : ρ ∈ Ioo (1 / 2) 1) (π : ℝ) :
    StrictMonoOn (largePoolLossDensity π ρ) (Ico (largePoolLossMode π ρ) 1) :=
  fun _ hx _ hy hxy ↦ (largePoolLossDensity_lt_iff ⟨by linarith [hρ.1], hρ.2⟩ hρ.1.ne' ..).2
    (mul_lt_mul_of_neg_left (sq_sub_mode_lt_of_ge hx.1 hxy hy.2) (by linarith [hρ.1]))

/-- **The density at `ρ = 1/2`** is `exp(√2 Φ⁻¹(π) Φ⁻¹(x) − Φ⁻¹(π)²)`, an exponential of a linear
function of `Φ⁻¹(x)`. At `π = 1/2` it is the constant `1`. -/
theorem largePoolLossDensity_half (π x : ℝ) :
    largePoolLossDensity π (1 / 2) x =
      Real.exp (√2 * PhiInv π * PhiInv x - PhiInv π ^ 2) := by
  have hs : √(1 - 1 / 2) = √2 / 2 := by
    rw [show (1 - 1 / 2 : ℝ) = 2 / 2 ^ 2 by norm_num, Real.sqrt_div zero_le_two,
      Real.sqrt_sq zero_le_two]
  have h2 : √2 ^ 2 = (2:ℝ) := Real.sq_sqrt zero_le_two
  rw [largePoolLossDensity, hs, show ((1 - 1 / 2) / (1 / 2) : ℝ) = 1 by norm_num, Real.sqrt_one,
    one_mul]
  congr 1
  linear_combination (-(PhiInv x ^ 2) / 4) * h2

/-- At `ρ = 1/2` and `π < 1/2` the density decreases strictly on `(0, 1)`. -/
theorem strictAntiOn_largePoolLossDensity_half (hπ : π ∈ Ioo 0 (1 / 2)) :
    StrictAntiOn (largePoolLossDensity π (1 / 2)) (Ioo 0 1) := fun x hx y hy hxy ↦ by
  have hc : PhiInv π < 0 := by
    rw [← PhiInv_half]
    exact strictMonoOn_PhiInv ⟨hπ.1, by linarith [hπ.2]⟩ (by norm_num) hπ.2
  rw [largePoolLossDensity_half, largePoolLossDensity_half, Real.exp_lt_exp]
  exact sub_lt_sub_right (mul_lt_mul_of_neg_left (strictMonoOn_PhiInv hx hy hxy)
    (mul_neg_of_pos_of_neg (by positivity) hc)) _

/-- At `ρ = 1/2` and `π > 1/2` the density increases strictly on `(0, 1)`. -/
theorem strictMonoOn_largePoolLossDensity_half (hπ : π ∈ Ioo (1 / 2) 1) :
    StrictMonoOn (largePoolLossDensity π (1 / 2)) (Ioo 0 1) := fun x hx y hy hxy ↦ by
  have hc : 0 < PhiInv π := (PhiInv_pos_iff ⟨by linarith [hπ.1], hπ.2⟩).2 hπ.1
  rw [largePoolLossDensity_half, largePoolLossDensity_half, Real.exp_lt_exp]
  exact sub_lt_sub_right (mul_lt_mul_of_pos_left (strictMonoOn_PhiInv hx hy hxy)
    (by positivity)) _

end MathFinLib
