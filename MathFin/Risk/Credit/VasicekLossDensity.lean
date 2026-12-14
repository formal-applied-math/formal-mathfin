/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Probability.Gaussian.NormalQuantile
public import MathFin.Risk.Credit.BernoulliMixture
public import MathFin.Risk.Credit.VasicekIRB

/-!
# The density and the mode of the large-pool loss

In the one-factor Gaussian threshold model (`Risk/Credit/BernoulliMixture.lean`) the loss of a
very large portfolio concentrates on the conditional default probability `oneFactorPD π ρ F`,
where `F` is the standard normal systematic factor. This file proves the distributional side of
that law, the companion of the quantile side in `Risk/Credit/VasicekIRB.lean`:

* the distribution function of the loss is the Vasicek curve
  `Φ((√(1 − ρ) Φ⁻¹(x) − Φ⁻¹(π))/√ρ)` (`prob_oneFactorPD_le_eq`, Vasicek 2002 eq. (5)), and the
  probability under any law is the value of this curve (`prob_oneFactorPD_le`);
* the curve has the density printed after eq. (5) of Vasicek 2002,
  `√((1 − ρ)/ρ) · exp(−(1/(2ρ))·(√(1 − ρ) Φ⁻¹(x) − Φ⁻¹(π))² + ½·Φ⁻¹(x)²)`, as its derivative on
  `(0, 1)` (`hasDerivAt_largePoolLossCDF`, `deriv_largePoolLossCDF`);
* when `ρ < 1/2` the density peaks at `Φ(√(1 − ρ) Φ⁻¹(π)/(1 − 2ρ))`, strictly off that point —
  unimodal when `ρ < 1/2`, as Vasicek states (`deriv_largePoolLossCDF_le_at_mode`,
  `deriv_largePoolLossCDF_lt_at_mode`).

The derivative of the normal quantile `hasDerivAt_PhiInv` (`Probability/Gaussian/
NormalQuantile.lean`) is the inverse-function input the density rests on.

## Main definitions

* `largePoolLossCDF`: the distribution function of the large-pool loss, the probability that
  `oneFactorPD π ρ F` is at most `x`.
* `largePoolLossDensity`: the density of the large-pool loss, the derivative of
  `largePoolLossCDF π ρ` on `(0, 1)`.
* `largePoolLossMode`: the mode `Φ(√(1 − ρ) Φ⁻¹(π)/(1 − 2ρ))` of the density.

## Main results

* `prob_oneFactorPD_le_eq`: the Vasicek distribution function, `P[oneFactorPD π ρ F ≤ x] =
  Φ((√(1 − ρ) Φ⁻¹(x) − Φ⁻¹(π))/√ρ)` on `(0, 1)`.
* `prob_oneFactorPD_le`: the probability under any law equals `largePoolLossCDF π ρ x`.
* `hasDerivAt_largePoolLossCDF`, `deriv_largePoolLossCDF`: the loss density is the derivative of
  the distribution function on `(0, 1)`.
* `deriv_largePoolLossCDF_le_at_mode`, `deriv_largePoolLossCDF_lt_at_mode`: for `ρ < 1/2` the
  density peaks at `largePoolLossMode π ρ`, strictly off it.

## References

* [O. Vasicek, *Loan portfolio value*][Vasicek2002], eq. (4) and (5), and the density and the
  mode stated after eq. (5)
* [A. J. McNeil, R. Frey and P. Embrechts, *Quantitative Risk Management: Concepts, Techniques
  and Tools*][McNeilFreyEmbrechts], Section 11.3.2

## Tags

Vasicek loss distribution, large pool, loss density, loss mode, one-factor Gaussian model,
portfolio credit risk, MSC 91G40, MSC 60E05, JEL G28, JEL G32
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory Set Filter Topology

variable {π ρ : ℝ}

/-! ### The distribution function of the large-pool loss -/

/-- The **distribution function of the large-pool loss**: the probability that the conditional
default probability `oneFactorPD π ρ F` of a standard normal factor `F` is at most `x`. On
`ρ, x ∈ (0, 1)` this is the Vasicek loss distribution `F(x; π, ρ)` of Vasicek 2002 eq. (5),
proved in `prob_oneFactorPD_le_eq`; the statements hold for every `π`, and the credit reading,
where `π` is a default probability, needs `π ∈ (0, 1)`. At `ρ ∉ (0, 1)` the value is junk. -/
noncomputable def largePoolLossCDF (π ρ x : ℝ) : ℝ :=
  (gaussianReal 0 1).real {f | oneFactorPD π ρ f ≤ x}

/-- **The Vasicek distribution function of the large-pool loss** (Vasicek 2002, eq. (5)): on
`ρ ∈ (0, 1)` and `x ∈ (0, 1)`,
`P[oneFactorPD π ρ F ≤ x] = Φ((√(1 − ρ) Φ⁻¹(x) − Φ⁻¹(π))/√ρ)`. The proof reads the value off
the library's `measureReal_oneFactorPD_le` for the factor's own law (the identity on the factor
space carries that law by `Measure.map_id`). -/
theorem prob_oneFactorPD_le_eq (hρ : ρ ∈ Ioo 0 1) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    largePoolLossCDF π ρ x = Phi ((√(1 - ρ) * PhiInv x - PhiInv π) / √ρ) :=
  measureReal_oneFactorPD_le (⟨by fun_prop, Measure.map_id⟩ :
      HasLaw id (gaussianReal 0 1) (gaussianReal 0 1))
    hρ.1 hρ.2 hx

/-- The distribution function of the loss is the same probability read off any law carrying a
standard normal factor: `P[oneFactorPD π ρ F ≤ x] = largePoolLossCDF π ρ x`. -/
theorem prob_oneFactorPD_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {F : Ω → ℝ} (hF : HasLaw F (gaussianReal 0 1) P) (hρ : ρ ∈ Ioo 0 1) {x : ℝ}
    (hx : x ∈ Ioo 0 1) :
    P.real {ω | oneFactorPD π ρ (F ω) ≤ x} = largePoolLossCDF π ρ x :=
  (measureReal_oneFactorPD_le hF hρ.1 hρ.2 hx).trans (prob_oneFactorPD_le_eq hρ hx).symm

/-! ### The density of the large-pool loss -/

/-- The **density of the large-pool loss**, the derivative of `largePoolLossCDF π ρ` on
`(0, 1)`: `√((1 − ρ)/ρ) · exp(−(1/(2ρ))·(√(1 − ρ) Φ⁻¹(x) − Φ⁻¹(π))² + ½·Φ⁻¹(x)²)`, the density
printed after eq. (5) of Vasicek 2002. The statements hold for every `π`; the credit reading,
where `π` is a default probability, needs `π ∈ (0, 1)`. At `ρ ∉ (0, 1)` or `x ∉ (0, 1)` the
value runs through `Φ⁻¹` outside its two-sided-inverse range and is junk. -/
noncomputable def largePoolLossDensity (π ρ x : ℝ) : ℝ :=
  √((1 - ρ) / ρ) * Real.exp (-(√(1 - ρ) * PhiInv x - PhiInv π) ^ 2 / (2 * ρ) + PhiInv x ^ 2 / 2)

/-- The density's exponential form is the chain-rule value `ϕ(g(x))·g′(x)` of the distribution
function's derivative. -/
private lemma largePoolLossDensity_eq_mul (hρ : ρ ∈ Ioo 0 1) (x : ℝ) :
    largePoolLossDensity π ρ x =
      gaussianPDFReal 0 1 ((√(1 - ρ) * PhiInv x - PhiInv π) / √ρ) *
        (√(1 - ρ) * (gaussianPDFReal 0 1 (PhiInv x))⁻¹ / √ρ) := by
  have hρ1 : 0 < 1 - ρ := sub_pos.2 hρ.2
  have hpdf : ∀ z : ℝ, gaussianPDFReal 0 1 z
      = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2) / 2) := by
    intro z
    unfold gaussianPDFReal
    simp only [NNReal.coe_one, mul_one, sub_zero]
  have hA : ((√(1 - ρ) * PhiInv x - PhiInv π) / √ρ) ^ 2
      = (√(1 - ρ) * PhiInv x - PhiInv π) ^ 2 / ρ := by
    rw [div_pow, Real.sq_sqrt hρ.1.le]
  have hdiv : -((√(1 - ρ) * PhiInv x - PhiInv π) ^ 2 / ρ) / 2
      = -((√(1 - ρ) * PhiInv x - PhiInv π) ^ 2 / (2 * ρ)) := by
    ring
  have hneg2 : -PhiInv x ^ 2 / 2 = -(PhiInv x ^ 2 / 2) := by ring
  have hinv : ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(PhiInv x ^ 2 / 2)))⁻¹
      = Real.sqrt (2 * Real.pi) * Real.exp (PhiInv x ^ 2 / 2) := by
    rw [mul_inv_rev, inv_inv, ← Real.exp_neg, neg_neg, mul_comm]
  rw [hpdf ((√(1 - ρ) * PhiInv x - PhiInv π) / √ρ), hpdf (PhiInv x), hneg2, hinv, hA, hdiv]
  change √((1 - ρ) / ρ) * Real.exp (-(√(1 - ρ) * PhiInv x - PhiInv π) ^ 2 / (2 * ρ)
      + PhiInv x ^ 2 / 2) = _
  rw [Real.sqrt_div hρ1.le ρ, Real.exp_add]
  have hc0 : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
  have hsρ0 : √ρ ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hρ.1)
  field_simp

/-- **The density of the large-pool loss** is the derivative of the Vasicek distribution
function on `(0, 1)`: the chain rule at `Φ(g(x))` with the derivative `1/ϕ(Φ⁻¹ x)` of the normal
quantile (`hasDerivAt_PhiInv`). -/
theorem hasDerivAt_largePoolLossCDF (hρ : ρ ∈ Ioo 0 1) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt (largePoolLossCDF π ρ) (largePoolLossDensity π ρ x) x := by
  have hEq : largePoolLossCDF π ρ =ᶠ[nhds x]
      fun y ↦ Phi ((√(1 - ρ) * PhiInv y - PhiInv π) / √ρ) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact prob_oneFactorPD_le_eq hρ hy
  have hg : HasDerivAt (fun y ↦ (√(1 - ρ) * PhiInv y - PhiInv π) / √ρ)
      (√(1 - ρ) * (gaussianPDFReal 0 1 (PhiInv x))⁻¹ / √ρ) x := by
    simpa using (((hasDerivAt_PhiInv hx).const_mul (√(1 - ρ))).sub_const (PhiInv π)).div_const (√ρ)
  have hD : HasDerivAt (fun y ↦ Phi ((√(1 - ρ) * PhiInv y - PhiInv π) / √ρ))
      (gaussianPDFReal 0 1 ((√(1 - ρ) * PhiInv x - PhiInv π) / √ρ) *
        (√(1 - ρ) * (gaussianPDFReal 0 1 (PhiInv x))⁻¹ / √ρ)) x :=
    HasDerivAt.comp _ (hasDerivAt_Phi _) hg
  rw [largePoolLossDensity_eq_mul hρ x]
  exact hD.congr_of_eventuallyEq hEq

/-- The density is the derivative of the distribution function. -/
theorem deriv_largePoolLossCDF (hρ : ρ ∈ Ioo 0 1) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    deriv (largePoolLossCDF π ρ) x = largePoolLossDensity π ρ x :=
  (hasDerivAt_largePoolLossCDF hρ hx).deriv

/-! ### The mode of the density -/

/-- The **mode of the large-pool loss density**: `Φ(√(1 − ρ) Φ⁻¹(π)/(1 − 2ρ))`, the point the
density of Vasicek 2002 (after eq. (5)) peaks at when `ρ < 1/2`
(`deriv_largePoolLossCDF_le_at_mode`). The shape at `ρ = 1/2`, where the denominator vanishes,
is not proved in this module, and for `ρ > 1/2` nothing proved here makes the value a mode of
the density. The statements hold for every `π`; the credit reading, where `Φ⁻¹(π)` is the
default-probability quantile, needs `π ∈ (0, 1)`. -/
noncomputable def largePoolLossMode (π ρ : ℝ) : ℝ :=
  Phi (√(1 - ρ) * PhiInv π / (1 - 2 * ρ))

/-- The density's exponent at `Φ u`, with `Φ⁻¹ (Φ u) = u` folded in. -/
private theorem densityAtPhi (u : ℝ) : largePoolLossDensity π ρ (Phi u) = √((1 - ρ) / ρ) *
    Real.exp (-(√(1 - ρ) * u - PhiInv π) ^ 2 / (2 * ρ) + u ^ 2 / 2) := by
  simp only [largePoolLossDensity, PhiInv_Phi]

/-- The exponent of the density, cleared of its `2 * ρ` denominator. -/
private theorem modeExpScaled (hρ : ρ ∈ Ioo 0 (1 / 2)) (v : ℝ) :
    (2 * ρ) * (-(√(1 - ρ) * v - PhiInv π) ^ 2 / (2 * ρ) + v ^ 2 / 2)
      = -(√(1 - ρ) * v - PhiInv π) ^ 2 + ρ * v ^ 2 := by
  have hr0 : (0:ℝ) < ρ := hρ.1
  have hd2 : 1 - 2 * ρ ≠ 0 := by linarith [hρ.2]
  field_simp

/-- The squared Vasicek argument inside the mode point: the inner factor
`√(1 − ρ) · Φ⁻¹ π/(1 − 2ρ)` enters the exponent through `A(u*)`. -/
private theorem modeStarInnerSq (hρ : ρ ∈ Ioo 0 (1 / 2)) :
    (√(1 - ρ) * (√(1 - ρ) * PhiInv π / (1 - 2 * ρ)) - PhiInv π) ^ 2
      = ρ ^ 2 * PhiInv π ^ 2 / (1 - 2 * ρ) ^ 2 := by
  have hle : (0:ℝ) ≤ 1 - ρ := by linarith [hρ.2]
  have hd2 : 1 - 2 * ρ ≠ 0 := by linarith [hρ.2]
  have h0 : √(1 - ρ) * (√(1 - ρ) * PhiInv π / (1 - 2 * ρ)) - PhiInv π
      = ρ * PhiInv π / (1 - 2 * ρ) := by
    rw [eq_div_iff hd2, sub_mul, mul_assoc, div_mul_cancel₀ (√(1 - ρ) * PhiInv π) hd2,
      ← mul_assoc, Real.mul_self_sqrt hle]
    ring
  rw [h0, div_pow, mul_pow]

/-- The squared quantile of the mode point. -/
private theorem modeStarOuterSq (hρ : ρ ∈ Ioo 0 (1 / 2)) :
    (√(1 - ρ) * PhiInv π / (1 - 2 * ρ)) ^ 2
      = (1 - ρ) * PhiInv π ^ 2 / (1 - 2 * ρ) ^ 2 := by
  rw [div_pow, mul_pow, pow_two, Real.mul_self_sqrt (by linarith [hρ.2] : (0:ℝ) ≤ 1 - ρ)]

/-- The completed square: the mode exponent dominates every other exponent, once scaled by
`2 * ρ` and `(1 − 2ρ)²`. -/
private theorem modeExponentDiff (hρ : ρ ∈ Ioo 0 (1 / 2)) (u : ℝ) :
    (1 - 2 * ρ) ^ 2 * ((2 * ρ) *
      ((-(√(1 - ρ) * (√(1 - ρ) * PhiInv π / (1 - 2 * ρ)) - PhiInv π) ^ 2 / (2 * ρ)
            + (√(1 - ρ) * PhiInv π / (1 - 2 * ρ)) ^ 2 / 2) -
          (-(√(1 - ρ) * u - PhiInv π) ^ 2 / (2 * ρ) + u ^ 2 / 2))) =
      (1 - 2 * ρ) * ((1 - 2 * ρ) * u - √(1 - ρ) * PhiInv π) ^ 2 := by
  have hle : (0:ℝ) ≤ 1 - ρ := by linarith [hρ.2]
  have hr0 : (0:ℝ) < ρ := hρ.1
  have hd2 : 1 - 2 * ρ ≠ 0 := by linarith [hρ.2]
  have hEu := modeExpScaled (π := π) hρ
  have hAu := modeStarInnerSq (π := π) hρ
  have huv := modeStarOuterSq (π := π) hρ
  rw [mul_sub, hEu (√(1 - ρ) * PhiInv π / (1 - 2 * ρ)), hAu, huv, hEu u]
  field_simp
  have hsq2n : √(1 - ρ) ^ 2 = 1 - ρ := by
    rw [pow_two]
    exact Real.mul_self_sqrt hle
  simp only [sub_sq, mul_pow, hsq2n]
  ring

/-- The difference of the density's exponent at the mode and at a general point, in the
divided form the two mode theorems read. -/
private theorem modeExponentDiffDiv (hρ : ρ ∈ Ioo 0 (1 / 2)) (u : ℝ) :
    (-(√(1 - ρ) * (√(1 - ρ) * PhiInv π / (1 - 2 * ρ)) - PhiInv π) ^ 2 / (2 * ρ) +
        (√(1 - ρ) * PhiInv π / (1 - 2 * ρ)) ^ 2 / 2) -
      (-(√(1 - ρ) * u - PhiInv π) ^ 2 / (2 * ρ) + u ^ 2 / 2) =
      (1 - 2 * ρ) * ((1 - 2 * ρ) * u - √(1 - ρ) * PhiInv π) ^ 2 /
        (2 * ρ * (1 - 2 * ρ) ^ 2) := by
  have hs2 : (0:ℝ) < (1 - 2 * ρ) ^ 2 := by
    rw [pow_two]
    exact mul_pos (by linarith [hρ.2]) (by linarith [hρ.2])
  have hC : (0:ℝ) < 2 * ρ * (1 - 2 * ρ) ^ 2 := mul_pos (by linarith [hρ.1]) hs2
  rw [eq_div_iff hC.ne']
  linear_combination modeExponentDiff hρ u

/-- **The mode of the large-pool loss density** (Vasicek 2002, after eq. (5)): for `ρ < 1/2` the
density is at most its value at `largePoolLossMode π ρ`; with the strict form
`deriv_largePoolLossCDF_lt_at_mode` the Vasicek curve is unimodal. The algebra is the completed
square of the exponent, which is a quadratic in `Φ⁻¹(x)`. -/
theorem deriv_largePoolLossCDF_le_at_mode (hρ : ρ ∈ Ioo 0 (1 / 2)) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    deriv (largePoolLossCDF π ρ) x ≤ deriv (largePoolLossCDF π ρ) (largePoolLossMode π ρ) := by
  have hρ01 : ρ ∈ Ioo 0 1 := ⟨hρ.1, by linarith [hρ.2]⟩
  have hxu : x = Phi (PhiInv x) := (Phi_PhiInv hx).symm
  rw [largePoolLossMode, deriv_largePoolLossCDF hρ01 hx,
    deriv_largePoolLossCDF hρ01 (Phi_mem_Ioo _), hxu]
  rw [densityAtPhi (PhiInv x), densityAtPhi (√(1 - ρ) * PhiInv π / (1 - 2 * ρ))]
  have hD := modeExponentDiffDiv (π := π) hρ (PhiInv x)
  have hDpos : 0 ≤ (-(√(1 - ρ) * (√(1 - ρ) * PhiInv π / (1 - 2 * ρ)) - PhiInv π) ^ 2 / (2 * ρ) +
        (√(1 - ρ) * PhiInv π / (1 - 2 * ρ)) ^ 2 / 2) -
      (-(√(1 - ρ) * PhiInv x - PhiInv π) ^ 2 / (2 * ρ) + PhiInv x ^ 2 / 2) := by
    rw [hD]
    refine div_nonneg (mul_nonneg (by linarith [hρ.2]) (sq_nonneg _)) ?_
    exact mul_nonneg (by linarith [hρ.1])
      (by rw [pow_two]; exact mul_nonneg (by linarith [hρ.2]) (by linarith [hρ.2]))
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hDpos]))
    (Real.sqrt_nonneg _)

/-- The mode is the **unique** maximizer: for `ρ < 1/2`, at any other point of `(0, 1)` the
density is strictly below its value at `largePoolLossMode π ρ`. -/
theorem deriv_largePoolLossCDF_lt_at_mode (hρ : ρ ∈ Ioo 0 (1 / 2)) {x : ℝ} (hx : x ∈ Ioo 0 1)
    (hne : x ≠ largePoolLossMode π ρ) :
    deriv (largePoolLossCDF π ρ) x < deriv (largePoolLossCDF π ρ) (largePoolLossMode π ρ) := by
  have hρ01 : ρ ∈ Ioo 0 1 := ⟨hρ.1, by linarith [hρ.2]⟩
  have hxu : x = Phi (PhiInv x) := (Phi_PhiInv hx).symm
  have hnu : PhiInv x ≠ √(1 - ρ) * PhiInv π / (1 - 2 * ρ) := by
    intro h
    exact hne (by rw [hxu, h, largePoolLossMode])
  rw [largePoolLossMode, deriv_largePoolLossCDF hρ01 hx,
    deriv_largePoolLossCDF hρ01 (Phi_mem_Ioo _), hxu]
  rw [densityAtPhi (PhiInv x), densityAtPhi (√(1 - ρ) * PhiInv π / (1 - 2 * ρ))]
  have hd2 : 1 - 2 * ρ ≠ 0 := ne_of_gt (by linarith [hρ.2] : (0:ℝ) < 1 - 2 * ρ)
  have hnuN : (1 - 2 * ρ) * PhiInv x - √(1 - ρ) * PhiInv π ≠ 0 := by
    intro h
    refine hnu ?_
    rw [eq_div_iff hd2, mul_comm (PhiInv x) (1 - 2 * ρ)]
    linarith [h]
  have hD := modeExponentDiffDiv (π := π) hρ (PhiInv x)
  have hDpos : 0 < (-(√(1 - ρ) * (√(1 - ρ) * PhiInv π / (1 - 2 * ρ)) - PhiInv π) ^ 2 / (2 * ρ) +
        (√(1 - ρ) * PhiInv π / (1 - 2 * ρ)) ^ 2 / 2) -
      (-(√(1 - ρ) * PhiInv x - PhiInv π) ^ 2 / (2 * ρ) + PhiInv x ^ 2 / 2) := by
    rw [hD]
    refine div_pos (mul_pos (by linarith [hρ.2]) (sq_pos_of_ne_zero hnuN)) ?_
    exact mul_pos (by linarith [hρ.1])
      (by rw [pow_two]; exact mul_pos (by linarith [hρ.2]) (by linarith [hρ.2]))
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by linarith [hDpos]))
    (Real.sqrt_pos.2 (div_pos (by linarith [hρ.2] : (0:ℝ) < 1 - ρ) hρ.1))

end MathFin
