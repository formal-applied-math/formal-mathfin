/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.StochVol.Heston.RiccatiIdentification
public import MathFinLib.Models.StochVol.HestonCharacteristic
public import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The logarithm branch of the Heston characteristic function

On the characteristic axis the principal square root of the discriminant has real part
at least the absolute value of its imaginary part. A damped rotation with that root cannot
cross the logarithm's cut for the Heston coefficient with nonnegative real part.

## Main results

* `riccati_log_arg_mem_slitPlane` controls the logarithm along the decaying Riccati flow.
* `globalAffineTransform_eq_trap_characteristic` identifies the explicit transform at every
  nonzero characteristic frequency.

## References

* [S. Heston, *A closed-form solution for options with stochastic volatility*][Heston1993]

## Tags

Heston model, Riccati equation, characteristic function, complex logarithm, MSC 91G20
-/

@[expose] public section

namespace MathFinLib.Heston

/-- A decaying root in the sector around the positive real axis keeps the principal logarithm
argument off its cut throughout every nonnegative horizon. -/
theorem riccati_log_arg_mem_slitPlane {b d : ℂ} (hb : 0 ≤ b.re) (ha : 0 < d.re)
    (hc : |d.im| ≤ d.re) {t : ℝ} (ht : 0 ≤ t) :
    1 - (b - d) / (b + d) * Complex.exp (-d * t) ∈ Complex.slitPlane := by
  let g := (b - d) / (b + d)
  have hbd : b + d ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.zero_re] at this
    linarith
  have hbg : b * (1 - g) = d * (1 + g) := by
    dsimp [g]
    field_simp
    ring
  by_contra hcut
  change 1 - g * Complex.exp (-d * t) ∉ Complex.slitPlane at hcut
  rw [Complex.mem_slitPlane_iff] at hcut
  push Not at hcut
  let x := (g * Complex.exp (-d * t)).re
  have hx : 1 ≤ x := by
    simpa [x, Complex.sub_re] using sub_nonpos.mp hcut.1
  have hz : g * Complex.exp (-d * t) = (x : ℂ) := by
    apply Complex.ext
    · rfl
    · have hi := hcut.2
      simp only [Complex.sub_im, Complex.one_im, zero_sub, neg_eq_zero] at hi
      exact hi
  have hg : g = (x : ℂ) * Complex.exp (d * t) := by
    rw [← hz, mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero, mul_one]
  rcases ht.eq_or_lt with hzero | htpos
  · subst t
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hg
    have hreal := congrArg Complex.re hbg
    rw [hg] at hreal
    simp [Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.sub_im, Complex.add_im] at hreal
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hb (sub_nonpos.mpr hx),
      mul_pos ha (by linarith : 0 < 1 + x)]
  let a := d.re
  let c := d.im
  let R := x * Real.exp (a * t)
  have hR : Real.exp (a * t) ≤ R := le_mul_of_one_le_left (Real.exp_nonneg _) hx
  have hRp : 0 < R := (Real.exp_pos _).trans_le hR
  have hgN : ‖g‖ = R := by
    rw [hg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ x),
      Complex.norm_exp]
    simp [R, a, Complex.mul_re]
  have hgI : g.im = R * Real.sin (c * t) := by
    rw [hg]
    simp [R, a, c, Complex.mul_im, Complex.mul_re, Complex.exp_im, mul_assoc]
  have henergy : 0 ≤ a * (1 - R ^ 2) - 2 * c * R * Real.sin (c * t) := by
    have he := congrArg Complex.re (congrArg (fun z : ℂ ↦ z * star (1 - g)) hbg)
    simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.sub_re, Complex.star_def] at he
    have hnorm := Complex.sq_norm g
    rw [hgN, Complex.normSq_apply] at hnorm
    change 0 ≤ d.re * (1 - R ^ 2) - 2 * d.im * R * Real.sin (c * t)
    rw [show 2 * d.im * R * Real.sin (c * t) = 2 * d.im * g.im by rw [hgI]; ring]
    nlinarith [mul_nonneg hb (add_nonneg (sq_nonneg (1 - g.re)) (sq_nonneg g.im)),
      congrArg (fun y : ℝ ↦ d.re * y) hnorm]
  have hexp : Real.exp (a * t) * Real.exp (-(a * t)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hhyp : 2 * R * Real.sinh (a * t) ≤ R ^ 2 - 1 := by
    rw [Real.sinh_eq]
    nlinarith [mul_nonneg (sub_nonneg.mpr hR)
      (add_nonneg hRp.le (Real.exp_nonneg (-(a * t))))]
  have hcSin : -(c * Real.sin (c * t)) ≤ a ^ 2 * t := by
    calc _ ≤ |c * Real.sin (c * t)| := neg_le_abs _
         _ = |c| * |Real.sin (c * t)| := abs_mul _ _
         _ ≤ |c| * |c * t| := mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs) (abs_nonneg c)
         _ = |c| ^ 2 * t := by rw [abs_mul, abs_of_pos htpos]; ring
         _ ≤ a ^ 2 * t := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg c) hc 2) htpos.le
  have hstrict := mul_lt_mul_of_pos_left (Real.self_lt_sinh_iff.mpr (mul_pos ha htpos)) ha
  have hlast : 0 < 2 * R * (a * Real.sinh (a * t) + c * Real.sin (c * t)) := by
    apply mul_pos (mul_pos (by norm_num) hRp)
    nlinarith
  nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hhyp)]

/-- At a nonzero real frequency the principal discriminant root has positive real part and
lies in the closed sector defined by the absolute imaginary part. -/
theorem hestonDisc_characteristic_root {κ ξ ρ k : ℝ} (hξ : 0 < ξ) (hρ : |ρ| ≤ 1) (hk : k ≠ 0) :
    let d := (hestonDisc κ ξ ρ (Complex.I * k)).sqrt
    d ^ 2 = hestonDisc κ ξ ρ (Complex.I * k) ∧ 0 < d.re ∧ |d.im| ≤ d.re := by
  let z := hestonDisc κ ξ ρ (Complex.I * k)
  change z.sqrt ^ 2 = z ∧ 0 < z.sqrt.re ∧ |z.sqrt.im| ≤ z.sqrt.re
  have hs : z.sqrt ^ 2 = z := Complex.cpow_nat_inv_pow z (n := 2) (by decide)
  have hr : z.re = κ ^ 2 + (ξ * k) ^ 2 * (1 - ρ ^ 2) := by
    simp [z, hestonDisc, hestonCoeff, pow_two, Complex.mul_re, Complex.mul_im]
    ring
  have hi : z.im = ξ * k * (ξ - 2 * κ * ρ) := by
    simp [z, hestonDisc, hestonCoeff, pow_two, Complex.mul_re, Complex.mul_im]
    ring
  have hnon : 0 ≤ (ξ * k) ^ 2 * (1 - ρ ^ 2) := mul_nonneg (sq_nonneg _) (by
    have := abs_le.mp hρ
    nlinarith [mul_nonneg (sub_nonneg.mpr this.2) (by linarith [this.1] : 0 ≤ 1 + ρ)])
  have hzr : 0 ≤ z.re := hr ▸ add_nonneg (sq_nonneg _) hnon
  have hz : z ≠ 0 := fun h ↦ by
    rw [h, Complex.zero_re] at hr
    have hκ : κ = 0 := by nlinarith [sq_nonneg κ]
    rw [h, Complex.zero_im, hκ] at hi
    simp only [mul_zero, zero_mul, sub_zero] at hi
    exact (mul_ne_zero (mul_ne_zero hξ.ne' hk) hξ.ne') hi.symm
  have hd : 0 < z.sqrt.re := by
    rw [Complex.sqrt, Complex.cpow_inv_two_re]
    exact Real.sqrt_pos.mpr (by linarith [norm_pos_iff.mpr hz])
  refine ⟨hs, hd, ?_⟩
  have hr' := congrArg Complex.re hs
  rw [pow_two, Complex.mul_re] at hr'
  apply (sq_le_sq₀ (abs_nonneg _) hd.le).mp
  rw [sq_abs]
  nlinarith

/-- For nonzero characteristic frequency, the global Riccati flow coincides with the decaying
root and principal-log coefficients of the little-Heston-trap transform. -/
theorem globalAffineTransform_eq_trap_characteristic (p : Parameters) {k T : ℝ}
    (hk : k ≠ 0) (hT : 0 ≤ T) (hξ : 0 < p.xi) (hκ : 0 ≤ p.kappa) (hρ : |p.rho| ≤ 1)
    (x v : ℝ) :
    let u := Complex.I * (k : ℂ)
    globalAffineTransform p u 0 x v T = hestonTrapTransform (p.r - p.q) p.kappa p.theta p.xi
      p.rho u (hestonDisc p.kappa p.xi p.rho u).sqrt T 0 x v := by
  let u := Complex.I * (k : ℂ)
  let d := (hestonDisc p.kappa p.xi p.rho u).sqrt
  let b := hestonCoeff p.kappa p.xi p.rho u
  have hbr : b.re = p.kappa := by simp [b, hestonCoeff, u, Complex.mul_re, Complex.mul_im]
  obtain ⟨hd, ha, hc⟩ := hestonDisc_characteristic_root (κ := p.kappa) hξ hρ hk
  have hbd : b + d ≠ 0 := fun hz ↦ by
    have he := congrArg Complex.re hz
    rw [Complex.add_re, Complex.zero_re, hbr] at he
    change 0 < d.re at ha
    linarith
  have hsl (s : ℝ) (hs : 0 ≤ s) : 1 - hestonTrapG p.kappa p.xi p.rho u d * hestonTrapE d s
      ∈ Complex.slitPlane := riccati_log_arg_mem_slitPlane (b := b) (hbr.symm ▸ hκ) ha hc hs
  have hu : inClosedLaplaceStrip u := by simp [inClosedLaplaceStrip, u, Complex.mul_re]
  let D := hestonTrapD p.kappa p.xi p.rho u d
  let C := hestonTrapC (p.r - p.q) p.kappa p.theta p.xi p.rho u d
  have heD : Set.EqOn (globalLaplaceD p u 0) D (Set.Icc 0 T) := by
    apply eqOn_of_quadratic_riccati (A := (p.xi : ℂ) ^ 2 / 2)
      (B := (p.rho : ℂ) * p.xi * u - p.kappa) (C := (u ^ 2 - u) / 2)
      (by simp [D, globalLaplaceD_zero, hestonTrapD_zero])
    · intro s hs
      apply (hasDerivAt_globalLaplaceD p u 0 hξ hρ hu (by simp) s hs.1).congr_deriv
      unfold laplaceRhs laplaceB laplaceA laplaceConstant
      push_cast
      ring
    · intro s hs
      apply (hasDerivAt_hestonTrapD_of_mem_slitPlane p.kappa p.xi p.rho u d s hξ.ne' hd hbd
        (hsl s hs.1)).congr_deriv
      dsimp [D]
      ring
  have hCd (s : ℝ) (hs : s ∈ Set.Icc 0 T) := hasDerivAt_hestonTrapC_of_mem_slitPlane
    (p.r - p.q) p.kappa p.theta p.xi p.rho u d s hξ.ne' hbd (hsl s hs.1)
  have hGd (s : ℝ) (hs : s ∈ Set.Icc 0 T) := hasDerivAt_globalLaplaceC p u 0 hξ hρ hu
    (by simp) s hs.1
  have heC : Set.EqOn (globalLaplaceC p u 0) C (Set.Icc 0 T) := by
    apply eq_of_has_deriv_right_eq
      (fun s hs ↦ (hGd s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) _
      (fun s hs ↦ (hGd s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hCd s hs).continuousAt.continuousWithinAt)
      (by simp [C, globalLaplaceC_zero, hestonTrapC_zero])
    intro s hs
    apply (hCd s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt.congr_deriv
    rw [heD ⟨hs.1, hs.2.le⟩]
    simp [laplaceCarry, modelA, D]
  change globalAffineTransform p u 0 x v T = hestonTrapTransform _ _ _ _ _ u d T 0 x v
  simp only [globalAffineTransform, hestonTrapTransform, hestonProfileC, sub_zero,
    heC (show T ∈ Set.Icc 0 T from ⟨hT, le_rfl⟩),
    heD (show T ∈ Set.Icc 0 T from ⟨hT, le_rfl⟩), C, D]

end MathFinLib.Heston
