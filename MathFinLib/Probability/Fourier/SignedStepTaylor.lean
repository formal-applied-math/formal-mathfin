/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson, axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Taylor approximation of a signed two-point step

A step taking the values ±1 with mean `w` has explicit third and fourth centered moments.
Expanding its centered characteristic function gives a one-step error bound against the
Gaussian with the same moments of orders one and two. Scalar phase, damping and power
estimates control how that error propagates under a change of mean or variance or a power.

## Main definitions

* `centeredSignedMoment` is a centered moment of a signed two-point step with prescribed mean.

## Main results

* `iteratedDeriv_real_cexp_mul_const` computes every real derivative of a complex exponential.
* `norm_exp_phase_sub_decay_le` bounds the effect of changing the phase and increasing the damping.
* `norm_exp_ofReal_mul_I_sub_le_abs_sub` bounds the distance between phases by the angle difference.
* `norm_exp_ofReal_mul_I_sub_sum_le` bounds the Taylor remainder of `exp (i x)` of order `n` by
  `|x| ^ n / n!`.
* `norm_pow_sub_pow_le_of_norm_le` bounds the difference of powers using a common modulus bound.
* `norm_finsetProd_sub_finsetProd_le` bounds the distance of two products of factors of norm at most
  `1` by the sum of the distances of the factors.
* `exp_neg_sub_one_sub_le_sq_div_two` bounds the linearization error of the decaying exponential.
* `norm_gaussianCharacteristic_sub_le` bounds the effect of changing Gaussian mean and variance.
* `centeredSignedMoment_three` computes the skew term as the variance times `-2w`.
* `centeredSignedMoment_four` computes the fourth centered moment as `1 + 2w² - 3w⁴`.
* `norm_signedStepCharFun_sub_matchingGaussian_le` bounds the one-step error when `|w| ≤ ½`.

## References

* [P. Billingsley, *Probability and Measure*][Billingsley1995], §26, on characteristic functions.

## Tags

characteristic functions, Taylor expansion, Bernoulli distribution, MSC 60E10
-/

@[expose] public section

namespace Complex

open Finset

-- Take real derivatives using the restriction of scalars from ℂ to ℝ.
attribute [-instance] InnerProductSpace.toNormedSpace in
/-- The iterated real derivative of a complex exponential along the line with slope `c`. -/
theorem iteratedDeriv_real_cexp_mul_const (n : ℕ) (c : ℂ) :
    iteratedDeriv n (fun s : ℝ ↦ exp ((s : ℂ) * c)) =
      fun s : ℝ ↦ c ^ n * exp ((s : ℂ) * c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext s
    have h : HasDerivAt (fun s : ℝ ↦ exp ((s : ℂ) * c))
        (exp ((s : ℂ) * c) * c) s := by
      simpa only [id_eq, ofReal_one, one_mul] using
        (((hasDerivAt_id s).ofReal_comp).mul_const c).cexp
    rw [(h.const_mul (c ^ n)).deriv]
    ring

/-- The difference of two unit complex phases has norm at most the difference
of the corresponding real angles in absolute value. -/
theorem norm_exp_ofReal_mul_I_sub_le_abs_sub (x y : ℝ) :
    ‖exp ((x : ℂ) * I) - exp ((y : ℂ) * I)‖ ≤ |x - y| := by
  have hphase : exp ((x : ℂ) * I) - exp ((y : ℂ) * I) =
      exp ((y : ℂ) * I) * (exp ((↑(x - y) : ℂ) * I) - 1) := by
    rw [mul_sub, ← exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [hphase, norm_mul, norm_exp_ofReal_mul_I, one_mul]
  simpa only [mul_comm (↑(x - y) : ℂ) I, Real.norm_eq_abs] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := x - y))

/-- If two complex scalars have moduli at most `a`, their (n)-th powers differ by at
most `n * ‖z - q‖ * a^(n-1)`. -/
theorem norm_pow_sub_pow_le_of_norm_le (n : ℕ) {z q : ℂ} {a : ℝ}
    (hz : ‖z‖ ≤ a) (hq : ‖q‖ ≤ a) :
    ‖z ^ n - q ^ n‖ ≤ (n : ℝ) * ‖z - q‖ * a ^ (n - 1) := by
  have ha : 0 ≤ a := (norm_nonneg z).trans hz
  have hsum : ‖∑ j ∈ range n, z ^ j * q ^ (n - 1 - j)‖ ≤ (n : ℝ) * a ^ (n - 1) := calc
    _ ≤ ∑ j ∈ range n, ‖z ^ j * q ^ (n - 1 - j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ range n, a ^ (n - 1) := by
      refine sum_le_sum fun j hj ↦ ?_
      have hjn : j < n := mem_range.mp hj
      have hexp : j + (n - 1 - j) = n - 1 := by omega
      calc
        _ = ‖z‖ ^ j * ‖q‖ ^ (n - 1 - j) := by simp only [norm_mul, norm_pow]
        _ ≤ a ^ j * a ^ (n - 1 - j) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) hz _)
            (pow_le_pow_left₀ (norm_nonneg q) hq _) (pow_nonneg (norm_nonneg q) _)
            (pow_nonneg ha _)
        _ = _ := by rw [← pow_add, hexp]
    _ = _ := by simp [nsmul_eq_mul]
  rw [← geom_sum₂_mul, norm_mul]
  calc
    _ ≤ ((n : ℝ) * a ^ (n - 1)) * ‖z - q‖ :=
      mul_le_mul_of_nonneg_right hsum (norm_nonneg _)
    _ = _ := by ring

/-- The difference of two damped complex phases is bounded by the phase
difference and the nonnegative increase in damping, times the initial amplitude. -/
theorem norm_exp_phase_sub_decay_le (x y b d : ℝ) (hd : 0 ≤ d) :
    ‖exp ((x : ℂ) * I - b) - exp ((y : ℂ) * I - (↑(b + d) : ℂ))‖ ≤
      (|x - y| + d) * Real.exp (-b) := by
  let a : ℂ := Real.exp (-b)
  let h : ℂ := Real.exp (-d)
  let z := exp ((x : ℂ) * I)
  let w := exp ((y : ℂ) * I)
  have hz : exp ((x : ℂ) * I - b) = a * z := by
    simp only [a, z, ofReal_exp, ofReal_neg, ← exp_add]
    congr 1
    ring
  have hw : exp ((y : ℂ) * I - (↑(b + d) : ℂ)) = a * (h * w) := by
    simp only [a, h, w, ofReal_exp, ofReal_neg, ← exp_add, ofReal_add]
    congr 1
    ring
  have hh : ‖1 - h‖ ≤ d := by
    dsimp [h]
    have hexp : Real.exp (-d) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd)
    rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hexp)]
    linarith [Real.one_sub_le_exp_neg d]
  have hsub : ‖z - h * w‖ ≤ |x - y| + d := by
    have he : z - h * w = (z - w) + (1 - h) * w := by ring
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add (norm_exp_ofReal_mul_I_sub_le_abs_sub x y) ?_)
    simpa only [norm_mul, w, norm_exp_ofReal_mul_I, mul_one] using hh
  have ha : ‖a‖ = Real.exp (-b) := Complex.norm_of_nonneg (Real.exp_nonneg _)
  rw [hz, hw, ← mul_sub, norm_mul, ha, mul_comm (|x - y| + d)]
  exact mul_le_mul_of_nonneg_left hsub (Real.exp_nonneg _)

/-- The Gaussian characteristic exponents differ by a linear mean error and a
quadratic variance error, multiplied by the damping for the smaller variance. -/
theorem norm_gaussianCharacteristic_sub_le (m m' v v' t : ℝ) (hv : v ≤ v') :
    ‖exp ((↑(m * t) : ℂ) * I - ((v * t ^ 2 / 2 : ℝ) : ℂ)) -
      exp ((↑(m' * t) : ℂ) * I - ((v' * t ^ 2 / 2 : ℝ) : ℂ))‖ ≤
      (|m - m'| * |t| + (v' - v) * t ^ 2 / 2) * Real.exp (-(v * t ^ 2 / 2)) := by
  have hv0 : 0 ≤ v' - v := sub_nonneg.mpr hv
  have hd : 0 ≤ (v' - v) * t ^ 2 / 2 := by positivity
  have hwidth : v * t ^ 2 / 2 + (v' - v) * t ^ 2 / 2 = v' * t ^ 2 / 2 := by ring
  have h := norm_exp_phase_sub_decay_le (m * t) (m' * t) (v * t ^ 2 / 2)
    ((v' - v) * t ^ 2 / 2) hd
  simpa only [hwidth, ← sub_mul, abs_mul] using h

end Complex

section Remainder

open scoped Nat

/-- The Taylor remainder of order `n` of `exp (i x)` for real `x` is at most `|x| ^ n / n!`. -/
theorem Complex.norm_exp_ofReal_mul_I_sub_sum_le (x : ℝ) (n : ℕ) :
    ‖Complex.exp (x * Complex.I) - ∑ m ∈ Finset.range n, ((x : ℂ) * Complex.I) ^ m / (m ! : ℂ)‖
      ≤ |x| ^ n / n ! := by
  induction n generalizing x with
  | zero => simp [Complex.norm_exp_ofReal_mul_I]
  | succ n ih =>
    set f : ℝ → ℂ := fun s ↦ Complex.exp ((s * x : ℝ) * Complex.I) -
      ∑ m ∈ Finset.range (n + 1), (((s * x : ℝ) : ℂ) * Complex.I) ^ m / (m ! : ℂ) with hf
    set f' : ℝ → ℂ := fun s ↦ x * Complex.I * (Complex.exp ((s * x : ℝ) * Complex.I) -
      ∑ m ∈ Finset.range n, (((s * x : ℝ) : ℂ) * Complex.I) ^ m / (m ! : ℂ)) with hf'
    have h1 (s : ℝ) :
        HasDerivAt (fun s : ℝ ↦ (((s * x : ℝ) : ℂ) * Complex.I)) (x * Complex.I) s := by
      have := ((hasDerivAt_id s).mul_const x).ofReal_comp.mul_const Complex.I
      simpa using this
    have h2 (s : ℝ) : HasDerivAt f (f' s) s := by
      have h3 (m : ℕ) : HasDerivAt
          (fun s : ℝ ↦ (((s * x : ℝ) : ℂ) * Complex.I) ^ (m + 1) / ((m + 1)! : ℂ))
          (x * Complex.I * ((((s * x : ℝ) : ℂ) * Complex.I) ^ m / (m ! : ℂ))) s := by
        refine (((h1 s).pow (m + 1)).div_const _).congr_deriv ?_
        have hm : ((m ! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
        have hm' : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast m.succ_ne_zero
        rw [Nat.factorial_succ]
        push_cast
        field_simp
      have h4 := (h1 s).cexp.sub
        ((HasDerivAt.fun_sum (u := Finset.range n) fun m _ ↦ h3 m).add_const (1 : ℂ))
      refine (h4.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
      · simp only [hf', mul_sub, Finset.mul_sum]
        ring
      · simp [hf, Finset.sum_range_succ']
    have h5 (s : ℝ) : HasDerivAt (fun s : ℝ ↦ |x| ^ (n + 1) * s ^ (n + 1) / (n + 1)!)
        (|x| ^ (n + 1) * s ^ n / n !) s := by
      refine (((hasDerivAt_pow (n + 1) s).const_mul (|x| ^ (n + 1))).div_const _).congr_deriv ?_
      have hm : ((n ! : ℕ) : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
      rw [Nat.factorial_succ]
      push_cast
      field_simp
    have h6 := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := 1)
      (fun s _ ↦ (h2 s).continuousAt.continuousWithinAt) (fun s _ ↦ (h2 s).hasDerivWithinAt)
      (B := fun s ↦ |x| ^ (n + 1) * s ^ (n + 1) / (n + 1)!)
      (by simp [hf, Finset.sum_range_succ']) h5
      (fun s hs ↦ ?_) (Set.right_mem_Icc.2 zero_le_one)
    · simpa [hf] using h6
    · rw [hf', norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      calc |x| * _ ≤ |x| * (|s * x| ^ n / n !) := by gcongr; exact ih (s * x)
        _ = _ := by rw [abs_mul, abs_of_nonneg hs.1, mul_pow]; ring

/-- The distance of two products whose factors have norm at most `1` is at most the sum of the
distances of the factors. -/
theorem norm_finsetProd_sub_finsetProd_le {ι R : Type*} [NormedCommRing R] [NormOneClass R]
    (s : Finset ι) {a b : ι → R} (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have h1 : ‖∏ j ∈ s, b j‖ ≤ 1 := (Finset.norm_prod_le _ _).trans
      (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun j hj ↦ hb j (Finset.mem_insert_of_mem hj))
    have h2 := ih (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))
      fun j hj ↦ hb j (Finset.mem_insert_of_mem hj)
    calc ‖a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j‖
        = ‖(a i - b i) * ∏ j ∈ s, b j + a i * (∏ j ∈ s, a j - ∏ j ∈ s, b j)‖ := by
          congr 1; ring
      _ ≤ ‖a i - b i‖ * ‖∏ j ∈ s, b j‖ + ‖a i‖ * ‖∏ j ∈ s, a j - ∏ j ∈ s, b j‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ ‖a i - b i‖ * 1 + 1 * ∑ j ∈ s, ‖a j - b j‖ := by
          gcongr
          exact ha i (Finset.mem_insert_self i s)
      _ = _ := by ring

end Remainder

namespace Real

/-- For positive arguments the error of the linear approximation to the decaying
exponential lies between zero and the quadratic Taylor term. -/
theorem exp_neg_sub_one_sub_le_sq_div_two {d : ℝ} (hd : 0 ≤ d) :
    0 ≤ exp (-d) - (1 - d) ∧ exp (-d) - (1 - d) ≤ d ^ 2 / 2 := by
  refine ⟨sub_nonneg.mpr (one_sub_le_exp_neg d), ?_⟩
  let g := fun x : ℝ ↦ 1 - x + x * x / 2 - exp (-x)
  have hder (x : ℝ) : HasDerivAt g (-1 + x + exp (-x)) x := by
    have hneg := (hasDerivAt_id x).neg
    have he := (hasDerivAt_exp (-x)).comp x hneg
    have hp := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add
      (((hasDerivAt_id x).mul (hasDerivAt_id x)).div_const 2)
    convert hp.sub he using 1
    · rfl
    · dsimp
      ring
  have hmono : Monotone g :=
    monotone_of_hasDerivAt_nonneg hder (fun x ↦ by
      change 0 ≤ -1 + x + exp (-x)
      linarith [one_sub_le_exp_neg x])
  have hg0 : g 0 = 0 := by simp [g]
  have hgd := hmono hd
  rw [hg0] at hgd
  change 0 ≤ 1 - d + d * d / 2 - exp (-d) at hgd
  nlinarith

end Real

namespace MathFinLib

open Complex

open scoped Interval Nat

/-- The centered moment of a signed two-point step with mean `w`. -/
noncomputable def centeredSignedMoment (w : ℝ) (n : ℕ) : ℝ :=
  (1 + w) / 2 * (1 - w) ^ n + (1 - w) / 2 * (-1 - w) ^ n

/-- The third centered moment of the signed step is its variance times `-2w`. -/
theorem centeredSignedMoment_three (w : ℝ) :
    centeredSignedMoment w 3 = -2 * w * (1 - w ^ 2) := by
  unfold centeredSignedMoment
  ring

/-- The fourth centered moment of the signed step is `1 + 2w² - 3w⁴`. -/
theorem centeredSignedMoment_four (w : ℝ) :
    centeredSignedMoment w 4 = 1 + 2 * w ^ 2 - 3 * w ^ 4 := by
  unfold centeredSignedMoment
  ring

private theorem centeredSignedMoment_zero (w : ℝ) : centeredSignedMoment w 0 = 1 := by
  unfold centeredSignedMoment
  ring

private theorem centeredSignedMoment_one (w : ℝ) : centeredSignedMoment w 1 = 0 := by
  unfold centeredSignedMoment
  ring

private theorem centeredSignedMoment_two (w : ℝ) : centeredSignedMoment w 2 = 1 - w ^ 2 := by
  unfold centeredSignedMoment
  ring

private noncomputable def phaseCubic (x : ℝ) : ℂ :=
  1 + (x : ℂ) * I - ((x ^ 2 / 2 : ℝ) : ℂ) - ((x ^ 3 / 6 : ℝ) : ℂ) * I

private theorem norm_phase_sub_cubic_le (x : ℝ) :
    ‖exp ((x : ℂ) * I) - phaseCubic x‖ ≤ |x| ^ 4 / 24 := by
  let f := fun s : ℝ ↦ exp ((s : ℂ) * ((x : ℂ) * I))
  have hSmooth : ContDiff ℝ ⊤ f :=
    (ofRealCLM.contDiff.mul contDiff_const).cexp
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hdiff : UniqueDiffOn ℝ (Set.uIcc (0 : ℝ) 1) := uniqueDiffOn_uIcc zero_ne_one
  have hderiv (n : ℕ) (s : ℝ) (hs : s ∈ Set.uIcc (0 : ℝ) 1) :
      iteratedDerivWithin n f (Set.uIcc (0 : ℝ) 1) s =
        ((x : ℂ) * I) ^ n * f s := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hdiff (hSmooth.of_le le_top).contDiffAt hs]
    exact congrFun (Complex.iteratedDeriv_real_cexp_mul_const n ((x : ℂ) * I)) s
  have hpoly : taylorWithinEval f 3 (Set.uIcc (0 : ℝ) 1) 0 1 = phaseCubic x := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, taylorWithinEval_succ, taylorWithinEval_succ,
      taylorWithinEval_succ, taylor_within_zero_eval]
    simp only [hderiv _ _ (Set.left_mem_uIcc), sub_zero, one_pow, f, ofReal_zero,
      zero_mul, exp_zero, mul_one, phaseCubic, real_smul, ofReal_inv, ofReal_mul,
      ofReal_natCast, Nat.factorial]
    norm_num
    have hI3 : I ^ 3 = -I := by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, I_sq]; ring
    simp only [mul_pow, I_sq, hI3]
    ring
  have hrem := taylor_integral_remainder
    (f := f) (x₀ := 0) (x := 1) (n := 3) (hSmooth.of_le le_top).contDiffOn
  rw [hpoly] at hrem
  have hfnorm (s : ℝ) : ‖f s‖ = 1 := by
    simpa only [f, ofReal_mul, mul_assoc] using norm_exp_ofReal_mul_I (s * x)
  have hformula (s : ℝ) (hs : s ∈ Set.uIcc (0 : ℝ) 1) :
      ‖(((1 - s) ^ 3 / (3 ! : ℕ) : ℝ)) •
        iteratedDerivWithin (3 + 1) f (Set.uIcc (0 : ℝ) 1) s‖ =
        (1 - s) ^ 3 * (|x| ^ 4 / 6) := by
    have hs' := (Set.uIcc_of_le h01 ▸ hs).2
    rw [hderiv _ _ hs, norm_smul, norm_mul, hfnorm, mul_one, norm_pow, norm_mul,
      norm_real, Real.norm_eq_abs, norm_I, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    norm_num
    ring
  have hcubic : (∫ s : ℝ in 0..1, (1 - s) ^ 3) = 1 / 4 := by
    rw [intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ s ^ 3) 1,
      integral_pow]
    norm_num
  have hbound := intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume) h01
    (f := fun s : ℝ ↦ ((1 - s) ^ 3 / (3 ! : ℕ) : ℝ) •
      iteratedDerivWithin (3 + 1) f (Set.uIcc (0 : ℝ) 1) s)
  have heval := intervalIntegral.integral_congr (μ := MeasureTheory.volume) hformula
  rw [heval, intervalIntegral.integral_mul_const, hcubic] at hbound
  have hf1 : f 1 = exp ((x : ℂ) * I) := by simp [f]
  rw [← hf1, hrem]
  exact hbound.trans_eq (by ring)

private noncomputable def signedAverage (w : ℝ) (plus minus : ℂ) : ℂ :=
  (↑((1 + w) / 2 : ℝ) : ℂ) * plus + (↑((1 - w) / 2 : ℝ) : ℂ) * minus

private noncomputable def centeredStep (w u : ℝ) : ℂ :=
  signedAverage w (exp (((u * (1 - w) : ℝ) : ℂ) * I)) (exp (((u * (-1 - w) : ℝ) : ℂ) * I))

private theorem signedAverage_cubic (w u : ℝ) :
    signedAverage w (phaseCubic (u * (1 - w))) (phaseCubic (u * (-1 - w))) =
      1 - (((1 - w ^ 2) * u ^ 2 / 2 : ℝ) : ℂ) +
        ((w * (1 - w ^ 2) * u ^ 3 / 3 : ℝ) : ℂ) * I := by
  have h : signedAverage w (phaseCubic (u * (1 - w))) (phaseCubic (u * (-1 - w))) =
      ((centeredSignedMoment w 0 : ℝ) : ℂ) +
        ((u * centeredSignedMoment w 1 : ℝ) : ℂ) * I -
        ((u ^ 2 * centeredSignedMoment w 2 / 2 : ℝ) : ℂ) -
        ((u ^ 3 * centeredSignedMoment w 3 / 6 : ℝ) : ℂ) * I := by
    unfold signedAverage phaseCubic centeredSignedMoment
    push_cast
    ring
  rw [h, centeredSignedMoment_zero, centeredSignedMoment_one, centeredSignedMoment_two,
    centeredSignedMoment_three]
  push_cast
  ring

private theorem norm_centeredStep_sub_cubic_le (w u : ℝ) (hw : |w| ≤ 1 / 2) :
    ‖centeredStep w u -
      (1 - (((1 - w ^ 2) * u ^ 2 / 2 : ℝ) : ℂ) +
        ((w * (1 - w ^ 2) * u ^ 3 / 3 : ℝ) : ℂ) * I)‖ ≤ |u| ^ 4 / 16 := by
  let x := u * (1 - w)
  let y := u * (-1 - w)
  let p := (1 + w) / 2
  let q := (1 - w) / 2
  have hp : 0 ≤ p := by dsimp [p]; linarith [(abs_le.mp hw).1]
  have hq : 0 ≤ q := by dsimp [q]; linarith [(abs_le.mp hw).2]
  have hw2 : w ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [← sq_abs w]
    exact pow_le_pow_left₀ (abs_nonneg w) hw 2
  have hmoment : centeredSignedMoment w 4 ≤ 3 / 2 := by
    rw [centeredSignedMoment_four]
    nlinarith only [hw2, pow_nonneg (sq_nonneg w) 2]
  rw [← signedAverage_cubic]
  have hdiff : centeredStep w u - signedAverage w (phaseCubic x) (phaseCubic y) =
      (p : ℂ) * (exp ((x : ℂ) * I) - phaseCubic x) +
        (q : ℂ) * (exp ((y : ℂ) * I) - phaseCubic y) := by
    unfold centeredStep signedAverage
    change (p : ℂ) * exp ((x : ℂ) * I) + (q : ℂ) * exp ((y : ℂ) * I) -
      ((p : ℂ) * phaseCubic x + (q : ℂ) * phaseCubic y) = _
    ring
  change ‖centeredStep w u - signedAverage w (phaseCubic x) (phaseCubic y)‖ ≤ _
  rw [hdiff]
  calc
    _ ≤ p * ‖exp ((x : ℂ) * I) - phaseCubic x‖ +
        q * ‖exp ((y : ℂ) * I) - phaseCubic y‖ := by
      simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp,
        abs_of_nonneg hq] using
        norm_add_le ((p : ℂ) * (exp ((x : ℂ) * I) - phaseCubic x))
          ((q : ℂ) * (exp ((y : ℂ) * I) - phaseCubic y))
    _ ≤ p * (|x| ^ 4 / 24) + q * (|y| ^ 4 / 24) :=
      add_le_add (mul_le_mul_of_nonneg_left (norm_phase_sub_cubic_le x) hp)
        (mul_le_mul_of_nonneg_left (norm_phase_sub_cubic_le y) hq)
    _ = |u| ^ 4 * centeredSignedMoment w 4 / 24 := by
      have abs_pow_four (a : ℝ) : |a| ^ 4 = a ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
      dsimp [x, y, p, q, centeredSignedMoment]
      rw [abs_mul, abs_mul, mul_pow, mul_pow, abs_pow_four (1 - w), abs_pow_four (-1 - w)]
      ring
    _ ≤ |u| ^ 4 * (3 / 2) / 24 := by gcongr
    _ = _ := by ring

private theorem signedStep_eq_rotation_mul_centered (w u : ℝ) :
    (Real.cos u : ℂ) + ((w * Real.sin u : ℝ) : ℂ) * I =
      exp (((w * u : ℝ) : ℂ) * I) * centeredStep w u := by
  symm
  unfold centeredStep signedAverage
  rw [mul_add, mul_left_comm _ (↑((1 + w) / 2 : ℝ) : ℂ),
    mul_left_comm _ (↑((1 - w) / 2 : ℝ) : ℂ), ← exp_add, ← exp_add]
  have hp : ((w * u : ℝ) : ℂ) * I + ((u * (1 - w) : ℝ) : ℂ) * I = (u : ℂ) * I := by
    push_cast
    ring
  have hq : ((w * u : ℝ) : ℂ) * I + ((u * (-1 - w) : ℝ) : ℂ) * I = -(u : ℂ) * I := by
    push_cast
    ring
  rw [hp, hq, exp_mul_I, exp_mul_I, cos_neg, sin_neg, ← ofReal_cos, ← ofReal_sin]
  push_cast
  ring

/-- For bias at most one half in absolute value, the signed two-point step and its
mean- and variance-matched Gaussian have cubic and quartic characteristic-function error. -/
theorem norm_signedStepCharFun_sub_matchingGaussian_le (w u : ℝ) (hw : |w| ≤ 1 / 2) :
    ‖(Real.cos u : ℂ) + ((w * Real.sin u : ℝ) : ℂ) * I -
        exp (((w * u : ℝ) : ℂ) * I) *
          ((Real.exp (-((1 - w ^ 2) * u ^ 2 / 2)) : ℝ) : ℂ)‖ ≤
      |w| * |u| ^ 3 / 3 + 3 * |u| ^ 4 / 16 := by
  let v := 1 - w ^ 2
  let d := v * u ^ 2 / 2
  let g : ℂ := Real.exp (-d)
  let linear : ℂ := ↑(1 - d : ℝ)
  let cubic : ℂ := ((w * v * u ^ 3 / 3 : ℝ) : ℂ) * I
  have hv : 0 ≤ v := by
    have hw2 : w ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [← sq_abs w]
      exact pow_le_pow_left₀ (abs_nonneg w) hw 2
    dsimp [v]
    nlinarith only [hw2]
  have hv1 : v ≤ 1 := sub_le_self _ (sq_nonneg _)
  have hd : 0 ≤ d := by positivity
  have hd1 : d ≤ u ^ 2 / 2 := by
    have h := mul_le_mul_of_nonneg_right hv1 (sq_nonneg u)
    simpa only [one_mul] using div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 2)
  have hgauss : ‖linear - g‖ ≤ |u| ^ 4 / 8 := by
    have hexp := Real.exp_neg_sub_one_sub_le_sq_div_two hd
    dsimp [linear, g]
    rw [← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonpos (by linarith only [hexp.1])]
    have hd2 := pow_le_pow_left₀ hd hd1 2
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]
    nlinarith only [hexp.2, hd2]
  have hcubic : ‖cubic‖ ≤ |w| * |u| ^ 3 / 3 := by
    dsimp [cubic]
    rw [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
      abs_mul, abs_pow, abs_of_nonneg hv, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    have h := mul_le_mul_of_nonneg_left hv1 (abs_nonneg w)
    gcongr
    simpa only [mul_one] using h
  have hcenter : ‖centeredStep w u - (linear + cubic)‖ ≤ |u| ^ 4 / 16 := by
    simpa only [linear, cubic, d, v, ofReal_sub, ofReal_one] using
      norm_centeredStep_sub_cubic_le w u hw
  have hdecomp : centeredStep w u - g =
      (centeredStep w u - (linear + cubic)) + (cubic + (linear - g)) := by ring
  rw [signedStep_eq_rotation_mul_centered]
  change ‖exp (((w * u : ℝ) : ℂ) * I) * centeredStep w u - exp (((w * u : ℝ) : ℂ) * I) * g‖ ≤ _
  rw [← mul_sub, norm_mul, norm_exp_ofReal_mul_I, one_mul, hdecomp]
  exact (norm_add_le _ _).trans <|
    (add_le_add hcenter ((norm_add_le _ _).trans (add_le_add hcubic hgauss))).trans_eq
      (by ring)

end MathFinLib
