/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Analysis.Parabolic.MovingBoundary.Core
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # The Laplace transform of the one-sided heat kernel

After substituting u = (d/(2x))², the remaining Gaussian has the shifted
argument x − a/x with a = zd/2. For a positive, reflection x ↦ a/x accounts
for the second term in the Jacobian of the shift. At a = 0 the ordinary
half-line Gaussian integral applies directly.

## Main results

* `ray_lap`: for `d > 0` and `z ≥ 0`, `u ↦ exp (-z² u) ray d u` is integrable on `(0, ∞)` and
  `∫ u in (0, ∞), exp (-z² u) ray d u = exp (-z d)`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

Laplace transform, heat kernel, Gaussian integral, MSC 44A10, MSC 35K10, MSC 35R35, MSC 91G20,
JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper.Wall
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

/-- The positive-half-line Gaussian integral with coordinate `x - a / x`. -/
theorem integral_exp_neg_sub_div_sq_Ioi {a : ℝ} (ha : 0 ≤ a) :
    (∫ x in Ioi (0:ℝ), Real.exp (-(x-a/x)^2)) = Real.sqrt Real.pi / 2 := by
  have ray_reciprocal {a : ℝ} (ha : 0 < a) :
      (∫ x in Ioi (0:ℝ), Real.exp (-(x-a/x)^2)) =
        ∫ x in Ioi (0:ℝ), a/x^2 * Real.exp (-(x-a/x)^2) := by
    have hd : ∀ x ∈ Ioi (0:ℝ), HasDerivWithinAt (fun t => a/t) (-a/x^2) (Ioi 0) x := by
      intro x hx
      simpa using ((hasDerivAt_const x a).fun_div (hasDerivAt_id' x)
        (show 0 < x from hx).ne').hasDerivWithinAt (s := Ioi 0)
    have hin : InjOn (fun x => a/x) (Ioi (0:ℝ)) :=
      StrictAntiOn.injOn fun _ hx _ _ hxy => div_lt_div_of_pos_left ha hx hxy
    have him : (fun x => a/x) '' Ioi (0:ℝ) = Ioi 0 := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact div_pos ha hx
      · intro hy
        exact ⟨a/y, div_pos ha hy, div_div_cancel₀ ha.ne'⟩
    have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (f' := fun x => -a/x^2) hd hin (fun x => Real.exp (-(x-a/x)^2))
    rw [him] at h
    apply h.trans
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only
    rw [smul_eq_mul, div_div_cancel₀ ha.ne', neg_div, abs_neg,
      abs_of_nonneg (div_nonneg ha.le (sq_nonneg _)), sub_sq_comm]
  have ray_shift_image {a : ℝ} (ha : 0 < a) :
      (fun x => x - a/x) '' Ioi (0:ℝ) = univ := by
    apply eq_univ_of_forall
    intro y
    let r := Real.sqrt (y^2 + 4*a)
    have hr : -y < r := Real.lt_sqrt_of_sq_lt (by rw [neg_sq]; linarith)
    have hr2 : r^2 = y^2 + 4*a := Real.sq_sqrt (by positivity)
    have hp : 0 < (y+r)/2 := by linarith
    refine ⟨(y+r)/2, hp, ?_⟩
    dsimp only
    rw [sub_eq_iff_eq_add', ← sub_eq_iff_eq_add, eq_div_iff hp.ne']
    nlinarith
  rcases ha.eq_or_lt with h | ha
  · subst a
    simpa using integral_gaussian_Ioi 1
  let f := fun x => Real.exp (-(x-a/x)^2)
  have hf (x : ℝ) : 0 < f x := Real.exp_pos _
  have hd : ∀ x ∈ Ioi (0:ℝ), HasDerivWithinAt (fun t => t-a/t) (1+a/x^2) (Ioi 0) x := by
    intro x hx
    simpa [neg_div] using ((hasDerivAt_id' x).fun_sub
      ((hasDerivAt_const x a).fun_div (hasDerivAt_id' x)
        (show 0 < x from hx).ne')).hasDerivWithinAt (s := Ioi 0)
  have hin : InjOn (fun x => x-a/x) (Ioi (0:ℝ)) :=
    StrictMonoOn.injOn fun _ hx _ _ hxy =>
      sub_lt_sub hxy (div_lt_div_of_pos_left ha hx hxy)
  have hj (x : ℝ) : 0 ≤ a/x^2 := div_nonneg ha.le (sq_nonneg x)
  have h : (∫ x in Ioi (0:ℝ), (1+a/x^2) * f x) = Real.sqrt Real.pi := by
    have h₁ := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (f' := fun x => 1+a/x^2) hd hin (fun x => Real.exp (-1*x^2))
    rw [ray_shift_image ha, setIntegral_univ, integral_gaussian, div_one] at h₁
    refine Eq.trans ?_ h₁.symm
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x _
    dsimp only
    rw [smul_eq_mul, abs_of_nonneg (add_nonneg zero_le_one (hj _)), neg_one_mul]
  have hi : IntegrableOn (fun x : ℝ => (1+a/x^2)*f x) (Ioi 0) := by
    by_contra hn
    exact (Real.sqrt_pos.mpr Real.pi_pos).ne' (h.symm.trans (integral_undef hn))
  have hi₁ : IntegrableOn f (Ioi 0) := by
    refine Integrable.mono' hi (by unfold f; fun_prop) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (hf _).le, add_mul, one_mul]
    exact le_add_of_nonneg_right (mul_nonneg (hj x) (hf x).le)
  have hi₂ : IntegrableOn (fun x => a/x^2 * f x) (Ioi 0) := by
    refine Integrable.mono' hi (by unfold f; fun_prop) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hj _) (hf _).le), add_mul, one_mul]
    exact le_add_of_nonneg_left (hf x).le
  simp only [add_mul, one_mul, integral_add hi₁ hi₂] at h
  have hrec : (∫ x in Ioi 0, f x) = ∫ x in Ioi 0, a/x^2 * f x := ray_reciprocal ha
  rw [← hrec] at h
  exact (eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).mpr (by rw [mul_two]; exact h)

private theorem ray_var_integrand {d x : ℝ} (hd : 0 < d) (hx : 0 < x) (z : ℝ) :
    |-(d^2/(2*x^3))| * (Real.exp (-(z^2)*(d/(2*x))^2) * ray d ((d/(2*x))^2)) =
    (2 * Real.exp (-z*d) / Real.sqrt Real.pi) * Real.exp (-(x-z*d/2/x)^2) := by
  have hp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  rw [ray_eq (by positivity) d, Real.sqrt_sq (by positivity), abs_neg,
    abs_of_pos (by positivity)]
  have harg : -(z^2)*(d/(2*x))^2 + -(d^2)/(4*(d/(2*x))^2) =
      -z*d + -(x-z*d/2/x)^2 := by
    field_simp
    ring
  rw [mul_left_comm (Real.exp _), ← Real.exp_add, harg, Real.exp_add]
  field_simp

/-- The Laplace transform of the one-sided heat kernel, including zero frequency. -/
theorem ray_lap {d z : ℝ} (hd : 0 < d) (hz : 0 ≤ z) :
    IntegrableOn (fun u => Real.exp (-(z^2) * u) * ray d u) (Ioi 0) ∧
    (∫ u in Ioi 0, Real.exp (-(z^2) * u) * ray d u) = Real.exp (-z*d) := by
  have ray_var_image {d : ℝ} (hd : 0 < d) :
      (fun x => (d/(2*x))^2) '' Ioi (0:ℝ) = Ioi 0 := by
    ext u
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact pow_pos (div_pos hd (mul_pos two_pos hx)) _
    · intro hu
      have hs := Real.sqrt_pos.mpr (show 0 < u from hu)
      refine ⟨d/(2*Real.sqrt u), div_pos hd (by positivity), ?_⟩
      dsimp only
      rw [show d/(2*(d/(2*Real.sqrt u))) = Real.sqrt u by field_simp,
        Real.sq_sqrt (le_of_lt hu)]
  have hder : ∀ x ∈ Ioi (0:ℝ),
      HasDerivWithinAt (fun t => (d/(2*t))^2) (-(d^2/(2*x^3))) (Ioi 0) x := by
    intro x hx
    have hx' : 0 < x := hx
    have h := ((hasDerivAt_const x d).fun_div ((hasDerivAt_id' x).const_mul 2)
      (by positivity)).fun_pow 2
    apply HasDerivAt.hasDerivWithinAt
    convert! h using 1
    norm_num
    field_simp
  have hin : InjOn (fun x => (d/(2*x))^2) (Ioi (0:ℝ)) := by
    apply StrictAntiOn.injOn
    intro x hx y hy hxy
    exact pow_lt_pow_left₀ (div_lt_div_of_pos_left hd (mul_pos two_pos hx)
      (mul_lt_mul_of_pos_left hxy two_pos)) (div_pos hd (mul_pos two_pos hy)).le (by decide)
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (f' := fun x => -(d^2/(2*x^3))) hder hin (fun u => Real.exp (-(z^2)*u) * ray d u)
  rw [ray_var_image hd] at h
  have hval : (∫ u in Ioi 0, Real.exp (-(z^2) * u) * ray d u) = Real.exp (-z*d) := by
    calc
      _ = _ := h
      _ = ∫ x in Ioi (0:ℝ), (2 * Real.exp (-z*d) / Real.sqrt Real.pi) *
          Real.exp (-(x-z*d/2/x)^2) :=
        setIntegral_congr_fun measurableSet_Ioi fun x hx => ray_var_integrand hd hx z
      _ = _ := by
        rw [integral_const_mul, integral_exp_neg_sub_div_sq_Ioi (by positivity : 0 ≤ z*d/2)]
        have hp := Real.sqrt_pos.mpr Real.pi_pos
        field_simp
  refine ⟨?_, hval⟩
  by_contra hn
  exact (Real.exp_pos _).ne' (hval.symm.trans (integral_undef hn))

end
end MathFinLib.BlackScholes.AmericanPut.Hyper.Wall
