/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Wall.Solve
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Wall.Velocity
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Wall.Kernel
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Wall.Flux
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # The actual velocity solves the radial integral equation on positive real times

Let `D` satisfy the wall `Model` with continued cost `Q`, and fix `T > 0`. On the positive real
ray `w = t > 0`, the normalized velocity `actual T` makes the radial travel integral equal to
the drop `F T - F (T + t)` of the gap, makes the continued cost equal to `q (F (T + t))`, and is
a fixed point of the operator `phi`. The proof substitutes the layer height by a fraction of
the time interval `(T, T + t)`.

## Main results

* `Wall.Data.travel_actual`: `travel ρ T (actual T) t = F T - F (T + t)`.
* `Wall.Data.cost_actual`: `costAt Q T (actual T) t = q (F (T + t))`.
* `Wall.Data.phi_actual`: `phi Q T (actual T) t = actual T t`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

exercise boundary, free boundary, integral equation, boundary velocity, heat kernel,
MSC 35R35, MSC 35K10, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper.Wall.Data
open Filter Set MeasureTheory
open scoped Topology
noncomputable section

variable {D : Data} {Q : ℂ → ℂ} {T t : ℝ}

/-- The change from layer height to a fraction of the most recent time interval. -/
private theorem layer_substitution (hm : D.Model Q) (ht : 0 < T) (hu : 0 < t)
    (g : ℝ → ℝ) :
    (∫ y in Ioo (D.F (T+t)) (D.F T), g y) =
      t * ∫ s in Ioo (0:ℝ) 1,
        Real.exp (-D.ρ*(T+s*t)) * D.V (T+s*t) * g (D.F (T+s*t)) := by
  let f (s : ℝ) := D.F (T+s*t)
  let f' (s : ℝ) := -Real.exp (-D.ρ*(T+s*t)) * D.V (T+s*t) * t
  have hpos {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : 0 < T+s*t :=
    add_pos ht (mul_pos hs.1 hu)
  have hder (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : HasDerivWithinAt f (f' s) (Ioo 0 1) s := by
    have h : HasDerivAt (fun r => T+r*t) t s := by
      simpa only [one_mul] using ((hasDerivAt_id' s).mul_const t).const_add T
    exact ((D.velocity hm.exterior hm.lip (hpos hs)).comp s h).hasDerivWithinAt
  have hanti : AntitoneOn f (Ioo 0 1) := by
    intro r hr s hs hrs
    exact D.anti.antitoneOn (hpos hr) (hpos hs)
      (add_le_add_right (mul_le_mul_of_nonneg_right hrs hu.le) _)
  have himg : f '' Ioo 0 1 = Ioo (D.F (T+t)) (D.F T) := by
    ext y
    constructor
    · rintro ⟨s,hs,rfl⟩
      exact ⟨D.anti (hpos hs) (add_pos ht hu)
        (add_lt_add_right (mul_lt_of_lt_one_left hu hs.2) _),
        D.anti ht (hpos hs) (lt_add_of_pos_right _ (mul_pos hs.1 hu))⟩
    intro hy
    have hy0 := (D.pos (add_pos ht hu)).trans hy.1
    have h₁ := (D.before hy0 ht).mpr hy.2
    have h₂ := (D.east hy0 (add_pos ht hu)).mpr hy.1
    refine ⟨(D.τ y-T)/t,
      ⟨div_pos (sub_pos.mpr h₁) hu, (div_lt_one hu).mpr (by linarith)⟩, ?_⟩
    unfold f
    rw [div_mul_cancel₀ _ hu.ne', add_sub_cancel, D.hit hy0 (ht.trans h₁)]
  rw [← himg, integral_image_eq_integral_deriv_smul_of_antitoneOn measurableSet_Ioo hder hanti,
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s _
  dsimp only [f,f',smul_eq_mul]
  ring

theorem travel_actual (hm : D.Model Q) {T : ℝ} (ht : 0 < T) {t : ℝ} (hu : 0 < t) :
    travel D.ρ T (D.actual T) t = ((D.F T - D.F (T+t) : ℝ) : ℂ) := by
  have h := layer_substitution hm ht hu (fun _ => 1)
  have hf := D.anti ht (add_pos ht hu) (lt_add_of_pos_right T hu)
  rw [setIntegral_const, Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr hf.le),
    smul_eq_mul,mul_one] at h
  simp only [mul_one] at h
  rw [travel,h,Complex.ofReal_mul,← integral_complex_ofReal]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s _
  simp [actual,Complex.ofReal_exp,Complex.mul_re]

theorem cost_actual (hm : D.Model Q) {T : ℝ} (ht : 0 < T) {t : ℝ} (hu : 0 < t) :
    D.costAt Q T (D.actual T) t = (D.q (D.F (T+t)) : ℂ) := by
  rw [costAt, travel_actual hm ht hu, Complex.ofReal_sub, sub_sub_cancel, hm.extends_q]

private theorem old_actual (hm : D.Model Q) (ht : 0 < T) (hu : 0 < t) :
    D.old T t (travel D.ρ T (D.actual T) t) =
      ((D.M * ray (D.L - D.F (T+t)) (T+t) -
        ∫ y in Ioo (D.F T) D.L, ray (y-D.F (T+t)) (T+t-D.τ y) * D.mass y : ℝ) : ℂ) := by
  have heq (x : ℝ) : ((x-D.F T : ℝ) : ℂ) + travel D.ρ T (D.actual T) t =
      ((x-D.F (T+t) : ℝ) : ℂ) := by
    rw [travel_actual hm ht hu,← Complex.ofReal_add,sub_add_sub_cancel]
  rw [old, heq, ← Complex.ofReal_add, kernel_real _ (add_pos ht hu), Complex.ofReal_sub,
    Complex.ofReal_mul, ← integral_complex_ofReal]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro y hy
  have hy0 := (D.pos ht).trans hy.1
  have hyt := (D.east hy0 ht).mpr hy.1
  have hy' : 0 < T+t-D.τ y := by linarith
  dsimp only
  rw [heq, ← Complex.ofReal_add, show T-D.τ y+t = T+t-D.τ y by ring,
    kernel_real _ hy', Complex.ofReal_mul]

private theorem recent_actual (hm : D.Model Q) (ht : 0 < T) (hu : 0 < t) :
    recent (travel D.ρ T (D.actual T)) (D.costAt Q T (D.actual T) * D.actual T) t =
      ((∫ y in Ioo (D.F (T+t)) (D.F T),
        ray (y-D.F (T+t)) (T+t-D.τ y) * D.mass y : ℝ) : ℂ) := by
  rw [recent, layer_substitution hm ht hu, Complex.ofReal_mul, ← integral_complex_ofReal]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  have hst := mul_pos hs.1 hu
  have hr := add_pos ht hst
  have hlag : 0 < (1-s)*t := mul_pos (sub_pos.mpr hs.2) hu
  have hdiff : hover (travel D.ρ T (D.actual T)) t s =
      ((D.F (T+s*t) - D.F (T+t) : ℝ) : ℂ) := by
    rw [hover,← Complex.ofReal_mul,travel_actual hm ht hu,travel_actual hm ht hst,
      ← Complex.ofReal_sub]
    congr 1
    ring
  dsimp only
  rw [hdiff,← Complex.ofReal_mul, kernel_real _ hlag,Pi.mul_apply,← Complex.ofReal_mul,
    cost_actual hm ht hst,actual,Complex.ofReal_re,mass,D.time hr,
    show T+t-(T+s*t) = (1-s)*t by ring]
  have he : Real.exp (-D.ρ*(T+s*t)) * Real.exp (D.ρ*(T+s*t)) = 1 := by
    rw [← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero]
  simp only [← Complex.ofReal_mul]
  congr 1
  conv_lhs =>
    rw [← one_mul (ray _ _ * _)]
    lhs
    rw [← he]
  ring

private theorem split_layers (hm : D.Model Q) (ht : 0 < T) (hu : 0 < t) :
    let g := fun y => ray (y-D.F (T+t)) (T+t-D.τ y) * D.mass y
    (∫ y in Ioo 0 D.L, g y) =
      (∫ y in Ioo (D.F (T+t)) (D.F T), g y) + ∫ y in Ioo (D.F T) D.L, g y := by
  intro g
  have h := add_pos ht hu
  have hp := D.pos h
  have ha := D.anti ht h (lt_add_of_pos_right T hu)
  have hb := D.lt ht
  have hi : IntegrableOn g (Ioo 0 D.L) := D.J_integ hm.lip h
  have h0 : (∫ y in Ioo 0 (D.F (T+t)), g y) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro y hy
    have htau := ((D.before hy.1 h).mpr hy.2).le
    unfold g
    rw [ray_zero (sub_nonpos.mpr htau),zero_mul]
  have hsplit {a b c : ℝ} (h1 : 0 ≤ a) (h2 : a ≤ b) (h3 : b ≤ c) (h4 : c ≤ D.L) :
      (∫ y in Ioo a c, g y) = (∫ y in Ioo a b, g y) + ∫ y in Ioo b c, g y := by
    have hleft := (intervalIntegrable_iff_integrableOn_Ioo_of_le h2).mpr
      (hi.mono_set (Ioo_subset_Ioo h1 (h3.trans h4)))
    have hright := (intervalIntegrable_iff_integrableOn_Ioo_of_le h3).mpr
      (hi.mono_set (Ioo_subset_Ioo (h1.trans h2) h4))
    simpa only [intervalIntegral.integral_of_le h2,intervalIntegral.integral_of_le h3,
      intervalIntegral.integral_of_le (h2.trans h3),integral_Ioc_eq_integral_Ioo]
      using (intervalIntegral.integral_add_adjacent_intervals hleft hright).symm
  rw [hsplit le_rfl hp.le (ha.trans hb).le le_rfl,h0,zero_add,hsplit hp.le ha.le hb.le le_rfl]

/-- On the positive real ray the normalized velocity is a fixed point of the complex operator
`phi`: `phi Q T (actual T) t = actual T t` for `T, t > 0`. -/
theorem phi_actual (hm : D.Model Q) {T : ℝ} (ht : 0 < T) {t : ℝ} (hu : 0 < t) :
    D.phi Q T (D.actual T) t = D.actual T t := by
  have h := split_layers hm ht hu
  dsimp only at h
  rw [phi,old_actual hm ht hu,recent_actual hm ht hu,cost_actual hm ht hu,
    actual,Complex.ofReal_re,V,J,h,← Complex.ofReal_sub,← Complex.ofReal_inv,
    ← Complex.ofReal_mul,
    div_eq_mul_inv]
  congr 1
  ring

end
end MathFin.BlackScholes.AmericanPut.Hyper.Wall.Data
