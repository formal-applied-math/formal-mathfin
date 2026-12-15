/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Wall.AnalyticBase
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Foundation.Parametric

/-!
# Analytic continuation in the exterior region

If the exterior heat identity of the wall data `D` holds at every time `t > 0` and every
negative position `x < 0`, then it holds at every `x < F t`, that is, `D.Exterior` holds. Both
sides are real analytic in `x` on `(-∞, F t)`, and the identity theorem extends the equality.
For a fixed time `t`, only levels above the current wall contribute. Around each real point
strictly to the left of the wall, a complex neighborhood keeps the real part of the squared
distance uniformly positive, and a single heat ray bounds the Gaussian factor for every active
level.

## Main results

* `Wall.exterior_of_negative`: the exterior identity at negative positions implies
  `D.Exterior`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

exercise boundary, free boundary, heat kernel, analytic continuation, identity theorem,
MSC 35R35, MSC 35K10, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper.Wall

open Filter Set MeasureTheory
open scoped Topology
noncomputable section

private def complexRay (d : ℂ) (u : ℝ) : ℂ :=
  if 0 < u then d / ((2 * Real.sqrt Real.pi * (u * Real.sqrt u) : ℝ):ℂ) *
    Complex.exp (-(d ^ 2) / ((4*u : ℝ):ℂ)) else 0

private theorem complexRay_real (d u : ℝ) : complexRay d u = (ray d u : ℂ) := by
  unfold ray complexRay
  split_ifs <;> push_cast <;> rfl

private theorem complexRay_analytic (y u : ℝ) (z : ℂ) :
    AnalyticAt ℂ (fun w : ℂ => complexRay (y-w) u) z := by
  by_cases hu : 0 < u
  · simp only [complexRay,ite_eq_left hu]
    have h : AnalyticAt ℂ (fun w : ℂ => (y:ℂ)-w) z := analyticAt_const.sub analyticAt_id
    exact (h.div analyticAt_const (Complex.ofReal_ne_zero.mpr (by positivity))).mul
      (((h.pow 2).neg.div analyticAt_const (Complex.ofReal_ne_zero.mpr (by positivity))).cexp)
  · simp only [complexRay,ite_eq_right hu]
    exact analyticAt_const

private theorem complexRay_bound {a : ℝ} (ha : 0 < a) {d : ℂ} (hd : a^2 ≤ (d^2).re)
    (u : ℝ) :
    ‖complexRay d u‖ ≤ ‖d‖ / a * ray a u := by
  by_cases hu : 0 < u
  · rw [complexRay,ite_eq_left hu,norm_mul,norm_div,Complex.norm_real,
      Real.norm_of_nonneg (by positivity),Complex.norm_exp,Complex.div_ofReal_re,
      Complex.neg_re,ray_eq hu]
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg hd) (show 0 ≤ 4*u by positivity)))
      (by positivity)) ?_
    apply le_of_eq
    field_simp
  · rw [complexRay,ite_eq_right hu,ray_zero (le_of_not_gt hu),mul_zero,norm_zero]

namespace Data
variable (D : Data)

private theorem complex_exterior_analytic {t x : ℝ} (ht : 0 < t) (hx : x < D.F t) :
    AnalyticAt ℂ (fun z => ∫ y in Ioo 0 D.L,
      complexRay (y-z) (t-D.τ y) * (D.mass y : ℂ)) (x:ℂ) := by
  let a := (D.F t - x)/4
  have ha : 0 < a := by unfold a; linarith
  obtain ⟨C,hC,hbound⟩ := ray_bound ha
  let U := {z : ℂ | z.re < D.F t - 2*a ∧ |z.im| < a ∧ ‖z‖ < ‖(x:ℂ)‖+1}
  have hU : U ∈ 𝓝 (x:ℂ) := by
    have h₁ : (x:ℂ).re < D.F t - 2*a := by rw [Complex.ofReal_re]; unfold a; linarith
    have h₂ : |(x:ℂ).im| < a := by simpa using ha
    have h₃ : ‖(x:ℂ)‖ < ‖(x:ℂ)‖ + 1 := by linarith
    exact ((Complex.continuous_re.tendsto _).eventually (gt_mem_nhds h₁)).and
      (((Complex.continuous_im.abs.tendsto _).eventually (gt_mem_nhds h₂)).and
        ((continuous_norm.tendsto _).eventually (gt_mem_nhds h₃)))
  let K := (D.L + (‖(x:ℂ)‖ + 1)) / a * C
  let G := fun (z : ℂ) => (Iio D.L).indicator
    (fun y : ℝ => complexRay (y-z) (t-D.τ y) * (D.mass y : ℂ))
  let b := (Iio D.L).indicator (fun y : ℝ => K * ‖D.mass y‖)
  have hmajor : IntegrableOn b (Ioi 0) := by
    unfold b
    rw [IntegrableOn,integrable_indicator_iff measurableSet_Iio,
      IntegrableOn,Measure.restrict_restrict measurableSet_Iio,inter_comm,Ioi_inter_Iio]
    exact D.int.norm.const_mul K
  have heq : (fun z : ℂ => ∫ y in Ioo 0 D.L,
      complexRay (y-z) (t-D.τ y) * (D.mass y : ℂ)) =
      (fun z : ℂ => ∫ y in Ioi 0, G z y) := by
    funext z
    unfold G
    rw [setIntegral_indicator measurableSet_Iio,Ioi_inter_Iio]
  rw [heq]
  refine analytic_integral_local hU ?_ ?_ hmajor ?_
  · intro y _ z _
    by_cases hy : y ∈ Iio D.L
    · simp only [G,indicator_of_mem hy]
      exact (complexRay_analytic y (t-D.τ y) z).mul analyticAt_const
    · simp only [G,indicator_of_notMem hy]
      exact analyticAt_const
  · intro z _
    apply Measurable.indicator _ measurableSet_Iio
    have hτ := D.meas
    have hμ := D.mass_meas
    unfold complexRay
    refine Measurable.mul (Measurable.ite (measurableSet_lt measurable_const
      (measurable_const.sub hτ)) ?_ measurable_const) ?_ <;> fun_prop
  · intro z hz y hy
    by_cases hL : y ∈ Iio D.L
    · simp only [G,b,indicator_of_mem hL,norm_mul,Complex.norm_real]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      by_cases hu : 0 < t-D.τ y
      · have hF := (D.east hy ht).mp (sub_pos.mp hu)
        have h₂ : |z.im| < a := hz.2.1
        have hreal : 2*a ≤ y-z.re := by linarith [hz.1]
        have hsq : a^2 ≤ (((y:ℂ)-z)^2).re := by
          rw [sq ((y:ℂ)-z),Complex.mul_re,Complex.sub_re,Complex.sub_im,
            Complex.ofReal_re,Complex.ofReal_im,zero_sub,neg_mul_neg]
          have him := pow_le_pow_left₀ (abs_nonneg z.im) h₂.le 2
          rw [sq_abs] at him
          nlinarith only [him,pow_le_pow_left₀ (by positivity : 0 ≤ 2*a) hreal 2,sq_nonneg a]
        have hd : ‖(y:ℂ)-z‖ ≤ D.L + (‖(x:ℂ)‖+1) := by
          refine (norm_sub_le _ _).trans (add_le_add ?_ hz.2.2.le)
          rw [Complex.norm_real,Real.norm_of_nonneg hy.le]
          exact le_of_lt hL
        refine (complexRay_bound ha hsq _).trans ?_
        exact mul_le_mul (div_le_div_of_nonneg_right hd ha.le)
          ((le_abs_self _).trans (hbound _ le_rfl _)) (ray_nonneg ha.le _)
          (div_nonneg ((norm_nonneg _).trans hd) ha.le)
      · rw [complexRay,ite_eq_right hu,norm_zero]
        have hLpos := D.Lpos
        unfold K
        positivity
    · simp only [G,b,indicator_of_notMem hL,norm_zero,le_refl]

/-- If the exterior heat identity holds for every `t > 0` and `x < 0`, it holds for every
`t > 0` and `x < F t`: the identity at negative positions determines the heat potential at every
point strictly outside the moving wall. -/
theorem exterior_of_negative
    (h : ∀ {t x : ℝ}, 0 < t → x < 0 →
      D.M * ray (D.L - x) t = ∫ y in Ioo 0 D.L, ray (y-x) (t-D.τ y) * D.mass y) :
    D.Exterior := by
  intro t x ht hx
  let A := fun r : ℝ => (D.M : ℂ) * complexRay (D.L - (r:ℂ)) t
  let B := fun r : ℝ => ∫ y in Ioo 0 D.L,
    complexRay ((y:ℂ) - (r:ℂ)) (t-D.τ y) * (D.mass y : ℂ)
  have hA : AnalyticOnNhd ℝ A (Iio (D.F t)) := by
    intro r _
    have hc : AnalyticAt ℝ (fun z : ℂ => complexRay (D.L-z) t) (r:ℂ) :=
      (complexRay_analytic D.L t (r:ℂ)).restrictScalars
    exact analyticAt_const.mul (hc.comp (Complex.ofRealCLM.analyticAt r))
  have hB : AnalyticOnNhd ℝ B (Iio (D.F t)) := by
    intro r hr
    have hc : AnalyticAt ℝ (fun z : ℂ => ∫ y in Ioo 0 D.L,
        complexRay (y-z) (t-D.τ y) * (D.mass y : ℂ)) (r:ℂ) :=
      (D.complex_exterior_analytic ht hr).restrictScalars
    exact hc.comp (Complex.ofRealCLM.analyticAt r)
  have heq (r : ℝ) : A r = B r ↔
      D.M * ray (D.L-r) t = ∫ y in Ioo 0 D.L, ray (y-r) (t-D.τ y) * D.mass y := by
    simp only [A,B,← Complex.ofReal_sub,complexRay_real,← Complex.ofReal_mul,
      integral_complex_ofReal,Complex.ofReal_inj]
  have hneg : (-1 : ℝ) < 0 := by norm_num
  have hh : A =ᶠ[𝓝 (-1)] B := by
    filter_upwards [gt_mem_nhds hneg] with r hr
    exact (heq r).mpr (h ht hr)
  have hstart : (-1 : ℝ) ∈ Iio (D.F t) := hneg.trans (D.pos ht)
  exact (heq x).mp (hA.eqOn_of_preconnected_of_eventuallyEq hB isPreconnected_Iio hstart hh hx)

end Data

end
end MathFin.BlackScholes.AmericanPut.Hyper.Wall
