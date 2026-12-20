/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Analysis.Parabolic.MovingBoundary.Core
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Changing between levels and times

The same kernel on the region below the inverse graph gives exponential
integrability of the hitting times and a signed identity for continuous tests.

## Main results

* `layer_moment`: let `ρ, L > 0`, let `0 < F t < L` for `t > 0`, and let `τ ≥ 0` be
  measurable with `t < τ y ↔ y < F t` for `y, t > 0`. If `t ↦ exp (ρ t) F t` is integrable
  on `(0, ∞)`, then
  `y ↦ exp (ρ τ y)` is integrable on `(0, L)`.
* `Data.layer`: for `λ > 0` and continuous `v`,
  `∫ y in (0, L), exp (-λ τ y) v y` equals
  `∫ y in (0, L), v y - λ ∫ t in (0, ∞), exp (-λ t) ∫ y in (0, F t), v y`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

layer representation, hitting time, change of variables, exponential moment, MSC 35R35,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper.Wall

open Set MeasureTheory Real
noncomputable section

private def slice (τ v : ℝ → ℝ) (r t y : ℝ) :=
  if t < τ y then r * exp (r*t) * v y else 0

private theorem slice_time {τ : ℝ → ℝ} (v : ℝ → ℝ) (r y : ℝ) (hy : 0 ≤ τ y) :
    (∫ t in Ioi (0:ℝ), slice τ v r t y) = exp (r*τ y) * v y - v y := by
  have he : (fun t => slice τ v r t y) =
      (Iio (τ y)).indicator (fun t => r * exp (r*t) * v y) := by
    funext t
    simp [slice, Set.indicator]
  have hd (t : ℝ) : HasDerivAt (fun u => exp (r*u)) (r * exp (r*t)) t := by
    simpa only [mul_one, mul_comm] using ((hasDerivAt_id' t).const_mul r).exp
  rw [he, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, integral_mul_const,
    setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hy,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((show Continuous (fun t => r * exp (r*t)) by fun_prop).intervalIntegrable _ _),
    mul_zero, exp_zero, sub_mul, one_mul]

private theorem slice_level {τ F : ℝ → ℝ} {L t : ℝ}
    (hb : ∀ {y t : ℝ}, 0 < y → 0 < t → (t < τ y ↔ y < F t))
    (ht : 0 < t) (hl : F t < L) (v : ℝ → ℝ) (r : ℝ) :
    (∫ y in Ioo 0 L, slice τ v r t y) = r * exp (r*t) * ∫ y in Ioo 0 (F t), v y := by
  have he : (∫ y in Ioo 0 L, slice τ v r t y) =
      ∫ y in Ioo 0 L, (Iio (F t)).indicator (fun u => r * exp (r*t) * v u) y := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro y hy
    simp [slice, Set.indicator, hb hy.1 ht]
  rw [he, setIntegral_indicator measurableSet_Iio, Ioo_inter_Iio, min_eq_right hl.le,
    integral_const_mul]

theorem layer_moment {τ F : ℝ → ℝ} {ρ L : ℝ} (hr : 0 < ρ) (hL : 0 < L)
    (hm : Measurable τ) (hn : ∀ y, 0 ≤ τ y)
    (hb : ∀ {y t : ℝ}, 0 < y → 0 < t → (t < τ y ↔ y < F t))
    (hp : ∀ {t : ℝ}, 0 < t → 0 < F t) (hl : ∀ {t : ℝ}, 0 < t → F t < L)
    (hi : IntegrableOn (fun t => Real.exp (ρ*t) * F t) (Ioi 0)) :
    IntegrableOn (fun y => Real.exp (ρ * τ y)) (Ioo 0 L) := by
  have hc : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioo 0 L) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mp intervalIntegrable_const).mono_set
      Ioo_subset_Ioc_self
  let K := slice τ (fun _ => 1) ρ
  have hmeas : Measurable (Function.uncurry K) :=
    Measurable.ite (measurableSet_lt measurable_fst (hm.comp measurable_snd))
      (show Measurable (fun p : ℝ × ℝ => ρ * exp (ρ*p.1) * 1) by fun_prop) measurable_const
  have hint : Integrable (Function.uncurry K)
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioo 0 L))) := by
    apply (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
    constructor
    · filter_upwards with t
      exact (hc.const_mul (ρ * exp (ρ*t))).indicator (measurableSet_lt measurable_const hm)
    · apply (hi.const_mul ρ).congr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hpos (y : ℝ) : 0 ≤ K t y := by
        unfold K slice
        split <;> positivity
      change ρ * (exp (ρ*t) * F t) = ∫ y in Ioo 0 L, ‖K t y‖
      simp_rw [Real.norm_of_nonneg (hpos _)]
      rw [slice_level hb ht (hl ht) (fun _ => 1) ρ, setIntegral_const, Real.volume_real_Ioo,
        sub_zero, max_eq_left (hp ht).le, smul_eq_mul, mul_one, mul_assoc]
  refine (hint.integral_prod_right.add hc).congr ?_
  filter_upwards with y
  change (∫ t in Ioi (0:ℝ), slice τ (fun _ => 1) ρ t y) + 1 = _
  rw [slice_time _ _ _ (hn y), mul_one, sub_add_cancel]

theorem Data.layer (D : Data) {«λ'» : ℝ} (hl : 0 < «λ'») {v : ℝ → ℝ}
    (hv : Continuous v) :
    (∫ y in Ioo 0 D.L, Real.exp (-«λ'» * D.τ y) * v y) =
      (∫ y in Ioo 0 D.L, v y) -
        «λ'» * ∫ t in Ioi 0, Real.exp (-«λ'» * t) * ∫ y in Ioo 0 (D.F t), v y := by
  have hv' : IntegrableOn v (Ioo 0 D.L) := hv.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have he : IntegrableOn (fun y => exp (-«λ'» * D.τ y) * v y) (Ioo 0 D.L) := by
    refine hv'.bdd_mul (c := 1) (measurable_const.mul D.meas).exp.aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (exp_pos _).le, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl.le) (D.nonneg y)
  have hint : Integrable (Function.uncurry (slice D.τ v (-«λ'»)))
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioo 0 D.L))) :=
    (((integrableOn_exp_mul_Ioi (neg_neg_of_pos hl) 0).const_mul (-«λ'»)).mul_prod hv').indicator
      (measurableSet_lt measurable_fst (D.meas.comp measurable_snd))
  have heq := integral_integral_swap hint
  have htime : (∫ y in Ioo 0 D.L, ∫ t in Ioi (0:ℝ), slice D.τ v (-«λ'») t y) =
      ∫ y in Ioo 0 D.L, exp (-«λ'» * D.τ y) * v y - v y :=
    setIntegral_congr_fun measurableSet_Ioo fun y _ => slice_time v _ y (D.nonneg y)
  have hlevel : (∫ t in Ioi (0:ℝ), ∫ y in Ioo 0 D.L, slice D.τ v (-«λ'») t y) =
      ∫ t in Ioi (0:ℝ), -«λ'» * (exp (-«λ'»*t) * ∫ y in Ioo 0 (D.F t), v y) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [slice_level D.before ht (D.lt ht) v (-«λ'»), mul_assoc]
  rw [htime, integral_sub he hv', hlevel, integral_const_mul] at heq
  linarith only [heq]

end
end MathFinLib.BlackScholes.AmericanPut.Hyper.Wall
