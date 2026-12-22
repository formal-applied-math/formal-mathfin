/-
Copyright (c) 2026 Alfredo Garcia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alfredo Garcia
-/
module

public import MathFinLib.Probability.Gaussian.GaussianPartialMoments
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable

/-!
# A one-sided Stein inequality for monotone functions

Stein's identity `E[f'(Z)] = E[Z f(Z)]` for `Z ~ N(0, 1)` needs `f` to be absolutely continuous. A
monotone `f` is differentiable almost everywhere, and its jumps and singular part only add to the
right-hand side, so one inequality survives: `E[f'(Z)] ≤ E[Z f(Z)]`. No continuity of `f` is
assumed.

The proof writes the density as a tail moment, `ϕ(x) = ∫_(x,∞) t·ϕ(t) dt`, exchanges the integrals,
and bounds `∫_(0,t] f'` by `f(t) − f(0)`, the inequality that holds for every monotone function.

## Main results

* `lintegral_Ioi_mul_gaussianPDFReal`: `∫_(a,∞) t·ϕ(t) dt = ϕ(a)` for `a ≥ 0`, as a Lebesgue
  integral in `[0, ∞]`.
* `lintegral_Ioc_le_of_monotone`: the almost-everywhere derivative of a monotone function integrates
  over `(0, t]` to at most the increment `f(t) − f(0)`.
* `lintegral_deriv_gaussianReal_le_of_monotone`: `E[f'(Z)] ≤ E[Z f(Z)]` for monotone `f` with
  `Z f(Z)` integrable.

## References

* [P. K. Monteiro and R. Tourky, *The One-Period Gaussian Kyle Model Has Exactly One
  Equilibrium*][MonteiroTourky2026], §2.5: the inequality is a step in their proof of Lemma 2.5,
  by truncation and Stieltjes integration by parts

## Tags

Stein's lemma, Stein inequality, Gaussian integration by parts, monotone function, MSC 60E15
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- The truncated first moment `∫_(a,∞) t·ϕ(t) dt = ϕ(a)` of the standard normal, for `a ≥ 0`, as a
Lebesgue integral in `[0, ∞]`. -/
lemma lintegral_Ioi_mul_gaussianPDFReal {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ t in Ioi a, ENNReal.ofReal (t * gaussianPDFReal 0 1 t)
      = ENNReal.ofReal (gaussianPDFReal 0 1 a) := by
  rw [← integral_id_mul_gaussianPDFReal_Ioi a, ofReal_integral_eq_lintegral_ofReal
    integrable_id_mul_gaussianPDFReal_volume.integrableOn
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x (hx : a < x) ↦
      mul_nonneg (ha.trans hx.le) (gaussianPDFReal_nonneg _ _ _)))]

/-- The almost-everywhere derivative `g` of a monotone function `f` integrates over `(0, t]` to at
most the increment `f(t) − f(0)`. Equality needs absolute continuity. -/
lemma lintegral_Ioc_le_of_monotone {f g : ℝ → ℝ} (hf : Monotone f)
    (hfg : ∀ᵐ x, HasDerivAt f (g x) x) {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ x in Ioc 0 t, ENNReal.ofReal (g x) ≤ ENNReal.ofReal (f t - f 0) := by
  have hm : MonotoneOn f (uIcc 0 t) := hf.monotoneOn _
  have hi := hm.intervalIntegrable_deriv
  have hmem := hm.intervalIntegral_deriv_mem_uIcc
  rw [uIcc_of_le (sub_nonneg.2 (hf ht)), intervalIntegral.integral_of_le ht] at hmem
  calc ∫⁻ x in Ioc 0 t, ENNReal.ofReal (g x)
      = ∫⁻ x in Ioc 0 t, ENNReal.ofReal (deriv f x) :=
        lintegral_congr_ae (ae_restrict_of_ae (hfg.mono fun x hx ↦ by simp only [hx.deriv]))
    _ = ENNReal.ofReal (∫ x in Ioc 0 t, deriv f x) :=
        (ofReal_integral_eq_lintegral_ofReal hi.1 (ae_of_all _ fun x ↦ hf.deriv_nonneg)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hmem.2

/-- The right half of the one-sided Stein inequality, with `f` centred at `f(0)`. -/
lemma lintegral_Ioi_deriv_mul_gaussianPDFReal_le_of_monotone {f g : ℝ → ℝ} (hf : Monotone f)
    (hg : Measurable g)
    (hfg : ∀ᵐ x, HasDerivAt f (g x) x) :
    ∫⁻ x in Ioi 0, ENNReal.ofReal (g x) * ENNReal.ofReal (gaussianPDFReal 0 1 x)
      ≤ ∫⁻ t in Ioi 0, ENNReal.ofReal (t * (f t - f 0)) *
          ENNReal.ofReal (gaussianPDFReal 0 1 t) := by
  have hρ : Measurable (gaussianPDFReal 0 1) := measurable_gaussianPDFReal _ _
  let k : ℝ → ℝ → ℝ≥0∞ := fun x t ↦
    (Iio t).indicator (fun x ↦ ENNReal.ofReal (g x)) x * ENNReal.ofReal (t * gaussianPDFReal 0 1 t)
  have hk : Measurable (Function.uncurry k) := by
    refine Measurable.mul ?_ (by fun_prop)
    exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd) (by fun_prop)
      (by fun_prop)
  calc _ = ∫⁻ x in Ioi 0, ∫⁻ t in Ioi 0, k x t := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
        have hx : 0 < x := hx
        rw [← lintegral_Ioi_mul_gaussianPDFReal hx.le, ← lintegral_const_mul _ (by fun_prop),
          ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
        congr 1 with t
        by_cases h : x < t
        · simp [k, indicator, h, hx.trans h]
        · simp [k, indicator, h]
    _ = ∫⁻ t in Ioi 0, ∫⁻ x in Ioi 0, k x t := lintegral_lintegral_swap hk.aemeasurable
    _ ≤ _ := by
        refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
        have ht : 0 < t := ht
        simp only [k]
        rw [lintegral_mul_const _ ((by fun_prop : Measurable fun x ↦ ENNReal.ofReal (g x)).indicator
          measurableSet_Iio), lintegral_indicator measurableSet_Iio,
          Measure.restrict_restrict measurableSet_Iio]
        have h1 : ∫⁻ x in Iio t ∩ Ioi 0, ENNReal.ofReal (g x) ≤ ENNReal.ofReal (f t - f 0) :=
          (lintegral_mono_set (show Iio t ∩ Ioi 0 ⊆ Ioc 0 t from
            fun x hx ↦ ⟨hx.2, le_of_lt hx.1⟩)).trans
            (lintegral_Ioc_le_of_monotone hf hfg ht.le)
        calc _ ≤ ENNReal.ofReal (f t - f 0) * ENNReal.ofReal (t * gaussianPDFReal 0 1 t) := by
              gcongr
          _ = _ := by
            rw [← ENNReal.ofReal_mul (sub_nonneg.2 (hf ht.le)),
              ← ENNReal.ofReal_mul (mul_nonneg ht.le (sub_nonneg.2 (hf ht.le)))]
            congr 1; ring

/-- **The one-sided Stein inequality.** Let `Z ~ N(0, 1)`, `f` monotone with derivative `g` almost
everywhere, and `Z f(Z)` integrable. Then `E[g(Z)] ≤ E[Z f(Z)]`. -/
theorem lintegral_deriv_gaussianReal_le_of_monotone {f g : ℝ → ℝ} (hf : Monotone f)
    (hg : Measurable g)
    (hfg : ∀ᵐ x, HasDerivAt f (g x) x)
    (hi : Integrable (fun x ↦ x * f x) (gaussianReal 0 1)) :
    ∫⁻ x, ENNReal.ofReal (g x) ∂(gaussianReal 0 1)
      ≤ ENNReal.ofReal (∫ x, x * f x ∂(gaussianReal 0 1)) := by
  have hρ : Measurable (gaussianPDFReal 0 1) := measurable_gaussianPDFReal _ _
  have hid : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable (by simp)
  have hpos : ∀ x, 0 ≤ x * (f x - f 0) := fun x ↦ by
    rcases le_total 0 x with h | h
    · exact mul_nonneg h (sub_nonneg.2 (hf h))
    · exact mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.2 (hf h))
  have hi' : Integrable (fun x ↦ x * (f x - f 0)) (gaussianReal 0 1) := by
    simp_rw [mul_sub]; exact hi.sub (hid.mul_const (f 0))
  have hint : ∫ x, x * f x ∂(gaussianReal 0 1) = ∫ x, x * (f x - f 0) ∂(gaussianReal 0 1) := by
    simp_rw [mul_sub]
    rw [integral_sub hi (hid.mul_const _), integral_mul_const, integral_id_gaussianReal]; simp
  have key : ∀ F : ℝ → ℝ, Measurable F → ∫⁻ x, ENNReal.ofReal (F x) ∂(gaussianReal 0 1)
      = (∫⁻ x in Ioi 0, ENNReal.ofReal (F x) * ENNReal.ofReal (gaussianPDFReal 0 1 x))
        + ∫⁻ x in Ioi 0, ENNReal.ofReal (F (-x)) * ENNReal.ofReal (gaussianPDFReal 0 1 x) := by
    intro F hF
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop),
      ← lintegral_add_compl _ (measurableSet_Ioi (a := (0 : ℝ))), compl_Ioi]
    congr 1
    · simp [gaussianPDF, mul_comm]
    · rw [setLIntegral_congr Iio_ae_eq_Iic.symm]
      have := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage
        (measurableSet_Iio (a := (0 : ℝ)))
        (f := fun x ↦ ENNReal.ofReal (F x) * ENNReal.ofReal (gaussianPDFReal 0 1 x)) (by fun_prop)
      simp only [gaussianPDFReal_zero_one_neg, neg_preimage, neg_Iio, neg_zero] at this
      simpa [gaussianPDF, mul_comm] using this.symm
  have hfm : Measurable f := hf.measurable
  rw [hint, ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ hpos), key _ hg,
    key _ (by fun_prop)]
  refine add_le_add (lintegral_Ioi_deriv_mul_gaussianPDFReal_le_of_monotone hf hg hfg) ?_
  have h2 := lintegral_Ioi_deriv_mul_gaussianPDFReal_le_of_monotone
    (f := fun x ↦ -f (-x)) (g := fun x ↦ g (-x))
    (fun a b h ↦ neg_le_neg (hf (neg_le_neg h))) (by fun_prop) (by
      have := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae hfg
      filter_upwards [this] with x hx
      have h := (HasDerivAt.comp x hx (hasDerivAt_neg x)).neg
      rw [mul_neg_one, neg_neg] at h; exact h)
  refine h2.trans_eq ?_
  congr 1 with x
  congr 2; simp; ring

end MathFinLib
