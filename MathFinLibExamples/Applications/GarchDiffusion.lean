/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# A mean-reverting variance over one year

The GARCH diffusion `dv = κ(θ − v) dt + ξ v dW`, a continuous-time limit of GARCH(1,1), is a
standard model of a mean-reverting variance. Take `κ = 2`, long-run variance `θ = 0.04`, `ξ = 0.5`
and initial variance `0.09`. Does the equation have exactly one solution, and what variance does it
predict for the end of the year?

Both coefficients are Lipschitz functions of the variance, so there is one solution over the year.
It stays nonnegative: at zero the noise vanishes and the drift is positive, and the comparison
theorem keeps the solution above the constant zero (`variance_nonneg`). The mean of the variance
after one year is `0.04 + 0.05 e^{−2}`, about `0.0468`: the excess of the initial variance over the
long-run level has shrunk by the factor `e^{−2}` (`mean_variance`). The proof takes the solution
`u(t, x) = θ + (x − θ) e^{−κ(1 − t)}` of the backward equation and applies the Feynman–Kac formula
with the rate zero.

## Scope

The parameters are illustrative. The Brownian motion is given, with continuous paths, on a
filtration that contains the null sets; the canonical one is such a case
(`exists_solution_canonical`). That the variance never reaches zero is not claimed.

## What the library supplies

* `MathFinLib.FilteredIto.LipschitzCoeff.exists_unique_isScalarSDESolution`: existence and
  uniqueness for Lipschitz coefficients.
* `MathFinLib.FilteredIto.HolderCoeff.of_lipschitzWith` and
  `MathFinLib.FilteredIto.HolderCoeff.ae_forall_nonneg`: the comparison with zero.
* `MathFinLib.FilteredIto.IsScalarSDESolution.integral_discounted_eq`: the Feynman–Kac formula.
* `MathFinLib.FilteredIto.IsScalarSDESolution.lintegral_iSup_sq_le`: the maximum of the solution has
  a second moment, so the formula applies to a function that is not bounded.

## References

* [B. Øksendal, *Stochastic Differential Equations*][Oksendal2003], theorem 5.2.1

## Tags

GARCH diffusion, mean-reverting variance, stochastic differential equation, Feynman–Kac formula,
existence and uniqueness, MSC 60H10, MSC 91G30, JEL C58
-/

@[expose] public section

namespace MathFinLib.Examples.GarchDiffusion

open MeasureTheory ProbabilityTheory Set
open MathFinLib.AdaptedDrift (driftPath_const)
open MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonNoise
open MathFinLib.ItoIntegralL2 (timeMeasure natFiltration)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal ENNReal

/-- Reversion at speed `2` towards the variance `0.04`. -/
noncomputable def drift (v : ℝ) : ℝ := 2 * (0.04 - v)

/-- Volatility of variance proportional to the variance, with coefficient `1/2`. -/
noncomputable def diffusion (v : ℝ) : ℝ := v / 2

theorem lipschitz_drift : LipschitzWith 2 drift :=
  .of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, Real.dist_eq, drift, drift,
      show 2 * (0.04 - x) - 2 * (0.04 - y) = -2 * (x - y) by ring, abs_mul]
    norm_num

theorem lipschitz_diffusion : LipschitzWith (1 / 2) diffusion :=
  .of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, Real.dist_eq, diffusion, diffusion, ← sub_div, abs_div]
    norm_num [div_eq_inv_mul]

/-- The two coefficients are Lipschitz on every horizon. -/
theorem isLipschitzCoeff : IsLipschitzCoeff (fun _ (x : Unit → ℝ) (_ : Unit) ↦ drift (x ()))
    fun _ x _ (_ : Unit) ↦ diffusion (x ()) :=
  isLipschitzCoeff_scalar lipschitz_drift fun _ ↦ lipschitz_diffusion

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}

/-- `v` solves the equation over one year, from the variance `0.09`. -/
abbrev Solves (hB : IsBrownianFamily (fun _ : Unit ↦ B) ℱ μ) (v : ℝ≥0 → Ω → ℝ) : Prop :=
  IsScalarSDESolution hB (fun _ ↦ drift) (fun _ x _ ↦ diffusion x) 1 (fun _ ↦ 0.09) v

/-- **One solution over the year**, up to a null set. -/
theorem exists_unique_solution (hB : IsBrownianFamily (fun _ : Unit ↦ B) ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0) :
    ∃ v, Solves hB v ∧ ∀ w, Solves hB w → ∀ᵐ ω ∂μ, ∀ t ≤ (1 : ℝ≥0), w t ω = v t ω :=
  have ⟨_, hK⟩ := isLipschitzCoeff 1
  hK.exists_unique_isScalarSDESolution (b := fun _ ↦ drift) (σ := fun _ x _ ↦ diffusion x) h0 hB
    (fun _ ↦ hBc) measurable_const

/-- **The variance stays nonnegative over the year**, for every solution. -/
theorem variance_nonneg {hB : IsBrownianFamily (fun _ : Unit ↦ B) ℱ μ}
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) {v : ℝ≥0 → Ω → ℝ} (h : Solves hB v) :
    ∀ᵐ ω ∂μ, ∀ t ≤ (1 : ℝ≥0), 0 ≤ v t ω := by
  have hσ : LipschitzWith 2 fun x (_ : Unit) ↦ diffusion x := .of_dist_le_mul fun x y ↦
    (dist_pi_le_iff (by positivity)).2 fun _ ↦ (lipschitz_diffusion.dist_le_mul x y).trans
      (mul_le_mul_of_nonneg_right (by push_cast; norm_num) dist_nonneg)
  have hc : HolderCoeff (fun _ ↦ drift) (fun _ x (_ : Unit) ↦ diffusion x) 1 2
      (Fintype.card Unit * 2 ^ 2) := by
    refine .of_lipschitzWith (lipschitz_drift.continuous.measurable.comp measurable_snd)
      (hσ.continuous.measurable.comp measurable_snd) (fun _ _ ↦ lipschitz_drift) (fun _ _ ↦ hσ)
      (fun _ _ ↦ ?_) fun _ _ ↦ (pi_norm_le_iff_of_nonneg (by positivity)).2 fun _ ↦ ?_
    · change |2 * (0.04 - (0 : ℝ))| ≤ ((2 : ℝ≥0) : ℝ)
      rw [abs_of_nonneg (by norm_num)]
      norm_num
    · change ‖(0 : ℝ) / 2‖ ≤ ((2 : ℝ≥0) : ℝ)
      norm_num
  refine hc.ae_forall_nonneg (fun _ ↦ hBc) (fun _ _ ↦ ?_) (fun _ _ _ ↦ zero_div 2) h
    (ae_of_all _ fun _ ↦ by norm_num)
  change 0 ≤ 2 * (0.04 - (0 : ℝ))
  norm_num

/-- **The mean of the variance after one year is `0.04 + 0.05 e^{−2}`**, for every solution. -/
theorem mean_variance {hB : IsBrownianFamily (fun _ : Unit ↦ B) ℱ μ}
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) {v : ℝ≥0 → Ω → ℝ} (h : Solves hB v) :
    ∫ ω, v 1 ω ∂μ = 0.04 + 0.05 * Real.exp (-2) := by
  -- the maximum of the variance is a square-integrable bound
  obtain ⟨K, hK⟩ := isLipschitzCoeff 1
  have hS : ∫⁻ ω, runningSup (fun t ↦ v t ω) 1 ^ 2 ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (IsScalarSDESolution.lintegral_iSup_sq_le (b := fun _ ↦ drift)
      (σ := fun _ x _ ↦ diffusion x) (fun _ ↦ hBc) hK h)
    simp only [lintegral_const, measure_univ, mul_one]
    finiteness
  obtain ⟨hG, hle⟩ := memLp_two_toReal_runningSup
    (fun s ↦ ((h.adapted s).mono (ℱ.le s)).aestronglyMeasurable) h.continuous hS
  -- the solution of the backward equation with the terminal value `x`
  let e (t : ℝ) : ℝ := Real.exp (-2 * (1 - t))
  have he (t : ℝ) : HasDerivAt e (e t * 2) t := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -2 * (1 - t)) 2 t := by
      simpa using ((hasDerivAt_id t).const_sub 1).const_mul (-2)
    exact h1.exp
  have hec : Continuous e := by fun_prop
  have hu := HasC12On.of_scalar (f := fun t x ↦ 0.04 + (x - 0.04) * e t)
    (f_t := fun t x ↦ (x - 0.04) * (e t * 2)) (f_x := fun t _ ↦ e t) (f_xx := fun _ _ ↦ 0)
    (U := univ) (fun p _ ↦ ((he p.1).const_mul _).const_add _)
    (fun p _ ↦ ((((hasDerivAt_id' p.2).sub_const 0.04).mul_const (e p.1)).const_add
      0.04).congr_deriv (one_mul _))
    (fun p _ ↦ hasDerivAt_const _ _) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have key := h.integral_discounted_eq (c := fun _ _ ↦ 0) (D := univ)
    (u := fun t x ↦ 0.04 + (x - 0.04) * e t) (u_t := fun t x ↦ (x - 0.04) * (e t * 2))
    (u_x := fun t _ ↦ e t) (u_xx := fun _ _ ↦ 0)
    (G := fun ω ↦ (runningSup (fun s ↦ v s ω) 1).toReal + 0.08) (fun _ ↦ hBc)
    (lipschitz_drift.continuous.measurable.comp measurable_snd) measurable_const
    (ae_of_all _ fun _ ↦ integrableOn_zero) (ae_of_all _ fun _ _ _ ↦ mem_univ _) isOpen_univ hu
    (fun _ _ _ _ ↦ mem_univ _) (by unfold Function.uncurry; fun_prop) (fun _ _ ↦ by fun_prop)
    (fun t _ _ x _ ↦ by simp only [drift]; ring)
    ((hG.integrable one_le_two).add (integrable_const 0.08)) (by
      filter_upwards [hle] with ω h1 t ht
      have h2 : e t ≤ 1 := Real.exp_le_one_iff.2 (by
        have : (t : ℝ) ≤ 1 := ht
        linarith)
      have h3 : 0 < e t := Real.exp_pos _
      have h4 := h1 t ht
      rw [Real.norm_eq_abs] at h4
      rw [driftPath_const, mul_zero, neg_zero, Real.exp_zero, one_mul]
      calc |0.04 + (v t ω - 0.04) * e t| ≤ |0.04| + |v t ω - 0.04| * e t := by
            simpa only [abs_mul, abs_of_pos h3] using abs_add_le 0.04 ((v t ω - 0.04) * e t)
        _ ≤ 0.04 + (|v t ω| + 0.04) * 1 := by
            gcongr
            · norm_num
            · calc |v t ω - 0.04| ≤ |v t ω| + |0.04| := abs_sub _ _
                _ = |v t ω| + 0.04 := by norm_num
        _ ≤ _ := by
            change _ ≤ (runningSup (fun s ↦ v s ω) 1).toReal + 0.08
            linarith)
  have h5 : e 1 = 1 := by simp [e]
  have h6 : e 0 = Real.exp (-2) := by simp [e]
  simp only [driftPath_const, mul_zero, neg_zero, Real.exp_zero, one_mul, NNReal.coe_one, h5, h6,
    mul_one, add_sub_cancel, integral_const, probReal_univ, one_smul] at key
  rw [key]
  norm_num

/-- The canonical Brownian motion, with the null sets added to its filtration, carries a solution,
so the statements are not vacuous. -/
theorem exists_solution_canonical :
    ∃ v, Solves (isBrownianFamily_natFiltration isBrownianReal_brownian.toIsPreBrownianReal
      measurable_brownian).nullAugmentation v ∧
        ∫ ω, v 1 ω ∂gaussianLimit = 0.04 + 0.05 * Real.exp (-2) :=
  have ⟨v, hv, _⟩ := exists_unique_solution _ continuous_brownian le_sup_right
  ⟨v, hv, mean_variance continuous_brownian hv⟩

end MathFinLib.Examples.GarchDiffusion
