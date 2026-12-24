/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFinLib.Init
public import BrownianMotion.Gaussian.Moment
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# Gaussian moments

Small, shared moment facts for real Gaussians used across the Brownian-motion
foundations (`BrownianMartingale`, `BrownianQuadraticVariation`, the L² quadratic
variation). Kept in one place so each identity is proved exactly once.

The even moments reuse Degenne's `(2n)`-th central-moment formula
(`ProbabilityTheory.centralMoment_two_mul_gaussianReal`) rather than re-deriving the
Gaussian integral — coherence with the upstream `brownian-motion` package.

## Main results

* `integral_exp_mul_gaussianReal`: the exponential moment `∫ e^{s x} dN(m, v) = e^{m s + v s²/2}`.
* `integral_exp_mul_of_hasLaw_gaussianReal`: the same for `X ~ N(m, v)` under a probability `P`.
* `hasLaw_const_add_mul_of_stdNormal`: `Z ~ N(0, 1)` gives `m + c·Z ~ N(m, c²)`.
* `integral_pow_two_mul_gaussianReal`: the `2n`-th moment of `N(0, v)` is `vⁿ (2n − 1)!!`.
* `integral_pow_two_mul_add_one_gaussianReal`: the odd moments of `N(0, v)` vanish.
* `integral_sq_gaussianReal`, `integral_pow3_gaussianReal`, `integral_pow4_gaussianReal`,
  `integral_pow6_gaussianReal`: the second, third, fourth and sixth moments of `N(0, v)` are
  `v`, `0`, `3 v²` and `15 v³`.
* `integral_sq_sub_var_sq_gaussianReal`, `integral_sq_sub_var_gaussianReal`: for `N(0, v)`,
  `∫ (x² − v)² = 2 v²` and `∫ (x² − v) = 0`.
* `integral_sq_of_hasLaw_gaussianReal`: `X ~ N(m, v)` gives `𝔼[X²] = m² + v`.
* `hasLaw_increment`: for `s ≤ t`, the increment `B t − B s` of a pre-Brownian motion has law
  `N(0, t − s)`.
* `hasLaw_sum_range_gaussianReal`: a sum of `n` independent `N(m, v)` variables has law
  `N(n m, n v)`.
* `hasLaw_sub_div_of_gaussianReal`: if `X ~ N(μ, v)` with `v = s²`, `s > 0`, then
  `(X − μ)/s ~ N(0, 1)`.

## Tags

Gaussian moments, fourth moment, central moments, normal distribution, variance, MSC 60E05,
MSC 60J65
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- **The exponential moment of a real Gaussian**: `∫ e^{s x} dN(m, v) = e^{m s + v s² / 2}`,
Mathlib's `mgf_fun_id_gaussianReal` with `mgf` unfolded. The one handle for the Gaussian
exponential moment: the lognormal mean (`s = 1`) and the centred moment (`m = 0`) are instances. -/
lemma integral_exp_mul_gaussianReal (s m : ℝ) (v : ℝ≥0) :
    ∫ x, Real.exp (s * x) ∂(gaussianReal m v) = Real.exp (m * s + v * s ^ 2 / 2) :=
  congr_fun (mgf_fun_id_gaussianReal (μ := m) (v := v)) s

/-- **The exponential moment of a Gaussian random variable**: if `X ~ N(m, v)` under `P`, then
`𝔼[e^{s X}] = e^{m s + v s² / 2}`. The `HasLaw` form of `integral_exp_mul_gaussianReal`
(Mathlib's `mgf_gaussianReal` with `mgf` unfolded). -/
lemma integral_exp_mul_of_hasLaw_gaussianReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal m v) P) (s : ℝ) :
    ∫ ω, Real.exp (s * X ω) ∂P = Real.exp (m * s + v * s ^ 2 / 2) :=
  mgf_gaussianReal hX s

/-- **An affine function of a standard normal is Gaussian**: if `Z ~ N(0, 1)` then
`m + c·Z ~ N(m, c²)`. Mathlib's `gaussianReal_const_mul` and `gaussianReal_const_add` with the
trivial mean and variance factors simplified. -/
lemma hasLaw_const_add_mul_of_stdNormal {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) (m c : ℝ) :
    HasLaw (fun ω ↦ m + c * Z ω) (gaussianReal m ⟨c ^ 2, sq_nonneg c⟩) P := by
  have h := gaussianReal_const_add (gaussianReal_const_mul hZ c) m
  rw [mul_zero, zero_add, mul_one] at h
  exact h

/-- Second moment of a centered real Gaussian: `∫ x, x² ∂(gaussianReal 0 v) = v`.
For a mean-zero law the second moment is the variance (`variance_id_gaussianReal`). -/
lemma integral_sq_gaussianReal (v : ℝ≥0) :
    ∫ x, x ^ 2 ∂(gaussianReal 0 v) = (v : ℝ) := by
  have h_var : variance id (gaussianReal 0 v) = (v : ℝ) := variance_id_gaussianReal
  have h_mean : ∫ x, x ∂(gaussianReal 0 v) = 0 := integral_id_gaussianReal
  rw [variance_of_integral_eq_zero aemeasurable_id h_mean] at h_var
  exact h_var

/-- **Odd moments of a centered real Gaussian vanish**: `∫ x ^ (2 n + 1) ∂N(0, v) = 0`. The law is
invariant under `x ↦ -x` (`gaussianReal_map_neg`) and an odd power changes sign, so the integral
equals its own negative. -/
lemma integral_pow_two_mul_add_one_gaussianReal (v : ℝ≥0) (n : ℕ) :
    ∫ x, x ^ (2 * n + 1) ∂(gaussianReal 0 v) = 0 := by
  have h := integral_map (μ := gaussianReal 0 v) (φ := fun x : ℝ ↦ -x)
    (f := fun x : ℝ ↦ x ^ (2 * n + 1)) measurable_neg.aemeasurable (by fun_prop)
  rw [gaussianReal_map_neg, neg_zero] at h
  simp only [Odd.neg_pow (odd_two_mul_add_one n), integral_neg] at h
  linarith

/-- Third moment of a centered real Gaussian: `integral_pow_two_mul_add_one_gaussianReal` at
`n = 1`. -/
lemma integral_pow3_gaussianReal (v : ℝ≥0) :
    ∫ x, x ^ 3 ∂(gaussianReal 0 v) = 0 :=
  integral_pow_two_mul_add_one_gaussianReal v 1

/-- **Even moments of a centered real Gaussian**: `∫ x ^ (2 n) ∂N(0, v) = vⁿ (2n − 1)!!`, Degenne's
`(2n)`-th central-moment formula (`centralMoment_two_mul_gaussianReal`) for the variance `v`
and mean `0`. -/
lemma integral_pow_two_mul_gaussianReal (v : ℝ≥0) (n : ℕ) :
    ∫ x, x ^ (2 * n) ∂(gaussianReal 0 v) = (v : ℝ) ^ n * (Nat.doubleFactorial (2 * n - 1) : ℝ) := by
  have key := centralMoment_two_mul_gaussianReal 0 (NNReal.sqrt v) n
  have hsq : (NNReal.sqrt v : ℝ) ^ 2 = v := by rw [← NNReal.coe_pow, NNReal.sq_sqrt]
  rw [NNReal.sq_sqrt, pow_mul, hsq] at key
  simpa [centralMoment, integral_id_gaussianReal] using key

/-- Fourth moment of a centered real Gaussian: `∫ x, x⁴ ∂(gaussianReal 0 v) = 3 v²`
(the kurtosis identity `E[X⁴] = 3·Var²`, the source of the `2(Δt)²` variance of squared
Brownian increments): `integral_pow_two_mul_gaussianReal` at `n = 2` (`3!! = 3`). -/
lemma integral_pow4_gaussianReal (v : ℝ≥0) :
    ∫ x, x ^ 4 ∂(gaussianReal 0 v) = 3 * (v : ℝ) ^ 2 := by
  have hdf : (((2 * 2 - 1).doubleFactorial : ℕ) : ℝ) = 3 := by
    exact_mod_cast (rfl : (2 * 2 - 1 : ℕ).doubleFactorial = 3)
  rw [show (4 : ℕ) = 2 * 2 from rfl, integral_pow_two_mul_gaussianReal, hdf]
  ring

/-- A centered real Gaussian has an integrable fourth power. -/
lemma integrable_pow4_gaussianReal (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ x ^ 4) (gaussianReal 0 v) := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := v) 4).integrable_norm_pow (p := 4) (by norm_num)
  simp only [id_eq, Real.norm_eq_abs] at h
  have hfe : (fun x : ℝ ↦ |x| ^ 4) = fun x : ℝ ↦ x ^ 4 :=
    funext fun x ↦ by rw [pow_abs, abs_of_nonneg (by positivity)]
  rwa [hfe] at h

/-- Sixth moment of a centered real Gaussian: `∫ x, x⁶ ∂(gaussianReal 0 v) = 15 v³`
(`E[X⁶] = 15·Var³`). It controls the `L²` size of the Itô–Taylor remainder
(`E[(ΔB)⁶] = 15(Δt)³`, so `‖|ΔB|³‖_{L²} = √15·(Δt)^{3/2}` sums to `O(n^{-1/2})`):
`integral_pow_two_mul_gaussianReal` at `n = 3` (`5!! = 15`). -/
lemma integral_pow6_gaussianReal (v : ℝ≥0) :
    ∫ x, x ^ 6 ∂(gaussianReal 0 v) = 15 * (v : ℝ) ^ 3 := by
  have hdf : (((2 * 3 - 1).doubleFactorial : ℕ) : ℝ) = 15 := by
    exact_mod_cast (rfl : (2 * 3 - 1 : ℕ).doubleFactorial = 15)
  rw [show (6 : ℕ) = 2 * 3 from rfl, integral_pow_two_mul_gaussianReal, hdf]
  ring

/-- **Mean-square fluctuation of a squared centered Gaussian**: `∫ (x² − v)² ∂N(0,v) = 2v²`,
i.e. `Var(X²) = 2·Var(X)²` for `X ~ N(0,v)`. This is the kurtosis `E[X⁴] = 3v²` minus
`(E[X²])² = v²`. It is exactly the per-interval term `E[((ΔB)² − Δt)²] = 2(Δt)²` whose sum
gives the `2t²/n` rate of the L² quadratic variation. -/
lemma integral_sq_sub_var_sq_gaussianReal (v : ℝ≥0) :
    ∫ x, (x ^ 2 - (v : ℝ)) ^ 2 ∂(gaussianReal 0 v) = 2 * (v : ℝ) ^ 2 := by
  have hint2 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq
  have hint4 := integrable_pow4_gaussianReal v
  have hcm2 : Integrable (fun x : ℝ ↦ 2 * (v : ℝ) * x ^ 2) (gaussianReal 0 v) :=
    hint2.const_mul (2 * (v : ℝ))
  have hdiff : Integrable (fun a : ℝ ↦ a ^ 4 - 2 * (v : ℝ) * a ^ 2) (gaussianReal 0 v) :=
    hint4.sub hcm2
  have hexpand : ∀ x : ℝ, (x ^ 2 - (v : ℝ)) ^ 2 = x ^ 4 - 2 * (v : ℝ) * x ^ 2 + (v : ℝ) ^ 2 :=
    fun x ↦ by ring
  have huniv : (gaussianReal 0 v).real Set.univ = 1 := by
    rw [measureReal_def, measure_univ, ENNReal.toReal_one]
  rw [integral_congr_ae (Filter.Eventually.of_forall hexpand),
      integral_add hdiff (integrable_const _),
      integral_sub hint4 hcm2,
      integral_pow4_gaussianReal, integral_const_mul, integral_sq_gaussianReal, integral_const,
      huniv]
  simp only [smul_eq_mul]
  ring

/-- **A centered squared Gaussian has mean zero**: `∫ (x² − v) ∂N(0,v) = 0`, i.e.
`E[X² − Var] = 0` for `X ~ N(0,v)`. (`E[X²] = v`.) -/
lemma integral_sq_sub_var_gaussianReal (v : ℝ≥0) :
    ∫ x, (x ^ 2 - (v : ℝ)) ∂(gaussianReal 0 v) = 0 := by
  have hint2 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq
  have huniv : (gaussianReal 0 v).real Set.univ = 1 := by
    rw [measureReal_def, measure_univ, ENNReal.toReal_one]
  rw [integral_sub hint2 (integrable_const _), integral_sq_gaussianReal, integral_const, huniv,
      one_smul, sub_self]

/-- The second moment of a Gaussian random variable: `X ~ N(m, v)` gives
`𝔼[X²] = m² + v` (`variance_eq_sub` on the law). -/
theorem integral_sq_of_hasLaw_gaussianReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X : Ω → ℝ} {m : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal m v) μ) : ∫ ω, X ω ^ 2 ∂μ = m ^ 2 + v := by
  have h := variance_eq_sub (memLp_id_gaussianReal' (μ := m) (v := v) 2 (by simp))
  simp only [variance_id_gaussianReal, Pi.pow_apply, id] at h
  rw [integral_id_gaussianReal] at h
  have hc := hX.integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
  simp only [Function.comp_def] at hc
  rw [hc]
  linarith

/-! ### Brownian increments -/

/-- For `s ≤ t : ℝ≥0`, the increment `B t − B s` of a pre-Brownian motion has law
`gaussianReal 0 (t - s)`. Degenne's `hasLaw_sub` states the variance as `nndist`; this is the
same fact with the `ℝ≥0` subtraction the time-indexed towers actually carry, which is the only
reason the conversion keeps reappearing. -/
lemma hasLaw_increment {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ) {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (fun ω ↦ B t ω - B s ω) (gaussianReal 0 (t - s)) μ := by
  have hL := hB.hasLaw_sub t s
  have hv : nndist (t : ℝ) (s : ℝ) = (t - s : ℝ≥0) := by
    apply NNReal.coe_injective
    rw [coe_nndist, Real.dist_eq, NNReal.coe_sub hst,
      abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))]
  rw [← hv]; exact hL

/-- A pre-Brownian increment `B t − B s` lies in `L²(μ)`, for any two times. -/
lemma memLp_increment {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ) (s t : ℝ≥0) :
    MemLp (fun ω ↦ B t ω - B s ω) 2 μ :=
  hB.isGaussianProcess.hasGaussianLaw_sub.memLp_two

/-! ### Sums and standardization of Gaussian variables -/

/-- A sum of `n` independent `N(m, v)` variables is `N(n·m, n·v)`. -/
theorem hasLaw_sum_range_gaussianReal {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω}
    {J : ℕ → Ω → ℝ} {m : ℝ} {v : ℝ≥0}
    (hJ : ∀ i, HasLaw (J i) (gaussianReal m v) Q) (hind : iIndepFun J Q) (n : ℕ) :
    HasLaw (∑ i ∈ Finset.range n, J i) (gaussianReal (n * m) (n * v)) Q := by
  have := (hJ 0).isProbabilityMeasure
  induction n with
  | zero =>
    simp only [Finset.sum_range_zero, Nat.cast_zero, zero_mul, gaussianReal_zero_var]
    exact hasLaw_dirac_of_ae_eq (ae_of_all _ fun _ ↦ rfl)
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h := (hind.indepFun_sum_range_succ₀ (fun i ↦ (hJ i).aemeasurable) n).hasLaw_add ih (hJ n)
    rw [gaussianReal_conv_gaussianReal] at h
    convert h using 2 <;> push_cast <;> ring

/-- Standardizing a Gaussian: if `X ∼ N(μ, s²)` with `s > 0`, then `(X − μ)/s ∼ N(0, 1)`. -/
theorem hasLaw_sub_div_of_gaussianReal {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω}
    {X : Ω → ℝ} {μ s : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal μ v) Q) (hs : 0 < s) (hv : (v : ℝ) = s ^ 2) :
    HasLaw (fun ω ↦ (X ω - μ) / s) (gaussianReal 0 1) Q := by
  have h := gaussianReal_const_mul (gaussianReal_sub_const hX μ) s⁻¹
  have hparam : gaussianReal (s⁻¹ * (μ - μ)) (.mk (s⁻¹ ^ 2) (sq_nonneg _) * v)
      = gaussianReal 0 1 := by
    congr 1
    · rw [sub_self, mul_zero]
    · ext
      rw [NNReal.coe_mul, NNReal.coe_mk, hv, NNReal.coe_one, inv_pow,
        inv_mul_cancel₀ (pow_pos hs 2).ne']
  rw [hparam] at h
  simpa only [div_eq_inv_mul] using h

end MathFinLib
