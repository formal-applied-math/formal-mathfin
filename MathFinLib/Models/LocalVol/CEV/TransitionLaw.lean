/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Models.LocalVol.CEV.Model
public import MathFinLib.Probability.Brownian.Ito.Filtered.ExitDynkin
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoJet
public import MathFinLib.Probability.Laws.Esscher
public import MathFinLib.Probability.Laws.NoncentralChiSquaredDuality

/-!
# The transition law of the CEV model

Let `S` be the CEV process `dS = r S dt + σ S ^ β dW`, `0 ≤ β < 1`, absorbed at zero, with `σ ≠ 0`
and `S₀ = s₀ > 0`. Put

`k = 1 / (2 (1−β)² σ² ∫₀ᵀ e^{2r(1−β)s} ds)`, `x = k s₀^{2(1−β)} e^{2r(1−β)T}`,

so that `k = r / (σ² (1−β) (e^{2r(1−β)T} − 1))` for `r ≠ 0`. The law of `S_T` is found from the
stochastic equation, without a transition density and without the Kolmogorov equation:

* `E[S_T e^{−θ S_T^{2(1−β)}}]` has a closed form for every `θ > 0`
  (`IsAbsorbedCEV.integral_mul_exp_neg`). The function
  `s e^{A(T−t) − B(T−t) s^{2(1−β)}}` of time and price has no drift when `A` and `B` solve a
  Riccati equation, and Itô's formula up to the exit from a box gives the mean. A path that leaves
  through the low side contributes little, because the function is of the order of the price there.
* So under the measure with density `S_T`, the variable `2k S_T^{2(1−β)}` is noncentral chi-squared
  with `2 + 1/(1−β)` degrees of freedom and noncentrality `2x`, up to the mass `s₀ e^{rT}`
  (`IsAbsorbedCEV.map_withDensity_eq`).
* Schroder's identity (`lintegral_Ioi_rpow_noncentralChiSquaredMeasure`) turns this into the
  distribution of `S_T` under `μ`:
  `P(S_T > K) = χ²(2x; 1/(1−β), 2k K^{2(1−β)})` for `K ≥ 0` (`IsAbsorbedCEV.measure_gt`). For
  `K = 0` it is the probability that the price has not been absorbed.

This is the law of the price at one date from a constant starting price, for every process that
solves the equation. The Markov property and the joint law at several dates are not stated.

## Main definitions

* `clock`: `2 (1−β)² σ² ∫₀^τ e^{2r(1−β)s} ds`, the reciprocal of `k`.

## Main results

* `clock_eq`: the clock for `r ≠ 0`, in the printed form.
* `IsAbsorbedCEV.integral_mul_exp_neg`, `IsAbsorbedCEV.map_withDensity_eq`,
  `IsAbsorbedCEV.measure_gt`.

## References

* [M. Schroder, *Computing the Constant Elasticity of Variance Option Pricing
  Formula*][Schroder1989], as quoted in the next two
* [A. E. Lindsay and D. R. Brecher, *Simulation of the CEV process and the local martingale
  property*][LindsayBrecher2012], eqs. (11), (12)
* [A. Araneda, *The fractional and mixed-fractional CEV model*][Araneda2020], eqs. (5)–(8)

## Tags

constant elasticity of variance, transition law, noncentral chi-squared, Riccati equation,
MSC 60J60, MSC 60E10, MSC 91G20
-/

@[expose] public section

noncomputable section
namespace MathFinLib.CEV

open MeasureTheory ProbabilityTheory Filter Topology
open MathFinLib.AbsorbedPath (cutLevel cutLevel_pos cutLevel_anti exists_cutLevel_lt)
open MathFinLib.AdaptedDrift (driftPath driftPath_one)
open MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonIto MathFinLib.FilteredIto.CommonNoise
  MathFinLib.FilteredIto.LocalIto
open scoped NNReal ENNReal

/-! ### The clock and the exponents -/

section Exponents

variable {β r σ θ τ T : ℝ} {x : Fin 2 → ℝ}

/-- The clock `2 (1−β)² σ² ∫₀^τ e^{2r(1−β)s} ds` of the CEV model. -/
def clock (β r σ τ : ℝ) : ℝ :=
  2 * (1 - β) ^ 2 * σ ^ 2 * ∫ s in (0 : ℝ)..τ, Real.exp (2 * r * (1 - β) * s)

theorem clock_zero (β r σ : ℝ) : clock β r σ 0 = 0 := by simp [clock]

theorem clock_nonneg (hτ : 0 ≤ τ) : 0 ≤ clock β r σ τ :=
  mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg hτ fun _ _ ↦ (Real.exp_pos _).le)

theorem clock_pos (hβ1 : β < 1) (hσ : σ ≠ 0) (hτ : 0 < τ) : 0 < clock β r σ τ :=
  mul_pos (by have := sub_pos.2 hβ1; positivity)
    (intervalIntegral.intervalIntegral_pos_of_pos
      (Continuous.intervalIntegrable (by fun_prop) _ _) (fun _ ↦ Real.exp_pos _) hτ)

/-- For a rate that is not zero, `1 / k = σ² (1−β) (e^{2r(1−β)τ} − 1) / r`. -/
theorem clock_eq (hβ1 : β < 1) (hr : r ≠ 0) (σ τ : ℝ) :
    clock β r σ τ = σ ^ 2 * (1 - β) * (Real.exp (2 * r * (1 - β) * τ) - 1) / r := by
  have h : 1 - β ≠ 0 := (sub_pos.2 hβ1).ne'
  have hc : 2 * r * (1 - β) ≠ 0 := by positivity
  rw [clock, intervalIntegral.integral_comp_mul_left (fun s ↦ Real.exp s) hc, integral_exp,
    mul_zero, Real.exp_zero, smul_eq_mul]
  field_simp

theorem hasDerivAt_clock (β r σ τ : ℝ) :
    HasDerivAt (clock β r σ) (2 * (1 - β) ^ 2 * σ ^ 2 * Real.exp (2 * r * (1 - β) * τ)) τ :=
  ((show Continuous fun s ↦ Real.exp (2 * r * (1 - β) * s) by
    fun_prop).integral_hasStrictDerivAt 0 τ).hasDerivAt.const_mul _

theorem contDiff_clock (β r σ : ℝ) : ContDiff ℝ 2 (clock β r σ) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun τ ↦ (hasDerivAt_clock β r σ τ).differentiableAt, by simp, ?_⟩
  rw [funext fun τ ↦ (hasDerivAt_clock β r σ τ).deriv]
  fun_prop

/-- The coefficient `B` of `s^{2(1−β)}` in the exponent. -/
def expB (β r σ θ τ : ℝ) : ℝ :=
  θ * Real.exp (2 * r * (1 - β) * τ) / (1 + θ * clock β r σ τ)

/-- The part `A` of the exponent that does not depend on the price. -/
def expA (β r σ θ τ : ℝ) : ℝ :=
  r * τ - (1 + 1 / (2 * (1 - β))) * Real.log (1 + θ * clock β r σ τ)

/-- `B' = 2r(1−β) B − 2(1−β)² σ² B²`. -/
theorem hasDerivAt_expB (hu : 0 < 1 + θ * clock β r σ τ) :
    HasDerivAt (expB β r σ θ) (2 * r * (1 - β) * expB β r σ θ τ
      - 2 * (1 - β) ^ 2 * σ ^ 2 * expB β r σ θ τ ^ 2) τ := by
  have h1 := (((hasDerivAt_id τ).const_mul (2 * r * (1 - β))).exp.const_mul θ).div
    (((hasDerivAt_clock β r σ τ).const_mul θ).const_add 1) hu.ne'
  refine h1.congr_deriv ?_
  simp only [expB, id]
  field_simp

/-- `A' = r − (1−β)(3−2β) σ² B`. -/
theorem hasDerivAt_expA (hβ1 : β < 1) (hu : 0 < 1 + θ * clock β r σ τ) :
    HasDerivAt (expA β r σ θ)
      (r - (1 - β) * (3 - 2 * β) * σ ^ 2 * expB β r σ θ τ) τ := by
  have h : 1 - β ≠ 0 := (sub_pos.2 hβ1).ne'
  have h1 := ((hasDerivAt_id τ).const_mul r).sub
    ((((hasDerivAt_clock β r σ τ).const_mul θ).const_add 1).log hu.ne'
      |>.const_mul (1 + 1 / (2 * (1 - β))))
  refine h1.congr_deriv ?_
  simp only [expB]
  field_simp
  ring

theorem contDiffAt_expB (hu : 0 < 1 + θ * clock β r σ τ) : ContDiffAt ℝ 2 (expB β r σ θ) τ :=
  ContDiffAt.div (by fun_prop) (contDiffAt_const.add
    (contDiffAt_const.mul (contDiff_clock β r σ).contDiffAt)) hu.ne'

theorem contDiffAt_expA (hu : 0 < 1 + θ * clock β r σ τ) : ContDiffAt ℝ 2 (expA β r σ θ) τ :=
  (contDiffAt_const.mul contDiffAt_id).sub (contDiffAt_const.mul ((contDiffAt_const.add
    (contDiffAt_const.mul (contDiff_clock β r σ).contDiffAt)).log hu.ne'))

/-! ### The state `(t, S_t)` and a function without drift -/

/-- The drift of the state `(t, S_t)`. -/
def cevDrift (r : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![1, r * x 1]

/-- The noise of the state `(t, S_t)`. -/
def cevNoise (β σ : ℝ) (x : Fin 2 → ℝ) : Fin 2 → Unit → ℝ := ![fun _ ↦ 0, fun _ ↦ σ * x 1 ^ β]

theorem continuous_cevDrift (r : ℝ) (i : Fin 2) : Continuous fun x ↦ cevDrift r x i := by
  fin_cases i
  · exact continuous_const
  · exact continuous_const.mul (continuous_apply 1)

theorem continuous_cevNoise (hβ : 0 ≤ β) (σ : ℝ) (i : Fin 2) (j : Unit) :
    Continuous fun x ↦ cevNoise β σ x i j := by
  fin_cases i
  · exact continuous_const
  · exact continuous_const.mul ((continuous_apply 1).rpow_const fun _ ↦ Or.inr hβ)

/-- The function `s e^{A(T−t) − B(T−t) s^{2(1−β)}}` of the state `(t, s)`, for `s > 0`. -/
def transformFn (β r σ θ T : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  Real.exp (Real.log (x 1) + expA β r σ θ (T - x 0)
    - expB β r σ θ (T - x 0) * x 1 ^ (2 * (1 - β)))

theorem transformFn_eq (hx : 0 < x 1) : transformFn β r σ θ T x
    = x 1 * Real.exp (expA β r σ θ (T - x 0) - expB β r σ θ (T - x 0) * x 1 ^ (2 * (1 - β))) := by
  rw [transformFn, add_sub_assoc, Real.exp_add, Real.exp_log hx]

/-- A smooth function of time has no noise. -/
private lemma hasIto_time {ψ : ℝ → ℝ} {d : ℝ} (hψ : ContDiffAt ℝ 2 ψ (x 0))
    (hd : HasDerivAt ψ d (x 0)) :
    HasIto (cevDrift r x) (cevNoise β σ x) (fun y ↦ ψ (y 0)) x d (fun _ ↦ 0) := by
  have h2 : HasDerivAt (deriv ψ) (deriv (deriv ψ) (x 0)) (x 0) :=
    (hψ.differentiableAt_fderiv.clm_apply (differentiableAt_const 1)).hasDerivAt
  refine ((HasIto.coord (A := cevDrift r x) (S := cevNoise β σ x) (x := x) 0).comp hψ
    ((hψ.eventually (by simp)).mono fun y hy ↦ (hy.differentiableAt two_ne_zero).hasDerivAt)
    h2).congr ?_ fun m ↦ ?_
  · simp [cevDrift, cevNoise, hd.deriv]
  · simp [cevNoise]

/-- **The transform function has no drift.** -/
theorem hasIto_transformFn (hβ1 : β < 1) (hx : 0 < x 1) (hu : 0 < 1 + θ * clock β r σ (T - x 0)) :
    ∃ n, HasIto (cevDrift r x) (cevNoise β σ x) (transformFn β r σ θ T) x 0 n := by
  have hS := HasIto.coord (A := cevDrift r x) (S := cevNoise β σ x) (x := x) 1
  have hP := hS.comp (ψ := fun z ↦ z ^ (2 * (1 - β)))
    (ψ' := fun z ↦ 2 * (1 - β) * z ^ (2 * (1 - β) - 1))
    (ψ'' := 2 * (1 - β) * ((2 * (1 - β) - 1) * x 1 ^ (2 * (1 - β) - 1 - 1)))
    (Real.contDiffAt_rpow_const_of_ne hx.ne')
    ((eventually_ne_nhds hx.ne').mono fun z hz ↦ Real.hasDerivAt_rpow_const (Or.inl hz))
    ((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul _)
  have hs : HasDerivAt (fun t ↦ T - t) (-1) (x 0) := (hasDerivAt_id _).const_sub T
  have hsc : ContDiffAt ℝ 2 (fun t ↦ T - t) (x 0) := by fun_prop
  have hA := hasIto_time (r := r) (β := β) (σ := σ) (x := x)
    (ψ := fun t ↦ expA β r σ θ (T - t)) ((contDiffAt_expA hu).comp (x 0) hsc)
    ((hasDerivAt_expA hβ1 hu).comp (x 0) hs)
  have hB := hasIto_time (r := r) (β := β) (σ := σ) (x := x)
    (ψ := fun t ↦ expB β r σ θ (T - t)) ((contDiffAt_expB hu).comp (x 0) hsc)
    ((hasDerivAt_expB hu).comp (x 0) hs)
  have hL := (((hS.log_comp hx).add hA).sub (hB.mul hP)).comp (ψ := Real.exp) (ψ' := Real.exp)
    Real.contDiff_exp.contDiffAt (Eventually.of_forall Real.hasDerivAt_exp) (Real.hasDerivAt_exp _)
  refine ⟨_, hL.congr ?_ fun _ ↦ rfl⟩
  -- the algebra, with `q = x^β` and `P = x^{2(1−β)}`, so that `P q² = x²`
  have hkey : x 1 ^ (2 * (1 - β)) * (x 1 ^ β) ^ 2 = x 1 ^ 2 := by
    rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx, ← Real.rpow_natCast]
    push_cast
    ring_nf
  have hP0 : 0 < x 1 ^ (2 * (1 - β)) := Real.rpow_pos_of_pos hx _
  have hq : (x 1 ^ β) ^ 2 = x 1 ^ 2 / x 1 ^ (2 * (1 - β)) := by
    rw [eq_div_iff hP0.ne', mul_comm, hkey]
  simp only [Finset.univ_unique, Finset.sum_singleton, cevDrift, cevNoise, Matrix.cons_val_one,
    Matrix.cons_val_zero, Real.rpow_sub_one hx.ne']
  generalize expB β r σ θ (T - x 0) = B at *
  generalize x 1 ^ (2 * (1 - β)) = P at *
  generalize x 1 ^ β = q at *
  generalize Real.exp _ = e
  have h1 := hx.ne'
  linear_combination (norm := (field_simp; ring)) (e * (-(1 / 2 * σ ^ 2 / x 1 ^ 2)
    - B * (1 - β) * (1 - 2 * β) * P / x 1 ^ 2 * σ ^ 2)
    + 1 / 2 * e * σ ^ 2 / x 1 ^ 2 * (1 - 2 * (1 - β) * B * P) ^ 2) * hq

/-- The number `k s^{2(1−β)}` of a price `s ≥ 0`, with `k` the reciprocal of the clock. The numbers
`x` and `y` of the call formula are those of `s₀ e^{rT}` and of the strike. -/
def scaledPrice (β r σ T s : ℝ) : ℝ≥0 := (s ^ (2 * (1 - β)) / clock β r σ T).toNNReal

theorem coe_scaledPrice {s : ℝ} (hT : 0 ≤ T) (hs : 0 ≤ s) :
    (scaledPrice β r σ T s : ℝ) = s ^ (2 * (1 - β)) / clock β r σ T :=
  Real.coe_toNNReal _ (div_nonneg (Real.rpow_nonneg hs _) (clock_nonneg hT))

theorem two_mul_scaledPrice_lt {T : ℝ≥0} {s s' : ℝ} (hβ1 : β < 1) (hσ : σ ≠ 0) (hT : 0 < T)
    (hs : 0 ≤ s) (hs' : 0 ≤ s') :
    2 * (scaledPrice β r σ T s : ℝ) < 2 * scaledPrice β r σ T s' ↔ s < s' := by
  rw [coe_scaledPrice T.coe_nonneg hs, coe_scaledPrice T.coe_nonneg hs',
    mul_lt_mul_iff_right₀ two_pos,
    div_lt_div_iff_of_pos_right (clock_pos hβ1 hσ (NNReal.coe_pos.2 hT)),
    Real.rpow_lt_rpow_iff hs hs' (by linarith)]

end Exponents

/-! ### Two facts of analysis -/

/-- `x e^{−b x^p}` is bounded in `x ≥ 0`. -/
private lemma mul_exp_neg_rpow_le {b p x : ℝ} (hb : 0 < b) (hp : 0 < p) (hx : 0 ≤ x) :
    x * Real.exp (-(b * x ^ p)) ≤ ((b * p) ^ (1 / p))⁻¹ := by
  have h1 : (b * p * x ^ p) ^ (1 / p) ≤ Real.exp (b * x ^ p) := by
    have h := Real.add_one_le_exp (b * p * x ^ p)
    calc (b * p * x ^ p) ^ (1 / p) ≤ Real.exp (b * p * x ^ p) ^ (1 / p) := by
          gcongr
          linarith
      _ = Real.exp (b * x ^ p) := by rw [← Real.exp_mul]; congr 1; field_simp
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx, mul_one_div_cancel hp.ne',
    Real.rpow_one] at h1
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), inv_mul_eq_div,
    le_div_iff₀ (by positivity), mul_comm]
  exact h1

/-- A measure on `ℝ` is determined by the finite values of `∫ e^{−sz}` for `0 < s < 2`. Its product
with `e^{−z}` is finite and has exponential moments near `0`. -/
private lemma measure_eq_of_lintegral_exp_neg {m m' : Measure ℝ}
    (hfin : ∀ s ∈ Set.Ioo (0 : ℝ) 2, ∫⁻ z, ENNReal.ofReal (Real.exp (-(s * z))) ∂m' ≠ ∞)
    (h : ∀ s ∈ Set.Ioo (0 : ℝ) 2, ∫⁻ z, ENNReal.ofReal (Real.exp (-(s * z))) ∂m
      = ∫⁻ z, ENNReal.ofReal (Real.exp (-(s * z))) ∂m') : m = m' := by
  let f : ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (Real.exp (-z))
  have hf : Measurable f := by fun_prop
  have hlap (n : Measure ℝ) (t : ℝ) :
      ∫⁻ z, ENNReal.ofReal (Real.exp (t * id z)) ∂n.withDensity f
        = ∫⁻ z, ENNReal.ofReal (Real.exp (-((1 - t) * z))) ∂n := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hf (by fun_prop)]
    refine lintegral_congr fun z ↦ ?_
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    simp only [id]
    ring
  have hmgf (n : Measure ℝ) (t : ℝ) : mgf id (n.withDensity f) t
      = (∫⁻ z, ENNReal.ofReal (Real.exp (-((1 - t) * z))) ∂n).toReal := by
    rw [mgf, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      (by fun_prop), hlap]
  have hint (n : Measure ℝ) {t : ℝ}
      (hn : ∫⁻ z, ENNReal.ofReal (Real.exp (-((1 - t) * z))) ∂n ≠ ∞) :
      t ∈ integrableExpSet id (n.withDensity f) := by
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le), hlap]
    exact hn.lt_top
  have hF (n : Measure ℝ) (hn : ∫⁻ z, ENNReal.ofReal (Real.exp (-(1 * z))) ∂n ≠ ∞) :
      IsFiniteMeasure (n.withDensity f) :=
    isFiniteMeasure_withDensity (by simpa only [f, one_mul] using hn)
  have h1 : (1 : ℝ) ∈ Set.Ioo (0 : ℝ) 2 := by norm_num
  have := hF m' (hfin 1 h1)
  have := hF m (h 1 h1 ▸ hfin 1 h1)
  have hs {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) : 1 - t ∈ Set.Ioo (0 : ℝ) 2 :=
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hnhds : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hw : m.withDensity f = m'.withDensity f := by
    refine measure_eq_of_mgf_id_eventuallyEq (mem_interior_iff_mem_nhds.2 ?_) ?_
    · filter_upwards [hnhds] with t ht
      exact hint m (h _ (hs ht) ▸ hfin _ (hs ht))
    · filter_upwards [hnhds] with t ht
      rw [hmgf, hmgf, h _ (hs ht)]
  have hne (n : Measure ℝ) : (n.withDensity f).withDensity (fun z ↦ (f z)⁻¹) = n :=
    withDensity_inv_same hf (ae_of_all _ fun _ ↦ (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne')
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  rw [← hne m, hw, hne m']

/-! ### The transform of the price -/

namespace IsAbsorbedCEV

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {W S : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {β r σ s₀ θ K : ℝ}
  {hW : IsFilteredPreBrownian W ℱ μ} {hβ : 0 ≤ β}

/-- The state `(t, S_t)` solves its equation up to the exit from any set of positive prices. -/
theorem isSolutionIn (h : IsAbsorbedCEV hW hβ r σ s₀ T S) (hWc : ∀ ω, Continuous fun t ↦ W t ω)
    {U : Set (Fin 2 → ℝ)} (hU : ∀ x ∈ U, 0 < x 1) :
    IsSolutionIn (IsBrownianFamily.singleton hW) (continuous_cevDrift r)
      (continuous_cevNoise hβ σ) U T ![0, s₀] (fun t ω ↦ ![(t : ℝ), S t ω]) := by
  have ad (t : ℝ≥0) : StronglyMeasurable[ℱ t] fun ω ↦ (![(t : ℝ), S t ω] : Fin 2 → ℝ) := by
    have h1 := h.adapted t
    let : MeasurableSpace Ω := ℱ t
    refine (measurable_pi_iff.2 fun i ↦ ?_).stronglyMeasurable
    fin_cases i
    · exact measurable_const
    · exact h1.measurable
  have co (ω : Ω) : Continuous fun t : ℝ≥0 ↦ (![(t : ℝ), S t ω] : Fin 2 → ℝ) := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact NNReal.continuous_coe
    · exact h.continuous ω
  refine ⟨ad, co, fun ω ↦ ?_, ?_⟩
  · simp [h.initial ω]
  have h0 : PathwiseSquareIntegrable ℱ T (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) :=
    .ofContinuous (fun _ ↦ stronglyMeasurable_const) fun _ ↦ continuous_const
  filter_upwards [h.equation, localItoMod_eq_zero hW hWc h0] with ω h1 h2 t ht hpos i
  rw [localState, Fintype.sum_unique]
  have k0 : (t : ℝ) = 0 + driftPath (fun _ _ ↦ (1 : ℝ)) t ω + localItoMod hW h0 t ω := by
    rw [h2 t ht, driftPath_one, zero_add, add_zero]
  fin_cases i
  · exact k0
  · exact h1 t ht fun s hs ↦ hU _ (hpos s hs)

/-- **The transform of the price**: for `θ > 0`,
`E[S_T e^{−θ S_T^{2(1−β)}}] = s₀ e^{A(T) − B(T) s₀^{2(1−β)}}`. -/
theorem integral_mul_exp_neg (h : IsAbsorbedCEV hW hβ r σ s₀ T S)
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) (hβ1 : β < 1) (hs₀ : 0 < s₀) (hθ : 0 < θ) :
    Integrable (fun ω ↦ S T ω * Real.exp (-(θ * S T ω ^ (2 * (1 - β))))) μ ∧
    ∫ ω, S T ω * Real.exp (-(θ * S T ω ^ (2 * (1 - β)))) ∂μ
      = s₀ * Real.exp (expA β r σ θ T - expB β r σ θ T * s₀ ^ (2 * (1 - β))) := by
  have hp : 0 < 2 * (1 - β) := by linarith
  have hc := (contDiff_clock β r σ).continuous
  have hu0 {τ : ℝ} (hτ : 0 ≤ τ) : 0 < 1 + θ * clock β r σ τ := by
    have := clock_nonneg (β := β) (r := r) (σ := σ) hτ
    positivity
  have hB0 {τ : ℝ} (hτ : 0 ≤ τ) : 0 < expB β r σ θ τ :=
    div_pos (mul_pos hθ (Real.exp_pos _)) (hu0 hτ)
  -- the exponent is smooth a little beyond the horizon
  obtain ⟨ε, hε, hε1⟩ : ∃ ε > 0, ∀ τ ≥ -ε, 0 < 1 + θ * clock β r σ τ := by
    have h1 : ∀ᶠ τ in 𝓝 (0 : ℝ), 0 < 1 + θ * clock β r σ τ :=
      (continuous_const.add (continuous_const.mul hc)).continuousAt.eventually
        (lt_mem_nhds (hu0 le_rfl))
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨δ / 2, by positivity, fun τ hτ ↦ ?_⟩
    rcases le_total 0 τ with h2 | h2
    · exact hu0 h2
    · exact hb (by rw [Real.dist_eq, sub_zero, abs_of_nonpos h2]; linarith)
  let U : Set (Fin 2 → ℝ) := {x | 0 < x 1 ∧ 0 < 1 + θ * clock β r σ (T - x 0)}
  have hU : IsOpen U := (isOpen_lt continuous_const (continuous_apply 1)).inter
    (isOpen_lt continuous_const (continuous_const.add (continuous_const.mul
      (hc.comp (continuous_const.sub (continuous_apply 0))))))
  let I : ℕ → Fin 2 → Set ℝ := fun n ↦ ![Set.Icc (-1) (T + ε), Set.Icc (cutLevel n) (n + 1)]
  let J : ℕ → Fin 2 → Set ℝ := fun n ↦ ![Set.Ioo (-1) (T + ε), Set.Ioo (cutLevel n) (n + 1)]
  let V : ℕ → Set (Fin 2 → ℝ) := fun n ↦ Set.univ.pi (J n)
  let A : ℕ → Set (Fin 2 → ℝ) := fun n ↦ Set.univ.pi (I n)
  have hV (n : ℕ) : IsOpen (V n) := isOpen_set_pi Set.finite_univ fun i _ ↦ by
    fin_cases i <;> exact isOpen_Ioo
  have hA (n : ℕ) : IsCompact (A n) := isCompact_univ_pi fun i ↦ by
    fin_cases i <;> exact isCompact_Icc
  have hVA (n : ℕ) : V n ⊆ A n := Set.pi_mono fun i _ ↦ by
    fin_cases i <;> exact Set.Ioo_subset_Icc_self
  have hmA (n : ℕ) (x : Fin 2 → ℝ) :
      x ∈ A n ↔ x 0 ∈ Set.Icc (-1) (T + ε) ∧ x 1 ∈ Set.Icc (cutLevel n) (n + 1) := by
    simp [A, I, Set.mem_pi, Fin.forall_fin_two]
  have hmV (n : ℕ) (x : Fin 2 → ℝ) :
      x ∈ V n ↔ x 0 ∈ Set.Ioo (-1) (T + ε) ∧ x 1 ∈ Set.Ioo (cutLevel n) (n + 1) := by
    simp [V, J, Set.mem_pi, Fin.forall_fin_two]
  have hAU (n : ℕ) : A n ⊆ U := fun x hx ↦ by
    obtain ⟨h1, h2⟩ := (hmA n x).1 hx
    exact ⟨(cutLevel_pos n).trans_le h2.1, hε1 _ (by linarith [h1.2])⟩
  have hX := h.isSolutionIn hWc (U := U) fun x hx ↦ hx.1
  let X : ℝ≥0 → Ω → Fin 2 → ℝ := fun t ω ↦ ![(t : ℝ), S t ω]
  let g := transformFn β r σ θ T
  let ξ : ℕ → Ω → ℝ := fun n ω ↦ g (X (exitCap T X (V n) ω) ω)
  have hT0 (t : ℝ≥0) (ht : t ≤ T) : (t : ℝ) ∈ Set.Ioo (-1) (T + ε) :=
    ⟨by linarith [t.coe_nonneg], by linarith [NNReal.coe_le_coe.2 ht]⟩
  -- the starting point is in all boxes from some index on
  obtain ⟨n₁, hn₁⟩ := exists_cutLevel_lt hs₀
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge s₀
  have hstart {n : ℕ} (hn : max n₁ n₂ ≤ n) : (![0, s₀] : Fin 2 → ℝ) ∈ A n := by
    have h1 : (n₂ : ℝ) ≤ n := Nat.cast_le.2 ((le_max_right _ _).trans hn)
    refine (hmA n _).2 ⟨Set.Ioo_subset_Icc_self (by simpa using hT0 0 zero_le), ?_, ?_⟩
    · exact (cutLevel_anti ((le_max_left _ _).trans hn)).trans hn₁.le
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      linarith
  -- the mean at the exit from the box is the value at the start
  have hmean {n : ℕ} (hn : max n₁ n₂ ≤ n) :
      Integrable (ξ n) μ ∧ ∫ ω, ξ n ω ∂μ = g ![0, s₀] := by
    have hBc : ∀ (_ : Unit) ω, Continuous fun t ↦ W t ω := fun _ ↦ hWc
    have hgen (x : Fin 2 → ℝ) (hx : x ∈ U) := hasIto_transformFn (T := T) hβ1 hx.1 hx.2
    obtain ⟨i1, l1⟩ := hX.le_integral_exit (g := g) hBc hU (hV n) (hA n) (hVA n) (hAU n)
      (hstart hn) (D := Set.univ) (fun _ _ _ ↦ trivial)
      (fun x hx ↦ (hgen x hx).choose_spec.contDiffAt)
      fun x hx _ ↦ (hgen x (hAU n hx)).choose_spec.drift.ge
    obtain ⟨-, l2⟩ := hX.le_integral_exit (g := fun x ↦ -g x) hBc hU (hV n) (hA n) (hVA n) (hAU n)
      (hstart hn) (D := Set.univ) (fun _ _ _ ↦ trivial)
      (fun x hx ↦ (hgen x hx).choose_spec.contDiffAt.neg)
      fun x hx _ ↦ by
        rw [generator_neg, (hgen x (hAU n hx)).choose_spec.drift, neg_zero]
    rw [integral_neg, neg_le_neg_iff] at l2
    exact ⟨i1, le_antisymm l2 l1⟩
  -- bounds for the exponent on `[0, T]`
  have hcA : ContinuousOn (fun τ ↦ Real.exp (expA β r σ θ τ)) (Set.Icc 0 T) := fun τ hτ ↦
    (contDiffAt_expA (hu0 hτ.1)).continuousAt.rexp.continuousWithinAt
  have hcB : ContinuousOn (fun τ ↦ Real.exp (expA β r σ θ τ)
      * ((expB β r σ θ τ * (2 * (1 - β))) ^ (1 / (2 * (1 - β))))⁻¹) (Set.Icc 0 T) := fun τ hτ ↦ by
    have h1 := mul_pos (hB0 hτ.1) hp
    exact (((contDiffAt_expA (hu0 hτ.1)).continuousAt.rexp).mul
      ((((contDiffAt_expB (hu0 hτ.1)).continuousAt.mul continuousAt_const).rpow_const
        (Or.inl h1.ne')).inv₀ (Real.rpow_pos_of_pos h1 _).ne')).continuousWithinAt
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hcA
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hcB
  have hmem {n : ℕ} (hn : max n₁ n₂ ≤ n) (ω : Ω) : X (exitCap T X (V n) ω) ω ∈ A n :=
    mem_of_le_exitCap (hX.continuous ω) (hA n).isClosed (hVA n) (by
      rw [show X 0 ω = ![0, s₀] from hX.initial ω]
      exact hstart hn) le_rfl
  have hτ (t : ℝ≥0) (ht : t ≤ T) : (T - t : ℝ) ∈ Set.Icc (0 : ℝ) T :=
    ⟨sub_nonneg.2 (NNReal.coe_le_coe.2 ht), sub_le_self _ t.coe_nonneg⟩
  have hgX (t : ℝ≥0) (ω : Ω) (hS : 0 < S t ω) : g (X t ω) = S t ω * (Real.exp (expA β r σ θ (T - t))
      * Real.exp (-(expB β r σ θ (T - t) * S t ω ^ (2 * (1 - β))))) := by
    rw [← Real.exp_add, ← sub_eq_add_neg]
    exact transformFn_eq (x := X t ω) hS
  have hb1 (t : ℝ≥0) (ht : t ≤ T) (ω : Ω) (hS : 0 < S t ω) : g (X t ω) ≤ S t ω * C₁ := by
    rw [hgX t ω hS]
    refine mul_le_mul_of_nonneg_left ?_ hS.le
    refine (mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.2 ?_)).trans
      ((le_abs_self _).trans (hC₁ _ (hτ t ht)))
    have := hB0 (hτ t ht).1
    exact neg_nonpos.2 (by positivity)
  have hb2 (t : ℝ≥0) (ht : t ≤ T) (ω : Ω) (hS : 0 < S t ω) : g (X t ω) ≤ C₂ := by
    rw [hgX t ω hS, mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (mul_exp_neg_rpow_le (hB0 (hτ t ht).1) hp hS.le)
      (Real.exp_pos _).le).trans ((le_abs_self _).trans (hC₂ _ (hτ t ht)))
  have hbound : ∀ᶠ n in atTop, ∀ᵐ ω ∂μ, ‖ξ n ω‖ ≤ C₂ := by
    filter_upwards [eventually_ge_atTop (max n₁ n₂)] with n hn
    refine ae_of_all _ fun ω ↦ ?_
    refine (Real.norm_of_nonneg (Real.exp_pos _).le).trans_le ?_
    exact hb2 _ (exitCap_le _ _ _) ω
      ((cutLevel_pos n).trans_le ((hmA n _).1 (hmem hn ω)).2.1)
  -- the limit along each path
  have hlim (ω : Ω) : Tendsto (fun n ↦ ξ n ω) atTop
      (𝓝 (S T ω * Real.exp (-(θ * S T ω ^ (2 * (1 - β)))))) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
      (h.continuous ω).continuousOn
    obtain ⟨N, hN⟩ := exists_nat_ge C
    have htop {n : ℕ} (hn : N ≤ n) (s : ℝ≥0) (hs : s ≤ T) : S s ω < n + 1 := by
      have h1 := (le_abs_self _).trans (hC s ⟨zero_le, hs⟩)
      have h2 : (N : ℝ) ≤ n := Nat.cast_le.2 hn
      linarith
    rcases (h.nonneg T ω).eq_or_lt with h0 | h0
    · -- absorbed: the exit is through the low side
      rw [← h0, zero_mul]
      have hl : Tendsto (fun n ↦ cutLevel n * C₁) atTop (𝓝 0) := by
        rw [← zero_mul C₁]
        exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const C₁
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
        (.of_forall fun n ↦ (Real.exp_pos _).le) ?_
      filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (max n₁ n₂)] with n hn hn'
      have he := exitCap_le (T := T) X (V n) ω
      have h1 := notMem_exitCap (T := T) (X := X) (V := V n) (ω := ω) (hV n)
        (hX.continuous ω) (fun hm ↦ by
        have h7 : cutLevel n < S T ω := ((hmV n _).1 hm).2.1
        exact ((cutLevel_pos n).trans h7).ne h0)
      have h2 : S (exitCap T X (V n) ω) ω ≤ cutLevel n := by
        by_contra! h3
        exact h1 ((hmV n _).2 ⟨hT0 _ he, h3, htop hn _ he⟩)
      have hC0 : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0 ⟨le_rfl, T.coe_nonneg⟩)
      exact (hb1 _ he ω ((cutLevel_pos n).trans_le ((hmA n _).1 (hmem hn' ω)).2.1)).trans
        (mul_le_mul_of_nonneg_right h2 hC0)
    · -- alive: there is no exit from the large boxes
      have hpos (s : ℝ≥0) (hs : s ≤ T) : 0 < S s ω :=
        (h.nonneg s ω).lt_of_ne' fun h1 ↦ h0.ne' (h.absorbed ω s T hs h1)
      obtain ⟨u, hu, hmin⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_isMinOn
        ⟨0, le_rfl, zero_le⟩ (h.continuous ω).continuousOn
      obtain ⟨m, hm⟩ := exists_cutLevel_lt (hpos u hu.2)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N, eventually_ge_atTop m] with n hn hnm
      have hin : ∀ s ≤ T, X s ω ∈ V n := fun s hs ↦ (hmV n _).2 ⟨hT0 s hs,
        ((cutLevel_anti hnm).trans_lt hm).trans_le (hmin ⟨zero_le, hs⟩), htop hn s hs⟩
      have he : exitCap T X (V n) ω = T :=
        le_antisymm (exitCap_le _ _ _) (le_exitCap (hV n) (hX.continuous ω) le_rfl hin)
      simp only [ξ, he]
      rw [hgX T ω h0]
      simp [expA, expB, clock_zero]
  have hint : Integrable (fun ω ↦ S T ω * Real.exp (-(θ * S T ω ^ (2 * (1 - β))))) μ := by
    have hm := ((h.adapted T).mono (ℱ.le T)).measurable
    refine Integrable.of_bound (by fun_prop) ((θ * (2 * (1 - β))) ^ (1 / (2 * (1 - β))))⁻¹
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (h.nonneg T ω) (Real.exp_pos _).le)]
    exact mul_exp_neg_rpow_le hθ hp (h.nonneg T ω)
  refine ⟨hint, ?_⟩
  have h1 := tendsto_integral_filter_of_dominated_convergence (μ := μ) (fun _ ↦ C₂)
    ((eventually_ge_atTop (max n₁ n₂)).mono fun n hn ↦ (hmean hn).1.aestronglyMeasurable) hbound
    (integrable_const _) (ae_of_all _ hlim)
  have h2 : Tendsto (fun n ↦ ∫ ω, ξ n ω ∂μ) atTop (𝓝 (g ![0, s₀])) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop (max n₁ n₂)).mono fun n hn ↦ (hmean hn).2.symm)
  rw [tendsto_nhds_unique h1 h2]
  refine (transformFn_eq (by simpa using hs₀)).trans ?_
  simp

/-- **The law of the scaled price under the measure with density `S_T`**: noncentral chi-squared
with `2 + 1/(1−β)` degrees of freedom and noncentrality `2x`, times the forward price. -/
theorem map_withDensity_eq (h : IsAbsorbedCEV hW hβ r σ s₀ T S)
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) (hβ1 : β < 1) (hσ : σ ≠ 0) (hs₀ : 0 < s₀) (hT : 0 < T) :
    (μ.withDensity fun ω ↦ ENNReal.ofReal (S T ω)).map
        (fun ω ↦ 2 * (scaledPrice β r σ T (S T ω) : ℝ))
      = ENNReal.ofReal (s₀ * Real.exp (r * T)) • noncentralChiSquaredMeasure (2 + 1 / (1 - β))
          (2 * scaledPrice β r σ T (s₀ * Real.exp (r * T))) := by
  have hb : 0 < 1 - β := sub_pos.2 hβ1
  have hc : 0 < clock β r σ T := clock_pos hβ1 hσ (NNReal.coe_pos.2 hT)
  have hm := ((h.adapted T).mono (ℱ.le T)).measurable
  have hδ : 0 < 2 + 1 / (1 - β) := by positivity
  have hq : Measurable fun ω ↦ 2 * (scaledPrice β r σ T (S T ω) : ℝ) := by
    unfold scaledPrice
    fun_prop
  set f := s₀ * Real.exp (r * T) with hf
  have hf0 : 0 < f := by positivity
  set l := 2 * scaledPrice β r σ T f with hl
  have hl0 : (l : ℝ) = 2 * (f ^ (2 * (1 - β)) / clock β r σ T) := by
    rw [hl, NNReal.coe_mul, coe_scaledPrice T.coe_nonneg hf0.le]
    norm_num
  have hR {s : ℝ} (hs : 0 < s) :
      ∫⁻ z, ENNReal.ofReal (Real.exp (-(s * z)))
          ∂(ENNReal.ofReal f • noncentralChiSquaredMeasure (2 + 1 / (1 - β)) l)
        = ENNReal.ofReal (f * ((1 + 2 * s) ^ (-((2 + 1 / (1 - β)) / 2))
          * Real.exp (-(l * s) / (1 + 2 * s)))) := by
    have h1 := integral_exp_neg_mul_noncentralChiSquaredMeasure hδ l (s := s) (by linarith)
    have h2 : 0 < (1 + 2 * s) ^ (-((2 + 1 / (1 - β)) / 2))
        * Real.exp (-(l * s) / (1 + 2 * s)) := by positivity
    have hi : Integrable (fun z ↦ Real.exp (-(s * z)))
        (noncentralChiSquaredMeasure (2 + 1 / (1 - β)) l) := by
      by_contra hn
      rw [integral_undef (by simpa using hn)] at h1
      exact h2.ne h1
    rw [lintegral_smul_measure, smul_eq_mul, ← ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le), ← ENNReal.ofReal_mul hf0.le]
    congr 2
  refine measure_eq_of_lintegral_exp_neg (fun s hs ↦ hR hs.1 ▸ ENNReal.ofReal_ne_top) fun s hs ↦ ?_
  have hs0 := hs.1
  have hθ : 0 < 2 * s / clock β r σ T := by positivity
  obtain ⟨hi, he⟩ := h.integral_mul_exp_neg hWc hβ1 hs₀ hθ
  rw [hR hs.1, lintegral_map (by fun_prop) hq,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  have hu : 1 + 2 * s / clock β r σ T * clock β r σ T = 1 + 2 * s := by field_simp
  have hu0 : 0 < 1 + 2 * s := by positivity
  have hfp : f ^ (2 * (1 - β)) = s₀ ^ (2 * (1 - β)) * Real.exp (2 * r * (1 - β) * T) := by
    rw [hf, Real.mul_rpow hs₀.le (Real.exp_pos _).le, ← Real.exp_mul]
    ring_nf
  calc _ = ∫⁻ ω, ENNReal.ofReal (S T ω
          * Real.exp (-(2 * s / clock β r σ T * S T ω ^ (2 * (1 - β))))) ∂μ := by
        refine lintegral_congr fun ω ↦ ?_
        rw [Pi.mul_apply, ← ENNReal.ofReal_mul (h.nonneg T ω),
          coe_scaledPrice T.coe_nonneg (h.nonneg T ω)]
        congr 4
        ring
    _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hi
          (ae_of_all _ fun ω ↦ mul_nonneg (h.nonneg T ω) (Real.exp_pos _).le), he]
        congr 1
        rw [expA, expB, hu, hl0, hfp, hf, Real.rpow_def_of_pos hu0, mul_assoc s₀, ← Real.exp_add,
          ← Real.exp_add]
        congr 2
        field_simp
        ring

/-- `∫_{S_T > K} S_T dμ`, the first term of the call price. -/
theorem setLIntegral_gt (h : IsAbsorbedCEV hW hβ r σ s₀ T S)
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) (hβ1 : β < 1) (hσ : σ ≠ 0) (hs₀ : 0 < s₀) (hT : 0 < T)
    (hK : 0 ≤ K) :
    ∫⁻ ω in {ω | K < S T ω}, ENNReal.ofReal (S T ω) ∂μ
      = ENNReal.ofReal (s₀ * Real.exp (r * T)) * noncentralChiSquaredMeasure (2 + 1 / (1 - β))
          (2 * scaledPrice β r σ T (s₀ * Real.exp (r * T)))
          (Set.Ioi (2 * scaledPrice β r σ T K)) := by
  have hm := ((h.adapted T).mono (ℱ.le T)).measurable
  rw [← smul_eq_mul, ← smul_apply, ← h.map_withDensity_eq hWc hβ1 hσ hs₀ hT,
    Measure.map_apply (by unfold scaledPrice; fun_prop) measurableSet_Ioi,
    ← withDensity_apply _ (measurableSet_lt measurable_const hm)]
  congr 1
  ext ω
  exact (two_mul_scaledPrice_lt hβ1 hσ hT hK (h.nonneg T ω)).symm

/-- **The transition law of the CEV model**: for `K ≥ 0`,
`P(S_T > K) = χ²(2x; 1/(1−β), 2k K^{2(1−β)})`. -/
theorem measure_gt (h : IsAbsorbedCEV hW hβ r σ s₀ T S)
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) (hβ1 : β < 1) (hσ : σ ≠ 0) (hs₀ : 0 < s₀) (hT : 0 < T)
    (hK : 0 ≤ K) :
    μ {ω | K < S T ω} = noncentralChiSquaredMeasure (1 / (1 - β)) (2 * scaledPrice β r σ T K)
      (Set.Iic (2 * scaledPrice β r σ T (s₀ * Real.exp (r * T)))) := by
  have hb : 0 < 1 - β := sub_pos.2 hβ1
  have hp : 0 < 2 * (1 - β) := by positivity
  have hc : 0 < clock β r σ T := clock_pos hβ1 hσ (NNReal.coe_pos.2 hT)
  have hm := ((h.adapted T).mono (ℱ.le T)).measurable
  have hq : Measurable fun ω ↦ 2 * (scaledPrice β r σ T (S T ω) : ℝ) := by
    unfold scaledPrice
    fun_prop
  have hset : MeasurableSet {ω | K < S T ω} := measurableSet_lt measurable_const hm
  -- `(2k s^{2(1−β)})^{1/(2(1−β))}` is a multiple of `s`
  have hroot {s : ℝ} (hs : 0 ≤ s) : (2 * (scaledPrice β r σ T s : ℝ)) ^ (1 / (2 * (1 - β)))
      = (2 / clock β r σ T) ^ (1 / (2 * (1 - β))) * s := by
    rw [coe_scaledPrice T.coe_nonneg hs, show 2 * (s ^ (2 * (1 - β)) / clock β r σ T)
      = 2 / clock β r σ T * s ^ (2 * (1 - β)) by ring, Real.mul_rpow (by positivity)
      (by positivity), ← Real.rpow_mul hs, mul_one_div_cancel hp.ne', Real.rpow_one]
  set f := s₀ * Real.exp (r * T) with hf
  have hf0 : 0 < f := by positivity
  have key := lintegral_Ioi_rpow_noncentralChiSquaredMeasure (ν := 1 / (2 * (1 - β)))
    (by positivity) (2 * scaledPrice β r σ T f) (2 * scaledPrice β r σ T K)
  rw [show 2 * (1 / (2 * (1 - β))) = 1 / (1 - β) by field_simp, add_comm (1 / (1 - β))] at key
  push_cast at key
  rw [← key, hroot hf0.le, ENNReal.ofReal_mul (by positivity), mul_assoc, ← smul_eq_mul
    (ENNReal.ofReal f), ← lintegral_smul_measure, ← Measure.restrict_smul,
    ← h.map_withDensity_eq hWc hβ1 hσ hs₀ hT, setLIntegral_map measurableSet_Ioi (by fun_prop) hq,
    show (fun ω ↦ 2 * (scaledPrice β r σ T (S T ω) : ℝ)) ⁻¹' Set.Ioi (2 * scaledPrice β r σ T K)
      = {ω | K < S T ω} from Set.ext fun ω ↦
        two_mul_scaledPrice_lt hβ1 hσ hT hK (h.nonneg T ω),
    setLIntegral_withDensity_eq_setLIntegral_mul _ (by fun_prop) (by fun_prop) hset,
    ← lintegral_const_mul _ (by fun_prop), ← setLIntegral_one]
  refine setLIntegral_congr_fun hset fun ω hω ↦ ?_
  have hS : 0 < S T ω := hK.trans_lt hω
  rw [Pi.mul_apply, Real.rpow_neg (by positivity), hroot hS.le, ← ENNReal.ofReal_mul hS.le,
    ← ENNReal.ofReal_mul (by positivity)]
  field_simp
  simp

/-- **The mean of the price is the forward price**, although the price can be absorbed at `0`. -/
theorem integral_eq (h : IsAbsorbedCEV hW hβ r σ s₀ T S) (hWc : ∀ ω, Continuous fun t ↦ W t ω)
    (hβ1 : β < 1) (hσ : σ ≠ 0) (hs₀ : 0 < s₀) (hT : 0 < T) :
    Integrable (S T) μ ∧ ∫ ω, S T ω ∂μ = s₀ * Real.exp (r * T) := by
  have hm := ((h.adapted T).mono (ℱ.le T)).measurable
  have := isProbabilityMeasure_noncentralChiSquaredMeasure
    (show 0 < 2 + 1 / (1 - β) by have := sub_pos.2 hβ1; positivity)
    (2 * scaledPrice β r σ T (s₀ * Real.exp (r * T)))
  have h1 := congrArg (· Set.univ) (h.map_withDensity_eq hWc hβ1 hσ hs₀ hT)
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one] at h1
  rw [Measure.map_apply (by unfold scaledPrice; fun_prop) .univ, Set.preimage_univ,
    withDensity_apply _ .univ, Measure.restrict_univ] at h1
  have hi : Integrable (S T) μ := ⟨hm.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (h.nonneg T)), h1]
    exact ENNReal.ofReal_lt_top⟩
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (h.nonneg T)) hm.aestronglyMeasurable, h1,
    ENNReal.toReal_ofReal (by positivity)]

end IsAbsorbedCEV

end MathFinLib.CEV
