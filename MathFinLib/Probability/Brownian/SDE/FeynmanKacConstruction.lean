/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Brownian.SDE.FeynmanKac
public import MathFinLib.Probability.Brownian.SDE.TransitionRegularity

/-!
# The Feynman–Kac formula: construction of the solution

Let `X` solve `dX = b(t, X) dt + σ(t, X) dB` from the point `x` at the time `t`, for a finite
Brownian family. This file proves that

`u(t, x) = e^{-r (T - t)} E[g(X_T)]`

is of class `C^{1,2}` on `[0, T] × ℝ^ι` and solves the terminal value problem

`u_t + b · u_x + ½ tr(σσᵀ u_xx) = r u`, `u(T, ·) = g`,

if `b` and `σ` are continuous in time and state and have continuous derivatives in the state of the
orders one and two that are bounded on each `[0, T] × ℝ^ι`, and `g` has bounded continuous
derivatives of the orders one and two. The verification theorems in
`MathFinLib.Probability.Brownian.SDE.FeynmanKac` go the other way: they start from a solution of the
equation. Together: `u` is the only solution of polynomial growth.

The proof has three parts. The mean `E[g(X_T)]` has continuous bounded derivatives in the state
(`MathFinLib.Probability.Brownian.SDE.TransitionRegularity`). A mean with such derivatives solves
the backward equation (`MathFinLib.Probability.Brownian.SDE.KolmogorovBackward`). The discount
factor and the uniqueness are added here.

## What is assumed, and what is not proved

* **A payoff with a kink**, such as that of a call. The uniqueness (`eqOn_feynmanKacValue`) and the
  continuity of `u` up to the time `T` (`continuous_feynmanKacValue`) cover it. For the existence
  one step is missing: that `E[g(X_T)]` has continuous derivatives in the state of the orders one
  and two before the time `T`, bounded on `[0, T'] × ℝ^ι` for `T' < T`, if the diffusion matrix is
  bounded away from zero. The equation follows from this
  (`exists_hasC12On_feynmanKacValue_of_forall_lt`).
* **Derivatives of polynomial growth** of `g` are not covered by the existence theorem, so `g` grows
  at most linearly there.
* **The diffusion matrix** may be degenerate.
* **The rate** `r` is a constant. For a rate `c(t, x)` the solution is not constructed.
* **The coefficients** are continuous in time and state together (the hypotheses `hbc` and `hσc`).
  The regularity in the state does not need this, the equation does.

## Main definitions

* `feynmanKacValue`: the discounted mean `u`, written with the transition kernel.

## Main results

* `FilteredIto.IsTwiceDifferentiableCoeff.exists_hasC12On_feynmanKacValue`: `u` is of class
  `C^{1,2}` and solves the equation.
* `FilteredIto.IsTwiceDifferentiableCoeff.eqOn_feynmanKacValue_iff`: existence and uniqueness, as an
  equivalence.
* `eqOn_feynmanKacValue`: uniqueness, for Lipschitz coefficients.
* `continuous_feynmanKacValue`: `u` is continuous in time and state, for Lipschitz coefficients and
  a continuous `g` of polynomial growth.
* `HasBoundedSpaceDerivs.exists_hasC12On_feynmanKacValue`,
  `exists_hasC12On_feynmanKacValue_of_forall_lt`: if the mean of `g` has bounded continuous
  derivatives in the state, up to the time `T` or before it, then `u` solves the equation there.
* `FilteredIto.isTwiceDifferentiableCoeff_of_continuous`: the hypotheses on the coefficients, from
  their continuity and the bounds of their derivatives.
* `FilteredIto.SolvesSDE.integral_exp_mul_eq_feynmanKacValue`: `u` as a mean over the paths of a
  solution.

## References

* [A. Friedman, *Stochastic Differential Equations and Applications*, Volume 1][Friedman1975SDE],
  chapter 5
* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Theorem 5.7.6 (the representation of a solution; used for the uniqueness)

## Tags

Feynman–Kac formula, backward Kolmogorov equation, terminal value problem, classical solution,
transition kernel, stochastic flow, MSC 60H30, MSC 35K10
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonNoise
open MathFinLib.FilteredIto.CommonIto (itoDriftND)
open scoped NNReal ENNReal

namespace MathFinLib

variable {ι J : Type*} [Fintype ι] [Fintype J] {b : ℝ≥0 → (ι → ℝ) → ι → ℝ}
  {σ : ℝ≥0 → (ι → ℝ) → ι → J → ℝ} {g : (ι → ℝ) → ℝ} {T : ℝ≥0}

/-- The discounted mean `e^{-r (T - t)} E[g (X_T)]`, where `X` solves the equation with the
coefficients `b` and `σ` and is at `x` at the time `t`. It is this mean if `g` is integrable for the
transition law, as for a continuous `g` of polynomial growth (`integrable_transitionKernel`);
otherwise the integral is `0`. For a time below zero the law is that from the time zero, for a time
after `T` it is the point mass at `x`; no statement about the equation uses these values. -/
def feynmanKacValue (hc : IsLipschitzCoeff b σ) (r : ℝ) (T : ℝ≥0) (g : (ι → ℝ) → ℝ)
    (p : ℝ × (ι → ℝ)) : ℝ :=
  Real.exp (-(r * (T - p.1))) * ∫ z, g z ∂transitionKernel hc p.1.toNNReal T p.2

/-- At the terminal time the value is `g`. -/
@[simp]
theorem feynmanKacValue_self (hc : IsLipschitzCoeff b σ) (r : ℝ) (T : ℝ≥0) (g : (ι → ℝ) → ℝ)
    (x : ι → ℝ) : feynmanKacValue hc r T g (T, x) = g x := by
  simp [feynmanKacValue, transitionKernel_of_le]

/-- **Continuous coefficients with bounded derivatives.** Coefficients that are continuous in time
and state and have continuous derivatives in the state of the orders one and two, bounded on each
`[0, T] × ℝ^ι`, are of the kind `IsTwiceDifferentiableCoeff`. That they are bounded at the state
zero for `t ≤ T` follows from the continuity in time. -/
theorem FilteredIto.isTwiceDifferentiableCoeff_of_continuous
    (hbc : Continuous (Function.uncurry b)) (hσc : Continuous (Function.uncurry σ))
    (hb2 : ∀ t, ContDiff ℝ 2 (b t)) (hσ2 : ∀ t, ContDiff ℝ 2 (σ t))
    (h1 : ∀ T, ∃ K : ℝ, ∀ t ≤ T, ∀ x, ‖fderiv ℝ (b t) x‖ ≤ K ∧ ‖fderiv ℝ (σ t) x‖ ≤ K)
    (h2 : ∀ T, ∃ K : ℝ, ∀ t ≤ T, ∀ x,
      ‖fderiv ℝ (fderiv ℝ (b t)) x‖ ≤ K ∧ ‖fderiv ℝ (fderiv ℝ (σ t)) x‖ ≤ K) :
    IsTwiceDifferentiableCoeff b σ := by
  refine isTwiceDifferentiableCoeff_of_contDiff hbc.measurable hσc.measurable hb2 hσ2 (fun T ↦ ?_)
    h1 h2
  have hc : Continuous fun t : ℝ≥0 ↦ (t, (0 : ι → ℝ)) := by fun_prop
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T)
    ((hbc.comp hc).prodMk (hσc.comp hc)).continuousOn
  exact ⟨K, fun t ht ↦ norm_prod_le_iff.1 (hK t ⟨zero_le, ht⟩)⟩

/-- **The value as a mean over paths**, on any space with a solution `Y` of the equation moved by
`s` which starts at `x`, for Brownian motions with continuous paths (`hBc`). If `g (Y (T - s))` is
not integrable, both sides are `0`; for `s > T` the time `T - s` is zero. -/
theorem FilteredIto.SolvesSDE.integral_exp_mul_eq_feynmanKacValue {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {B : J → ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianFamily B ℱ P} (hc : IsLipschitzCoeff b σ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {s : ℝ≥0}
    {Y : Ω → C(ℝ≥0, ι → ℝ)} (hY : SolvesSDE hB (fun t ↦ b (s + t)) (fun t ↦ σ (s + t)) Y)
    {x : ι → ℝ} (hx : ∀ᵐ ω ∂P, Y ω 0 = x) (hg : Continuous g) (r : ℝ) :
    ∫ ω, Real.exp (-(r * (T - s))) * g (Y ω (T - s)) ∂P = feynmanKacValue hc r T g (s, x) := by
  have hm : Measurable fun ω ↦ Y ω (T - s) :=
    (ContinuousMap.measurable_eval _).comp hY.measurable
  rw [integral_const_mul, feynmanKacValue, Real.toNNReal_coe,
    ← hY.map_eq_transitionKernel hc hBc hx, integral_map hm.aemeasurable hg.aestronglyMeasurable]

/-- **The value is continuous in time and state, up to the terminal time**, for Lipschitz
coefficients and a continuous `g` of polynomial growth, such as the payoff of a call. -/
theorem continuous_feynmanKacValue (hc : IsLipschitzCoeff b σ) (r : ℝ) (T : ℝ≥0) (hg : Continuous g)
    {A : ℝ} {m : ℕ} (hA : ∀ z, |g z| ≤ A * (‖z‖ + 1) ^ m) : Continuous (feynmanKacValue hc r T g) :=
  .mul (by fun_prop) ((continuous_integral_transitionKernel_of_growth hc hg hA T).comp
    (f := fun p : ℝ × (ι → ℝ) ↦ (p.1.toNNReal, p.2)) (by fun_prop))

variable [DecidableEq ι]

/-- The discount factor turns the equation of the mean into the equation of the discounted mean. -/
private theorem exists_hasC12On_feynmanKacValue_of_hasC12On {hc : IsLipschitzCoeff b σ}
    {w_x : ι → ℝ × (ι → ℝ) → ℝ} {w_xx : ι → ι → ℝ × (ι → ℝ) → ℝ} {U : Set (ℝ × (ι → ℝ))}
    (h : HasC12On (fun p ↦ ∫ z, g z ∂transitionKernel hc p.1.toNNReal T p.2) (fun p ↦
      -itoDriftND 0 w_x w_xx p (b p.1.toNNReal p.2) (σ p.1.toNNReal p.2)) w_x w_xx U) (r : ℝ) :
    ∃ u_t, HasC12On (feynmanKacValue hc r T g) u_t
        (fun i p ↦ Real.exp (-(r * (T - p.1))) * w_x i p)
        (fun i k p ↦ Real.exp (-(r * (T - p.1))) * w_xx i k p) U ∧
      ∀ p, itoDriftND u_t (fun i p ↦ Real.exp (-(r * (T - p.1))) * w_x i p)
        (fun i k p ↦ Real.exp (-(r * (T - p.1))) * w_xx i k p) p (b p.1.toNNReal p.2)
          (σ p.1.toNNReal p.2) = r * feynmanKacValue hc r T g p := by
  have hφ (t : ℝ) : HasDerivAt (fun t ↦ Real.exp (-(r * (T - t))))
      (r * Real.exp (-(r * (T - t)))) t := by
    have h1 := ((((hasDerivAt_id t).const_sub (T : ℝ)).const_mul r).fun_neg).exp
    simpa [mul_comm] using h1
  refine ⟨_, h.mul_time hφ (by fun_prop), fun p ↦ ?_⟩
  have h1 (i k : ι) (x : ℝ) : Real.exp (-(r * (T - p.1))) * w_xx i k p * x
      = Real.exp (-(r * (T - p.1))) * (w_xx i k p * x) := mul_assoc _ _ _
  simp only [itoDriftND, feynmanKacValue, Pi.zero_apply, zero_add, mul_assoc, ← Finset.mul_sum]
  ring

/-- **Regularity gives the equation.** If the mean of `g` under the transition law from `t` to `T`
has bounded partial derivatives in the state of the orders one and two, continuous in time and
state, and the coefficients are Lipschitz in the state and continuous, then the discounted mean `u`
is of class `C^{1,2}` on `[0, T] × ℝ^ι` and solves `u_t + b · u_x + ½ tr(σσᵀ u_xx) = r u` there. -/
theorem HasBoundedSpaceDerivs.exists_hasC12On_feynmanKacValue {hc : IsLipschitzCoeff b σ}
    {w_x : ι → ℝ × (ι → ℝ) → ℝ} {w_xx : ι → ι → ℝ × (ι → ℝ) → ℝ} {C : ℝ≥0}
    (hd : HasBoundedSpaceDerivs (fun p ↦ ∫ z, g z ∂transitionKernel hc p.1.toNNReal T p.2) w_x w_xx
      (Icc 0 (T : ℝ) ×ˢ univ) C) (hbc : Continuous (Function.uncurry b))
    (hσc : Continuous (Function.uncurry σ)) (r : ℝ) :
    ∃ u_t, HasC12On (feynmanKacValue hc r T g) u_t
        (fun i p ↦ Real.exp (-(r * (T - p.1))) * w_x i p)
        (fun i k p ↦ Real.exp (-(r * (T - p.1))) * w_xx i k p) (Icc 0 (T : ℝ) ×ˢ univ) ∧
      ∀ p, itoDriftND u_t (fun i p ↦ Real.exp (-(r * (T - p.1))) * w_x i p)
        (fun i k p ↦ Real.exp (-(r * (T - p.1))) * w_xx i k p) p (b p.1.toNNReal p.2)
          (σ p.1.toNNReal p.2) = r * feynmanKacValue hc r T g p :=
  exists_hasC12On_feynmanKacValue_of_hasC12On
    (hd.hasC12On_of_eq_integral_transitionKernel (g := g) hc hbc hσc fun s _ x ↦ by simp) r

/-- **Regularity before the terminal time gives the equation before the terminal time.** Here `g` is
continuous and of polynomial growth, and the derivatives in the state are bounded on each
`[0, T'] × ℝ^ι` with `T' < T`, by a bound that may depend on `T'`. This is what one expects for a
payoff with a kink and a diffusion matrix bounded away from zero; that the hypothesis `hd` holds
then is not proved here. By `continuous_feynmanKacValue` and `feynmanKacValue_self` the value is
continuous up to the time `T`, where it is `g`. -/
theorem exists_hasC12On_feynmanKacValue_of_forall_lt {hc : IsLipschitzCoeff b σ}
    {w_x : ι → ℝ × (ι → ℝ) → ℝ} {w_xx : ι → ι → ℝ × (ι → ℝ) → ℝ} (hg : Continuous g) {A : ℝ} {m : ℕ}
    (hA : ∀ z, |g z| ≤ A * (‖z‖ + 1) ^ m)
    (hd : ∀ T' : ℝ≥0, T' < T → ∃ C, HasBoundedSpaceDerivs
      (fun p ↦ ∫ z, g z ∂transitionKernel hc p.1.toNNReal T p.2) w_x w_xx
        (Icc 0 (T' : ℝ) ×ˢ univ) C)
    (hbc : Continuous (Function.uncurry b)) (hσc : Continuous (Function.uncurry σ)) (r : ℝ) :
    ∃ u_t, HasC12On (feynmanKacValue hc r T g) u_t
        (fun i p ↦ Real.exp (-(r * (T - p.1))) * w_x i p)
        (fun i k p ↦ Real.exp (-(r * (T - p.1))) * w_xx i k p) (Ico 0 (T : ℝ) ×ˢ univ) ∧
      ∀ p, itoDriftND u_t (fun i p ↦ Real.exp (-(r * (T - p.1))) * w_x i p)
        (fun i k p ↦ Real.exp (-(r * (T - p.1))) * w_xx i k p) p (b p.1.toNNReal p.2)
          (σ p.1.toNNReal p.2) = r * feynmanKacValue hc r T g p := by
  refine exists_hasC12On_feynmanKacValue_of_hasC12On (.of_forall_lt fun c hcT ↦ ?_) r
  lift c to ℝ≥0 using hcT.1
  have hc' : c < T := NNReal.coe_lt_coe.1 hcT.2
  obtain ⟨C, hd⟩ := hd c hc'
  exact hd.hasC12On_of_eq_integral_transitionKernel_of_le hc hbc hσc hg hA hc'.le
    fun s _ x ↦ by simp

/-- **Uniqueness for the Feynman–Kac equation.** Let the coefficients be Lipschitz in the state, and
let `u` be of class `C^{1,2}` on `(0, T) × ℝ^ι`, continuous and of polynomial growth on
`[0, T] × ℝ^ι`, and a solution of `u_t + b · u_x + ½ tr(σσᵀ u_xx) = r u` for `0 < t < T`. Then `u`
is the discounted mean of its terminal value. The terminal value need not be smooth: it may be the
payoff of a call. -/
theorem eqOn_feynmanKacValue (hc : IsLipschitzCoeff b σ) {u u_t : ℝ × (ι → ℝ) → ℝ}
    {u_x : ι → ℝ × (ι → ℝ) → ℝ} {u_xx : ι → ι → ℝ × (ι → ℝ) → ℝ} {r A : ℝ} {m : ℕ}
    (hu : HasC12On u u_t u_x u_xx (Ioo 0 (T : ℝ) ×ˢ univ))
    (huc : ContinuousOn u (Icc 0 (T : ℝ) ×ˢ univ))
    (hpde : ∀ t : ℝ≥0, 0 < t → t < T → ∀ x,
      itoDriftND u_t u_x u_xx ((t : ℝ), x) (b t x) (σ t x) = r * u ((t : ℝ), x))
    (hA : ∀ p ∈ Icc 0 (T : ℝ) ×ˢ univ, |u p| ≤ A * (‖p.2‖ + 1) ^ m) :
    EqOn u (feynmanKacValue hc r T fun x ↦ u ((T : ℝ), x)) (Icc 0 (T : ℝ) ×ˢ univ) := by
  have hmem (t : ℝ≥0) (ht : t ≤ T) (x : ι → ℝ) : ((t : ℝ), x) ∈ Icc 0 (T : ℝ) ×ˢ (univ : Set _) :=
    ⟨⟨t.2, ht⟩, mem_univ x⟩
  have hslice (t : ℝ≥0) (ht : t ≤ T) : Continuous fun x ↦ u ((t : ℝ), x) :=
    huc.comp_continuous (by fun_prop) (hmem t ht)
  have hA0 : 0 ≤ A := by simpa using (abs_nonneg _).trans (hA _ (hmem T le_rfl 0))
  have hdom {q R : ℝ} (hq : 0 ≤ q) (hR : q ≤ R) : A * (q + 1) ^ m ≤ A * (R + 1) ^ m := by gcongr
  -- a start after the time zero: the discounted function along the path has a constant mean
  have hpos (s : ℝ≥0) (h0 : 0 < s) (hs : s < T) (x : ι → ℝ) :
      u ((s : ℝ), x) = feynmanKacValue hc r T (fun x ↦ u ((T : ℝ), x)) ((s : ℝ), x) := by
    obtain ⟨Ω, _, P, _, ℱ, B, hB, Y, hBc, hY⟩ := (hc.shift s).exists_solvesSDE_from
    obtain ⟨hX, hx⟩ := hY x
    obtain ⟨K, hK⟩ := hc.shift s (T - s)
    have hX' := (hX (T - s)).congr_start hx
    obtain ⟨R, -, hR, hRi, -⟩ := hX'.exists_norm_le_integral_pow_le hBc hK
    have hsT : ((T - s : ℝ≥0) : ℝ) = T - s := NNReal.coe_sub hs.le
    have hadd (t : ℝ≥0) : (s : ℝ) + t = ((s + t : ℝ≥0) : ℝ) := (NNReal.coe_add s t).symm
    have hle {t : ℝ≥0} (ht : t ≤ T - s) : s + t ≤ T := by
      rw [add_comm]; exact (le_tsub_iff_right hs.le).1 ht
    have h1 := hX'.integral_discounted_eq hBc (c := fun _ _ ↦ r) (D := univ)
      (u := fun p ↦ u (s + p.1, p.2)) (G := fun ω ↦ Real.exp (|r| * T) *
        (A * (R ω + 1) ^ m)) hK.measurable_drift measurable_const
      (ae_of_all _ fun ω ↦ integrableOn_const (by simp [timeMeasure_Ioc]))
      (ae_of_all _ fun _ _ _ ↦ mem_univ _)
      ((isOpen_Ioo.prod isOpen_univ).preimage (by fun_prop)) (hu.comp_const_add s)
      (fun t ht x _ ↦ ⟨⟨by positivity,
        (hadd t).trans_lt (NNReal.coe_lt_coe.2 (lt_tsub_iff_left.1 ht))⟩, mem_univ _⟩)
      (huc.comp (by fun_prop) fun p hp ↦ ⟨⟨add_nonneg s.2 hp.1.1, by
        have := hp.1.2; rw [hsT] at this; linarith⟩, mem_univ _⟩)
      (fun t ht ↦ by simpa only [hadd] using (hslice _ (hle ht)).measurable)
      (fun t h0' ht x _ ↦ by
        simpa only [itoDriftND, hadd] using hpde (s + t) (by positivity) (lt_tsub_iff_left.1 ht) x)
      (((hRi m).const_mul A).const_mul _) (by
        filter_upwards [hR] with ω hω t ht
        have htT : (t : ℝ) ≤ T := NNReal.coe_le_coe.2 (ht.trans tsub_le_self)
        rw [abs_mul, Real.abs_exp, AdaptedDrift.driftPath_const]
        refine mul_le_mul (Real.exp_le_exp.2 ?_) ?_ (abs_nonneg _) (Real.exp_nonneg _)
        · calc -(t * r) ≤ |t * r| := neg_le_abs _
            _ = |r| * t := by rw [abs_mul, NNReal.abs_eq, mul_comm]
            _ ≤ |r| * T := by gcongr
        · rw [hadd]
          exact (hA _ (hmem _ (hle ht) _)).trans (hdom (norm_nonneg _) (hω t ht)))
    rw [← hX.integral_exp_mul_eq_feynmanKacValue hc hBc hx (hslice T le_rfl)]
    simpa [AdaptedDrift.driftPath_const, hsT, mul_comm] using h1.symm
  -- both sides are continuous on `[0, T]`
  rcases eq_zero_or_pos T with rfl | hT
  · rintro ⟨s, x⟩ ⟨hs, -⟩
    obtain rfl : s = 0 := by simpa using hs
    simpa using (feynmanKacValue_self hc r 0 (fun x ↦ u (((0 : ℝ≥0) : ℝ), x)) x).symm
  refine EqOn.of_subset_closure (s := Ioo 0 (T : ℝ) ×ˢ univ) ?_ huc (continuous_feynmanKacValue hc r
    T (hslice T le_rfl) fun z ↦ hA _ (hmem T le_rfl z)).continuousOn
    (prod_mono_left Ioo_subset_Icc_self) ?_
  · rintro ⟨s, x⟩ ⟨hs, -⟩
    lift s to ℝ≥0 using hs.1.le
    exact hpos s (NNReal.coe_pos.1 hs.1) (NNReal.coe_lt_coe.1 hs.2) x
  · rw [closure_prod_eq, closure_Ioo (NNReal.coe_pos.2 hT).ne, closure_univ]

variable (hc : IsTwiceDifferentiableCoeff b σ) (hb2 : ∀ t, Continuous (fderiv ℝ (fderiv ℝ (b t))))
  (hσ2 : ∀ t, Continuous (fderiv ℝ (fderiv ℝ (σ t)))) (hbc : Continuous (Function.uncurry b))
  (hσc : Continuous (Function.uncurry σ)) (hg : ContDiff ℝ 2 g) {A : ℝ}
  (hg1 : ∀ x, ‖fderiv ℝ g x‖ ≤ A) (hg2 : ∀ x, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ A) (r : ℝ) (T : ℝ≥0)
include hb2 hσ2 hbc hσc hg hg1 hg2

/-- **The Feynman–Kac formula, construction of the solution.** Let the coefficients `b` and `σ` be
continuous in time and state and have continuous derivatives in the state of the orders one and two
that are bounded on each `[0, T] × ℝ^ι`, and let `g` have bounded continuous derivatives of the
orders one and two. Then `u (t, x) = e^{-r (T - t)} E[g (X_T)]`, with `X` the
solution of `dX = b(t, X) dt + σ(t, X) dB` that is at `x` at the time `t`, is of class `C^{1,2}` on
`[0, T] × ℝ^ι`, its partial derivatives in the state are bounded, and it solves
`u_t + b · u_x + ½ tr(σσᵀ u_xx) = r u`. By `feynmanKacValue_self` its terminal value is `g`.

The derivative in time is two-sided for `0 < t < T`; at `t = 0` and `t = T` the statement says that
`u_t` is continuous up to the ends (`HasC12On` asks for the time derivative in the interior only).
The one-sided derivatives at the ends are stated for the mean without the discount factor, in
`HasBoundedSpaceDerivs.hasDerivWithinAt_time`. For a time outside `[0, T]` the equation in the last
line is the definition of `u_t` and says nothing. -/
theorem FilteredIto.IsTwiceDifferentiableCoeff.exists_hasC12On_feynmanKacValue :
    ∃ u_t u_x u_xx C,
      HasC12On (feynmanKacValue hc.isLipschitzCoeff r T g) u_t u_x u_xx (Icc 0 (T : ℝ) ×ˢ univ) ∧
      HasBoundedSpaceDerivs (feynmanKacValue hc.isLipschitzCoeff r T g) u_x u_xx
        (Icc 0 (T : ℝ) ×ˢ univ) C ∧
      ∀ p, itoDriftND u_t u_x u_xx p (b p.1.toNNReal p.2) (σ p.1.toNNReal p.2)
        = r * feynmanKacValue hc.isLipschitzCoeff r T g p := by
  obtain ⟨w_x, w_xx, C, hd⟩ := hc.exists_hasBoundedSpaceDerivs hb2 hσ2 hg hg1 hg2 T
  obtain ⟨u_t, hu, hpde⟩ := hd.exists_hasC12On_feynmanKacValue hbc hσc r
  have hb {t y : ℝ} (ht : t ∈ Icc 0 (T : ℝ)) (hy : |y| ≤ C) :
      |Real.exp (-(r * (T - t))) * y| ≤ (Real.exp (|r| * T)).toNNReal * C := by
    rw [abs_mul, Real.abs_exp, Real.coe_toNNReal _ (Real.exp_nonneg _)]
    refine mul_le_mul (Real.exp_le_exp.2 ?_) hy (abs_nonneg _) (Real.exp_nonneg _)
    calc -(r * (T - t)) ≤ |r * (T - t)| := neg_le_abs _
      _ = |r| * (T - t) := by rw [abs_mul, abs_of_nonneg (sub_nonneg.2 ht.2)]
      _ ≤ |r| * T := by gcongr; linarith [ht.1]
  exact ⟨u_t, _, _, (Real.exp (|r| * T)).toNNReal * C, hu, ⟨hu.space, hu.space_space,
    hu.continuousOn_space, hu.continuousOn_space_space,
    fun i p hp ↦ by simpa using hb hp.1 (hd.abs_space_le i p hp),
    fun i k p hp ↦ by simpa using hb hp.1 (hd.abs_space_space_le i k p hp)⟩, hpde⟩

/-- **The Feynman–Kac formula in both directions.** Under the hypotheses of
`exists_hasC12On_feynmanKacValue` the function `u (t, x) = e^{-r (T - t)} E[g (X_T)]` is, on
`[0, T] × ℝ^ι`, the only solution of the terminal value problem
`u_t + b · u_x + ½ tr(σσᵀ u_xx) = r u` for `0 < t < T`, `u(T, ·) = g`, in the class of the functions
that are `C^{1,2}` on `(0, T) × ℝ^ι` and continuous and of polynomial growth on `[0, T] × ℝ^ι`. -/
theorem FilteredIto.IsTwiceDifferentiableCoeff.eqOn_feynmanKacValue_iff {u : ℝ × (ι → ℝ) → ℝ} :
    EqOn u (feynmanKacValue hc.isLipschitzCoeff r T g) (Icc 0 (T : ℝ) ×ˢ univ) ↔
      (∃ u_t u_x u_xx, HasC12On u u_t u_x u_xx (Ioo 0 (T : ℝ) ×ˢ univ) ∧
        ∀ t : ℝ≥0, 0 < t → t < T → ∀ x,
          itoDriftND u_t u_x u_xx ((t : ℝ), x) (b t x) (σ t x) = r * u ((t : ℝ), x)) ∧
      ContinuousOn u (Icc 0 (T : ℝ) ×ˢ univ) ∧ (∀ x, u ((T : ℝ), x) = g x) ∧
      ∃ (A : ℝ) (m : ℕ), ∀ p ∈ Icc 0 (T : ℝ) ×ˢ univ, |u p| ≤ A * (‖p.2‖ + 1) ^ m := by
  refine ⟨fun h ↦ ?_, fun ⟨⟨u_t, u_x, u_xx, hu, hpde⟩, huc, hT, A, m, hA⟩ ↦ ?_⟩
  · obtain ⟨u_t, u_x, u_xx, C, hu, hd, hpde⟩ :=
      hc.exists_hasC12On_feynmanKacValue hb2 hσ2 hbc hσc hg hg1 hg2 r T
    obtain ⟨A, hA⟩ := hd.exists_abs_le hu.continuousOn
    have hs : Ioo 0 (T : ℝ) ×ˢ univ ⊆ Icc 0 (T : ℝ) ×ˢ (univ : Set (ι → ℝ)) :=
      prod_mono_left Ioo_subset_Icc_self
    refine ⟨⟨u_t, u_x, u_xx, (hu.mono hs).congr_of_eqOn (isOpen_Ioo.prod isOpen_univ) (h.mono hs),
      fun t h0 ht x ↦ ?_⟩, hu.continuousOn.congr h, fun x ↦ ?_, A, 1, fun p hp ↦ ?_⟩
    · rw [h (hs ⟨⟨NNReal.coe_pos.2 h0, NNReal.coe_lt_coe.2 ht⟩, mem_univ x⟩)]
      simpa using hpde ((t : ℝ), x)
    · rw [h ⟨⟨T.2, le_rfl⟩, mem_univ x⟩, feynmanKacValue_self]
    · rw [h hp, pow_one]
      exact hA p hp
  · simpa only [hT] using eqOn_feynmanKacValue hc.isLipschitzCoeff hu huc hpde hA

end MathFinLib
