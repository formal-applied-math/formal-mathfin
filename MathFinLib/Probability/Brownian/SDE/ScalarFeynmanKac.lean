/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Brownian.SDE.FeynmanKacConstruction
public import MathFinLib.Probability.Brownian.SDE.ScalarFlow

/-!
# The Feynman–Kac formula for one real state

For `dX = b(t, X) dt + ∑ⱼ σⱼ(t, X) dBʲ` with one real process `X` and finitely many Brownian motions
the function `u(t, x) = e^{-r (T - t)} E[g(X_T)]` solves

`u_t + b u_x + ½ (∑ⱼ σⱼ²) u_xx = r u`, `u(T, ·) = g`.

This is `MathFinLib.Probability.Brownian.SDE.FeynmanKacConstruction` for a state with one
coordinate, in terms of ordinary derivatives of functions of two real variables. The value `u(t, x)`
is `feynmanKacValue hc r T (fun x ↦ g (x ())) (t, fun _ ↦ x)`, with the coefficients read on
`Unit → ℝ` as in `MathFinLib.Probability.Brownian.SDE.ScalarSolution`.

The limits are those of the theorem for several states: the existence needs coefficients and a
terminal value with bounded continuous derivatives of the orders one and two in the state, and the
uniqueness needs Lipschitz coefficients only.

## Main results

* `FilteredIto.isTwiceDifferentiableCoeff_scalar_of_continuous`: the hypotheses on the coefficients,
  from their continuity and the bounds of their derivatives.
* `FilteredIto.IsTwiceDifferentiableCoeff.exists_hasDerivAt_feynmanKacValue`: existence.
* `eq_feynmanKacValue_of_hasDerivAt`: uniqueness, among functions of polynomial growth.

## References

* [A. Friedman, *Stochastic Differential Equations and Applications*, Volume 1][Friedman1975SDE],
  chapter 5
* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Theorem 5.7.6 (the representation of a solution; used for the uniqueness)

## Tags

Feynman–Kac formula, one-dimensional diffusion, terminal value problem, pricing equation, classical
solution, MSC 60H30, MSC 35K10, MSC 91G20
-/

@[expose] public section

noncomputable section

namespace MathFinLib

open Set
open MathFinLib.FilteredIto
open MathFinLib.FilteredIto.CommonIto (itoDriftND)
open scoped NNReal

variable {J : Type*} [Fintype J] {b : ℝ≥0 → ℝ → ℝ} {σ : ℝ≥0 → ℝ → J → ℝ} {g : ℝ → ℝ} {T : ℝ≥0}

/-- The drift of Itô's formula for a state with one coordinate. -/
theorem itoDriftND_unit (f_t : ℝ × (Unit → ℝ) → ℝ) (f_x : Unit → ℝ × (Unit → ℝ) → ℝ)
    (f_xx : Unit → Unit → ℝ × (Unit → ℝ) → ℝ) (p : ℝ × (Unit → ℝ)) (a : ℝ) (s : J → ℝ) :
    itoDriftND f_t f_x f_xx p (fun _ ↦ a) (fun _ ↦ s)
      = f_t p + a * f_x () p + 1 / 2 * (∑ j, s j ^ 2) * f_xx () () p := by
  simp only [itoDriftND, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, sq]
  ring

/-- `FilteredIto.isTwiceDifferentiableCoeff_of_continuous` for one real state, with ordinary
derivatives. -/
theorem FilteredIto.isTwiceDifferentiableCoeff_scalar_of_continuous
    (hbc : Continuous (Function.uncurry b)) (hσc : Continuous (Function.uncurry σ))
    (hb2 : ∀ t, ContDiff ℝ 2 (b t)) (hσ2 : ∀ t, ContDiff ℝ 2 (σ t))
    (h1 : ∀ T, ∃ K : ℝ, ∀ t ≤ T, ∀ x, ‖deriv (b t) x‖ ≤ K ∧ ‖deriv (σ t) x‖ ≤ K)
    (h2 : ∀ T, ∃ K : ℝ, ∀ t ≤ T, ∀ x, ‖deriv (deriv (b t)) x‖ ≤ K ∧ ‖deriv (deriv (σ t)) x‖ ≤ K) :
    IsTwiceDifferentiableCoeff (fun t (x : Unit → ℝ) (_ : Unit) ↦ b t (x ()))
      fun t x _ ↦ σ t (x ()) := by
  refine isTwiceDifferentiableCoeff_scalar hbc.measurable hσc.measurable hb2 hσ2 (fun T ↦ ?_) h1 h2
  have hc : Continuous fun t : ℝ≥0 ↦ (t, (0 : ℝ)) := by fun_prop
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T)
    ((hbc.comp hc).prodMk (hσc.comp hc)).continuousOn
  exact ⟨K, fun t ht ↦ norm_prod_le_iff.1 (hK t ⟨zero_le, ht⟩)⟩

/-- **The Feynman–Kac formula for one real state, construction of the solution.** Let the
coefficients `b` and `σⱼ` be continuous in time and state and have continuous derivatives in the
state of the orders one and two that are bounded on each `[0, T] × ℝ`
(`isTwiceDifferentiableCoeff_scalar_of_continuous`), and let `g` have bounded continuous derivatives
of the orders one and two. Then `u (t, x) = e^{-r (T - t)} E[g (X_T)]`, with `X` the solution that
is at `x` at the time `t`, has continuous derivatives `u_t`, `u_x` and `u_xx` on `[0, T] × ℝ`, and
`u_t + b u_x + ½ (∑ⱼ σⱼ²) u_xx = r u`, with `u (T, x) = g x`. The derivative in time is stated for
`0 < t < T`; at the ends only the continuity of `u_t` is. For `t > T` the equation is the definition
of `u_t` and says nothing. -/
theorem FilteredIto.IsTwiceDifferentiableCoeff.exists_hasDerivAt_feynmanKacValue
    (hc : IsTwiceDifferentiableCoeff (fun t (x : Unit → ℝ) (_ : Unit) ↦ b t (x ()))
      fun t x _ ↦ σ t (x ()))
    (hb2 : ∀ t, ContDiff ℝ 2 (b t)) (hσ2 : ∀ t, ContDiff ℝ 2 (σ t))
    (hbc : Continuous (Function.uncurry b)) (hσc : Continuous (Function.uncurry σ))
    (hg : ContDiff ℝ 2 g) {A : ℝ} (hg1 : ∀ x, |deriv g x| ≤ A) (hg2 : ∀ x, |deriv (deriv g) x| ≤ A)
    (r : ℝ) (T : ℝ≥0) :
    let u (t x : ℝ) : ℝ := feynmanKacValue hc.isLipschitzCoeff r T (fun x ↦ g (x ())) (t, fun _ ↦ x)
    ∃ u_t u_x u_xx : ℝ → ℝ → ℝ,
      (∀ t ∈ Ioo 0 (T : ℝ), ∀ x, HasDerivAt (fun t ↦ u t x) (u_t t x) t) ∧
      (∀ t ∈ Icc 0 (T : ℝ), ∀ x, HasDerivAt (u t) (u_x t x) x ∧ HasDerivAt (u_x t) (u_xx t x) x) ∧
      (∀ t : ℝ≥0, ∀ x,
        u_t t x + b t x * u_x t x + 1 / 2 * (∑ j, σ t x j ^ 2) * u_xx t x = r * u t x) ∧
      (∀ x, u T x = g x) ∧ ContinuousOn (Function.uncurry u) (Icc 0 (T : ℝ) ×ˢ univ) ∧
      ContinuousOn (Function.uncurry u_t) (Icc 0 (T : ℝ) ×ˢ univ) ∧
      ContinuousOn (Function.uncurry u_x) (Icc 0 (T : ℝ) ×ˢ univ) ∧
      ContinuousOn (Function.uncurry u_xx) (Icc 0 (T : ℝ) ×ˢ univ) := by
  intro u
  have hP : Continuous fun p : ℝ≥0 × (Unit → ℝ) ↦ (p.1, p.2 ()) := by fun_prop
  have hcoord : ContDiff ℝ 2 fun x : Unit → ℝ ↦ x () := by fun_prop
  have hcf {F : Type _} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : (Unit → ℝ) → F}
      (hf : ContDiff ℝ 2 f) : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  obtain ⟨u_t, u_x, u_xx, C, hu, -, hpde⟩ := hc.exists_hasC12On_feynmanKacValue
    (fun t ↦ hcf (contDiff_pi.2 fun _ ↦ (hb2 t).comp hcoord))
    (fun t ↦ ((contDiff_pi.2 fun _ ↦ (hσ2 t).comp hcoord).fderiv_right (m := 1)
      (by norm_num)).continuous_fderiv one_ne_zero)
    (continuous_pi fun _ ↦ hbc.comp hP) (continuous_pi fun _ ↦ hσc.comp hP) (hg.comp hcoord)
    (fun x ↦ (norm_fderiv_comp_unit_le (hg.differentiable two_ne_zero) x).trans (hg1 _))
    (fun x ↦ (norm_fderiv_fderiv_comp_unit_le hg x).trans (hg2 _)) r T
  have hcont {v : ℝ × (Unit → ℝ) → ℝ} (hv : ContinuousOn v (Icc 0 (T : ℝ) ×ˢ univ)) :
      ContinuousOn (Function.uncurry fun t x ↦ v (t, fun _ ↦ x)) (Icc 0 (T : ℝ) ×ˢ univ) :=
    hv.comp (f := fun p : ℝ × ℝ ↦ (p.1, fun _ : Unit ↦ p.2)) (by fun_prop)
      fun p hp ↦ ⟨hp.1, mem_univ _⟩
  refine ⟨fun t x ↦ u_t (t, fun _ ↦ x), fun t x ↦ u_x () (t, fun _ ↦ x),
    fun t x ↦ u_xx () () (t, fun _ ↦ x), fun t ht x ↦ ?_, fun t ht x ↦ ⟨?_, ?_⟩, fun t x ↦ ?_,
    fun x ↦ feynmanKacValue_self _ r T _ _, hcont hu.continuousOn, hcont hu.continuousOn_time,
    hcont (hu.continuousOn_space ()), hcont (hu.continuousOn_space_space () ())⟩
  · have hp : (t, fun _ : Unit ↦ x) ∈ interior (Icc 0 (T : ℝ) ×ˢ (univ : Set (Unit → ℝ))) := by
      rw [interior_prod_eq, interior_Icc, interior_univ]
      exact ⟨ht, mem_univ _⟩
    have h1 (s : ℝ) : (t, fun _ : Unit ↦ x) + (s - t) • ((1 : ℝ), (0 : Unit → ℝ))
        = (s, fun _ ↦ x) := by ext <;> simp
    have h2 := HasDerivAt.comp_sub_const t t (by rw [sub_self]; exact hu.time _ hp)
    simp only [h1] at h2
    exact h2
  · refine (hasLineDerivAt_unit_iff (f := fun x ↦ feynmanKacValue _ r T _ (t, x))).1 ?_
    simpa [HasLineDerivAt, Function.comp_def] using hu.space () (t, fun _ ↦ x) ⟨ht, mem_univ _⟩
  · refine (hasLineDerivAt_unit_iff (f := fun x ↦ u_x () (t, x))).1 ?_
    simpa [HasLineDerivAt] using hu.space_space () () (t, fun _ ↦ x) ⟨ht, mem_univ _⟩
  · have h1 := hpde (t, fun _ ↦ x)
    rwa [itoDriftND_unit, Real.toNNReal_coe] at h1

/-- **Uniqueness for one real state.** Let the coefficients be Lipschitz in the state, and let `u`
have continuous derivatives `u_t`, `u_x`, `u_xx` on `(0, T) × ℝ`, be continuous and of polynomial
growth on `[0, T] × ℝ`, and solve `u_t + b u_x + ½ (∑ⱼ σⱼ²) u_xx = r u` for `0 < t < T`. Then
`u (t, x)` is `e^{-r (T - t)} E[u (T, X_T)]` for the solution `X` that is at `x` at the time `t`.
The terminal value need not be smooth: it may be the payoff of a call. -/
theorem eq_feynmanKacValue_of_hasDerivAt
    (hc : IsLipschitzCoeff (fun t (x : Unit → ℝ) (_ : Unit) ↦ b t (x ())) fun t x _ ↦ σ t (x ()))
    {u u_t u_x u_xx : ℝ → ℝ → ℝ} {r A : ℝ} {m : ℕ}
    (ht : ∀ t ∈ Ioo 0 (T : ℝ), ∀ x, HasDerivAt (fun t ↦ u t x) (u_t t x) t)
    (hx : ∀ t ∈ Ioo 0 (T : ℝ), ∀ x, HasDerivAt (u t) (u_x t x) x)
    (hxx : ∀ t ∈ Ioo 0 (T : ℝ), ∀ x, HasDerivAt (u_x t) (u_xx t x) x)
    (huc : ContinuousOn (Function.uncurry u) (Icc 0 (T : ℝ) ×ˢ univ))
    (hct : ContinuousOn (Function.uncurry u_t) (Ioo 0 (T : ℝ) ×ˢ univ))
    (hcx : ContinuousOn (Function.uncurry u_x) (Ioo 0 (T : ℝ) ×ˢ univ))
    (hcxx : ContinuousOn (Function.uncurry u_xx) (Ioo 0 (T : ℝ) ×ˢ univ))
    (hpde : ∀ t : ℝ≥0, 0 < t → t < T → ∀ x,
      u_t t x + b t x * u_x t x + 1 / 2 * (∑ j, σ t x j ^ 2) * u_xx t x = r * u t x)
    (hA : ∀ t ∈ Icc 0 (T : ℝ), ∀ x, |u t x| ≤ A * (|x| + 1) ^ m) {t : ℝ} (h : t ∈ Icc 0 (T : ℝ))
    (x : ℝ) : u t x = feynmanKacValue hc r T (fun x ↦ u T (x ())) (t, fun _ ↦ x) := by
  have hP : Continuous fun p : ℝ × (Unit → ℝ) ↦ (p.1, p.2 ()) := by fun_prop
  have h1 : HasC12On (fun p : ℝ × (Unit → ℝ) ↦ u p.1 (p.2 ())) (fun p ↦ u_t p.1 (p.2 ()))
      (fun _ p ↦ u_x p.1 (p.2 ())) (fun _ _ p ↦ u_xx p.1 (p.2 ())) (Ioo 0 (T : ℝ) ×ˢ univ) :=
    (HasC12On.of_scalar (U := Ioo 0 (T : ℝ) ×ˢ univ) (fun p hp ↦ ht _ (interior_subset hp).1 _)
      (fun p hp ↦ hx _ hp.1 _) (fun p hp ↦ hxx _ hp.1 _)
      (huc.mono (prod_mono_left Ioo_subset_Icc_self)) hct hcx hcxx).mono
        fun p hp ↦ ⟨hp.1, mem_univ _⟩
  refine eqOn_feynmanKacValue hc (A := A) (m := m) h1
    (huc.comp hP.continuousOn fun p hp ↦ ⟨hp.1, mem_univ _⟩) (fun t h0 ht x ↦ ?_) (fun p hp ↦ ?_)
    (show ((t, fun _ ↦ x) : ℝ × (Unit → ℝ)) ∈ _ from ⟨h, mem_univ _⟩)
  · rw [itoDriftND_unit]
    exact hpde t h0 ht (x ())
  · have h3 : ‖p.2‖ = |p.2 ()| := pi_norm_const (ι := Unit) (p.2 ())
    exact h3 ▸ hA p.1 hp.1 (p.2 ())

end MathFinLib
