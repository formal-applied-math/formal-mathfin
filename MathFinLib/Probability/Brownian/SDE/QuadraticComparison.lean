/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Brownian.SDE.QuadraticEstimates

/-!
# Backward equations with quadratic growth: comparison and uniqueness

A **quadratic driver** `f(t, ω, y, z)` is predictable at fixed `(y, z)`, bounded at the origin, and
satisfies `|f(t, y, z) - f(t, y', z')| ≤ K (|y - y'| + (1 + |z| + |z'|) |z - z'|)`. So it is
Lipschitz in `y`, and it may grow like `|z|²`. The driver of utility maximisation under trading
constraints is of this kind.

For a solution `(Y, Z)` of `Y_t = ξ + ∫_t^T f(s, Y_s, Z_s) ds - ∫_t^T Z_s dB_s` with a *bounded* `Y`
this module proves

* an explicit bound of `Y` by the bound of `ξ`, which does not depend on the bound known beforehand;
* that `∫ Z dB` has bounded mean oscillation: `E[∫_t^T |Z|² ds | ℱ_t]` is bounded by a constant;
* the comparison theorem, and with it uniqueness: a larger terminal value and a larger driver give a
  larger solution, and the solution changes by at most a constant times the change of the data.

The comparison theorem asks the quadratic condition of one of the two drivers only, and of the other
nothing but the inequality along one solution. No filtration is singled out, and the filtration need
not contain the null sets.

## Main definitions

* `FilteredIto.IsQuadraticDriver ℱ T K f`: a driver of quadratic growth in `z`.

## Main results

* `FilteredIto.IsScalarBSDESolution.abs_le_of_quadratic`: the bound
  `|Y| ≤ e^{(2K + K²/2) T} (sup |ξ| + 1 + K T)`.
* `FilteredIto.IsScalarBSDESolution.condIntegralLE_sq_of_quadratic`: bounded mean oscillation.
* `FilteredIto.IsScalarBSDESolution.ae_le_of_quadratic`,
  `FilteredIto.IsScalarBSDESolution.ae_le_of_quadratic'`: the comparison theorem, with the quadratic
  condition on the one or the other driver.
* `FilteredIto.IsScalarBSDESolution.abs_sub_le_of_quadratic`: stability.
* `FilteredIto.IsScalarBSDESolution.unique_of_quadratic`: uniqueness.

## References

* [M. Kobylanski, *Backward stochastic differential equations and partial differential equations
  with quadratic growth*][Kobylanski2000]
* [Y. Hu, P. Imkeller and M. Müller, *Utility maximization in incomplete
  markets*][HuImkellerMuller2005]
* [R. Tevzadze, *Solvability of backward stochastic differential equations with quadratic
  growth*][Tevzadze2008]

## Tags

backward stochastic differential equation, quadratic growth, comparison theorem, uniqueness,
stability, BMO martingale, MSC 60H10, MSC 60H30
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open MathFinLib.ItoLocalMartingale (nullsAlg nullAugmentation)
open MathFinLib.AdaptedDrift (driftPath)
open MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.LocalIto
open MathFinLib.FilteredIto.CommonPredictable (timeMeasureT trimMeasureT)
open scoped NNReal ENNReal

namespace MathFinLib

/-! ### Quadratic drivers -/

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {hB : IsBrownianFamily B ℱ μ}

namespace FilteredIto

/-- **A quadratic driver** with constant `K` up to the time `T`: predictable at fixed `(y, z)`,
Lipschitz in `y`, locally Lipschitz in `z` with a constant that grows linearly in `z`, and bounded
at the origin. Together the conditions give `|f(t, y, z)| ≤ K (1 + |y| + (1 + |z|) |z|)`. -/
structure IsQuadraticDriver (ℱ : Filtration ℝ≥0 mΩ) (T K : ℝ≥0)
    (f : ℝ≥0 → Ω → ℝ → (J → ℝ) → ℝ) : Prop where
  /-- At fixed `(y, z)` the driver is a predictable process. -/
  predictable : ∀ y z, IsStronglyPredictable ℱ fun t ω ↦ f t ω y z
  /-- The driver is Lipschitz in `y` and locally Lipschitz in `z`, with a constant that grows
  linearly in `z`. -/
  abs_sub_le : ∀ t ≤ T, ∀ ω y y' z z',
    |f t ω y z - f t ω y' z'| ≤ K * (|y - y'| + (1 + ‖z‖ + ‖z'‖) * ‖z - z'‖)
  /-- The driver is bounded at the origin. -/
  abs_zero_le : ∀ t ≤ T, ∀ ω, |f t ω 0 0| ≤ K

namespace IsQuadraticDriver

variable {K : ℝ≥0} {f : ℝ≥0 → Ω → ℝ → (J → ℝ) → ℝ}

omit [IsProbabilityMeasure μ] in
/-- A quadratic driver grows at most linearly in `y` and quadratically in `z`. -/
theorem abs_le (hf : IsQuadraticDriver ℱ T K f) {t : ℝ≥0} (ht : t ≤ T) (ω : Ω) (y : ℝ)
    (z : J → ℝ) : |f t ω y z| ≤ K * (1 + |y| + (1 + ‖z‖) * ‖z‖) := by
  have h1 := hf.abs_sub_le t ht ω y 0 z 0
  have h2 := hf.abs_zero_le t ht ω
  have h3 := abs_sub_abs_le_abs_sub (f t ω y z) (f t ω 0 0)
  simp only [sub_zero, norm_zero, add_zero] at h1
  linarith

omit [IsProbabilityMeasure μ] in
/-- The growth of a quadratic driver for bounded `y`. -/
theorem abs_le_of_abs_le (hf : IsQuadraticDriver ℱ T K f) {t : ℝ≥0} (ht : t ≤ T) (ω : Ω) {y R : ℝ}
    (hy : |y| ≤ R) (z : J → ℝ) : |f t ω y z| ≤ K * (2 + R) * (1 + ∑ j, z j ^ 2) := by
  have hs : 0 ≤ ∑ j, z j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have h1 : ‖z‖ ^ 2 ≤ ∑ j, z j ^ 2 := pi_norm_sq_le_sum z
  refine (hf.abs_le ht ω y z).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ K.coe_nonneg
  have hR : 0 ≤ R := (abs_nonneg y).trans hy
  nlinarith [sq_nonneg (‖z‖ - 1), mul_nonneg hR hs]

omit [IsProbabilityMeasure μ] in
/-- The increment of a quadratic driver, with the growth measured at the second point. -/
theorem abs_sub_le_of_right (hf : IsQuadraticDriver ℱ T K f) {t : ℝ≥0} (ht : t ≤ T) (ω : Ω)
    (y y' : ℝ) (z z' : J → ℝ) : |f t ω y z - f t ω y' z'| ≤ 2 * K * (|y - y'|
      + (1 + √(∑ j, z' j ^ 2) + √(∑ j, (z j - z' j) ^ 2)) * √(∑ j, (z j - z' j) ^ 2)) := by
  have h1 : ‖z‖ ≤ ‖z'‖ + ‖z - z'‖ := by
    simpa using norm_add_le z' (z - z')
  have h2 := Real.le_sqrt_of_sq_le (pi_norm_sq_le_sum z')
  have h3 : ‖z - z'‖ ≤ √(∑ j, (z j - z' j) ^ 2) :=
    Real.le_sqrt_of_sq_le (pi_norm_sq_le_sum (z - z'))
  refine (hf.abs_sub_le t ht ω y y' z z').trans ?_
  rw [mul_comm 2 (K : ℝ), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ K.coe_nonneg
  have h4 := norm_nonneg (z - z')
  have h5 := norm_nonneg z'
  calc |y - y'| + (1 + ‖z‖ + ‖z'‖) * ‖z - z'‖
    _ ≤ |y - y'| + 2 * ((1 + √(∑ j, z' j ^ 2) + √(∑ j, (z j - z' j) ^ 2))
        * √(∑ j, (z j - z' j) ^ 2)) := by
      rw [← mul_assoc]
      gcongr
      linarith
    _ ≤ _ := by linarith [abs_nonneg (y - y')]

omit [IsProbabilityMeasure μ] in
/-- The increment of a quadratic driver, with the growth measured at the first point. -/
theorem abs_sub_le_of_left (hf : IsQuadraticDriver ℱ T K f) {t : ℝ≥0} (ht : t ≤ T) (ω : Ω)
    (y y' : ℝ) (z z' : J → ℝ) : |f t ω y z - f t ω y' z'| ≤ 2 * K * (|y - y'|
      + (1 + √(∑ j, z j ^ 2) + √(∑ j, (z j - z' j) ^ 2)) * √(∑ j, (z j - z' j) ^ 2)) := by
  rw [abs_sub_comm (f t ω y z), abs_sub_comm y]
  simpa only [← neg_sub (z' _) (z _), neg_sq] using hf.abs_sub_le_of_right ht ω y' y z' z

end IsQuadraticDriver

/-! ### Solutions -/

section Solutions

variable {f f' : ℝ≥0 → Ω → ℝ → (J → ℝ) → ℝ} {ξ ξ' : Ω → ℝ} {Y Y' : ℝ≥0 → Ω → ℝ}
  {Z Z' : ℝ≥0 → Ω → J → ℝ} {K : ℝ≥0} {R R' : ℝ}

/-- A solution with a bounded `Y` is a bounded Itô process. -/
theorem IsScalarBSDESolution.isBoundedItoProcess (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsScalarBSDESolution hB T f ξ Y Z) (hR : ∀ᵐ ω ∂μ, ∀ t ≤ T, |Y t ω| ≤ R) :
    IsBoundedItoProcess hB T Y (fun t ω ↦ f t ω (Y t ω) (Z t ω)) Z R where
  ito := (IsBSDESolution.hasItoDifferential h hBc ()).congr (ae_of_all _ fun _ _ _ ↦ rfl)
    (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl)
    fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl
  meas := (measurable_pi_apply ()).comp (IsBSDESolution.measurable_uncurry_integrand h)
  sq := (isScalarBSDESolution_iff.1 h).2.2.2.1
  bdd := hR

/-- A solution ends in the terminal value. -/
theorem IsScalarBSDESolution.terminal (h : IsScalarBSDESolution hB T f ξ Y Z) :
    ∀ᵐ ω ∂μ, Y T ω = ξ ω :=
  (IsBSDESolution.terminal_ae h).mono fun _ h1 ↦ congrFun h1 ()

/-- One-sided stability with the growth measured along a third solution. -/
private lemma IsScalarBSDESolution.sub_le_aux (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    {g : ℝ≥0 → Ω → ℝ → (J → ℝ) → ℝ} {χ : Ω → ℝ} {V : ℝ≥0 → Ω → ℝ} {W : ℝ≥0 → Ω → J → ℝ}
    (hg : IsQuadraticDriver ℱ T K g) (hV : IsScalarBSDESolution hB T g χ V W)
    {S : ℝ} (hVS : ∀ᵐ ω ∂μ, ∀ t ≤ T, |V t ω| ≤ S) (h : IsScalarBSDESolution hB T f ξ Y Z)
    (h' : IsScalarBSDESolution hB T f' ξ' Y' Z') (hR : ∀ᵐ ω ∂μ, ∀ t ≤ T, |Y t ω| ≤ R)
    (hR' : ∀ᵐ ω ∂μ, ∀ t ≤ T, |Y' t ω| ≤ R') {η δ : ℝ} (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hξ : ∀ᵐ ω ∂μ, ξ ω ≤ ξ' ω + η)
    (hG : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, f s ω (Y s ω) (Z s ω) - f' s ω (Y' s ω) (Z' s ω)
      ≤ 2 * K * (|Y s ω - Y' s ω| + (1 + √(∑ j, W s ω j ^ 2) + √(∑ j, (Z s ω j - Z' s ω j) ^ 2))
        * √(∑ j, (Z s ω j - Z' s ω j) ^ 2)) + δ) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T,
      Y t ω ≤ Y' t ω + quadraticConst (K * (2 + S)) S (R + R') T * (η + δ * T) := by
  have hnn {W : ℝ≥0 → Ω → ℝ} {c : ℝ} (h1 : ∀ᵐ ω ∂μ, ∀ t ≤ T, |W t ω| ≤ c) : 0 ≤ c := by
    obtain ⟨ω, h2⟩ := h1.exists
    exact (abs_nonneg _).trans (h2 0 zero_le)
  have hS0 := hnn hVS
  have hk : 0 ≤ K * (2 + S) := by positivity
  have hK : 2 * (K : ℝ) ≤ K * (2 + S) := by nlinarith [mul_nonneg K.coe_nonneg hS0]
  have h0 := IsScalarBSDESolution.isBoundedItoProcess hBc
    (IsBSDESolution.nullAugmentation hV hBc) hVS
  have h1 := IsScalarBSDESolution.isBoundedItoProcess hBc (IsBSDESolution.nullAugmentation h hBc) hR
  have h2 := IsScalarBSDESolution.isBoundedItoProcess hBc
    (IsBSDESolution.nullAugmentation h' hBc) hR'
  have h3 := h0.le_of_quadratic (K := K * (2 + S)) (m := δ * T) (m' := 0) (η := η)
    (φ := fun _ _ ↦ δ) (φ' := fun _ _ ↦ 0) le_sup_right hBc hk hS0 (by positivity) le_rfl hη
    (h1.sub hBc h2) (fun _ _ ↦ hδ) (fun _ _ ↦ le_rfl) measurable_const ?_ ?_
    (.of_le_const hδ (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ le_rfl)) .zero (by simp) ?_
  · filter_upwards [h3] with ω h4 t ht
    linarith [h4 t ht]
  · filter_upwards [hVS] with ω h4
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [add_zero]
    exact (le_abs_self _).trans (hg.abs_le_of_abs_le hs.2 ω (h4 s hs.2) _)
  · filter_upwards [hG] with ω h4
    filter_upwards [h4] with s h5 h6
    rw [abs_of_pos h6] at h5
    refine h5.trans (add_le_add_left (mul_le_mul_of_nonneg_right hK ?_) _)
    positivity
  · filter_upwards [h.terminal, h'.terminal, hξ] with ω h4 h5 h6
    rw [h4, h5]
    linarith

/-- **One-sided stability.** Let `f` be a quadratic driver, let `(Y, Z)` and `(Y', Z')` be solutions
for `(f, ξ)` and `(f', ξ')` with `|Y| ≤ R` and `|Y'| ≤ R'`, and let `ξ ≤ ξ' + η` and `f ≤ f' + δ`
along `(Y', Z')`. Then `Y ≤ Y' + C (η + δ T)` on `[0, T]`, almost surely, where `C` depends only on
`K`, `R`, `R'` and `T`. -/
theorem IsScalarBSDESolution.ae_le_add_of_quadratic (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hf : IsQuadraticDriver ℱ T K f) (h : IsScalarBSDESolution hB T f ξ Y Z)
    (h' : IsScalarBSDESolution hB T f' ξ' Y' Z') (hR : ∀ᵐ ω ∂μ, ∀ t ≤ T, |Y t ω| ≤ R)
    (hR' : ∀ᵐ ω ∂μ, ∀ t ≤ T, |Y' t ω| ≤ R') {η δ : ℝ} (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hξ : ∀ᵐ ω ∂μ, ξ ω ≤ ξ' ω + η)
    (hff' : ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasureT T,
      f t ω (Y' t ω) (Z' t ω) ≤ f' t ω (Y' t ω) (Z' t ω) + δ) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T,
      Y t ω ≤ Y' t ω + quadraticConst (K * (2 + R)) R (R + R') T * (η + δ * T) := by
  refine IsScalarBSDESolution.sub_le_aux hBc hf h hR h h' hR hR' hη hδ hξ ?_
  filter_upwards [hff'] with ω h1
  filter_upwards [ae_restrict_mem measurableSet_Ioc, h1] with s hs h2
  linarith [(le_abs_self _).trans
    (hf.abs_sub_le_of_left hs.2 ω (Y s ω) (Y' s ω) (Z s ω) (Z' s ω))]

/-- One-sided stability with the quadratic condition on the larger driver, and `f ≤ f' + δ` along
the smaller solution. -/
theorem IsScalarBSDESolution.ae_le_add_of_quadratic' (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hf' : IsQuadraticDriver ℱ T K f') (h : IsScalarBSDESolution hB T f ξ Y Z)
    (h' : IsScalarBSDESolution hB T f' ξ' Y' Z') (hR : ∀ᵐ ω ∂μ, ∀ t ≤ T, |Y t ω| ≤ R)
    (hR' : ∀ᵐ ω ∂μ, ∀ t ≤ T, |Y' t ω| ≤ R') {η δ : ℝ} (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hξ : ∀ᵐ ω ∂μ, ξ ω ≤ ξ' ω + η)
    (hff' : ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasureT T,
      f t ω (Y t ω) (Z t ω) ≤ f' t ω (Y t ω) (Z t ω) + δ) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T,
      Y t ω ≤ Y' t ω + quadraticConst (K * (2 + R')) R' (R + R') T * (η + δ * T) := by
  refine IsScalarBSDESolution.sub_le_aux hBc hf' h' hR' h h' hR hR' hη hδ hξ ?_
  filter_upwards [hff'] with ω h1
  filter_upwards [ae_restrict_mem measurableSet_Ioc, h1] with s hs h2
  linarith [(le_abs_self _).trans
    (hf'.abs_sub_le_of_right hs.2 ω (Y s ω) (Y' s ω) (Z s ω) (Z' s ω))]

/-- **The comparison theorem for quadratic drivers** (Kobylanski). Let `f` be a quadratic driver,
and let `(Y, Z)` and `(Y', Z')` be solutions for `(f, ξ)` and `(f', ξ')` with bounded `Y` and `Y'`.
If `ξ ≤ ξ'` almost surely and `f ≤ f'` along `(Y', Z')`, then `Y ≤ Y'` at all times, almost surely.
Of `f'` nothing else is asked. -/
theorem IsScalarBSDESolution.ae_le_of_quadratic (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hf : IsQuadraticDriver ℱ T K f) (h : IsScalarBSDESolution hB T f ξ Y Z)
    (h' : IsScalarBSDESolution hB T f' ξ' Y' Z')
    (hR : ∀ᵐ ω ∂μ, ∀ t ≤ T, |Y t ω| ≤ R) (hR' : ∀ᵐ ω ∂μ, ∀ t ≤ T, |Y' t ω| ≤ R')
    (hξ : ∀ᵐ ω ∂μ, ξ ω ≤ ξ' ω)
    (hff' : ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasureT T,
      f t ω (Y' t ω) (Z' t ω) ≤ f' t ω (Y' t ω) (Z' t ω)) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, Y t ω ≤ Y' t ω := by
  simpa using h.ae_le_add_of_quadratic hBc hf h' hR hR' le_rfl le_rfl (by simpa using hξ)
    (by simpa using hff')

/-- The comparison theorem with the quadratic condition on the larger driver, and `f ≤ f'` along the
smaller solution. -/
theorem IsScalarBSDESolution.ae_le_of_quadratic' (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hf' : IsQuadraticDriver ℱ T K f') (h : IsScalarBSDESolution hB T f ξ Y Z)
    (h' : IsScalarBSDESolution hB T f' ξ' Y' Z')
    (hR : ∀ᵐ ω ∂μ, ∀ t ≤ T, |Y t ω| ≤ R) (hR' : ∀ᵐ ω ∂μ, ∀ t ≤ T, |Y' t ω| ≤ R')
    (hξ : ∀ᵐ ω ∂μ, ξ ω ≤ ξ' ω)
    (hff' : ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasureT T,
      f t ω (Y t ω) (Z t ω) ≤ f' t ω (Y t ω) (Z t ω)) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, Y t ω ≤ Y' t ω := by
  simpa using h.ae_le_add_of_quadratic' hBc hf' h' hR hR' le_rfl le_rfl (by simpa using hξ)
    (by simpa using hff')

/-- **Stability.** Let `f` be a quadratic driver, let `(Y, Z)` and `(Y', Z')` be solutions for
`(f, ξ)` and `(f', ξ')` with `|Y| ≤ R` and `|Y'| ≤ R'`, and let `|ξ - ξ'| ≤ η` and `|f - f'| ≤ δ`
along `(Y', Z')`. Then `|Y - Y'| ≤ C (η + δ T)` on `[0, T]`, almost surely, where `C` depends only
on `K`, `R`, `R'` and `T`. -/
theorem IsScalarBSDESolution.abs_sub_le_of_quadratic (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hf : IsQuadraticDriver ℱ T K f) (h : IsScalarBSDESolution hB T f ξ Y Z)
    (h' : IsScalarBSDESolution hB T f' ξ' Y' Z') (hR : ∀ᵐ ω ∂μ, ∀ t ≤ T, |Y t ω| ≤ R)
    (hR' : ∀ᵐ ω ∂μ, ∀ t ≤ T, |Y' t ω| ≤ R') {η δ : ℝ} (hδ : 0 ≤ δ)
    (hξ : ∀ᵐ ω ∂μ, |ξ ω - ξ' ω| ≤ η)
    (hff' : ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasureT T,
      |f t ω (Y' t ω) (Z' t ω) - f' t ω (Y' t ω) (Z' t ω)| ≤ δ) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T,
      |Y t ω - Y' t ω| ≤ quadraticConst (K * (2 + R)) R (R + R') T * (η + δ * T) := by
  have hη : 0 ≤ η := by
    obtain ⟨ω, h1⟩ := hξ.exists
    exact (abs_nonneg _).trans h1
  have h1 := h.ae_le_add_of_quadratic hBc hf h' hR hR' hη hδ
    (hξ.mono fun ω h1 ↦ by linarith [le_abs_self (ξ ω - ξ' ω)])
    (hff'.mono fun ω h1 ↦ h1.mono fun s h2 ↦ by linarith [(abs_le.1 h2).2])
  have h2 := h'.ae_le_add_of_quadratic' hBc hf h hR' hR hη hδ
    (hξ.mono fun ω h1 ↦ by linarith [neg_abs_le (ξ ω - ξ' ω)])
    (hff'.mono fun ω h1 ↦ h1.mono fun s h2 ↦ by linarith [(abs_le.1 h2).1])
  rw [add_comm R'] at h2
  filter_upwards [h1, h2] with ω h3 h4 t ht
  exact abs_sub_le_iff.2 ⟨by linarith [h3 t ht], by linarith [h4 t ht]⟩

/-- **Uniqueness for quadratic drivers** (Kobylanski; Tevzadze, Theorem 1). Two solutions of
one equation with bounded `Y` agree: `Y` at all times, and `Z` almost everywhere, almost surely. -/
theorem IsScalarBSDESolution.unique_of_quadratic (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hf : IsQuadraticDriver ℱ T K f) (h : IsScalarBSDESolution hB T f ξ Y Z)
    (h' : IsScalarBSDESolution hB T f ξ Y' Z') (hR : ∀ᵐ ω ∂μ, ∀ t ≤ T, |Y t ω| ≤ R)
    (hR' : ∀ᵐ ω ∂μ, ∀ t ≤ T, |Y' t ω| ≤ R') :
    (∀ᵐ ω ∂μ, ∀ t ≤ T, Y t ω = Y' t ω) ∧ ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasureT T, Z t ω = Z' t ω := by
  have hY : ∀ᵐ ω ∂μ, ∀ t ≤ T, Y t ω = Y' t ω := by
    filter_upwards [h.ae_le_of_quadratic hBc hf h' hR hR' (ae_of_all _ fun _ ↦ le_rfl)
        (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ le_rfl),
      h'.ae_le_of_quadratic hBc hf h hR' hR (ae_of_all _ fun _ ↦ le_rfl)
        (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ le_rfl)] with ω h1 h2 t ht
    exact le_antisymm (h1 t ht) (h2 t ht)
  refine ⟨hY, ?_⟩
  have h1 := (h.isBoundedItoProcess hBc hR).ito.unique hBc
    ((h'.isBoundedItoProcess hBc hR').ito.congr (hY.mono fun ω h1 t ht ↦ (h1 t ht).symm)
      (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl) fun _ ↦ ae_of_all _ fun _ ↦
        ae_of_all _ fun _ ↦ rfl)
  filter_upwards [ae_all_iff.2 h1.2] with ω h2
  filter_upwards [ae_all_iff.2 h2] with s h3 using funext h3

/-- **The sup bound.** If `f` is a quadratic driver, `|ξ| ≤ M`, and `Y` is bounded, then
`|Y| ≤ e^{(2K + K²/2) T} (M + 1 + K T)` on `[0, T]`, almost surely. The bound `R` known beforehand
does not enter. -/
theorem IsScalarBSDESolution.abs_le_of_quadratic (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hf : IsQuadraticDriver ℱ T K f) {ξ : Ω → ℝ} {Y : ℝ≥0 → Ω → ℝ} {Z : ℝ≥0 → Ω → J → ℝ} {M : ℝ}
    (h : IsScalarBSDESolution hB T f ξ Y Z) (hY : ∀ᵐ ω ∂μ, ∀ t ≤ T, |Y t ω| ≤ R)
    (hξM : ∀ᵐ ω ∂μ, |ξ ω| ≤ M) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, |Y t ω| ≤ Real.exp ((2 * K + K ^ 2 / 2) * T) * (M + (1 + K * T)) := by
  have hM : 0 ≤ M := by
    obtain ⟨ω, h1⟩ := hξM.exists
    exact (abs_nonneg _).trans h1
  have h1 : IsBoundedItoProcess hB.nullAugmentation T Y (fun t ω ↦ f t ω (Y t ω) (Z t ω)) Z R :=
    IsScalarBSDESolution.isBoundedItoProcess hBc (IsBSDESolution.nullAugmentation h hBc) hY
  have h2 {s : ℝ≥0} (hs : s ≤ T) (ω : Ω) : |f s ω (Y s ω) (Z s ω)|
      ≤ K * (1 + |Y s ω| + (1 + √(∑ j, Z s ω j ^ 2)) * √(∑ j, Z s ω j ^ 2)) := by
    have h3 := Real.le_sqrt_of_sq_le (pi_norm_sq_le_sum (Z s ω))
    refine (hf.abs_le hs ω _ _).trans ?_
    gcongr
  have h3 := h1.le_of_drift_le (K := K) (M := M) le_sup_right hBc K.coe_nonneg hM
    (ae_of_all _ fun ω ↦ (ae_restrict_mem measurableSet_Ioc).mono fun s hs h4 ↦
      (le_abs_self _).trans (by simpa only [abs_of_pos h4] using h2 hs.2 ω))
    (by filter_upwards [h.terminal, hξM] with ω h4 h5
        rw [h4]
        exact (le_abs_self _).trans h5)
  have h4 := (h1.neg hBc).le_of_drift_le (K := K) (M := M) le_sup_right hBc K.coe_nonneg hM
    (ae_of_all _ fun ω ↦ (ae_restrict_mem measurableSet_Ioc).mono fun s hs h4 ↦
      (neg_le_abs _).trans (by
        have h5 := h2 hs.2 ω
        rw [← abs_neg (Y s ω), abs_of_pos h4] at h5
        simpa only [Pi.neg_apply, neg_sq] using h5))
    (by filter_upwards [h.terminal, hξM] with ω h4 h5
        rw [h4]
        exact (neg_le_abs _).trans h5)
  filter_upwards [h3, h4] with ω h5 h6 t ht
  exact abs_le.2 ⟨by linarith [h6 t ht], h5 t ht⟩

/-- **`∫ Z dB` has bounded mean oscillation.** If `f` is a quadratic driver and `|Y| ≤ R`, then
`E[∫_t^T |Z|² ds | ℱ_t] ≤ e^{(2k + 2) 2R} (1 + (2k + 2) k T)` for `t ≤ T`, with `k = K (2 + R)`. -/
theorem IsScalarBSDESolution.condIntegralLE_sq_of_quadratic
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hf : IsQuadraticDriver ℱ T K f)
    (h : IsScalarBSDESolution hB T f ξ Y Z) (hR : ∀ᵐ ω ∂μ, ∀ t ≤ T, |Y t ω| ≤ R) :
    CondIntegralLE ℱ μ T (fun s ω ↦ ∑ j, Z s ω j ^ 2)
      (Real.exp ((2 * (K * (2 + R)) + 2) * (2 * R))
        * (1 + (2 * (K * (2 + R)) + 2) * (K * (2 + R) * T))) := by
  have hR0 : 0 ≤ R := by
    obtain ⟨ω, h1⟩ := hR.exists
    exact (abs_nonneg _).trans (h1 0 zero_le)
  have h1 := (IsScalarBSDESolution.isBoundedItoProcess hBc
    (IsBSDESolution.nullAugmentation h hBc) hR).condIntegralLE_sq
    (K := K * (2 + R)) (m := 0) (φ := fun _ _ ↦ 0) le_sup_right hBc (by positivity) le_rfl
    (fun _ _ ↦ le_rfl) ?_ .zero
  · rw [zero_add] at h1
    exact fun t ht F hF ↦ h1 t ht F ((le_sup_left : ℱ t ≤ nullAugmentation ℱ μ t) _ hF)
  · filter_upwards [hR] with ω h2
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [add_zero]
    exact (le_abs_self _).trans (hf.abs_le_of_abs_le hs.2 ω (h2 s hs.2) _)

end Solutions

end FilteredIto

end MathFinLib
