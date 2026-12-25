/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.AffineMinorant
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.Extrema
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Alexandrov's theorem

A convex function on an open convex set of a finite-dimensional space has a second-order Taylor
expansion at almost every point: `f (x + h) = f x + ⟪p, h⟫ + ⟪A h, h⟫ / 2 + o(‖h‖ ^ 2)` with a
positive semidefinite symmetric operator `A`. At the same points every choice of subgradients is
differentiable, with the derivative `A`. The function need not be twice differentiable near any
point, and the first derivative need not exist everywhere.

The proof uses no smoothing. For a finite convex function `f` on the whole space let `prox y` be the
point where `f z + ‖y - z‖ ^ 2 / 2` is least (`proximalMap`). Then `prox y = z` exactly when `y - z`
is a subgradient of `f` at `z`, so `prox` is onto, and it is 1-Lipschitz since subgradients are
monotone.

* By Rademacher's theorem `prox` is differentiable almost everywhere. A Lipschitz map sends null
  sets to null sets, and by Sard's lemma the image of the points where the derivative is singular is
  null too. So almost every `z` is `prox y` with an invertible derivative `L` of `prox` at `y`.
* At such a point the inverse relation `z ↦ z + (subgradients at z)` is differentiable with the
  derivative `L⁻¹`, whichever subgradients are chosen (`tendsto_of_tendsto_proximalMap`). So the
  subgradients have the derivative `A = L⁻¹ - 1` at `z`.
* The least value of `f z + ‖y - z‖ ^ 2 / 2`, the Moreau envelope, has the gradient `y - prox y`
  everywhere. Its second-order expansion at `y` gives the one of `f` at `z`, and the symmetry of
  `A`.

Near a point of an open convex set a convex function agrees with a finite convex function on the
whole space, the supremum of its supporting planes at the points of a small ball. The subgradients
agree too, since a plane that supports a finite convex function near a point supports it everywhere.

## Main definitions

* `IsSubgradientAt`: `p` is a subgradient of `f` at `x`.
* `HasSecondOrderExpansionAt`: `f` has a second-order Taylor expansion at `x`.
* `proximalMap`, `moreauEnvelope`: the minimiser and the infimum of `z ↦ f z + ‖y - z‖ ^ 2 / 2`.

## Main results

* `ConvexOn.ae_exists_hasFDerivAt_subgradient`: Alexandrov's theorem. A convex function on an open
  convex set has at almost every point of the set the expansion, and every choice of subgradients is
  differentiable there with the operator of the expansion as its derivative.
* `ConvexOn.ae_exists_hasSecondOrderExpansionAt`: the expansion alone.
* `ae_exists_hasSecondOrderExpansionAt_of_convexOn_add`: the same expansion for a semiconvex
  function, one for which `f + c / 2 * ‖·‖ ^ 2` is convex.
* `HasSecondOrderExpansionAt.eq_and_inner_le`: at a local maximum of `f - g` the slopes of two
  expansions agree and the quadratic forms are ordered.
* `HasSecondOrderExpansionAt.unique`: the slope and the symmetric operator of an expansion are
  unique, so one may speak of the second derivative of a convex function at almost every point.
* `HasSecondOrderExpansionAt.gradient_eq_and_fderiv_gradient_eq`: an expansion of a `C²` function
  consists of its gradient and its Hessian.
* `ConvexOn.hasGradientAt_iff_forall_isSubgradientAt_iff`: a finite convex function has the gradient
  `p` at a point if and only if `p` is its only subgradient there.
* `hasSecondOrderExpansionAt_of_hasGradientAt`: a function with a gradient near `x`, which is
  differentiable at `x`, has the expansion.

## References

* [M. G. Crandall, H. Ishii and P.-L. Lions, *User's guide to viscosity solutions of second order
  partial differential equations*][CrandallIshiiLions1992], appendix
* [R. T. Rockafellar, *Convex Analysis*][Rockafellar1970]

## Tags

convex function, subgradient, Alexandrov's theorem, second-order Taylor expansion, proximal map,
Moreau envelope, semiconvex function, MSC 26B25, MSC 49J52
-/

@[expose] public section

namespace MathFinLib

open Filter Set MeasureTheory Asymptotics Metric
open scoped Topology RealInnerProductSpace Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `p` is a **subgradient** of `f : E → ℝ` at `x`: the graph of `f` lies above the plane through
`(x, f x)` with the slope `p`. -/
def IsSubgradientAt (f : E → ℝ) (p x : E) : Prop := ∀ y, f x + ⟪p, y - x⟫ ≤ f y

/-- `f` has at `x` the **second-order expansion**
`f (x + h) = f x + ⟪p, h⟫ + ⟪A h, h⟫ / 2 + o(‖h‖ ^ 2)`. Neither a derivative of `f` near `x` nor the
symmetry of `A` is part of the definition. -/
def HasSecondOrderExpansionAt (f : E → ℝ) (p : E) (A : E →L[ℝ] E) (x : E) : Prop :=
  (fun h ↦ f (x + h) - f x - ⟪p, h⟫ - ⟪A h, h⟫ / 2) =o[𝓝 0] fun h ↦ ‖h‖ ^ 2

variable {f g : E → ℝ} {p q x y : E} {A B : E →L[ℝ] E}

/-! ### Second-order expansions -/

/-- The expansion with `ε` in place of the little-o. -/
theorem hasSecondOrderExpansionAt_iff : HasSecondOrderExpansionAt f p A x ↔
    ∀ ε > 0, ∀ᶠ y in 𝓝 x,
      |f y - f x - ⟪p, y - x⟫ - ⟪A (y - x), y - x⟫ / 2| ≤ ε * ‖y - x‖ ^ 2 := by
  have hx : 𝓝 x = map (x + ·) (𝓝 0) := by simp
  rw [HasSecondOrderExpansionAt, isLittleO_iff]
  refine forall₂_congr fun ε hε ↦ ?_
  rw [hx, eventually_map]
  simp only [add_sub_cancel_left, Real.norm_eq_abs, norm_pow, abs_norm]

/-- Expansions add. -/
theorem HasSecondOrderExpansionAt.add (hf : HasSecondOrderExpansionAt f p A x)
    (hg : HasSecondOrderExpansionAt g q B x) :
    HasSecondOrderExpansionAt (fun y ↦ f y + g y) (p + q) (A + B) x := by
  refine (IsLittleO.add hf hg).congr_left fun h ↦ ?_
  simp only [inner_add_left, add_apply]
  ring

/-- The expansion of `-f`. -/
theorem HasSecondOrderExpansionAt.neg (hf : HasSecondOrderExpansionAt f p A x) :
    HasSecondOrderExpansionAt (fun y ↦ -f y) (-p) (-A) x := by
  refine (IsLittleO.neg_left hf).congr_left fun h ↦ ?_
  simp only [inner_neg_left, neg_apply]
  ring

/-- The expansion of a difference. -/
theorem HasSecondOrderExpansionAt.sub (hf : HasSecondOrderExpansionAt f p A x)
    (hg : HasSecondOrderExpansionAt g q B x) :
    HasSecondOrderExpansionAt (fun y ↦ f y - g y) (p - q) (A - B) x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- The expansion at `x` depends only on the function near `x`. -/
theorem HasSecondOrderExpansionAt.congr_of_eventuallyEq (hf : HasSecondOrderExpansionAt f p A x)
    (h : g =ᶠ[𝓝 x] f) : HasSecondOrderExpansionAt g p A x := by
  rw [hasSecondOrderExpansionAt_iff] at hf ⊢
  intro ε hε
  filter_upwards [hf ε hε, h] with y hy hfg
  rwa [hfg, h.self_of_nhds]

/-- The expansion at `x` of a quadratic polynomial written around the point `z`. -/
theorem hasSecondOrderExpansionAt_quadratic (hA : A.IsSymmetric) (c : ℝ) {z : E}
    (hq : p + A (x - z) = q) :
    HasSecondOrderExpansionAt (fun y ↦ c + ⟪p, y - z⟫ + ⟪A (y - z), y - z⟫ / 2) q A x := by
  refine (isLittleO_zero _ _).congr_left fun h ↦ ?_
  have h1 := hA h (x - z)
  simp only [ContinuousLinearMap.coe_coe] at h1
  simp only [← hq]
  rw [show x + h - z = (x - z) + h by abel, map_add]
  simp only [inner_add_left, inner_add_right, h1, real_inner_comm h (A (x - z))]
  ring

/-- A function with a second-order expansion at `x` is differentiable at `x`. -/
theorem HasSecondOrderExpansionAt.hasGradientAt [CompleteSpace E]
    (hf : HasSecondOrderExpansionAt f p A x) : HasGradientAt f p x := by
  rw [hasGradientAt_iff_isLittleO]
  have hx : 𝓝 x = map (x + ·) (𝓝 0) := by simp
  rw [hx, isLittleO_map]
  have h1 : (fun h : E ↦ ‖h‖ ^ 2) =o[𝓝 0] fun h ↦ h := isLittleO_norm_pow_id one_lt_two
  have h2 : (fun h : E ↦ ⟪A h, h⟫ / 2) =O[𝓝 0] fun h ↦ ‖h‖ ^ 2 := by
    refine IsBigO.of_bound (‖A‖ / 2) (Eventually.of_forall fun h ↦ ?_)
    rw [norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ ‖h‖ ^ 2), Real.norm_two]
    have := (norm_inner_le_norm (𝕜 := ℝ) (A h) h).trans
      (mul_le_mul_of_nonneg_right (A.le_opNorm h) (norm_nonneg _))
    linarith
  refine ((IsLittleO.trans hf h1).add (h2.trans_isLittleO h1)).congr (fun h ↦ ?_) fun h ↦ ?_
  · simp
  · simp

/-- If `f` has the gradient `G` near `x` and `G` is differentiable at `x`, then its derivative there
is symmetric. -/
theorem isSymmetric_of_hasGradientAt [CompleteSpace E] {G : E → E}
    (hf : ∀ᶠ y in 𝓝 x, HasGradientAt f (G y) y) (hG : HasFDerivAt G A x) : A.IsSymmetric := by
  intro v w
  have h1 : HasFDerivAt (fun y ↦ InnerProductSpace.toDual ℝ E (G y))
      ((InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap ∘L A) x :=
    ((InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.hasFDerivAt).comp x hG
  have h2 := second_derivative_symmetric_of_eventually (𝕜 := ℝ)
    (f' := fun y ↦ InnerProductSpace.toDual ℝ E (G y)) hf h1 v w
  simpa [real_inner_comm] using h2

/-- **Second-order Taylor expansion.** If `f` has the gradient `G` near `x` and `G` has the
derivative `A` at `x`, then `f` has at `x` the second-order expansion with `G x` and `A`. The
gradient need not be continuous near `x`. -/
theorem hasSecondOrderExpansionAt_of_hasGradientAt [CompleteSpace E] {G : E → E}
    (hf : ∀ᶠ y in 𝓝 x, HasGradientAt f (G y) y) (hG : HasFDerivAt G A x) :
    HasSecondOrderExpansionAt f (G x) A x := by
  have hsymm := isSymmetric_of_hasGradientAt hf hG
  refine hasSecondOrderExpansionAt_iff.2 fun ε hε ↦ ?_
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hf.and ((hasFDerivAt_iff_isLittleO.1 hG).bound hε))
  filter_upwards [ball_mem_nhds x hr] with y hy
  let R : E → ℝ := fun z ↦ f z - ⟪G x, z - x⟫ - ⟪A (z - x), z - x⟫ / 2
  have hR (z : E) (hz : z ∈ closedBall x ‖y - x‖) :
      HasFDerivWithinAt R (InnerProductSpace.toDual ℝ E (G z - G x - A (z - x)))
        (closedBall x ‖y - x‖) z := by
    have hz' : z ∈ ball x r := (mem_closedBall.1 hz).trans_lt (by simpa [dist_eq_norm] using hy)
    have h1 : HasFDerivAt (fun z : E ↦ z - x) (.id ℝ E) z := (hasFDerivAt_id z).sub_const x
    have h2 := (((hball z hz').1.hasFDerivAt.sub ((hasFDerivAt_const (G x) z).inner ℝ h1)).sub
      (((A.hasFDerivAt.comp z h1).inner ℝ h1).mul_const (2⁻¹)))
    refine (h2.congr_fderiv ?_).hasFDerivWithinAt.congr (fun w _ ↦ ?_) ?_
    · ext v
      have := hsymm v (z - x)
      simp only [ContinuousLinearMap.coe_coe] at this
      simp [fderivInnerCLM_apply, inner_sub_right, this, real_inner_comm v]
      ring
    · simp [R, div_eq_mul_inv]
    · simp [R, div_eq_mul_inv]
  have h3 := (convex_closedBall x ‖y - x‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (C := ε * ‖y - x‖) hR (fun z hz ↦ ?_) (mem_closedBall_self (norm_nonneg _))
    (by simp [dist_eq_norm] : y ∈ closedBall x ‖y - x‖)
  · rw [Real.norm_eq_abs] at h3
    convert h3 using 1
    · simp only [R, sub_self, inner_zero_right, map_zero]
      congr 1
      ring
    · ring
  · rw [LinearIsometryEquiv.norm_map]
    have hz' : z ∈ ball x r := (mem_closedBall.1 hz).trans_lt (by simpa [dist_eq_norm] using hy)
    refine (hball z hz').2.trans ?_
    gcongr
    simpa [dist_eq_norm] using hz

/-- A `C²` function has near `x` a gradient which is differentiable at `x`. -/
theorem _root_.ContDiffAt.eventually_hasGradientAt_and_hasFDerivAt [CompleteSpace E]
    (hf : ContDiffAt ℝ 2 f x) :
    (∀ᶠ y in 𝓝 x, HasGradientAt f (∇ f y) y) ∧ HasFDerivAt (∇ f) (fderiv ℝ (∇ f) x) x := by
  constructor
  · filter_upwards [hf.eventually (by simp)] with y hy
    exact (hy.differentiableAt (by simp)).hasGradientAt
  · have h1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    exact (((InnerProductSpace.toDual ℝ E).symm.differentiableAt).comp x h1).hasFDerivAt

/-- The Hessian of a `C²` function is symmetric. -/
theorem _root_.ContDiffAt.isSymmetric_fderiv_gradient [CompleteSpace E] (hf : ContDiffAt ℝ 2 f x) :
    (fderiv ℝ (∇ f) x).IsSymmetric :=
  isSymmetric_of_hasGradientAt hf.eventually_hasGradientAt_and_hasFDerivAt.1
    hf.eventually_hasGradientAt_and_hasFDerivAt.2

/-- **Taylor's theorem of second order** for a `C²` function, with its gradient and its Hessian. -/
theorem _root_.ContDiffAt.hasSecondOrderExpansionAt [CompleteSpace E] (hf : ContDiffAt ℝ 2 f x) :
    HasSecondOrderExpansionAt f (∇ f x) (fderiv ℝ (∇ f) x) x :=
  hasSecondOrderExpansionAt_of_hasGradientAt hf.eventually_hasGradientAt_and_hasFDerivAt.1
    hf.eventually_hasGradientAt_and_hasFDerivAt.2

/-- **Expansions at a local maximum of a difference.** If `f - g` has a local maximum at `x` and
both functions have second-order expansions there, then the slopes agree and `⟪A h, h⟫ ≤ ⟪B h, h⟫`.
-/
theorem HasSecondOrderExpansionAt.eq_and_inner_le [CompleteSpace E]
    (hf : HasSecondOrderExpansionAt f p A x) (hg : HasSecondOrderExpansionAt g q B x)
    (h : IsLocalMax (fun y ↦ f y - g y) x) : p = q ∧ ∀ h, ⟪A h, h⟫ ≤ ⟪B h, h⟫ := by
  have hfg := hf.sub hg
  have hpq : p - q = 0 := by
    exact (LinearIsometryEquiv.map_eq_zero_iff _).1
      (h.hasFDerivAt_eq_zero hfg.hasGradientAt.hasFDerivAt)
  refine ⟨sub_eq_zero.1 hpq, fun k ↦ ?_⟩
  have h1 (ε : ℝ) (hε : 0 < ε) : ⟪(A - B) k, k⟫ / 2 ≤ ε * ‖k‖ ^ 2 := by
    have h2 : Tendsto (fun t : ℝ ↦ x + t • k) (𝓝[>] 0) (𝓝 x) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
    obtain ⟨t, ⟨h3, h4⟩, ht⟩ := ((h2.eventually
      ((hasSecondOrderExpansionAt_iff.1 hfg ε hε).and h)).and self_mem_nhdsWithin).exists
    have ht : 0 < t := ht
    rw [hpq, inner_zero_left, add_sub_cancel_left, map_smul, inner_smul_left, inner_smul_right,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, conj_trivial] at h3
    have h5 := (abs_le.1 h3).1
    have h6 : t ^ 2 * (⟪(A - B) k, k⟫ / 2) ≤ t ^ 2 * (ε * ‖k‖ ^ 2) := by nlinarith
    exact le_of_mul_le_mul_left h6 (by positivity)
  have h2 : ⟪(A - B) k, k⟫ / 2 ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have := h1 (ε / (‖k‖ ^ 2 + 1)) (by positivity)
    refine this.trans ?_
    rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  rw [sub_apply, inner_sub_left] at h2
  linarith

/-- **The second-order expansion is unique**: two expansions of `f` at `x` with symmetric operators
have the same slope and the same operator. -/
theorem HasSecondOrderExpansionAt.unique [CompleteSpace E] (hf : HasSecondOrderExpansionAt f p A x)
    (hg : HasSecondOrderExpansionAt f q B x) (hA : A.IsSymmetric) (hB : B.IsSymmetric) :
    p = q ∧ A = B := by
  have h1 := hf.eq_and_inner_le hg (Eventually.of_forall fun y ↦ by simp)
  have h2 := hg.eq_and_inner_le hf (Eventually.of_forall fun y ↦ by simp)
  refine ⟨h1.1, sub_eq_zero.1 ?_⟩
  have h3 := ((hA.sub hB).inner_map_self_eq_zero).1 fun k ↦ by
    simp only [LinearMap.sub_apply, ContinuousLinearMap.coe_coe, inner_sub_left]
    linarith [h1.2 k, h2.2 k]
  ext k
  simpa using LinearMap.congr_fun h3 k

/-- If a function which is `C²` at `x` has an expansion there with the slope `p` and the symmetric
operator `A`, then `p` is its gradient and `A` its Hessian. -/
theorem HasSecondOrderExpansionAt.gradient_eq_and_fderiv_gradient_eq [CompleteSpace E]
    (h : HasSecondOrderExpansionAt f p A x) (hA : A.IsSymmetric) (hf : ContDiffAt ℝ 2 f x) :
    ∇ f x = p ∧ fderiv ℝ (∇ f) x = A :=
  hf.hasSecondOrderExpansionAt.unique h hf.isSymmetric_fderiv_gradient hA

/-! ### Subgradients, the proximal map and the Moreau envelope -/

/-- Where `f` has a gradient, this is the only possible subgradient. -/
theorem IsSubgradientAt.eq_of_hasGradientAt [CompleteSpace E] (hq : IsSubgradientAt f q x)
    (hp : HasGradientAt f p x) : q = p := by
  have h1 : HasGradientAt (fun y ↦ ⟪q, y - x⟫) q x :=
    hasGradientAt_iff_hasFDerivAt.2
      ((InnerProductSpace.toDual ℝ E q).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x))
  have h2 : IsLocalMin (fun y ↦ f y - ⟪q, y - x⟫) x := Eventually.of_forall fun y ↦ by
    have := hq y
    simp only [sub_self, inner_zero_right, sub_zero]
    linarith
  have h3 := h2.hasFDerivAt_eq_zero (hp.hasFDerivAt.sub h1.hasFDerivAt)
  exact ((InnerProductSpace.toDual ℝ E).injective (sub_eq_zero.1 h3)).symm

/-- **Subgradients are monotone.** -/
theorem IsSubgradientAt.inner_sub_nonneg (hp : IsSubgradientAt f p x)
    (hq : IsSubgradientAt f q y) : 0 ≤ ⟪p - q, x - y⟫ := by
  have h1 := hp y
  have h2 := hq x
  rw [← neg_sub x y, inner_neg_right] at h1
  rw [inner_sub_left]
  linarith

/-- **The Lipschitz constant bounds the slopes.** If `f` is `K`-Lipschitz on a neighbourhood of `x`
and lies near `x` above the plane through `(x, f x)` with the slope `p`, then `‖p‖ ≤ K`. -/
theorem norm_le_of_eventually_add_inner_le {K : NNReal} {t : Set E} (ht : t ∈ 𝓝 x)
    (hf : LipschitzOnWith K f t) (hp : ∀ᶠ y in 𝓝 x, f x + ⟪p, y - x⟫ ≤ f y) : ‖p‖ ≤ K := by
  by_contra! hlt
  have hp0 : 0 < ‖p‖ := K.coe_nonneg.trans_lt hlt
  have h1 : Tendsto (fun τ : ℝ ↦ x + τ • p) (𝓝[>] 0) (𝓝 x) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
  obtain ⟨τ, ⟨hτ, h2⟩, hτ0⟩ :=
    ((h1.eventually (inter_mem ht hp)).and self_mem_nhdsWithin).exists
  have hτ0 : 0 < τ := hτ0
  simp only [mem_ofPred_eq] at h2
  have h3 := (le_abs_self _).trans (hf.dist_le_mul _ hτ _ (mem_of_mem_nhds ht))
  rw [add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq] at h2
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ0.le] at h3
  have h4 : τ * ‖p‖ * ‖p‖ ≤ τ * ‖p‖ * K := by nlinarith
  exact hlt.not_ge (le_of_mul_le_mul_left h4 (by positivity))

/-- A plane that supports a finite convex function near `x` supports it everywhere. -/
theorem _root_.ConvexOn.isSubgradientAt_of_eventually (hf : ConvexOn ℝ univ f)
    (hp : ∀ᶠ y in 𝓝 x, f x + ⟪p, y - x⟫ ≤ f y) : IsSubgradientAt f p x := by
  have h1 : IsLocalMin (fun y ↦ f y + innerSL ℝ (-p) y) x := hp.mono fun y hy ↦ by
    simp only [innerSL_apply_apply, inner_neg_left]
    rw [inner_sub_right] at hy
    linarith
  intro y
  have h2 := IsMinOn.of_isLocalMin_of_convex_univ h1
    (hf.add ((innerSL ℝ (-p)).toLinearMap.convexOn convex_univ)) y
  simp only [innerSL_apply_apply, inner_neg_left] at h2
  rw [inner_sub_right]
  linarith

/-- **A finite convex function on a finite-dimensional space is differentiable at `x` exactly when
it has only one subgradient there**, and this subgradient is the gradient. -/
theorem _root_.ConvexOn.hasGradientAt_iff_forall_isSubgradientAt_iff [FiniteDimensional ℝ E]
    (hf : ConvexOn ℝ univ f) : HasGradientAt f p x ↔ ∀ q, IsSubgradientAt f q x ↔ q = p := by
  choose s hs using fun y ↦ hf.exists_forall_add_inner_le isOpen_univ (mem_univ y)
  replace hs (y : E) : IsSubgradientAt f (s y) y := fun z ↦ hs y z (mem_univ z)
  refine ⟨fun h q ↦ ⟨fun hq ↦ hq.eq_of_hasGradientAt h,
    fun hq ↦ hq ▸ (hs x).eq_of_hasGradientAt h ▸ hs x⟩, fun h ↦ ?_⟩
  have hc : Continuous f := continuousOn_univ.1 (hf.continuousOn isOpen_univ)
  obtain ⟨K, t, ht, hK⟩ := hf.locallyLipschitzOn isOpen_univ (mem_univ x)
  rw [nhdsWithin_univ] at ht
  have hlim : Tendsto s (𝓝 x) (𝓝 p) := by
    refine (isCompact_closedBall (0 : E) K).tendsto_nhds_of_unique_mapClusterPt ?_ fun q _ hq ↦ ?_
    · filter_upwards [eventually_mem_nhds_iff.2 ht] with y hy
      exact mem_closedBall_zero_iff.2
        (norm_le_of_eventually_add_inner_le hy hK (Eventually.of_forall (hs y)))
    · obtain ⟨U, hU, hUq⟩ := mapClusterPt_iff_ultrafilter.1 hq
      have hUx : Tendsto (fun y ↦ y) U (𝓝 x) := hU
      exact (h q).1 fun z ↦ le_of_tendsto' (((hc.tendsto x).comp hUx).add
        (hUq.inner (tendsto_const_nhds.sub hUx))) fun y ↦ hs y z
  rw [hasGradientAt_iff_isLittleO, isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.1 hlim ε hε] with y hy
  have h1 := (h p).2 rfl y
  have h2 := hs y x
  have h3 := (real_inner_le_norm (s y - p) (y - x)).trans
    (mul_le_mul_of_nonneg_right (dist_eq_norm (s y) p ▸ hy.le) (norm_nonneg _))
  rw [← neg_sub y x, inner_neg_right] at h2
  rw [inner_sub_left] at h3
  rw [Real.norm_of_nonneg (by linarith)]
  linarith

/-- The **proximal map** of `f`: a point `z` such that `y - z` is a subgradient of `f` at `z`. For a
finite convex `f` on a finite-dimensional space there is exactly one such point
(`isSubgradientAt_proximalMap`, `IsSubgradientAt.proximalMap_add`), and `f z + ‖y - z‖ ^ 2 / 2` is
least there (`isLeast_add_norm_sub_proximalMap_sq`). If there is no such point, the value has no
meaning. -/
noncomputable def proximalMap (f : E → ℝ) (y : E) : E :=
  Classical.epsilon fun z ↦ IsSubgradientAt f (y - z) z

/-- **Minty's theorem for a finite convex function**: every `y` is `z + p` with a subgradient `p` of
`f` at `z`. The point `z` minimises `f z + ‖z - y‖ ^ 2 / 2`. -/
theorem exists_isSubgradientAt_sub [FiniteDimensional ℝ E] (hf : ConvexOn ℝ univ f)
    (y : E) : ∃ z, IsSubgradientAt f (y - z) z := by
  obtain ⟨p, hp⟩ := hf.exists_forall_add_inner_le isOpen_univ (mem_univ (0 : E))
  have hc : Continuous fun z ↦ f z + ‖z - y‖ ^ 2 / 2 :=
    (continuousOn_univ.1 (hf.continuousOn isOpen_univ)).add (by fun_prop)
  have hlim : Tendsto (fun z ↦ f z + ‖z - y‖ ^ 2 / 2) (cocompact E) atTop := by
    have h1 : Tendsto (fun z : E ↦ ‖z‖ * (‖z‖ / 2 - (‖y‖ + ‖p‖)) + f 0) (cocompact E) atTop := by
      refine tendsto_atTop_add_const_right _ _ ?_
      refine (tendsto_norm_cocompact_atTop (E := E)).atTop_mul_atTop₀ ?_
      exact tendsto_atTop_add_const_right _ _
        ((tendsto_norm_cocompact_atTop (E := E)).atTop_div_const two_pos)
    refine tendsto_atTop_mono (fun z ↦ ?_) h1
    have h2 := hp z (mem_univ z)
    rw [sub_zero] at h2
    have h3 := neg_le_of_abs_le (abs_real_inner_le_norm p z)
    have h4 := real_inner_le_norm z y
    have h5 := norm_sub_sq_real z y
    nlinarith [sq_nonneg ‖y‖]
  obtain ⟨z, hz⟩ := hc.exists_forall_le hlim
  refine ⟨z, fun w ↦ ?_⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨t, ht0, ht1, ht⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t * (‖w - z‖ ^ 2 / 2) ≤ ε := by
    refine ⟨min 1 (ε / (‖w - z‖ ^ 2 / 2 + 1)), by positivity, min_le_left _ _, ?_⟩
    calc _ ≤ ε / (‖w - z‖ ^ 2 / 2 + 1) * (‖w - z‖ ^ 2 / 2 + 1) := by
          gcongr
          · exact min_le_right _ _
          · linarith
      _ = ε := div_mul_cancel₀ _ (by positivity)
  have h1 := hz ((1 - t) • z + t • w)
  have h2 := hf.2 (mem_univ z) (mem_univ w) (sub_nonneg.2 ht1) ht0.le (by ring)
  have h3 : (1 - t) • z + t • w - y = (z - y) + t • (w - z) := by module
  rw [h3, norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h1
  simp only [smul_eq_mul] at h2
  have h4 : ⟪y - z, w - z⟫ = -⟪z - y, w - z⟫ := by rw [← inner_neg_left, neg_sub]
  rw [h4]
  have h5 : t * (f z - ⟪z - y, w - z⟫) ≤ t * (f w + t * (‖w - z‖ ^ 2 / 2)) := by nlinarith
  linarith [le_of_mul_le_mul_left h5 ht0]

/-- `y - proximalMap f y` is a subgradient of `f` at `proximalMap f y`. -/
theorem isSubgradientAt_proximalMap [FiniteDimensional ℝ E] (hf : ConvexOn ℝ univ f) (y : E) :
    IsSubgradientAt f (y - proximalMap f y) (proximalMap f y) :=
  Classical.epsilon_spec (exists_isSubgradientAt_sub hf y)

/-- The proximal map sends `x + p` to `x` for every subgradient `p` of `f` at `x`. -/
theorem IsSubgradientAt.proximalMap_add (h : IsSubgradientAt f p x) :
    proximalMap f (x + p) = x := by
  have h1 : IsSubgradientAt f (x + p - proximalMap f (x + p)) (proximalMap f (x + p)) :=
    Classical.epsilon_spec (p := fun z ↦ IsSubgradientAt f (x + p - z) z) ⟨x, by simpa using h⟩
  have h2 := h.inner_sub_nonneg h1
  rw [show p - (x + p - proximalMap f (x + p)) = -(x - proximalMap f (x + p)) by abel,
    inner_neg_left, real_inner_self_eq_norm_sq] at h2
  have h3 : ‖x - proximalMap f (x + p)‖ = 0 := by nlinarith [sq_nonneg ‖x - proximalMap f (x + p)‖]
  exact (sub_eq_zero.1 (norm_eq_zero.1 h3)).symm

/-- The proximal map is firmly nonexpansive. -/
theorem norm_proximalMap_sub_sq_le [FiniteDimensional ℝ E] (hf : ConvexOn ℝ univ f) (y y' : E) :
    ‖proximalMap f y - proximalMap f y'‖ ^ 2 ≤ ⟪proximalMap f y - proximalMap f y', y - y'⟫ := by
  have h := (isSubgradientAt_proximalMap hf y).inner_sub_nonneg (isSubgradientAt_proximalMap hf y')
  rw [show y - proximalMap f y - (y' - proximalMap f y') =
    (y - y') - (proximalMap f y - proximalMap f y') by abel, inner_sub_left,
    real_inner_self_eq_norm_sq, real_inner_comm] at h
  linarith

/-- The proximal map of a finite convex function is 1-Lipschitz. -/
theorem lipschitzWith_proximalMap [FiniteDimensional ℝ E] (hf : ConvexOn ℝ univ f) :
    LipschitzWith 1 (proximalMap f) := by
  refine LipschitzWith.of_dist_le_mul fun y y' ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
  have h := (norm_proximalMap_sub_sq_le hf y y').trans (real_inner_le_norm _ _)
  by_contra! hlt
  nlinarith [norm_nonneg (y - y'), norm_nonneg (proximalMap f y - proximalMap f y')]

/-- For a finite convex `f` the proximal point `proximalMap f y` minimises `f z + ‖y - z‖ ^ 2 / 2`.
-/
theorem isLeast_add_norm_sub_proximalMap_sq [FiniteDimensional ℝ E] (hf : ConvexOn ℝ univ f)
    (y : E) : IsLeast (range fun z ↦ f z + ‖y - z‖ ^ 2 / 2)
      (f (proximalMap f y) + ‖y - proximalMap f y‖ ^ 2 / 2) := by
  refine ⟨⟨_, rfl⟩, ?_⟩
  rintro _ ⟨z, rfl⟩
  have h1 := isSubgradientAt_proximalMap hf y z
  have h2 := norm_sub_sq_real (y - proximalMap f y) (z - proximalMap f y)
  rw [sub_sub_sub_cancel_right] at h2
  nlinarith [sq_nonneg ‖z - proximalMap f y‖]

/-- The **Moreau envelope** of `f` with parameter `1`: the infimum of `f z + ‖y - z‖ ^ 2 / 2` over
all `z`. If the infimum is `-∞`, the value has no meaning. -/
noncomputable def moreauEnvelope (f : E → ℝ) (y : E) : ℝ :=
  ⨅ z, (f z + ‖y - z‖ ^ 2 / 2)

/-- For a finite convex `f` the infimum in the Moreau envelope is attained at the proximal point. -/
theorem moreauEnvelope_eq [FiniteDimensional ℝ E] (hf : ConvexOn ℝ univ f) (y : E) :
    moreauEnvelope f y = f (proximalMap f y) + ‖y - proximalMap f y‖ ^ 2 / 2 :=
  (isLeast_add_norm_sub_proximalMap_sq hf y).csInf_eq

/-- The Moreau envelope of a finite convex function is differentiable everywhere, with the gradient
`y - proximalMap f y`. -/
theorem hasGradientAt_moreauEnvelope [FiniteDimensional ℝ E] (hf : ConvexOn ℝ univ f) (y : E) :
    HasGradientAt (moreauEnvelope f) (y - proximalMap f y) y := by
  have key (a b : E) :
      moreauEnvelope f b ≤ moreauEnvelope f a + ⟪a - proximalMap f a, b - a⟫ + ‖b - a‖ ^ 2 / 2 := by
    have h1 := (isLeast_add_norm_sub_proximalMap_sq hf b).2 ⟨proximalMap f a, rfl⟩
    have h2 := norm_add_sq_real (a - proximalMap f a) (b - a)
    rw [show a - proximalMap f a + (b - a) = b - proximalMap f a by abel] at h2
    simp only at h1
    rw [h2] at h1
    rw [moreauEnvelope_eq hf a, moreauEnvelope_eq hf b]
    linarith
  rw [hasGradientAt_iff_isLittleO]
  refine IsBigO.trans_isLittleO (g := fun y' ↦ ‖y' - y‖ ^ 2) ?_ ?_
  · refine IsBigO.of_bound (1 / 2) (Eventually.of_forall fun y' ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), abs_le]
    have h1 := key y y'
    have h2 := key y' y
    have h3 := norm_proximalMap_sub_sq_le hf y' y
    have h4 := (lipschitzWith_proximalMap hf).dist_le_mul y' y
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul] at h4
    have h5 : ⟪y' - proximalMap f y', y - y'⟫ = -⟪y - proximalMap f y, y' - y⟫ - ‖y' - y‖ ^ 2 +
        ⟪proximalMap f y' - proximalMap f y, y' - y⟫ := by
      rw [← real_inner_self_eq_norm_sq, ← neg_sub y' y, inner_neg_right, ← inner_neg_left,
        ← inner_neg_left, ← inner_sub_left, ← inner_add_left]
      congr 1
      abel
    have h6 := (real_inner_le_norm (proximalMap f y' - proximalMap f y) (y' - y)).trans
      (mul_le_mul_of_nonneg_right h4 (norm_nonneg _))
    rw [norm_sub_rev y y'] at h2
    constructor <;> nlinarith
  · have h := (isLittleO_norm_pow_id (E' := E) one_lt_two).comp_tendsto
      (tendsto_sub_nhds_zero_iff.2 (tendsto_id (α := E) (x := 𝓝 y)))
    simpa [Function.comp_def] using h

/-! ### The proximal map near a regular point -/

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- **The inverse of the proximal map is continuous at a regular value.** If `proximalMap f` has an
invertible derivative at `y` and `proximalMap f (Y i)` tends to `proximalMap f y`, then `Y i` tends
to `y`. No bound on `Y` is assumed: `proximalMap f` is monotone along the segment from `y` to `Y i`,
and it has already moved away from `proximalMap f y` near `y`. -/
theorem tendsto_of_tendsto_proximalMap (hf : ConvexOn ℝ univ f) {L : E ≃L[ℝ] E}
    (hL : HasFDerivAt (proximalMap f) (L : E →L[ℝ] E) y) {ι : Type*} {l : Filter ι} {Y : ι → E}
    (hY : Tendsto (fun i ↦ proximalMap f (Y i)) l (𝓝 (proximalMap f y))) :
    Tendsto Y l (𝓝 y) := by
  have hrev : (fun w ↦ w - y) =O[𝓝 y] fun w ↦ L (w - y) := L.isBigO_comp_rev _ _
  have hequiv : (fun w ↦ proximalMap f w - proximalMap f y) ~[𝓝 y] fun w ↦ L (w - y) :=
    (hasFDerivAt_iff_isLittleO.1 hL).trans_isBigO hrev
  obtain ⟨C, hC, hbig⟩ := (hrev.trans hequiv.symm.isBigO).exists_pos
  rw [isBigOWith_iff] at hbig
  rw [tendsto_iff_norm_sub_tendsto_zero] at hY
  rw [Metric.tendsto_nhds]
  intro ρ hρ
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hbig
  obtain ⟨r', hr', hrr, hrρ⟩ : ∃ r', 0 < r' ∧ r' < r ∧ r' < ρ :=
    ⟨min r ρ / 2, by positivity, by linarith [min_le_left r ρ, lt_min hr hρ],
      by linarith [min_le_right r ρ, lt_min hr hρ]⟩
  filter_upwards [hY.eventually (gt_mem_nhds (show 0 < r' / C ^ 2 by positivity))] with i hi
  by_contra! hle
  rw [dist_eq_norm] at hle
  set d := Y i - y with hd
  have hd0 : 0 < ‖d‖ := hρ.trans_le hle
  set t := r' / ‖d‖ with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := (div_lt_one hd0).2 (hrρ.trans_le hle)
  have hnorm : ‖t • d‖ = r' := by
    rw [norm_smul, Real.norm_of_nonneg ht0.le, ht, div_mul_cancel₀ _ hd0.ne']
  set J := proximalMap f with hJ
  have h1 : r' ≤ C * ‖J (y + t • d) - J y‖ := by
    have := hball (y + t • d) (by simpa [dist_eq_norm, hnorm] using hrr)
    rwa [add_sub_cancel_left, hnorm] at this
  have h2 := norm_proximalMap_sub_sq_le hf (y + t • d) y
  rw [add_sub_cancel_left] at h2
  have h3 := (norm_proximalMap_sub_sq_le hf (Y i) (y + t • d))
  have h3' : 0 ≤ ⟪J (Y i) - J (y + t • d), t • d⟫ := by
    have h4 : Y i - (y + t • d) = (1 - t) • d := by rw [hd]; module
    rw [h4, inner_smul_right] at h3
    rw [inner_smul_right]
    exact mul_nonneg ht0.le (nonneg_of_mul_nonneg_right ((sq_nonneg _).trans h3) (by linarith))
  have h5 : ‖J (y + t • d) - J y‖ ^ 2 ≤ ‖J (Y i) - J y‖ * r' := by
    rw [← hnorm]
    refine le_trans ?_ (real_inner_le_norm _ _)
    have : J (Y i) - J y = (J (Y i) - J (y + t • d)) + (J (y + t • d) - J y) := by abel
    rw [this, inner_add_left]
    linarith
  rw [lt_div_iff₀ (by positivity)] at hi
  have h6 : r' ^ 2 ≤ C ^ 2 * ‖J (y + t • d) - J y‖ ^ 2 := by
    rw [← mul_pow]
    gcongr
  nlinarith [sq_nonneg C, mul_le_mul_of_nonneg_left h5 (sq_nonneg C)]

/-- **Second-order differentiability at a regular value of the proximal map.** Let `proximalMap f`
have the invertible derivative `L` at `y`, and let `z = proximalMap f y`. Then `A = L⁻¹ - 1` is
positive, `f` has at `z` the second-order expansion with the slope `y - z` and the operator `A`, and
every choice of subgradients of `f` has the derivative `A` at `z`. -/
theorem hasFDerivAt_and_hasSecondOrderExpansionAt_proximalMap (hf : ConvexOn ℝ univ f)
    {L : E ≃L[ℝ] E} (hL : HasFDerivAt (proximalMap f) (L : E →L[ℝ] E) y) :
    ((L.symm : E →L[ℝ] E) - 1).IsPositive ∧
      HasSecondOrderExpansionAt f (y - proximalMap f y) ((L.symm : E →L[ℝ] E) - 1)
        (proximalMap f y) ∧
      ∀ s : E → E, (∀ x, IsSubgradientAt f (s x) x) →
        HasFDerivAt s ((L.symm : E →L[ℝ] E) - 1) (proximalMap f y) := by
  set z := proximalMap f y with hz
  have hY (s : E → E) (hs : ∀ x, IsSubgradientAt f (s x) x) :
      z + s z = y ∧ HasFDerivAt (fun x ↦ x + s x) (L.symm : E →L[ℝ] E) z := by
    have h1 : Tendsto (fun x ↦ x + s x) (𝓝 z) (𝓝 y) := by
      refine tendsto_of_tendsto_proximalMap hf hL ?_
      simp only [(hs _).proximalMap_add]
      exact tendsto_id
    have h2 : z + s z = y := by
      have h3 : Tendsto (fun _ : ℕ ↦ z + s z) atTop (𝓝 y) := by
        refine tendsto_of_tendsto_proximalMap hf hL ?_
        simp only [(hs _).proximalMap_add]
        exact tendsto_const_nhds
      exact tendsto_nhds_unique tendsto_const_nhds h3
    refine ⟨h2, HasFDerivAt.of_local_left_inverse (f := proximalMap f) ?_ ?_
      (Eventually.of_forall fun x ↦ (hs x).proximalMap_add)⟩
    · rw [ContinuousAt, h2]
      exact h1
    · rwa [h2]
  have hs' (s : E → E) (hs : ∀ x, IsSubgradientAt f (s x) x) :
      HasFDerivAt s ((L.symm : E →L[ℝ] E) - 1) z := by
    refine ((hY s hs).2.sub (hasFDerivAt_id z)).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ ?_)
    simp
  choose s hs using fun x ↦ (hf.exists_forall_add_inner_le isOpen_univ (mem_univ x))
  replace hs (x : E) : IsSubgradientAt f (s x) x := fun w ↦ hs x w (mem_univ w)
  obtain ⟨hyz, hder⟩ := hY s hs
  have hsz : y - z = s z := by rw [← hyz]; abel
  have hG : HasFDerivAt (fun w ↦ w - proximalMap f w) (1 - (L : E →L[ℝ] E)) y := by
    exact (hasFDerivAt_id y).sub hL
  have hgrad : ∀ᶠ w in 𝓝 y, HasGradientAt (moreauEnvelope f) (w - proximalMap f w) w :=
    Eventually.of_forall (hasGradientAt_moreauEnvelope hf)
  have henv := hasSecondOrderExpansionAt_of_hasGradientAt hgrad hG
  have hexp : HasSecondOrderExpansionAt f (y - z) ((L.symm : E →L[ℝ] E) - 1) z := by
    let k : E → E := fun h ↦ z + h + s (z + h) - y
    have hk0 : HasFDerivAt k (L.symm : E →L[ℝ] E) 0 := by
      have h1 : HasFDerivAt (fun h : E ↦ z + h) (.id ℝ E) 0 := (hasFDerivAt_id 0).const_add z
      have h2 : HasFDerivAt (fun x ↦ x + s x) (L.symm : E →L[ℝ] E) (z + 0) := by simpa using hder
      exact (h2.comp 0 h1).sub_const y
    have hk00 : k 0 = 0 := by simp [k, hyz]
    have hko : (fun h ↦ k h - L.symm h) =o[𝓝 0] fun h ↦ h := by
      simpa [hk00] using hasFDerivAt_iff_isLittleO.1 hk0
    have hkO : k =O[𝓝 0] fun h ↦ h := by simpa [hk00] using hk0.isBigO_sub
    have hkt : Tendsto k (𝓝 0) (𝓝 0) := by simpa [hk00] using hk0.continuousAt.tendsto
    have h1 : (fun h ↦ moreauEnvelope f (y + k h) - moreauEnvelope f y - ⟪y - z, k h⟫
        - ⟪(1 - (L : E →L[ℝ] E)) (k h), k h⟫ / 2) =o[𝓝 0] fun h ↦ ‖h‖ ^ 2 :=
      (IsLittleO.comp_tendsto henv hkt).trans_isBigO (hkO.norm_norm.pow 2)
    have hinner {a b : E → E} (ha : a =o[𝓝 0] fun h ↦ h) (hb : b =O[𝓝 0] fun h ↦ h) :
        (fun h ↦ ⟪a h, b h⟫) =o[𝓝 0] fun h ↦ ‖h‖ ^ 2 := by
      refine IsBigO.trans_isLittleO (g := fun h ↦ ‖a h‖ * ‖b h‖) ?_ ?_
      · exact IsBigO.of_bound 1 (Eventually.of_forall fun h ↦ by
          simpa using norm_inner_le_norm (𝕜 := ℝ) (a h) (b h))
      · simpa only [pow_two] using ha.norm_norm.mul_isBigO hb.norm_norm
    have h2 := hinner hko (isBigO_refl _ _)
    have h3 := hinner (((L : E →L[ℝ] E).isBigO_comp _ _).trans_isLittleO hko) hkO
    refine ((h1.add (h2.const_mul_left (1 / 2))).sub (h3.const_mul_left (1 / 2))).congr_left
      fun h ↦ ?_
    have e1 : proximalMap f (y + k h) = z + h := by
      rw [show y + k h = (z + h) + s (z + h) by simp only [k]; abel]
      exact (hs _).proximalMap_add
    simp only [moreauEnvelope_eq hf, e1, ← hz]
    have e2 : y + k h - (z + h) = (y - z) + (k h - h) := by abel
    rw [e2, norm_add_sq_real]
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, sub_apply,
      one_apply_eq_self, map_sub, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
    rw [real_inner_comm h (k h)]
    ring
  refine ⟨(ContinuousLinearMap.isPositive_def').2 ⟨?_, fun h ↦ ?_⟩, hexp, hs'⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro v w
    have h1 := isSymmetric_of_hasGradientAt hgrad hG (L.symm v) (L.symm w)
    simp [inner_sub_left, inner_sub_right] at h1 ⊢
    linarith
  · have hplane : HasSecondOrderExpansionAt _ (y - z) (0 : E →L[ℝ] E) z :=
      hasSecondOrderExpansionAt_quadratic (p := y - z) (z := z) .zero (f z) (by simp)
    have h1 := hplane.eq_and_inner_le hexp (Eventually.of_forall fun w ↦ ?_)
    · simpa [ContinuousLinearMap.reApplyInnerSelf] using h1.2 h
    · have h2 := isSubgradientAt_proximalMap hf y w
      rw [← hz] at h2
      simp only [zero_apply, inner_zero_left, sub_self, inner_zero_right]
      linarith

end FiniteDimensional

/-! ### Alexandrov's theorem -/

/-- **A Lipschitz map sends null sets to null sets**, on a subset of a finite-dimensional space. -/
theorem _root_.LipschitzOnWith.addHaar_image_eq_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {μ : Measure F} [μ.IsAddHaarMeasure] {K : NNReal} {f : F → F} {s : Set F}
    (hf : LipschitzOnWith K f s) (hs : μ s = 0) : μ (f '' s) = 0 := by
  refine Measure.absolutelyContinuous_isAddHaarMeasure μ μH[Module.finrank ℝ F] ?_
  have h1 : μH[Module.finrank ℝ F] s = 0 :=
    Measure.absolutelyContinuous_isAddHaarMeasure μH[Module.finrank ℝ F] μ hs
  exact le_antisymm ((hf.hausdorffMeasure_image_le (Nat.cast_nonneg _)).trans (by simp [h1]))
    zero_le

section ae

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

/-- The case of the whole space of `ConvexOn.ae_exists_hasFDerivAt_subgradient`. -/
private theorem ae_exists_hasFDerivAt_subgradient_univ (hf : ConvexOn ℝ univ f) :
    ∀ᵐ x ∂μ, ∃ p A, A.IsPositive ∧ HasSecondOrderExpansionAt f p A x ∧
      ∀ s : E → E, (∀ y, IsSubgradientAt f (s y) y) → HasFDerivAt s A x := by
  have hJ := lipschitzWith_proximalMap hf
  have h1 : μ (proximalMap f '' {y | ¬DifferentiableAt ℝ (proximalMap f) y}) = 0 :=
    hJ.lipschitzOnWith.addHaar_image_eq_zero hJ.ae_differentiableAt
  have h2 : μ (proximalMap f '' {y | DifferentiableAt ℝ (proximalMap f) y ∧
      (fderiv ℝ (proximalMap f) y).det = 0}) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
      (fun y hy ↦ hy.1.hasFDerivAt.hasFDerivWithinAt) fun y hy ↦ hy.2
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1, measure_eq_zero_iff_ae_notMem.1 h2]
    with x hx1 hx2
  obtain ⟨p, hp⟩ := hf.exists_forall_add_inner_le isOpen_univ (mem_univ x)
  have hpx : proximalMap f (x + p) = x :=
    IsSubgradientAt.proximalMap_add fun w ↦ hp w (mem_univ w)
  have hd : DifferentiableAt ℝ (proximalMap f) (x + p) := by
    by_contra h
    exact hx1 ⟨x + p, h, hpx⟩
  have hdet : (fderiv ℝ (proximalMap f) (x + p)).det ≠ 0 := fun h ↦ hx2 ⟨x + p, ⟨hd, h⟩, hpx⟩
  have hL : HasFDerivAt (proximalMap f)
      ((fderiv ℝ (proximalMap f) (x + p)).toContinuousLinearEquivOfDetNeZero hdet : E →L[ℝ] E)
      (x + p) := by
    simpa using hd.hasFDerivAt
  have h := hasFDerivAt_and_hasSecondOrderExpansionAt_proximalMap hf hL
  rw [hpx] at h
  exact ⟨_, _, h⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- Near a point of an open convex set a convex function agrees with a finite convex function on the
whole space: the supremum of its supporting planes at the points of a small ball. -/
theorem _root_.ConvexOn.exists_convexOn_univ_eqOn_ball {s : Set E} (hs : IsOpen s)
    (hf : ConvexOn ℝ s f) {x₀ : E} (hx₀ : x₀ ∈ s) :
    ∃ r > 0, ∃ g : E → ℝ, ConvexOn ℝ univ g ∧ EqOn g f (ball x₀ r) := by
  obtain ⟨K, t, ht, hK⟩ := hf.locallyLipschitzOn hs hx₀
  rw [hs.nhdsWithin_eq hx₀] at ht
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem ht (hs.mem_nhds hx₀))
  choose! p hp using fun b (hb : b ∈ s) ↦ hf.exists_forall_add_inner_le hs hb
  have hpK (b : E) (hb : b ∈ ball x₀ r) : ‖p b‖ ≤ K := by
    have hb' := isOpen_ball.mem_nhds hb
    exact norm_le_of_eventually_add_inner_le (mem_of_superset hb' fun y hy ↦ (hball hy).1) hK
      (eventually_of_mem hb' fun y hy ↦ hp b (hball hb).2 y (hball hy).2)
  have hbdd (x : E) : BddAbove (range fun b : ball x₀ r ↦ f b + ⟪p b, x - b⟫) := by
    refine ⟨f x₀ + K * r + K * (‖x - x₀‖ + r), ?_⟩
    rintro _ ⟨⟨b, hb⟩, rfl⟩
    have h1 := (le_abs_self _).trans (hK.dist_le_mul _ (hball hb).1 _ (hball (mem_ball_self hr)).1)
    have h2 : dist b x₀ ≤ r := (mem_ball.1 hb).le
    have h3 : ‖x - b‖ ≤ ‖x - x₀‖ + r := by
      rw [← dist_eq_norm, ← dist_eq_norm]
      exact (dist_triangle_right _ _ x₀).trans (by gcongr)
    have h4 : ⟪p b, x - b⟫ ≤ K * (‖x - x₀‖ + r) :=
      (real_inner_le_norm _ _).trans (mul_le_mul (hpK b hb) h3 (norm_nonneg _) K.coe_nonneg)
    have h5 : (K : ℝ) * dist b x₀ ≤ K * r := by gcongr
    simp only
    linarith
  have : Nonempty (ball x₀ r) := ⟨⟨x₀, mem_ball_self hr⟩⟩
  refine ⟨r, hr, fun x ↦ ⨆ b : ball x₀ r, f b + ⟪p b, x - b⟫, ⟨convex_univ, ?_⟩, fun x hx ↦ ?_⟩
  · intro x _ y _ a c ha hc hac
    refine ciSup_le fun b ↦ ?_
    have h1 := mul_le_mul_of_nonneg_left (le_ciSup (hbdd x) b) ha
    have h2 := mul_le_mul_of_nonneg_left (le_ciSup (hbdd y) b) hc
    have h3 : a • x + c • y - (b : E) = a • (x - b) + c • (y - b) :=
      calc _ = a • x + c • y - (a + c) • (b : E) := by rw [hac, one_smul]
        _ = _ := by module
    have h4 : f b = a * f b + c * f b := by rw [← add_mul, hac, one_mul]
    rw [h3, inner_add_right, inner_smul_right, inner_smul_right]
    simp only [smul_eq_mul]
    linarith
  · refine le_antisymm (ciSup_le fun b ↦ hp b (hball b.2).2 x (hball hx).2) ?_
    simpa using le_ciSup (hbdd x) ⟨x, hx⟩

/-- **Alexandrov's theorem.** Let `f` be convex on an open convex set `s` of a finite-dimensional
real inner product space. At almost every `x ∈ s`, for every additive Haar measure, there are a
vector `p` and a positive semidefinite symmetric operator `A` such that `f` has the expansion
`f (x + h) = f x + ⟪p, h⟫ + ⟪A h, h⟫ / 2 + o(‖h‖ ^ 2)`, and every function `σ` for which `σ y` is a
subgradient of `f` on `s` at each `y ∈ s` has the derivative `A` at `x`. -/
theorem _root_.ConvexOn.ae_exists_hasFDerivAt_subgradient {s : Set E} (hs : IsOpen s)
    (hf : ConvexOn ℝ s f) :
    ∀ᵐ x ∂μ, x ∈ s → ∃ p A, A.IsPositive ∧ HasSecondOrderExpansionAt f p A x ∧
      ∀ σ : E → E, (∀ y ∈ s, ∀ z ∈ s, f y + ⟪σ y, z - y⟫ ≤ f z) → HasFDerivAt σ A x := by
  classical
  rw [ae_iff]
  refine measure_null_of_locally_null _ fun x₀ hx₀ ↦ ?_
  simp only [mem_ofPred_eq, not_imp] at hx₀
  obtain ⟨r, hr, g, hg, hgf⟩ := hf.exists_convexOn_univ_eqOn_ball hs hx₀.1
  refine ⟨_, inter_mem_nhdsWithin _ (ball_mem_nhds x₀ hr), ?_⟩
  refine measure_mono_null ?_
    (ae_iff.1 (ae_exists_hasFDerivAt_subgradient_univ (μ := μ) hg))
  rintro x ⟨hx, hxr⟩
  simp only [mem_ofPred_eq, not_imp] at hx ⊢
  rintro ⟨p, A, hA, hexp, hder⟩
  refine hx.2 ⟨p, A, hA, hexp.congr_of_eventuallyEq
    (hgf.symm.eventuallyEq_of_mem (isOpen_ball.mem_nhds hxr)), fun σ hσ ↦ ?_⟩
  choose τ hτ using fun y ↦ hg.exists_forall_add_inner_le isOpen_univ (mem_univ y)
  refine (hder ((ball x₀ r ∩ s).piecewise σ τ) fun y ↦ ?_).congr_of_eventuallyEq
    (((piecewise_eqOn _ _ _).eventuallyEq_of_mem
      ((isOpen_ball.inter hs).mem_nhds ⟨hxr, hx.1⟩)).symm)
  by_cases hy : y ∈ ball x₀ r ∩ s
  · rw [piecewise_eq_of_mem _ _ _ hy]
    refine hg.isSubgradientAt_of_eventually ?_
    filter_upwards [(isOpen_ball.inter hs).mem_nhds hy] with z hz
    rw [hgf hy.1, hgf hz.1]
    exact hσ y hy.2 z hz.2
  · rw [piecewise_eq_of_notMem _ _ _ hy]
    exact fun z ↦ hτ y z (mem_univ z)

/-- **Alexandrov's theorem**, the expansion alone: a convex function on an open convex set `s` of a
finite-dimensional space has at almost every point of `s` a second-order expansion with a positive
semidefinite symmetric operator. -/
theorem _root_.ConvexOn.ae_exists_hasSecondOrderExpansionAt {s : Set E}
    (hs : IsOpen s) (hf : ConvexOn ℝ s f) :
    ∀ᵐ x ∂μ, x ∈ s → ∃ p A, A.IsPositive ∧ HasSecondOrderExpansionAt f p A x := by
  filter_upwards [hf.ae_exists_hasFDerivAt_subgradient (μ := μ) hs] with x hx hxs
  obtain ⟨p, A, hA, hexp, -⟩ := hx hxs
  exact ⟨p, A, hA, hexp⟩

/-- **Alexandrov's theorem for semiconvex functions.** If `f + c / 2 * ‖·‖ ^ 2` is convex on an open
convex set `s`, then at almost every point of `s` the function `f` has a second-order expansion with
a symmetric operator `A` and `⟪A h, h⟫ ≥ -c * ‖h‖ ^ 2`. The number `c` may have any sign. -/
theorem ae_exists_hasSecondOrderExpansionAt_of_convexOn_add {s : Set E} (hs : IsOpen s) {c : ℝ}
    (hf : ConvexOn ℝ s fun x ↦ f x + c / 2 * ‖x‖ ^ 2) :
    ∀ᵐ x ∂μ, x ∈ s → ∃ p A, A.IsSymmetric ∧ (∀ h, -c * ‖h‖ ^ 2 ≤ ⟪A h, h⟫) ∧
      HasSecondOrderExpansionAt f p A x := by
  filter_upwards [hf.ae_exists_hasSecondOrderExpansionAt (μ := μ) hs] with x hx hxs
  obtain ⟨p, A, hA, hexp⟩ := hx hxs
  refine ⟨p - c • x, A - c • 1, ?_, fun h ↦ ?_, ?_⟩
  · intro v w
    have := hA.isSymmetric v w
    simp only [ContinuousLinearMap.coe_coe] at this
    simp [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, this]
  · have := hA.inner_nonneg_left h
    simp [inner_sub_left, inner_smul_left, this]
  · have h : HasSecondOrderExpansionAt _ (c • x) (c • (1 : E →L[ℝ] E)) x :=
      hasSecondOrderExpansionAt_quadratic (p := 0) (z := 0)
        (LinearMap.IsSymmetric.id.smul rfl) 0 (by simp)
    refine (hexp.sub h).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    simp [inner_smul_left]
    ring

end ae

end MathFinLib
