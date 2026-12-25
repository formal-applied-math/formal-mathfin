/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Jensen's inequality through a supporting line

If `f` lies above the line through `(m, f m)` with slope `c` at almost every value of `X`, and
`X` has mean `m`, then `f(m) ≤ 𝔼[f(X)]`: the line averages to `f(m)`. For a convex `f` with a
supporting line at the mean this is Jensen's inequality. It asks for no closed domain, unlike
Mathlib's `ConvexOn.map_integral_le`, so it applies on `(0, ∞)`, where Black–Scholes prices are
convex in the spot (`Models/BlackScholes/SpotConvexity.bsCallFormula_spot_tangent_le`).

If the line lies strictly below `f` away from `m` and `X` is not almost surely `m`, the inequality
is strict: the gap `f(X) − line(X)` is nonnegative and positive with positive probability.

## Main results

* `ConvexOn.add_apply_sub_le_of_hasFDerivAt`: a convex function on a normed space lies above its
  tangent plane at a point of differentiability. `ConvexOn.add_deriv_mul_sub_le` is the case of the
  real line.
* `ConvexOn.exists_forall_add_inner_le_of_continuousOn`: a continuous convex function on an open
  convex set of a Hilbert space has a supporting plane at every point of the set. In finite
  dimension every convex function is continuous there (`ConvexOn.exists_forall_add_inner_le`).
* `ConcaveOn.le_add_deriv_mul_sub`: a concave function lies below its tangent line at a point of
  differentiability, so the tangent supplies the line in the concave case.
* `le_integral_of_affine_le`: `f(m) ≤ 𝔼[f(X)]` from an affine minorant through `(m, f m)`.
* `lt_integral_of_affine_lt`: `f(m) < 𝔼[f(X)]` from a strict one, unless `X = m` almost surely.
* `integral_lt_integral_of_ae_le_of_not_ae_eq`: the integral is strictly monotone; the strict
  inequality above, and the strict upper bound of a jump-diffusion call
  (`Models/Jumps/JumpImpliedVol.lean`), both go through it.

## Tags

Jensen's inequality, supporting line, convexity, strict inequality, convex price in spot, MSC 60E15,
MSC 28A25
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory
open scoped RealInnerProductSpace

/-- **A convex function lies above its tangent plane.** If `u` is convex on a set `D` of a normed
space and has the derivative `u'` at `x ∈ D`, then on `D` its graph is above the plane through
`(x, u x)` with the slope `u'`. The point `x` need not be interior to `D`. -/
theorem _root_.ConvexOn.add_apply_sub_le_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {D : Set E} {u : E → ℝ} (hu : ConvexOn ℝ D u) {x y : E} (hx : x ∈ D)
    (hy : y ∈ D) {u' : E →L[ℝ] ℝ} (h : HasFDerivAt u u' x) : u x + u' (y - x) ≤ u y := by
  have h1 : HasDerivAt (u ∘ AffineMap.lineMap (k := ℝ) x y) (u' (y - x)) 0 :=
    HasFDerivAt.comp_hasDerivAt 0 (by simpa using h) AffineMap.hasDerivAt_lineMap
  have h2 := (hu.comp_affineMap (AffineMap.lineMap (k := ℝ) x y)).le_slope_of_hasDerivAt
    (by simpa using hx) (by simpa using hy) zero_lt_one h1
  rw [slope_def_field] at h2
  simpa [le_sub_iff_add_le'] using h2

/-- **A continuous convex function has a supporting plane** at every point of an open convex set of
a real Hilbert space. The function need not be differentiable there. -/
theorem _root_.ConvexOn.exists_forall_add_inner_le_of_continuousOn {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {s : Set E} (hs : IsOpen s)
    {f : E → ℝ} (hf : ConvexOn ℝ s f) (hfc : ContinuousOn f s) {x : E} (hx : x ∈ s) :
    ∃ p, ∀ y ∈ s, f x + ⟪p, y - x⟫ ≤ f y := by
  have hopen : IsOpen {z : E × ℝ | z.1 ∈ s ∧ f z.1 < z.2} := by
    have hc : ContinuousOn (fun z : E × ℝ ↦ z.2 - f z.1) (s ×ˢ Set.univ) :=
      continuousOn_snd.sub (hfc.comp continuousOn_fst fun z hz ↦ hz.1)
    convert hc.isOpen_inter_preimage (hs.prod isOpen_univ) (isOpen_Ioi (a := (0 : ℝ))) using 1
    ext z
    simp
  obtain ⟨L, hL⟩ := geometric_hahn_banach_open_point hf.convex_strict_epigraph hopen
    (x := (x, f x)) (by simp)
  have hsplit (v : E) (t : ℝ) : L (v, t) = L (v, 0) + t * L (0, 1) := by
    rw [← smul_eq_mul, ← map_smul, ← map_add]
    simp
  have hβ : L (0, 1) < 0 := by
    have := hL (x, f x + 1) ⟨hx, by simp⟩
    rw [hsplit x (f x + 1), hsplit x (f x)] at this
    linarith
  have hle (y : E) (hy : y ∈ s) : L (y, 0) + f y * L (0, 1) ≤ L (x, 0) + f x * L (0, 1) := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have := hL (y, f y + ε / -L (0, 1)) ⟨hy, by simpa using div_pos hε (neg_pos.2 hβ)⟩
    rw [hsplit, hsplit x, add_mul, div_mul_eq_mul_div, div_neg, mul_div_cancel_right₀ _ hβ.ne]
      at this
    linarith
  refine ⟨(InnerProductSpace.toDual ℝ E).symm ((-L (0, 1))⁻¹ • L.comp (.inl ℝ E ℝ)), fun y hy ↦ ?_⟩
  have h1 := hle y hy
  have h2 : L (y - x, 0) = L (y, 0) - L (x, 0) := by rw [← map_sub]; simp
  rw [InnerProductSpace.toDual_symm_apply]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, smul_eq_mul, h2]
  rw [← le_sub_iff_add_le', inv_mul_le_iff₀ (neg_pos.2 hβ)]
  linarith

/-- **A convex function has a supporting plane** at every point of an open convex set of a
finite-dimensional real inner product space, where it is continuous. -/
theorem _root_.ConvexOn.exists_forall_add_inner_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {s : Set E} (hs : IsOpen s) {f : E → ℝ}
    (hf : ConvexOn ℝ s f) {x : E} (hx : x ∈ s) : ∃ p, ∀ y ∈ s, f x + ⟪p, y - x⟫ ≤ f y :=
  hf.exists_forall_add_inner_le_of_continuousOn hs (hf.continuousOn hs) hx

/-- **A convex function lies above its tangent line**, on the real line. -/
theorem _root_.ConvexOn.add_deriv_mul_sub_le {D : Set ℝ} {u : ℝ → ℝ} (hu : ConvexOn ℝ D u)
    {x y u' : ℝ} (hx : x ∈ D) (hy : y ∈ D) (h : HasDerivAt u u' x) : u x + u' * (y - x) ≤ u y := by
  simpa [mul_comm] using hu.add_apply_sub_le_of_hasFDerivAt hx hy h.hasFDerivAt

/-- **A concave function lies below its tangent line.** If `u` is concave on `D` and
differentiable at `x ∈ D`, then on `D` its graph is below the line through `(x, u x)` of slope
`deriv u x`. The point `x` need not be interior to `D`. -/
theorem _root_.ConcaveOn.le_add_deriv_mul_sub {D : Set ℝ} {u : ℝ → ℝ}
    (hu : ConcaveOn ℝ D u) {x y : ℝ} (hx : x ∈ D)
    (hy : y ∈ D) (hd : DifferentiableAt ℝ u x) : u y ≤ u x + deriv u x * (y - x) := by
  have h := hu.neg.add_deriv_mul_sub_le hx hy hd.hasDerivAt.neg
  simp only [Pi.neg_apply] at h
  linarith

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

/-- **The integral is strictly monotone**: if `f ≤ g` almost everywhere and `f` and `g` are not
almost everywhere equal, then `∫ f < ∫ g`. -/
lemma integral_lt_integral_of_ae_le_of_not_ae_eq {f g : α → ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) (hfg : f ≤ᵐ[μ] g) (hne : ¬f =ᵐ[μ] g) : ∫ a, f a ∂μ < ∫ a, g a ∂μ :=
  (integral_mono_ae hf hg hfg).lt_of_ne fun h ↦ hne ((integral_eq_iff_of_ae_le hf hg hfg).1 h)

variable [IsProbabilityMeasure μ]

/-- A line through `(m, y)` averages to `y` when `X` has mean `m`. -/
lemma integral_add_mul_sub {X : α → ℝ} {m : ℝ} (hX : Integrable X μ) (hm : ∫ a, X a ∂μ = m)
    (y c : ℝ) : ∫ a, (y + c * (X a - m)) ∂μ = y := by
  have hlin : Integrable (fun a ↦ c * (X a - m)) μ := (hX.sub (integrable_const m)).const_mul c
  rw [integral_add (integrable_const _) hlin, integral_const_mul,
    integral_sub hX (integrable_const m), hm, integral_const, integral_const, probReal_univ,
    one_smul, one_smul, sub_self, mul_zero, add_zero]

/-- **Jensen's inequality through a supporting line.** If `X` has mean `m` and
`f m + c (X − m) ≤ f(X)` almost surely, then `f(m) ≤ 𝔼[f(X)]`. -/
theorem le_integral_of_affine_le {X : α → ℝ} {f : ℝ → ℝ} {m c : ℝ} (hX : Integrable X μ)
    (hm : ∫ a, X a ∂μ = m) (hf : Integrable (fun a ↦ f (X a)) μ)
    (h : ∀ᵐ a ∂μ, f m + c * (X a - m) ≤ f (X a)) : f m ≤ ∫ a, f (X a) ∂μ :=
  (integral_add_mul_sub hX hm (f m) c).symm.trans_le <|
    integral_mono_ae ((integrable_const _).add ((hX.sub (integrable_const m)).const_mul c)) hf h

/-- **Strict Jensen's inequality through a supporting line.** If `X` has mean `m`, the line
`f m + c (X − m)` lies strictly below `f(X)` wherever `X ≠ m`, and `X` is not almost surely `m`,
then `f(m) < 𝔼[f(X)]`. -/
theorem lt_integral_of_affine_lt {X : α → ℝ} {f : ℝ → ℝ} {m c : ℝ} (hX : Integrable X μ)
    (hm : ∫ a, X a ∂μ = m) (hf : Integrable (fun a ↦ f (X a)) μ)
    (h : ∀ᵐ a ∂μ, X a ≠ m → f m + c * (X a - m) < f (X a)) (hX_ne : ¬X =ᵐ[μ] fun _ ↦ m) :
    f m < ∫ a, f (X a) ∂μ := by
  have hlin : Integrable (fun a ↦ f m + c * (X a - m)) μ :=
    (integrable_const _).add ((hX.sub (integrable_const m)).const_mul c)
  have hle : (fun a ↦ f m + c * (X a - m)) ≤ᵐ[μ] fun a ↦ f (X a) := by
    filter_upwards [h] with a ha
    rcases eq_or_ne (X a) m with hXa | hXa
    · simp [hXa]
    · exact (ha hXa).le
  refine (integral_add_mul_sub hX hm (f m) c).symm.trans_lt <|
    integral_lt_integral_of_ae_le_of_not_ae_eq hlin hf hle fun h_eq ↦ hX_ne ?_
  filter_upwards [h, h_eq] with a ha hfa
  by_contra hXa
  exact (ha hXa).ne hfa

end MathFinLib
