/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.AlexandrovTheorem
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Superjets and the sup-convolution

A function which is not differentiable still has one-sided second-order expansions. The superjet of
`u` at `x` relative to a set `O` collects the pairs `(p, X)` with
`u y ≤ u x + ⟪p, y - x⟫ + ⟪X (y - x), y - x⟫ / 2 + o(‖y - x‖ ^ 2)` as `y → x` in `O`. Its closed
version contains the limits of superjets at nearby points where the values converge too. These sets
are the language of Ishii's lemma and of viscosity solutions.

The sup-convolution `sup_{z ∈ K} (u z - c / 2 * ‖x - z‖ ^ 2)` of an upper semicontinuous function
`u` over a nonempty compact set `K` is semiconvex, so Alexandrov's theorem applies to it. A superjet
of the sup-convolution at `x` is a superjet of `u` at the point `x + p / c`, relative to `K`. So one
can work with a semiconvex function and come back to `u`.

## Main definitions

* `superjet`, `subjet`: the second-order jets relative to a set.
* `closedSuperjet`, `closedSubjet`: their closures.
* `supConvolution`: the sup-convolution over a set.

## Main results

* `HasSecondOrderExpansionAt.mem_superjet_of_isLocalMaxOn`: a function that touches `u` from above
  on `O` gives an element of the superjet.
* `mem_closedSuperjet_iff_exists_seq`: the closed superjet through sequences.
* `add_mem_closedSuperjet`: adding a `C²` function shifts the closed superjet.
* `supConvolution_neg_eq_neg_moreauEnvelope`: the relation with the Moreau envelope.
* `convexOn_supConvolution_add`: the sup-convolution is semiconvex.
* `exists_mem_superjet_of_mem_superjet_supConvolution`: superjets of the sup-convolution are
  superjets of the function.

## References

* [M. G. Crandall, H. Ishii and P.-L. Lions, *User's guide to viscosity solutions of second order
  partial differential equations*][CrandallIshiiLions1992], section 2 and appendix

## Tags

superjet, subjet, sup-convolution, semiconvex function, upper semicontinuous function, MSC 49L25,
MSC 35D40
-/

@[expose] public section

namespace MathFinLib

open Filter Set
open scoped Topology RealInnerProductSpace Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The second-order **superjet** of `u` at `x` relative to the set `O`: the pairs `(p, X)` of a
vector and a symmetric operator with
`u y ≤ u x + ⟪p, y - x⟫ + ⟪X (y - x), y - x⟫ / 2 + o(‖y - x‖ ^ 2)` as `y → x` in `O`.

The point `x` need not belong to `O`; the source defines the superjet for `x ∈ O` only. For `x`
outside the closure of `O` every pair with a symmetric operator belongs to it. -/
def superjet (O : Set E) (u : E → ℝ) (x : E) : Set (E × (E →L[ℝ] E)) :=
  {q | q.2.IsSymmetric ∧ ∀ ε > 0, ∀ᶠ y in 𝓝[O] x,
    u y ≤ u x + ⟪q.1, y - x⟫ + ⟪q.2 (y - x), y - x⟫ / 2 + ε * ‖y - x‖ ^ 2}

/-- The second-order **subjet** of `v` at `x` relative to the set `O`: the pairs `(p, X)` for which
`(-p, -X)` belongs to the superjet of `-v`. -/
def subjet (O : Set E) (v : E → ℝ) (x : E) : Set (E × (E →L[ℝ] E)) :=
  {q | -q ∈ superjet O (-v) x}

/-- The **closed superjet** of `u` at `x` relative to `O`: the pairs `q` for which `(x, u x, q)` is
a limit of triples `(y, u y, q')` with `y ∈ O` and `q'` in the superjet of `u` at `y`. The source
takes `x ∈ O`. -/
def closedSuperjet (O : Set E) (u : E → ℝ) (x : E) : Set (E × (E →L[ℝ] E)) :=
  {q | (x, u x, q) ∈ closure {z : E × ℝ × E × (E →L[ℝ] E) |
    z.1 ∈ O ∧ z.2.1 = u z.1 ∧ z.2.2 ∈ superjet O u z.1}}

/-- The **closed subjet** of `v` at `x` relative to `O`: the pairs `(p, X)` for which `(-p, -X)`
belongs to the closed superjet of `-v`. -/
def closedSubjet (O : Set E) (v : E → ℝ) (x : E) : Set (E × (E →L[ℝ] E)) :=
  {q | -q ∈ closedSuperjet O (-v) x}

/-- The **sup-convolution** `sup_{z ∈ K} (u z - c / 2 * ‖x - z‖ ^ 2)` of `u` over the set `K`. The
literature writes `1 / ε` for `c`. If the supremum is infinite or `K` is empty, the value has no
meaning. For `K = univ` and `c = 1` it is the Moreau envelope with the sign turned
(`supConvolution_neg_eq_neg_moreauEnvelope`). -/
noncomputable def supConvolution (K : Set E) (c : ℝ) (u : E → ℝ) (x : E) : ℝ :=
  ⨆ z : K, u z - c / 2 * ‖x - z‖ ^ 2

variable {O O' K : Set E} {u φ : E → ℝ} {x p q : E} {X B : E →L[ℝ] E} {c : ℝ}

/-! ### Superjets -/

/-- A superjet relative to `O'` is one relative to `O` if near `x` the set `O` is contained in `O'`.
-/
theorem superjet_subset_of_nhdsWithin_le (h : 𝓝[O] x ≤ 𝓝[O'] x) :
    superjet O' u x ⊆ superjet O u x :=
  fun _ hq ↦ ⟨hq.1, fun ε hε ↦ h (hq.2 ε hε)⟩

/-- Adding a function with a second-order expansion at `x` shifts the superjet. -/
theorem add_mem_superjet (h : (p, X) ∈ superjet O u x) (hφ : HasSecondOrderExpansionAt φ q B x)
    (hB : B.IsSymmetric) : (p + q, X + B) ∈ superjet O (fun y ↦ u y + φ y) x := by
  refine ⟨h.1.add hB, fun ε hε ↦ ?_⟩
  filter_upwards [h.2 (ε / 2) (half_pos hε),
    nhdsWithin_le_nhds (hasSecondOrderExpansionAt_iff.1 hφ (ε / 2) (half_pos hε))] with y h1 h2
  simp only [inner_add_left, add_apply] at h1 ⊢
  linarith [(abs_le.1 h2).2]

/-- **A function that touches `u` from above on `O` gives an element of the superjet.** -/
theorem HasSecondOrderExpansionAt.mem_superjet_of_isLocalMaxOn
    (hφ : HasSecondOrderExpansionAt φ q B x) (hB : B.IsSymmetric)
    (hmax : IsLocalMaxOn (fun y ↦ u y - φ y) O x) : (q, B) ∈ superjet O u x := by
  have h0 : ((0 : E), (0 : E →L[ℝ] E)) ∈ superjet O (fun y ↦ u y - φ y) x := by
    refine ⟨.zero, fun ε hε ↦ ?_⟩
    filter_upwards [hmax] with y hy
    have : 0 ≤ ε * ‖y - x‖ ^ 2 := by positivity
    simp only [inner_zero_left, zero_apply]
    linarith
  simpa using add_mem_superjet h0 hφ hB

/-- The superjet at a point of `O` is part of the closed superjet. -/
theorem superjet_subset_closedSuperjet (hx : x ∈ O) : superjet O u x ⊆ closedSuperjet O u x :=
  fun _ hq ↦ subset_closure ⟨hx, rfl, hq⟩

/-- **The closed superjet through sequences.** -/
theorem mem_closedSuperjet_iff_exists_seq {q : E × (E →L[ℝ] E)} : q ∈ closedSuperjet O u x ↔
    ∃ (y : ℕ → E) (Q : ℕ → E × (E →L[ℝ] E)), (∀ n, y n ∈ O ∧ Q n ∈ superjet O u (y n)) ∧
      Tendsto y atTop (𝓝 x) ∧ Tendsto (fun n ↦ u (y n)) atTop (𝓝 (u x)) ∧
      Tendsto Q atTop (𝓝 q) := by
  rw [closedSuperjet, mem_ofPred_eq, mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨z, hz, hlim⟩
    rw [nhds_prod_eq, nhds_prod_eq, tendsto_prod_iff'] at hlim
    refine ⟨fun n ↦ (z n).1, fun n ↦ (z n).2.2, fun n ↦ ⟨(hz n).1, (hz n).2.2⟩, hlim.1, ?_,
      (tendsto_prod_iff'.1 hlim.2).2⟩
    simpa only [(hz _).2.1] using (tendsto_prod_iff'.1 hlim.2).1
  · rintro ⟨y, Q, hy, h1, h2, h3⟩
    exact ⟨fun n ↦ (y n, u (y n), Q n), fun n ↦ ⟨(hy n).1, rfl, (hy n).2⟩,
      h1.prodMk_nhds (h2.prodMk_nhds h3)⟩

/-- Adding a function which is `C²` at `x` shifts the closed superjet by the gradient and the
Hessian. -/
theorem add_mem_closedSuperjet [CompleteSpace E] (h : (p, X) ∈ closedSuperjet O u x)
    (hφ : ContDiffAt ℝ 2 φ x) :
    (p + ∇ φ x, X + fderiv ℝ (∇ φ) x) ∈ closedSuperjet O (fun y ↦ u y + φ y) x := by
  obtain ⟨y, Q, hy, h1, h2, h3⟩ := mem_closedSuperjet_iff_exists_seq.1 h
  have hgrad : ContDiffAt ℝ 1 (∇ φ) x :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp x
      (hφ.fderiv_right (m := 1) (by norm_num))
  have h4 : Tendsto (fun n ↦ Q n + (∇ φ (y n), fderiv ℝ (∇ φ) (y n))) atTop
      (𝓝 ((p, X) + (∇ φ x, fderiv ℝ (∇ φ) x))) :=
    h3.add ((hgrad.continuousAt.tendsto.comp h1).prodMk_nhds
      ((hgrad.fderiv_right (m := 0) (by norm_num)).continuousAt.tendsto.comp h1))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.eventually (hφ.eventually (by simp)))
  refine mem_closedSuperjet_iff_exists_seq.2 ⟨fun n ↦ y (n + N),
    fun n ↦ Q (n + N) + (∇ φ (y (n + N)), fderiv ℝ (∇ φ) (y (n + N))), fun n ↦ ⟨(hy _).1, ?_⟩,
    h1.comp (tendsto_add_atTop_nat N),
    (h2.add (hφ.continuousAt.tendsto.comp h1)).comp (tendsto_add_atTop_nat N),
    h4.comp (tendsto_add_atTop_nat N)⟩
  have h5 := hN (n + N) (Nat.le_add_left _ _)
  exact add_mem_superjet (hy _).2 h5.hasSecondOrderExpansionAt h5.isSymmetric_fderiv_gradient

/-- The operators in the closed superjet are symmetric. -/
theorem isSymmetric_of_mem_closedSuperjet {q : E × (E →L[ℝ] E)}
    (hq : q ∈ closedSuperjet O u x) : q.2.IsSymmetric := by
  obtain ⟨y, Q, hy, -, -, hQ⟩ := mem_closedSuperjet_iff_exists_seq.1 hq
  intro v w
  have h1 (k : E) : Tendsto (fun n ↦ (Q n).2 k) atTop (𝓝 (q.2 k)) :=
    ((ContinuousLinearMap.apply ℝ E k).continuous.tendsto _).comp
      ((continuous_snd.tendsto q).comp hQ)
  exact tendsto_nhds_unique (((h1 v).inner tendsto_const_nhds).congr fun n ↦ (hy n).2.1 v w)
    (tendsto_const_nhds.inner (h1 w))

/-! ### The sup-convolution -/

omit [InnerProductSpace ℝ E] in
/-- **The Moreau envelope is a sup-convolution with the sign turned.** -/
theorem supConvolution_neg_eq_neg_moreauEnvelope (f : E → ℝ) (y : E) :
    supConvolution univ 1 (fun z ↦ -f z) y = -moreauEnvelope f y := by
  rw [moreauEnvelope, iInf, Real.sInf_def, neg_neg, supConvolution, iSup]
  congr 1
  ext a
  simp only [mem_range, Subtype.exists, mem_univ, exists_const, Set.mem_neg]
  exact exists_congr fun z ↦ by constructor <;> intro h <;> linarith

omit [InnerProductSpace ℝ E] in
/-- **The supremum in the sup-convolution is attained** for an upper semicontinuous function on a
nonempty compact set. -/
theorem exists_supConvolution_eq (hK : IsCompact K) (hne : K.Nonempty)
    (hu : UpperSemicontinuousOn u K) (c : ℝ) (x : E) :
    ∃ z ∈ K, supConvolution K c u x = u z - c / 2 * ‖x - z‖ ^ 2 ∧
      ∀ w ∈ K, u w - c / 2 * ‖x - w‖ ^ 2 ≤ supConvolution K c u x := by
  have hcont : Continuous fun w ↦ -(c / 2 * ‖x - w‖ ^ 2) := by fun_prop
  obtain ⟨z, hz, hmax⟩ := (hu.add hcont.continuousOn.upperSemicontinuousOn).exists_isMaxOn hne hK
  have hle (w : E) (hw : w ∈ K) : u w - c / 2 * ‖x - w‖ ^ 2 ≤ u z - c / 2 * ‖x - z‖ ^ 2 := by
    simpa [sub_eq_add_neg] using hmax hw
  have : Nonempty K := hne.to_subtype
  have heq : supConvolution K c u x = u z - c / 2 * ‖x - z‖ ^ 2 :=
    le_antisymm (ciSup_le fun w ↦ hle w w.2)
      (le_ciSup (f := fun w : K ↦ u w - c / 2 * ‖x - w‖ ^ 2)
        ⟨_, forall_mem_range.2 fun w ↦ hle w w.2⟩ ⟨z, hz⟩)
  exact ⟨z, hz, heq, fun w hw ↦ heq ▸ hle w hw⟩

omit [InnerProductSpace ℝ E] in
/-- The parabolas below the sup-convolution. -/
theorem sub_le_supConvolution (hK : IsCompact K) (hu : UpperSemicontinuousOn u K) {z : E}
    (hz : z ∈ K) (x : E) : u z - c / 2 * ‖x - z‖ ^ 2 ≤ supConvolution K c u x := by
  obtain ⟨-, -, -, h⟩ := exists_supConvolution_eq hK ⟨z, hz⟩ hu c x
  exact h z hz

/-- **The sup-convolution is semiconvex**: it becomes convex after adding the parabola
`c / 2 * ‖x - x₀‖ ^ 2` around any point `x₀`. -/
theorem convexOn_supConvolution_add (hK : IsCompact K) (hne : K.Nonempty)
    (hu : UpperSemicontinuousOn u K) (c : ℝ) (x₀ : E) :
    ConvexOn ℝ univ fun x ↦ supConvolution K c u x + c / 2 * ‖x - x₀‖ ^ 2 := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  obtain ⟨z, hz, heq, -⟩ := exists_supConvolution_eq hK hne hu c (a • x + b • y)
  have h1 := mul_le_mul_of_nonneg_left (sub_le_supConvolution (c := c) hK hu hz x) ha
  have h2 := mul_le_mul_of_nonneg_left (sub_le_supConvolution (c := c) hK hu hz y) hb
  -- `‖x - x₀‖ ^ 2 - ‖x - z‖ ^ 2` is an affine function of `x`
  have key (w : E) : ‖w - x₀‖ ^ 2 - ‖w - z‖ ^ 2 =
      2 * ⟪w, z - x₀⟫ + (‖x₀‖ ^ 2 - ‖z‖ ^ 2) := by
    rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_right]
    ring
  have h3 := key (a • x + b • y)
  rw [inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial] at h3
  have h4 : u z = a * u z + b * u z := by rw [← add_mul, hab, one_mul]
  have h5 : ‖x₀‖ ^ 2 - ‖z‖ ^ 2 = a * (‖x₀‖ ^ 2 - ‖z‖ ^ 2) + b * (‖x₀‖ ^ 2 - ‖z‖ ^ 2) := by
    rw [← add_mul, hab, one_mul]
  have h6 : ‖a • x + b • y - x₀‖ ^ 2 - ‖a • x + b • y - z‖ ^ 2 =
      a * (‖x - x₀‖ ^ 2 - ‖x - z‖ ^ 2) + b * (‖y - x₀‖ ^ 2 - ‖y - z‖ ^ 2) := by
    rw [h3, key x, key y]
    linear_combination h5
  simp only [heq, smul_eq_mul]
  linear_combination h1 + h2 + h4 + c / 2 * h6

/-- **Superjets of the sup-convolution are superjets of the function.** Let `u` be upper
semicontinuous on the nonempty compact set `K`, and let `(p, X)` belong to the superjet of its
sup-convolution at `x`. Then the supremum at `x` is attained at a point `z` with `p = c • (z - x)`,
`(p, X)` belongs to the superjet of `u` at `z` relative to `K`, and `X ≥ -c`. -/
theorem exists_mem_superjet_of_mem_superjet_supConvolution [CompleteSpace E] (hK : IsCompact K)
    (hne : K.Nonempty) (hu : UpperSemicontinuousOn u K)
    (h : (p, X) ∈ superjet univ (supConvolution K c u) x) :
    ∃ z ∈ K, p = c • (z - x) ∧ supConvolution K c u x = u z - c / 2 * ‖x - z‖ ^ 2 ∧
      (p, X) ∈ superjet K u z ∧ ∀ h, -c * ‖h‖ ^ 2 ≤ ⟪X h, h⟫ := by
  obtain ⟨z, hz, heq, -⟩ := exists_supConvolution_eq hK hne hu c x
  have hbelow (ε : ℝ) (hε : 0 < ε) : c • (z - x) = p ∧ ∀ h, -c * ‖h‖ ^ 2 ≤
      ⟪X h, h⟫ + 2 * ε * ‖h‖ ^ 2 := by
    have hpar : HasSecondOrderExpansionAt _ (c • (z - x)) (-c • (1 : E →L[ℝ] E)) x :=
      hasSecondOrderExpansionAt_quadratic (p := 0) (z := z)
        (LinearMap.IsSymmetric.id.smul rfl) (u z)
        (by simp [← smul_neg])
    have hquad : HasSecondOrderExpansionAt _ p (X + (2 * ε) • (1 : E →L[ℝ] E)) x :=
      hasSecondOrderExpansionAt_quadratic (p := p) (z := x)
        (h.1.add (LinearMap.IsSymmetric.id.smul rfl))
        (supConvolution K c u x) (by simp)
    have h1 := hpar.eq_and_inner_le hquad ?_
    · refine ⟨h1.1, fun k ↦ ?_⟩
      simpa [inner_smul_left, inner_add_left] using h1.2 k
    · have h2 := h.2 ε hε
      rw [nhdsWithin_univ] at h2
      filter_upwards [h2] with y hy
      have h3 := sub_le_supConvolution (c := c) hK hu hz y
      simp only [inner_zero_left, smul_apply, one_apply_eq_self, inner_smul_left, conj_trivial,
        real_inner_self_eq_norm_sq, add_apply, inner_add_left, sub_self, map_zero,
        inner_zero_right] at hy ⊢
      rw [heq] at hy ⊢
      linarith
  refine ⟨z, hz, (hbelow 1 one_pos).1.symm, heq, ⟨h.1, fun ε hε ↦ ?_⟩, fun k ↦ ?_⟩
  · have hlim : Tendsto (fun y ↦ x + (y - z)) (𝓝[K] z) (𝓝 x) :=
      (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
    have h1 := h.2 ε hε
    rw [nhdsWithin_univ] at h1
    filter_upwards [hlim.eventually h1, self_mem_nhdsWithin] with y hy hyK
    have h2 := sub_le_supConvolution (c := c) hK hu hyK (x + (y - z))
    rw [show x + (y - z) - y = x - z by abel] at h2
    rw [add_sub_cancel_left, heq] at hy
    linarith
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h1 := (hbelow (ε / (2 * (‖k‖ ^ 2 + 1))) (by positivity)).2 k
    refine h1.trans ?_
    gcongr
    calc 2 * (ε / (2 * (‖k‖ ^ 2 + 1))) * ‖k‖ ^ 2 = ε * (‖k‖ ^ 2 / (‖k‖ ^ 2 + 1)) := by field_simp
      _ ≤ ε * 1 := by
          gcongr
          exact (div_le_one (by positivity)).2 (by linarith)
      _ = ε := mul_one ε

end MathFinLib
