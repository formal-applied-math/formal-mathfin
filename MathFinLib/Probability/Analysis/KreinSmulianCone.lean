/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.Topology.Algebra.Module.Spaces.WeakBilin
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Krein–Šmulian for convex cones

Suppose a normed space `E` is paired with a real Banach space `F` and every
continuous functional on `F` has a representative in `E` of no greater norm.
If the unit slice of a convex cone in `E` is weak-star closed, the whole cone
is weak-star closed.

Write `D a` for the vectors of `F` giving evaluations at most `a` on the unit
slice. Separation on `F` shows that a vector in `D a` can be approximated to
within any distance greater than `a` by a vector in `D b` for arbitrarily small
positive `b`. Iteration with summable errors gives a true polar vector. The
proof also yields the conclusion from the weaker hypothesis that the unit slice
separates all points outside the cone.

## Main definitions

* `WeakBilin.slicePolar` tests a vector on the unit slice of a set at a given threshold.

## Main results

* `WeakBilin.isClosed_of_unitSlice_separation` turns separation on the unit slice into a
  separation theorem on the cone.
* `WeakBilin.isClosed_of_isClosed_unitSlice` gives weak closedness from the unit slice.

## References

* [F. Delbaen, *Monetary Utility Functions*][Delbaen2011], Section 2.6

## Tags

weak topology, polar cone, Krein–Šmulian, MSC 46E30
-/

@[expose] public section

open Filter Metric Set
open scoped Topology

namespace WeakBilin

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (K : Set E)

/-- The polar inequality at level `a` imposed only on points of norm at most one. -/
def slicePolar (a : ℝ) : Set F :=
  {z | ∀ x ∈ K, ‖x‖ ≤ 1 → B x z ≤ a}

lemma convex_slicePolar (a : ℝ) : Convex ℝ (slicePolar B K a) := by
  intro z hz y hy s t hs ht hst x hx hx'
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  calc
    _ ≤ s * a + t * a := add_le_add (mul_le_mul_of_nonneg_left (hz x hx hx') hs)
      (mul_le_mul_of_nonneg_left (hy x hx hx') ht)
    _ = a := by rw [← add_mul, hst, one_mul]

lemma smul_slicePolar {a c : ℝ} (hc : 0 ≤ c) {z : F} (hz : z ∈ slicePolar B K a) :
    c • z ∈ slicePolar B K (c * a) := by
  intro x hx hx'
  rw [map_smul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hz x hx hx') hc

lemma norm_lower_of_ball (G : F →L[ℝ] ℝ) (z : F) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ y ∈ ball z δ, 0 < G y) : δ * ‖G‖ ≤ G z := by
  by_contra! hn
  obtain ⟨y, hy, hy'⟩ := G.exists_lt_apply_of_lt_opNorm
    ((div_lt_iff₀ hδ).mpr (by rwa [mul_comm]))
  have hd : ‖δ • y‖ < δ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
    exact mul_lt_of_lt_one_right hδ hy
  have hp := h (z + δ • y) (by simpa [mem_ball, dist_eq_norm] using hd)
  have hm := h (z - δ • y) (by simpa [mem_ball, dist_eq_norm] using hd)
  rw [map_add, map_smul, smul_eq_mul] at hp
  rw [map_sub, map_smul, smul_eq_mul] at hm
  rw [Real.norm_eq_abs, div_lt_iff₀ hδ, mul_comm] at hy'
  rcases le_total 0 (G y) with ht | ht
  · rw [abs_of_nonneg ht] at hy'
    linarith
  · rw [abs_of_nonpos ht] at hy'
    linarith

variable (rep : ∀ G : F →L[ℝ] ℝ, ∃ x : E, ‖x‖ ≤ ‖G‖ ∧ ∀ z, B x z = G z)
    (cone : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K)
    (sep : ∀ x ∉ K, ∃ z ∈ slicePolar B K 1, 1 < B x z)

include cone sep in
lemma mem_of_bounded_on_slicePolar {x : E} {b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r)
    (h : ∀ z ∈ slicePolar B K b, B x z ≤ r) : x ∈ K := by
  by_contra hx
  let c := b / (r + 1)
  have hc : 0 < c := by unfold c; positivity
  have hn : c • x ∉ K := fun hcx ↦ hx (by
    simpa [hc.ne'] using cone c⁻¹ (by positivity) _ hcx)
  obtain ⟨z, hz, hz'⟩ := sep _ hn
  have hu := h (b • z) (by simpa using smul_slicePolar B K hb.le hz)
  rw [map_smul, smul_eq_mul] at hu
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at hz'
  unfold c at hz'
  rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity : 0 < r + 1)] at hz'
  linarith

include rep cone sep in
lemma approx_slicePolar {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hδ : a < δ)
    {z : F} (hz : z ∈ slicePolar B K a) :
    ∃ w ∈ slicePolar B K b, dist z w < δ := by
  have hδ' := ha.trans_lt hδ
  by_contra! hn
  have hd : Disjoint (ball z δ) (slicePolar B K b) := by
    refine disjoint_left.mpr fun w hw hw' ↦ (hn w hw').not_gt ?_
    rwa [dist_comm, ← mem_ball]
  obtain ⟨L, r, hl, hu⟩ := geometric_hahn_banach_open (convex_ball z δ)
    isOpen_ball (convex_slicePolar B K b) hd
  have hr : r ≤ 0 := by
    have h0 : (0 : F) ∈ slicePolar B K b := fun _ _ _ ↦ by simpa using hb.le
    simpa using hu 0 h0
  let G : F →L[ℝ] ℝ := -L
  obtain ⟨x, hx, he⟩ := rep G
  have hK : x ∈ K := by
    apply mem_of_bounded_on_slicePolar B K cone sep hb (neg_nonneg.mpr hr)
    intro w hw
    rw [he]
    exact neg_le_neg (hu w hw)
  have hp : ∀ y ∈ ball z δ, 0 < G y :=
    fun y hy ↦ neg_pos.mpr ((hl y hy).trans_le hr)
  have hg : 0 < ‖G‖ := norm_pos_iff.mpr fun h ↦ by
    exact (hp z (mem_ball_self hδ')).ne' (congrArg (fun f : F →L[ℝ] ℝ ↦ f z) h)
  have hi : ‖‖G‖⁻¹ • x‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < ‖G‖⁻¹)]
    exact (inv_mul_le_iff₀ hg).mpr (by simpa using hx)
  have h := hz _ (cone ‖G‖⁻¹ (by positivity) _ hK) hi
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, he, inv_mul_le_iff₀ hg] at h
  have hlow := norm_lower_of_ball G z hδ' hp
  exact (mul_lt_mul_of_pos_right hδ hg).not_ge
    (hlow.trans (h.trans_eq (mul_comm _ _)))

variable [CompleteSpace F] (ev : ∀ x, Continuous (B x))

include rep cone sep ev in
lemma polar_near {z : F} (hz : z ∈ slicePolar B K 1) :
    ∃ w ∈ slicePolar B K 0, dist z w ≤ 4 := by
  let U (n : ℕ) := slicePolar B K (1 / 2 ^ n)
  have step (n : ℕ) (v : U n) :
      ∃ u : U (n + 1), dist v.val u.val ≤ 4 / 2 / 2 ^ n := by
    obtain ⟨u, hu, hd⟩ := approx_slicePolar B K rep cone sep
      (a := 1 / 2 ^ n) (b := 1 / 2 ^ (n + 1)) (δ := 4 / 2 / 2 ^ n)
      (by positivity) (by positivity) (div_lt_div_of_pos_right (by norm_num) (by positivity))
      v.property
    exact ⟨⟨u, hu⟩, hd.le⟩
  choose next hn using step
  let seq : (n : ℕ) → U n :=
    Nat.rec (motive := fun n ↦ ↥(U n)) ⟨z, by simpa [U] using hz⟩ next
  let v (n : ℕ) := (seq n).val
  have hd (n : ℕ) : dist (v n) (v (n + 1)) ≤ 4 / 2 / 2 ^ n := hn n (seq n)
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two hd)
  refine ⟨w, ?_, dist_le_of_le_geometric_two_of_tendsto₀ hd hw⟩
  intro y hy hny
  have hlim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / 2 ^ n) atTop (𝓝 0) := by
    simpa only [one_div, inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  exact le_of_tendsto_of_tendsto' (((ev y).tendsto w).comp hw) hlim
    fun n ↦ (seq n).property y hy hny

/-- If the unit slice of a cone separates points outside the cone and the paired
space is a Banach predual, there is a genuine polar vector strictly separating
each exterior point from the whole cone. -/
theorem exists_separator_of_unitSlice
    (hrep : ∀ G : F →L[ℝ] ℝ, ∃ x : E, ‖x‖ ≤ ‖G‖ ∧ ∀ z, B x z = G z)
    (hcone : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K)
    (hsep : ∀ x ∉ K, ∃ z : F, (∀ y ∈ K, ‖y‖ ≤ 1 → B y z ≤ 1) ∧ 1 < B x z)
    (hev : ∀ x, Continuous (B x)) {x : E} (hx : x ∉ K) :
    ∃ w : F, (∀ y ∈ K, B y w ≤ 0) ∧ 0 < B x w := by
  let L : F →L[ℝ] ℝ := ⟨B x, hev x⟩
  let r := 4 * ‖L‖ + 1
  have hr : 0 < r := by unfold r; positivity
  have hn : r⁻¹ • x ∉ K := fun h ↦ hx (by simpa [hr.ne'] using hcone r hr.le _ h)
  obtain ⟨z, hz, h⟩ := hsep _ hn
  obtain ⟨w, hw, hd⟩ := polar_near B K hrep hcone hsep hev hz
  refine ⟨w, fun y hy ↦ ?_, ?_⟩
  · have hp : 0 < ‖y‖ + 1 := by positivity
    have hny : ‖(‖y‖ + 1)⁻¹ • y‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_le_iff₀ hp,
        mul_one]
      exact le_of_lt (lt_add_one _)
    have hu := hw _ (hcone _ (inv_pos.mpr hp).le y hy) hny
    rwa [map_smul, LinearMap.smul_apply, smul_eq_mul, inv_mul_le_iff₀ hp, mul_zero] at hu
  · rw [map_smul, LinearMap.smul_apply, smul_eq_mul, lt_inv_mul_iff₀ hr, mul_one] at h
    rw [dist_eq_norm] at hd
    have hl : B x (z - w) ≤ ‖L‖ * 4 :=
      (le_abs_self (L (z - w))).trans (L.le_opNorm_of_le hd)
    rw [map_sub] at hl
    unfold r at h
    linarith

/-- The separation condition on the unit slice suffices for weak-star closedness. -/
theorem isClosed_of_unitSlice_separation
    (hrep : ∀ G : F →L[ℝ] ℝ, ∃ x : E, ‖x‖ ≤ ‖G‖ ∧ ∀ z, B x z = G z)
    (hcone : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K)
    (hsep : ∀ x ∉ K, ∃ z : F, (∀ y ∈ K, ‖y‖ ≤ 1 → B y z ≤ 1) ∧ 1 < B x z)
    (hev : ∀ x, Continuous (B x)) :
    @IsClosed (WeakBilin B) _ K := by
  let C : Set (WeakBilin B) := K
  change IsClosed C
  apply isClosed_of_closure_subset
  intro x hx
  by_contra hn
  obtain ⟨w, hw, hp⟩ := exists_separator_of_unitSlice B K hrep hcone hsep hev hn
  have hc : IsClosed {y : WeakBilin B | B y w ≤ 0} :=
    isClosed_le (WeakBilin.eval_continuous _ w) continuous_const
  exact hp.not_ge (closure_minimal (s := C) (fun y hy ↦ hw y hy) hc hx)

/-- **Krein–Šmulian for a convex cone.** In a Banach dual, weak-star closedness
of the unit slice implies weak-star closedness of the whole cone. -/
theorem isClosed_of_isClosed_unitSlice
    (hrep : ∀ G : F →L[ℝ] ℝ, ∃ x : E, ‖x‖ ≤ ‖G‖ ∧ ∀ z, B x z = G z)
    (hcone : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K) (h0 : 0 ∈ K)
    (hc : Convex ℝ K) (hev : ∀ x, Continuous (B x))
    (hs : @IsClosed (WeakBilin B) _ (K ∩ @closedBall E _ 0 1)) :
    @IsClosed (WeakBilin B) _ K := by
  refine isClosed_of_unitSlice_separation B K hrep hcone ?_ hev
  intro x hx
  let S : Set (WeakBilin B) := K ∩ @closedBall E _ 0 1
  have hS : Convex ℝ S := hc.inter (convex_closedBall _ _)
  have hnx : x ∉ S := fun h ↦ hx h.1
  obtain ⟨L, a, hL, ha⟩ := geometric_hahn_banach_closed_point hS hs hnx
  obtain ⟨z, rfl⟩ := LinearMap.dualEmbedding_surjective B L
  have ha' : 0 < a := by
    have hz : (0 : E) ∈ closedBall (0 : E) 1 := mem_closedBall_self zero_le_one
    simpa using hL 0 ⟨h0, hz⟩
  refine ⟨a⁻¹ • z, fun y hy hny ↦ ?_, ?_⟩
  · rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ ha', mul_one]
    exact (hL y ⟨hy, mem_closedBall_zero_iff.mpr hny⟩).le
  · rw [map_smul, smul_eq_mul, lt_inv_mul_iff₀ ha', mul_one]
    exact ha

end WeakBilin
