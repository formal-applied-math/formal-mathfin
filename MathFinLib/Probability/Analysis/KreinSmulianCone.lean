/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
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
# Krein–Šmulian for convex cones and convex sets

Suppose a normed space `E` is paired with a real Banach space `F` and every
continuous functional on `F` has a representative in `E` of no greater norm.
If the unit slice of a convex cone in `E` is weak-star closed, the whole cone
is weak-star closed. A convex set is weak-star closed as soon as its intersection
with every closed ball around zero is.

Write `D a` for the vectors of `F` giving evaluations at most `a` on the unit
slice. Separation on `F` shows that a vector in `D a` can be approximated to
within any distance greater than `a` by a vector in `D b` for arbitrarily small
positive `b`. Iteration with summable errors gives a true polar vector. The
proof also yields the conclusion from the weaker hypothesis that the unit slice
separates all points outside the cone.

For a convex set `K` containing zero, the pairs `(x, s)` with `s ≥ 0` and `t x ∈ K` whenever
`t ≥ 0` and `t s < 1` form a convex cone in `E × ℝ`. The bounded parts of `K` control the unit slice
of this cone, so the cone is weakly closed if they are, and then `K` is its section at height one. A
translation removes the assumption that zero belongs to `K`.

## Main definitions

* `WeakBilin.slicePolar` tests a vector on the unit slice of a set at a given threshold.

## Main results

* `WeakBilin.exists_lt_of_notMem_closure` separates a point from a convex set whose weak closure
  does not contain it.
* `WeakBilin.isClosed_of_unitSlice_separation` turns separation on the unit slice into a
  separation theorem on the cone.
* `WeakBilin.isClosed_of_isClosed_unitSlice` gives weak closedness from the unit slice.
* `WeakBilin.continuous_of_forall_eval_eq` tests continuity between two weak topologies.
* `WeakBilin.isClosed_iff_closure_inter_closedBall_subset` is the Krein–Šmulian theorem for convex
  sets: a convex set is weakly closed exactly when the weak closures of its bounded parts stay
  inside it.

## References

* [F. Delbaen, *Monetary Utility Functions*][Delbaen2011], Section 2.6

## Tags

weak topology, polar cone, convex set, Krein–Šmulian, homogenization, MSC 46E30
-/

@[expose] public section

open Filter Metric Set
open scoped Topology

namespace WeakBilin

/-- **Separation in a weak topology.** A point outside the weak closure of a convex set is
strictly separated from the set by an element of the paired space. -/
theorem exists_lt_of_notMem_closure {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {C : Set E} (hc : Convex ℝ C) {x : E}
    (hx : x ∉ @closure (WeakBilin B) _ C) :
    ∃ (z : F) (a : ℝ), (∀ y ∈ C, B y z < a) ∧ a < B x z := by
  let C' : Set (WeakBilin B) := C
  have hC : Convex ℝ C' := hc
  obtain ⟨l, a, hl, hla⟩ := geometric_hahn_banach_closed_point (E := WeakBilin B)
    hC.closure isClosed_closure hx
  obtain ⟨z, rfl⟩ := LinearMap.dualEmbedding_surjective B l
  exact ⟨z, a, fun y hy ↦ hl y (subset_closure hy), hla⟩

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

/-- A convex cone is weakly closed if the weak closure of its unit slice stays inside it. -/
theorem isClosed_of_closure_unitSlice_subset
    (hrep : ∀ G : F →L[ℝ] ℝ, ∃ x : E, ‖x‖ ≤ ‖G‖ ∧ ∀ z, B x z = G z)
    (hcone : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K) (h0 : 0 ∈ K)
    (hc : Convex ℝ K) (hev : ∀ x, Continuous (B x))
    (hs : @closure (WeakBilin B) _ (K ∩ @closedBall E _ 0 1) ⊆ K) :
    @IsClosed (WeakBilin B) _ K := by
  refine isClosed_of_unitSlice_separation B K hrep hcone (fun x hx ↦ ?_) hev
  obtain ⟨z, a, hz, ha⟩ := exists_lt_of_notMem_closure B
    (hc.inter (convex_closedBall 0 1)) (fun h ↦ hx (hs h))
  have ha' : 0 < a := by simpa using hz 0 ⟨h0, mem_closedBall_self zero_le_one⟩
  refine ⟨a⁻¹ • z, fun y hy hny ↦ ?_, ?_⟩
  · rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ ha', mul_one]
    exact (hz y ⟨hy, mem_closedBall_zero_iff.mpr hny⟩).le
  · rw [map_smul, smul_eq_mul, lt_inv_mul_iff₀ ha', mul_one]
    exact ha

/-- **Krein–Šmulian for a convex cone.** In a Banach dual, weak-star closedness
of the unit slice implies weak-star closedness of the whole cone. -/
theorem isClosed_of_isClosed_unitSlice
    (hrep : ∀ G : F →L[ℝ] ℝ, ∃ x : E, ‖x‖ ≤ ‖G‖ ∧ ∀ z, B x z = G z)
    (hcone : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K) (h0 : 0 ∈ K)
    (hc : Convex ℝ K) (hev : ∀ x, Continuous (B x))
    (hs : @IsClosed (WeakBilin B) _ (K ∩ @closedBall E _ 0 1)) :
    @IsClosed (WeakBilin B) _ K :=
  isClosed_of_closure_unitSlice_subset B K hrep hcone h0 hc hev
    ((@IsClosed.closure_eq (WeakBilin B) _ _ hs).subset.trans inter_subset_left)

/-! ### Convex sets -/

/-- The homogenization of a set `K` consists of the pairs `(x, s)` with `s ≥ 0` and `t x ∈ K` for
every `t ≥ 0` with `t s < 1`. At `s = 0` these are the directions `x` with `t x ∈ K` for all
`t ≥ 0`. -/
private def homogenization : Set (E × ℝ) :=
  {p | 0 ≤ p.2 ∧ ∀ t : ℝ, 0 ≤ t → t * p.2 < 1 → t • p.1 ∈ K}

variable {K}

private lemma smul_mem_homogenization {c : ℝ} (hc : 0 ≤ c) {p : E × ℝ}
    (hp : p ∈ homogenization K) : c • p ∈ homogenization K := by
  refine ⟨mul_nonneg hc hp.1, fun t ht hts ↦ ?_⟩
  rw [Prod.smul_fst, smul_smul]
  exact hp.2 _ (mul_nonneg ht hc) (by simpa [mul_assoc] using hts)

private lemma convex_homogenization (hK : Convex ℝ K) : Convex ℝ (homogenization K) := by
  intro p hp q hq a b ha hb _
  replace hp := smul_mem_homogenization ha hp
  replace hq := smul_mem_homogenization hb hq
  generalize a • p = p at hp
  generalize b • q = q at hq
  refine ⟨add_nonneg hp.1 hq.1, fun t ht hts ↦ ?_⟩
  rw [Prod.snd_add, mul_add] at hts
  -- split `1` into two weights exceeding `t` times the two heights
  let δ := (1 - (t * p.2 + t * q.2)) / 2
  have hδ : 0 < δ := by unfold δ; linarith
  have hp0 : 0 ≤ t * p.2 := mul_nonneg ht hp.1
  have hq0 : 0 ≤ t * q.2 := mul_nonneg ht hq.1
  have hu : 0 < t * p.2 + δ := by positivity
  have hv : 0 < t * q.2 + δ := by positivity
  have h := hK (hp.2 (t / (t * p.2 + δ)) (by positivity)
      (by rw [div_mul_eq_mul_div, div_lt_one hu]; linarith))
    (hq.2 (t / (t * q.2 + δ)) (by positivity)
      (by rw [div_mul_eq_mul_div, div_lt_one hv]; linarith)) hu.le hv.le (by unfold δ; ring)
  rwa [smul_smul, smul_smul, mul_div_cancel₀ _ hu.ne', mul_div_cancel₀ _ hv.ne', ← smul_add] at h

/-- A map between weak topologies is continuous if every test of its values is a test of the
argument up to a constant. -/
lemma continuous_of_forall_eval_eq {E F E' F' : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [AddCommGroup E'] [Module ℝ E'] [AddCommGroup F'] [Module ℝ F']
    (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (B' : E' →ₗ[ℝ] F' →ₗ[ℝ] ℝ) {f : E → E'}
    (hf : ∀ z', ∃ z c, ∀ x, B' (f x) z' = B x z + c) :
    @Continuous (WeakBilin B) (WeakBilin B') _ _ f := by
  refine continuous_of_continuous_eval (α := WeakBilin B) B' fun z' ↦ ?_
  obtain ⟨z, c, h⟩ := hf z'
  exact ((eval_continuous B z).add continuous_const).congr fun x ↦ (h x).symm

/-- The pairing of `E × ℝ` with `F × ℝ`. -/
private noncomputable def prodPairing : (E × ℝ) →ₗ[ℝ] (F × ℝ) →ₗ[ℝ] ℝ :=
  B.compl₁₂ (LinearMap.fst ℝ E ℝ) (LinearMap.fst ℝ F ℝ) +
    (LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.snd ℝ E ℝ) (LinearMap.snd ℝ F ℝ)

omit [CompleteSpace F] in
private lemma prodPairing_apply (p : E × ℝ) (q : F × ℝ) :
    prodPairing B p q = B p.1 q.1 + p.2 * q.2 := rfl

/-- The homogenization of a convex set containing zero is weakly closed if the weak closures of the
bounded parts of the set stay inside it. -/
private lemma isClosed_homogenization
    (hrep : ∀ G : F →L[ℝ] ℝ, ∃ x : E, ‖x‖ ≤ ‖G‖ ∧ ∀ z, B x z = G z)
    (h0 : 0 ∈ K) (hc : Convex ℝ K) (hev : ∀ x, Continuous (B x))
    (hs : ∀ r : ℝ, @closure (WeakBilin B) _ (K ∩ @closedBall E _ 0 r) ⊆ K) :
    @IsClosed (WeakBilin (prodPairing B)) _ (homogenization K) := by
  let B' := prodPairing B
  refine isClosed_of_closure_unitSlice_subset B' _ (fun G ↦ ?_)
    (fun c hc p hp ↦ smul_mem_homogenization hc hp) ⟨le_rfl, fun t _ _ ↦ by simpa using h0⟩
    (convex_homogenization hc)
    (fun p ↦ ((hev p.1).comp continuous_fst).add (continuous_const.mul continuous_snd)) ?_
  · obtain ⟨x, hx, he⟩ := hrep (G.comp (ContinuousLinearMap.inl ℝ F ℝ))
    refine ⟨(x, G (0, 1)), max_le (hx.trans ?_) ?_, fun q ↦ ?_⟩
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg G) fun z ↦ ?_
      exact (G.le_opNorm _).trans_eq (by simp [Prod.norm_def])
    · exact (G.le_opNorm _).trans_eq (by simp [Prod.norm_def])
    · rw [prodPairing_apply, he, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
        mul_comm, ← smul_eq_mul, ← map_smul, ← map_add]
      simp
  · intro p hp
    have hsnd : @Continuous (WeakBilin B') ℝ _ _ Prod.snd :=
      (eval_continuous B' ((0 : F), (1 : ℝ))).congr fun q ↦
        (prodPairing_apply B q (0, 1)).trans (by simp)
    refine ⟨?_, fun t ht hts ↦ ?_⟩
    · have hpos : @IsClosed (WeakBilin B') _ {q : E × ℝ | 0 ≤ q.2} :=
        isClosed_le (α := ℝ) continuous_const hsnd
      exact closure_minimal (X := WeakBilin B') (fun q (hq : q ∈ homogenization K ∩ _) ↦ hq.1.1)
        hpos hp
    · have hφ : @Continuous (WeakBilin B') (WeakBilin B) _ _ fun q : E × ℝ ↦ t • q.1 :=
        continuous_of_forall_eval_eq B' B fun z ↦ ⟨(t • z, 0), 0, fun q ↦ by
          simp [B', prodPairing_apply]⟩
      have hU : @IsOpen (WeakBilin B') _ {q : E × ℝ | t * q.2 < 1} :=
        isOpen_lt (α := ℝ) (continuous_const.mul hsnd) continuous_const
      have hp' : p ∈ @closure (WeakBilin B') _
          ({q : E × ℝ | t * q.2 < 1} ∩ (homogenization K ∩ @closedBall (E × ℝ) _ 0 1)) :=
        IsOpen.inter_closure (X := WeakBilin B') hU ⟨hts, hp⟩
      refine hs t (map_mem_closure (X := WeakBilin B') (Y := WeakBilin B) hφ hp' fun q hq ↦
        ⟨hq.2.1.2 t ht hq.1, mem_closedBall_zero_iff.mpr ?_⟩)
      rw [norm_smul, Real.norm_of_nonneg ht]
      exact mul_le_of_le_one_right ht
        ((norm_fst_le _).trans (mem_closedBall_zero_iff.mp hq.2.2))

omit [CompleteSpace F] in
/-- A convex set containing zero is the section of its homogenization at height one if the weak
closures of its bounded parts stay inside it. -/
private lemma preimage_homogenization (h0 : 0 ∈ K) (hc : Convex ℝ K)
    (hs : ∀ r : ℝ, @closure (WeakBilin B) _ (K ∩ @closedBall E _ 0 r) ⊆ K) :
    (fun x : E ↦ (x, (1 : ℝ))) ⁻¹' homogenization K = K := by
  ext x
  refine ⟨fun hx ↦ hs ‖x‖ ?_, fun hx ↦ ⟨zero_le_one, fun t ht hts ↦ ?_⟩⟩
  · have hψ : @Continuous ℝ (WeakBilin B) _ _ fun t ↦ t • x :=
      continuous_of_continuous_eval B fun z ↦
        (continuous_id.mul (continuous_const (y := B x z))).congr fun t ↦ by simp
    have h1 : (1 : ℝ) ∈ closure (Ico (0 : ℝ) 1) := by
      rw [closure_Ico zero_ne_one]
      exact right_mem_Icc.mpr zero_le_one
    have hmem (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : t • x ∈ K ∩ closedBall (0 : E) ‖x‖ := by
      refine ⟨hx.2 t ht.1 (by simpa using ht.2), mem_closedBall_zero_iff.mpr ?_⟩
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
    have h : (1 : ℝ) • x ∈ @closure (WeakBilin B) _ (K ∩ @closedBall E _ 0 ‖x‖) :=
      map_mem_closure (Y := WeakBilin B) (f := fun t : ℝ ↦ t • x) hψ h1 hmem
    rwa [one_smul] at h
  · exact hc.smul_mem_of_zero_mem h0 hx ⟨ht, by simpa using hts.le⟩

/-- **Krein–Šmulian for a convex set.** Suppose that the elements of `E` act continuously on the
Banach space `F` and that every continuous functional on `F` has a representative in `E` of no
greater norm. A convex set in `E` is weakly closed exactly when the weak closure of its intersection
with each closed ball around zero stays inside the set. In particular it is weakly closed if all
these intersections are. -/
theorem isClosed_iff_closure_inter_closedBall_subset
    (hrep : ∀ G : F →L[ℝ] ℝ, ∃ x : E, ‖x‖ ≤ ‖G‖ ∧ ∀ z, B x z = G z)
    (hc : Convex ℝ K) (hev : ∀ x, Continuous (B x)) :
    @IsClosed (WeakBilin B) _ K ↔
      ∀ r : ℝ, @closure (WeakBilin B) _ (K ∩ @closedBall E _ 0 r) ⊆ K := by
  refine ⟨fun h r ↦ closure_minimal (X := WeakBilin B) inter_subset_left h, fun hs ↦ ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact isClosed_empty (X := WeakBilin B)
  have htrans (b : E) : @Continuous (WeakBilin B) (WeakBilin B) _ _ fun x : E ↦ x + b :=
    continuous_of_forall_eval_eq B B fun z ↦ ⟨z, B b z, fun x ↦ by simp⟩
  have hι : @Continuous (WeakBilin B) (WeakBilin (prodPairing B)) _ _ fun x : E ↦ (x, (1 : ℝ)) :=
    continuous_of_forall_eval_eq B _ fun q ↦ ⟨q.1, 1 * q.2, fun x ↦ prodPairing_apply B (x, 1) q⟩
  have h0 : (0 : E) ∈ {x : E | x + a ∈ K} := by simpa using ha
  have hcT : Convex ℝ {x : E | x + a ∈ K} :=
    hc.affine_preimage (AffineMap.id ℝ E + AffineMap.const ℝ E a)
  have hsT (r : ℝ) : @closure (WeakBilin B) _ ({x : E | x + a ∈ K} ∩ @closedBall E _ 0 r) ⊆
      {x : E | x + a ∈ K} := fun x hx ↦ by
    refine hs (r + ‖a‖) (map_mem_closure (X := WeakBilin B) (Y := WeakBilin B)
      (f := fun y : E ↦ y + a) (htrans a) hx
      fun y hy ↦ ⟨hy.1, mem_closedBall_zero_iff.mpr ?_⟩)
    exact (norm_add_le _ _).trans (add_le_add (mem_closedBall_zero_iff.mp hy.2) le_rfl)
  have hT : @IsClosed (WeakBilin B) _ {x : E | x + a ∈ K} :=
    (congrArg (@IsClosed (WeakBilin B) _) (preimage_homogenization B h0 hcT hsT)).mp
      (IsClosed.preimage (X := WeakBilin B) (Y := WeakBilin (prodPairing B)) hι
        (isClosed_homogenization B hrep h0 hcT hev hsT))
  have he : K = (fun x : E ↦ x + -a) ⁻¹' {x : E | x + a ∈ K} := by
    ext x
    simp
  rw [he]
  exact IsClosed.preimage (X := WeakBilin B) (Y := WeakBilin B) (htrans (-a)) hT

end WeakBilin
