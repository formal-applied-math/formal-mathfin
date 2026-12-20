/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Analysis.BoundedConvergenceCone

/-!
# Fatou closure of a cone with free disposal

Starting from `C`, repeatedly take almost sure limits with a common lower bound.
Each step may use earlier limits. The inductive definition gives the least set
closed under this rule, allowing any well-founded iteration. Every member is
itself essentially bounded. A sequence need not have a common upper bound.

For a convex cone closed downwards, this closure coincides with the weak-star
closure. In the forward direction truncate at the essential upper bound of the
limit. In the reverse direction, the inductive closure inherits addition and
nonnegative scaling. It is weak-star closed by the unit-slice argument.

## Main definitions

* `Lp.FatouClosure` closes a set under almost sure limits with a common lower bound, allowing
  repeated applications of the limit rule.

## Main results

* `Lp.FatouClosure.iff_mem_weakStarClosure` identifies this closure with weak-star closure
  for a convex cone admitting free disposal.

## References

* [F. Delbaen, *Monetary Utility Functions*][Delbaen2011], Section 2.6

## Tags

Fatou closure, lower set, weak-star topology, MSC 46E30, JEL G13
-/

@[expose] public section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  {C : Set (Lp ℝ ∞ P)} {x y f : Lp ℝ ∞ P}

/-- The least class of bounded random variables containing `C` and closed under
almost sure limits of sequences with a common lower bound. -/
inductive Lp.FatouClosure (C : Set (Lp ℝ ∞ P)) : Lp ℝ ∞ P → Prop where
  | base {x : Lp ℝ ∞ P} (hx : x ∈ C) : FatouClosure C x
  | limit {u : ℕ → Lp ℝ ∞ P} {f : Lp ℝ ∞ P} {b : ℝ}
      (hu : ∀ n, FatouClosure C (u n)) (hb : ∀ n, ∀ᵐ ω ∂P, b ≤ u n ω)
      (ht : ∀ᵐ ω ∂P, Tendsto (fun n ↦ u n ω) atTop (𝓝 (f ω))) : FatouClosure C f

namespace Lp.FatouClosure

lemma limit_add {u : ℕ → Lp ℝ ∞ P} {b : ℝ}
    (hb : ∀ n, ∀ᵐ ω ∂P, b ≤ u n ω)
    (ht : ∀ᵐ ω ∂P, Tendsto (fun n ↦ u n ω) atTop (𝓝 (f ω)))
    (hu : ∀ n, FatouClosure C (u n + y)) : FatouClosure C (f + y) := by
  refine limit (u := fun n ↦ u n + y) (b := b - ‖y‖) hu ?_ ?_
  · intro n
    filter_upwards [hb n, ae_le_norm_top y, Lp.coeFn_add (u n) y] with ω hn hy he
    rw [he, Pi.add_apply, sub_eq_add_neg]
    exact add_le_add hn (abs_le.mp hy).1
  · filter_upwards [ht, Lp.coeFn_add f y, ae_all_iff.mpr fun n ↦ Lp.coeFn_add (u n) y]
      with ω hω he ha
    simp only [ha, he, Pi.add_apply]
    exact hω.add tendsto_const_nhds

/-- Fatou closure preserves addition. -/
lemma add (hc : ∀ i ∈ C, ∀ j ∈ C, i + j ∈ C)
    (hx : FatouClosure C x) (hy : FatouClosure C y) : FatouClosure C (x + y) := by
  induction hx with
  | base hx =>
    rw [add_comm]
    induction hy with
    | base hy => exact base (hc _ hy _ hx)
    | limit _ hb ht ih => exact limit_add hb ht ih
  | limit _ hb ht ih => exact limit_add hb ht ih

/-- Fatou closure preserves nonnegative scaling. -/
lemma smul (hc : ∀ c : ℝ, 0 ≤ c → ∀ i ∈ C, c • i ∈ C)
    {c : ℝ} (hp : 0 ≤ c) (hx : FatouClosure C x) : FatouClosure C (c • x) := by
  induction hx with
  | base hx => exact base (hc c hp _ hx)
  | @limit u f b _ hb ht ih =>
    refine limit (u := fun n ↦ c • u n) (b := c * b) ih ?_ ?_
    · intro n
      filter_upwards [hb n, Lp.coeFn_smul c (u n)] with ω hn he
      rw [he, Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left hn hp
    · filter_upwards [ht, Lp.coeFn_smul c f, ae_all_iff.mpr fun n ↦ Lp.coeFn_smul c (u n)]
        with ω hω he ha
      simp only [ha, he, Pi.smul_apply, smul_eq_mul]
      exact tendsto_const_nhds.mul hω

lemma lower_weakStarClosure (hd : IsLowerSet C) :
    IsLowerSet (Lp.weakStarClosure C) := by
  intro b a hab hb
  let D : Set (WeakBilin (Lp.integralPairing P)) := C
  let v : WeakBilin (Lp.integralPairing P) := a - b
  let φ := fun t : WeakBilin (Lp.integralPairing P) ↦ t + v
  have hh : Continuous φ := continuous_id.add continuous_const
  have h : φ '' D ⊆ D := by
    rintro _ ⟨t, ht, rfl⟩
    exact hd (add_le_of_nonpos_right (sub_nonpos.mpr hab)) ht
  have he : φ b = a := by
    change b + (a - b) = a
    abel
  have hm : φ b ∈ closure D := closure_mono h (mem_closure_image hh.continuousAt hb)
  rw [he] at hm
  exact hm

variable [IsProbabilityMeasure P]

lemma lower_limit (hd : IsLowerSet C) {u : ℕ → Lp ℝ ∞ P} {b : ℝ}
    (hu : ∀ n, u n ∈ Lp.weakStarClosure C) (hb : ∀ n, ∀ᵐ ω ∂P, b ≤ u n ω)
    (ht : ∀ᵐ ω ∂P, Tendsto (fun n ↦ u n ω) atTop (𝓝 (f ω))) :
    f ∈ Lp.weakStarClosure C := by
  let v := Lp.const ∞ P ‖f‖
  have hv : v =ᵐ[P] fun _ ↦ ‖f‖ := Lp.coeFn_const ∞ P ‖f‖
  let w := fun n ↦ u n ⊓ v
  have hw (n : ℕ) : w n ∈ Lp.weakStarClosure C :=
    lower_weakStarClosure hd inf_le_left (hu n)
  have hd' (n : ℕ) : ∀ᵐ ω ∂P, ‖w n ω‖ ≤ |b| + ‖f‖ := by
    filter_upwards [hb n, hv, Lp.coeFn_inf (u n) v] with ω hl he hi
    unfold w
    rw [hi, Pi.inf_apply, he, Real.norm_eq_abs, abs_le]
    refine ⟨le_min ?_ ?_, (min_le_right _ _).trans ?_⟩
    · linarith [neg_abs_le b, norm_nonneg f]
    · linarith [norm_nonneg f, abs_nonneg b]
    · exact le_add_of_nonneg_left (abs_nonneg _)
  have ht' : ∀ᵐ ω ∂P, Tendsto (fun n ↦ w n ω) atTop (𝓝 (f ω)) := by
    filter_upwards [ht, hv, ae_le_norm_top f, ae_all_iff.mpr fun n ↦ Lp.coeFn_inf (u n) v]
      with ω hω hv' hf he
    have hle : f ω ≤ ‖f‖ := (le_abs_self _).trans hf
    have h := hω.min (tendsto_const_nhds (x := ‖f‖))
    rw [min_eq_left hle] at h
    simpa only [w, he, Pi.inf_apply, hv'] using h
  have hf := Lp.mem_weakStarClosure_of_bounded_convergence hw hd' ht'
  let D : Set (WeakBilin (Lp.integralPairing P)) := C
  change f ∈ closure (closure D) at hf
  rw [closure_closure] at hf
  exact hf

/-- Every iterated lower-bounded limit of a downward closed set belongs to its
weak-star closure. -/
lemma mem_weakStarClosure (hd : IsLowerSet C) (hf : FatouClosure C f) :
    f ∈ Lp.weakStarClosure C := by
  induction hf with
  | base hx =>
    let D : Set (WeakBilin (Lp.integralPairing P)) := C
    exact subset_closure (s := D) hx
  | limit _ hb ht ih => exact lower_limit hd ih hb ht

/-- For a downward closed convex cone, the weak-star closure consists exactly of
iterated almost sure limits of sequences admitting a common lower bound at each
step. No countability hypothesis is placed on the initial set. -/
theorem iff_mem_weakStarClosure (h0 : 0 ∈ C) (hd : IsLowerSet C)
    (ha : ∀ i ∈ C, ∀ j ∈ C, i + j ∈ C)
    (hs : ∀ c : ℝ, 0 ≤ c → ∀ i ∈ C, c • i ∈ C) :
    FatouClosure C f ↔ f ∈ Lp.weakStarClosure C := by
  refine ⟨mem_weakStarClosure hd, fun hf ↦ ?_⟩
  let D := {g | FatouClosure C g}
  have hD : Convex ℝ D :=
    fun _ hx _ hy _ _ hp hq _ ↦ add ha (smul hs hp hx) (smul hs hq hy)
  have hlim : Lp.ClosedUnderBoundedConvergence D := by
    rintro u x hu ⟨c, hb⟩ ht
    exact limit (b := -c) hu (fun n ↦ (hb n).mono fun _ hω ↦ (abs_le.mp hω).1) ht
  have he : Lp.weakStarClosure D = D :=
    (Lp.weakStarClosure_eq_iff_closedUnderBoundedConvergence
      (base h0) hD (fun _ hp _ hx ↦ smul hs hp hx)).mpr hlim
  have hsub : Lp.weakStarClosure C ⊆ Lp.weakStarClosure D := by
    let C' : Set (WeakBilin (Lp.integralPairing P)) := C
    let D' : Set (WeakBilin (Lp.integralPairing P)) := D
    exact closure_mono (show C' ⊆ D' from fun _ hx ↦ base hx)
  rw [he] at hsub
  exact hsub hf

end Lp.FatouClosure

end MeasureTheory
