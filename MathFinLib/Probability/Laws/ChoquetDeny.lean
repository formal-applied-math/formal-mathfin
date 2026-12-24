/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Topology.Algebra.IsUniformGroup.Basic
public import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete

/-!
# The Choquet–Deny theorem for bounded uniformly continuous functions

A function `H` is harmonic for a law `ν` on an abelian group when `H x = ∫ H (x − y) ν(dy)`.
If `H` is bounded and uniformly continuous and the support of `ν` generates a dense subgroup,
`H` is constant.

The proof is a maximum principle at infinity. For `a` in the support, `g = H − H(· − a)` is
harmonic. Along points where `g` approaches its supremum `M`, harmonicity forces `g` to approach
`M` also one step `a` further back. Adding `K` such steps telescopes to a difference of two values
of `H`, so `K · M` stays bounded and `M ≤ 0`.

## Main results

* `MathFinLib.choquet_deny`: bounded uniformly continuous harmonic functions are constant.
* `MathFinLib.le_sub_of_harmonic_of_mem_support`: such a function does not increase along a step of
  the support.
* `MathFinLib.dense_closure_support_of_nullSingletonClass`: on the line the support of a law without
  atoms generates a dense subgroup.

## References

* [G. Choquet and J. Deny, *Sur l'équation de convolution μ = μ ∗ σ*][ChoquetDeny1960]

## Tags

Choquet–Deny theorem, harmonic function, maximum principle, renewal theory, MSC 60G50, MSC 60E05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory Filter Set Topology

variable {G : Type*} [AddCommGroup G] [UniformSpace G] [IsUniformAddGroup G] [MeasurableSpace G]
  [BorelSpace G] {ν : Measure G} [IsProbabilityMeasure ν] {H : G → ℝ}
  {B : ℝ}

/-- A bounded uniformly continuous function that is harmonic for `ν` satisfies
`H x ≤ H (x − a)` for every `a` in the support of `ν`: the maximum principle at infinity. -/
lemma le_sub_of_harmonic_of_mem_support (hH : UniformContinuous H) (hB : ∀ x, |H x| ≤ B)
    (hharm : ∀ x, H x = ∫ y, H (x - y) ∂ν) {a : G} (ha : a ∈ ν.support) (x : G) :
    H x ≤ H (x - a) := by
  set g : G → ℝ := fun z ↦ H z - H (z - a) with hg
  have hint (z : G) : Integrable (fun y ↦ H (z - y)) ν :=
    Integrable.of_bound (hH.continuous.comp (continuous_sub_left z)).aestronglyMeasurable B
      (ae_of_all _ fun y ↦ hB _)
  have hgint (z : G) : Integrable (fun y ↦ g (z - y)) ν := by
    refine (hint z).sub ((hint (z - a)).congr (ae_of_all _ fun y ↦ ?_))
    simp only [sub_right_comm]
  have hgharm (z : G) : g z = ∫ y, g (z - y) ∂ν := by
    have h : ∫ y, g (z - y) ∂ν = ∫ y, (H (z - y) - H (z - a - y)) ∂ν := by
      simp only [hg, sub_right_comm]
    rw [h, integral_sub (hint z) (hint (z - a)), ← hharm, ← hharm]
  have hbdd : BddAbove (range g) := ⟨B + B, by
    rintro _ ⟨z, rfl⟩
    have h1 := abs_le.1 (hB z)
    have h2 := abs_le.1 (hB (z - a))
    simp only [hg]; linarith⟩
  set M := ⨆ z, g z with hM
  have hle (z : G) : g z ≤ M := le_ciSup hbdd z
  obtain ⟨u, -, hu, hur⟩ := exists_seq_tendsto_sSup (range_nonempty g) hbdd
  choose z hz using hur
  have hz' : Tendsto (fun n ↦ g (z n)) atTop (𝓝 M) := hu.congr fun n ↦ (hz n).symm
  have hguc : UniformContinuous g :=
    hH.sub (hH.comp (uniformContinuous_id.sub uniformContinuous_const))
  -- if `g` approaches `M` along `w`, it does so along `w - a`
  have hstep (w : ℕ → G) (hw : Tendsto (fun n ↦ g (w n)) atTop (𝓝 M)) :
      Tendsto (fun n ↦ g (w n - a)) atTop (𝓝 M) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have : {p : G × G | dist (g p.1) (g p.2) < ε / 2} ∈ uniformity G :=
      hguc (Metric.dist_mem_uniformity (half_pos hε))
    rw [uniformity_eq_comap_nhds_zero G, mem_comap] at this
    obtain ⟨V, hV, hVsub⟩ := this
    set W : Set G := {y | a - y ∈ V}
    have hW : W ∈ 𝓝 a := by
      have : Tendsto (fun y ↦ a - y) (𝓝 a) (𝓝 0) := by
        simpa using (continuous_sub_left a).tendsto a
      exact this hV
    have hpos : 0 < ν.real W :=
      ENNReal.toReal_pos (Measure.mem_support_iff_forall a |>.1 ha W hW).ne' (measure_ne_top _ _)
    have hclose (n : ℕ) : ∀ y ∈ interior W, g (w n - y) ≤ g (w n - a) + ε / 2 := fun y hy ↦ by
      have h : dist (g (w n - a)) (g (w n - y)) < ε / 2 := by
        refine hVsub (a := (w n - a, w n - y)) ?_
        have : w n - y - (w n - a) = a - y := by abel
        rw [mem_preimage, this]
        exact interior_subset (s := W) hy
      rw [Real.dist_eq, abs_lt] at h
      linarith [h.1]
    have hpos' : 0 < ν.real (interior W) :=
      ENNReal.toReal_pos (Measure.mem_support_iff_forall a |>.1 ha _
        (interior_mem_nhds.2 hW)).ne' (measure_ne_top _ _)
    have hbound (n : ℕ) : ν.real (interior W) * (M - g (w n - a) - ε / 2) ≤ M - g (w n) := by
      have hi : Integrable (fun y ↦ M - g (w n - y)) ν := (integrable_const M).sub (hgint _)
      have h1 : ∫ y in interior W, (M - g (w n - a) - ε / 2) ∂ν
          ≤ ∫ y in interior W, (M - g (w n - y)) ∂ν :=
        setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn
          isOpen_interior.measurableSet fun y hy ↦ by linarith [hclose n y hy]
      have h2 := setIntegral_le_integral (s := interior W) hi
        (ae_of_all _ fun y ↦ sub_nonneg.2 (hle _))
      rw [setIntegral_const, smul_eq_mul] at h1
      rw [integral_sub (integrable_const M) (hgint _), ← hgharm, integral_const] at h2
      simp only [probReal_univ, one_smul] at h2
      exact h1.trans h2
    have h0 : Tendsto (fun n ↦ M - g (w n)) atTop (𝓝 0) := by
      simpa using hw.const_sub M
    filter_upwards [h0.eventually_lt_const (mul_pos hpos' (half_pos hε))] with n hn
    have := lt_of_mul_lt_mul_left ((hbound n).trans_lt hn) hpos'.le
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith [hle (w n - a)]⟩
  have hback (k : ℕ) : Tendsto (fun n ↦ g (z n - k • a)) atTop (𝓝 M) := by
    induction k with
    | zero => simpa using hz'
    | succ k ih => simpa only [succ_nsmul, sub_sub] using hstep _ ih
  have hK (K : ℕ) : K * M ≤ B + B := by
    have hsum : Tendsto (fun n ↦ ∑ k ∈ Finset.range K, g (z n - k • a)) atTop (𝓝 (K * M)) := by
      simpa using tendsto_finsetSum (Finset.range K) fun k _ ↦ hback k
    refine le_of_tendsto' hsum fun n ↦ ?_
    have htel : ∑ k ∈ Finset.range K, g (z n - k • a) = H (z n) - H (z n - K • a) := by
      have := Finset.sum_range_sub' (fun k ↦ H (z n - k • a)) K
      simpa only [zero_nsmul, sub_zero, succ_nsmul, ← sub_sub] using this
    rw [htel]
    have h1 := abs_le.1 (hB (z n))
    have h2 := abs_le.1 (hB (z n - K • a))
    linarith
  have hM0 : M ≤ 0 := by
    by_contra h
    push Not at h
    obtain ⟨K, hK'⟩ := exists_nat_gt ((B + B) / M)
    rw [div_lt_iff₀ h] at hK'
    linarith [hK K]
  have := (hle x).trans hM0
  simp only [hg] at this
  linarith

/-- **The Choquet–Deny theorem.** A bounded uniformly continuous function that is harmonic for a
probability law `ν`, `H x = ∫ H (x − y) ν(dy)`, is constant when the support of `ν` generates a
dense subgroup. -/
theorem choquet_deny (hH : UniformContinuous H) (hB : ∀ x, |H x| ≤ B)
    (hharm : ∀ x, H x = ∫ y, H (x - y) ∂ν)
    (hdense : Dense (AddSubgroup.closure ν.support : Set G)) (x y : G) : H x = H y := by
  have hper (a : G) (ha : a ∈ ν.support) : Function.Periodic H a := fun z ↦ by
    have h (w : G) : H w = H (w - a) := by
      refine le_antisymm (le_sub_of_harmonic_of_mem_support hH hB hharm ha w) ?_
      have := le_sub_of_harmonic_of_mem_support (H := fun z ↦ -H z) (B := B) hH.neg
        (fun z ↦ by simpa using hB z) (fun z ↦ by rw [integral_neg, ← hharm]) ha w
      linarith
    simpa using h (z + a)
  have hcl : ∀ a ∈ AddSubgroup.closure ν.support, Function.Periodic H a := fun a ha ↦ by
    induction ha using AddSubgroup.closure_induction with
    | mem a ha => exact hper a ha
    | zero => exact fun z ↦ by rw [add_zero]
    | add a b _ _ ha hb => exact ha.add_period hb
    | neg a _ ha => exact ha.neg
  have h0 : (fun a ↦ H a) = fun _ ↦ H 0 :=
    Continuous.ext_on hdense hH.continuous continuous_const fun a ha ↦ by
      simpa using hcl a ha 0
  exact (congrFun h0 x).trans (congrFun h0 y).symm

/-- On the line the support of a probability law without atoms generates a dense subgroup: a proper
closed subgroup is cyclic, hence countable, hence null. -/
lemma dense_closure_support_of_nullSingletonClass (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] :
    Dense (AddSubgroup.closure ν.support : Set ℝ) := by
  refine (AddSubgroup.dense_or_isCyclic _).resolve_right fun hcyc ↦ ?_
  obtain ⟨a, ha⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq _).1 hcyc
  have hc : ν.support.Countable := by
    refine (countable_range fun n : ℤ ↦ n • a).mono fun y hy ↦ ?_
    have : y ∈ AddSubgroup.zmultiples a := ha ▸ AddSubgroup.subset_closure hy
    exact AddSubgroup.mem_zmultiples_iff.1 this
  have h1 : ν ν.supportᶜ = 0 := Measure.measure_compl_support
  have h2 := measure_union_le (μ := ν) ν.support ν.supportᶜ
  rw [union_compl_self, hc.measure_zero, h1, measure_univ, add_zero] at h2
  exact one_ne_zero (le_antisymm h2 zero_le)

end MathFinLib
