/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.BoundedDensity
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Dominated measures and truncation levels

A measure below a multiple `c ν` of a finite measure has a real density with values in `[0, c]` at
every point. So finitely many finite measures have bounded densities with respect to one finite
measure, and integrals against their differences become integrals of products.

A function which is measurable for a large σ-algebra can be truncated at a level which is measurable
for a smaller one, such that little mass is cut off on every set of the smaller σ-algebra. The mass
is measured by a function `h > 0` of the smaller σ-algebra with a finite integral; the measure
itself may be infinite. In stochastic calculus the smaller σ-algebra is the predictable one: the
level is known before the jump.

## Main results

* `exists_eq_withDensity_of_le_smul`: a measure below `c ν` has a real density in `[0, c]`.
* `exists_common_density`: finitely many differences of finite measures and one more finite measure
  have bounded densities with respect to one finite measure.
* `exists_measurable_level`: a truncation level for a smaller σ-algebra.

## References

* [P. Billingsley, *Probability and Measure*][Billingsley1995], §32

## Tags

Radon–Nikodym density, domination, truncation, conditional expectation, MSC 28A50, MSC 60A10
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

/-- A measure below a multiple `c ν` of a finite measure has a real density with values in
`[0, c]`. -/
theorem exists_eq_withDensity_of_le_smul {E : Type*} [MeasurableSpace E] {κ ν : Measure E}
    [IsFiniteMeasure ν] {c : ℝ≥0} (h : κ ≤ c • ν) : ∃ r : E → ℝ, Measurable r ∧
      (∀ e, 0 ≤ r e ∧ r e ≤ c) ∧ κ = ν.withDensity fun e ↦ ENNReal.ofReal (r e) := by
  obtain ⟨f, hf, hf1, rfl⟩ := exists_withDensity_eq_of_le h
  have h1 (e : E) : (f e).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (hf1 e)
  refine ⟨fun e ↦ c * (f e).toReal, hf.ennreal_toReal.const_mul _, fun e ↦
    ⟨by positivity, mul_le_of_le_one_right c.2 (h1 e)⟩, ?_⟩
  rw [← Measure.coe_nnreal_smul, withDensity_smul_measure, ← withDensity_smul _ hf]
  refine withDensity_congr_ae (.of_forall fun e ↦ ?_)
  beta_reduce
  rw [Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_mul (NNReal.coe_nonneg c),
    ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hf1 e))]

/-- **Bounded densities with respect to one measure.** For finitely many pairs `μ i`, `μ' i` of
finite measures and a finite measure `ρ` there are a finite measure `ν`, a density `f` of `ρ` with
values in `[0, 1]`, and functions `b i` with values in `[-1, 1]`, such that integrating `K` against
`μ i - μ' i` is integrating `K * b i` against `ν`. -/
theorem exists_common_density {κ E : Type*} [Finite κ] [MeasurableSpace E]
    (μ μ' : κ → Measure E) (ρ : Measure E) [∀ i, IsFiniteMeasure (μ i)]
    [∀ i, IsFiniteMeasure (μ' i)] [IsFiniteMeasure ρ] :
    ∃ (ν : Measure E) (b : κ → E → ℝ) (f : E → ℝ), IsFiniteMeasure ν ∧ (∀ i, Measurable (b i)) ∧
      (∀ i e, |b i e| ≤ 1) ∧ Measurable f ∧ (∀ e, 0 ≤ f e ∧ f e ≤ 1) ∧
      ρ = ν.withDensity (fun e ↦ ENNReal.ofReal (f e)) ∧
      ∀ i (K : E → ℝ), Integrable K (μ i) → Integrable K (μ' i) →
        ∫ e, K e * b i e ∂ν = ∫ e, K e ∂μ i - ∫ e, K e ∂μ' i := by
  cases nonempty_fintype κ
  set ν : Measure E := ρ + ∑ i, (μ i + μ' i)
  have hs (i : κ) : μ i + μ' i ≤ ν := Measure.le_add_left
    (Finset.single_le_sum (f := fun i ↦ μ i + μ' i) (fun _ _ ↦ Measure.zero_le _)
      (Finset.mem_univ i))
  have hd {κ' : Measure E} (h : κ' ≤ ν) := exists_eq_withDensity_of_le_smul (c := 1)
    (h.trans_eq (one_smul ℝ≥0 ν).symm)
  choose r hr hr1 hrμ using fun i ↦ hd ((Measure.le_add_right le_rfl).trans (hs i) : μ i ≤ ν)
  choose r' hr' hr1' hrμ' using fun i ↦ hd ((Measure.le_add_left le_rfl).trans (hs i) : μ' i ≤ ν)
  obtain ⟨f, hf, hf1, hfρ⟩ := hd (Measure.le_add_right le_rfl : ρ ≤ ν)
  have key {κ' : Measure E} {q : E → ℝ} (hq : Measurable q) (hq0 : ∀ e, 0 ≤ q e)
      (h : κ' = ν.withDensity fun e ↦ ENNReal.ofReal (q e)) {K : E → ℝ} (hK : Integrable K κ') :
      Integrable (fun e ↦ K e * q e) ν ∧ ∫ e, K e ∂κ' = ∫ e, K e * q e ∂ν := by
    have hlt : ∀ᵐ e ∂ν, ENNReal.ofReal (q e) < ∞ := .of_forall fun _ ↦ ENNReal.ofReal_lt_top
    have he (e : E) : (ENNReal.ofReal (q e)).toReal • K e = K e * q e := by
      rw [ENNReal.toReal_ofReal (hq0 e), smul_eq_mul, mul_comm]
    rw [h, integrable_withDensity_iff_integrable_smul' hq.ennreal_ofReal hlt] at hK
    rw [h, integral_withDensity_eq_integral_toReal_smul hq.ennreal_ofReal hlt]
    exact ⟨by simpa only [he] using hK, by simp only [he]⟩
  refine ⟨ν, fun i ↦ r i - r' i, f, inferInstance, fun i ↦ (hr i).sub (hr' i), fun i e ↦ ?_, hf,
    hf1, hfρ, fun i K hK hK' ↦ ?_⟩
  · exact abs_sub_le_of_nonneg_of_le (hr1 i e).1 (hr1 i e).2 (hr1' i e).1 (hr1' i e).2
  · have h1 := key (hr i) (fun e ↦ (hr1 i e).1) (hrμ i) hK
    have h2 := key (hr' i) (fun e ↦ (hr1' i e).1) (hrμ' i) hK'
    rw [h1.2, h2.2, ← integral_sub h1.1 h2.1]
    simp only [Pi.sub_apply, mul_sub]

/-- **A truncation level known in advance.** Let `m ≤ m₀` be σ-algebras, `f` an `m₀`-measurable
function and `h > 0` an `m`-measurable one with `∫ h dμ < ∞`. There is an `m`-measurable level `R`
with values in `{1, 2, …}` such that `∫ K 1_{f > R} dμ ≤ ∫ K h dμ` for every `m`-measurable
`K ≥ 0`. -/
theorem exists_measurable_level {E : Type*} {m m0 : MeasurableSpace E} (hm : m ≤ m0)
    {μ : Measure E} {f h : E → ℝ} (hf : Measurable f) (hh : Measurable[m] h) (h0 : ∀ e, 0 < h e)
    (hi : ∫⁻ e, ENNReal.ofReal (h e) ∂μ ≠ ∞) :
    ∃ R : E → ℕ, Measurable[m] R ∧ (∀ e, 1 ≤ R e) ∧ ∀ K : E → ℝ≥0∞, Measurable[m] K →
      ∫⁻ e in {e | (R e : ℝ) < f e}, K e ∂μ ≤ ∫⁻ e, K e * ENNReal.ofReal (h e) ∂μ := by
  classical
  have hh' : Measurable h := hh.mono hm le_rfl
  have hH : Measurable[m] fun e ↦ ENNReal.ofReal (h e) := ENNReal.measurable_ofReal.comp hh
  -- the finite measure with density `h`
  set κ : Measure E := μ.withDensity fun e ↦ ENNReal.ofReal (h e)
  have hκ : IsFiniteMeasure κ := isFiniteMeasure_withDensity hi
  have hG (k : ℕ) : MeasurableSet {e | (k : ℝ) < f e} := measurableSet_lt measurable_const hf
  -- the conditional mass of `{f > k}`
  set a : ℕ → E → ℝ := fun k ↦ κ[{e | (k : ℝ) < f e}.indicator fun _ ↦ (1 : ℝ) | m]
  have ha (k : ℕ) : Measurable[m] (a k) := stronglyMeasurable_condExp.measurable
  have ha0 (k : ℕ) : 0 ≤ᵐ[κ] a k :=
    condExp_nonneg (.of_forall fun e ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) e)
  have hset (k : ℕ) {S : Set E} (hS : MeasurableSet[m] S) :
      ∫⁻ e in S, ENNReal.ofReal (a k e) ∂κ = κ (S ∩ {e | (k : ℝ) < f e}) := by
    have hi1 : Integrable ({e | (k : ℝ) < f e}.indicator fun _ ↦ (1 : ℝ)) κ :=
      (integrable_const 1).indicator (hG k)
    rw [← ofReal_integral_eq_lintegral_ofReal integrable_condExp.integrableOn
      (ae_restrict_of_ae (ha0 k)), setIntegral_condExp hm hi1 hS, integral_indicator (hG k),
      integral_const, smul_eq_mul, mul_one, measureReal_def, Measure.restrict_apply_univ,
      Measure.restrict_apply (hG k), ENNReal.ofReal_toReal (measure_ne_top _ _), inter_comm]
  have hlt {u v : E → ℝ} (hu : Measurable[m] u) (hv : Measurable[m] v) :
      MeasurableSet[m] {e | u e < v e} ∧ MeasurableSet[m] {e | u e ≤ v e} := by
    let : MeasurableSpace E := m
    exact ⟨measurableSet_lt hu hv, measurableSet_le hu hv⟩
  -- nowhere is the conditional mass above `h` for every level
  set N : Set E := ⋂ k : ℕ, {e | h e < a (k + 1) e}
  have hN : MeasurableSet[m] N :=
    MeasurableSet.iInter fun k ↦ (hlt hh (ha (k + 1))).1
  have hN0 : κ N = 0 := by
    have h1 (k : ℕ) : ∫⁻ e in N, ENNReal.ofReal (h e) ∂κ ≤ κ {e | ((k + 1 : ℕ) : ℝ) < f e} := by
      refine (setLIntegral_mono_ae ((ha (k + 1)).mono hm le_rfl).ennreal_ofReal.aemeasurable
        (.of_forall fun e he ↦ ENNReal.ofReal_le_ofReal
          (show h e < a (k + 1) e from mem_iInter.1 he k).le)).trans ?_
      rw [hset _ hN]
      exact measure_mono inter_subset_right
    have h2 : Tendsto (fun k : ℕ ↦ κ {e | ((k + 1 : ℕ) : ℝ) < f e}) atTop (𝓝 0) := by
      have h3 := tendsto_measure_iInter_atTop (μ := κ) (s := fun k : ℕ ↦ {e | (k : ℝ) < f e})
        (fun k ↦ (hG k).nullMeasurableSet)
        (fun k l hkl e (he : (l : ℝ) < f e) ↦ (Nat.cast_le.2 hkl).trans_lt he)
        ⟨0, measure_ne_top _ _⟩
      have h4 : ⋂ k : ℕ, {e | (k : ℝ) < f e} = ∅ := by
        refine eq_empty_of_forall_notMem fun e he ↦ ?_
        obtain ⟨k, hk⟩ := exists_nat_ge (f e)
        exact absurd (mem_iInter.1 he k) (not_lt.2 hk)
      rw [h4, measure_empty] at h3
      exact h3.comp (tendsto_add_atTop_nat 1)
    have h5 : ∫⁻ e in N, ENNReal.ofReal (h e) ∂κ = 0 :=
      le_antisymm (ge_of_tendsto' h2 h1) zero_le
    by_contra h6
    refine ((setLIntegral_pos_iff hh'.ennreal_ofReal).2 ?_).ne' h5
    have h7 : Function.support (fun e ↦ ENNReal.ofReal (h e)) = univ := by
      ext e
      simp [h0 e]
    rw [h7, univ_inter]
    exact pos_iff_ne_zero.2 h6
  -- the first level at which the conditional mass is at most `h`
  have hp (e : E) : ∃ k : ℕ, 1 ≤ k ∧ (a k e ≤ h e ∨ e ∈ N) := by
    by_cases he : e ∈ N
    · exact ⟨1, le_rfl, Or.inr he⟩
    · obtain ⟨k, hk⟩ := not_forall.1 fun h1 ↦ he (mem_iInter.2 h1)
      exact ⟨k + 1, Nat.le_add_left 1 k, Or.inl (not_lt.1 hk)⟩
  set R : E → ℕ := fun e ↦ Nat.find (hp e)
  have hR : Measurable[m] R := by
    refine @measurable_find _ m _ _ hp fun k ↦ ?_
    by_cases hk : 1 ≤ k
    · simp only [hk, true_and]
      exact (hlt (ha k) hh).2.union hN
    · simp only [hk, false_and]
      exact @MeasurableSet.empty _ m
  have hRf : MeasurableSet {e | (R e : ℝ) < f e} :=
    measurableSet_lt (measurable_from_top.comp (hR.mono hm le_rfl)) hf
  -- the bound for sets
  have key {S : Set E} (hS : MeasurableSet[m] S) :
      κ (S ∩ {e | (R e : ℝ) < f e}) ≤ ∫⁻ e in S, ENNReal.ofReal (h e) ∂κ := by
    have hSk (k : ℕ) : MeasurableSet[m] (S ∩ R ⁻¹' {k}) := hS.inter (hR (measurableSet_singleton k))
    have hd : Pairwise (Function.onFun Disjoint fun k ↦ S ∩ R ⁻¹' {k}) := fun k l hkl ↦
      disjoint_left.2 fun e he he' ↦ hkl (he.2.symm.trans he'.2)
    have hU : S = ⋃ k, S ∩ R ⁻¹' {k} := by
      ext e
      simp
    calc κ (S ∩ {e | (R e : ℝ) < f e})
        ≤ ∑' k, κ (S ∩ R ⁻¹' {k} ∩ {e | (k : ℝ) < f e}) := by
          refine (measure_mono fun e he ↦ ?_).trans (measure_iUnion_le _)
          exact mem_iUnion.2 ⟨R e, ⟨he.1, rfl⟩, he.2⟩
      _ ≤ ∑' k, ∫⁻ e in S ∩ R ⁻¹' {k}, ENNReal.ofReal (h e) ∂κ := by
          refine tsum_le_tsum fun k ↦ ?_
          rw [← hset k (hSk k)]
          refine lintegral_mono_ae ((ae_restrict_iff' (hm _ (hSk k))).2 ?_)
          filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with e he hek
          have h1 := (Nat.find_spec (hp e)).2.resolve_right he
          exact ENNReal.ofReal_le_ofReal (by rwa [show Nat.find (hp e) = k from hek.2] at h1)
      _ = ∫⁻ e in S, ENNReal.ofReal (h e) ∂κ := by
          rw [← lintegral_iUnion (fun k ↦ hm _ (hSk k)) hd, ← hU]
  have hle : (κ.restrict {e | (R e : ℝ) < f e}).trim hm
      ≤ (κ.withDensity fun e ↦ ENNReal.ofReal (h e)).trim hm := by
    refine Measure.le_iff.2 fun S hS ↦ ?_
    rw [trim_measurableSet_eq hm hS, trim_measurableSet_eq hm hS, Measure.restrict_apply (hm _ hS),
      withDensity_apply _ (hm _ hS)]
    exact key hS
  refine ⟨R, hR, fun e ↦ (Nat.find_spec (hp e)).1, fun K hK ↦ ?_⟩
  -- from sets to functions, for `K / h`
  set G : E → ℝ≥0∞ := fun e ↦ K e / ENNReal.ofReal (h e)
  have hGm : Measurable[m] G := hK.div hH
  have hGK (e : E) : ENNReal.ofReal (h e) * G e = K e :=
    ENNReal.mul_div_cancel (ENNReal.ofReal_pos.2 (h0 e)).ne' ENNReal.ofReal_ne_top
  have h1 : ∫⁻ e, G e ∂(κ.restrict {e | (R e : ℝ) < f e}).trim hm
      ≤ ∫⁻ e, G e ∂(κ.withDensity fun e ↦ ENNReal.ofReal (h e)).trim hm :=
    lintegral_mono' hle le_rfl
  have hGm' : Measurable G := hGm.mono hm le_rfl
  rw [lintegral_trim hm hGm, lintegral_trim hm hGm,
    lintegral_withDensity_eq_lintegral_mul _ hh'.ennreal_ofReal hGm',
    lintegral_withDensity_eq_lintegral_mul _ hh'.ennreal_ofReal (hh'.ennreal_ofReal.mul hGm'),
    restrict_withDensity hRf,
    lintegral_withDensity_eq_lintegral_mul _ hh'.ennreal_ofReal hGm'] at h1
  simpa only [Pi.mul_apply, hGK, mul_comm (ENNReal.ofReal _) (K _)] using h1

end MathFinLib
