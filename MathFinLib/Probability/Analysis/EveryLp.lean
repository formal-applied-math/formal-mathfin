/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.DominatedConvergence
public import MathFinLib.Probability.Analysis.FiniteDimensionalCalculus
public import MathFinLib.Probability.Analysis.FiniteMeasureCauchySchwarz
public import MathFinLib.Probability.Analysis.MomentBounds
public import MathFinLib.Probability.Analysis.RunningSup

/-!
# Families of functions that are bounded, or converge, in every `Lᵖ`

A family `f a` of functions with values in `[0, ∞]`, for `a` along a filter, is bounded in every
`Lᵖ` if for each `p > 0` the integrals of `f a ^ p` are eventually below one number. It is null in
every `Lᵖ` if these integrals tend to zero for each `p > 0`. With all exponents at once products
cause no trouble: by the Cauchy–Schwarz inequality a null family times a bounded one is null. For a
fixed `p` one would lose half of the exponent at each product. Mathlib has each single `p`, as the
seminorm `eLpNorm`; the theorems `isLpNull_iff_tendsto_eLpNorm`, `isLpBounded_iff_eLpNorm_le` and
`tendstoInEveryLp_iff_eLpNorm` say that the notions here are those for all finite `p` together.
Every member of a family is asked to be measurable, not only those far along the filter.

A family of vector valued functions converges in every `Lᵖ` if its distance to the limit is null and
the limit has moments of every order. On a finite measure space Lipschitz functions keep this
convergence.

The last part is Taylor's formula of the first order for a differentiable Lipschitz function on a
finite-dimensional space, applied to such families on a finite measure space. The remainder, divided
by the increment, is bounded and tends to zero, so it is null in every `Lᵖ`.

## Main definitions

* `IsLpBounded`, `IsLpNull`: families with values in `[0, ∞]`.
* `TendstoInEveryLp`: convergence in every `Lᵖ` of a family of vector valued functions.

## Main results

* `isLpNull_iff_tendsto_eLpNorm`, `isLpBounded_iff_eLpNorm_le`, `tendstoInEveryLp_iff_eLpNorm`: the
  same with Mathlib's seminorms.
* `IsLpNull.mul`: a null family times a bounded one is null.
* `IsLpNull.of_tendsto`: dominated convergence, where the convergence at a point is only known along
  the parameters for which another null family tends to zero at that point.
* `IsLpNull.hasFDerivAt_integral`: a derivative in every `Lᵖ` can be taken under the integral.
* `IsLpNull.sub_sub_fderiv`, `IsLpNull.sub_apply_sub_fderiv_apply`: Taylor's formula of the first
  order in every `Lᵖ`, for a function and for a field of linear maps applied to a random vector.

## Tags

convergence in the mean, moments of every order, dominated convergence, Cauchy–Schwarz inequality,
differentiation under the integral, Taylor's formula, MSC 28A20
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

variable {α 𝒜 : Type*} {mα : MeasurableSpace α} {ν : Measure α} {l : Filter 𝒜}
  {f g : 𝒜 → α → ℝ≥0∞}

/-- The family `f` of functions with values in `[0, ∞]` is **bounded in every `Lᵖ`** along the
filter `l`: each member is almost everywhere measurable, and for each `p > 0` the integrals of
`f a ^ p` are eventually below one number. -/
structure IsLpBounded (ν : Measure α) (l : Filter 𝒜) (f : 𝒜 → α → ℝ≥0∞) : Prop where
  aemeasurable : ∀ a, AEMeasurable (f a) ν
  bounded : ∀ p : ℝ, 0 < p → ∃ M : ℝ≥0, ∀ᶠ a in l, ∫⁻ z, f a z ^ p ∂ν ≤ M

/-- The family `f` of functions with values in `[0, ∞]` is **null in every `Lᵖ`** along the filter
`l`: each member is almost everywhere measurable, and for each `p > 0` the integral of `f a ^ p`
tends to zero. -/
structure IsLpNull (ν : Measure α) (l : Filter 𝒜) (f : 𝒜 → α → ℝ≥0∞) : Prop where
  aemeasurable : ∀ a, AEMeasurable (f a) ν
  tendsto : ∀ p : ℝ, 0 < p → Tendsto (fun a ↦ ∫⁻ z, f a z ^ p ∂ν) l (𝓝 0)

/-! ### The seminorms of Mathlib -/

/-- The moments of a family of functions tend to zero for every exponent exactly if the seminorms
`eLpNorm` do, for every exponent that is neither zero nor infinite. -/
theorem forall_tendsto_lintegral_rpow_iff_eLpNorm {ε : Type*} [TopologicalSpace ε]
    [ContinuousENorm ε] {f : 𝒜 → α → ε} (hf : ∀ a, AEStronglyMeasurable (f a) ν) :
    (∀ p : ℝ, 0 < p → Tendsto (fun a ↦ ∫⁻ z, ‖f a z‖ₑ ^ p ∂ν) l (𝓝 0)) ↔
      ∀ p : ℝ≥0∞, p ≠ 0 → p ≠ ∞ → Tendsto (fun a ↦ eLpNorm (f a) p ν) l (𝓝 0) := by
  constructor
  · intro h p h0 hp
    have hp' := ENNReal.toReal_pos h0 hp
    simp only [eLpNorm_eq_lintegral_rpow_eNorm_toReal h0 hp (hf _)]
    simpa [ENNReal.zero_rpow_of_pos (inv_pos.2 hp')] using
      (h p.toReal hp').ennrpow_const (1 / p.toReal)
  · intro h p hp
    have h1 := (h (ENNReal.ofReal p) (by simpa using hp) ENNReal.ofReal_ne_top).ennrpow_const p
    simp only [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp).ne'
      ENNReal.ofReal_ne_top (hf _), ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp.ne', ENNReal.rpow_one, ENNReal.zero_rpow_of_pos hp] at h1
    exact h1

/-- A family is null in every `Lᵖ` exactly if its seminorms `eLpNorm` tend to zero for every finite
exponent `p ≠ 0`; each member has to be measurable. -/
theorem isLpNull_iff_tendsto_eLpNorm : IsLpNull ν l f ↔ (∀ a, AEMeasurable (f a) ν) ∧
    ∀ p : ℝ≥0∞, p ≠ 0 → p ≠ ∞ → Tendsto (fun a ↦ eLpNorm (f a) p ν) l (𝓝 0) := by
  refine ⟨fun h ↦ ⟨h.aemeasurable, ?_⟩, fun h ↦ ⟨h.1, ?_⟩⟩
  · exact (forall_tendsto_lintegral_rpow_iff_eLpNorm fun a ↦
      (h.aemeasurable a).aestronglyMeasurable).1 h.tendsto
  · exact (forall_tendsto_lintegral_rpow_iff_eLpNorm fun a ↦ (h.1 a).aestronglyMeasurable).2 h.2

/-- A family is bounded in every `Lᵖ` exactly if for every finite exponent `p ≠ 0` its seminorms
`eLpNorm` are eventually below one number; each member has to be measurable. -/
theorem isLpBounded_iff_eLpNorm_le : IsLpBounded ν l f ↔ (∀ a, AEMeasurable (f a) ν) ∧
    ∀ p : ℝ≥0∞, p ≠ 0 → p ≠ ∞ → ∃ M : ℝ≥0, ∀ᶠ a in l, eLpNorm (f a) p ν ≤ M := by
  refine ⟨fun h ↦ ⟨h.aemeasurable, fun p h0 hp ↦ ?_⟩, fun h ↦ ⟨h.1, fun p hp ↦ ?_⟩⟩
  · have hp' := ENNReal.toReal_pos h0 hp
    obtain ⟨M, hM⟩ := h.bounded p.toReal hp'
    refine ⟨M ^ (1 / p.toReal), hM.mono fun a ha ↦ ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h0 hp (h.aemeasurable a).aestronglyMeasurable,
      ENNReal.coe_rpow_of_nonneg _ (by positivity)]
    exact ENNReal.rpow_le_rpow ha (by positivity)
  · obtain ⟨M, hM⟩ := h.2 (ENNReal.ofReal p) (by simpa using hp) ENNReal.ofReal_ne_top
    refine ⟨M ^ p, hM.mono fun a ha ↦ ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top
      (h.1 a).aestronglyMeasurable, ENNReal.toReal_ofReal hp.le, one_div,
      ENNReal.rpow_inv_le_iff hp] at ha
    rwa [ENNReal.coe_rpow_of_nonneg _ hp.le]

/-! ### Rules -/

/-- The integral of a power of a sum, for every exponent `p ≥ 0`. The constant is Mathlib's: `1` for
`p ≤ 1` and `2 ^ (p - 1)` for `p ≥ 1`. -/
theorem lintegral_add_rpow_le {f g : α → ℝ≥0∞} (hf : AEMeasurable f ν) {p : ℝ} (hp : 0 ≤ p) :
    ∫⁻ z, (f z + g z) ^ p ∂ν ≤ ENNReal.LpAddConst (ENNReal.ofReal p)⁻¹
      * (∫⁻ z, f z ^ p ∂ν + ∫⁻ z, g z ^ p ∂ν) := by
  rw [← lintegral_add_left' (hf.pow_const p),
    ← lintegral_const_mul' _ _ (ENNReal.LpAddConst_lt_top _).ne]
  exact lintegral_mono fun z ↦ ENNReal.rpow_add_le_mul_rpow_add_rpow' _ _ hp

theorem IsLpNull.isLpBounded (hf : IsLpNull ν l f) : IsLpBounded ν l f :=
  ⟨hf.aemeasurable, fun p hp ↦ ⟨1, (hf.tendsto p hp).eventually_le_const (by simp)⟩⟩

theorem IsLpBounded.mono (hg : IsLpBounded ν l g) (hf : ∀ a, AEMeasurable (f a) ν)
    (h : ∀ᶠ a in l, ∀ᵐ z ∂ν, f a z ≤ g a z) : IsLpBounded ν l f := by
  refine ⟨hf, fun p hp ↦ ?_⟩
  obtain ⟨M, hM⟩ := hg.bounded p hp
  refine ⟨M, ?_⟩
  filter_upwards [hM, h] with a h1 h2
  exact (lintegral_mono_ae (h2.mono fun z hz ↦ ENNReal.rpow_le_rpow hz hp.le)).trans h1

theorem IsLpNull.mono (hg : IsLpNull ν l g) (hf : ∀ a, AEMeasurable (f a) ν)
    (h : ∀ᶠ a in l, ∀ᵐ z ∂ν, f a z ≤ g a z) : IsLpNull ν l f :=
  ⟨hf, fun p hp ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hg.tendsto p hp)
    (Eventually.of_forall fun _ ↦ zero_le) (h.mono fun _ h2 ↦
      lintegral_mono_ae (h2.mono fun _ hz ↦ ENNReal.rpow_le_rpow hz hp.le))⟩

theorem IsLpNull.add (hf : IsLpNull ν l f) (hg : IsLpNull ν l g) :
    IsLpNull ν l fun a z ↦ f a z + g a z := by
  refine ⟨fun a ↦ (hf.aemeasurable a).add (hg.aemeasurable a), fun p hp ↦ ?_⟩
  have h := ENNReal.Tendsto.const_mul (a := ENNReal.LpAddConst (ENNReal.ofReal p)⁻¹)
    ((hf.tendsto p hp).add (hg.tendsto p hp)) (.inr (ENNReal.LpAddConst_lt_top _).ne)
  rw [add_zero, mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    fun a ↦ lintegral_add_rpow_le (hf.aemeasurable a) hp.le

theorem IsLpBounded.add (hf : IsLpBounded ν l f) (hg : IsLpBounded ν l g) :
    IsLpBounded ν l fun a z ↦ f a z + g a z := by
  refine ⟨fun a ↦ (hf.aemeasurable a).add (hg.aemeasurable a), fun p hp ↦ ?_⟩
  obtain ⟨M, hM⟩ := hf.bounded p hp
  obtain ⟨N, hN⟩ := hg.bounded p hp
  refine ⟨(ENNReal.LpAddConst (ENNReal.ofReal p)⁻¹).toNNReal * (M + N), ?_⟩
  filter_upwards [hM, hN] with a h1 h2
  refine (lintegral_add_rpow_le (hf.aemeasurable a) hp.le).trans ?_
  rw [ENNReal.coe_mul, ENNReal.coe_toNNReal (ENNReal.LpAddConst_lt_top _).ne, ENNReal.coe_add]
  exact mul_le_mul' le_rfl (add_le_add h1 h2)

/-- A null family times a bounded one is null. -/
theorem IsLpNull.mul (hf : IsLpNull ν l f) (hg : IsLpBounded ν l g) :
    IsLpNull ν l fun a z ↦ f a z * g a z := by
  refine ⟨fun a ↦ (hf.aemeasurable a).mul (hg.aemeasurable a), fun p hp ↦ ?_⟩
  obtain ⟨M, hM⟩ := hg.bounded (2 * p) (by positivity)
  have h := ENNReal.Tendsto.mul_const (b := (M : ℝ≥0∞) ^ (2⁻¹ : ℝ))
    ((hf.tendsto (2 * p) (by positivity)).ennrpow_const (2⁻¹ : ℝ)) (.inr (by finiteness))
  rw [ENNReal.zero_rpow_of_pos (by norm_num), zero_mul] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hM] with a h1
  refine (lintegral_mul_rpow_le (hf.aemeasurable a) (hg.aemeasurable a) hp.le).trans ?_
  gcongr

theorem IsLpBounded.mul (hf : IsLpBounded ν l f) (hg : IsLpBounded ν l g) :
    IsLpBounded ν l fun a z ↦ f a z * g a z := by
  refine ⟨fun a ↦ (hf.aemeasurable a).mul (hg.aemeasurable a), fun p hp ↦ ?_⟩
  obtain ⟨M, hM⟩ := hf.bounded (2 * p) (by positivity)
  obtain ⟨N, hN⟩ := hg.bounded (2 * p) (by positivity)
  refine ⟨M ^ (2⁻¹ : ℝ) * N ^ (2⁻¹ : ℝ), ?_⟩
  filter_upwards [hM, hN] with a h1 h2
  refine (lintegral_mul_rpow_le (hf.aemeasurable a) (hg.aemeasurable a) hp.le).trans ?_
  rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ (by norm_num),
    ENNReal.coe_rpow_of_nonneg _ (by norm_num)]
  gcongr

/-- One function with moments of every order, as a family. -/
theorem isLpBounded_const {D : α → ℝ≥0∞} (hD : AEMeasurable D ν)
    (h : ∀ p : ℝ, 0 < p → ∫⁻ z, D z ^ p ∂ν ≠ ∞) : IsLpBounded ν l fun _ ↦ D :=
  ⟨fun _ ↦ hD, fun p hp ↦ ⟨(∫⁻ z, D z ^ p ∂ν).toNNReal,
    Eventually.of_forall fun _ ↦ (ENNReal.coe_toNNReal (h p hp)).ge⟩⟩

/-- If one function, as a family, is bounded in every `Lᵖ`, then it has moments of every order. -/
theorem IsLpBounded.lintegral_ne_top [l.NeBot] {D : α → ℝ≥0∞} (h : IsLpBounded ν l fun _ ↦ D)
    {p : ℝ} (hp : 0 < p) : ∫⁻ z, D z ^ p ∂ν ≠ ∞ := by
  obtain ⟨M, hM⟩ := h.bounded p hp
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top hM.exists.choose_spec

/-- A family of functions below one number, on a finite measure space. -/
theorem isLpBounded_of_le [IsFiniteMeasure ν] {C : ℝ≥0} (hf : ∀ a, AEMeasurable (f a) ν)
    (h : ∀ᶠ a in l, ∀ᵐ z ∂ν, f a z ≤ C) : IsLpBounded ν l f :=
  (isLpBounded_const (D := fun _ ↦ (C : ℝ≥0∞)) aemeasurable_const fun p hp ↦ by
    rw [lintegral_const]; finiteness).mono hf h

/-- On a finite measure space it is enough to look at the exponents `p ≥ 2`. -/
theorem IsLpNull.of_two_le [IsFiniteMeasure ν] (hf : ∀ a, AEMeasurable (f a) ν)
    (h : ∀ p : ℝ, 2 ≤ p → Tendsto (fun a ↦ ∫⁻ z, f a z ^ p ∂ν) l (𝓝 0)) : IsLpNull ν l f := by
  refine ⟨hf, fun p hp ↦ ?_⟩
  set q : ℝ := max p 2
  have hq : 1 ≤ q / p := (one_le_div hp).2 (le_max_left p 2)
  have h1 := (ENNReal.Tendsto.const_mul (a := ν Set.univ ^ (q / p - 1)) (h q (le_max_right p 2))
    (.inr (by have := sub_nonneg.2 hq; finiteness))).ennrpow_const (q / p)⁻¹
  rw [mul_zero, ENNReal.zero_rpow_of_pos (by positivity)] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le)
    fun a ↦ ?_
  have h2 := rpow_lintegral_le_measure_univ_rpow_mul ν (fun z ↦ f a z ^ p) hq
  simp only [← ENNReal.rpow_mul, mul_div_cancel₀ q hp.ne'] at h2
  exact (ENNReal.le_rpow_inv_iff (by positivity)).2 h2

/-- On a finite measure space it is enough to look at the exponents `p ≥ 2`. -/
theorem IsLpBounded.of_two_le [IsFiniteMeasure ν] (hf : ∀ a, AEMeasurable (f a) ν)
    (h : ∀ p : ℝ, 2 ≤ p → ∃ M : ℝ≥0, ∀ᶠ a in l, ∫⁻ z, f a z ^ p ∂ν ≤ M) : IsLpBounded ν l f := by
  refine ⟨hf, fun p hp ↦ ?_⟩
  obtain ⟨M, hM⟩ := h (max p 2) (le_max_right p 2)
  refine ⟨(ν Set.univ).toNNReal + M, hM.mono fun a ha ↦ ?_⟩
  rw [ENNReal.coe_add, ENNReal.coe_toNNReal (measure_ne_top _ _)]
  refine le_trans ?_ (add_le_add_right ha _)
  exact lintegral_rpow_le_measure_univ_add ν _ hp.le (le_max_left p 2)

/-- A family of functions of which the `p`-th moments are at most a constant times `‖h‖ ^ p`, for
each `p ≥ 2`, is null as `h` tends to zero, and its ratio to `‖h‖` is bounded, in every `Lᵖ`. -/
theorem isLpNull_and_isLpBounded_div_of_le [IsFiniteMeasure ν] {V : Type*} [NormedAddCommGroup V]
    {S : V → α → ℝ≥0∞}
    (hS : ∀ h, AEMeasurable (S h) ν)
    (H : ∀ p : ℝ, 2 ≤ p → ∃ M : ℝ≥0, ∀ h, ∫⁻ ω, S h ω ^ p ∂ν ≤ M * ‖h‖ₑ ^ p) :
    IsLpNull ν (𝓝 0) S ∧ IsLpBounded ν (𝓝 0) fun h ω ↦ S h ω / ‖h‖ₑ := by
  constructor
  · refine .of_two_le hS fun p hp ↦ ?_
    have hp0 : 0 < p := zero_lt_two.trans_le hp
    obtain ⟨M, hM⟩ := H p hp
    have h1 : Tendsto (fun h : V ↦ (M : ℝ≥0∞) * ‖h‖ₑ ^ p) (𝓝 0) (𝓝 0) := by
      have h2 := ENNReal.Tendsto.const_mul (a := (M : ℝ≥0∞))
        ((continuous_eNorm (E := V)).tendsto 0 |>.ennrpow_const p) (.inr (by finiteness))
      rwa [eNorm_zero, ENNReal.zero_rpow_of_pos hp0, mul_zero] at h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le) hM
  · refine .of_two_le (fun h ↦ (hS h).div_const _) fun p hp ↦ ?_
    have hp0 : 0 < p := zero_lt_two.trans_le hp
    obtain ⟨M, hM⟩ := H p hp
    refine ⟨M, Eventually.of_forall fun h ↦ ?_⟩
    rcases eq_or_ne h 0 with rfl | hh
    · have h1 : ∫⁻ ω, S 0 ω ^ p ∂ν = 0 := by
        simpa [ENNReal.zero_rpow_of_pos hp0] using hM 0
      rw [lintegral_eq_zero_iff' ((hS 0).pow_const p)] at h1
      rw [lintegral_congr_ae (g := fun _ ↦ 0) (h1.mono fun ω h2 ↦ ?_), lintegral_zero]
      · exact zero_le
      · have h3 : S 0 ω = 0 := (ENNReal.rpow_eq_zero_iff_of_pos hp0).1 h2
        simp only [h3, ENNReal.zero_div, ENNReal.zero_rpow_of_pos hp0]
    · have h1 : ‖h‖ₑ ^ p ≠ 0 := (ENNReal.rpow_pos (eNorm_pos.2 hh) eNorm_ne_top).ne'
      simp only [ENNReal.div_rpow_of_nonneg _ _ hp0.le]
      simp only [div_eq_mul_inv]
      rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 h1), ← div_eq_mul_inv]
      exact (ENNReal.div_le_iff h1 (by finiteness)).2 (hM h)

/-- A null family on the first factor of a product with a finite measure. -/
theorem IsLpNull.comp_fst {β : Type*} {mβ : MeasurableSpace β} (hf : IsLpNull ν l f)
    (η : Measure β) [IsFiniteMeasure η] : IsLpNull (ν.prod η) l fun a z ↦ f a z.1 := by
  refine ⟨fun a ↦ (hf.aemeasurable a).comp_fst, fun p hp ↦ ?_⟩
  have h := ENNReal.Tendsto.mul_const (b := η Set.univ) (hf.tendsto p hp) (.inr (by finiteness))
  rw [zero_mul] at h
  refine h.congr fun a ↦ ?_
  rw [lintegral_prod _ ((hf.aemeasurable a).pow_const p).comp_fst]
  simp only [lintegral_const]
  exact (lintegral_mul_const' _ _ (by finiteness)).symm

/-- A bounded family on the first factor of a product with a finite measure. -/
theorem IsLpBounded.comp_fst {β : Type*} {mβ : MeasurableSpace β} (hf : IsLpBounded ν l f)
    (η : Measure β) [IsFiniteMeasure η] : IsLpBounded (ν.prod η) l fun a z ↦ f a z.1 := by
  refine ⟨fun a ↦ (hf.aemeasurable a).comp_fst, fun p hp ↦ ?_⟩
  obtain ⟨M, hM⟩ := hf.bounded p hp
  refine ⟨M * (η Set.univ).toNNReal, hM.mono fun a ha ↦ ?_⟩
  rw [lintegral_prod _ ((hf.aemeasurable a).pow_const p).comp_fst, ENNReal.coe_mul,
    ENNReal.coe_toNNReal (measure_ne_top _ _)]
  simp only [lintegral_const]
  rw [lintegral_mul_const' _ _ (by finiteness)]
  gcongr

/-- A null family for an image measure, composed with the map. -/
theorem IsLpNull.comp {β : Type*} {mβ : MeasurableSpace β} {η : Measure β} {φ : β → α}
    (hf : IsLpNull (η.map φ) l f) (hφ : AEMeasurable φ η) : IsLpNull η l fun a z ↦ f a (φ z) :=
  ⟨fun a ↦ (hf.aemeasurable a).comp_aemeasurable hφ, fun p hp ↦ (hf.tendsto p hp).congr fun a ↦
    lintegral_map' ((hf.aemeasurable a).pow_const p) hφ⟩

/-- **Dominated convergence along a null family**, for a countably generated filter. Let `δ` be null
in every `Lᵖ`, and let the measurable functions `f a` be eventually below one function with moments
of every order. If at almost every point `z` the values `f a z` tend to zero as `a` runs through the
filter and `δ a z` tends to zero, then `f` is null in every `Lᵖ`. With `δ = 0` this is dominated
convergence. -/
theorem IsLpNull.of_tendsto [l.IsCountablyGenerated] {δ : 𝒜 → α → ℝ≥0∞} (hδ : IsLpNull ν l δ)
    {D : α → ℝ≥0∞} (hD : ∀ p : ℝ, 0 < p → ∫⁻ z, D z ^ p ∂ν ≠ ∞)
    (hf : ∀ a, AEMeasurable (f a) ν) (hfD : ∀ᶠ a in l, ∀ᵐ z ∂ν, f a z ≤ D z)
    (h : ∀ᵐ z ∂ν, Tendsto (fun a ↦ f a z) (l ⊓ comap (fun a ↦ δ a z) (𝓝 0)) (𝓝 0)) :
    IsLpNull ν l f := by
  refine ⟨hf, fun p hp ↦ tendsto_of_subseq_tendsto fun u hu ↦ ?_⟩
  have h1 := (hδ.tendsto 1 one_pos).comp hu
  simp only [Function.comp_def, ENNReal.rpow_one] at h1
  obtain ⟨φ, hφ, hφ'⟩ := extraction_forall_of_eventually' (P := fun n m ↦
    ∫⁻ z, δ (u m) z ∂ν ≤ 2⁻¹ ^ n ∧ ∀ᵐ z ∂ν, f (u m) z ≤ D z) fun n ↦ eventually_atTop.1
      ((h1.eventually_le_const (ENNReal.pow_pos (by norm_num) n)).and (hu.eventually hfD))
  refine ⟨φ, ?_⟩
  have h2 : ∀ᵐ z ∂ν, Tendsto (fun n ↦ δ (u (φ n)) z) atTop (𝓝 0) := by
    refine ae_tendsto_zero_of_tsum_lintegral_ne_top (fun n ↦ hδ.aemeasurable _)
      (ne_top_of_le_ne_top ?_ (tsum_le_tsum fun n ↦ (hφ' n).1))
    rw [ENNReal.tsum_geometric]
    simp
  have h3 := tendsto_lintegral_of_dominated_convergence' (F := fun n z ↦ f (u (φ n)) z ^ p)
    (f := fun _ ↦ 0) (fun z ↦ D z ^ p) (fun n ↦ (hf _).pow_const p)
    (fun n ↦ (hφ' n).2.mono fun z hz ↦ ENNReal.rpow_le_rpow hz hp.le) (hD p hp) (by
      filter_upwards [h, h2] with z h3 h4
      have h5 := (h3.comp (tendsto_inf.2 ⟨hu.comp hφ.tendsto_atTop,
        tendsto_comap_iff.2 h4⟩)).ennrpow_const p
      rwa [ENNReal.zero_rpow_of_pos hp] at h5)
  simpa using h3

/-- The family that is zero is null in every `Lᵖ`. -/
theorem isLpNull_zero : IsLpNull ν l fun _ _ ↦ 0 :=
  ⟨fun _ ↦ aemeasurable_const, fun p hp ↦ by
    simpa [ENNReal.zero_rpow_of_pos hp] using tendsto_const_nhds⟩

/-- A finite sum of null families is null. -/
theorem IsLpNull.sum {κ : Type*} (s : Finset κ) {f : κ → 𝒜 → α → ℝ≥0∞}
    (h : ∀ k ∈ s, IsLpNull ν l (f k)) : IsLpNull ν l fun a z ↦ ∑ k ∈ s, f k a z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLpNull_zero
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self k s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-! ### Convergence of vector valued functions -/

section Vector

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- The family `f` of vector valued functions **converges in every `Lᵖ`** to `f₀` along the filter
`l`: the members and the limit are almost everywhere strongly measurable, the limit has moments of
every order, and the integrals of `‖f a - f₀‖ ^ p` tend to zero for each `p > 0`. -/
structure TendstoInEveryLp (ν : Measure α) (f : 𝒜 → α → E) (l : Filter 𝒜) (f₀ : α → E) :
    Prop where
  aestronglyMeasurable : ∀ a, AEStronglyMeasurable (f a) ν
  aestronglyMeasurable_limit : AEStronglyMeasurable f₀ ν
  lintegral_ne_top : ∀ p : ℝ, 0 < p → ∫⁻ z, ‖f₀ z‖ₑ ^ p ∂ν ≠ ∞
  tendsto : ∀ p : ℝ, 0 < p → Tendsto (fun a ↦ ∫⁻ z, ‖f a z - f₀ z‖ₑ ^ p ∂ν) l (𝓝 0)

namespace TendstoInEveryLp

variable {f : 𝒜 → α → E} {f₀ : α → E}

/-- A family converges in every `Lᵖ` exactly if for every finite exponent `p ≠ 0` the limit is in
Mathlib's `Lᵖ` and the seminorm `eLpNorm` of the difference tends to zero; each member has to be
measurable. -/
theorem _root_.MathFinLib.tendstoInEveryLp_iff_eLpNorm :
    TendstoInEveryLp ν f l f₀ ↔ (∀ a, AEStronglyMeasurable (f a) ν) ∧ ∀ p : ℝ≥0∞, p ≠ 0 → p ≠ ∞ →
      MemLp f₀ p ν ∧ Tendsto (fun a ↦ eLpNorm (fun z ↦ f a z - f₀ z) p ν) l (𝓝 0) := by
  constructor
  · refine fun h ↦ ⟨h.aestronglyMeasurable, fun p h0 hp ↦ ⟨?_,
      (forall_tendsto_lintegral_rpow_iff_eLpNorm fun a ↦ (h.aestronglyMeasurable a).sub
        h.aestronglyMeasurable_limit).1 h.tendsto p h0 hp⟩⟩
    exact memLp_iff.2 ((eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top h0 hp
      h.aestronglyMeasurable_limit).2 (h.lintegral_ne_top _ (ENNReal.toReal_pos h0 hp)).lt_top)
  · intro h
    have h1 := (h.2 1 one_ne_zero ENNReal.one_ne_top).1.aestronglyMeasurable
    refine ⟨h.1, h1, fun p hp ↦ ?_, (forall_tendsto_lintegral_rpow_iff_eLpNorm fun a ↦
      (h.1 a).sub h1).2 fun p h0 hp ↦ (h.2 p h0 hp).2⟩
    have h2 := (h.2 (ENNReal.ofReal p) (by simpa using hp) ENNReal.ofReal_ne_top).1
    have h3 := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.2 hp).ne'
      ENNReal.ofReal_ne_top h1).1 h2.eLpNorm_lt_top
    rw [ENNReal.toReal_ofReal hp.le] at h3
    exact h3.ne

theorem isLpNull (h : TendstoInEveryLp ν f l f₀) : IsLpNull ν l fun a z ↦ ‖f a z - f₀ z‖ₑ :=
  ⟨fun a ↦ ((h.aestronglyMeasurable a).sub h.aestronglyMeasurable_limit).eNorm, h.tendsto⟩

theorem isLpBounded_limit (h : TendstoInEveryLp ν f l f₀) : IsLpBounded ν l fun _ z ↦ ‖f₀ z‖ₑ :=
  isLpBounded_const h.aestronglyMeasurable_limit.eNorm h.lintegral_ne_top

theorem isLpBounded (h : TendstoInEveryLp ν f l f₀) : IsLpBounded ν l fun a z ↦ ‖f a z‖ₑ :=
  (h.isLpNull.isLpBounded.add h.isLpBounded_limit).mono (fun a ↦ (h.aestronglyMeasurable a).eNorm)
    (Eventually.of_forall fun a ↦ ae_of_all _ fun z ↦ by
      simpa using eNorm_add_le (f a z - f₀ z) (f₀ z))

/-- The convergence from a null family above the distance to the limit. -/
theorem of_isLpNull {g : 𝒜 → α → ℝ≥0∞} (hg : IsLpNull ν l g)
    (hf : ∀ a, AEStronglyMeasurable (f a) ν) (hf₀ : AEStronglyMeasurable f₀ ν)
    (h₀ : ∀ p : ℝ, 0 < p → ∫⁻ z, ‖f₀ z‖ₑ ^ p ∂ν ≠ ∞)
    (h : ∀ᶠ a in l, ∀ᵐ z ∂ν, ‖f a z - f₀ z‖ₑ ≤ g a z) : TendstoInEveryLp ν f l f₀ :=
  ⟨hf, hf₀, h₀, (hg.mono (fun a ↦ ((hf a).sub hf₀).eNorm) h).tendsto⟩

/-- A Lipschitz function of a convergent family. -/
theorem comp_lipschitzWith [IsFiniteMeasure ν] (hf : TendstoInEveryLp ν f l f₀) {φ : E → F}
    {K : ℝ≥0} (hφ : LipschitzWith K φ) :
    TendstoInEveryLp ν (fun a z ↦ φ (f a z)) l fun z ↦ φ (f₀ z) := by
  have hs (x y : E) : ‖φ x - φ y‖ₑ ≤ K * ‖x - y‖ₑ := by
    simpa only [eDist_eq_eNorm_sub] using hφ x y
  have hc (C : ℝ≥0) : IsLpBounded ν (⊤ : Filter Unit) fun _ _ ↦ (C : ℝ≥0∞) :=
    isLpBounded_of_le (fun _ ↦ aemeasurable_const) (.of_forall fun _ ↦ ae_of_all _ fun _ ↦ le_rfl)
  refine of_isLpNull (hf.isLpNull.mul (g := fun _ _ ↦ (K : ℝ≥0∞)) (isLpBounded_of_le
      (fun _ ↦ aemeasurable_const) (.of_forall fun _ ↦ ae_of_all _ fun _ ↦ le_rfl)))
    (fun a ↦ hφ.continuous.comp_aestronglyMeasurable (hf.aestronglyMeasurable a))
    (hφ.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable_limit) (fun p hp ↦ ?_)
    (Eventually.of_forall fun a ↦ ae_of_all _ fun z ↦ ?_)
  · refine ne_top_of_le_ne_top ((((isLpBounded_const (l := (⊤ : Filter Unit))
      hf.aestronglyMeasurable_limit.eNorm hf.lintegral_ne_top).mul (hc K)).add
        (hc ‖φ 0‖₊)).lintegral_ne_top hp) (lintegral_mono fun z ↦ ENNReal.rpow_le_rpow ?_ hp.le)
    have h1 := hs (f₀ z) 0
    rw [sub_zero, mul_comm] at h1
    calc ‖φ (f₀ z)‖ₑ ≤ ‖φ (f₀ z) - φ 0‖ₑ + ‖φ 0‖ₑ := by
          simpa using eNorm_add_le (φ (f₀ z) - φ 0) (φ 0)
      _ ≤ _ := add_le_add h1 le_rfl
  · rw [mul_comm]
    exact hs _ _

/-- A family that converges in every `Lᵖ` of an image measure, composed with the map. -/
theorem comp_map {β : Type*} {mβ : MeasurableSpace β} {η : Measure β} {φ : β → α}
    (h : TendstoInEveryLp (η.map φ) f l f₀) (hφ : AEMeasurable φ η) :
    TendstoInEveryLp η (fun a z ↦ f a (φ z)) l fun z ↦ f₀ (φ z) :=
  ⟨fun a ↦ (h.aestronglyMeasurable a).comp_aemeasurable hφ,
    h.aestronglyMeasurable_limit.comp_aemeasurable hφ, fun p hp ↦ by
      rw [← lintegral_map' (h.aestronglyMeasurable_limit.eNorm.pow_const p) hφ]
      exact h.lintegral_ne_top p hp, (h.isLpNull.comp hφ).tendsto⟩

theorem integrable_limit (h : TendstoInEveryLp ν f l f₀) : Integrable f₀ ν :=
  ⟨h.aestronglyMeasurable_limit, (by simpa using h.lintegral_ne_top 1 one_pos :
    ∫⁻ z, ‖f₀ z‖ₑ ∂ν ≠ ∞).lt_top⟩

end TendstoInEveryLp

/-- **Differentiation under the integral, in the mean.** Let `ξ x` be integrable for every point `x`
of a normed space and let `D` be an integrable random linear map. If the error
`‖ξ (x + h) - ξ x - D h‖ / ‖h‖` is null in every `Lᵖ` as `h` tends to zero, then the integral of `D`
is the derivative of `x ↦ ∫ ξ x` at `x`. -/
theorem IsLpNull.hasFDerivAt_integral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedSpace ℝ E] {ξ : V → α → E} {D : α → V →L[ℝ] E} {x : V} (hξ : ∀ x, Integrable (ξ x) ν)
    (hD : Integrable D ν)
    (h : IsLpNull ν (𝓝 0) fun h z ↦ ‖ξ (x + h) z - ξ x z - D z h‖ₑ / ‖h‖ₑ) :
    HasFDerivAt (fun y ↦ ∫ z, ξ y z ∂ν) (∫ z, D z ∂ν) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [(h.tendsto 1 one_pos).eventually_le_const (ENNReal.ofReal_pos.2 hc)] with v hv
  simp only [ENNReal.rpow_one] at hv
  rw [ContinuousLinearMap.integral_apply hD, ← integral_sub (hξ _) (hξ _),
    ← integral_sub (f := fun z ↦ ξ (x + v) z - ξ x z) ((hξ _).sub (hξ _))
      (hD.apply_continuousLinearMap v),
    ← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_norm, ENNReal.ofReal_mul hc.le,
    ofReal_norm]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have h1 (z : α) : ‖ξ (x + v) z - ξ x z - D z v‖ₑ
      = ‖ξ (x + v) z - ξ x z - D z v‖ₑ / ‖v‖ₑ * ‖v‖ₑ := by
    rcases eq_or_ne v 0 with rfl | h0
    · simp
    · rw [ENNReal.div_mul_cancel (eNorm_ne_zero.2 h0) eNorm_ne_top]
  rw [lintegral_congr h1, lintegral_mul_const' _ _ eNorm_ne_top]
  gcongr

end Vector

/-! ### Paths and their values -/

section Paths

variable {F : Type*} [NormedAddCommGroup F] {T : ℝ≥0} {D : 𝒜 → ℝ≥0 → α → F}
  {D₀ : ℝ≥0 → α → F} {r : 𝒜 → ℝ≥0∞}

/-- If the maximum on `[0, T]` of a family of processes, divided by numbers `r a`, is null in every
`Lᵖ`, then so are the processes as functions of the point and of the time, for every finite
measure on `[0, T]`. -/
theorem IsLpNull.of_runningSup
    (h : IsLpNull ν l fun a x ↦ runningSup (fun s ↦ D a s x) T / r a)
    (hD : ∀ a s, StronglyMeasurable (D a s)) (hDc : ∀ a x, Continuous fun s ↦ D a s x)
    {η : Measure ℝ≥0} [IsFiniteMeasure η] (hη : ∀ᵐ s ∂η, s ≤ T) :
    IsLpNull (ν.prod η) l fun a z ↦ ‖D a z.2 z.1‖ₑ / r a :=
  (h.comp_fst η).mono (fun a ↦ (((stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (hDc a) (hD a)).comp_measurable measurable_swap).eNorm.div_const _).aemeasurable)
    (Eventually.of_forall fun a ↦ (Measure.quasiMeasurePreserving_snd.ae hη).mono fun z hz ↦
      ENNReal.div_le_div_right (enorm_le_runningSup (fun s ↦ D a s z.1) hz) _)

/-- If the maximum on `[0, T]` of a family of processes, divided by numbers `r a`, is bounded in
every `Lᵖ`, then so are the processes as functions of the point and of the time, for every finite
measure on `[0, T]`. -/
theorem IsLpBounded.of_runningSup
    (h : IsLpBounded ν l fun a x ↦ runningSup (fun s ↦ D a s x) T / r a)
    (hD : ∀ a s, StronglyMeasurable (D a s)) (hDc : ∀ a x, Continuous fun s ↦ D a s x)
    {η : Measure ℝ≥0} [IsFiniteMeasure η] (hη : ∀ᵐ s ∂η, s ≤ T) :
    IsLpBounded (ν.prod η) l fun a z ↦ ‖D a z.2 z.1‖ₑ / r a :=
  (h.comp_fst η).mono (fun a ↦ (((stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (hDc a) (hD a)).comp_measurable measurable_swap).eNorm.div_const _).aemeasurable)
    (Eventually.of_forall fun a ↦ (Measure.quasiMeasurePreserving_snd.ae hη).mono fun z hz ↦
      ENNReal.div_le_div_right (enorm_le_runningSup (fun s ↦ D a s z.1) hz) _)

/-- If the maximum on `[0, T]` of the distance of processes `D a` to a process `D₀` is null in every
`Lᵖ`, then `D a` converges to `D₀` in every `Lᵖ` as a function of the point and of the time, for
every finite measure on `[0, T]`. -/
theorem TendstoInEveryLp.of_runningSup
    (h : IsLpNull ν l fun a x ↦ runningSup (fun s ↦ D a s x - D₀ s x) T)
    (hD : ∀ a s, StronglyMeasurable (D a s)) (hDc : ∀ a x, Continuous fun s ↦ D a s x)
    (hD₀ : ∀ s, StronglyMeasurable (D₀ s)) (hD₀c : ∀ x, Continuous fun s ↦ D₀ s x)
    (hfin : ∀ p : ℝ, 0 < p → ∫⁻ x, runningSup (fun s ↦ D₀ s x) T ^ p ∂ν ≠ ∞)
    {η : Measure ℝ≥0} [IsFiniteMeasure η] (hη : ∀ᵐ s ∂η, s ≤ T) :
    TendstoInEveryLp (ν.prod η) (fun a z ↦ D a z.2 z.1) l fun z ↦ D₀ z.2 z.1 := by
  have hm {D : ℝ≥0 → α → F} (hD : ∀ s, StronglyMeasurable (D s))
      (hDc : ∀ x, Continuous fun s ↦ D s x) :
      AEStronglyMeasurable (fun z : α × ℝ≥0 ↦ D z.2 z.1) (ν.prod η) :=
    ((stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hDc hD).comp_measurable
      measurable_swap).aestronglyMeasurable
  refine ⟨fun a ↦ hm (hD a) (hDc a), hm hD₀ hD₀c, fun p hp ↦ ?_, ?_⟩
  · have h1 : IsLpBounded ν (⊤ : Filter Unit) fun _ x ↦ runningSup (fun s ↦ D₀ s x) T :=
      isLpBounded_const (measurable_runningSup hD₀ hD₀c measurable_const
        measurable_id).aemeasurable hfin
    have h2 := IsLpBounded.of_runningSup (D := fun _ : Unit ↦ D₀) (r := fun _ ↦ 1)
      (by simpa using h1) (fun _ ↦ hD₀) (fun _ ↦ hD₀c) hη
    simpa only [div_one] using h2.lintegral_ne_top hp
  · simpa using (IsLpNull.of_runningSup (r := fun _ ↦ 1) (by simpa using h)
      (fun a s ↦ (hD a s).sub (hD₀ s)) (fun a x ↦ (hDc a x).sub (hD₀c x)) hη).tendsto

end Paths

/-! ### Taylor's formula in every `Lᵖ` -/

section Taylor

variable {α 𝒜 V W E F : Type*} {mα : MeasurableSpace α} {ν : Measure α} [IsFiniteMeasure ν]
  {l : Filter 𝒜} [l.IsCountablyGenerated] {K : ℝ≥0} {r : 𝒜 → ℝ≥0∞}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W]
  [SecondCountableTopology W] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
  [BorelSpace F] [SecondCountableTopology F] {x v : 𝒜 → α → V} {x₀ : α → V}

/-- **The first-order formula in every `Lᵖ`**, on a finite measure space and for a countably
generated filter. Let the vectors `x a z` of a finite-dimensional space converge to `x₀ z` in every
`Lᵖ`, let `(x a - x₀) / r a` be bounded and let `(x a - x₀ - v a) / r a` be null in every `Lᵖ`, for
numbers `r a`. If `φ z v` and its derivative in `v` are jointly measurable, `φ z` is
`K`-Lipschitz for almost every `z`, and `φ z` is differentiable at `x₀ z` for almost every `z`,
then `(φ (x a) - φ x₀ - φ' x₀ (v a)) / r a` is null in every `Lᵖ`. -/
theorem IsLpNull.sub_sub_fderiv {φ : α → V → W} (hφ : Measurable (Function.uncurry φ))
    (hdm : Measurable (Function.uncurry fun z y ↦ fderiv ℝ (φ z) y))
    (hd : ∀ᵐ z ∂ν, DifferentiableAt ℝ (φ z) (x₀ z)) (hK : ∀ᵐ z ∂ν, LipschitzWith K (φ z))
    (hx : TendstoInEveryLp ν x l x₀)
    (hxr : IsLpBounded ν l fun a z ↦ ‖x a z - x₀ z‖ₑ / r a) (hv : ∀ a, AEStronglyMeasurable (v a) ν)
    (hxv : IsLpNull ν l fun a z ↦ ‖x a z - x₀ z - v a z‖ₑ / r a) :
    IsLpNull ν l fun a z ↦
      ‖φ z (x a z) - φ z (x₀ z) - fderiv ℝ (φ z) (x₀ z) (v a z)‖ₑ / r a := by
  have := FiniteDimensional.proper_real V
  have hx₀ := hx.aestronglyMeasurable_limit.aemeasurable
  have hφm {y : α → V} (hy : AEMeasurable y ν) : AEMeasurable (fun z ↦ φ z (y z)) ν :=
    hφ.comp_aemeasurable (aemeasurable_id.prodMk hy)
  have hd1 : AEMeasurable (fun z ↦ fderiv ℝ (φ z) (x₀ z)) ν :=
    hdm.comp_aemeasurable (aemeasurable_id.prodMk hx₀)
  have hρ : IsLpNull ν l fun a z ↦ remainderRatio (φ z) (x₀ z) (x a z - x₀ z) := by
    refine .of_tendsto hx.isLpNull (D := fun _ ↦ ((2 * K : ℝ≥0) : ℝ≥0∞)) (fun p hp ↦ ?_)
      (fun a ↦ (measurable_remainderRatio hφ hdm).comp_aemeasurable (aemeasurable_id.prodMk
        (hx₀.prodMk ((hx.aestronglyMeasurable a).aemeasurable.sub hx₀))))
      (Eventually.of_forall fun a ↦ hK.mono fun z hz ↦ remainderRatio_le hz _ _)
      (hd.mono fun z hz ↦ (tendsto_remainderRatio hz).comp ?_)
    · rw [lintegral_const]
      finiteness
    · rw [tendsto_zero_iff_eNorm_tendsto_zero]
      exact tendsto_comap.mono_left inf_le_right
  have hKb : IsLpBounded ν l fun _ _ ↦ (K : ℝ≥0∞) :=
    isLpBounded_of_le (C := K) (fun _ ↦ aemeasurable_const) (Eventually.of_forall fun _ ↦
      ae_of_all _ fun _ ↦ le_rfl)
  refine ((hρ.mul hxr).add (hxv.mul hKb)).mono (fun a ↦ ?_) (Eventually.of_forall fun a ↦ ?_)
  · exact (((hφm (hx.aestronglyMeasurable a).aemeasurable).sub (hφm hx₀)).sub
      (isBoundedBilinearMap_apply.continuous.measurable.comp_aemeasurable
        (hd1.prodMk (hv a).aemeasurable))).eNorm.div_const _
  · filter_upwards [hK] with z hz
    have h1 : φ z (x a z) - φ z (x₀ z) - fderiv ℝ (φ z) (x₀ z) (v a z)
        = (φ z (x₀ z + (x a z - x₀ z)) - φ z (x₀ z) - fderiv ℝ (φ z) (x₀ z) (x a z - x₀ z))
          + fderiv ℝ (φ z) (x₀ z) (x a z - x₀ z - v a z) := by
      rw [add_sub_cancel, map_sub _ (x a z - x₀ z)]
      abel
    rw [h1, ← mul_div_assoc, ← ENNReal.mul_div_right_comm, ← ENNReal.add_div,
      remainderRatio_mul_enorm]
    refine ENNReal.div_le_div_right ((eNorm_add_le _ _).trans (add_le_add_right ?_ _)) _
    rw [mul_comm]
    exact enorm_fderiv_apply_le_of_lipschitzWith hz _ _

/-- **The first-order formula for a product.** Under the hypotheses of `IsLpNull.sub_sub_fderiv` for
a field `φ` of linear maps on a finite-dimensional space, let `v a / r a` be bounded in every `Lᵖ`
and let `y a` converge to `y₀` in every `Lᵖ`. Then
`((φ (x a) - φ x₀) (y a) - φ' x₀ (v a) y₀) / r a` is null in every `Lᵖ`. -/
theorem IsLpNull.sub_apply_sub_fderiv_apply {φ : α → V → E →L[ℝ] F}
    (hφ : Measurable (Function.uncurry φ)) (hd : ∀ z, Differentiable ℝ (φ z))
    (hK : ∀ᵐ z ∂ν, LipschitzWith K (φ z)) (hx : TendstoInEveryLp ν x l x₀)
    (hxr : IsLpBounded ν l fun a z ↦ ‖x a z - x₀ z‖ₑ / r a) (hv : ∀ a, AEStronglyMeasurable (v a) ν)
    (hvr : IsLpBounded ν l fun a z ↦ ‖v a z‖ₑ / r a)
    (hxv : IsLpNull ν l fun a z ↦ ‖x a z - x₀ z - v a z‖ₑ / r a) {y : 𝒜 → α → E} {y₀ : α → E}
    (hy : TendstoInEveryLp ν y l y₀) :
    IsLpNull ν l fun a z ↦ ‖(φ z (x a z) - φ z (x₀ z)) (y a z)
      - fderiv ℝ (φ z) (x₀ z) (v a z) (y₀ z)‖ₑ / r a := by
  have hx₀ := hx.aestronglyMeasurable_limit.aemeasurable
  have hφm {y : α → V} (hy : AEMeasurable y ν) : AEMeasurable (fun z ↦ φ z (y z)) ν :=
    hφ.comp_aemeasurable (aemeasurable_id.prodMk hy)
  have hd1 : AEMeasurable (fun z ↦ fderiv ℝ (φ z) (x₀ z)) ν :=
    (measurable_fderiv_uncurry hφ hd).comp_aemeasurable (aemeasurable_id.prodMk hx₀)
  have hKb : IsLpBounded ν l fun _ _ ↦ (K : ℝ≥0∞) :=
    isLpBounded_of_le (C := K) (fun _ ↦ aemeasurable_const) (Eventually.of_forall fun _ ↦
      ae_of_all _ fun _ ↦ le_rfl)
  refine (((IsLpNull.sub_sub_fderiv hφ (measurable_fderiv_uncurry hφ hd)
      (ae_of_all _ fun z ↦ hd z (x₀ z)) hK hx hxr hv hxv).mul hy.isLpBounded).add
    (hy.isLpNull.mul (hKb.mul hvr))).mono (fun a ↦ ?_) (Eventually.of_forall fun a ↦ ?_)
  · exact ((isBoundedBilinearMap_apply.continuous.measurable.comp_aemeasurable
      (((hφm (hx.aestronglyMeasurable a).aemeasurable).sub (hφm hx₀)).prodMk
        (hy.aestronglyMeasurable a).aemeasurable)).sub
      (isBoundedBilinearMap_apply.continuous.measurable.comp_aemeasurable
        ((isBoundedBilinearMap_apply.continuous.measurable.comp_aemeasurable
          (hd1.prodMk (hv a).aemeasurable)).prodMk
            hy.aestronglyMeasurable_limit.aemeasurable))).eNorm.div_const _
  · filter_upwards [hK] with z hz
    have h1 : (φ z (x a z) - φ z (x₀ z)) (y a z) - fderiv ℝ (φ z) (x₀ z) (v a z) (y₀ z)
        = (φ z (x a z) - φ z (x₀ z) - fderiv ℝ (φ z) (x₀ z) (v a z)) (y a z)
          + fderiv ℝ (φ z) (x₀ z) (v a z) (y a z - y₀ z) := by
      rw [sub_apply _ (fderiv ℝ (φ z) (x₀ z) (v a z)), map_sub]
      abel
    rw [h1, ← ENNReal.mul_div_right_comm, ← mul_div_assoc, ← mul_div_assoc, ← ENNReal.add_div]
    refine ENNReal.div_le_div_right ((eNorm_add_le _ _).trans (add_le_add
      (ContinuousLinearMap.le_opENorm _ _)
      ((enorm_fderiv_apply_apply_le_of_lipschitzWith hz _ _ _).trans_eq (by ring)))) _

end Taylor

end MathFinLib
