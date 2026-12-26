/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Risk.ValueAtRisk
public import Mathlib.Data.EReal.Operations

/-!
# Lambda value at risk, and a sharing rule that is not one

Value at risk accepts the capital `x` for a loss `X` when `P(X > x)` is at most a fixed level.
**Lambda value at risk** lets the level depend on the capital, and a capacity `w` takes the place
of the probability: `ΛVaR^w(X) = inf {x | w(X > x) ≤ Λ(x)}` (`lambdaValueAtRisk`). For a
probability and a constant level it is value at risk (`lambdaValueAtRisk_const`).

Two agents who measure risk by `ρ₁` and `ρ₂` and share a loss `X` as well as they can need the
capital `inf {ρ₁(X₁) + ρ₂(X₂) | X₁ + X₂ = X}`, the **inf-convolution** (`infConvolution`). Liu and
Schied prove that the inf-convolution of two Lambda values at risk is a Lambda value at risk when
both functions `Λ` are increasing, or both decreasing, and ask whether this is true in general.

It is not (`exists_infConvolution_lambdaValueAtRisk_ne`). The reason is an order: `ΛVaR^w` compares
the losses `a + 𝟙_A` and `a + 𝟙_B` in the same direction for every cash amount `a`, the direction of
`w(A)` and `w(B)` (`lambdaValueAtRisk_const_add_indicator_mono`). In the example the agents hold
different beliefs, each tolerates more loss at some positions than at others, and the tolerances add
up for a loss on `A` at the capital `2` and for a loss on `B` at the capital `-1`. So `A` is the
better place for the loss after a payment of `2`, and `B` is after a payment of `-1`. Both functions
`Λ` of the example go up and come down again.

The two capacities are probabilities, and they differ. For agents with one common atomless
probability Liu, Tsanakas and Wei show that the inf-convolution is a Lambda value at risk also when
the functions are not monotone, under an attainability condition.

## Main definitions

* `IsCapacity`, `IsContinuousCapacity`: increasing set functions from `0` to `1`; continuity at `∅`.
* `lambdaValueAtRisk`: `inf {x | w(X > x) ≤ Λ(x)}` in the extended reals.
* `infConvolution`: the least total risk of two parts of a loss.

## Main results

* `isContinuousCapacity_real`: a probability measure is a continuous capacity.
* `lambdaValueAtRisk_const`: with a probability and the constant level `1 - α` it is `VaR_α`.
* `lambdaValueAtRisk_const_add_indicator_mono`: a set of smaller capacity is the better place for a
  loss, at every cash amount.
* `exists_infConvolution_lambdaValueAtRisk_ne`: an inf-convolution of two Lambda values at risk that
  is not a Lambda value at risk.

## References

* [Liu, Schied, *Lambda Value-at-Risk under ambiguity and risk sharing*][LiuSchied2025],
  Proposition 8 and the question after it
* [Liu, Tsanakas, Wei, *Risk sharing with Lambda value at risk under heterogeneous
  beliefs*][LiuTsanakasWei2026], Theorem 2

## Tags

Lambda value at risk, capacity, inf-convolution, risk sharing, heterogeneous beliefs, value at risk,
JEL D81, JEL G22, MSC 91G70
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal

namespace MathFinLib

variable {Ω : Type*}

section Capacity

variable [MeasurableSpace Ω]

/-! ### Capacities -/

/-- A **capacity**: a set function that increases on the measurable sets from `0` to `1`. -/
structure IsCapacity (w : Set Ω → ℝ) : Prop where
  empty : w ∅ = 0
  univ : w univ = 1
  mono : ∀ ⦃A B⦄, MeasurableSet A → MeasurableSet B → A ⊆ B → w A ≤ w B

/-- A capacity is **continuous** if it tends to `0` along measurable sets that decrease to `∅`. -/
structure IsContinuousCapacity (w : Set Ω → ℝ) : Prop extends IsCapacity w where
  tendsto_zero : ∀ A : ℕ → Set Ω, (∀ n, MeasurableSet (A n)) → Antitone A → ⋂ n, A n = ∅ →
    Tendsto (fun n ↦ w (A n)) atTop (𝓝 0)

/-- A probability measure is a continuous capacity. -/
theorem isContinuousCapacity_real (P : Measure Ω) [IsProbabilityMeasure P] :
    IsContinuousCapacity P.real where
  empty := measureReal_empty
  univ := probReal_univ
  mono _ _ _ _ h := measureReal_mono h
  tendsto_zero A hA hanti h := by
    have := tendsto_measure_iInter_atTop (μ := P) (fun n ↦ (hA n).nullMeasurableSet) hanti
      ⟨0, measure_ne_top P _⟩
    simpa [h, Measure.real, Function.comp_def] using
      (ENNReal.tendsto_toReal (measure_ne_top P _)).comp this

/-- For a continuous capacity a loss exceeds a large amount only on a set of small capacity. -/
lemma IsContinuousCapacity.exists_le {w : Set Ω → ℝ} (hw : IsContinuousCapacity w) {X : Ω → ℝ}
    (hX : Measurable X) {ε : ℝ} (hε : 0 < ε) : ∃ x : ℝ, w {ω | x < X ω} ≤ ε := by
  have h := hw.tendsto_zero (fun n : ℕ ↦ {ω | (n : ℝ) < X ω})
    (fun n ↦ measurableSet_lt measurable_const hX)
    (fun m n hmn ω (hω : (n : ℝ) < X ω) ↦ (Nat.cast_le.2 hmn).trans_lt hω)
    (eq_empty_of_forall_notMem fun ω hω ↦ by
      obtain ⟨n, hn⟩ := exists_nat_ge (X ω)
      exact hn.not_gt (mem_iInter.1 hω n))
  obtain ⟨n, hn⟩ := (h.eventually_le_const hε).exists
  exact ⟨n, hn⟩

end Capacity

/-! ### Lambda value at risk -/

/-- The **Lambda value at risk** of a loss `X` for a capacity `w` and a function `Λ` of levels: the
least capital `x` with `w(X > x) ≤ Λ(x)`, as an infimum in the extended reals. -/
noncomputable def lambdaValueAtRisk (w : Set Ω → ℝ) (Λ : ℝ → ℝ) (X : Ω → ℝ) : EReal :=
  sInf {r | ∃ x : ℝ, w {ω | x < X ω} ≤ Λ x ∧ r = x}

variable {w : Set Ω → ℝ} {Λ : ℝ → ℝ} {X : Ω → ℝ}

lemma lambdaValueAtRisk_le {x : ℝ} (h : w {ω | x < X ω} ≤ Λ x) : lambdaValueAtRisk w Λ X ≤ x :=
  sInf_le ⟨x, h, rfl⟩

lemma le_lambdaValueAtRisk {c : EReal} (h : ∀ x : ℝ, w {ω | x < X ω} ≤ Λ x → c ≤ x) :
    c ≤ lambdaValueAtRisk w Λ X :=
  le_sInf fun _ ⟨x, hx, hr⟩ ↦ hr ▸ h x hx

/-- **For a probability and the constant level `1 - α` it is value at risk** at the confidence level
`α`. -/
theorem lambdaValueAtRisk_const [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X) {α : ℝ} (hα : α ∈ Ioo 0 1) :
    lambdaValueAtRisk P.real (fun _ ↦ 1 - α) X = valueAtRisk X P α := by
  have h (x : ℝ) : P.real {ω | x < X ω} ≤ 1 - α ↔ valueAtRisk X P α ≤ x := by
    rw [valueAtRisk_le_iff hX.aemeasurable hα,
      show {ω | x < X ω} = {ω | X ω ≤ x}ᶜ by ext; simp,
      probReal_compl_eq_one_sub (measurableSet_le hX measurable_const)]
    constructor <;> intro h <;> linarith
  exact le_antisymm (lambdaValueAtRisk_le ((h _).2 le_rfl))
    (le_lambdaValueAtRisk fun x hx ↦ EReal.coe_le_coe_iff.2 ((h x).1 hx))

/-- The loss `a + 𝟙_A` exceeds `x` everywhere if `x < a`, on `A` if `a ≤ x < a + 1`, and nowhere
otherwise. -/
lemma setOf_lt_const_add_indicator (a x : ℝ) (A : Set Ω) :
    {ω | x < a + A.indicator 1 ω} = if x < a then univ else if x < a + 1 then A else ∅ := by
  ext ω
  by_cases hω : ω ∈ A <;> split_ifs <;> simp [hω] <;> linarith

/-- **A set of smaller capacity is the better place for a loss, at every cash amount `a`.** No
property of `w` or `Λ` is used. -/
theorem lambdaValueAtRisk_const_add_indicator_mono (w : Set Ω → ℝ) (Λ : ℝ → ℝ) {A B : Set Ω}
    (h : w A ≤ w B) (a : ℝ) :
    lambdaValueAtRisk w Λ (fun ω ↦ a + A.indicator 1 ω) ≤
      lambdaValueAtRisk w Λ (fun ω ↦ a + B.indicator 1 ω) := by
  refine le_lambdaValueAtRisk fun x hx ↦ lambdaValueAtRisk_le ?_
  rw [setOf_lt_const_add_indicator] at hx ⊢
  split_ifs at hx ⊢
  exacts [hx, h.trans hx, hx]

/-! ### Sharing a loss -/

/-- The **inf-convolution** of two risk measures on a class `𝒳` of losses: the least total risk of
two parts of the loss. -/
noncomputable def infConvolution (𝒳 : Set (Ω → ℝ)) (ρ₁ ρ₂ : (Ω → ℝ) → EReal) (X : Ω → ℝ) : EReal :=
  sInf {r | ∃ X₁ ∈ 𝒳, ∃ X₂ ∈ 𝒳, X₁ + X₂ = X ∧ r = ρ₁ X₁ + ρ₂ X₂}

lemma infConvolution_le {𝒳 : Set (Ω → ℝ)} {ρ₁ ρ₂ : (Ω → ℝ) → EReal} {X₁ X₂ : Ω → ℝ} (h₁ : X₁ ∈ 𝒳)
    (h₂ : X₂ ∈ 𝒳) (h : X₁ + X₂ = X) : infConvolution 𝒳 ρ₁ ρ₂ X ≤ ρ₁ X₁ + ρ₂ X₂ :=
  sInf_le ⟨X₁, h₁, X₂, h₂, h, rfl⟩

section LowerBound

variable [MeasurableSpace Ω] {w₁ w₂ : Set Ω → ℝ} {Λ₁ Λ₂ : ℝ → ℝ} {ε c : ℝ}

/-- A lower bound for all pairs of acceptable amounts of capital bounds the sum of the two risks. -/
lemma le_lambdaValueAtRisk_add (hw₁ : IsContinuousCapacity w₁) (hw₂ : IsContinuousCapacity w₂)
    (hε : 0 < ε) (hΛ₁ : ∀ x, ε ≤ Λ₁ x) (hΛ₂ : ∀ x, ε ≤ Λ₂ x) {X₁ X₂ : Ω → ℝ} (hX₁ : Measurable X₁)
    (hX₂ : Measurable X₂)
    (h : ∀ x y : ℝ, w₁ {ω | x < X₁ ω} ≤ Λ₁ x → w₂ {ω | y < X₂ ω} ≤ Λ₂ y → c ≤ x + y) :
    (c : EReal) ≤ lambdaValueAtRisk w₁ Λ₁ X₁ + lambdaValueAtRisk w₂ Λ₂ X₂ := by
  obtain ⟨x₀, hx₀⟩ := hw₁.exists_le hX₁ hε
  obtain ⟨y₀, hy₀⟩ := hw₂.exists_le hX₂ hε
  replace hx₀ := hx₀.trans (hΛ₁ x₀)
  replace hy₀ := hy₀.trans (hΛ₂ y₀)
  have hr {y : ℝ} (hy : w₂ {ω | y < X₂ ω} ≤ Λ₂ y) :
      ((c - y : ℝ) : EReal) ≤ lambdaValueAtRisk w₁ Λ₁ X₁ :=
    le_lambdaValueAtRisk fun x hx ↦ EReal.coe_le_coe_iff.2 (by linarith [h x y hx hy])
  obtain ⟨r, hr'⟩ : ∃ r : ℝ, lambdaValueAtRisk w₁ Λ₁ X₁ = r :=
    ⟨_, (EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) (lambdaValueAtRisk_le hx₀))
      (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hr hy₀))).symm⟩
  have hs : ((c - r : ℝ) : EReal) ≤ lambdaValueAtRisk w₂ Λ₂ X₂ :=
    le_lambdaValueAtRisk fun y hy ↦ by
      have := hr hy
      rw [hr', EReal.coe_le_coe_iff] at this
      exact EReal.coe_le_coe_iff.2 (by linarith)
  calc (c : EReal) = r + (c - r : ℝ) := by rw [← EReal.coe_add]; congr 1; ring
    _ ≤ _ := by rw [hr']; gcongr

/-- A lower bound for the inf-convolution. If the parts `X₁` and `X₂` of the loss `X` have the
capitals `x` and `y`, then `{X > x + y}` is covered by `{X₁ > x}` and `{X₂ > y}`. -/
lemma le_infConvolution_lambdaValueAtRisk (hw₁ : IsContinuousCapacity w₁)
    (hw₂ : IsContinuousCapacity w₂) (hε : 0 < ε) (hΛ₁ : ∀ x, ε ≤ Λ₁ x) (hΛ₂ : ∀ x, ε ≤ Λ₂ x)
    {𝒳 : Set (Ω → ℝ)} (h𝒳 : ∀ X ∈ 𝒳, Measurable X)
    (h : ∀ (x y : ℝ) (C D : Set Ω), MeasurableSet C → MeasurableSet D → w₁ C ≤ Λ₁ x → w₂ D ≤ Λ₂ y →
      {ω | x + y < X ω} ⊆ C ∪ D → c ≤ x + y) :
    (c : EReal) ≤ infConvolution 𝒳 (lambdaValueAtRisk w₁ Λ₁) (lambdaValueAtRisk w₂ Λ₂) X := by
  refine le_sInf ?_
  rintro - ⟨X₁, h₁, X₂, h₂, rfl, rfl⟩
  refine le_lambdaValueAtRisk_add hw₁ hw₂ hε hΛ₁ hΛ₂ (h𝒳 _ h₁) (h𝒳 _ h₂) fun x y hx hy ↦
    h x y _ _ (measurableSet_lt measurable_const (h𝒳 _ h₁))
      (measurableSet_lt measurable_const (h𝒳 _ h₂)) hx hy fun ω (hω : x + y < X₁ ω + X₂ ω) ↦ ?_
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hcon
  linarith

end LowerBound

/-! ### Two agents with different beliefs -/

namespace TwoBeliefs

/-- The measure on `(0, 4]` with the densities `a`, `b`, `c` and `d` on the four unit intervals. -/
noncomputable def blockLaw (a b c d : ℝ≥0) : Measure ℝ :=
  a • volume.restrict (Ioc 0 1) + b • volume.restrict (Ioc 1 2) + c • volume.restrict (Ioc 2 3) +
    d • volume.restrict (Ioc 3 4)

instance (a b c d : ℝ≥0) : IsFiniteMeasure (blockLaw a b c d) := by
  unfold blockLaw
  infer_instance

private lemma blockLaw_real (a b c d : ℝ≥0) {S : Set ℝ} (hS : MeasurableSet S) :
    (blockLaw a b c d).real S = a * volume.real (S ∩ Ioc 0 1) + b * volume.real (S ∩ Ioc 1 2) +
      c * volume.real (S ∩ Ioc 2 3) + d * volume.real (S ∩ Ioc 3 4) := by
  rw [blockLaw, measureReal_add_apply, measureReal_add_apply, measureReal_add_apply]
  simp [measureReal_restrict_apply hS]

private lemma isProbabilityMeasure_blockLaw {a b c d : ℝ≥0} (h : (a + b + c + d : ℝ) = 1) :
    IsProbabilityMeasure (blockLaw a b c d) := by
  rw [isProbabilityMeasure_iff_real, blockLaw_real _ _ _ _ .univ]
  simp only [univ_inter, Real.volume_real_Ioc]
  norm_num [h]

private lemma blockLaw_absolutelyContinuous (a b c d : ℝ≥0) : blockLaw a b c d ≪ volume := by
  have h (e : ℝ≥0) (S : Set ℝ) : e • volume.restrict S ≪ (volume : Measure ℝ) :=
    Measure.restrict_le_self.absolutelyContinuous.smul_left e
  exact (((h _ _).add_left (h _ _)).add_left (h _ _)).add_left (h _ _)

/-- The belief of the first agent. -/
noncomputable def belief₁ : Measure ℝ := blockLaw (1 / 10) (2 / 5) (3 / 10) (1 / 5)

/-- The belief of the second agent. -/
noncomputable def belief₂ : Measure ℝ := blockLaw (3 / 10) (1 / 5) (1 / 10) (2 / 5)

instance : IsProbabilityMeasure belief₁ := isProbabilityMeasure_blockLaw (by norm_num)

instance : IsProbabilityMeasure belief₂ := isProbabilityMeasure_blockLaw (by norm_num)

/-- The levels of the first agent: `1/5` on `[0, 1)`, `1/10` on `[1, 2)` and `1/20` elsewhere. -/
noncomputable def tolerance₁ (x : ℝ) : ℝ :=
  if x ∈ Ico 0 1 then 1 / 5 else if x ∈ Ico 1 2 then 1 / 10 else 1 / 20

/-- The levels of the second agent: `1/5` on `[0, 1)`, `1/10` on `[-1, 0)` and `1/20` elsewhere. -/
noncomputable def tolerance₂ (x : ℝ) : ℝ :=
  if x ∈ Ico 0 1 then 1 / 5 else if x ∈ Ico (-1) 0 then 1 / 10 else 1 / 20

private lemma tolerance₁_mem (x : ℝ) : tolerance₁ x ∈ Icc (1 / 20) (1 / 5) := by
  unfold tolerance₁
  split_ifs <;> norm_num

private lemma tolerance₂_mem (x : ℝ) : tolerance₂ x ∈ Icc (1 / 20) (1 / 5) := by
  unfold tolerance₂
  split_ifs <;> norm_num

/-- Two sets that cover a unit interval have parts of total length at least `1` in it. -/
lemma one_le_volume_add {C D : Set ℝ} {a b : ℝ} (hab : b = a + 1) (h : Ioc a b ⊆ C ∪ D) :
    1 ≤ volume.real (C ∩ Ioc a b) + volume.real (D ∩ Ioc a b) := by
  calc (1 : ℝ) = volume.real (Ioc a b) := by simp [hab]
    _ ≤ volume.real (C ∩ Ioc a b ∪ D ∩ Ioc a b) :=
      measureReal_mono (by rw [← union_inter_distrib_right]; exact subset_inter h subset_rfl)
        ((measure_mono (union_subset inter_subset_right inter_subset_right)).trans_lt
          measure_Ioc_lt_top).ne
    _ ≤ _ := measureReal_union_le _ _

section Cover

variable {C D : Set ℝ} {x y : ℝ}

/-- The agents cover `(0, 2]` with the levels `p` and `q` only if `p + 2 q ≥ 1/2`: the second needs
a high level, and the first at least a middle one. -/
private lemma half_le_of_cover_left (hC : MeasurableSet C) (hD : MeasurableSet D)
    (h : Ioc 0 2 ⊆ C ∪ D) :
    1 / 2 ≤ belief₁.real C + 2 * belief₂.real D := by
  rw [belief₁, belief₂, blockLaw_real _ _ _ _ hC, blockLaw_real _ _ _ _ hD]
  have h₀ := one_le_volume_add (a := 0) (b := 1) (by norm_num)
    ((Ioc_subset_Ioc_right (by norm_num)).trans h)
  have h₁ := one_le_volume_add (a := 1) (b := 2) (by norm_num)
    ((Ioc_subset_Ioc_left (by norm_num)).trans h)
  push_cast
  linarith [measureReal_nonneg (μ := volume) (s := C ∩ Ioc 0 1),
    measureReal_nonneg (μ := volume) (s := D ∩ Ioc 0 1),
    measureReal_nonneg (μ := volume) (s := C ∩ Ioc 2 3),
    measureReal_nonneg (μ := volume) (s := D ∩ Ioc 2 3),
    measureReal_nonneg (μ := volume) (s := C ∩ Ioc 3 4),
    measureReal_nonneg (μ := volume) (s := D ∩ Ioc 3 4)]

/-- The agents cover `(2, 4]` with the levels `p` and `q` only if `2 p + q ≥ 1/2`. -/
private lemma half_le_of_cover_right (hC : MeasurableSet C) (hD : MeasurableSet D)
    (h : Ioc 2 4 ⊆ C ∪ D) :
    1 / 2 ≤ 2 * belief₁.real C + belief₂.real D := by
  rw [belief₁, belief₂, blockLaw_real _ _ _ _ hC, blockLaw_real _ _ _ _ hD]
  have h₀ := one_le_volume_add (a := 2) (b := 3) (by norm_num)
    ((Ioc_subset_Ioc_right (by norm_num)).trans h)
  have h₁ := one_le_volume_add (a := 3) (b := 4) (by norm_num)
    ((Ioc_subset_Ioc_left (by norm_num)).trans h)
  push_cast
  linarith [measureReal_nonneg (μ := volume) (s := C ∩ Ioc 0 1),
    measureReal_nonneg (μ := volume) (s := D ∩ Ioc 0 1),
    measureReal_nonneg (μ := volume) (s := C ∩ Ioc 1 2),
    measureReal_nonneg (μ := volume) (s := D ∩ Ioc 1 2),
    measureReal_nonneg (μ := volume) (s := C ∩ Ioc 2 3),
    measureReal_nonneg (μ := volume) (s := D ∩ Ioc 2 3)]

/-- The agents never cover the whole line. -/
private lemma not_univ_subset (hC : MeasurableSet C) (hD : MeasurableSet D)
    (hx : belief₁.real C ≤ tolerance₁ x) (hy : belief₂.real D ≤ tolerance₂ y) :
    ¬ univ ⊆ C ∪ D := by
  intro h
  rw [univ_subset_iff] at h
  have hl := measureReal_union_le (μ := belief₁) C D
  have h₀ := one_le_volume_add (a := 0) (b := 1) (by norm_num) (h ▸ subset_univ _)
  have h₁ := one_le_volume_add (a := 1) (b := 2) (by norm_num) (h ▸ subset_univ _)
  have h₂ := one_le_volume_add (a := 2) (b := 3) (by norm_num) (h ▸ subset_univ _)
  have h₃ := one_le_volume_add (a := 3) (b := 4) (by norm_num) (h ▸ subset_univ _)
  replace hx := hx.trans (tolerance₁_mem x).2
  replace hy := hy.trans (tolerance₂_mem y).2
  rw [belief₁, blockLaw_real _ _ _ _ hC] at hx
  rw [belief₂, blockLaw_real _ _ _ _ hD] at hy
  push_cast at hx hy
  linarith [measureReal_nonneg (μ := volume) (s := C ∩ Ioc 0 1),
    measureReal_nonneg (μ := volume) (s := D ∩ Ioc 0 1),
    measureReal_nonneg (μ := volume) (s := C ∩ Ioc 1 2),
    measureReal_nonneg (μ := volume) (s := D ∩ Ioc 1 2),
    measureReal_nonneg (μ := volume) (s := C ∩ Ioc 2 3),
    measureReal_nonneg (μ := volume) (s := D ∩ Ioc 2 3),
    measureReal_nonneg (μ := volume) (s := C ∩ Ioc 3 4),
    measureReal_nonneg (μ := volume) (s := D ∩ Ioc 3 4)]

/-- The agents cover `(0, 2]` only at amounts of capital with a nonnegative sum. -/
private lemma nonneg_of_cover_left (hC : MeasurableSet C) (hD : MeasurableSet D)
    (hx : belief₁.real C ≤ tolerance₁ x) (hy : belief₂.real D ≤ tolerance₂ y)
    (h : Ioc 0 2 ⊆ C ∪ D) : 0 ≤ x + y := by
  have := half_le_of_cover_left hC hD h
  unfold tolerance₁ at hx
  unfold tolerance₂ at hy
  split_ifs at hx hy with h₁ h₂ h₂ h₃ h₄ h₅ h₆ <;> simp only [mem_Ico] at * <;> linarith

/-- The agents cover `(2, 4]` only at amounts of capital that add to less than `2`. -/
private lemma lt_two_of_cover_right (hC : MeasurableSet C) (hD : MeasurableSet D)
    (hx : belief₁.real C ≤ tolerance₁ x) (hy : belief₂.real D ≤ tolerance₂ y)
    (h : Ioc 2 4 ⊆ C ∪ D) : x + y < 2 := by
  have := half_le_of_cover_right hC hD h
  unfold tolerance₁ at hx
  unfold tolerance₂ at hy
  split_ifs at hx hy with h₁ h₂ h₂ h₃ h₄ h₅ h₆ <;> simp only [mem_Ico] at * <;> linarith

end Cover

/-- The total risk of the two agents when the first takes the loss `x + 𝟙_C` and the second the loss
`y + 𝟙_D`, and the capitals `x` and `y` are acceptable for them. -/
private lemma infConvolution_belief_le {𝒳 : Set (ℝ → ℝ)}
    (h𝒳 : ∀ X, Measurable X → (∃ C, ∀ ω, |X ω| ≤ C) → X ∈ 𝒳) {C D : Set ℝ} (hC : MeasurableSet C)
    (hD : MeasurableSet D) (hCD : Disjoint C D) {x y : ℝ} (hx : belief₁.real C ≤ tolerance₁ x)
    (hy : belief₂.real D ≤ tolerance₂ y) :
    infConvolution 𝒳 (lambdaValueAtRisk belief₁.real tolerance₁)
      (lambdaValueAtRisk belief₂.real tolerance₂) (fun ω ↦ x + y + (C ∪ D).indicator 1 ω) ≤
        (x + y : ℝ) := by
  have hm {S : Set ℝ} (hS : MeasurableSet S) (a : ℝ) : (fun ω ↦ a + S.indicator 1 ω) ∈ 𝒳 := by
    refine h𝒳 _ (measurable_const.add (measurable_one.indicator hS)) ⟨|a| + 1, fun ω ↦ ?_⟩
    refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
    by_cases h : ω ∈ S <;> simp [h]
  have hl {w : Set ℝ → ℝ} {Λ : ℝ → ℝ} {S : Set ℝ} {a : ℝ} (h : w S ≤ Λ a) :
      lambdaValueAtRisk w Λ (fun ω ↦ a + S.indicator 1 ω) ≤ a :=
    lambdaValueAtRisk_le (by rw [setOf_lt_const_add_indicator]; simpa using h)
  rw [EReal.coe_add]
  refine (infConvolution_le (hm hC x) (hm hD y) ?_).trans (add_le_add (hl hx) (hl hy))
  ext ω
  simp only [Pi.add_apply, indicator_union_of_disjoint hCD]
  ring

end TwoBeliefs

open TwoBeliefs in
/-- **The inf-convolution of two Lambda values at risk need not be a Lambda value at risk.** Two
agents hold beliefs with bounded densities and use levels between `1/20` and `1/5`. For no set
function `w` and no function `Λ` is the least total risk of a shared loss equal to `ΛVaR^w` for all
losses, whatever class of losses that contains the bounded ones is used.

After a payment of `2` the agents bear a loss on `(0, 2]` at no more capital, and a loss on `(2, 4]`
only at the capital `3`. After a payment of `-1` it is the other way round. -/
theorem exists_infConvolution_lambdaValueAtRisk_ne :
    ∃ P₁ P₂ : Measure ℝ, IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P₂ ∧ P₁ ≪ volume ∧
      P₂ ≪ volume ∧ ∃ Λ₁ Λ₂ : ℝ → ℝ, (∀ x, Λ₁ x ∈ Icc (1 / 20) (1 / 5)) ∧
        (∀ x, Λ₂ x ∈ Icc (1 / 20) (1 / 5)) ∧
        ∀ 𝒳 : Set (ℝ → ℝ), (∀ X ∈ 𝒳, Measurable X) →
          (∀ X, Measurable X → (∃ C, ∀ ω, |X ω| ≤ C) → X ∈ 𝒳) →
          ∀ (w : Set ℝ → ℝ) (Λ : ℝ → ℝ), ∃ X ∈ 𝒳,
            infConvolution 𝒳 (lambdaValueAtRisk P₁.real Λ₁) (lambdaValueAtRisk P₂.real Λ₂) X ≠
              lambdaValueAtRisk w Λ X := by
  refine ⟨belief₁, belief₂, inferInstance, inferInstance, blockLaw_absolutelyContinuous _ _ _ _,
    blockLaw_absolutelyContinuous _ _ _ _, tolerance₁, tolerance₂, tolerance₁_mem, tolerance₂_mem,
    fun 𝒳 hm hb w Λ ↦ ?_⟩
  set R := infConvolution 𝒳 (lambdaValueAtRisk belief₁.real tolerance₁)
    (lambdaValueAtRisk belief₂.real tolerance₂) with hR
  by_contra! hcon
  have hX (a : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
      R (fun ω ↦ a + S.indicator 1 ω) = lambdaValueAtRisk w Λ (fun ω ↦ a + S.indicator 1 ω) := by
    refine hcon _ (hb _ (measurable_const.add (measurable_one.indicator hS)) ⟨|a| + 1, fun ω ↦ ?_⟩)
    refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
    by_cases h : ω ∈ S <;> simp [h]
  have hlow {a c : ℝ} (hc : c ≤ a + 1) {S : Set ℝ} (h : ∀ (x y : ℝ) (C D : Set ℝ), MeasurableSet C →
      MeasurableSet D → belief₁.real C ≤ tolerance₁ x → belief₂.real D ≤ tolerance₂ y →
      S ⊆ C ∪ D → a ≤ x + y → c ≤ x + y) : (c : EReal) ≤ R (fun ω ↦ a + S.indicator 1 ω) := by
    refine le_infConvolution_lambdaValueAtRisk (isContinuousCapacity_real _)
      (isContinuousCapacity_real _) (ε := 1 / 20) (by norm_num) (fun x ↦ (tolerance₁_mem x).1)
      (fun x ↦ (tolerance₂_mem x).1) hm fun x y C D hC hD hx hy hs ↦ ?_
    rw [setOf_lt_const_add_indicator] at hs
    split_ifs at hs with h₁ h₂
    · exact absurd hs (not_univ_subset hC hD hx hy)
    · exact h x y C D hC hD hx hy hs (not_lt.1 h₁)
    · exact hc.trans (not_lt.1 h₂)
  have hup {S C D : Set ℝ} (hC : MeasurableSet C) (hD : MeasurableSet D) (hCD : Disjoint C D)
      {a x y : ℝ} (ha : x + y = a) (hS : C ∪ D = S) (hx : belief₁.real C ≤ tolerance₁ x)
      (hy : belief₂.real D ≤ tolerance₂ y) : R (fun ω ↦ a + S.indicator 1 ω) ≤ a := by
    subst ha hS
    exact infConvolution_belief_le hb hC hD hCD hx hy
  obtain h | h := le_total (w (Ioc 0 2)) (w (Ioc 2 4))
  · have h₀ : ((0 : ℝ) : EReal) ≤ R (fun ω ↦ -1 + (Ioc 0 2).indicator 1 ω) :=
      hlow (by norm_num) fun x y C D hC hD hx hy hs _ ↦ nonneg_of_cover_left hC hD hx hy hs
    have h₁ : R (fun ω ↦ -1 + (Ioc 2 4).indicator 1 ω) ≤ (-1 : ℝ) :=
      hup (C := Ioc 3 4) (D := Ioc 2 3) (x := 0) (y := -1) measurableSet_Ioc measurableSet_Ioc
        (Ioc_disjoint_Ioc_of_le le_rfl).symm (by norm_num)
        (by rw [union_comm, Ioc_union_Ioc_eq_Ioc] <;> norm_num)
        (by rw [belief₁, blockLaw_real _ _ _ _ measurableSet_Ioc, tolerance₁]
            norm_num [Ioc_inter_Ioc])
        (by rw [belief₂, blockLaw_real _ _ _ _ measurableSet_Ioc, tolerance₂]
            norm_num [Ioc_inter_Ioc])
    rw [hX _ measurableSet_Ioc] at h₀ h₁
    have := EReal.coe_le_coe_iff.1
      (h₀.trans ((lambdaValueAtRisk_const_add_indicator_mono w Λ h (-1)).trans h₁))
    norm_num at this
  · have h₀ : ((3 : ℝ) : EReal) ≤ R (fun ω ↦ 2 + (Ioc 2 4).indicator 1 ω) :=
      hlow (by norm_num) fun x y C D hC hD hx hy hs ha ↦
        absurd (lt_two_of_cover_right hC hD hx hy hs) ha.not_gt
    have h₁ : R (fun ω ↦ 2 + (Ioc 0 2).indicator 1 ω) ≤ (2 : ℝ) :=
      hup (C := Ioc 0 1) (D := Ioc 1 2) (x := 3 / 2) (y := 1 / 2) measurableSet_Ioc
        measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl) (by norm_num)
        (by rw [Ioc_union_Ioc_eq_Ioc] <;> norm_num)
        (by rw [belief₁, blockLaw_real _ _ _ _ measurableSet_Ioc, tolerance₁]
            norm_num [Ioc_inter_Ioc])
        (by rw [belief₂, blockLaw_real _ _ _ _ measurableSet_Ioc, tolerance₂]
            norm_num [Ioc_inter_Ioc])
    rw [hX _ measurableSet_Ioc] at h₀ h₁
    have := EReal.coe_le_coe_iff.1
      (h₀.trans ((lambdaValueAtRisk_const_add_indicator_mono w Λ h 2).trans h₁))
    norm_num at this

end MathFinLib
