/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import BrownianMotion.Auxiliary.Adapted
public import BrownianMotion.StochasticIntegral.Cadlag
public import BrownianMotion.StochasticIntegral.Jump
public import MathFinLib.Probability.Analysis.VectorMeasurePrimitive
public import MathFinLib.Probability.Brownian.UnifPart
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Order.SuccPred.IntervalSucc

/-!
# Right-continuous paths of finite variation: jumps, chain rule, Riemann sums

Let `ν` be a right-continuous path of finite variation on `ℝ≥0` and `dν` its Stieltjes measure
(`BoundedVariationOn.vectorMeasure`). The atoms of `dν` are the jumps, and there are countably many.
So an integral over `(0, t]` is the integral off the jump times plus a convergent sum over the
jumps. The jump times may accumulate, and they are never listed in order.

**Chain rule.** For a real path `a` and a function `f` with a continuous difference quotient `D`,
the measure of `f ∘ a` has the density `D (a_{s-}) (a_s)` with respect to `da`. This covers the
jumps and the rest in one formula. On a cell `(t_k, t_{k+1}]` of the uniform partition the increment
of `f ∘ a` is the integral of the constant `D (a_{t_k}) (a_{t_{k+1}})` against `da`. For `s` in the
cell, `t_k` tends to `s` strictly from the left and `t_{k+1}` from the right, so the constants
converge to the density, and dominated convergence applies.

**Riemann sums.** For a path `X` that is continuous on `[0, t]`, the sums
`∑ₖ ν(tₖ) (X(tₖ₊₁) - X(tₖ))` along the uniform partition converge to
`ν_t X_t - ν_0 X_0 - ∫_{(0,t]} X dν`. Summation by parts turns them into sums of
`X(tₖ₊₁) (ν(tₖ₊₁) - ν(tₖ))`, which are integrals of step functions close to `X`.

`FiniteVariationIntegral` integrates against a continuous adapted path of locally finite variation.
Here one path is fixed, and it may jump.

The jump `Function.jump` of a path and the set `leftJumpSet` of its jump times are those of the
BrownianMotion package. On `ℝ≥0` no time has a predecessor, so the jump is the value less the left
limit (`jump_eq_sub_leftLim`). Mathlib's `VectorMeasure/IntegrationByParts` has the product rule for
two paths of bounded variation. The chain rule here is for one path and a function with a continuous
difference quotient, and the Riemann sums are against a path that is only continuous.

## Main results

* `measurable_uncurry_of_rightContinuous`: joint measurability of a right-continuous process.
* `isCadlag_of_forall_eqOn`, `locallyBoundedVariationOn_of_forall_eqOn`: a path which agrees on each
  `[0, T]` with a càdlàg path, or with one of locally bounded variation, is one.
* `countable_leftJumpSet`, `vectorMeasure_singleton_eq_jump`: the jumps are the atoms.
* `stronglyMeasurable_jump`, `summable_norm_jump`: the jumps are measurable in time and absolutely
  summable.
* `hasSum_leftJumpSet`: the splitting into jumps and the rest, for a general pairing.
* `setIntegral_differenceQuotient`, `vectorMeasure_comp_eq_withDensity`: the chain rule with jumps,
  for the path and for the measure.
* `vectorMeasure_clm_comp`, `setIntegral_clm_comp`: linear images of a path.
* `jump_inner`, `leftJumpSet_inner_subset`: the jumps of a component `⟪l, ν⟫`.
* `exists_unifPart_lt_le`: every time in `(0, T]` lies in one cell of the uniform partition.
* `tendsto_sum_mul_sub_of_boundedVariationOn`: the limit of the Riemann sums.

## Tags

bounded variation, Stieltjes integral, jumps, chain rule, Riemann–Stieltjes sum, summation by parts,
MSC 26A45, MSC 28B05, MSC 26A42
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace MathFinLib

/-- A process with right-continuous paths is jointly measurable. -/
lemma measurable_uncurry_of_rightContinuous {X : Type*} [mX : MeasurableSpace X] {Y : ℝ≥0 → X → ℝ}
    (hY : ∀ t, Measurable (Y t)) (hc : ∀ x t, ContinuousWithinAt (fun s ↦ Y s x) (Ici t) t) :
    Measurable fun p : ℝ≥0 × X ↦ Y p.1 p.2 := by
  have h := StronglyAdapted.isStronglyProgressive_of_rightContinuous
    (𝓕 := Filtration.const ℝ≥0 mX le_rfl) (X := Y) (fun t ↦ (hY t).stronglyMeasurable)
    fun x t ↦ (hc x t).mono Ioi_subset_Ici_self
  have hn (n : ℕ) : Measurable fun p : ℝ≥0 × X ↦ Y (min p.1 n) p.2 :=
    (h n).measurable.comp (f := fun p : ℝ≥0 × X ↦ ((⟨min p.1 n, min_le_right _ _⟩ : Iic _), p.2))
      (((measurable_fst.min measurable_const).subtype_mk).prodMk measurable_snd)
  refine measurable_of_tendsto_metrizable hn (tendsto_pi_nhds.2 fun p ↦
    tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop ⌈p.1⌉₊] with n h
  rw [min_eq_left ((Nat.le_ceil _).trans (by exact_mod_cast h))]

/-! ### Paths which are given on each bounded interval -/

/-- A path which agrees with a càdlàg path on each `[0, T]` is càdlàg. -/
lemma isCadlag_of_forall_eqOn {f : ℝ≥0 → ℝ}
    (h : ∀ T, ∃ g : ℝ≥0 → ℝ, IsCadlag g ∧ ∀ t ≤ T, f t = g t) : IsCadlag f where
  isRightContinuous x := by
    obtain ⟨g, hg, hfg⟩ := h (x + 1)
    refine (hg.isRightContinuous x).congr_of_eventuallyEq ?_ (hfg x le_self_add)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_add_one x))] with t ht
    exact hfg t (le_of_lt ht)
  tendsto_nhdsLT x := by
    obtain ⟨g, hg, hfg⟩ := h x
    obtain ⟨l, hl⟩ := hg.tendsto_nhdsLT x
    refine ⟨l, hl.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hfg t (le_of_lt ht)).symm

/-- A path which agrees with one of locally bounded variation on each `[0, T]` has locally bounded
variation. -/
lemma locallyBoundedVariationOn_of_forall_eqOn {f : ℝ≥0 → ℝ}
    (h : ∀ T, ∃ g : ℝ≥0 → ℝ, LocallyBoundedVariationOn g univ ∧ ∀ t ≤ T, f t = g t) :
    LocallyBoundedVariationOn f univ := fun a b ha hb ↦ by
  obtain ⟨g, hg, hfg⟩ := h b
  rw [BoundedVariationOn, eVariationOn.congr (g := g) (s := univ ∩ Icc a b)
    fun t ht ↦ hfg t (mem_Icc.1 ht.2).2]
  exact hg a b ha hb

section Jumps

variable {E : Type*} [NormedAddCommGroup E]

/-- The jump of a path on `ℝ≥0` is the value less the left limit. It is zero at `s = 0`, where the
left limit is the value. -/
lemma jump_eq_sub_leftLim (ν : ℝ≥0 → E) (s : ℝ≥0) : ν.jump s = ν s - ν.leftLim s :=
  jump_of_not_covBy fun _ hr ↦
    have ⟨_, h1, h2⟩ := exists_between hr.lt
    hr.2 h1 h2

/-- The times in `leftJumpSet` are those with a jump different from zero. -/
lemma mem_leftJumpSet_iff {ν : ℝ≥0 → E} {s : ℝ≥0} : s ∈ leftJumpSet ν ↔ ν.jump s ≠ 0 := by
  rw [jump_eq_sub_leftLim, sub_ne_zero, ne_comm]
  rfl

/-- A bound for a path is a bound for its left limits, whether or not the left limit exists. -/
lemma abs_leftLim_le {ν : ℝ≥0 → ℝ} {s : ℝ≥0} {C : ℝ} (hC : ∀ r, |ν r| ≤ C) :
    |ν.leftLim s| ≤ C := by
  by_cases h : ∃ y, Tendsto ν (𝓝[<] s) (𝓝 y)
  · rcases eq_or_neBot (𝓝[<] s) with h0 | h0
    · rw [leftLim_eq_of_eq_bot _ h0]
      exact hC s
    · obtain ⟨y, hy⟩ := h
      rw [leftLim_eq_of_tendsto hy]
      exact le_of_tendsto hy.abs (.of_forall hC)
  · rw [leftLim_eq_of_not_tendsto _ h]
    exact hC s

/-- A continuous map takes the left limits of a path to left limits. -/
lemma leftLim_comp_of_continuous {F G : Type*} [TopologicalSpace F] [TopologicalSpace G]
    [T2Space G] {φ : F → G} (hφ : Continuous φ) {f : ℝ≥0 → F} {s : ℝ≥0}
    (h : Tendsto f (𝓝[<] s) (𝓝 (f.leftLim s))) :
    (fun r ↦ φ (f r)).leftLim s = φ (f.leftLim s) := by
  rcases eq_or_neBot (𝓝[<] s) with h0 | h0
  · rw [leftLim_eq_of_eq_bot _ h0, leftLim_eq_of_eq_bot _ h0]
  · exact leftLim_eq_of_tendsto ((hφ.tendsto _).comp h)

/-- A path of finite variation and its left limits are bounded. -/
lemma exists_abs_leftLim_le {ν : ℝ≥0 → ℝ} (hν : BoundedVariationOn ν univ) :
    ∃ M, ∀ s, |ν s| ≤ M ∧ |ν.leftLim s| ≤ M := by
  have hb (s : ℝ≥0) : |ν s| ≤ |ν 0| + (eVariationOn ν univ).toReal := by
    have h := hν.dist_le (mem_univ s) (mem_univ 0)
    rw [Real.dist_eq] at h
    linarith [abs_sub_abs_le_abs_sub (ν s) (ν 0)]
  exact ⟨_, fun s ↦ ⟨hb s, abs_leftLim_le hb⟩⟩

/-- A right-continuous path is its own right limit. -/
lemma rightLim_eq_self {F : Type*} [TopologicalSpace F] [T2Space F] {f : ℝ≥0 → F}
    (hf : ∀ t, ContinuousWithinAt f (Ici t) t) : f.rightLim = f :=
  funext fun t ↦ (hf t).rightLim_eq

/-- A path of finite variation has countably many jumps. -/
lemma countable_leftJumpSet {ν : ℝ≥0 → E} (hν : BoundedVariationOn ν univ) :
    (leftJumpSet ν).Countable :=
  hν.countable_not_continuousAt.mono fun s hs ↦
    show ¬ ContinuousAt ν s from fun hc ↦ hs hc.continuousWithinAt.leftLim_eq

/-- The jump of a path of finite variation is a measurable function of the time. -/
lemma stronglyMeasurable_jump {ν : ℝ≥0 → E} (hν : BoundedVariationOn ν univ) :
    StronglyMeasurable ν.jump := by
  rw [funext (jump_eq_sub_leftLim ν)]
  exact hν.stronglyMeasurable.sub hν.leftLim.stronglyMeasurable

variable [CompleteSpace E]

/-- A path that is continuous on `[0, T]` is integrable on `(0, t]` against a path of finite
variation. -/
lemma vectorMeasure_integrableOn_of_continuousOn {G : Type*} [NormedAddCommGroup G] {ν : ℝ≥0 → E}
    (hν : BoundedVariationOn ν univ) {T t : ℝ≥0} (ht : t ≤ T) {X : ℝ≥0 → G}
    (hX : ContinuousOn X (Icc 0 T)) : hν.vectorMeasure.IntegrableOn X (Ioc 0 t) := by
  have h : IntegrableOn X (Icc 0 T) hν.vectorMeasure.variation :=
    hX.integrableOn_compact isCompact_Icc
  rw [VectorMeasure.IntegrableOn, VectorMeasure.Integrable,
    VectorMeasure.variation_restrict measurableSet_Ioc]
  exact h.mono_set fun s hs ↦ ⟨zero_le, hs.2.trans ht⟩

/-- The measure of a right-continuous path of finite variation gives an interval `(a, b]` the
increment of the path. -/
theorem vectorMeasure_Ioc_of_rightContinuous {ν : ℝ≥0 → E} (hν : BoundedVariationOn ν univ)
    (hr : ∀ t, ContinuousWithinAt ν (Ici t) t) {a b : ℝ≥0} (h : a ≤ b) :
    hν.vectorMeasure (Ioc a b) = ν b - ν a := by
  rw [hν.vectorMeasure_Ioc h, rightLim_eq_self hr]

/-- The atoms of the measure of a right-continuous path are its jumps. -/
lemma vectorMeasure_singleton_eq_jump {ν : ℝ≥0 → E} (hν : BoundedVariationOn ν univ)
    (hr : ∀ t, ContinuousWithinAt ν (Ici t) t) (s : ℝ≥0) :
    hν.vectorMeasure {s} = ν.jump s := by
  rw [hν.vectorMeasure_singleton, rightLim_eq_self hr, jump_eq_sub_leftLim]

/-- The jumps of a right-continuous path of finite variation are absolutely summable, over all times
at once. -/
lemma summable_norm_jump {ν : ℝ≥0 → E} (hν : BoundedVariationOn ν univ)
    (hr : ∀ t, ContinuousWithinAt ν (Ici t) t) : Summable fun s ↦ ‖ν.jump s‖ := by
  have h := tsum_meas_le_meas_iUnion_of_disjoint hν.vectorMeasure.variation
    (fun s : ℝ≥0 ↦ measurableSet_singleton s) fun s r hsr ↦ disjoint_singleton.2 hsr
  simp only [VectorMeasure.variation_apply_singleton, vectorMeasure_singleton_eq_jump hν hr] at h
  simpa only [toReal_eNorm] using ENNReal.summable_toReal (h.trans_lt (measure_lt_top _ _)).ne

/-- **Atoms and the rest, for a general pairing.** The integral over `(0, t]` is the integral off
the jump times plus a convergent sum over the jump times. -/
theorem hasSum_leftJumpSet [NormedSpace ℝ E] {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {ν : ℝ≥0 → E}
    (hν : BoundedVariationOn ν univ) (hr : ∀ t, ContinuousWithinAt ν (Ici t) t)
    (B : F →L[ℝ] E →L[ℝ] G) {φ : ℝ≥0 → F} {t : ℝ≥0}
    (hφ : hν.vectorMeasure.IntegrableOn φ (Ioc 0 t)) :
    HasSum (fun s : ↥(Ioc 0 t ∩ leftJumpSet ν) ↦ B (φ s) (ν.jump s))
      ((∫ᵛ s in Ioc 0 t, φ s ∂[B; hν.vectorMeasure])
        - ∫ᵛ s in Ioc 0 t \ leftJumpSet ν, φ s ∂[B; hν.vectorMeasure]) := by
  set S := Ioc 0 t ∩ leftJumpSet ν with hS
  have hc : S.Countable := (countable_leftJumpSet hν).mono inter_subset_right
  have hs : S ⊆ Ioc 0 t := inter_subset_left
  have := hc.to_subtype
  have hU : ⋃ s : S, {(s : ℝ≥0)} = S := by simp
  rw [← sdiff_self_inter, ← hS, VectorMeasure.setIntegral_sdiff measurableSet_Ioc hc.measurableSet
    hφ hs, sub_sub_cancel]
  have h := VectorMeasure.hasSum_setIntegral_iUnion (μ := hν.vectorMeasure) (f := φ) (B := B)
    (s := fun s : S ↦ {(s : ℝ≥0)}) (fun s ↦ measurableSet_singleton _)
    (fun s r h ↦ by simpa [Subtype.ext_iff] using h)
    (by rw [hU]; exact hφ.mono measurableSet_Ioc hs)
  rw [hU] at h
  simpa only [VectorMeasure.integral_singleton, vectorMeasure_singleton_eq_jump hν hr] using h

end Jumps

section Grid

/-- The index `k` of the cell `(kT/n, (k+1)T/n]` that contains `r`. -/
private noncomputable def cell (T : ℝ≥0) (n : ℕ) (r : ℝ≥0) : ℕ := ⌈(n : ℝ≥0) * r / T⌉₊ - 1

private lemma measurable_cell (T : ℝ≥0) (n : ℕ) : Measurable (cell T n) := by
  have h : Measurable fun r : ℝ≥0 ↦ ⌈(n : ℝ≥0) * r / T⌉₊ :=
    Nat.measurable_ceil.comp ((measurable_const.mul measurable_id).div_const T)
  exact (measurable_from_top (f := fun k : ℕ ↦ k - 1)).comp h

private lemma mem_cell {T : ℝ≥0} (hT : 0 < T) {n : ℕ} (hn : 0 < n) {r : ℝ≥0} (hr : 0 < r) :
    r ∈ Ioc (unifPart T n (cell T n r)) (unifPart T n (cell T n r + 1)) := by
  have hn' : (0 : ℝ≥0) < n := by exact_mod_cast hn
  have h0 : 0 < (n : ℝ≥0) * r / T := by positivity
  have h1 : cell T n r + 1 = ⌈(n : ℝ≥0) * r / T⌉₊ := Nat.sub_add_cancel (Nat.ceil_pos.2 h0)
  have h2 : (cell T n r : ℝ≥0) < (n : ℝ≥0) * r / T := Nat.lt_ceil.1 (by omega)
  have h3 : ((cell T n r + 1 : ℕ) : ℝ≥0) ≥ (n : ℝ≥0) * r / T := by rw [h1]; exact Nat.le_ceil _
  rw [lt_div_iff₀ hT] at h2
  rw [ge_iff_le, div_le_iff₀ hT] at h3
  constructor
  · rw [unifPart, div_mul_eq_mul_div, div_lt_iff₀ hn', mul_comm r]; exact h2
  · rw [unifPart, div_mul_eq_mul_div, le_div_iff₀ hn', mul_comm r]; exact h3

/-- Every time in `(0, T]` lies in one cell of the uniform partition. -/
theorem exists_unifPart_lt_le {T s : ℝ≥0} (hs : s ∈ Ioc 0 T) {n : ℕ} (hn : n ≠ 0) :
    ∃ k < n, unifPart T n k < s ∧ s ≤ unifPart T n (k + 1) := by
  have h := mem_cell (hs.1.trans_le hs.2) (Nat.pos_of_ne_zero hn) hs.1
  refine ⟨cell T n s, (unifPart_mono T n).reflect_lt ?_, h.1, h.2⟩
  exact h.1.trans_le (hs.2.trans_eq (unifPart_self T hn).symm)

private lemma cell_eq {T : ℝ≥0} (hT : 0 < T) {n : ℕ} (hn : 0 < n) {k : ℕ} {r : ℝ≥0}
    (hr : r ∈ Ioc (unifPart T n k) (unifPart T n (k + 1))) : cell T n r = k := by
  have h := mem_cell hT hn (zero_le.trans_lt hr.1)
  have hm := unifPart_mono T n
  have h1 := hm.reflect_lt (h.1.trans_le hr.2)
  have h2 := hm.reflect_lt (hr.1.trans_le h.2)
  omega

private lemma tendsto_cell_left {T : ℝ≥0} (hT : 0 < T) {r : ℝ≥0} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ unifPart T (n + 1) (cell T (n + 1) r)) atTop (𝓝[<] r) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n ↦ (mem_cell hT n.succ_pos hr).1⟩
  have h0 : Tendsto (fun n : ℕ ↦ r - T / ((n + 1 : ℕ) : ℝ≥0)) atTop (𝓝 (r - 0)) :=
    tendsto_const_nhds.sub
      ((tendsto_const_div_atTop_nhds_zero_nat T).comp (tendsto_add_atTop_nat 1))
  rw [tsub_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds (fun n ↦ ?_)
    fun n ↦ (mem_cell hT n.succ_pos hr).1.le
  have h := (mem_cell hT n.succ_pos hr).2
  refine tsub_le_iff_right.2 (h.trans_eq ?_)
  simp only [unifPart]; push_cast; ring

private lemma tendsto_cell_right {T : ℝ≥0} (hT : 0 < T) {r : ℝ≥0} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ unifPart T (n + 1) (cell T (n + 1) r + 1)) atTop (𝓝[≥] r) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n ↦ (mem_cell hT n.succ_pos hr).2⟩
  have h0 : Tendsto (fun n : ℕ ↦ r + T / ((n + 1 : ℕ) : ℝ≥0)) atTop (𝓝 (r + 0)) :=
    tendsto_const_nhds.add
      ((tendsto_const_div_atTop_nhds_zero_nat T).comp (tendsto_add_atTop_nat 1))
  rw [add_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
    (fun n ↦ (mem_cell hT n.succ_pos hr).2) fun n ↦ ?_
  have h := (mem_cell hT n.succ_pos hr).1.le
  refine le_of_eq_of_le ?_ (add_le_add_left h (T / ((n + 1 : ℕ) : ℝ≥0)))
  simp only [unifPart]; push_cast; ring

end Grid

section ChainRule

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

omit [NormedSpace ℝ G] [CompleteSpace G] in
/-- A continuous function of the left limit and the value is integrable against `da`. -/
lemma integrable_leftLim_prodMk {a : ℝ≥0 → ℝ} (ha : BoundedVariationOn a univ) {D : ℝ → ℝ → G}
    (hD : Continuous fun p : ℝ × ℝ ↦ D p.1 p.2) :
    ha.vectorMeasure.Integrable fun s ↦ D (a.leftLim s) (a s) := by
  obtain ⟨M, hb⟩ := exists_abs_leftLim_le ha
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := -M) (b := M)).prod
    (isCompact_Icc (a := -M) (b := M))).exists_bound_of_continuousOn hD.continuousOn
  exact vectorMeasure_integrable_of_bound (hD.comp_stronglyMeasurable
    (ha.leftLim.stronglyMeasurable.prodMk ha.stronglyMeasurable)) fun s ↦
      hC (_, _) ⟨abs_le.1 (hb s).2, abs_le.1 (hb s).1⟩

/-- **The chain rule in integrated form.** If `D` is a continuous difference quotient of `f`, then
`∫_{(0,t]} D (a_{s-}) (a_s) da_s = f (a_t) - f (a_0)`. A jump of `a` enters through the mean slope
of `f` between the two values, not through the derivative at one of them. -/
theorem setIntegral_differenceQuotient {a : ℝ≥0 → ℝ} (ha : BoundedVariationOn a univ)
    (hr : ∀ t, ContinuousWithinAt a (Ici t) t) {f : ℝ → G} {D : ℝ → ℝ → G}
    (hD : Continuous fun p : ℝ × ℝ ↦ D p.1 p.2) (hf : ∀ y x, f x - f y = (x - y) • D y x)
    (T : ℝ≥0) :
    ∫ᵛ s in Ioc 0 T, D (a.leftLim s) (a s) ∂<•ha.vectorMeasure = f (a T) - f (a 0) := by
  obtain ⟨M, hM⟩ := exists_abs_leftLim_le ha
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := -M) (b := M)).prod
    (isCompact_Icc (a := -M) (b := M))).exists_bound_of_continuousOn hD.continuousOn
  have hb (s : ℝ≥0) := (hM s).1
  rcases eq_or_ne T 0 with rfl | hT
  · simp
  replace hT : 0 < T := pos_iff_ne_zero.2 hT
  let φ (n : ℕ) (r : ℝ≥0) : G :=
    D (a (unifPart T n (cell T n r))) (a (unifPart T n (cell T n r + 1)))
  have hφm (n : ℕ) : StronglyMeasurable (φ n) := by
    have h (k : ℕ → ℝ) : Measurable fun r ↦ k (cell T n r) :=
      (measurable_from_top (f := k)).comp (measurable_cell T n)
    exact hD.comp_stronglyMeasurable ((h fun k ↦ a (unifPart T n k)).prodMk
      (h fun k ↦ a (unifPart T n (k + 1)))).stronglyMeasurable
  have hφb (n : ℕ) (r : ℝ≥0) : ‖φ n r‖ ≤ C := hC (_, _) ⟨abs_le.1 (hb _), abs_le.1 (hb _)⟩
  have hφi (n : ℕ) : ha.vectorMeasure.Integrable (φ n) :=
    vectorMeasure_integrable_of_bound (hφm n) (hφb n)
  have hsum {n : ℕ} (hn : 0 < n) (m : ℕ) : ∫ᵛ r in Ioc 0 (unifPart T n m), φ n r ∂<•ha.vectorMeasure
      = f (a (unifPart T n m)) - f (a 0) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hm := unifPart_mono T n m.le_succ
      have hU : Ioc 0 (unifPart T n (m + 1))
          = Ioc 0 (unifPart T n m) ∪ Ioc (unifPart T n m) (unifPart T n (m + 1)) :=
        (Ioc_union_Ioc_eq_Ioc zero_le hm).symm
      have hE : EqOn (φ n) (fun _ ↦ D (a (unifPart T n m)) (a (unifPart T n (m + 1))))
          (Ioc (unifPart T n m) (unifPart T n (m + 1))) := fun r hr ↦ by
        simp only [φ, cell_eq hT hn hr]
      rw [hU, VectorMeasure.setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        measurableSet_Ioc (hφi n).integrableOn (hφi n).integrableOn, ih,
        VectorMeasure.setIntegral_congr_fun hE, VectorMeasure.setIntegral_const,
        ha.vectorMeasure_Ioc hm, rightLim_eq_self hr, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.lsmul_apply, ← hf]
      abel
  have hlim : Tendsto (fun n : ℕ ↦ ∫ᵛ r in Ioc 0 T, φ (n + 1) r ∂<•ha.vectorMeasure) atTop
      (𝓝 (∫ᵛ r in Ioc 0 T, D (a.leftLim r) (a r) ∂<•ha.vectorMeasure)) := by
    simp only [← VectorMeasure.integral_indicator measurableSet_Ioc]
    refine VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ ↦ C)
      (fun n ↦ ((hφm _).indicator measurableSet_Ioc).aestronglyMeasurable) (integrable_const C)
      (fun n ↦ ae_of_all _ fun r ↦ (norm_indicator_le_norm_self _ _).trans (hφb _ r))
      (ae_of_all _ fun r ↦ ?_)
    by_cases h : r ∈ Ioc 0 T
    · simp only [indicator_of_mem h]
      exact (hD.tendsto (a.leftLim r, a r)).comp
        (((ha.tendsto_leftLim r).comp (tendsto_cell_left hT h.1)).prodMk_nhds
          ((hr r).tendsto.comp (tendsto_cell_right hT h.1)))
    · simp only [indicator_of_notMem h]
      exact tendsto_const_nhds
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n ↦ ?_)
  have h := hsum n.succ_pos (n + 1)
  rw [unifPart_self T n.succ_ne_zero] at h
  exact h.symm

/-- **The chain rule for a right-continuous path of finite variation.** If `D` is a continuous
difference quotient of `f`, then `d f(a) = D (a_{s-}) (a_s) da`. Off the jump times the density is
the derivative `D (a_s) (a_s)`. -/
theorem vectorMeasure_comp_eq_withDensity {a : ℝ≥0 → ℝ} (ha : BoundedVariationOn a univ)
    (hr : ∀ t, ContinuousWithinAt a (Ici t) t) {f : ℝ → G} {D : ℝ → ℝ → G}
    (hD : Continuous fun p : ℝ × ℝ ↦ D p.1 p.2) (hf : ∀ y x, f x - f y = (x - y) • D y x)
    (hv : BoundedVariationOn (fun s ↦ f (a s)) univ) :
    hv.vectorMeasure = ha.vectorMeasure.withDensity (fun s ↦ D (a.leftLim s) (a s))
      (ContinuousLinearMap.lsmul ℝ ℝ).flip := by
  have hfc : Continuous f := by
    have h : f = fun x ↦ f 0 + x • D 0 x := by
      ext x; rw [← sub_eq_iff_eq_add', hf 0 x, sub_zero]
    rw [h]
    have h' : Continuous fun x ↦ D 0 x := hD.comp (continuous_const.prodMk continuous_id)
    exact continuous_const.add (continuous_id.smul h')
  have hvr (t : ℝ≥0) : ContinuousWithinAt (fun s ↦ f (a s)) (Ici t) t :=
    hfc.continuousAt.comp_continuousWithinAt (hr t)
  have hvl (t : ℝ≥0) : (fun s ↦ f (a s)).leftLim t = f (a.leftLim t) :=
    leftLim_comp_of_continuous hfc (ha.tendsto_leftLim t)
  have hint := integrable_leftLim_prodMk ha hD
  refine vectorMeasure_ext_of_Ioc (fun T ↦ ?_) fun s ↦ ?_
  · rw [vectorMeasure_Ioc_of_rightContinuous hv hvr zero_le, VectorMeasure.withDensity_apply hint,
      setIntegral_differenceQuotient ha hr hD hf]
  · rw [hv.vectorMeasure_singleton, VectorMeasure.withDensity_apply hint,
      VectorMeasure.integral_singleton, ha.vectorMeasure_singleton, rightLim_eq_self hr,
      rightLim_eq_self hvr, hvl, hf]
    rfl

end ChainRule

section Linear

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- The measure of `L ∘ ν` is the image under `L` of the measure of `ν`. -/
lemma vectorMeasure_clm_comp {ν : ℝ≥0 → F} (hν : BoundedVariationOn ν univ)
    (hr : ∀ t, ContinuousWithinAt ν (Ici t) t) (L : F →L[ℝ] G)
    (hL : BoundedVariationOn (fun s ↦ L (ν s)) univ) (S : Set ℝ≥0) :
    hL.vectorMeasure S = L (hν.vectorMeasure S) := by
  have hLr (t : ℝ≥0) : ContinuousWithinAt (fun s ↦ L (ν s)) (Ici t) t :=
    L.continuous.continuousAt.comp_continuousWithinAt (hr t)
  have hLl (s : ℝ≥0) : (fun s ↦ L (ν s)).leftLim s = L (ν.leftLim s) :=
    leftLim_comp_of_continuous L.continuous (hν.tendsto_leftLim s)
  have hc : Continuous (L : F →ₗ[ℝ] G).toAddMonoidHom := L.continuous
  have h (S : Set ℝ≥0) : hν.vectorMeasure.mapRange (L : F →ₗ[ℝ] G).toAddMonoidHom hc S
      = L (hν.vectorMeasure S) := VectorMeasure.mapRange_apply _ hc
  rw [← h]
  congr 1
  refine vectorMeasure_ext_of_Ioc (fun t ↦ ?_) fun s ↦ ?_
  · rw [h, hL.vectorMeasure_Ioc zero_le, hν.vectorMeasure_Ioc zero_le, rightLim_eq_self hr,
      rightLim_eq_self hLr, map_sub]
  · rw [h, hL.vectorMeasure_singleton, hν.vectorMeasure_singleton, rightLim_eq_self hr,
      rightLim_eq_self hLr, hLl, map_sub]

/-- An integral against the measure of `L ∘ ν` is an integral against the measure of `ν`. -/
lemma setIntegral_clm_comp {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {ν : ℝ≥0 → F} (hν : BoundedVariationOn ν univ)
    (hr : ∀ t, ContinuousWithinAt ν (Ici t) t) (L : F →L[ℝ] G)
    (hL : BoundedVariationOn (fun s ↦ L (ν s)) univ) (B : E →L[ℝ] G →L[ℝ] H) {φ : ℝ≥0 → E}
    {S : Set ℝ≥0} (hφ : hν.vectorMeasure.IntegrableOn φ S) :
    ∫ᵛ s in S, φ s ∂[B; hL.vectorMeasure]
      = ∫ᵛ s in S, φ s ∂[(B.flip ∘L L).flip; hν.vectorMeasure] := by
  by_cases hS : MeasurableSet S
  · refine vectorMeasure_integral_of_forall_apply_eq (fun A hA ↦ ?_) B hφ
    rw [VectorMeasure.restrict_apply _ hS hA, VectorMeasure.restrict_apply _ hS hA,
      vectorMeasure_clm_comp hν hr L hL]
  · rw [VectorMeasure.setIntegral_eq_zero_of_not_measurableSet hS,
      VectorMeasure.setIntegral_eq_zero_of_not_measurableSet hS]

end Linear

section Riemann

/-- Summation by parts along the uniform partition. -/
theorem sum_unifPart_by_parts (v X : ℝ≥0 → ℝ) (t : ℝ≥0) {n : ℕ} (hn : n ≠ 0) :
    ∑ k ∈ Finset.range n, v (unifPart t n k) * (X (unifPart t n (k + 1)) - X (unifPart t n k))
      = v t * X t - v 0 * X 0 - ∑ k ∈ Finset.range n, X (unifPart t n (k + 1))
          * (v (unifPart t n (k + 1)) - v (unifPart t n k)) := by
  have h := Finset.sum_range_sub (fun k ↦ v (unifPart t n k) * X (unifPart t n k)) n
  rw [unifPart_self t hn, unifPart_zero] at h
  rw [← h, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- An integral over `(0, t]` against a vector measure is the sum of the integrals over the cells of
the uniform partition. -/
theorem setIntegral_Ioc_eq_sum_unifPart {μ : VectorMeasure ℝ≥0 ℝ} {f : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hf : μ.IntegrableOn f (Ioc 0 t)) {n : ℕ} (hn : n ≠ 0) :
    ∫ᵛ s in Ioc 0 t, f s ∂•μ
      = ∑ k ∈ Finset.range n, ∫ᵛ s in Ioc (unifPart t n k) (unifPart t n (k + 1)), f s ∂•μ := by
  have key (m : ℕ) (hm : m ≤ n) : ∫ᵛ s in Ioc 0 (unifPart t n m), f s ∂•μ
      = ∑ k ∈ Finset.range m, ∫ᵛ s in Ioc (unifPart t n k) (unifPart t n (k + 1)), f s ∂•μ := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hmono := unifPart_mono t n m.le_succ
      have hle := unifPart_le_T (T := t) hm
      rw [Finset.sum_range_succ, ← ih (m.le_succ.trans hm),
        ← Ioc_union_Ioc_eq_Ioc zero_le hmono, VectorMeasure.setIntegral_union
          (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc measurableSet_Ioc
          (hf.mono measurableSet_Ioc (Ioc_subset_Ioc_right (hmono.trans hle)))
          (hf.mono measurableSet_Ioc (Ioc_subset_Ioc zero_le hle))]
  simpa only [unifPart_self t hn] using key n le_rfl

/-- **Riemann sums against a continuous path.** For `v` right-continuous of finite variation and `X`
continuous on `[0, t]`, the sums `∑ₖ v(tₖ) (X(tₖ₊₁) - X(tₖ))` converge to
`v_t X_t - v_0 X_0 - ∫ X dv`. The error is at most the modulus of continuity of `X` at the mesh,
times the variation of `v`. -/
theorem tendsto_sum_mul_sub_of_boundedVariationOn {v : ℝ≥0 → ℝ} (hv : BoundedVariationOn v univ)
    (hr : ∀ t, ContinuousWithinAt v (Ici t) t) {X : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hX : ContinuousOn X (Icc 0 t)) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n,
        v (unifPart t n k) * (X (unifPart t n (k + 1)) - X (unifPart t n k))) atTop
      (𝓝 (v t * X t - v 0 * X 0 - ∫ᵛ s in Ioc 0 t, X s ∂•hv.vectorMeasure)) := by
  set μ := hv.vectorMeasure
  have hint : μ.IntegrableOn X (Ioc 0 t) := by
    rw [VectorMeasure.IntegrableOn, VectorMeasure.Integrable,
      VectorMeasure.variation_restrict measurableSet_Ioc]
    exact (hX.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  suffices h : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, X (unifPart t n (k + 1))
      * (v (unifPart t n (k + 1)) - v (unifPart t n k))) atTop (𝓝 (∫ᵛ s in Ioc 0 t, X s ∂•μ)) by
    refine (h.const_sub (v t * X t - v 0 * X 0)).congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn using (sum_unifPart_by_parts v X t hn).symm
  set V := μ.variation.real univ
  have hV : 0 ≤ V := measureReal_nonneg
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨δ, hδ, hXδ⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hX) (ε / (V + 1)) (by positivity)
  obtain ⟨N, hN⟩ := ((tendsto_const_div_atTop_nhds_zero_nat (t : ℝ)).eventually_lt_const
    hδ).exists_forall_of_atTop
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn0 : n ≠ 0 := (Nat.zero_le N |>.trans_lt hn).ne'
  have hcell (k : ℕ) (hk : k ∈ Finset.range n) :
      ‖X (unifPart t n (k + 1)) * (v (unifPart t n (k + 1)) - v (unifPart t n k))
        - ∫ᵛ s in Ioc (unifPart t n k) (unifPart t n (k + 1)), X s ∂•μ‖
      ≤ ε / (V + 1) * μ.variation.real (Ioc (unifPart t n k) (unifPart t n (k + 1))) := by
    have hmono := unifPart_mono t n k.le_succ
    have hle := unifPart_le_T (T := t) (Finset.mem_range.1 hk)
    have hconst : X (unifPart t n (k + 1)) * (v (unifPart t n (k + 1)) - v (unifPart t n k))
        = ∫ᵛ _ in Ioc (unifPart t n k) (unifPart t n (k + 1)), X (unifPart t n (k + 1)) ∂•μ := by
      rw [VectorMeasure.setIntegral_const, vectorMeasure_Ioc_of_rightContinuous hv hr hmono]
      simp
    have hsub := hint.mono measurableSet_Ioc (Ioc_subset_Ioc (zero_le (a := unifPart t n k)) hle)
    rw [hconst, ← VectorMeasure.integral_fun_sub (integrable_const _) hsub]
    refine (VectorMeasure.norm_setIntegral_le_of_norm_le_const (C := ε / (V + 1)) fun s hs ↦
      ?_).trans ?_
    · rw [← dist_eq_norm]
      refine (hXδ _ ⟨zero_le, hle⟩ _ ⟨zero_le, hs.2.trans hle⟩ ?_).le
      rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hs.2))]
      have h1 := NNReal.coe_lt_coe.2 hs.1
      have h2 := unifPart_succ_sub t n k
      have h3 := hN n hn.le
      linarith
    · gcongr
      exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.opNorm_lsmul_le
  rw [setIntegral_Ioc_eq_sum_unifPart hint hn0, dist_eq_norm, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ k ∈ Finset.range n,
        ε / (V + 1) * μ.variation.real (Ioc (unifPart t n k) (unifPart t n (k + 1))) :=
        norm_sum_le_of_le _ hcell
    _ = ε / (V + 1) * μ.variation.real
          (⋃ k ∈ Finset.range n, Ioc (unifPart t n k) (unifPart t n (k + 1))) := by
        have hdisj : Pairwise (Function.onFun Disjoint fun k : ℕ ↦
            Ioc (unifPart t n k) (unifPart t n (k + 1))) :=
          (unifPart_mono t n).pairwise_disjoint_on_Ioc_succ
        rw [← Finset.mul_sum, measureReal_biUnion_finset (fun i _ j _ hij ↦ hdisj hij)
          fun _ _ ↦ measurableSet_Ioc]
    _ ≤ ε / (V + 1) * V := by
        gcongr
        exact measureReal_mono (subset_univ _)
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith

end Riemann

section Component

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ν : ℝ≥0 → E}

/-- The component `⟪l, ν⟫` of a path of finite variation has finite variation. -/
lemma boundedVariationOn_inner (hν : BoundedVariationOn ν univ) (l : E) :
    BoundedVariationOn (fun s ↦ ⟪l, ν s⟫) univ :=
  (innerSL ℝ l).lipschitzWith.comp_boundedVariationOn hν

/-- The component `⟪l, ν⟫` of a right-continuous path is right-continuous. -/
lemma continuousWithinAt_inner (hr : ∀ t, ContinuousWithinAt ν (Ici t) t) (l : E) (t : ℝ≥0) :
    ContinuousWithinAt (fun s ↦ ⟪l, ν s⟫) (Ici t) t :=
  (innerSL ℝ l).continuous.continuousAt.comp_continuousWithinAt (hr t)

variable [FiniteDimensional ℝ E]

/-- The jumps of `⟪l, ν⟫`. -/
lemma jump_inner (hν : BoundedVariationOn ν univ) (l : E) (s : ℝ≥0) :
    Function.jump (fun s ↦ ⟪l, ν s⟫) s = ⟪l, ν.jump s⟫ := by
  have := FiniteDimensional.completeSpace ℝ E
  have h : (fun s ↦ ⟪l, ν s⟫).leftLim s = ⟪l, ν.leftLim s⟫ :=
    leftLim_comp_of_continuous (innerSL ℝ l).continuous (hν.tendsto_leftLim s)
  rw [jump_eq_sub_leftLim, jump_eq_sub_leftLim, h, inner_sub_right]

/-- A jump time of the component `⟪l, ν⟫` is a jump time of the path. -/
lemma leftJumpSet_inner_subset (hν : BoundedVariationOn ν univ) (l : E) :
    (leftJumpSet fun s ↦ ⟪l, ν s⟫) ⊆ leftJumpSet ν := fun s hs ↦ by
  rw [mem_leftJumpSet_iff, jump_inner hν] at hs
  exact mem_leftJumpSet_iff.2 fun h ↦ hs (by rw [h, inner_zero_right])

end Component

end MathFinLib
