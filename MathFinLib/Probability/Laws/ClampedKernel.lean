/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Laws.AbsPotential

/-!
# Clamping laws and kernels into intervals

A law with barycentre `x ∈ (a, b)` is moved into `[a, b]` without changing its barycentre: take the
image under the nearest point map and move mass to an end point. Applied to a martingale kernel on
a finite family of disjoint intervals, this gives a martingale kernel that stays put outside the
family, and it changes potentials only inside the intervals.

## Main definitions

* `clampTo`: the nearest point of an interval.
* `clampLaw`: the clamped law with a prescribed barycentre.
* `clampKernel`: a kernel clamped on a finite family of intervals.

## Main results

* `integral_abs_clampLaw_le`: clamping does not raise the potential inside the interval.
* `absPotential_clampKernel_comp_le`: the potential after a clamped kernel.
* `tendsto_integral_clampKernel`: clamped kernels converge as the intervals exhaust an open set.

## References

* [V. Strassen, *The existence of probability measures with given marginals*][Strassen1965]

## Tags

martingale kernel, barycentre, potential function, convex order, MSC 60G42,
MSC 49Q22
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace MathFinLib

/-- Integrals against a law moved by a kernel are iterated integrals. -/
theorem _root_.MeasureTheory.Integrable.integral_measureComp {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {κ : Kernel α β} {q : Measure α} {f : β → ℝ}
    (hf : Integrable f (κ ∘ₘ q)) :
    Integrable (fun x ↦ ∫ y, f y ∂(κ x)) q ∧ ∫ y, f y ∂(κ ∘ₘ q) = ∫ x, ∫ y, f y ∂(κ x) ∂q := by
  rw [Measure.comp_eq_comp_const_apply] at hf ⊢
  exact ⟨by simpa using hf.integral_comp, by simpa using Kernel.integral_comp (a := ()) hf⟩

/-! ### Moving a law into an interval without changing its barycentre -/

/-- The nearest point of `[a, b]`. -/
def clampTo (a b y : ℝ) : ℝ := max a (min b y)

/-- The clamped law: the image of `p` in `[a, b]`, with mass moved to an end point so that the
barycentre is `x`. It is meant for `x ∈ (a, b)`; elsewhere the value has no meaning. -/
noncomputable def clampLaw (a b x : ℝ) (p : Measure ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - max (∫ y, clampTo a b y ∂p - x) 0 / (∫ y, clampTo a b y ∂p - a)
      - max (x - ∫ y, clampTo a b y ∂p) 0 / (b - ∫ y, clampTo a b y ∂p)) • p.map (clampTo a b)
    + ENNReal.ofReal (max (x - ∫ y, clampTo a b y ∂p) 0 / (b - ∫ y, clampTo a b y ∂p)) •
      Measure.dirac b
    + ENNReal.ofReal (max (∫ y, clampTo a b y ∂p - x) 0 / (∫ y, clampTo a b y ∂p - a)) •
      Measure.dirac a

/-- The nearest point of an interval depends continuously on the point. -/
@[fun_prop]
lemma continuous_clampTo (a b : ℝ) : Continuous (clampTo a b) := by
  unfold clampTo; fun_prop

/-- The nearest point of an interval is `1`-Lipschitz. -/
lemma lipschitzWith_clampTo (a b : ℝ) : LipschitzWith 1 (clampTo a b) :=
  (LipschitzWith.id.const_min b).const_max a

/-- The nearest point of `[a, b]` lies in `[a, b]`. -/
lemma clampTo_mem {a b : ℝ} (hab : a ≤ b) (y : ℝ) : clampTo a b y ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

/-- A point of `[a, b]` is its own nearest point. -/
lemma clampTo_of_mem {a b y : ℝ} (hy : y ∈ Icc a b) : clampTo a b y = y := by
  simp [clampTo, hy.1, hy.2]

section Clamp

variable {a b x : ℝ} {p : Measure ℝ} [IsProbabilityMeasure p]

/-- A continuous function of the clamped variable is integrable. -/
lemma integrable_clampTo (hab : a ≤ b) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun y ↦ f (clampTo a b y)) p := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.continuousOn (s := Icc a b))
  exact .of_bound (by fun_prop) C (ae_of_all _ fun y ↦ hC _ (clampTo_mem hab y))

/-- The masses that `clampLaw` moves to the end points. -/
lemma clampLaw_weights (hx : x ∈ Ioo a b) :
    ∃ m θa θb : ℝ, m = ∫ y, clampTo a b y ∂p ∧ 0 ≤ θa ∧ 0 ≤ θb ∧ θa + θb ≤ 1 ∧
      θa * (m - a) = max (m - x) 0 ∧ θb * (b - m) = max (x - m) 0 ∧
      θa = max (m - x) 0 / (m - a) ∧ θb = max (x - m) 0 / (b - m) ∧
      clampLaw a b x p = ENNReal.ofReal (1 - θa - θb) • p.map (clampTo a b)
        + ENNReal.ofReal θb • Measure.dirac b + ENNReal.ofReal θa • Measure.dirac a := by
  have hab : a ≤ b := (hx.1.trans hx.2).le
  set m := ∫ y, clampTo a b y ∂p with hm
  have hi := integrable_clampTo (p := p) hab continuous_id
  have h1 : a ≤ m := by
    simpa [hm] using integral_mono (integrable_const a) hi fun y ↦ (clampTo_mem hab y).1
  have h2 : m ≤ b := by
    simpa [hm] using integral_mono hi (integrable_const b) fun y ↦ (clampTo_mem hab y).2
  refine ⟨m, _, _, rfl, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · exact div_nonneg (le_max_right _ _) (sub_nonneg.2 h1)
  · exact div_nonneg (le_max_right _ _) (sub_nonneg.2 h2)
  all_goals rcases le_total m x with h | h
  all_goals
    have := hx.1
    have := hx.2
  · rw [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h), zero_div, zero_add,
      div_le_one (by linarith)]
    linarith
  · rw [max_eq_left (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h), zero_div, add_zero,
      div_le_one (by linarith)]
    linarith
  · rw [max_eq_right (sub_nonpos.2 h), zero_div, zero_mul]
  · rw [div_mul_cancel₀]; linarith
  · rw [div_mul_cancel₀]; linarith
  · rw [max_eq_right (sub_nonpos.2 h), zero_div, zero_mul]

/-- The integral of a continuous function against the clamped law. -/
lemma integral_clampLaw (hx : x ∈ Ioo a b) {f : ℝ → ℝ} (hf : Continuous f) {θa θb : ℝ}
    (ha : 0 ≤ θa) (hb : 0 ≤ θb) (h1 : θa + θb ≤ 1)
    (h : clampLaw a b x p = ENNReal.ofReal (1 - θa - θb) • p.map (clampTo a b)
        + ENNReal.ofReal θb • Measure.dirac b + ENNReal.ofReal θa • Measure.dirac a) :
    ∫ y, f y ∂(clampLaw a b x p) =
      (1 - θa - θb) * ∫ y, f (clampTo a b y) ∂p + θb * f b + θa * f a := by
  have hab : a ≤ b := (hx.1.trans hx.2).le
  have hi : Integrable f (p.map (clampTo a b)) :=
    (integrable_map_measure hf.aestronglyMeasurable (by fun_prop)).2 (integrable_clampTo hab hf)
  have hd (c : ℝ) : Integrable f (Measure.dirac c) := integrable_dirac (by simp)
  rw [h, integral_add_measure ((hi.smul_measure ENNReal.ofReal_ne_top).add_measure
      ((hd b).smul_measure ENNReal.ofReal_ne_top)) ((hd a).smul_measure ENNReal.ofReal_ne_top),
    integral_add_measure (hi.smul_measure ENNReal.ofReal_ne_top)
      ((hd b).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac, integral_map (by fun_prop) hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
  simp only [smul_eq_mul]

/-- The clamped law is a probability law. -/
lemma isProbabilityMeasure_clampLaw (hx : x ∈ Ioo a b) :
    IsProbabilityMeasure (clampLaw a b x p) := by
  obtain ⟨m, θa, θb, -, ha, hb, h1, -, -, -, -, h⟩ := clampLaw_weights (p := p) hx
  have : IsProbabilityMeasure (p.map (clampTo a b)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 ‹_›
  refine ⟨?_⟩
  rw [h]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) hb, ← ENNReal.ofReal_add (by linarith) ha,
    ← ENNReal.ofReal_one]
  congr 1; ring

/-- The clamped law lives on `[a, b]`. -/
lemma ae_mem_clampLaw (hx : x ∈ Ioo a b) : ∀ᵐ y ∂(clampLaw a b x p), y ∈ Icc a b := by
  obtain ⟨m, θa, θb, -, -, -, -, -, -, -, -, h⟩ := clampLaw_weights (p := p) hx
  have hab : a ≤ b := (hx.1.trans hx.2).le
  have h0 : p.map (clampTo a b) (Icc a b)ᶜ = 0 := by
    rw [Measure.map_apply (by fun_prop) measurableSet_Icc.compl]
    exact measure_mono_null (fun y hy ↦ hy (clampTo_mem hab y)) measure_empty
  have h2 (c : ℝ) (hc : c ∈ Icc a b) : Measure.dirac c (Icc a b)ᶜ = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Icc.compl, indicator_of_notMem (by simpa using hc)]
  change clampLaw a b x p (Icc a b)ᶜ = 0
  rw [h]
  simp [h0, h2 a (left_mem_Icc.2 hab), h2 b (right_mem_Icc.2 hab)]

/-- Continuous functions are integrable against the clamped law. -/
lemma integrable_clampLaw (hx : x ∈ Ioo a b) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f (clampLaw a b x p) := by
  have := isProbabilityMeasure_clampLaw (p := p) hx
  exact integrable_of_ae_mem_Icc hf (ae_mem_clampLaw hx)

/-- The clamped law has barycentre `x`. -/
lemma integral_id_clampLaw (hx : x ∈ Ioo a b) : ∫ y, y ∂(clampLaw a b x p) = x := by
  obtain ⟨m, θa, θb, hm, ha, hb, h1, ea, eb, -, -, h⟩ := clampLaw_weights (p := p) hx
  rw [integral_clampLaw hx continuous_id' ha hb h1 h, ← hm]
  have : max (x - m) 0 - max (m - x) 0 = x - m := by
    rcases le_total m x with h | h
    · rw [max_eq_left (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h), sub_zero]
    · rw [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]; ring
  linear_combination eb - ea + this

/-- Clamping does not raise the potential inside the interval. -/
lemma integral_abs_clampLaw_le (hx : x ∈ Ioo a b) (hp : Integrable id p) (hpx : ∫ y, y ∂p = x)
    {z : ℝ} (hz : z ∈ Icc a b) : ∫ y, |y - z| ∂(clampLaw a b x p) ≤ ∫ y, |y - z| ∂p := by
  obtain ⟨m, θa, θb, hm, ha, hb, h1, ea, eb, -, -, h⟩ := clampLaw_weights (p := p) hx
  have hab : a ≤ b := (hx.1.trans hx.2).le
  rw [integral_clampLaw hx (by fun_prop) ha hb h1 h]
  have hc := integrable_clampTo (p := p) hab continuous_id
  have hA := integrable_clampTo (p := p) hab (f := fun y ↦ |y - z|) (by fun_prop)
  set A := ∫ y, |clampTo a b y - z| ∂p with hAdef
  have hd : Integrable (fun y ↦ y - clampTo a b y) p := hp.sub hc
  have hsplit : ∫ y, |y - z| ∂p = A + ∫ y, |y - clampTo a b y| ∂p := by
    rw [hAdef, ← integral_add hA hd.abs]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only [clampTo]
    obtain ⟨h1, h2⟩ := hz
    rcases le_total y a with h3 | h3
    · rw [min_eq_right (h3.trans hab), max_eq_left h3, abs_of_nonpos (by linarith : y - z ≤ 0),
        abs_of_nonpos (by linarith : a - z ≤ 0), abs_of_nonpos (by linarith : y - a ≤ 0)]
      ring
    rcases le_total y b with h4 | h4
    · simp [min_eq_right h4, max_eq_right h3]
    · rw [min_eq_left h4, max_eq_right hab, abs_of_nonneg (by linarith : 0 ≤ y - z),
        abs_of_nonneg (by linarith : 0 ≤ b - z), abs_of_nonneg (by linarith : 0 ≤ y - b)]
      ring
  have hxm : |x - m| ≤ ∫ y, |y - clampTo a b y| ∂p := by
    rw [← hpx, hm, ← integral_sub (f := fun y ↦ y) (g := clampTo a b) hp hc]
    exact abs_integral_le_integral_abs
  have hAm : |m - z| ≤ A := by
    have : ∫ y, (clampTo a b y - z) ∂p = m - z := by
      rw [integral_sub (f := clampTo a b) hc (integrable_const z), hm]; simp
    rw [← this]; exact abs_integral_le_integral_abs
  have hsum : max (x - m) 0 + max (m - x) 0 = |x - m| := by
    rcases le_total m x with h | h
    · rw [max_eq_left (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h), add_zero,
        abs_of_nonneg (sub_nonneg.2 h)]
    · rw [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h), zero_add,
        abs_of_nonpos (sub_nonpos.2 h), neg_sub]
  have hb' : θb * (b - z - A) ≤ θb * (b - m) :=
    mul_le_mul_of_nonneg_left (by linarith [le_abs_self (m - z)]) hb
  have ha' : θa * (z - a - A) ≤ θa * (m - a) :=
    mul_le_mul_of_nonneg_left (by linarith [neg_le_abs (m - z)]) ha
  rw [hsplit, abs_of_nonneg (sub_nonneg.2 hz.2), abs_sub_comm a z,
    abs_of_nonneg (sub_nonneg.2 hz.1)]
  linear_combination hb' + ha' + eb + ea + hsum + hxm

end Clamp

/-- Clamping moves a point no further from a point of the interval. -/
lemma abs_clampTo_sub_le {a b x : ℝ} (hx : x ∈ Icc a b) (y : ℝ) :
    |clampTo a b y - x| ≤ |y - x| := by
  simpa [Real.dist_eq, clampTo_of_mem hx] using (lipschitzWith_clampTo a b).dist_le_mul y x

/-! ### Clamping on a finite family of disjoint intervals -/

/-- Every open set of the line is exhausted by finite families of disjoint closed intervals. -/
lemma _root_.IsOpen.exists_finset_Icc_subset {W : Set ℝ} (hW : IsOpen W) :
    ∃ I : ℕ → Finset (ℝ × ℝ), (∀ n, ∀ p ∈ I n, Icc p.1 p.2 ⊆ W) ∧
      (∀ n, (I n : Set (ℝ × ℝ)).PairwiseDisjoint fun p ↦ Ioo p.1 p.2) ∧
      ∀ x y, uIcc x y ⊆ W → ∀ᶠ n in atTop, ∃ p ∈ I n, x ∈ Ioo p.1 p.2 ∧ y ∈ Ioo p.1 p.2 := by
  set S : Set (ℚ × ℚ) := {r | (r.1 : ℝ) < r.2 ∧ Icc (r.1 : ℝ) r.2 ⊆ W} with hSdef
  have hfit (x y : ℝ) (h : uIcc x y ⊆ W) : ∃ r ∈ S, (r.1 : ℝ) < x ⊓ y ∧ x ⊔ y < r.2 := by
    obtain ⟨d, hd, hsub⟩ := (isCompact_uIcc (a := x) (b := y)).exists_thickening_subset_open hW h
    obtain ⟨r, h1, h2⟩ := exists_rat_btwn (show x ⊓ y - d < x ⊓ y by linarith)
    obtain ⟨t, h3, h4⟩ := exists_rat_btwn (show x ⊔ y < x ⊔ y + d by linarith)
    have hle : x ⊓ y ≤ x ⊔ y := inf_le_sup
    refine ⟨(r, t), ⟨by dsimp only; linarith, fun z hz ↦ hsub (Metric.mem_thickening_iff.2 ?_)⟩,
      h2, h3⟩
    refine ⟨max (x ⊓ y) (min z (x ⊔ y)), ⟨le_max_left _ _, max_le hle (min_le_right _ _)⟩, ?_⟩
    rw [Real.dist_eq, abs_lt]
    obtain ⟨hz1, hz2⟩ := hz
    dsimp only at hz1 hz2
    rcases le_total z (x ⊓ y) with h5 | h5
    · rw [min_eq_left (h5.trans hle), max_eq_left h5]; constructor <;> linarith
    rcases le_total z (x ⊔ y) with h6 | h6
    · rw [min_eq_left h6, max_eq_right h5]; constructor <;> linarith
    · rw [min_eq_right h6, max_eq_right hle]; constructor <;> linarith
  rcases S.eq_empty_or_nonempty with hS | hS
  · refine ⟨fun _ ↦ ∅, by simp, by simp, fun x y h ↦ ?_⟩
    obtain ⟨r, hr, -⟩ := hfit x y h
    simp [hS] at hr
  obtain ⟨f, hf⟩ := S.to_countable.exists_eq_range hS
  have hfS (i) : f i ∈ S := hf ▸ mem_range_self i
  set K : ℕ → Set ℝ := fun n ↦ ⋃ i ∈ Finset.range (n + 1), Icc ((f i).1 : ℝ) (f i).2 with hK
  have hKc (n) : IsCompact (K n) := (Finset.range (n + 1)).isCompact_biUnion fun _ _ ↦ isCompact_Icc
  set C : ℕ → ℕ → Set ℝ := fun n i ↦ connectedComponentIn (K n) (f i).1 with hC
  have hsubK (n i) (hi : i ∈ Finset.range (n + 1)) : Icc ((f i).1 : ℝ) (f i).2 ⊆ K n :=
    subset_biUnion_of_mem (u := fun i ↦ Icc ((f i).1 : ℝ) (f i).2) hi
  have hsubC (n i) (hi : i ∈ Finset.range (n + 1)) : Icc ((f i).1 : ℝ) (f i).2 ⊆ C n i :=
    isPreconnected_Icc.subset_connectedComponentIn (left_mem_Icc.2 (hfS i).1.le) (hsubK n i hi)
  have hCI (n i) (hi : i ∈ Finset.range (n + 1)) : C n i = Icc (sInf (C n i)) (sSup (C n i)) := by
    have hne : (C n i).Nonempty := ⟨_, hsubC n i hi (left_mem_Icc.2 (hfS i).1.le)⟩
    refine eq_Icc_of_connected_compact ⟨hne, isPreconnected_connectedComponentIn⟩ ?_
    refine (hKc n).of_isClosed_subset ?_ (connectedComponentIn_subset _ _)
    refine isClosed_of_closure_subset ?_
    refine isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn (hsubK n i hi (left_mem_Icc.2 (hfS i).1.le)))) ?_
    exact closure_minimal (connectedComponentIn_subset _ _) (hKc n).isClosed
  refine ⟨fun n ↦ (Finset.range (n + 1)).image fun i ↦ (sInf (C n i), sSup (C n i)), ?_, ?_, ?_⟩
  · intro n p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
    dsimp only
    rw [← hCI n i hi]
    refine (connectedComponentIn_subset _ _).trans (iUnion₂_subset fun j _ ↦ (hfS j).2)
  · intro n p hp q hq hpq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hq
    refine Set.disjoint_left.2 fun z hz hz' ↦ hpq ?_
    have h1 : z ∈ C n i := (hCI n i hi).symm ▸ Ioo_subset_Icc_self hz
    have h2 : z ∈ C n j := (hCI n j hj).symm ▸ Ioo_subset_Icc_self hz'
    have : C n i = C n j :=
      (connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm
    rw [this]
  · intro x y h
    obtain ⟨r, hr, h1, h2⟩ := hfit x y h
    obtain ⟨i, rfl⟩ := hf ▸ hr
    filter_upwards [eventually_ge_atTop i] with n hn
    have hi : i ∈ Finset.range (n + 1) := Finset.mem_range.2 (by omega)
    refine ⟨_, Finset.mem_image_of_mem _ hi, ?_⟩
    have h3 := hsubC n i hi
    have h4 := (hCI n i hi) ▸ h3 (left_mem_Icc.2 (hfS i).1.le)
    have h5 := (hCI n i hi) ▸ h3 (right_mem_Icc.2 (hfS i).1.le)
    obtain ⟨h6, h7⟩ := lt_inf_iff.1 h1
    obtain ⟨h8, h9⟩ := sup_lt_iff.1 h2
    exact ⟨⟨h4.1.trans_lt h6, h8.trans_le h5.2⟩, h4.1.trans_lt h7, h9.trans_le h5.2⟩

/-- The kernel that clamps `κ x` on the interval of the family containing `x`, and stays at `x`
outside the family. It is meant for a family of disjoint intervals. -/
noncomputable def clampKernel (J : Finset (ℝ × ℝ)) (κ : Kernel ℝ ℝ) : Kernel ℝ ℝ where
  toFun x := (∑ p ∈ J, (Ioo p.1 p.2).indicator (fun x ↦ clampLaw p.1 p.2 x (κ x)) x)
    + (⋃ p ∈ J, Ioo p.1 p.2)ᶜ.indicator Measure.dirac x
  measurable' := by
    have hm (a b : ℝ) : Measurable fun x ↦ clampLaw a b x (κ x) := by
      have h1 : Measurable fun x ↦ ∫ y, clampTo a b y ∂(κ x) :=
        ((continuous_clampTo a b).stronglyMeasurable.integral_kernel (κ := κ)).measurable
      refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
      have h2 : Measurable fun x ↦ (κ x).map (clampTo a b) s := by
        simp_rw [Measure.map_apply (continuous_clampTo a b).measurable hs]
        exact κ.measurable_coe ((continuous_clampTo a b).measurable hs)
      simp only [clampLaw, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      fun_prop
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    simp only [FunLike.coe_add, FunLike.coe_sum, Pi.add_apply, Finset.sum_apply]
    refine Measurable.add (Finset.measurable_fun_sum _ fun p _ ↦ ?_) ?_
    · exact (Measure.measurable_coe hs).comp ((hm _ _).indicator measurableSet_Ioo)
    · exact (Measure.measurable_coe hs).comp (Measure.measurable_dirac.indicator
        (J.measurableSet_biUnion fun _ _ ↦ measurableSet_Ioo).compl)

section ClampKernel

variable {J : Finset (ℝ × ℝ)} {κ : Kernel ℝ ℝ} {x : ℝ}

/-- Outside the family the clamped kernel stays put. -/
lemma clampKernel_of_notMem (h : x ∉ ⋃ p ∈ J, Ioo p.1 p.2) :
    clampKernel J κ x = Measure.dirac x := by
  change (∑ p ∈ J, (Ioo p.1 p.2).indicator (fun x ↦ clampLaw p.1 p.2 x (κ x)) x)
    + _ = _
  rw [indicator_of_mem (mem_compl h), Finset.sum_eq_zero, zero_add]
  exact fun p hp ↦ indicator_of_notMem (fun hx ↦ h (mem_biUnion hp hx)) _

/-- On an interval of the family the clamped kernel is the clamped law. -/
lemma clampKernel_of_mem (hJ : (J : Set (ℝ × ℝ)).PairwiseDisjoint fun p ↦ Ioo p.1 p.2)
    {p : ℝ × ℝ} (hp : p ∈ J) (hx : x ∈ Ioo p.1 p.2) :
    clampKernel J κ x = clampLaw p.1 p.2 x (κ x) := by
  change (∑ q ∈ J, (Ioo q.1 q.2).indicator (fun x ↦ clampLaw q.1 q.2 x (κ x)) x)
    + _ = _
  have h : x ∉ (⋃ q ∈ J, Ioo q.1 q.2)ᶜ := not_not_intro (mem_biUnion hp hx)
  rw [indicator_of_notMem h, add_zero, Finset.sum_eq_single_of_mem p hp, indicator_of_mem hx]
  exact fun q hq hqp ↦ indicator_of_notMem
    (fun hx' ↦ Set.disjoint_left.1 (hJ hq hp hqp) hx' hx) _

variable [IsMarkovKernel κ]

/-- The clamped kernel of a disjoint family is a Markov kernel. -/
lemma isMarkovKernel_clampKernel (hJ : (J : Set (ℝ × ℝ)).PairwiseDisjoint fun p ↦ Ioo p.1 p.2) :
    IsMarkovKernel (clampKernel J κ) := by
  refine ⟨fun x ↦ ?_⟩
  by_cases h : x ∈ ⋃ p ∈ J, Ioo p.1 p.2
  · obtain ⟨p, hp, hx⟩ := mem_iUnion₂.1 h
    rw [clampKernel_of_mem hJ hp hx]
    exact isProbabilityMeasure_clampLaw hx
  · rw [clampKernel_of_notMem h]; infer_instance

/-- The clamped kernel keeps the barycentre at every point. -/
lemma clampKernel_barycentre (hJ : (J : Set (ℝ × ℝ)).PairwiseDisjoint fun p ↦ Ioo p.1 p.2)
    (x : ℝ) : Integrable id (clampKernel J κ x) ∧ ∫ y, y ∂(clampKernel J κ x) = x := by
  by_cases h : x ∈ ⋃ p ∈ J, Ioo p.1 p.2
  · obtain ⟨p, hp, hx⟩ := mem_iUnion₂.1 h
    rw [clampKernel_of_mem hJ hp hx]
    exact ⟨integrable_clampLaw hx continuous_id, integral_id_clampLaw hx⟩
  · rw [clampKernel_of_notMem h]
    exact ⟨integrable_dirac (by simp), integral_dirac _ _⟩

/-- Where neither the point nor the strike share an interval of the family, the clamped kernel
does not change the call and put values. -/
lemma integral_abs_sub_clampKernel_eq
    (hJ : (J : Set (ℝ × ℝ)).PairwiseDisjoint fun p ↦ Ioo p.1 p.2) {z : ℝ}
    (hz : ∀ p ∈ J, x ∈ Ioo p.1 p.2 → z ∉ Ioo p.1 p.2) :
    ∫ y, |y - z| ∂(clampKernel J κ x) = |x - z| := by
  by_cases h : x ∈ ⋃ p ∈ J, Ioo p.1 p.2
  swap
  · rw [clampKernel_of_notMem h, integral_dirac]
  obtain ⟨p, hp, hx⟩ := mem_iUnion₂.1 h
  rw [clampKernel_of_mem hJ hp hx]
  have := isProbabilityMeasure_clampLaw (p := κ x) hx
  have hmem := ae_mem_clampLaw (p := κ x) hx
  have hid : Integrable (fun y ↦ y) (clampLaw p.1 p.2 x (κ x)) :=
    integrable_clampLaw hx continuous_id
  have hmean := integral_id_clampLaw (p := κ x) hx
  have hz' : z ≤ p.1 ∨ p.2 ≤ z := by
    by_contra h
    rw [not_or, not_le, not_le] at h
    exact hz p hp hx ⟨h.1, h.2⟩
  rcases hz' with h | h
  · have e1 : ∫ y, |y - z| ∂(clampLaw p.1 p.2 x (κ x))
        = ∫ y, (y - z) ∂(clampLaw p.1 p.2 x (κ x)) :=
      integral_congr_ae (hmem.mono fun y hy ↦ abs_of_nonneg (sub_nonneg.2 (h.trans hy.1)))
    rw [e1, integral_sub hid (integrable_const z), hmean,
      abs_of_nonneg (sub_nonneg.2 (h.trans hx.1.le))]
    simp
  · have e1 : ∫ y, |y - z| ∂(clampLaw p.1 p.2 x (κ x))
        = ∫ y, (z - y) ∂(clampLaw p.1 p.2 x (κ x)) :=
      integral_congr_ae (hmem.mono fun y hy ↦ by
        dsimp only
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hy.2.trans h))])
    rw [e1, integral_sub (integrable_const z) hid, hmean, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 (hx.2.le.trans h))]
    simp

/-- The clamped kernel keeps first moments and the mean. -/
lemma integrable_id_clampKernel_comp
    (hJ : (J : Set (ℝ × ℝ)).PairwiseDisjoint fun p ↦ Ioo p.1 p.2) {σ : Measure ℝ}
    [IsFiniteMeasure σ] (hσ : Integrable id σ) :
    Integrable id (clampKernel J κ ∘ₘ σ) ∧ ∫ y, y ∂(clampKernel J κ ∘ₘ σ) = ∫ x, x ∂σ := by
  have := isMarkovKernel_clampKernel (κ := κ) hJ
  set C : ℝ := ∑ p ∈ J, (|p.1| + |p.2|) with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hnorm (x : ℝ) : ∫ y, ‖id y‖ ∂(clampKernel J κ x) ≤ |x| + C := by
    by_cases h : x ∈ ⋃ p ∈ J, Ioo p.1 p.2
    · obtain ⟨p, hp, hx⟩ := mem_iUnion₂.1 h
      rw [clampKernel_of_mem hJ hp hx]
      have := isProbabilityMeasure_clampLaw (p := κ x) hx
      have h1 : ∀ᵐ y ∂(clampLaw p.1 p.2 x (κ x)), ‖id y‖ ≤ C :=
        (ae_mem_clampLaw hx).mono fun y hy ↦ by
          refine le_trans ?_ (Finset.single_le_sum (f := fun p ↦ |p.1| + |p.2|)
            (fun _ _ ↦ by positivity) hp)
          exact (abs_le_max_abs_abs hy.1 hy.2).trans
            (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
      refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
        (integrable_const C) h1).trans ?_
      simp
    · rw [clampKernel_of_notMem h, integral_dirac]
      exact le_add_of_nonneg_right hC0
  have hi : Integrable id (clampKernel J κ ∘ₘ σ) := by
    refine (Measure.integrable_comp_iff aestronglyMeasurable_id).2
      ⟨ae_of_all _ fun x ↦ (clampKernel_barycentre hJ x).1, ?_⟩
    refine (hσ.abs.add (integrable_const C)).mono' ?_ (ae_of_all _ fun x ↦ ?_)
    · exact (stronglyMeasurable_id.norm.integral_kernel
        (κ := clampKernel J κ)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      exact hnorm x
  refine ⟨hi, ?_⟩
  rw [(Integrable.integral_measureComp (f := fun y ↦ y) hi).2]
  exact integral_congr_ae (ae_of_all _ fun x ↦ (clampKernel_barycentre hJ x).2)

/-- The change of the potential under the clamped kernel, as an integral. -/
lemma absPotential_clampKernel_comp
    (hJ : (J : Set (ℝ × ℝ)).PairwiseDisjoint fun p ↦ Ioo p.1 p.2) {σ : Measure ℝ}
    [IsFiniteMeasure σ] (hσ : Integrable id σ) (z : ℝ) :
    Integrable (fun x ↦ ∫ y, |y - z| ∂(clampKernel J κ x) - |x - z|) σ ∧
      absPotential (clampKernel J κ ∘ₘ σ) z
        = absPotential σ z + ∫ x, (∫ y, |y - z| ∂(clampKernel J κ x) - |x - z|) ∂σ := by
  have := isMarkovKernel_clampKernel (κ := κ) hJ
  have h := Integrable.integral_measureComp
    (integrable_abs_sub_const (integrable_id_clampKernel_comp (κ := κ) hJ hσ).1 z)
  refine ⟨h.1.sub (integrable_abs_sub_const hσ z), ?_⟩
  rw [integral_sub h.1 (integrable_abs_sub_const hσ z), absPotential, absPotential, h.2]
  ring

/-- Outside the intervals the clamped kernel does not change the potential. -/
lemma absPotential_clampKernel_comp_of_notMem
    (hJ : (J : Set (ℝ × ℝ)).PairwiseDisjoint fun p ↦ Ioo p.1 p.2) {σ : Measure ℝ}
    [IsFiniteMeasure σ] (hσ : Integrable id σ) {z : ℝ} (hz : ∀ p ∈ J, z ∉ Ioo p.1 p.2) :
    absPotential (clampKernel J κ ∘ₘ σ) z = absPotential σ z := by
  rw [(absPotential_clampKernel_comp hJ hσ z).2, integral_eq_zero_of_ae, add_zero]
  refine ae_of_all _ fun x ↦ ?_
  simp [integral_abs_sub_clampKernel_eq hJ (x := x) fun p hp _ ↦ hz p hp]

/-- On an interval of the family the clamped kernel raises the potential of a law that agrees with
`ρ` there by at most what `κ` raises the potential of `ρ`. -/
lemma absPotential_clampKernel_comp_le
    (hJ : (J : Set (ℝ × ℝ)).PairwiseDisjoint fun p ↦ Ioo p.1 p.2)
    (hκ : ∀ x, Integrable id (κ x) ∧ ∫ y, y ∂(κ x) = x) {σ ρ : Measure ℝ}
    [IsFiniteMeasure σ] [IsFiniteMeasure ρ] (hσ : Integrable id σ) (hρ : Integrable id ρ)
    (hρκ : Integrable id (κ ∘ₘ ρ)) {p : ℝ × ℝ} (hp : p ∈ J) {z : ℝ} (hz : z ∈ Ioo p.1 p.2)
    (hres : σ.restrict (Ioo p.1 p.2) = ρ.restrict (Ioo p.1 p.2)) :
    absPotential (clampKernel J κ ∘ₘ σ) z
      ≤ absPotential σ z + (absPotential (κ ∘ₘ ρ) z - absPotential ρ z) := by
  obtain ⟨hDi, hsum⟩ := absPotential_clampKernel_comp (κ := κ) hJ hσ z
  set D : ℝ → ℝ := fun x ↦ ∫ y, |y - z| ∂(clampKernel J κ x) - |x - z| with hD
  have hD0 (x : ℝ) (hx : x ∉ Ioo p.1 p.2) : D x = 0 := by
    refine sub_eq_zero.2 (integral_abs_sub_clampKernel_eq hJ fun q hq hxq hzq ↦ hx ?_)
    have : q = p := by
      by_contra hne
      exact Set.disjoint_left.1 (hJ hq hp hne) hzq hz
    exact this ▸ hxq
  set E : ℝ → ℝ := fun x ↦ ∫ y, |y - z| ∂(κ x) - |x - z| with hE
  have h := Integrable.integral_measureComp (integrable_abs_sub_const hρκ z)
  have hEi : Integrable E ρ := h.1.sub (integrable_abs_sub_const hρ z)
  have hE0 (x : ℝ) : 0 ≤ E x := by
    have h1 := abs_sub_le_absPotential (hκ x).1 z
    rw [(hκ x).2, abs_sub_comm] at h1
    exact sub_nonneg.2 h1
  have hEint : ∫ x, E x ∂ρ = absPotential (κ ∘ₘ ρ) z - absPotential ρ z := by
    simp only [hE]
    rw [integral_sub h.1 (integrable_abs_sub_const hρ z), absPotential, absPotential, h.2]
  have h1 : ∫ x, D x ∂σ ≤ ∫ x, E x ∂ρ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hD0, hres]
    refine le_trans ?_ (setIntegral_le_integral (s := Ioo p.1 p.2) hEi (ae_of_all _ hE0))
    refine setIntegral_mono_on ?_ hEi.integrableOn measurableSet_Ioo fun x hx ↦ ?_
    · change Integrable D (ρ.restrict (Ioo p.1 p.2))
      rw [← hres]
      exact hDi.restrict
    · simp only [hD, hE, clampKernel_of_mem hJ hp hx]
      exact sub_le_sub_right (integral_abs_clampLaw_le hx (hκ x).1 (hκ x).2
        (Ioo_subset_Icc_self hz)) _
  rw [hsum]
  linarith

end ClampKernel

/-! ### The limits -/

/-- Clamped kernels composed with laws that agree with `ρ` on the intervals converge when the
laws converge to `ρ`. -/
lemma tendsto_integral_clampKernel_compProd {J : Finset (ℝ × ℝ)}
    (hJ : (J : Set (ℝ × ℝ)).PairwiseDisjoint fun p ↦ Ioo p.1 p.2) {κ : Kernel ℝ ℝ}
    [IsMarkovKernel κ] {σs : ℕ → ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure ℝ}
    (ht : Tendsto σs atTop (𝓝 ρ)) (hres : ∀ᶠ k in atTop, ∀ p ∈ J,
      (σs k : Measure ℝ).restrict (Ioo p.1 p.2) = (ρ : Measure ℝ).restrict (Ioo p.1 p.2))
    (g : ℝ × ℝ →ᵇ ℝ) :
    Tendsto (fun k ↦ ∫ z, g z ∂((σs k : Measure ℝ) ⊗ₘ clampKernel J κ)) atTop
      (𝓝 (∫ z, g z ∂((ρ : Measure ℝ) ⊗ₘ clampKernel J κ))) := by
  have := isMarkovKernel_clampKernel (κ := κ) hJ
  set U : Set ℝ := ⋃ p ∈ J, Ioo p.1 p.2 with hU
  have hUm : MeasurableSet U := J.measurableSet_biUnion fun _ _ ↦ measurableSet_Ioo
  set F : ℝ → ℝ := fun x ↦ ∫ y, g (x, y) ∂(clampKernel J κ x) with hF
  set d : ℝ →ᵇ ℝ := g.compContinuous ⟨fun x ↦ (x, x), by fun_prop⟩ with hd
  have hsplit (q : Measure ℝ) [IsProbabilityMeasure q] :
      ∫ z, g z ∂(q ⊗ₘ clampKernel J κ)
        = (∫ x in U, F x ∂q) + ((∫ x, d x ∂q) - ∫ x in U, d x ∂q) := by
    have hi : Integrable g (q ⊗ₘ clampKernel J κ) := g.integrable _
    have hFi : Integrable F q := hi.integral_compProd
    rw [Measure.integral_compProd hi, ← integral_add_compl hUm hFi,
      ← integral_add_compl hUm (d.integrable q), add_sub_cancel_left]
    refine congrArg _ (setIntegral_congr_fun hUm.compl fun x hx ↦ ?_)
    simp only [hF, clampKernel_of_notMem hx, integral_dirac]
    rfl
  have hr : ∀ᶠ k in atTop, (σs k : Measure ℝ).restrict U = (ρ : Measure ℝ).restrict U := by
    filter_upwards [hres] with k hk
    rw [hU, Measure.restrict_biUnion_finset hJ fun _ ↦ measurableSet_Ioo,
      Measure.restrict_biUnion_finset hJ fun _ ↦ measurableSet_Ioo]
    exact congrArg _ (funext fun p ↦ hk p p.2)
  have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 ht d)
  rw [hsplit]
  refine ((h1.sub_const _).const_add _).congr' ?_
  filter_upwards [hr] with k hk
  rw [hsplit, hk]

/-- Clamped laws converge to the law: the intervals surround a neighbourhood of the barycentre
and the nearest points converge. -/
lemma tendsto_integral_clampLaw {p : Measure ℝ} [IsProbabilityMeasure p] {x d : ℝ}
    (hp : Integrable id p) (hpx : ∫ y, y ∂p = x) (hd : 0 < d) {I : ℕ → ℝ × ℝ}
    (hx : ∀ᶠ n in atTop, x ∈ Ioo (I n).1 (I n).2)
    (hnear : ∀ z, |z - x| < d → ∀ᶠ n in atTop, z ∈ Ioo (I n).1 (I n).2)
    (hcl : ∀ᵐ y ∂p, Tendsto (fun n ↦ clampTo (I n).1 (I n).2 y) atTop (𝓝 y)) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun n ↦ ∫ y, f y ∂(clampLaw (I n).1 (I n).2 x p)) atTop (𝓝 (∫ y, f y ∂p)) := by
  set m : ℕ → ℝ := fun n ↦ ∫ y, clampTo (I n).1 (I n).2 y ∂p with hm
  have hmx : Tendsto m atTop (𝓝 x) := by
    rw [← hpx]
    refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ |x| + |y - x|)
      (.of_forall fun n ↦ (continuous_clampTo _ _).aestronglyMeasurable) ?_
      ((integrable_const _).add (integrable_abs_sub_const hp x)) hcl
    filter_upwards [hx] with n hn
    refine ae_of_all _ fun y ↦ ?_
    rw [Real.norm_eq_abs]
    linarith [abs_clampTo_sub_le (Ioo_subset_Icc_self hn) y,
      abs_sub_abs_le_abs_sub (clampTo (I n).1 (I n).2 y) x]
  have hr := hnear (x + d / 2) (by
    rw [add_sub_cancel_left, abs_of_pos (by positivity)]; linarith)
  have hl := hnear (x - d / 2) (by
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]; linarith)
  have hθ : Tendsto (fun n ↦ |x - m n| / (d / 4)) atTop (𝓝 0) := by
    simpa using ((hmx.const_sub x).abs.div_const (d / 4))
  have hθs : ∀ᶠ n in atTop, ∃ θa θb : ℝ, 0 ≤ θa ∧ θa ≤ |x - m n| / (d / 4) ∧ 0 ≤ θb ∧
      θb ≤ |x - m n| / (d / 4) ∧ ∫ y, f y ∂(clampLaw (I n).1 (I n).2 x p)
        = (1 - θa - θb) * ∫ y, f (clampTo (I n).1 (I n).2 y) ∂p
          + θb * f (I n).2 + θa * f (I n).1 := by
    filter_upwards [hx, hr, hl, hmx.eventually (Metric.ball_mem_nhds x (by positivity :
      0 < d / 4))] with n hn hnr hnl hmn
    obtain ⟨m', θa, θb, hm', ha, hb, h1, -, -, ea, eb, h⟩ := clampLaw_weights (p := p) hn
    have hm'' : m' = m n := hm'
    change dist (m n) x < d / 4 at hmn
    rw [Real.dist_eq, abs_lt] at hmn
    have e1 : d / 4 ≤ (I n).2 - m n := by linarith [hnr.2]
    have e2 : d / 4 ≤ m n - (I n).1 := by linarith [hnl.1]
    refine ⟨θa, θb, ha, ?_, hb, ?_, integral_clampLaw hn f.continuous ha hb h1 h⟩
    · rw [ea, hm'']
      refine div_le_div₀ (abs_nonneg _) (max_le ?_ (abs_nonneg _)) (by positivity) e2
      rw [abs_sub_comm]; exact le_abs_self _
    · rw [eb, hm'']
      exact div_le_div₀ (abs_nonneg _) (max_le (le_abs_self _) (abs_nonneg _)) (by positivity) e1
  obtain ⟨M, hM⟩ := eventually_atTop.1 hθs
  choose! θa θb hθM using hM
  have hθ' := (eventually_ge_atTop M).mono hθM
  have ha : Tendsto θa atTop (𝓝 0) := squeeze_zero' (hθ'.mono fun n h ↦ h.1)
    (hθ'.mono fun n h ↦ h.2.1) hθ
  have hb : Tendsto θb atTop (𝓝 0) := squeeze_zero' (hθ'.mono fun n h ↦ h.2.2.1)
    (hθ'.mono fun n h ↦ h.2.2.2.1) hθ
  have hA : Tendsto (fun n ↦ ∫ y, f (clampTo (I n).1 (I n).2 y) ∂p) atTop
      (𝓝 (∫ y, f y ∂p)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
      (fun n ↦ (f.continuous.comp (continuous_clampTo _ _)).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ ae_of_all _ fun y ↦ f.norm_coe_le_norm _) ?_
    filter_upwards [hcl] with y hy
    exact (f.continuous.tendsto y).comp hy
  have h0 {θ u : ℕ → ℝ} (hθ0 : Tendsto θ atTop (𝓝 0)) (hu : ∀ n, ‖u n‖ ≤ ‖f‖) :
      Tendsto (fun n ↦ θ n * u n) atTop (𝓝 0) :=
    hθ0.zero_mul_isBoundedUnder_le (isBoundedUnder_of ⟨‖f‖, hu⟩)
  have h := ((((ha.const_sub 1).sub hb).mul hA).add
    (h0 hb fun n ↦ f.norm_coe_le_norm (I n).2)).add (h0 ha fun n ↦ f.norm_coe_le_norm (I n).1)
  rw [sub_zero, sub_zero, one_mul, add_zero, add_zero] at h
  exact h.congr' (hθ'.mono fun n h ↦ h.2.2.2.2.symm)

/-- Where the family exhausts `W`, the clamped kernels converge to the kernel, if the latter
lives on the closure of the component of `W`. -/
lemma tendsto_integral_clampKernel {W : Set ℝ} (hW : IsOpen W) {I : ℕ → Finset (ℝ × ℝ)}
    (hIW : ∀ n, ∀ p ∈ I n, Icc p.1 p.2 ⊆ W)
    (hJ : ∀ n, (I n : Set (ℝ × ℝ)).PairwiseDisjoint fun p ↦ Ioo p.1 p.2)
    (hI : ∀ x y, uIcc x y ⊆ W → ∀ᶠ n in atTop, ∃ p ∈ I n, x ∈ Ioo p.1 p.2 ∧ y ∈ Ioo p.1 p.2)
    {κ : Kernel ℝ ℝ} [IsMarkovKernel κ] {x : ℝ} (hκ : Integrable id (κ x))
    (hκx : ∫ y, y ∂(κ x) = x) (hout : x ∉ W → κ x = Measure.dirac x)
    (hin : x ∈ W → ∀ᵐ y ∂(κ x), y ∈ closure (connectedComponentIn W x)) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun n ↦ ∫ y, f y ∂(clampKernel (I n) κ x)) atTop (𝓝 (∫ y, f y ∂(κ x))) := by
  by_cases hx : x ∈ W
  swap
  · refine tendsto_const_nhds.congr fun n ↦ ?_
    rw [hout hx, clampKernel_of_notMem]
    rintro h
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 h
    exact hx (hIW n p hp (Ioo_subset_Icc_self hxp))
  have hex := hI x x (by simpa using hx)
  have : ∀ n, ∃ p : ℝ × ℝ, (∃ q ∈ I n, x ∈ Ioo q.1 q.2) → p ∈ I n ∧ x ∈ Ioo p.1 p.2 := by
    intro n
    by_cases h : ∃ q ∈ I n, x ∈ Ioo q.1 q.2
    · obtain ⟨q, hq⟩ := h
      exact ⟨q, fun _ ↦ hq⟩
    · exact ⟨0, fun h' ↦ absurd h' h⟩
  choose p hp using this
  have hpx : ∀ᶠ n in atTop, p n ∈ I n ∧ x ∈ Ioo (p n).1 (p n).2 :=
    hex.mono fun n ⟨q, hq, hxq, _⟩ ↦ hp n ⟨q, hq, hxq⟩
  have hz (z : ℝ) (h : uIcc x z ⊆ W) : ∀ᶠ n in atTop, z ∈ Ioo (p n).1 (p n).2 := by
    filter_upwards [hI x z h, hpx] with n ⟨q, hq, hxq, hzq⟩ hn
    have : q = p n := by
      by_contra hne
      exact Set.disjoint_left.1 (hJ n hq hn.1 hne) hxq hn.2
    exact this ▸ hzq
  have hcl : ∀ᵐ y ∂(κ x),
      Tendsto (fun n ↦ clampTo (p n).1 (p n).2 y) atTop (𝓝 y) := by
    filter_upwards [hin hx] with y hy
    refine Metric.tendsto_nhds.2 fun δ hδ ↦ ?_
    obtain ⟨z, hzC, hzy⟩ := Metric.mem_closure_iff.1 hy (δ / 2) (by positivity)
    have hsub : uIcc x z ⊆ W :=
      (isPreconnected_connectedComponentIn.ordConnected.uIcc_subset
        (mem_connectedComponentIn hx) hzC).trans (connectedComponentIn_subset _ _)
    filter_upwards [hz z hsub] with n hn
    have h1 : |clampTo (p n).1 (p n).2 y - clampTo (p n).1 (p n).2 z| ≤ |y - z| := by
      simpa [Real.dist_eq] using (lipschitzWith_clampTo (p n).1 (p n).2).dist_le_mul y z
    rw [clampTo_of_mem (Ioo_subset_Icc_self hn)] at h1
    rw [Real.dist_eq] at hzy ⊢
    have h2 := abs_sub_le (clampTo (p n).1 (p n).2 y) z y
    rw [abs_sub_comm z y] at h2
    linarith
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.1 hW x hx
  have hnear (z : ℝ) (h : |z - x| < d) : ∀ᶠ n in atTop, z ∈ Ioo (p n).1 (p n).2 := by
    refine hz z (fun t ht ↦ hball ?_)
    rw [Metric.mem_ball, Real.dist_eq]
    exact (abs_sub_left_of_mem_uIcc ht).trans_lt h
  refine (tendsto_integral_clampLaw hκ hκx hd (hpx.mono fun _ h ↦ h.2) hnear hcl f).congr' ?_
  exact hpx.mono fun n h ↦ by dsimp only; rw [clampKernel_of_mem (hJ n) h.1 h.2]

end MathFinLib
