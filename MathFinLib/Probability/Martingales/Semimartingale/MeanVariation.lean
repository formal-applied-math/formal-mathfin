/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import BrownianMotion.StochasticIntegral.Quasimartingale.Basic
public import MathFinLib.Probability.Discrete.MartingaleTransform
public import Mathlib.Probability.Martingale.Centering
import MathFinLib.Probability.Martingales.Semimartingale.BurkholderInequality

/-!
# Mean variation in discrete time

The **mean variation** of an adapted process `f 0, …, f N` is the sum of the numbers
`E|E[f (k + 1) - f k | 𝓖 k]|`, `k < N`. It is `0` for a martingale. The mean variations of a
quasimartingale in continuous time along the partitions of `[0, T]` have a common bound. This module
collects what a bound for the mean variation gives in discrete time.

* **Doob's decomposition.** Let `V` be the mean variation of `f`. The increments of the predictable
  part `A` satisfy `∑ E|A (k + 1) - A k| ≤ V`, also along a subsequence of the times. If `|f| ≤ c`,
  the martingale part `M` satisfies `E M_N² ≤ E f_N² + 2 c V`.
* **Transforms.** For predictable `v` with `|v| ≤ 1` the transform `∑ v (k + 1) (f (k + 1) - f k)`
  satisfies a weak-type inequality `r P(max |…| ≥ r) ≤ 4 E|f_N - f_0| + 6 V`. It follows from
  Burkholder's inequality for the martingale part. The constants are not the best ones.
* **Quasimartingales.** BrownianMotion's `IsRealQuasimartingale` bounds the means of the elementary
  integrals of indicators. This gives the common bound for the mean variations.

## Main results

* `memLp_predictablePart`, `memLp_martingalePart`: the parts of Doob's decomposition of a process in
  `Lᵖ` are in `Lᵖ`.
* `sum_integral_norm_predictablePart_sub_le`: the variation of the predictable part in the mean.
* `integral_sq_martingalePart_le`: the second moment of the martingale part of a bounded process.
* `mul_measure_le_martingaleTransform_le_add_sum`: the weak-type inequality for transforms.
* `exists_forall_sum_integral_abs_condExp_le`: the mean variations of a quasimartingale along
  partitions are bounded.

## References

* [D. L. Burkholder, *Martingale transforms*][Burkholder1966], for transforms of martingales
* [K. M. Rao, *Quasi-martingales*][Rao1969]

## Tags

mean variation, quasimartingale, Doob decomposition, martingale transform, weak-type inequality,
MSC 60G42, MSC 60G48, MSC 60E15
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-! ### Doob's decomposition -/

section Doob

variable {𝓖 : Filtration ℕ mΩ}

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : ℕ → Ω → E}

/-- The predictable part of a process in `Lᵖ`, `p ≥ 1`, is in `Lᵖ`. -/
theorem memLp_predictablePart {p : ℝ≥0∞} (hp : 1 ≤ p) (hf : ∀ n, MemLp (f n) p P) (n : ℕ) :
    MemLp (predictablePart f 𝓖 P n) p P :=
  memLp_finsetSum' _ fun k _ ↦ ((hf (k + 1)).sub (hf k)).condExp hp

/-- The martingale part of a process in `Lᵖ`, `p ≥ 1`, is in `Lᵖ`. -/
theorem memLp_martingalePart {p : ℝ≥0∞} (hp : 1 ≤ p) (hf : ∀ n, MemLp (f n) p P) (n : ℕ) :
    MemLp (martingalePart f 𝓖 P n) p P :=
  (hf n).sub (memLp_predictablePart hp hf n)

/-- **The predictable part along a subsequence of the times.** Its increments between the times
`t 0 ≤ t 1 ≤ … ≤ t N` have in the mean at most the sum of the norms which the conditional means of
the single steps between `t 0` and `t N` have. -/
theorem sum_integral_norm_predictablePart_sub_le {t : ℕ → ℕ} (ht : Monotone t) (N : ℕ) :
    ∑ k ∈ Finset.range N, ∫ ω, ‖predictablePart f 𝓖 P (t (k + 1)) ω
        - predictablePart f 𝓖 P (t k) ω‖ ∂P
      ≤ ∑ j ∈ Finset.Ico (t 0) (t N), ∫ ω, ‖P[f (j + 1) - f j | 𝓖 j] ω‖ ∂P := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← Finset.sum_Ico_consecutive _ (ht N.zero_le) (ht N.le_succ)]
    refine add_le_add ih ?_
    rw [← integral_finsetSum _ fun j _ ↦ integrable_condExp.norm]
    refine integral_mono_of_nonneg (.of_forall fun ω ↦ norm_nonneg _)
      (integrable_finsetSum _ fun j _ ↦ integrable_condExp.norm) (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [← Pi.sub_apply, predictablePart, predictablePart,
      ← Finset.sum_Ico_eq_sub _ (ht N.le_succ), Finset.sum_apply]
    exact norm_sum_le _ _

end NormedSpace

variable [IsFiniteMeasure P] {f v : ℕ → Ω → ℝ}

/-- **The second moment of the martingale part.** For an adapted process with `|f| ≤ c` it is at
most the second moment of `f` plus `2 c` times the mean variation. -/
theorem integral_sq_martingalePart_le {c : ℝ} (hf : StronglyAdapted 𝓖 f)
    (hc : ∀ n, ∀ᵐ ω ∂P, |f n ω| ≤ c) (n : ℕ) :
    ∫ ω, martingalePart f 𝓖 P n ω ^ 2 ∂P ≤ ∫ ω, f n ω ^ 2 ∂P
      + 2 * c * ∑ k ∈ Finset.range n, ∫ ω, |P[f (k + 1) - f k | 𝓖 k] ω| ∂P := by
  have hf2 (n : ℕ) : MemLp (f n) 2 P :=
    .of_bound ((hf n).mono (𝓖.le n)).aestronglyMeasurable c (hc n)
  induction n with
  | zero => simp
  | succ n ih =>
    have hM := martingale_martingalePart (μ := P) hf fun n ↦ (hf2 n).integrable one_le_two
    set M := martingalePart f 𝓖 P with hMdef
    set a : Ω → ℝ := P[f (n + 1) - f n | 𝓖 n] with ha
    have h2 (n : ℕ) : MemLp (M n) 2 P := memLp_martingalePart one_le_two hf2 n
    have hd : MemLp (f (n + 1) - f n) 2 P := (hf2 (n + 1)).sub (hf2 n)
    have ha2 : MemLp a 2 P := hd.condExp one_le_two
    have haM : StronglyMeasurable[𝓖 n] a := stronglyMeasurable_condExp
    have hMs (ω : Ω) : M (n + 1) ω = M n ω + (f (n + 1) ω - f n ω - a ω) := by
      simp only [hMdef, martingalePart, predictablePart_add_one, Pi.sub_apply, Pi.add_apply, ha]
      ring
    have hda : MemLp (f (n + 1) - f n - a) 2 P := hd.sub ha2
    -- the conditional mean of the step is `0`
    have h0 : P[f (n + 1) - f n - a | 𝓖 n] =ᵐ[P] 0 := by
      filter_upwards [condExp_sub (hd.integrable one_le_two) (ha2.integrable one_le_two) (𝓖 n)]
        with ω h1
      rw [h1, Pi.sub_apply, condExp_of_stronglyMeasurable (𝓖.le n) haM
        (ha2.integrable one_le_two), Pi.zero_apply, sub_self]
    have hW {W : Ω → ℝ} (hWm : StronglyMeasurable[𝓖 n] W) (hW2 : MemLp W 2 P) :
        ∫ ω, W ω * (f (n + 1) - f n - a) ω ∂P = 0 := by
      have h1 := condExp_mul_of_stronglyMeasurable_left hWm (hW2.integrable_mul hda)
        (hda.integrable one_le_two)
      calc ∫ ω, W ω * (f (n + 1) - f n - a) ω ∂P
          = ∫ ω, P[W * (f (n + 1) - f n - a) | 𝓖 n] ω ∂P := (integral_condExp (𝓖.le n)).symm
        _ = ∫ _, (0 : ℝ) ∂P := integral_congr_ae (by
            filter_upwards [h1, h0] with ω h1 h0
            rw [h1, Pi.mul_apply, h0, Pi.zero_apply, mul_zero])
        _ = 0 := integral_zero Ω ℝ
    set W : Ω → ℝ := M n - a - f n with hWdef
    have hW2 : MemLp W 2 P := ((h2 n).sub ha2).sub (hf2 n)
    have h3 := hW (((hM.stronglyAdapted n).sub haM).sub (hf n)) hW2
    have i1 := (h2 n).integrable_sq
    have i2 (n : ℕ) := (hf2 n).integrable_sq
    have i3 := (ha2.integrable one_le_two).abs.const_mul (2 * c)
    have i4 : Integrable (fun ω ↦ 2 * (W ω * (f (n + 1) - f n - a) ω)) P :=
      (hW2.integrable_mul hda).const_mul 2
    have j1 : Integrable (fun ω ↦ M n ω ^ 2 + f (n + 1) ω ^ 2) P := i1.add (i2 (n + 1))
    have j2 : Integrable (fun ω ↦ M n ω ^ 2 + f (n + 1) ω ^ 2 - f n ω ^ 2) P := j1.sub (i2 n)
    have j3 : Integrable (fun ω ↦ M n ω ^ 2 + f (n + 1) ω ^ 2 - f n ω ^ 2 + 2 * c * |a ω|) P :=
      j2.add i3
    calc ∫ ω, M (n + 1) ω ^ 2 ∂P
        ≤ ∫ ω, (M n ω ^ 2 + f (n + 1) ω ^ 2 - f n ω ^ 2 + 2 * c * |a ω|
            + 2 * (W ω * (f (n + 1) - f n - a) ω)) ∂P := by
          refine integral_mono_ae (h2 (n + 1)).integrable_sq (j3.add i4) ?_
          filter_upwards [hc n] with ω hω
          have h4 : -(c * |a ω|) ≤ f n ω * a ω := by
            refine (neg_le_neg ?_).trans (neg_abs_le (f n ω * a ω))
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right hω (abs_nonneg _)
          rw [hMs, hWdef]
          simp only [Pi.sub_apply]
          nlinarith [sq_nonneg (a ω)]
      _ = ∫ ω, M n ω ^ 2 ∂P + ∫ ω, f (n + 1) ω ^ 2 ∂P - ∫ ω, f n ω ^ 2 ∂P
            + 2 * c * ∫ ω, |a ω| ∂P := by
          rw [integral_add j3 i4, integral_add j2 i3, integral_sub j1 (i2 n),
            integral_add i1 (i2 (n + 1)), integral_const_mul, integral_const_mul, h3]
          ring
      _ ≤ _ := by
          rw [Finset.sum_range_succ]
          linarith

/-! ### Transforms -/

/-- **A weak-type inequality for transforms of an adapted process.** Let `f` be adapted and
integrable and `v` predictable with `|v| ≤ 1`. The probability that the transform of `f` by `v`
reaches the level `r` before or at the time `N` is, times `r`, at most four times the mean of
`|f N - f 0|` plus six times the mean variation of `f` up to `N`. -/
theorem mul_measure_le_martingaleTransform_le_add_sum (hf : StronglyAdapted 𝓖 f)
    (hi : ∀ n, Integrable (f n) P) (hv : ∀ n, StronglyMeasurable[𝓖 n] (v (n + 1)))
    (hv1 : ∀ n ω, |v n ω| ≤ 1) (N : ℕ) {r : ℝ≥0∞} :
    r * P {ω | ∃ n ≤ N, r ≤ ‖martingaleTransform v f n ω‖ₑ}
      ≤ 4 * ∫⁻ ω, ‖f N ω - f 0 ω‖ₑ ∂P
        + 6 * ∑ k ∈ Finset.range N, ∫⁻ ω, ‖P[f (k + 1) - f k | 𝓖 k] ω‖ₑ ∂P := by
  set M := martingalePart f 𝓖 P with hM
  let a (k : ℕ) : Ω → ℝ := P[f (k + 1) - f k | 𝓖 k]
  have ham (k : ℕ) : Measurable (a k) := (stronglyMeasurable_condExp.mono (𝓖.le k)).measurable
  let U (ω : Ω) : ℝ≥0∞ := ∑ k ∈ Finset.range N, ‖a k ω‖ₑ
  have hUm : Measurable U := by fun_prop
  have hU : ∫⁻ ω, U ω ∂P = ∑ k ∈ Finset.range N, ∫⁻ ω, ‖a k ω‖ₑ ∂P :=
    lintegral_finsetSum _ fun k _ ↦ (ham k).eNorm
  have hMf (n : ℕ) (ω : Ω) : M n ω = f n ω - ∑ k ∈ Finset.range n, a k ω := by
    simp only [hM, martingalePart, predictablePart, Pi.sub_apply, Finset.sum_apply, a]
  have hMN : ∫⁻ ω, ‖M N ω - M 0 ω‖ₑ ∂P ≤ ∫⁻ ω, ‖f N ω - f 0 ω‖ₑ ∂P + ∫⁻ ω, U ω ∂P := by
    rw [← lintegral_add_right _ hUm]
    refine lintegral_mono fun ω ↦ ?_
    rw [hMf, hMf, Finset.sum_range_zero, sub_zero, sub_right_comm]
    exact eNorm_sub_le.trans (add_le_add_right (eNorm_sum_le _ _) _)
  -- the transform is the one of the martingale part, up to a sum of conditional means
  have hT {n : ℕ} (hn : n ≤ N) (ω : Ω) :
      ‖martingaleTransform v f n ω‖ₑ ≤ ‖martingaleTransform v M n ω‖ₑ + U ω := by
    have h1 : martingaleTransform v f n ω
        = martingaleTransform v M n ω + ∑ k ∈ Finset.range n, v (k + 1) ω * a k ω := by
      simp only [martingaleTransform_real, ← Finset.sum_add_distrib, hMf, Finset.sum_range_succ]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h1]
    refine (eNorm_add_le _ _).trans (add_le_add_right ?_ _)
    refine (eNorm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ ?_).trans
      (Finset.sum_le_sum_of_subset (Finset.range_mono hn)))
    rw [eNorm_mul]
    refine mul_le_of_le_one_left zero_le ?_
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_one.2 (hv1 _ ω)
  have h1 := mul_measure_le_martingaleTransform_le (martingale_martingalePart hf hi) hv hv1 N
    (r := r / 2)
  have h2 := mul_meas_ge_le_lintegral (μ := P) hUm (r / 2)
  have h3 : P {ω | ∃ n ≤ N, r ≤ ‖martingaleTransform v f n ω‖ₑ}
      ≤ P {ω | ∃ n ≤ N, r / 2 ≤ ‖martingaleTransform v M n ω‖ₑ} + P {ω | r / 2 ≤ U ω} := by
    refine (measure_mono ?_).trans (measure_union_le _ _)
    rintro ω ⟨n, hn, h⟩
    by_contra h4
    rw [mem_union, not_or] at h4
    have h5 := not_le.1 fun h ↦ h4.1 ⟨n, hn, h⟩
    refine ((h.trans (hT hn ω)).trans_lt (ENNReal.add_lt_add h5 (not_le.1 h4.2))).ne ?_
    exact (ENNReal.add_halves r).symm
  calc r * P {ω | ∃ n ≤ N, r ≤ ‖martingaleTransform v f n ω‖ₑ}
      ≤ (r / 2 + r / 2) * (P {ω | ∃ n ≤ N, r / 2 ≤ ‖martingaleTransform v M n ω‖ₑ}
          + P {ω | r / 2 ≤ U ω}) := by rw [ENNReal.add_halves]; gcongr
    _ = 2 * (r / 2 * P {ω | ∃ n ≤ N, r / 2 ≤ ‖martingaleTransform v M n ω‖ₑ})
          + 2 * (r / 2 * P {ω | r / 2 ≤ U ω}) := by ring
    _ ≤ 2 * (2 * (∫⁻ ω, ‖f N ω - f 0 ω‖ₑ ∂P + ∫⁻ ω, U ω ∂P)) + 2 * ∫⁻ ω, U ω ∂P :=
        add_le_add (mul_le_mul_right (h1.trans (mul_le_mul_right hMN 2)) 2) (mul_le_mul_right h2 2)
    _ = _ := by
        rw [hU]
        ring

end Doob

/-! ### Quasimartingales -/

/-- **The mean variations of a quasimartingale are bounded**: for each `T` the sums
`∑ E|E[X (t (k + 1)) - X (t k) | 𝓕 (t k)]|` along the partitions `t 0 ≤ … ≤ t N` from the first time
to `T` have a common bound. -/
theorem exists_forall_sum_integral_abs_condExp_le {ι : Type*} [LinearOrder ι] [OrderBot ι]
    {𝓕 : Filtration ι mΩ} {X : ι → Ω → ℝ} [IsFiniteMeasure P]
    (hX : IsRealQuasimartingale 𝓕 X P) (T : ι) :
    ∃ C, ∀ t : ℕ → ι, Monotone t → ∀ N, t 0 = ⊥ → t N = T →
      ∑ k ∈ Finset.range N, ∫ ω, |P[X (t (k + 1)) - X (t k) | 𝓕 (t k)] ω| ∂P ≤ C := by
  classical
  obtain ⟨C, hC⟩ := hX.boundedVariation T
  refine ⟨2 * C - (∫ ω, X T ω ∂P - ∫ ω, X ⊥ ω ∂P), fun t ht N h0 hN ↦ ?_⟩
  -- the intervals, each with the event that the conditional mean of the increment is positive
  let B (p : ι × ι) : Set Ω := {ω | 0 ≤ P[X p.2 - X p.1 | 𝓕 p.1] ω}
  have hB (p : ι × ι) : MeasurableSet[𝓕 p.1] (B p) :=
    stronglyMeasurable_const.measurableSet_le stronglyMeasurable_condExp
  let e (k : ℕ) : ι × ι := (t k, t (k + 1))
  let J : Finset ℕ := {k ∈ Finset.range N | t k < t (k + 1)}
  have hdj {j k : ℕ} (hjk : j ≠ k) : Disjoint (Ioc (t j) (t (j + 1))) (Ioc (t k) (t (k + 1))) :=
    ht.pairwise_disjoint_on_Ioc_succ hjk
  have he : Set.InjOn e J := fun j hj k _ hjk ↦ by
    by_contra h
    have h1 := hdj h
    rw [show t k = t j from (congrArg Prod.fst hjk).symm,
      show t (k + 1) = t (j + 1) from (congrArg Prod.snd hjk).symm, disjoint_self] at h1
    exact (nonempty_Ioc.2 (Finset.mem_filter.1 hj).2).ne_empty h1
  let S : ElementaryPredictableSet 𝓕 :=
    { setBot := ∅
      I := J.image e
      set := B
      le_of_mem_I := fun p hp ↦ by
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hp
        exact ht k.le_succ
      measurableSet_setBot := @MeasurableSet.empty _ (𝓕 ⊥)
      measurableSet_set := fun p _ ↦ hB p
      pairwiseDisjoint := fun p hp q hq hpq ↦ by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hp
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hq
        exact Set.disjoint_prod.2 (.inl (hdj fun h ↦ hpq (congrArg e h))) }
  have h1 := hC S
  rw [ElementaryPredictableSet.integral_integral_indicator_one hX.integrable,
    Finset.sum_image he] at h1
  have htT {k : ℕ} (hk : k ≤ N) : t k ≤ T := (ht hk).trans_eq hN
  let I (k : ℕ) : ℝ := ∫ ω in B (e k), (X (t (k + 1)) ω - X (t k) ω) ∂P
  have h2 : ∑ k ∈ Finset.range N, I k ≤ C := by
    refine le_trans (le_of_eq ?_) h1
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkN := Finset.mem_range.1 hk
    simp only [e, min_eq_left (htT hkN), min_eq_left (htT hkN.le)]
    split_ifs with h
    · rfl
    · have h3 : t (k + 1) = t k := le_antisymm (not_lt.1 h) (ht k.le_succ)
      simp only [I, h3, sub_self, integral_zero]
  have h3 (k : ℕ) : ∫ ω, |P[X (t (k + 1)) - X (t k) | 𝓕 (t k)] ω| ∂P
      = 2 * I k - (∫ ω, X (t (k + 1)) ω ∂P - ∫ ω, X (t k) ω ∂P) := by
    set a := P[X (t (k + 1)) - X (t k) | 𝓕 (t k)] with ha
    have hd : Integrable (X (t (k + 1)) - X (t k)) P := (hX.integrable _).sub (hX.integrable _)
    have hai : Integrable a P := integrable_condExp
    have hBm : MeasurableSet (B (e k)) := 𝓕.le _ _ (hB (e k))
    have h4 : I k = ∫ ω, (B (e k)).indicator a ω ∂P := by
      rw [integral_indicator hBm]
      exact (setIntegral_condExp (𝓕.le (t k)) hd (hB (e k))).symm
    rw [h4, ← integral_sub (hX.integrable _) (hX.integrable _),
      show ∫ ω, (X (t (k + 1)) ω - X (t k) ω) ∂P = ∫ ω, a ω ∂P from
        (integral_condExp (𝓕.le (t k)) (f := X (t (k + 1)) - X (t k))).symm,
      ← integral_const_mul, ← integral_sub ((hai.indicator hBm).const_mul 2) hai]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    by_cases h : ω ∈ B (e k)
    · rw [indicator_of_mem h, abs_of_nonneg h]
      ring
    · rw [indicator_of_notMem h, abs_of_neg (not_le.1 h)]
      ring
  simp only [h3, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, Finset.sum_range_sub fun k ↦ ∫ ω, X (t k) ω ∂P, h0, hN]
  linarith

end MathFinLib
