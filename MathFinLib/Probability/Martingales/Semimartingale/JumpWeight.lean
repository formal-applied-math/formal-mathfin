/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Martingales.Semimartingale.BichtelerDellacherie
public import MathFinLib.Probability.Martingales.Semimartingale.GirsanovMeyer
public import MathFinLib.Probability.Martingales.Semimartingale.ProgressiveDensity
public import MathFinLib.Probability.Martingales.Semimartingale.Special

/-!
# Weights for the big jumps of a semimartingale

The jumps of a semimartingale `X` need not have a mean. This module gives its big jumps a weight
`Y > 0`, which may depend on the jump, and turns the weight into a change of measure. The new
measure is a probability, is equivalent to the old one, and is near to it.

**The big jumps.** For each `ε > 0` there is a predictable scale `φ > 0` such that the jumps of
`∫ φ dX` are at most `1` except at the times of a counting process `n` whose compensator is at most
`ε`. The scale depends on the past only, so it cannot make every jump small. It makes the big ones
rare. Without them `∫ φ dX` is special: a local martingale with bounded jumps and a predictable
drift of finite variation.

**The change of measure.** Let `Y` be progressive and at most double the mean number of jumps of `n`
on each predictable set. Let `L` be `∫ (Y - 1) dn` minus its compensator `B`. The density process is
the stochastic exponential of `∫ (1 + ΔB)⁻¹ dL`. It is positive, and it is a martingale within `8 ε`
of `1` in mean, since the number of the jumps has the compensator `C ≤ ε`.

**Its use.** Suppose `X` becomes a local martingale if at each jump of `n` the jump `ΔX` is replaced
by `Y ΔX`. Then `X` itself is a local martingale under the new measure. No random measure and no
kernel for the law of the jumps is needed, in contrast to Girsanov's theorem for random measures.

## Main results

* `exists_bigJumps`: a predictable scale after which the big jumps are rare.
* `exists_decomposition_bigJumps`: the scaled process as local martingale, drift and big jumps.
* `exists_common_predictable_weight`: a predictable weight which makes the integrals against
  finitely many predictable increasing processes at most `1`.
* `lintegral_leftProcess_le`: the bound `E ∫ Z₋ dC ≤ ε P(Ω)` for a local martingale `Z ≥ 0` from `1`
  and a predictable `C ≤ ε`.
* `exists_martingale_jumpWeight`: the change of measure.

## References

* [J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*][JacodShiryaev2003],
  Chapter III (Girsanov's theorem for random measures, which this module avoids)
* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], Chapter III
* [F. Delbaen and W. Schachermayer, *The fundamental theorem of asset pricing for unbounded
  stochastic processes*][DelbaenSchachermayer1998], Section 4 (the big jumps one after the other)

## Tags

change of measure, big jumps, density process, stochastic exponential, compensator, special
semimartingale, MSC 60G44, MSC 60H05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {A B C D n X X' : ℝ≥0 → Ω → ℝ} {Y : ℝ≥0 × Ω → ℝ} {T : ℝ≥0} {ε : ℝ}

/-! ### The big jumps -/

/-- **The big jumps are rare after a predictable scaling.** Let the measure be finite and let the
filtration be complete and right-continuous. Let finitely many integrators `X i` be constant after
`T`, and let `ε > 0`. Then there are a predictable `φ` with values in `(0, 1]` and a process `n`,
adapted, càdlàg and increasing from `0`, with a càdlàg increasing compensator `C ≤ ε`, such that
almost surely

* at each time either `Δn = 1`, or `Δn = 0` and all `|φ ΔX i| ≤ 1`;
* `n` is constant after `T`, and it increases at countably many times only. -/
theorem exists_bigJumps {ι : Type*} [Finite ι] {X : ι → ℝ≥0 → Ω → ℝ} [IsFiniteMeasure P]
    [𝓕.IsComplete P] [𝓕.IsRightContinuous] (hX : ∀ i, IsIntegrator 𝓕 P (X i))
    (hXT : ∀ i t ω, X i t ω = X i (min t T) ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ (φ : ℝ≥0 × Ω → ℝ) (n C : ℝ≥0 → Ω → ℝ) (hn : IsCadlagIncreasing 𝓕 n),
      StronglyMeasurable[𝓕.predictable] φ ∧ (∀ z, 0 < φ z ∧ φ z ≤ 1) ∧
      IsCadlagIncreasing 𝓕 C ∧ IsCompensator 𝓕 P n C ∧ (∀ t ω, C t ω ≤ ε) ∧
      (∀ᵐ ω ∂P, ∀ t, n t ω - leftProcess n (t, ω) = 1 ∨ (n t ω - leftProcess n (t, ω) = 0 ∧
        ∀ i, |φ (t, ω) * (X i t ω - leftProcess (X i) (t, ω))| ≤ 1)) ∧
      (∀ᵐ ω ∂P, ∀ t, T ≤ t → n t ω = n T ω) ∧
      ∀ᵐ ω ∂P, ∃ C : Set ℝ≥0, C.Countable ∧ ∀ t, ∀ᵐ s ∂hn.pathMeasure t ω, s ∈ C := by
  cases nonempty_fintype ι
  -- an increasing process with the jumps `|ΔX|²`
  have hI i := (hX i).isIntegralOperator_stochInt
  obtain ⟨A, hAa, hAp, hAe⟩ := exists_stronglyAdapted_forall_of_ae (P := P)
    (A := fun t ω ↦ ∑ i, covariation (stochInt 𝓕 P (X i)) (stochInt 𝓕 P (X i)) (X i) (X i) t ω)
    (fun t ↦ Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ stronglyAdapted_covariation (hI i) (hI i)
      (hX i).adapted (hX i).cadlag (hX i).adapted (hX i).cadlag t)
    (p := fun x ↦ IsCadlag x ∧ Monotone x ∧ x 0 = 0) (c := fun _ ↦ 0)
    ⟨.const, monotone_const, rfl⟩ (by
      filter_upwards [ae_all_iff.2 fun i ↦ ae_monotone_covariation_self (hI i) (hX i).adapted
        (hX i).cadlag, ae_all_iff.2 fun i ↦ ae_covariation_zero (hI i) (hI i) (hX i).adapted
        (hX i).cadlag (hX i).adapted (hX i).cadlag] with ω h1 h2
      exact ⟨isCadlag_finsetSum _ fun i _ ↦ isCadlag_covariation (hI i) (hI i) (hX i).adapted
        (hX i).cadlag (hX i).adapted (hX i).cadlag ω, fun s t hst ↦ Finset.sum_le_sum fun i _ ↦
          h1 i hst, Finset.sum_eq_zero fun i _ ↦ h2 i⟩)
  have hA : IsCadlagIncreasing 𝓕 A :=
    ⟨hAa, fun ω ↦ (hAp ω).1.isRightContinuous, fun ω ↦ (hAp ω).2.2, fun ω ↦ (hAp ω).2.1⟩
  have hAj : ∀ᵐ ω ∂P, ∀ t, A t ω - leftProcess A (t, ω)
      = ∑ i, (X i t ω - leftProcess (X i) (t, ω)) ^ 2 := by
    filter_upwards [hAe, ae_all_iff.2 fun i ↦ jump_covariation_ae_eq (hI i) (hI i) (hX i).adapted
      (hX i).cadlag (hX i).adapted (hX i).cadlag] with ω h1 h2 t
    rw [← h1 t, ← leftProcess_congr (X := fun t ω ↦ ∑ i, covariation (stochInt 𝓕 P (X i))
      (stochInt 𝓕 P (X i)) (X i) (X i) t ω) h1 t, leftProcess_finsetSum _ fun i _ ↦
        isCadlag_covariation (hI i) (hI i) (hX i).adapted (hX i).cadlag (hX i).adapted
          (hX i).cadlag ω, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (h2 i t).trans (sq _).symm
  set δ : ℝ≥0 × Ω → ℝ := {z | z.1 ≤ T}.indicator fun z ↦ A z.1 z.2 - leftProcess A z
  have hδ : Measurable[progressiveSigmaAlgebra 𝓕] δ :=
    (measurable_progressiveSigmaAlgebra_jump hA.adapted hA.cadlag).indicator
      (measurable_fst_progressiveSigmaAlgebra measurableSet_Iic)
  have hδ' : Measurable δ := hδ.mono (progressiveSigmaAlgebra_le 𝓕) le_rfl
  have hδT (t : ℝ≥0) (ω : Ω) (h : T < t) : δ (t, ω) = 0 :=
    indicator_of_notMem (fun h' : t ≤ T ↦ h.not_ge h') _
  -- the number of the jumps with `δ > 1`
  set ψ₁ : ℝ≥0 × Ω → ℝ := {z | 1 < δ z}.indicator δ⁻¹
  have hψ₁ : Measurable[progressiveSigmaAlgebra 𝓕] ψ₁ :=
    hδ.inv.indicator (hδ measurableSet_Ioi)
  have h₁ (z : ℝ≥0 × Ω) : 0 ≤ ψ₁ z ∧ ψ₁ z ≤ 1 := by
    by_cases h : 1 < δ z
    · rw [show ψ₁ z = (δ z)⁻¹ from indicator_of_mem (s := {z | 1 < δ z}) h _]
      exact ⟨inv_nonneg.2 (zero_le_one.trans h.le), inv_le_one_of_one_le₀ h.le⟩
    · rw [show ψ₁ z = 0 from indicator_of_notMem (s := {z | 1 < δ z}) h _]
      exact ⟨le_rfl, zero_le_one⟩
  obtain ⟨n₁, hn₁, hd₁⟩ := hA.exists_density (P := P) hψ₁ (.of_forall fun ω t ↦
    ((lintegral_mono fun s ↦ ENNReal.ofReal_le_one.2 (h₁ (s, ω)).2).trans_lt (by
      rw [lintegral_one, hA.pathMeasure_univ]
      exact ENNReal.ofReal_lt_top)).ne)
  have hj₁ : ∀ᵐ ω ∂P, ∀ t, n₁ t ω - leftProcess n₁ (t, ω) = if 1 < δ (t, ω) then 1 else 0 := by
    filter_upwards [hA.ae_jump_eq_of_density hn₁ hd₁ fun z ↦ (h₁ z).1] with ω h t
    rw [h t]
    split_ifs with h2
    · have h3 : t ≤ T := by
        by_contra h3
        rw [hδT t ω (not_le.1 h3)] at h2
        exact absurd h2 (by norm_num)
      have h4 : δ (t, ω) = A t ω - leftProcess A (t, ω) :=
        indicator_of_mem (s := {z : ℝ≥0 × Ω | z.1 ≤ T}) h3 _
      rw [show ψ₁ (t, ω) = (δ (t, ω))⁻¹ from indicator_of_mem (s := {z | 1 < δ z}) h2 _, ← h4]
      exact inv_mul_cancel₀ (zero_lt_one.trans h2).ne'
    · rw [show ψ₁ (t, ω) = 0 from indicator_of_notMem (s := {z | 1 < δ z}) h2 _, zero_mul]
  obtain ⟨C₁, hC₁, hc₁⟩ := hn₁.exists_isCompensator ((isLocallyDominated_iff_jump hn₁.adapted
    hn₁.cadlag).2 (IsLocallyDominated.mono_ae (X := fun _ _ ↦ 1)
      (isLocallyDominated_iff.2 ⟨_, isLocalizingSequence_const_top 𝓕 P, fun _ _ ↦
        ⟨fun _ ↦ |1|, integrable_const _, fun _ _ _ _ _ ↦ le_rfl⟩⟩)
      (hj₁.mono fun ω h t ↦ by
        have := h t
        rw [leftProcess] at this
        rw [this]
        split_ifs <;> simp)))
  -- a weight with small integral, and the level
  obtain ⟨w, hw, hw1, hwi⟩ := exists_antitone_lintegral_le_one 𝓕
  set h : ℝ≥0 × Ω → ℝ := fun z ↦ ε * w (C₁ z.1 z.2)
  have hh : StronglyMeasurable[𝓕.predictable] h := by
    let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
    exact ((hw.measurable.comp hc₁.predictable.measurable).const_mul ε).stronglyMeasurable
  have hh0 (z : ℝ≥0 × Ω) : 0 < h z := mul_pos hε (hw1 _).1
  have hhε (z : ℝ≥0 × Ω) : |h z| ≤ ε := by
    rw [abs_of_pos (hh0 z)]
    exact mul_le_of_le_one_right hε.le (hw1 _).2
  have hhb (ω : Ω) : IsPathBounded h ω := fun _ ↦ ⟨ε, fun _ _ ↦ hhε _⟩
  have hhe (t : ℝ≥0) (ω : Ω) :
      ∫⁻ s, ENNReal.ofReal (h (s, ω)) ∂hC₁.pathMeasure t ω ≤ ENNReal.ofReal ε := by
    simp only [h, ENNReal.ofReal_mul hε.le]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (mul_le_mul_right (hwi hC₁ t ω) _).trans_eq (mul_one _)
  have hΛ := hC₁.isCadlagIncreasing_pathIntegral hh (fun z ↦ (hh0 z).le) hhb
  have hΛε (t : ℝ≥0) (ω : Ω) : hC₁.pathIntegral h t ω ≤ ε := by
    have h1 := hhe t ω
    rw [← ofReal_integral_eq_lintegral_ofReal (hC₁.integrable_pathMeasure hh (hhb ω) t)
      (.of_forall fun s ↦ (hh0 (s, ω)).le)] at h1
    exact (ENNReal.ofReal_le_ofReal_iff hε.le).1 h1
  have hhm : Measurable[𝓕.predictable] fun z ↦ ENNReal.ofReal (h z) :=
    ENNReal.measurable_ofReal.comp hh.measurable
  obtain ⟨R, hR, hR1, hRK⟩ := exists_measurable_level 𝓕.predictable_le_prod
    (μ := hn₁.doleansProd T P) hδ' hh.measurable hh0 (by
      rw [hn₁.lintegral_doleansProd (hhm.mono 𝓕.predictable_le_prod le_rfl),
        hc₁.lintegral_pathMeasure_eq hn₁ hC₁ hhm]
      refine ((lintegral_mono fun ω ↦ hhe T ω).trans_lt ?_).ne
      rw [lintegral_const]
      finiteness)
  have hR' : Measurable[𝓕.predictable] fun z ↦ (R z : ℝ) := measurable_from_top.comp hR
  -- the big jumps
  set ψ₂ : ℝ≥0 × Ω → ℝ := {z | (R z : ℝ) < δ z}.indicator 1
  have hψ₂s : MeasurableSet[progressiveSigmaAlgebra 𝓕] {z | (R z : ℝ) < δ z} := by
    let : MeasurableSpace (ℝ≥0 × Ω) := progressiveSigmaAlgebra 𝓕
    exact measurableSet_lt (hR'.mono (predictable_le_progressiveSigmaAlgebra 𝓕) le_rfl) hδ
  have hψ₂ : Measurable[progressiveSigmaAlgebra 𝓕] ψ₂ := by
    let : MeasurableSpace (ℝ≥0 × Ω) := progressiveSigmaAlgebra 𝓕
    exact measurable_one.indicator hψ₂s
  have h₂ (z : ℝ≥0 × Ω) : 0 ≤ ψ₂ z ∧ ψ₂ z ≤ 1 :=
    ⟨indicator_nonneg (fun _ _ ↦ zero_le_one) z, indicator_le_self' (fun _ _ ↦ zero_le_one) z⟩
  obtain ⟨n, hn, hd₂⟩ := hn₁.exists_density (P := P) hψ₂ (.of_forall fun ω t ↦
    ((lintegral_mono fun s ↦ ENNReal.ofReal_le_one.2 (h₂ (s, ω)).2).trans_lt (by
      rw [lintegral_one, hn₁.pathMeasure_univ]
      exact ENNReal.ofReal_lt_top)).ne)
  have hnT : ∀ᵐ ω ∂P, ∀ t, T ≤ t → n t ω = n T ω :=
    hn₁.ae_const_of_density hn hd₂ fun t ω ht ↦ indicator_of_notMem (fun h' ↦ by
      have h3 : (R (t, ω) : ℝ) < δ (t, ω) := h'
      rw [hδT t ω ht] at h3
      exact h3.not_ge (Nat.cast_nonneg _)) _
  obtain ⟨K, hK, hK1, -, hnC⟩ := hn.exists_isCompensator_density hΛ
    (hC₁.isStronglyPredictable_pathIntegral (P := P) hc₁.predictable hh hhε)
    (hΛ.integrable_of_le (.of_forall (hΛε T))) hnT (by
      refine @Measure.le_iff _ 𝓕.predictable _ _ |>.2 fun S hS ↦ ?_
      have hS1 : Measurable[𝓕.predictable] (S.indicator (1 : ℝ≥0 × Ω → ℝ≥0∞)) := by
        let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
        exact measurable_one.indicator hS
      have hS' := 𝓕.predictable_le_prod S hS
      rw [hC₁.doleans_pathIntegral hΛ hh (fun z ↦ (hh0 z).le) hhb,
        @withDensity_apply _ 𝓕.predictable _ _ _ hS, ← hn.trim_doleansProd,
        trim_measurableSet_eq _ hS, ← lintegral_indicator_one hS',
        hn₁.lintegral_doleansProd_of_density hn hd₂ (hψ₂.mono (progressiveSigmaAlgebra_le 𝓕) le_rfl)
          (measurable_one.indicator hS'), ← @lintegral_indicator _ 𝓕.predictable _ _ hS,
        hC₁.lintegral_doleans T (hhm.indicator hS),
        ← hc₁.lintegral_pathMeasure_eq hn₁ hC₁ (hhm.indicator hS),
        ← hn₁.lintegral_doleansProd ((hhm.indicator hS).mono 𝓕.predictable_le_prod le_rfl)]
      refine (le_of_eq ?_).trans ((hRK _ hS1).trans_eq (lintegral_congr fun z ↦ ?_))
      · rw [← lintegral_indicator (progressiveSigmaAlgebra_le 𝓕 _ hψ₂s)]
        refine lintegral_congr fun z ↦ ?_
        by_cases hz : (R z : ℝ) < δ z
        · rw [show ψ₂ z = 1 from indicator_of_mem (s := {z | (R z : ℝ) < δ z}) hz _,
            indicator_of_mem (s := {z | (R z : ℝ) < δ z}) hz, ENNReal.ofReal_one, one_mul]
        · rw [show ψ₂ z = 0 from indicator_of_notMem (s := {z | (R z : ℝ) < δ z}) hz _,
            indicator_of_notMem (s := {z | (R z : ℝ) < δ z}) hz, ENNReal.ofReal_zero, zero_mul]
      · by_cases hz : z ∈ S <;> simp [hz])
  have hK2 (z : ℝ≥0 × Ω) : |K z| ≤ 1 := by
    rw [abs_of_nonneg (hK1 z).1]
    exact (hK1 z).2
  refine ⟨fun z ↦ (R z : ℝ)⁻¹, n, hΛ.pathIntegral K, hn, ?_, fun z ↦ ?_,
    hΛ.isCadlagIncreasing_pathIntegral hK (fun z ↦ (hK1 z).1) fun ω _ ↦ ⟨1, fun _ _ ↦ hK2 _⟩, hnC,
    fun t ω ↦ (le_abs_self _).trans ((hΛ.abs_pathIntegral_le (fun s ↦ hK2 (s, ω)) t).trans
      ((one_mul _).trans_le (hΛε t ω))), ?_, hnT, ?_⟩
  · let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
    exact hR'.inv.stronglyMeasurable
  · have h1 : (1 : ℝ) ≤ R z := mod_cast hR1 z
    exact ⟨inv_pos.2 (zero_lt_one.trans_le h1), inv_le_one_of_one_le₀ h1⟩
  · filter_upwards [hj₁, hAj, hn₁.ae_jump_eq_of_density hn hd₂ fun z ↦ (h₂ z).1] with ω h1 h2 h3 t
    have hR2 : (1 : ℝ) ≤ R (t, ω) := mod_cast hR1 (t, ω)
    rw [h3 t, h1 t]
    by_cases h4 : (R (t, ω) : ℝ) < δ (t, ω)
    · left
      rw [show ψ₂ (t, ω) = 1 from indicator_of_mem (s := {z | (R z : ℝ) < δ z}) h4 _,
        ite_eq_left (hR2.trans_lt h4), one_mul]
    · right
      refine ⟨by rw [show ψ₂ (t, ω) = 0 from
        indicator_of_notMem (s := {z | (R z : ℝ) < δ z}) h4 _, zero_mul], fun i ↦ ?_⟩
      rcases lt_or_ge T t with h5 | h5
      · rw [leftProcess_eq_of_forall_ge (fun s hs ↦ by rw [hXT i s, min_eq_right hs]) h5,
          hXT i t, min_eq_right h5.le, sub_self, mul_zero, abs_zero]
        exact zero_le_one
      have h6 : δ (t, ω) = ∑ i, (X i t ω - leftProcess (X i) (t, ω)) ^ 2 :=
        (indicator_of_mem (s := {z : ℝ≥0 × Ω | z.1 ≤ T}) h5 _).trans (h2 t)
      have h7 : (X i t ω - leftProcess (X i) (t, ω)) ^ 2 ≤ (R (t, ω) : ℝ) ^ 2 :=
        (Finset.single_le_sum (f := fun i ↦ (X i t ω - leftProcess (X i) (t, ω)) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans ((h6.symm.trans_le
            (not_lt.1 h4)).trans (by nlinarith))
      rw [abs_mul, abs_of_pos (inv_pos.2 (zero_lt_one.trans_le hR2)),
        inv_mul_le_iff₀ (zero_lt_one.trans_le hR2), mul_one]
      exact abs_le_of_sq_le_sq h7 (zero_le_one.trans hR2)
  · filter_upwards [hd₁, hd₂] with ω h1 h2
    refine ⟨leftJumpSet (A · ω), countable_leftJumpSet_of_isCadlag (hA.cadlag ω), fun t ↦ ?_⟩
    rw [h2 t]
    refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    rw [h1 t]
    refine (ae_withDensity_iff (f := fun s ↦ ENNReal.ofReal (ψ₁ (s, ω)))
      ((hψ₁.mono (progressiveSigmaAlgebra_le 𝓕) le_rfl).comp
        measurable_prodMk_right).ennreal_ofReal).2 (.of_forall fun s hs h' ↦ hs ?_)
    have h3 : δ (s, ω) = 0 := by
      by_cases h4 : s ≤ T
      · rw [show δ (s, ω) = A s ω - leftProcess A (s, ω) from
          indicator_of_mem (s := {z : ℝ≥0 × Ω | z.1 ≤ T}) h4 _]
        exact sub_eq_zero.2 h'.symm
      · exact hδT s ω (not_le.1 h4)
    rw [show ψ₁ (s, ω) = 0 from indicator_of_notMem (s := {z | 1 < δ z}) (by
      rw [mem_ofPred_eq, h3]
      norm_num) _, ENNReal.ofReal_zero]

/-! ### The drift between the big jumps -/

/-- **A scaled integrator without its big jumps is special.** Let the measure be finite and let the
filtration be complete and right-continuous. Let `φ` be predictable with values in `(0, 1]`, and let
`n` be adapted, càdlàg and increasing from `0`, such that almost surely at each time either
`Δn = 1`, or `Δn = 0` and `|φ ΔX| ≤ 1`. Then for bounded predictable `K` the integral `∫ K φ dX` is
the sum of the integrals of `K` against a local martingale `M` with jumps of at most `2` and against
a predictable process `B` of finite variation, and of the weighted big jumps `∫ K φ ΔX dn`. -/
theorem exists_decomposition_bigJumps [IsFiniteMeasure P] [𝓕.IsComplete P] [𝓕.IsRightContinuous]
    {X n : ℝ≥0 → Ω → ℝ} (hX : IsIntegrator 𝓕 P X) (hn : IsCadlagIncreasing 𝓕 n) {φ : ℝ≥0 × Ω → ℝ}
    (hφ : StronglyMeasurable[𝓕.predictable] φ) (hφ1 : ∀ z, 0 < φ z ∧ φ z ≤ 1)
    (hj : ∀ᵐ ω ∂P, ∀ t, n t ω - leftProcess n (t, ω) = 1 ∨ (n t ω - leftProcess n (t, ω) = 0 ∧
      |φ (t, ω) * (X t ω - leftProcess X (t, ω))| ≤ 1)) :
    ∃ (M B : ℝ≥0 → Ω → ℝ) (hB : IsCadlagFiniteVariation 𝓕 B), IsStronglyPredictable 𝓕 B ∧
      IsLocalMartingale M 𝓕 P ∧ StronglyAdapted 𝓕 M ∧ (∀ ω, IsCadlag (M · ω)) ∧
      (∀ᵐ ω ∂P, ∀ t, |M t ω - leftProcess M (t, ω)| ≤ 2) ∧
      (∀ᵐ ω ∂P, ∀ t, Integrable (fun s ↦ φ (s, ω) * (X s ω - leftProcess X (s, ω)))
        (hn.pathMeasure t ω)) ∧
      ∀ K : ℝ≥0 × Ω → ℝ, StronglyMeasurable[𝓕.predictable] K → (∃ c, ∀ z, |K z| ≤ c) →
        ∀ᵐ ω ∂P, ∀ t, stochInt 𝓕 P X (K * φ) t ω = stochInt 𝓕 P M K t ω + (hB.integral K t ω
          + ∫ s, K (s, ω) * (φ (s, ω) * (X s ω - leftProcess X (s, ω))) ∂hn.pathMeasure t ω) := by
  have hφb : IsLocallyBounded 𝓕 P φ := isLocallyBounded_of_bounded (c := 1) fun z ↦ by
    rw [abs_of_pos (hφ1 z).1]
    exact (hφ1 z).2
  have hI := hX.isIntegralOperator_stochInt
  set U := stochInt 𝓕 P X φ
  have hU := hI.assoc hφ hφb
  have hUi : IsIntegrator 𝓕 P U := hI.isIntegrator hX hφ hφb
  set u : ℝ≥0 × Ω → ℝ := fun z ↦ φ z * (X z.1 z.2 - leftProcess X z)
  have hu : Measurable[progressiveSigmaAlgebra 𝓕] u := by
    let : MeasurableSpace (ℝ≥0 × Ω) := progressiveSigmaAlgebra 𝓕
    exact (hφ.measurable.mono (predictable_le_progressiveSigmaAlgebra 𝓕) le_rfl).mul
      (measurable_progressiveSigmaAlgebra_jump hX.adapted hX.cadlag)
  have hui (t : ℝ≥0) (ω : Ω) : Integrable (fun s ↦ u (s, ω)) (hn.pathMeasure t ω) := by
    obtain ⟨c, hc⟩ := isPathBounded_of_isCadlag (hX.cadlag ω) t
    obtain ⟨c', hc'⟩ := isPathBounded_leftProcess (hX.cadlag ω) t
    refine .of_bound (((hu.mono (progressiveSigmaAlgebra_le 𝓕) le_rfl).comp
      measurable_prodMk_right).aestronglyMeasurable) (c + c')
      ((hn.ae_mem_Ioc_pathMeasure t ω).mono fun s hs ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hφ1 _).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hφ1 _).2).trans
      ((abs_sub _ _).trans (add_le_add (hc s hs) (hc' s hs)))
  obtain ⟨D, hD, hDj, -, hDi⟩ := hn.exists_isCadlagFiniteVariation_density (P := P) hu
    (.of_forall fun ω t ↦ hui t ω)
  -- without the big jumps the process is special
  have hV : IsIntegrator 𝓕 P (U + (-1 : ℝ) • D) :=
    hUi.add (hD.isIntegrator.const_smul (-1))
  have hVj : ∀ᵐ ω ∂P, ∀ t, |(U + (-1 : ℝ) • D) t ω - leftLim ((U + (-1 : ℝ) • D) · ω) t| ≤ 1 := by
    filter_upwards [hI.jump_ae_eq hφ hφb, hDj, hj] with ω h1 h2 h3 t
    have h4 := leftLim_add_mul (hUi.cadlag ω) (hD.cadlag ω) (-1) t
    have h5 : U t ω - leftLim (U · ω) t = u (t, ω) := h1 t
    have h6 : D t ω - leftLim (D · ω) t = u (t, ω) * (n t ω - leftProcess n (t, ω)) := h2 t
    have h7 : (U + (-1 : ℝ) • D) t ω - leftLim ((U + (-1 : ℝ) • D) · ω) t
        = u (t, ω) * (1 - (n t ω - leftProcess n (t, ω))) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h4 ⊢
      rw [h4]
      linear_combination h5 - h6
    rw [h7]
    rcases h3 t with h | ⟨h, h'⟩
    · rw [h, sub_self, mul_zero, abs_zero]
      exact zero_le_one
    · rw [h, sub_zero, mul_one]
      exact h'
  obtain ⟨-, M, B, h⟩ := (isIntegrator_iff_isSemimartingale.1
    hV).isSpecialSemimartingale_of_abs_jump_le hVj
  have hM := isIntegrator_of_isLocalMartingale h.isLocalMartingale h.adapted h.cadlag
  refine ⟨M, B, h.finiteVariation, h.predictable, h.isLocalMartingale, h.adapted, h.cadlag, ?_,
    .of_forall fun ω t ↦ hui t ω, fun K hK ⟨c, hc⟩ ↦ ?_⟩
  · filter_upwards [hVj, h.ae_abs_jump_le hVj] with ω h1 h2 t
    have h3 := h.sub_leftProcess t ω
    have h4 : |M t ω - leftProcess M (t, ω) + (B t ω - leftProcess B (t, ω))| ≤ 1 := h3 ▸ h1 t
    have h5 : |B t ω - leftProcess B (t, ω)| ≤ 1 := h2 t
    rw [abs_le] at h4 h5 ⊢
    constructor <;> linarith
  · have hKb : IsLocallyBounded 𝓕 P K := isLocallyBounded_of_bounded hc
    have hKp (ω : Ω) : IsPathBounded K ω := fun _ ↦ ⟨c, fun _ _ ↦ hc _⟩
    filter_upwards [hU.ae_eq_add_integral hM.isIntegralOperator_stochInt (h.finiteVariation.add hD)
      (fun t ω ↦ by
        have h1 := h.eq_add t ω
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hD.zero] at h1 ⊢
        linarith) hK hKb, hDi] with ω h1 h2 t
    rw [h1 t, ← h2 K hK (hKp ω) t]
    congr 1
    rw [(h.finiteVariation.add hD).integral_eq_sub (h.finiteVariation.variation.add hD.variation)
      (h.finiteVariation.variationSub.add hD.variationSub) (fun t ↦ by
        simp only [Pi.add_apply, Pi.sub_apply]
        ring) hK (hKp ω)]
    simp only [IsCadlagFiniteVariation.integral, IsCadlagIncreasing.pathIntegral]
    rw [h.finiteVariation.variation.pathMeasure_add hD.variation,
      h.finiteVariation.variationSub.pathMeasure_add hD.variationSub, integral_add_measure,
      integral_add_measure]
    · ring
    all_goals exact IsCadlagIncreasing.integrable_pathMeasure _ hK (hKp ω) t

/-- **A common weight.** For finitely many predictable càdlàg processes which increase from `0`
there is a predictable weight `g` with values in `(0, 1]` whose integrals against all of them are at
most `1`, along each path and up to each time. -/
theorem exists_common_predictable_weight {ι : Type*} [Finite ι] {A : ι → ℝ≥0 → Ω → ℝ}
    (hA : ∀ i, IsCadlagIncreasing 𝓕 (A i)) (hp : ∀ i, IsStronglyPredictable 𝓕 (A i)) :
    ∃ g : ℝ≥0 × Ω → ℝ, StronglyMeasurable[𝓕.predictable] g ∧ (∀ z, 0 < g z ∧ g z ≤ 1) ∧
      ∀ i t ω, ∫⁻ s, ENNReal.ofReal (g (s, ω)) ∂(hA i).pathMeasure t ω ≤ 1 := by
  classical
  cases nonempty_fintype ι
  obtain ⟨w, hw, hw1, hwi⟩ := exists_antitone_lintegral_le_one 𝓕
  refine ⟨fun z ↦ ∏ i, w (A i z.1 z.2), ?_, fun z ↦ ⟨Finset.prod_pos fun i _ ↦ (hw1 _).1,
    Finset.prod_le_one₀ (fun i _ ↦ (hw1 _).1.le) fun i _ ↦ (hw1 _).2⟩, fun i t ω ↦
      (lintegral_mono fun s ↦ ENNReal.ofReal_le_ofReal ?_).trans (hwi (hA i) t ω)⟩
  · let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
    exact (Finset.measurable_fun_prod _ fun i _ ↦
      hw.measurable.comp (hp i).measurable).stronglyMeasurable
  · beta_reduce
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact mul_le_of_le_one_right (hw1 _).1.le
      (Finset.prod_le_one₀ (fun i _ ↦ (hw1 _).1.le) fun i _ ↦ (hw1 _).2)

/-! ### The change of measure -/

/-- An increasing process with integrable values is locally dominated. -/
private lemma isLocallyDominated_of_integrable (hA : IsCadlagIncreasing 𝓕 A)
    (hi : ∀ t, Integrable (A t) P) : IsLocallyDominated 𝓕 P A :=
  isLocallyDominated_iff.2 ⟨fun _ _ ↦ ⊤, isLocalizingSequence_const_top 𝓕 P, fun _ T ↦
    ⟨A T, hi T, fun ω _ t ht _ ↦ by
      rw [abs_of_nonneg (hA.nonneg t ω)]
      exact hA.mono ω ht⟩⟩

/-- **The mean of `∫ Z₋ dC` for a local martingale.** Let the measure be finite and the filtration
complete and right-continuous, let `Z ≥ 0` be a càdlàg local martingale from `1`, and let `C ≤ ε` be
predictable, càdlàg and increasing from `0`. Then `E ∫_{(0,t]} Z₋ dC ≤ ε P(Ω)`. -/
theorem lintegral_leftProcess_le [IsFiniteMeasure P] [𝓕.IsComplete P] [𝓕.IsRightContinuous]
    {Z : ℝ≥0 → Ω → ℝ} (hZ : IsLocalMartingale Z 𝓕 P) (hZa : StronglyAdapted 𝓕 Z)
    (hZc : ∀ ω, IsCadlag (Z · ω)) (hZ0 : ∀ t ω, 0 ≤ Z t ω) (h1 : ∀ᵐ ω ∂P, Z 0 ω = 1)
    (hC : IsCadlagIncreasing 𝓕 C) (hCp : IsStronglyPredictable 𝓕 C)
    (hCε : ∀ᵐ ω ∂P, ∀ t, C t ω ≤ ε) (t : ℝ≥0) :
    ∫⁻ ω, ∫⁻ s, ENNReal.ofReal (leftProcess Z (s, ω)) ∂hC.pathMeasure t ω ∂P
      ≤ ENNReal.ofReal ε * P univ := by
  obtain ⟨J, hJ⟩ := (isSemimartingale_of_isLocalMartingale hZ hZa
    hZc).isIntegrator.exists_isIntegralOperator
  have hCv := hC.isCadlagFiniteVariation
  have hK := hCv.isIntegralOperator (P := P)
  have hs := stronglyMeasurable_leftProcess hC.adapted hC.cadlag
  have hb := isLocallyBounded_leftProcess (P := P) hC.adapted hC.cadlag
  have hR := isLocalMartingale_sub (hZ.mul_of_measurable_bot (g := fun _ ↦ ε) measurable_const)
    (isLocalMartingale_add (isLocalMartingale_covariation hJ hK hZ hZa hZc hCv hCp)
      (hJ.isLocalMartingale hZ hs hb))
  set R : ℝ≥0 → Ω → ℝ := fun t ω ↦ ε * Z t ω
    - (covariation J hCv.stieltjesOperator Z C t ω + J (leftProcess C) t ω)
  have hRa : StronglyAdapted 𝓕 R := fun t ↦ ((hZa t).const_mul ε).sub
    ((stronglyAdapted_covariation hJ hK hZa hZc hC.adapted hC.cadlag t).add (hJ.adapted _ hs hb t))
  have hZl (z : ℝ≥0 × Ω) : 0 ≤ leftProcess Z z := leftProcess_nonneg (hZc z.2) fun t ↦ hZ0 t z.2
  have hZs := stronglyMeasurable_leftProcess hZa hZc
  set U := hC.pathIntegral (leftProcess Z)
  have hU0 (t : ℝ≥0) (ω : Ω) : 0 ≤ U t ω := integral_nonneg fun s ↦ hZl (s, ω)
  have hRU (t : ℝ≥0) (ω : Ω) : R t ω = (ε - C t ω) * Z t ω + U t ω := by
    simp only [R, covariation]
    rw [hC.zero, hCv.stieltjesOperator_of_isPathBounded (isPathBounded_leftProcess (hZc ω)),
      hC.integral_eq_pathIntegral]
    ring
  have hUR : ∀ᵐ ω ∂P, ∀ t, U t ω ≤ R t ω := by
    filter_upwards [hCε] with ω h t
    rw [hRU]
    exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.2 (h t)) (hZ0 t ω))
  have hR0 : R 0 =ᵐ[P] fun _ ↦ ε := by
    filter_upwards [h1] with ω h
    rw [hRU, h, hC.zero, show U 0 ω = 0 from hC.pathIntegral_zero _ ω]
    ring
  have hS := supermartingale_of_isLocalMartingale_of_integrable_le hR hRa
    ((integrable_congr hR0).2 (integrable_const ε)) fun _ ↦ ⟨fun _ ↦ 0, integrable_zero _ _ _,
      hUR.mono fun ω h t _ ↦ (hU0 t ω).trans (h t)⟩
  have h2 := hS.setIntegral_le (zero_le : (0 : ℝ≥0) ≤ t) MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ, integral_congr_ae hR0, integral_const, smul_eq_mul,
    mul_comm] at h2
  calc ∫⁻ ω, ∫⁻ s, ENNReal.ofReal (leftProcess Z (s, ω)) ∂hC.pathMeasure t ω ∂P
      = ∫⁻ ω, ENNReal.ofReal (U t ω) ∂P := lintegral_congr fun ω ↦
        (ofReal_integral_eq_lintegral_ofReal
          (hC.integrable_pathMeasure hZs (isPathBounded_leftProcess (hZc ω)) t)
          (.of_forall fun s ↦ hZl (s, ω))).symm
    _ ≤ ∫⁻ ω, ENNReal.ofReal (R t ω) ∂P :=
        lintegral_mono_ae (hUR.mono fun ω h ↦ ENNReal.ofReal_le_ofReal (h t))
    _ = ENNReal.ofReal (∫ ω, R t ω ∂P) := (ofReal_integral_eq_lintegral_ofReal (hS.integrable t)
        (hUR.mono fun ω h ↦ (hU0 t ω).trans (h t))).symm
    _ ≤ ENNReal.ofReal (ε * P.real univ) := ENNReal.ofReal_le_ofReal h2
    _ = ENNReal.ofReal ε * P univ := by
        rw [ENNReal.ofReal_mul' measureReal_nonneg, ofReal_measureReal]

/-- **A change of measure which weights the jumps.** Let `P` be a probability and let the filtration
be complete and right-continuous. Let `n` be adapted, càdlàg and increasing from `0`, with jumps of
at most `1` and with a càdlàg increasing compensator `C ≤ ε ≤ 1/4`. Let `Y > 0` be progressive with
`E ∫_{(0,t]} K Y dn ≤ 2 E ∫_{(0,t]} K dn` for every predictable `K ≥ 0` and all `t`.

Then there is a càdlàg martingale `Z > 0` with mean `1` and `E |Z t - 1| ≤ 8 ε` for all `t`, with
the following property. Let `X` be an integrator and `X'` an adapted càdlàg local martingale with
`X' t - X t = ∑_{0 < s ≤ t} (Y s - 1) Δn_s ΔX_s` for all `t`, almost surely: `X'` is `X` with the
jumps at the times of `n` weighted by `Y`. Then `X Z` is a local martingale. So `X` is a local
martingale under each law with the density `Z t`, up to the time `t`. -/
theorem exists_martingale_jumpWeight [IsProbabilityMeasure P] [𝓕.IsComplete P]
    [𝓕.IsRightContinuous] (hn : IsCadlagIncreasing 𝓕 n)
    (hj : ∀ᵐ ω ∂P, ∀ t, n t ω - leftProcess n (t, ω) ≤ 1) (hC : IsCadlagIncreasing 𝓕 C)
    (hnC : IsCompensator 𝓕 P n C) (hε : ε ≤ 1 / 4) (hCε : ∀ᵐ ω ∂P, ∀ t, C t ω ≤ ε)
    (hY : Measurable[progressiveSigmaAlgebra 𝓕] Y) (hY0 : ∀ z, 0 < Y z)
    (hYn : ∀ (t : ℝ≥0) (K : ℝ≥0 × Ω → ℝ≥0∞), Measurable[𝓕.predictable] K →
      ∫⁻ z, K z * ENNReal.ofReal (Y z) ∂hn.doleansProd t P ≤ 2 * ∫⁻ z, K z ∂hn.doleansProd t P) :
    ∃ Z : ℝ≥0 → Ω → ℝ, Martingale Z 𝓕 P ∧ (∀ ω, IsCadlag (Z · ω)) ∧ (∀ t ω, 0 < Z t ω) ∧
      (∀ t, ∫ ω, Z t ω ∂P = 1 ∧ ∫ ω, |Z t ω - 1| ∂P ≤ 8 * ε) ∧
      ∀ X X' : ℝ≥0 → Ω → ℝ, IsIntegrator 𝓕 P X → IsLocalMartingale X' 𝓕 P →
        StronglyAdapted 𝓕 X' → (∀ ω, IsCadlag (X' · ω)) →
        (∀ᵐ ω ∂P, ∀ t, HasSum (fun s : Ioc 0 t ↦ (Y (s, ω) - 1) *
          (n s ω - leftProcess n (s, ω)) * (X s ω - leftProcess X (s, ω))) (X' t ω - X t ω)) →
        IsLocalMartingale (X * Z) 𝓕 P := by
  -- the mass of the jumps
  have hCn (t : ℝ≥0) : ∫⁻ ω, ENNReal.ofReal (n t ω) ∂P ≤ ENNReal.ofReal ε := by
    rw [hnC.lintegral_eq hn t]
    refine (lintegral_mono_ae (hCε.mono fun ω h ↦ ENNReal.ofReal_le_ofReal (h t))).trans_eq ?_
    rw [lintegral_const, measure_univ, mul_one]
  have hn1 (t : ℝ≥0) : ∫⁻ _, 1 ∂hn.doleansProd t P ≤ ENNReal.ofReal ε := by
    rw [hn.lintegral_doleansProd measurable_const]
    simpa only [lintegral_one, hn.pathMeasure_univ] using hCn t
  have hY' : Measurable Y := hY.mono (progressiveSigmaAlgebra_le 𝓕) le_rfl
  have hYf (t : ℝ≥0) : ∫⁻ ω, ∫⁻ s, ENNReal.ofReal (Y (s, ω)) ∂hn.pathMeasure t ω ∂P
      ≤ 2 * ENNReal.ofReal ε := by
    rw [← hn.lintegral_doleansProd hY'.ennreal_ofReal]
    have h := hYn t (fun _ ↦ 1) (@measurable_const _ _ _ 𝓕.predictable 1)
    simp only [one_mul] at h
    exact h.trans (by gcongr; exact hn1 t)
  -- the weighted jumps and their compensator
  obtain ⟨D, hD, hDn⟩ := hn.exists_density (P := P) hY (by
    have h (k : ℕ) := ae_lt_top (hn.measurable_lintegral_pathMeasure k hY'.ennreal_ofReal)
      ((hYf k).trans_lt (by finiteness)).ne
    filter_upwards [ae_all_iff.2 h] with ω hω t
    obtain ⟨k, hk⟩ := exists_nat_ge t
    exact ((lintegral_mono' (hn.pathMeasure_mono hk ω) le_rfl).trans_lt (hω k)).ne)
  have hDi (t : ℝ≥0) : ∫⁻ ω, ENNReal.ofReal (D t ω) ∂P ≤ 2 * ENNReal.ofReal ε := by
    refine (lintegral_congr_ae (hDn.mono fun ω h ↦ ?_)).trans_le (hYf t)
    rw [← hD.pathMeasure_univ, h t, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  obtain ⟨C₂, hC₂, hDC⟩ := hD.exists_isCompensator (isLocallyDominated_of_integrable hD fun t ↦
    ⟨(hD.measurable t).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (.of_forall (hD.nonneg t))]
      exact (hDi t).trans_lt (by finiteness)⟩)
  have hK := hDC.sub hnC
  set V := D - n
  set B := C₂ - C
  have hVv : IsCadlagFiniteVariation 𝓕 V :=
    hD.isCadlagFiniteVariation.sub hn.isCadlagFiniteVariation
  set L := V - B
  have hLv : IsCadlagFiniteVariation 𝓕 L := hVv.sub hK.finiteVariation
  have hI := hLv.isIntegralOperator (P := P)
  set I := hLv.stieltjesOperator
  -- the jumps
  obtain ⟨hbm, hbb⟩ := stronglyMeasurable_jump_and_isLocallyBounded (P := P) hK.predictable
    hK.finiteVariation.cadlag
  set b : ℝ≥0 × Ω → ℝ := uncurry B - leftProcess B
  have hDj := hn.ae_jump_eq_of_density hD hDn fun z ↦ (hY0 z).le
  have hLj : ∀ᵐ ω ∂P, ∀ t, L t ω - leftProcess L (t, ω)
      = (Y (t, ω) - 1) * (n t ω - leftProcess n (t, ω)) - b (t, ω) := by
    filter_upwards [hDj] with ω h t
    have h1 : leftProcess L (t, ω) = leftProcess V (t, ω) - leftProcess B (t, ω) :=
      congrFun (leftProcess_sub hVv.cadlag hK.finiteVariation.cadlag) (t, ω)
    have h2 : leftProcess V (t, ω) = leftProcess D (t, ω) - leftProcess n (t, ω) :=
      congrFun (leftProcess_sub hD.cadlag hn.cadlag) (t, ω)
    have h3 := h t
    simp only [h1, h2, L, V, b, Pi.sub_apply, uncurry_apply_pair]
    linear_combination h3
  have hbε : ∀ᵐ ω ∂P, ∀ t, 3 / 4 ≤ 1 + b (t, ω) := by
    filter_upwards [hCε] with ω h t
    have h1 : leftProcess B (t, ω) = leftProcess C₂ (t, ω) - leftProcess C (t, ω) :=
      congrFun (leftProcess_sub hC₂.cadlag hC.cadlag) (t, ω)
    have h2 := hC₂.leftProcess_le t ω
    have h3 := leftProcess_nonneg (t := t) (hC.cadlag ω) fun t ↦ hC.nonneg t ω
    simp only [b, Pi.sub_apply, uncurry_apply_pair, h1, B]
    linarith [h t]
  -- the integrand `1 / (1 + ΔB)`
  set q : ℝ≥0 × Ω → ℝ := fun z ↦ (max (1 + b z) (3 / 4))⁻¹
  have hq0 (z : ℝ≥0 × Ω) : 0 < q z := inv_pos.2 (lt_max_of_lt_right (by norm_num))
  have hq1 (z : ℝ≥0 × Ω) : q z ≤ 4 / 3 := by
    refine (inv_anti₀ (by norm_num) (le_max_right _ _)).trans_eq (by norm_num)
  have hqm : StronglyMeasurable[𝓕.predictable] q :=
    (((continuous_const.add continuous_id).max continuous_const).inv₀ fun y ↦
      (lt_max_of_lt_right (by norm_num : (0 : ℝ) < 3 / 4)).ne').comp_stronglyMeasurable hbm
  have hqb : IsLocallyBounded 𝓕 P q := isLocallyBounded_of_bounded (c := 4 / 3) fun z ↦ by
    rw [abs_of_pos (hq0 z)]
    exact hq1 z
  have hqb1 : ∀ᵐ ω ∂P, ∀ t, q (t, ω) * (1 + b (t, ω)) = 1 := by
    filter_upwards [hbε] with ω h t
    simp only [q]
    rw [max_eq_left (h t)]
    exact inv_mul_cancel₀ (by linarith [h t])
  -- the local martingale `N` and its stochastic exponential
  have hN := hI.assoc hqm hqb
  have hNa := hI.adapted q hqm hqb
  have hNc := hI.cadlag q hqm hqb
  have hNm := hI.isLocalMartingale hK.isLocalMartingale hqm hqb
  have hNj : ∀ᵐ ω ∂P, ∀ t, -1 < I q t ω - leftProcess (I q) (t, ω) := by
    filter_upwards [hI.jump_ae_eq hqm hqb, hLj, hqb1, hj] with ω h1 h2 h3 h4 t
    have h5 : I q t ω - leftProcess (I q) (t, ω)
        = q (t, ω) * (L t ω - leftProcess L (t, ω)) := h1 t
    rw [h5, h2 t]
    have h6 := hn.leftProcess_le t ω
    have h7 : 0 < 1 + (Y (t, ω) - 1) * (n t ω - leftProcess n (t, ω)) := by
      rcases (h4 t).lt_or_eq with h | h
      · nlinarith [hY0 (t, ω), mul_nonneg (hY0 (t, ω)).le (sub_nonneg.2 h6)]
      · rw [h]
        linarith [hY0 (t, ω)]
    have h8 := mul_pos (hq0 (t, ω)) h7
    linear_combination h8 + h3 t
  obtain ⟨Z₀, hZ₀a, hZ₀c, hZ₀e, -⟩ := exists_eq_stochasticExp hN hNa hNc
  obtain ⟨Z, hZa, hZp, hZe⟩ := exists_stronglyAdapted_forall_of_ae (P := P) hZ₀a
    (p := fun x ↦ IsCadlag x ∧ ∀ t, 0 < x t) (c := fun _ ↦ 1)
    ⟨IsCadlag.const, fun _ ↦ zero_lt_one⟩ (by
      filter_upwards [hZ₀e, ae_stochasticExp_pos_iff hN hNa hNc, hNj] with ω h1 h2 h3
      exact ⟨hZ₀c ω, fun t ↦ (h2.1.2 h3 t).trans_eq (h1 t).symm⟩)
  have hZc (ω : Ω) : IsCadlag (Z · ω) := (hZp ω).1
  have hZ0 (t : ℝ≥0) (ω : Ω) : 0 < Z t ω := (hZp ω).2 t
  have hZN : ∀ᵐ ω ∂P, ∀ t, Z t ω = stochasticExp (fun K ↦ I (K * q)) (I q) t ω := by
    filter_upwards [hZe, hZ₀e] with ω h1 h2 t
    rw [← h1 t, h2 t]
  have hZ1 : ∀ᵐ ω ∂P, Z 0 ω = 1 := by
    filter_upwards [hZN, stochasticExp_zero_ae_eq hN hNa hNc] with ω h1 h2
    rw [h1, h2]
  have hZN' : ∀ᵐ ω ∂P, ∀ t, Z t ω = Z 0 ω * stochasticExp (fun K ↦ I (K * q)) (I q) t ω := by
    filter_upwards [hZN, hZ1] with ω h1 h2 t
    rw [h2, one_mul, h1 t]
  have hZm := isLocalMartingale_of_eq_mul_stochasticExp hN hNa hNc hNm hZa hZc hZN'
  have hZs := stronglyMeasurable_leftProcess hZa hZc
  have hZb := isLocallyBounded_leftProcess (P := P) hZa hZc
  have hZl (z : ℝ≥0 × Ω) : 0 ≤ leftProcess Z z :=
    leftProcess_nonneg (hZc z.2) fun t ↦ (hZ0 t z.2).le
  -- the integrals of `Z₋`
  set k : ℝ≥0 × Ω → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (leftProcess Z z)
  have hk : Measurable[𝓕.predictable] k := ENNReal.measurable_ofReal.comp hZs.measurable
  have hk' : Measurable k := hk.mono 𝓕.predictable_le_prod le_rfl
  have a1 (t : ℝ≥0) : ∫⁻ ω, ∫⁻ s, k (s, ω) ∂hC.pathMeasure t ω ∂P ≤ ENNReal.ofReal ε :=
    (lintegral_leftProcess_le hZm hZa hZc (fun t ω ↦ (hZ0 t ω).le) hZ1 hC hnC.predictable hCε
      t).trans_eq (by rw [measure_univ, mul_one])
  have a2 (t : ℝ≥0) : ∫⁻ ω, ∫⁻ s, k (s, ω) ∂hn.pathMeasure t ω ∂P ≤ ENNReal.ofReal ε :=
    (hnC.lintegral_pathMeasure_eq hn hC hk t).trans_le (a1 t)
  have a3 (t : ℝ≥0) : ∫⁻ ω, ∫⁻ s, k (s, ω) ∂hD.pathMeasure t ω ∂P ≤ 2 * ENNReal.ofReal ε := by
    rw [← hD.lintegral_doleansProd hk', hn.lintegral_doleansProd_of_density hD hDn hY' hk']
    simp only [mul_comm (ENNReal.ofReal (Y _))]
    refine (hYn t k hk).trans ?_
    rw [hn.lintegral_doleansProd hk']
    gcongr
    exact a2 t
  have a4 (t : ℝ≥0) : ∫⁻ ω, ∫⁻ s, k (s, ω) ∂hC₂.pathMeasure t ω ∂P ≤ 2 * ENNReal.ofReal ε :=
    (hDC.lintegral_pathMeasure_eq hD hC₂ hk t).symm.trans_le (a3 t)
  set Φ : ℝ≥0 → Ω → ℝ≥0∞ := fun t ω ↦ ENNReal.ofReal (4 / 3) *
    ((∫⁻ s, k (s, ω) ∂hD.pathMeasure t ω + ∫⁻ s, k (s, ω) ∂hC.pathMeasure t ω)
      + (∫⁻ s, k (s, ω) ∂hn.pathMeasure t ω + ∫⁻ s, k (s, ω) ∂hC₂.pathMeasure t ω))
  have m1 (t : ℝ≥0) := hD.measurable_lintegral_pathMeasure t hk'
  have m2 (t : ℝ≥0) := hC.measurable_lintegral_pathMeasure t hk'
  have m3 (t : ℝ≥0) := hn.measurable_lintegral_pathMeasure t hk'
  have m4 (t : ℝ≥0) := hC₂.measurable_lintegral_pathMeasure t hk'
  have hΦm (t : ℝ≥0) : Measurable (Φ t) :=
    (((m1 t).fun_add (m2 t)).fun_add ((m3 t).fun_add (m4 t))).const_mul _
  have hΦ (t : ℝ≥0) : ∫⁻ ω, Φ t ω ∂P ≤ ENNReal.ofReal 8 * ENNReal.ofReal ε := by
    simp only [Φ]
    rw [lintegral_const_mul _ (((m1 t).fun_add (m2 t)).fun_add ((m3 t).fun_add (m4 t))),
      lintegral_add_left ((m1 t).fun_add (m2 t)), lintegral_add_left (m1 t),
      lintegral_add_left (m3 t)]
    calc ENNReal.ofReal (4 / 3) * _ ≤ ENNReal.ofReal (4 / 3) * ((2 * ENNReal.ofReal ε
          + ENNReal.ofReal ε) + (ENNReal.ofReal ε + 2 * ENNReal.ofReal ε)) :=
          mul_le_mul_right (add_le_add (add_le_add (a3 t) (a1 t)) (add_le_add (a2 t) (a4 t))) _
      _ = ENNReal.ofReal (4 / 3) * ENNReal.ofReal 6 * ENNReal.ofReal ε := by
          rw [ENNReal.ofReal_ofNat]
          ring
      _ = ENNReal.ofReal 8 * ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_mul (by norm_num)]
          norm_num
  have hZE : ∀ᵐ ω ∂P, ∀ t, Z t ω = Z 0 ω + I (leftProcess Z * q) t ω :=
    (eq_add_integral_iff_eq_mul_stochasticExp hN hNa hNc hZa hZc).2 hZN'
  have hZΦ : ∀ᵐ ω ∂P, ∀ t, ‖Z t ω - 1‖ₑ ≤ Φ t ω := by
    filter_upwards [hZE, hZ1] with ω h1 h2 t
    have hpb : IsPathBounded (leftProcess Z * q) ω := fun T ↦ by
      obtain ⟨c, hc⟩ := isPathBounded_leftProcess (hZc ω) T
      refine ⟨c * (4 / 3), fun s hs ↦ ?_⟩
      rw [Pi.mul_apply, abs_mul, abs_of_pos (hq0 _)]
      exact mul_le_mul (hc s hs) (hq1 _) (hq0 _).le ((abs_nonneg _).trans (hc s hs))
    have hle (z : ℝ≥0 × Ω) : ‖(leftProcess Z * q) z‖ₑ ≤ ENNReal.ofReal (4 / 3) * k z := by
      rw [Real.eNorm_eq_ofReal_abs, Pi.mul_apply, abs_mul, abs_of_nonneg (hZl z),
        abs_of_pos (hq0 z), mul_comm, ENNReal.ofReal_mul (hq0 z).le]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hq1 z)) _
    have h3 {A : ℝ≥0 → Ω → ℝ} (hA : IsCadlagIncreasing 𝓕 A) :
        ‖hA.pathIntegral (leftProcess Z * q) t ω‖ₑ
          ≤ ENNReal.ofReal (4 / 3) * ∫⁻ s, k (s, ω) ∂hA.pathMeasure t ω := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      rw [← lintegral_const_mul (f := fun s ↦ k (s, ω)) _ (hk'.comp measurable_prodMk_right)]
      exact lintegral_mono fun s ↦ hle (s, ω)
    have h4 := hLv.integral_eq_sub (hD.add hC) (hn.add hC₂) (ω := ω) (fun t ↦ by
      simp only [L, V, B, Pi.sub_apply, Pi.add_apply]
      ring) (hZs.mul hqm) hpb t
    have h5 : I (leftProcess Z * q) t ω = hLv.integral (leftProcess Z * q) t ω :=
      hLv.stieltjesOperator_of_isPathBounded hpb t
    rw [h1 t, h2, add_sub_cancel_left, h5, h4]
    refine eNorm_sub_le.trans ((add_le_add (h3 (hD.add hC)) (h3 (hn.add hC₂))).trans_eq ?_)
    simp only [Φ]
    rw [hD.pathMeasure_add hC, hn.pathMeasure_add hC₂, lintegral_add_measure,
      lintegral_add_measure, ← mul_add]
  -- the density process is a martingale
  have hZM : Martingale Z 𝓕 P := by
    obtain ⟨σ, hσ, h⟩ := hZm
    refine Locally.martingale_of_dominated ⟨σ, hσ, fun n ↦ (h n).1⟩ hZa fun t ↦
      ⟨fun ω ↦ 1 + (Φ t ω).toReal, (integrable_const 1).add (integrable_toReal_of_lintegral_ne_top
        (hΦm t).aemeasurable ((hΦ t).trans_lt (by finiteness)).ne), ?_⟩
    filter_upwards [hZΦ, ae_lt_top (hΦm t) ((hΦ t).trans_lt (by finiteness)).ne] with ω h1 h2 s hs
    have h3 : Φ s ω ≤ Φ t ω := mul_le_mul_right (add_le_add
      (add_le_add (lintegral_mono' (hD.pathMeasure_mono hs ω) le_rfl)
        (lintegral_mono' (hC.pathMeasure_mono hs ω) le_rfl))
      (add_le_add (lintegral_mono' (hn.pathMeasure_mono hs ω) le_rfl)
        (lintegral_mono' (hC₂.pathMeasure_mono hs ω) le_rfl))) _
    have h4 := ENNReal.toReal_mono h2.ne ((h1 s).trans h3)
    rw [toReal_eNorm] at h4
    have h5 := norm_add_le (Z s ω - 1) 1
    rw [sub_add_cancel, norm_one] at h5
    linarith
  refine ⟨Z, hZM, hZc, hZ0, fun t ↦ ⟨?_, ?_⟩, fun X X' hX hX' hX'a hX'c hXX ↦ ?_⟩
  · have h := hZM.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ t) MeasurableSet.univ
    rw [setIntegral_univ, setIntegral_univ, integral_congr_ae hZ1] at h
    rw [← h, integral_const, probReal_univ, one_smul]
  · have hε0 : 0 ≤ ε := by
      obtain ⟨ω, hω⟩ := hCε.exists
      exact (hC.nonneg 0 ω).trans (hω 0)
    have h1 : ∫⁻ ω, ‖Z t ω - 1‖ₑ ∂P ≤ ENNReal.ofReal (8 * ε) := by
      rw [ENNReal.ofReal_mul (by norm_num)]
      exact (lintegral_mono_ae (hZΦ.mono fun ω h ↦ h t)).trans (hΦ t)
    have h2 := integral_norm_eq_lintegral_eNorm (μ := P) (f := fun ω ↦ Z t ω - 1)
      ((hZM.integrable t).sub (integrable_const 1)).aestronglyMeasurable
    simp only [Real.norm_eq_abs] at h2
    rw [h2]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1
  -- the local martingales of the new measure
  obtain ⟨J, hJ⟩ := hX.exists_isIntegralOperator
  obtain ⟨J', hJ'⟩ := (isSemimartingale_of_isLocalMartingale hX' hX'a
    hX'c).isIntegrator.exists_isIntegralOperator
  have hBv := hK.finiteVariation
  have hJB := hBv.isIntegralOperator (P := P)
  obtain ⟨F, hF, hFe⟩ := exists_isCadlagFiniteVariation_covariation hJB hJ hBv.adapted hBv.cadlag
    hX.adapted hX.cadlag
  have hBX := ae_hasSum_covariation hJB hJ hBv.adapted hBv.cadlag
    (.of_forall hBv.boundedVariation) hX.adapted hX.cadlag
  -- `[B, X] = ∫ ΔB dX`
  have hFX := hJ.ae_eq_of_hasSum_jump (isIntegrator_iff_isSemimartingale.1 hX) hbm hbb
    (.of_forall fun ω ↦ (countable_leftJumpSet_of_isCadlag (hBv.cadlag ω)).mono fun s hs ↦
      show leftLim (B · ω) s ≠ B s ω from fun h ↦ hs (sub_eq_zero.2 h.symm)) hF (by
      filter_upwards [hBX, hFe] with ω h1 h2 t
      rw [← h2 t]
      exact h1 t)
  -- `[L, X] = X' - X - ∫ ΔB dX`
  obtain ⟨M, hM⟩ := exists_isIntegralOperator_covariation hI hJ hLv.adapted hLv.cadlag hX.adapted
    hX.cadlag
  have hcov : ∀ᵐ ω ∂P, ∀ t, covariation I J L X t ω = X' t ω - X t ω - J b t ω := by
    filter_upwards [ae_hasSum_covariation hI hJ hLv.adapted hLv.cadlag
      (.of_forall hLv.boundedVariation) hX.adapted hX.cadlag, hXX, hBX, hFe, hFX, hLj]
      with ω h1 h2 h3 h4 h5 h6 t
    refine (h1 t).unique ?_
    rw [h5 t, ← h4 t]
    refine ((h2 t).sub (h3 t)).congr_fun fun s ↦ ?_
    have h7 : L s ω - leftLim (L · ω) s
        = (Y (s, ω) - 1) * (n s ω - leftProcess n (s, ω)) - b (s, ω) := h6 s
    rw [h7]
    simp only [b, Pi.sub_apply, uncurry_apply_pair, leftProcess]
    ring
  have hE := hJ'.add ((hJ.add (hJ.assoc hbm hbb)).const_smul (-1))
  have hM' := (hM.iff_of_sub_zero (Y := X' + (-1 : ℝ) • (X + J b))).2 (by
    filter_upwards [hcov] with ω h t
    rw [h t, h 0]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring)
  -- `X + [X, N] = X₀ + ∫ q dX'`
  have hNX := covariation_integral_left_ae_eq hI hJ hM hLv.adapted hLv.cadlag hX.adapted hX.cadlag
    hqm hqb
  have hone := hJ.ae_eq_of_indistinguishable (hqm.add ((hqm.mul hbm).const_smul (1 : ℝ)))
    (hqb.add ((hqb.mul hbb).const_mul 1)) stronglyMeasurable_one
    (isLocallyBounded_of_bounded (c := 1) fun _ ↦ by simp) (hqb1.mono fun ω h t _ ↦ by
      have := h t
      simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, Pi.one_apply]
      linarith)
  have hkey : ∀ᵐ ω ∂P, ∀ t, X t ω + covariation J (fun K ↦ I (K * q)) X (I q) t ω
      = X 0 ω + J' q t ω := by
    filter_upwards [hNX, hM'.ae_eq hE hqm hqb, hone, hJ.one_ae_eq,
      hJ.add_smul 1 q (q * b) hqm hqb (hqm.mul hbm) (hqb.mul hbb)] with ω h1 h2 h3 h4 h5 t
    rw [covariation_comm, h1 t, h2 t]
    have h6 := h3 t
    rw [h5 t, h4 t] at h6
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  obtain ⟨W, hW⟩ := exists_isIntegralOperator_covariation hJ hN hX.adapted hX.cadlag hNa hNc
  have hXW := ((hJ.add hW).iff_of_sub_zero (Y := J' q)).2 (by
    filter_upwards [hkey] with ω h t
    have h1 := h t
    have h2 := h 0
    simp only [Pi.add_apply]
    linarith)
  -- the product
  obtain ⟨S, hS⟩ := (isSemimartingale_of_isLocalMartingale hZm hZa
    hZc).isIntegrator.exists_isIntegralOperator
  have hXs := stronglyMeasurable_leftProcess hX.adapted hX.cadlag
  have hXb := isLocallyBounded_leftProcess (P := P) hX.adapted hX.cadlag
  have h1 : IsLocalMartingale (fun _ _ ↦ (1 : ℝ)) 𝓕 P :=
    .of_prop ⟨martingale_const _ _ _, fun _ ↦ IsCadlag.const⟩
  have hc := h1.mul_of_measurable_bot (g := fun ω ↦ X 0 ω * Z 0 ω)
    ((hX.adapted 0).mul (hZa 0)).measurable
  refine isLocalMartingale_congr_ae (isLocalMartingale_add hc (isLocalMartingale_add
    (hS.isLocalMartingale hZm hXs hXb) (hXW.isLocalMartingale
      (hJ'.isLocalMartingale hX' hqm hqb) hZs hZb))) (fun t ↦ (hX.adapted t).mul (hZa t))
    (fun ω ↦ (hX.cadlag ω).mul (hZc ω)) ?_
  filter_upwards [covariation_ae_eq_integral_of_eq_mul_stochasticExp hJ hS hN hW hX.adapted
    hX.cadlag hZa hZc hNa hNc hZN'] with ω h t
  have h1 := h t
  simp only [covariation] at h1
  simp only [Pi.add_apply, Pi.mul_apply]
  linarith

end MathFinLib
