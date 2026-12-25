/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Probability.Dependence.IndepLimit
public import MathFinLib.Probability.Martingales.DoobLp
public import MathFinLib.Probability.Martingales.LocalisationInMeasure
public import MathFinLib.Probability.Martingales.MartingaleFrozen
public import MathFinLib.Probability.Martingales.MartingaleSetIntegral

/-!
# Limits of continuous martingales

Let `Xₙ` be martingales with continuous paths, constant after a time `T`, whose terminal values
are Cauchy in mean square. If the filtration contains the measurable `P`-null sets there is a
martingale `N` with continuous paths to which `Xₙ` converges uniformly in time in mean square, and
along a subsequence uniformly almost surely. The quadratic variation and the stochastic integral of
a continuous martingale are both built as such limits. The measure need not be complete: the proof
changes `Xₙ` on one measurable null set.

If the terminal values only converge in mean, to the value at `T` of some martingale, the limit is
still a martingale with continuous paths. The convergence along a subsequence then comes from the
maximal inequality.

## Main results

* `exists_martingale_limit`: the limit martingale in mean square.
* `exists_continuous_martingale_of_tendsto_eLpNorm`: a martingale whose value at `T` is a limit in
  mean of values of continuous martingales has a continuous version.

## References

* [I. Karatzas and S. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991], §1.5

## Tags

continuous martingale, Doob inequality, completeness, null sets, MSC 60G44
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {X : ℕ → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

/-- **Square-integrable continuous martingales are complete.** Let the filtration contain the
measurable `P`-null sets. Martingales with continuous paths, constant after `T`, whose terminal
values are Cauchy in mean square with modulus `β`, converge to a continuous martingale, uniformly in
time in mean square and, along a subsequence, uniformly almost surely. -/
theorem exists_martingale_limit [IsProbabilityMeasure P]
    (h0 : ItoLocalMartingale.nullsAlg mΩ P ≤ 𝓕 0)
    (hX : ∀ n, Martingale (X n) 𝓕 P) (hc : ∀ n ω, Continuous fun t ↦ X n t ω)
    (hT : ∀ n t ω, X n (min t T) ω = X n t ω) (hL2 : ∀ n, MemLp (X n T) 2 P)
    {β : ℕ → ℝ} (hβ0 : Tendsto β atTop (𝓝 0))
    (hβ : ∀ n m, n ≤ m → ∫ ω, (X n T ω - X m T ω) ^ 2 ∂P ≤ β n) :
    ∃ N : ℝ≥0 → Ω → ℝ, Martingale N 𝓕 P ∧ (∀ ω, Continuous fun t ↦ N t ω) ∧
      (∀ t ω, N (min t T) ω = N t ω) ∧ (∀ t, MemLp (N t) 2 P) ∧
      (∀ ω, (∀ n, X n 0 ω = 0) → N 0 ω = 0) ∧
      Tendsto (fun n ↦ ∫⁻ ω, (⨆ t, ‖X n t ω - N t ω‖ₑ) ^ 2 ∂P) atTop (𝓝 0) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ᵐ ω ∂P, TendstoUniformly (fun n t ↦ X (φ n) t ω) (fun t ↦ N t ω) atTop := by
  -- Young's inequality in `ℝ≥0∞`
  have young (a x : ℝ≥0∞) (ha : a ≠ 0) (ha' : a ≠ ∞) : x ≤ a * x ^ 2 + a⁻¹ := by
    rcases le_total x a⁻¹ with h | h
    · exact h.trans le_add_self
    refine le_trans ?_ le_self_add
    have h1 : 1 ≤ a * x := (ENNReal.mul_inv_cancel ha ha').symm.trans_le (mul_le_mul' le_rfl h)
    calc x = 1 * x := (one_mul x).symm
      _ ≤ a * x * x := mul_le_mul' h1 le_rfl
      _ = a * x ^ 2 := by rw [sq, mul_assoc]
  have hXm (n : ℕ) (t : ℝ≥0) : StronglyMeasurable (X n t) :=
    ((hX n).stronglyAdapted t).mono (𝓕.le t)
  have hXL2 (n : ℕ) (t : ℝ≥0) : MemLp (X n t) 2 P := by
    rw [show X n t = X n (min t T) from funext fun ω ↦ (hT n t ω).symm]
    exact ((hL2 n).condExp (by norm_num)).ae_eq ((hX n).condExp_ae_eq (min_le_right t T))
  have hsupm (n m : ℕ) : Measurable fun ω ↦ ⨆ t, ‖X n t ω - X m t ω‖ₑ := by
    have h := measurable_iSup_of_rightContinuous (β := ℝ≥0∞) (ι := ℝ≥0)
      (f := fun t ω ↦ ‖X n t ω - X m t ω‖ₑ)
      (fun ω ↦ fun _ ↦ (((hc n ω).sub (hc m ω)).eNorm).continuousWithinAt)
      fun t ↦ ((hXm n t).sub (hXm m t)).eNorm
    have e : (fun ω ↦ ⨆ t, ‖X n t ω - X m t ω‖ₑ)
        = ⨆ t, fun ω ↦ ‖X n t ω - X m t ω‖ₑ := by
      funext ω
      simp only [iSup_apply]
    rw [e]
    exact h
  -- Doob's inequality for the gap between two terms
  have hgap {n m : ℕ} (hnm : n ≤ m) :
      ∫⁻ ω, (⨆ t, ‖X n t ω - X m t ω‖ₑ) ^ 2 ∂P ≤ ENNReal.ofReal (4 * β n) := by
    have h := ((hX n).sub (hX m)).lintegral_iSup_le_enorm_rpow_le T (fun ω _ ↦
      ((hc n ω).sub (hc m ω)).continuousWithinAt) one_lt_two
    have hsup (ω : Ω) : ⨆ t, ‖X n t ω - X m t ω‖ₑ = ⨆ t ≤ T, ‖X n t ω - X m t ω‖ₑ := by
      refine le_antisymm (iSup_le fun t ↦ ?_)
        (iSup₂_le fun t _ ↦ le_iSup (fun t ↦ ‖X n t ω - X m t ω‖ₑ) t)
      rw [← hT n t, ← hT m t]
      exact le_iSup₂ (f := fun t (_ : t ≤ T) ↦ ‖X n t ω - X m t ω‖ₑ) (min t T)
        (min_le_right _ _)
    have hint : Integrable (fun ω ↦ (X n T ω - X m T ω) ^ 2) P :=
      ((hL2 n).sub (hL2 m)).integrable_sq
    have he : ∫⁻ ω, ‖X n T ω - X m T ω‖ₑ ^ 2 ∂P
        = ENNReal.ofReal (∫ ω, (X n T ω - X m T ω) ^ 2 ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun ω ↦ sq_nonneg _)]
      refine lintegral_congr fun ω ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    have h4 : (2 / (2 - 1) : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    simp only [hsup]
    simp only [Pi.sub_apply, ENNReal.rpow_two, h4] at h
    refine h.trans ?_
    rw [he, ENNReal.ofReal_mul zero_le_four]
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hβ n m hnm))
  -- a fast subsequence
  obtain ⟨φ, hφ, hβφ⟩ := extraction_forall_of_eventually (P := fun i n ↦ β n ≤ (1 / 16) ^ i)
    fun i ↦ hβ0.eventually_le_const (by positivity)
  set S : ℕ → Ω → ℝ≥0∞ := fun i ω ↦ ⨆ t, ‖X (φ (i + 1)) t ω - X (φ i) t ω‖ₑ with hS
  have hSm (i : ℕ) : Measurable (S i) := hsupm _ _
  have hS1 (i : ℕ) : ∫⁻ ω, S i ω ∂P ≤ 5 * 4⁻¹ ^ i := by
    have h2 : ∫⁻ ω, S i ω ^ 2 ∂P ≤ 4 * 16⁻¹ ^ i := by
      have he : (fun ω ↦ S i ω ^ 2)
          = fun ω ↦ (⨆ t, ‖X (φ i) t ω - X (φ (i + 1)) t ω‖ₑ) ^ 2 := by
        funext ω
        refine congrArg (· ^ 2) (iSup_congr fun t ↦ ?_)
        rw [← eNorm_neg, neg_sub]
      rw [he]
      refine (hgap (hφ.monotone i.le_succ)).trans ?_
      rw [ENNReal.ofReal_mul zero_le_four, ENNReal.ofReal_ofNat]
      refine mul_le_mul' le_rfl ((ENNReal.ofReal_le_ofReal (hβφ i)).trans_eq ?_)
      rw [ENNReal.ofReal_pow (by positivity), one_div, ENNReal.ofReal_inv_of_pos (by norm_num),
        ENNReal.ofReal_ofNat]
    have h4 : (4 : ℝ≥0∞) ^ i ≠ 0 := pow_ne_zero _ (by norm_num)
    have h4' : (4 : ℝ≥0∞) ^ i ≠ ∞ := ENNReal.pow_ne_top (by norm_num)
    have h16 : (4 : ℝ≥0∞) ^ i * 16⁻¹ ^ i = 4⁻¹ ^ i := by
      rw [← mul_pow]
      congr 1
      rw [show (16 : ℝ≥0∞) = 4 * 4 by norm_num,
        ENNReal.mul_inv (.inl (by norm_num)) (.inl (by norm_num)), ← mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    calc ∫⁻ ω, S i ω ∂P ≤ ∫⁻ ω, (4 ^ i * S i ω ^ 2 + (4 ^ i)⁻¹) ∂P :=
          lintegral_mono fun ω ↦ young _ _ h4 h4'
      _ = 4 ^ i * ∫⁻ ω, S i ω ^ 2 ∂P + (4 ^ i)⁻¹ := by
          rw [lintegral_add_right _ measurable_const,
            lintegral_const_mul _ ((hSm i).pow_const 2), lintegral_const, measure_univ, mul_one]
      _ ≤ 4 ^ i * (4 * 16⁻¹ ^ i) + 4⁻¹ ^ i := by
          rw [ENNReal.inv_pow]
          exact add_le_add (mul_le_mul' le_rfl h2) le_rfl
      _ = 5 * 4⁻¹ ^ i := by
          rw [mul_left_comm, h16]
          ring
  have hSsum : ∑' i, ∫⁻ ω, S i ω ∂P ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hS1)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top (by norm_num) (ENNReal.inv_ne_top.2
      (tsub_pos_iff_lt.2 (ENNReal.inv_lt_one.2 (by norm_num))).ne')
  -- the good event, where the subsequence converges uniformly
  set G : Set Ω := {ω | ∑' i, S i ω ≠ ∞} with hG
  have hSsm : Measurable fun ω ↦ ∑' i, S i ω := by
    simp only [ENNReal.tsum_eq_iSup_nat]
    exact Measurable.iSup fun n ↦ Finset.measurable_fun_sum _ fun i _ ↦ hSm i
  have hGnull : P Gᶜ = 0 := by
    have h : ∀ᵐ ω ∂P, ∑' i, S i ω < ∞ :=
      ae_lt_top hSsm (by rwa [lintegral_tsum fun i ↦ (hSm i).aemeasurable])
    exact ae_iff.1 (h.mono fun ω hω ↦ hω.ne)
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := ae_iff.2 hGnull
  have hG0 (t : ℝ≥0) : MeasurableSet[𝓕 t] G := ItoLocalMartingale.measurableSet_of_nullsAlg_le
    h0 zero_le (hSsm (measurableSet_singleton ∞)).compl hGnull
  set N : ℝ≥0 → Ω → ℝ := fun t ↦ G.indicator fun ω ↦
    X (φ 0) t ω + ∑' i, (X (φ (i + 1)) t ω - X (φ i) t ω) with hN
  have hbound {ω : Ω} (hω : ω ∈ G) (i : ℕ) (t : ℝ≥0) :
      ‖X (φ (i + 1)) t ω - X (φ i) t ω‖ ≤ (S i ω).toReal := by
    have hfin : S i ω ≠ ∞ := ne_top_of_le_ne_top hω (le_tsum (f := fun i ↦ S i ω) i)
    have h := ENNReal.toReal_mono hfin
      (le_iSup (fun t ↦ ‖X (φ (i + 1)) t ω - X (φ i) t ω‖ₑ) t)
    rwa [toReal_eNorm] at h
  have hsumm {ω : Ω} (hω : ω ∈ G) : Summable fun i ↦ (S i ω).toReal := ENNReal.summable_toReal hω
  have hunif {ω : Ω} (hω : ω ∈ G) :
      TendstoUniformly (fun n t ↦ X (φ n) t ω) (fun t ↦ N t ω) atTop := by
    have h := tendstoUniformly_tsum_nat (hsumm hω) (f := fun i t ↦
      X (φ (i + 1)) t ω - X (φ i) t ω) fun i t ↦ hbound hω i t
    rw [Metric.tendstoUniformly_iff] at h ⊢
    refine fun ε hε ↦ (h ε hε).mono fun n hn t ↦ ?_
    have h' := hn t
    rw [sum_range_sub (fun i ↦ X (φ i) t ω)] at h'
    rw [hN]
    simp only [Set.indicator_of_mem hω]
    rw [dist_eq_norm] at h' ⊢
    convert h' using 2
    ring
  have hlim (t : ℝ≥0) {ω : Ω} (hω : ω ∈ G) :
      Tendsto (fun n ↦ X (φ n) t ω) atTop (𝓝 (N t ω)) := (hunif hω).tendsto_at t
  have hNc (ω : Ω) : Continuous fun t ↦ N t ω := by
    by_cases hω : ω ∈ G
    · exact (hunif hω).continuous (.of_forall fun n ↦ hc _ ω)
    · simp only [hN, Set.indicator_of_notMem hω]
      exact continuous_const
  have hNm (t : ℝ≥0) : StronglyMeasurable[𝓕 t] (N t) := by
    refine stronglyMeasurable_of_tendsto (u := atTop) (f := fun n ↦ G.indicator (X (φ n) t))
      (fun n ↦ ((hX _).stronglyAdapted t).indicator (hG0 t))
      (tendsto_pi_nhds.2 fun ω ↦ ?_)
    by_cases hω : ω ∈ G
    · simp only [Set.indicator_of_mem hω]
      exact hlim t hω
    · rw [hN]
      simp only [Set.indicator_of_notMem hω]
      exact tendsto_const_nhds
  -- uniform convergence in mean square, by Fatou
  have hsup : Tendsto (fun n ↦ ∫⁻ ω, (⨆ t, ‖X n t ω - N t ω‖ₑ) ^ 2 ∂P) atTop (𝓝 0) := by
    have hle (n : ℕ) :
        ∫⁻ ω, (⨆ t, ‖X n t ω - N t ω‖ₑ) ^ 2 ∂P ≤ ENNReal.ofReal (4 * β n) := by
      have hfatou : ∫⁻ ω, liminf (fun i ↦ (⨆ t, ‖X n t ω - X (φ i) t ω‖ₑ) ^ 2) atTop ∂P
          ≤ ENNReal.ofReal (4 * β n) := by
        refine (lintegral_liminf_le fun i ↦ (hsupm n (φ i)).pow_const 2).trans
          (liminf_le_of_frequently_le' (Eventually.frequently ?_))
        exact (eventually_ge_atTop n).mono fun i hi ↦ hgap (hi.trans (hφ.id_le i))
      refine le_trans (lintegral_mono_ae (hGae.mono fun ω hω ↦ ?_)) hfatou
      have hmono : Monotone fun x : ℝ≥0∞ ↦ x ^ 2 := fun _ _ h ↦ pow_le_pow_left' h 2
      rw [show liminf (fun i ↦ (⨆ t, ‖X n t ω - X (φ i) t ω‖ₑ) ^ 2) atTop
          = (liminf (fun i ↦ ⨆ t, ‖X n t ω - X (φ i) t ω‖ₑ) atTop) ^ 2 from
        (hmono.map_liminf_of_continuousAt _ (ENNReal.continuous_pow 2).continuousAt).symm]
      refine hmono (iSup_le fun t ↦ ?_)
      have hl := ((hlim t hω).const_sub (X n t ω)).eNorm
      rw [← hl.liminf_eq]
      exact liminf_le_liminf (.of_forall fun i ↦
        le_iSup (fun t ↦ ‖X n t ω - X (φ i) t ω‖ₑ) t)
    have h0 : Tendsto (fun n ↦ ENNReal.ofReal (4 * β n)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (hβ0.const_mul 4)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ zero_le) hle
  -- the limit is square integrable and `Xₙ → N` in `L¹`
  have hdiff (t : ℝ≥0) : ∀ᶠ n in atTop, MemLp (fun ω ↦ X n t ω - N t ω) 2 P := by
    refine (hsup.eventually_lt_const zero_lt_one).mono fun n hn ↦ ?_
    have hm : AEStronglyMeasurable (fun ω ↦ X n t ω - N t ω) P :=
      (hXm n t).aestronglyMeasurable.sub ((hNm t).mono (𝓕.le t)).aestronglyMeasurable
    refine (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      hm).2 ?_
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
    exact (lintegral_mono fun ω ↦ pow_le_pow_left'
      (le_iSup (fun t ↦ ‖X n t ω - N t ω‖ₑ) t) 2).trans_lt (hn.trans ENNReal.one_lt_top)
  have hNL2 (t : ℝ≥0) : MemLp (N t) 2 P := by
    obtain ⟨n, hn⟩ := (hdiff t).exists
    exact ((hXL2 n t).sub hn).ae_eq (.of_forall fun ω ↦ by simp)
  have hL1 (t : ℝ≥0) : Tendsto (fun n ↦ ∫⁻ ω, ‖X n t ω - N t ω‖ₑ ∂P) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n ↦ ∫⁻ ω, ‖X n t ω - N t ω‖ₑ ^ 2 ∂P) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsup (fun _ ↦ zero_le)
        fun n ↦ lintegral_mono fun ω ↦ pow_le_pow_left'
          (le_iSup (fun t ↦ ‖X n t ω - N t ω‖ₑ) t) 2
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt (ENNReal.half_pos hε.ne').ne'
    have hk' : (k : ℝ≥0∞)⁻¹ ≠ ∞ := (hk.trans_le le_top).ne
    have hk0 : (k : ℝ≥0∞) ≠ 0 := fun h ↦ hk' (by rw [h, ENNReal.inv_zero])
    have hsmall : ∀ᶠ n in atTop, ∫⁻ ω, ‖X n t ω - N t ω‖ₑ ^ 2 ∂P ≤ (ε / 2) / k :=
      ENNReal.tendsto_nhds_zero.1 h2 _ (ENNReal.div_pos (ENNReal.half_pos hε.ne').ne'
        (ENNReal.natCast_ne_top k))
    refine hsmall.mono fun n hn ↦ ?_
    have hm : AEMeasurable (fun ω ↦ ‖X n t ω - N t ω‖ₑ ^ 2) P :=
      (((hXm n t).sub ((hNm t).mono (𝓕.le t))).eNorm.pow_const 2).aemeasurable
    calc ∫⁻ ω, ‖X n t ω - N t ω‖ₑ ∂P
        ≤ ∫⁻ ω, (k * ‖X n t ω - N t ω‖ₑ ^ 2 + (k : ℝ≥0∞)⁻¹) ∂P :=
          lintegral_mono fun ω ↦ young _ _ hk0 (ENNReal.natCast_ne_top k)
      _ = k * ∫⁻ ω, ‖X n t ω - N t ω‖ₑ ^ 2 ∂P + (k : ℝ≥0∞)⁻¹ := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul'' _ hm,
            lintegral_const, measure_univ, mul_one]
      _ ≤ ε / 2 + ε / 2 := add_le_add
          ((mul_le_mul' le_rfl hn).trans ENNReal.mul_div_le) hk.le
      _ = ε := ENNReal.add_halves ε
  have hNmart : Martingale N 𝓕 P := by
    refine martingale_iff_setIntegral_eq.2 ⟨hNm, fun t ↦ (hNL2 t).integrable one_le_two,
      fun s t hst F hF ↦ ?_⟩
    have h (r : ℝ≥0) : Tendsto (fun n ↦ ∫ ω in F, X n r ω ∂P) atTop
        (𝓝 (∫ ω in F, N r ω ∂P)) :=
      tendsto_setIntegral_of_L1 (N r) ((hNL2 r).integrable one_le_two).aestronglyMeasurable
        (.of_forall fun n ↦ (hX n).integrable r) (hL1 r) F
    exact tendsto_nhds_unique (h s) ((h t).congr fun n ↦ ((hX n).setIntegral_eq hst hF).symm)
  refine ⟨N, hNmart, hNc, fun t ω ↦ ?_, hNL2, fun ω h0 ↦ ?_, hsup, φ, hφ,
    hGae.mono fun ω hω ↦ hunif hω⟩
  · simp only [hN, Set.indicator_apply, hT]
  · by_cases hω : ω ∈ G
    · simp only [hN, Set.indicator_of_mem hω, h0, sub_self, tsum_zero, add_zero]
    · simp only [hN, Set.indicator_of_notMem hω]

/-- **Limits of continuous martingales in mean.** If the values `Xₙ_T` of martingales with
continuous paths converge in `L¹` to the value `M_T` of a martingale, then `M` has a version on
`[0, T]` that is a martingale with continuous paths. The filtration contains the null sets, and
nothing is asked of the paths of `M`. -/
theorem exists_continuous_martingale_of_tendsto_eLpNorm [IsFiniteMeasure P] {M : ℝ≥0 → Ω → ℝ}
    (h0 : ItoLocalMartingale.nullsAlg mΩ P ≤ 𝓕 0) (hX : ∀ n, Martingale (X n) 𝓕 P)
    (hc : ∀ n ω, Continuous fun t ↦ X n t ω) (hM : Martingale M 𝓕 P)
    (hlim : Tendsto (fun n ↦ eLpNorm (X n T - M T) 1 P) atTop (𝓝 0)) :
    ∃ N : ℝ≥0 → Ω → ℝ, Martingale N 𝓕 P ∧ (∀ ω, Continuous fun t ↦ N t ω) ∧
      ∀ t ≤ T, N t =ᵐ[P] M t := by
  have hXm (n : ℕ) (t : ℝ≥0) : AEStronglyMeasurable (X n t) P := ((hX n).integrable t).1
  -- a subsequence with fast convergence at `T`
  obtain ⟨φ, hφ, hφ'⟩ := extraction_forall_of_eventually
    (P := fun k n ↦ eLpNorm (X n T - M T) 1 P ≤ 2⁻¹ ^ (2 * k + 1))
    fun k ↦ hlim.eventually_le_const (ENNReal.pow_pos (by simp) _)
  let D (k : ℕ) : ℝ≥0 → Ω → ℝ := X (φ (k + 1)) - X (φ k)
  have hD (k : ℕ) : Martingale (D k) 𝓕 P := (hX _).sub (hX _)
  -- Doob's inequality for the gaps
  have hS (k : ℕ) : P {ω | (2⁻¹ : ℝ≥0∞) ^ k ≤ ⨆ i : Set.Iic T, ‖D k i ω‖ₑ} ≤ 2⁻¹ ^ k := by
    have h1 : eLpNorm (D k T) 1 P ≤ 2⁻¹ ^ (2 * k) := by
      calc eLpNorm (D k T) 1 P
          = eLpNorm ((X (φ (k + 1)) T - M T) - (X (φ k) T - M T)) 1 P := by
            rw [sub_sub_sub_cancel_right]; rfl
        _ ≤ 2⁻¹ ^ (2 * (k + 1) + 1) + 2⁻¹ ^ (2 * k + 1) :=
            (eLpNorm_sub_le le_rfl).trans (add_le_add (hφ' _) (hφ' _))
        _ ≤ 2⁻¹ ^ (2 * k + 1) + 2⁻¹ ^ (2 * k + 1) :=
            add_le_add (pow_le_pow_right_of_le_one' (by simp) (by omega)) le_rfl
        _ = 2⁻¹ ^ (2 * k) := by rw [pow_succ, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
    have h2 := maximal_ineq_ennreal (hD k).submartingale_norm (fun _ _ ↦ norm_nonneg _)
      ((2⁻¹ : ℝ≥0) ^ k) T fun ω ↦ ((hc _ ω).sub (hc _ ω)).norm.isRightContinuous
    have hr : (((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ≥0∞) = 2⁻¹ ^ k := by
      rw [ENNReal.coe_pow, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat]
    simp only [ofReal_norm, hr] at h2
    have h3 : (2⁻¹ : ℝ≥0∞) ^ k * P {ω | (2⁻¹ : ℝ≥0∞) ^ k ≤ ⨆ i : Set.Iic T, ‖D k i ω‖ₑ}
        ≤ 2⁻¹ ^ k * 2⁻¹ ^ k := by
      calc (2⁻¹ : ℝ≥0∞) ^ k * P {ω | (2⁻¹ : ℝ≥0∞) ^ k ≤ ⨆ i : Set.Iic T, ‖D k i ω‖ₑ}
          = ENNReal.ofReal (((2⁻¹ : ℝ≥0) ^ k : ℝ≥0)
              * P.real {ω | (2⁻¹ : ℝ≥0∞) ^ k ≤ ⨆ i : Set.Iic T, ‖D k i ω‖ₑ}) := by
            rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal, hr,
              ofReal_measureReal]
        _ ≤ ENNReal.ofReal (∫ ω, ‖D k T ω‖ ∂P) := ENNReal.ofReal_le_ofReal
            (h2.trans (setIntegral_le_integral ((hD k).integrable T).norm
              (.of_forall fun _ ↦ norm_nonneg _)))
        _ = eLpNorm (D k T) 1 P := by
            rw [ofReal_integral_norm_eq_lintegral_eNorm ((hD k).integrable T),
              eLpNorm_one_eq_lintegral_eNorm ((hD k).integrable T).1]
        _ ≤ 2⁻¹ ^ k * 2⁻¹ ^ k := by rwa [← pow_add, ← two_mul]
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.pow_pos (by simp) _).ne' (by finiteness)).1 h3
  -- almost every path converges uniformly on `[0, T]`
  let Y (t : ℝ≥0) (ω : Ω) : ℝ := limUnder atTop fun k ↦ X (φ k) t ω
  have hunif : ∀ᵐ ω ∂P,
      TendstoUniformlyOn (fun k t ↦ X (φ k) t ω) (fun t ↦ Y t ω) atTop (Set.Icc 0 T) := by
    filter_upwards [ae_eventually_lt_two_inv_pow hS] with ω hω
    have h1 : TendstoUniformlyOn (fun n t ↦ ∑ k ∈ Finset.range n, D k t ω)
        (fun t ↦ ∑' k, D k t ω) atTop (Set.Icc 0 T) :=
      tendstoUniformlyOn_tsum_nat_eventually (u := fun k ↦ (2⁻¹ : ℝ) ^ k)
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)) <| by
          filter_upwards [hω] with k hk t ht
          have h3 := (le_iSup (fun i : Set.Iic T ↦ ‖D k i ω‖ₑ) ⟨t, ht.2⟩).trans hk.le
          simpa [toReal_eNorm] using ENNReal.toReal_mono (by finiteness) h3
    have h2 : TendstoUniformlyOn (fun k t ↦ X (φ k) t ω)
        (fun t ↦ X (φ 0) t ω + ∑' k, D k t ω) atTop (Set.Icc 0 T) := by
      rw [Metric.tendstoUniformlyOn_iff] at h1 ⊢
      refine fun ε hε ↦ (h1 ε hε).mono fun n hn t ht ↦ ?_
      have h3 : ∑ k ∈ Finset.range n, D k t ω = X (φ n) t ω - X (φ 0) t ω :=
        Finset.sum_range_sub (fun k ↦ X (φ k) t ω) n
      replace hn := hn t ht
      rw [h3, dist_eq_norm] at hn
      rw [dist_eq_norm]
      convert hn using 2
      ring
    exact h2.congr_right fun t ht ↦ (h2.tendsto_at ht).limUnder_eq.symm
  -- the limit is set to `0` on a null set
  obtain ⟨A, hA, hAm, hA0⟩ := exists_measurable_superset_of_null (ae_iff.1 hunif)
  have hgood {ω : Ω} (hω : ω ∉ A) := not_not.1 fun h ↦ hω (hA h)
  let N (t : ℝ≥0) : Ω → ℝ := Aᶜ.indicator (Y (min t T))
  have hNa : StronglyAdapted 𝓕 N := fun t ↦ by
    have h1 : StronglyMeasurable[𝓕 (min t T)] (Y (min t T)) :=
      letI : MeasurableSpace Ω := 𝓕 (min t T)
      StronglyMeasurable.limUnder fun k ↦ (hX (φ k)).stronglyAdapted (min t T)
    exact (h1.mono (𝓕.mono (min_le_left _ _))).indicator
      (ItoLocalMartingale.measurableSet_of_nullsAlg_le h0 zero_le hAm.compl (by rwa [compl_compl]))
  have hNc (ω : Ω) : Continuous fun t ↦ N t ω := by
    by_cases hω : ω ∈ A
    · simpa only [N, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hω)] using continuous_const
    · simp only [N, Set.indicator_of_mem (Set.mem_compl hω)]
      exact ((hgood hω).continuousOn (.of_forall fun k ↦ (hc _ ω).continuousOn)).comp_continuous
        (continuous_id.min continuous_const) fun t ↦ ⟨zero_le, min_le_right _ _⟩
  have hNM (t : ℝ≥0) (ht : t ≤ T) : N t =ᵐ[P] M t := by
    have h1 : Tendsto (fun k ↦ eLpNorm (X (φ k) t - M t) 1 P) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hlim.comp hφ.tendsto_atTop) (fun _ ↦ zero_le) fun k ↦
          (eLpNorm_congr_ae (((hX (φ k)).sub hM).condExp_ae_eq ht)).symm.trans_le
            (eLpNorm_condExp_le_eLpNorm _ le_rfl)
    refine tendstoInMeasure_ae_unique
      (tendstoInMeasure_of_tendsto_ae (fun k : ℕ ↦ hXm (φ k) t) ?_)
      (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero h1)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hA0] with ω h2
    simp only [N, min_eq_left ht, Set.indicator_of_mem (Set.mem_compl h2)]
    exact (hgood h2).tendsto_at ⟨zero_le, ht⟩
  refine ⟨N, (martingale_condExp (M T) 𝓕 P).congr_ae hNa fun t ↦ ?_, hNc, hNM⟩
  rcases le_total t T with ht | ht
  · exact (hM.condExp_ae_eq ht).trans (hNM t ht).symm
  · rw [condExp_of_stronglyMeasurable (𝓕.le t) ((hM.stronglyAdapted T).mono (𝓕.mono ht))
      (hM.integrable T), show N t = N T by simp only [N, min_eq_right ht, min_self]]
    exact (hNM T le_rfl).symm

end MathFinLib
