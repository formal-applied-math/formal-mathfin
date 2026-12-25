/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Elementary bounds for moments

Moment estimates of vector-valued processes are made in `ℝ≥0∞`, where nothing has to be integrable
in advance. They split a vector into its entries, a pair into its parts and a product into two
squares. Mathlib bounds the entries of a vector by its norm (`norm_le_pi_norm`); the bounds here go
the other way. That the integral of a real function is at most the lower integral of its positive
part is `ofReal_integral_le_lintegral_ofReal` (`DominatedConvergence`).

A moment is also the integral of `p t^{p-1}` against the tails. A **good-`λ` inequality** for two
functions `f` and `g` says that `f` is rarely above `β t` while `g` is below `δ t`, compared with
the measure of the event that `f` reaches `t`. Integrated over the levels `t` it bounds the `p`-th
moment of `f` by that of `g`.

## Main results

* `two_mul_mul_le_sq_add_sq`: `2 a b ≤ a² + b²` in `ℝ≥0∞`.
* `pi_enorm_pow_le_sum`, `pi_norm_sq_le_sum`: a power of the maximum norm is at most the sum of the
  powers of the entries.
* `prod_enorm_pow_le_add`: the same for a pair.
* `lintegral_rpow_le_measure_univ_add`, `lintegral_rpow_le_one_add`: a moment is at most the mass
  of the space (one for a probability) plus any higher moment.
* `lintegral_iSup_rpow`: the moments of an increasing limit.
* `lintegral_rpow_le_of_good_lambda`: a good-`λ` inequality bounds moments.

## Tags

maximum norm, moment estimate, good-lambda inequality, lower integral, extended nonnegative reals,
MSC 28A25, MSC 60E15
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MathFinLib

/-- `2 a b ≤ a² + b²` in `ℝ≥0∞`. -/
theorem two_mul_mul_le_sq_add_sq (a b : ℝ≥0∞) : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by
  wlog h : a ≤ b generalizing a b
  · rw [mul_comm a, add_comm]
    exact this b a (le_of_not_ge h)
  obtain ⟨c, rfl⟩ := exists_add_of_le h
  calc 2 * (a * (a + c)) ≤ 2 * (a * (a + c)) + c ^ 2 := le_self_add
    _ = a ^ 2 + (a + c) ^ 2 := by ring

/-- A power of the maximum norm of a finite vector is at most the sum of the powers of the norms of
its entries. -/
theorem pi_enorm_pow_le_sum {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E] (x : ι → E)
    {k : ℕ} (hk : k ≠ 0) : ‖x‖ₑ ^ k ≤ ∑ i, ‖x i‖ₑ ^ k := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp [Subsingleton.elim x 0, hk]
  · obtain ⟨i, hi⟩ := Finite.exists_max fun i ↦ ‖x i‖
    have h1 : ‖x‖ₑ ≤ ‖x i‖ₑ :=
      eNorm_le_iff_norm_le.2 ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hi)
    exact (pow_le_pow_left₀ zero_le h1 k).trans
      (Finset.single_le_sum (f := fun i ↦ ‖x i‖ₑ ^ k) (fun _ _ ↦ zero_le) (Finset.mem_univ i))

/-- The square of the maximum norm of a real vector is at most the sum of the squares of its
entries. -/
theorem pi_norm_sq_le_sum {ι : Type*} [Fintype ι] (x : ι → ℝ) : ‖x‖ ^ 2 ≤ ∑ i, x i ^ 2 := by
  have h : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  refine (Real.le_sqrt (norm_nonneg x) h).1 ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
    fun i ↦ Real.abs_le_sqrt ?_)
  exact Finset.single_le_sum (f := fun i ↦ x i ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

/-- A power of the maximum norm of a pair is at most the sum of the powers of the norms of its
parts. -/
theorem prod_enorm_pow_le_add {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (x : E × F) (k : ℕ) : ‖x‖ₑ ^ k ≤ ‖x.1‖ₑ ^ k + ‖x.2‖ₑ ^ k := by
  rcases max_choice ‖x.1‖ ‖x.2‖ with h | h
  · exact (pow_le_pow_left₀ zero_le (eNorm_le_iff_norm_le.2 ((Prod.norm_def x).trans h).le)
      k).trans le_self_add
  · exact (pow_le_pow_left₀ zero_le (eNorm_le_iff_norm_le.2 ((Prod.norm_def x).trans h).le)
      k).trans le_add_self

/-- A moment is at most the mass of the space plus any higher moment. -/
theorem lintegral_rpow_le_measure_univ_add {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (f : Ω → ℝ≥0∞) {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) :
    ∫⁻ ω, f ω ^ p ∂μ ≤ μ univ + ∫⁻ ω, f ω ^ q ∂μ := by
  calc ∫⁻ ω, f ω ^ p ∂μ ≤ ∫⁻ ω, 1 + f ω ^ q ∂μ := lintegral_mono fun ω ↦ by
        rcases le_total (f ω) 1 with h | h
        · exact (ENNReal.rpow_le_one h hp).trans le_self_add
        · exact (ENNReal.rpow_le_rpow_of_exponent_le h hpq).trans le_add_self
    _ = _ := by rw [lintegral_add_left measurable_const, lintegral_one]

/-- On a probability space a moment is at most one plus any higher moment. -/
theorem lintegral_rpow_le_one_add {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω → ℝ≥0∞) {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) :
    ∫⁻ ω, f ω ^ p ∂μ ≤ 1 + ∫⁻ ω, f ω ^ q ∂μ :=
  (lintegral_rpow_le_measure_univ_add μ f hp hpq).trans_eq (by rw [measure_univ])

/-- **The moment of an increasing limit**: if `f t` increases with `t`, a moment of `sup_t f t` is
the supremum of those of `f n` over the integers `n`. -/
theorem lintegral_iSup_rpow {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f : ℝ≥0 → Ω → ℝ≥0∞} (hf : ∀ t, Measurable (f t)) (hmono : ∀ ω, Monotone fun t ↦ f t ω)
    {q : ℝ} (hq : 0 < q) :
    ∫⁻ ω, (⨆ t, f t ω) ^ q ∂μ = ⨆ n : ℕ, ∫⁻ ω, f n ω ^ q ∂μ := by
  have h (ω : Ω) : (⨆ t, f t ω) ^ q = ⨆ n : ℕ, f n ω ^ q := by
    have h1 : ⨆ t, f t ω = ⨆ n : ℕ, f n ω :=
      le_antisymm (iSup_le fun t ↦ (exists_nat_ge t).elim fun n hn ↦
        (hmono ω hn).trans (le_iSup (fun n : ℕ ↦ f n ω) n)) (iSup_le fun n ↦ le_iSup (f · ω) _)
    rw [h1]
    exact (ENNReal.orderIsoRpow q hq).map_iSup _
  simp only [h]
  exact lintegral_iSup (fun n ↦ (hf n).pow_const q) fun m n hmn ω ↦
    ENNReal.rpow_le_rpow (hmono ω (Nat.cast_le.2 hmn)) hq.le

/-! ### A good-`λ` inequality bounds moments -/

/-- **A good-`λ` inequality bounds moments.** Let `f` and `g` be almost everywhere measurable with
values in `[0, ∞]`, on a finite measure space, and let `p > 0`. Suppose that for every `t > 0` the
measure of the event that `f > β t` and `g < δ t` is at most `ε` times the measure of the event that
`f ≥ t`, with `β ≥ 1`, `δ > 0` and `β^p ε ≤ 1/2`. Then the `p`-th moment of `f` is at most
`2 (β/δ)^p` times that of `g`. The moment of `f` is not assumed to be finite. -/
theorem lintegral_rpow_le_of_good_lambda {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {f g : Ω → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) {p : ℝ} (hp : 0 < p) {β δ ε : ℝ≥0}
    (hβ : 1 ≤ β) (hδ : 0 < δ) (hε : β ^ p * ε ≤ 2⁻¹)
    (h : ∀ t : ℝ≥0, 0 < t → μ {ω | β * t < f ω ∧ g ω < δ * t} ≤ ε * μ {ω | t ≤ f ω}) :
    ∫⁻ ω, f ω ^ p ∂μ ≤ 2 * ((β / δ) ^ p : ℝ≥0) * ∫⁻ ω, g ω ^ p ∂μ := by
  have hβ0 : (β : ℝ≥0∞) ≠ 0 := by simpa using (zero_lt_one.trans_le hβ).ne'
  have hδ0 : (δ : ℝ≥0∞) ≠ 0 := by simpa using hδ.ne'
  -- the moment of a function without the value `∞` as an integral over the levels
  have hcake {u : Ω → ℝ≥0∞} (hu : AEMeasurable u μ) (hut : ∀ ω, u ω ≠ ∞) :
      ∫⁻ ω, u ω ^ p ∂μ = ENNReal.ofReal p *
        ∫⁻ t in Ioi (0 : ℝ), μ {ω | ENNReal.ofReal t ≤ u ω} * ENNReal.ofReal (t ^ (p - 1)) ∧
      ∫⁻ ω, u ω ^ p ∂μ = ENNReal.ofReal p *
        ∫⁻ t in Ioi (0 : ℝ), μ {ω | ENNReal.ofReal t < u ω} * ENNReal.ofReal (t ^ (p - 1)) := by
    have h1 : ∫⁻ ω, u ω ^ p ∂μ = ∫⁻ ω, ENNReal.ofReal ((u ω).toReal ^ p) ∂μ :=
      lintegral_congr fun ω ↦ by
        rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le,
          ENNReal.ofReal_toReal (hut ω)]
    have h0 : 0 ≤ᵐ[μ] fun ω ↦ (u ω).toReal := ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg
    constructor
    · rw [h1, lintegral_rpow_eq_lintegral_meas_le_mul μ h0 hu.ennreal_toReal hp]
      simp only [ENNReal.ofReal_le_iff_le_toReal (hut _)]
    · rw [h1, lintegral_rpow_eq_lintegral_meas_lt_mul μ h0 hu.ennreal_toReal hp]
      congr 1
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      simp only [ENNReal.ofReal_lt_iff_lt_toReal (mem_Ioi.1 ht).le (hut _)]
  -- the bound for `f` cut off at the level `N`
  have hcut (N : ℕ) : ∫⁻ ω, min (f ω) N ^ p ∂μ
      ≤ 2 * ((β / δ) ^ p : ℝ≥0) * ∫⁻ ω, g ω ^ p ∂μ := by
    set F : Ω → ℝ≥0∞ := fun ω ↦ min (f ω) N with hFdef
    set G : Ω → ℝ≥0∞ := fun ω ↦ min (g ω) (δ * N) with hGdef
    have hFm : AEMeasurable F μ := hf.min aemeasurable_const
    have hGm : AEMeasurable G μ := hg.min aemeasurable_const
    have hFt (ω : Ω) : F ω ≠ ∞ := ((min_le_right _ _).trans_lt (ENNReal.natCast_lt_top N)).ne
    have hGt (ω : Ω) : G ω ≠ ∞ := ((min_le_right _ _).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.natCast_lt_top N))).ne
    have hlev (t : ℝ) (ht : 0 < t) : μ {ω | ENNReal.ofReal t < F ω / β}
        ≤ ε * μ {ω | ENNReal.ofReal t ≤ F ω} + μ {ω | ENNReal.ofReal t ≤ G ω / δ} := by
      set s : ℝ≥0 := t.toNNReal
      have hs : 0 < s := Real.toNNReal_pos.2 ht
      change μ {ω | (s : ℝ≥0∞) < F ω / β} ≤ ε * μ {ω | (s : ℝ≥0∞) ≤ F ω}
        + μ {ω | (s : ℝ≥0∞) ≤ G ω / δ}
      rcases le_or_gt (N : ℝ≥0∞) (β * s) with hN | hN
      · have he : {ω | (s : ℝ≥0∞) < F ω / β} = ∅ := by
          refine eq_empty_iff_forall_notMem.2 fun ω hω ↦ ?_
          have h2 : (s : ℝ≥0∞) * β < F ω :=
            (ENNReal.lt_div_iff_mul_lt (Or.inl hβ0) (Or.inl ENNReal.coe_ne_top)).1 hω
          exact absurd (h2.trans_le (min_le_right _ _)) (not_lt.2 (by rwa [mul_comm]))
        rw [he, measure_empty]
        exact zero_le
      · have hsN : (s : ℝ≥0∞) ≤ N := by
          refine le_trans ?_ hN.le
          calc (s : ℝ≥0∞) = (1 : ℝ≥0) * s := by simp
            _ ≤ β * s := by gcongr
        have h1 : {ω | (s : ℝ≥0∞) < F ω / β}
            ⊆ {ω | β * s < f ω ∧ g ω < δ * s} ∪ {ω | (s : ℝ≥0∞) ≤ G ω / δ} := by
          intro ω hω
          have h2 : (s : ℝ≥0∞) * β < F ω :=
            (ENNReal.lt_div_iff_mul_lt (Or.inl hβ0) (Or.inl ENNReal.coe_ne_top)).1 hω
          rcases lt_or_ge (g ω) (δ * s) with h3 | h3
          · exact Or.inl ⟨by rw [mul_comm]; exact h2.trans_le (min_le_left _ _), h3⟩
          · refine Or.inr ((ENNReal.le_div_iff_mul_le (Or.inl hδ0) (Or.inl ENNReal.coe_ne_top)).2
              (le_min (by rwa [mul_comm]) ?_))
            rw [mul_comm]
            gcongr
        have h2 : {ω | (s : ℝ≥0∞) ≤ f ω} = {ω | (s : ℝ≥0∞) ≤ F ω} := by
          ext ω
          exact ⟨fun h3 ↦ le_min h3 hsN, fun (h3 : (s : ℝ≥0∞) ≤ F ω) ↦ h3.trans (min_le_left _ _)⟩
        exact (measure_mono h1).trans ((measure_union_le _ _).trans
          (add_le_add_left ((h s hs).trans_eq (by rw [h2])) _))
    have hmeas (u : Ω → ℝ≥0∞) : Measurable fun t : ℝ ↦ μ {ω | ENNReal.ofReal t ≤ u ω} :=
      Antitone.measurable fun t t' htt' ↦
        measure_mono fun ω hω ↦ (ENNReal.ofReal_le_ofReal htt').trans hω
    have hw : Measurable fun t : ℝ ↦ ENNReal.ofReal (t ^ (p - 1)) := by fun_prop
    have hsum : ∫⁻ ω, (F ω / β) ^ p ∂μ ≤ ε * ∫⁻ ω, F ω ^ p ∂μ + ∫⁻ ω, (G ω / δ) ^ p ∂μ := by
      rw [(hcake (hFm.div_const _) fun ω ↦ (ENNReal.div_lt_top (hFt ω) hβ0).ne).2,
        (hcake hFm hFt).1,
        (hcake (hGm.div_const _) fun ω ↦ (ENNReal.div_lt_top (hGt ω) hδ0).ne).1,
        mul_left_comm, ← mul_add]
      refine mul_le_mul_right ?_ _
      have hm : Measurable fun t : ℝ ↦
        μ {ω | ENNReal.ofReal t ≤ F ω} * ENNReal.ofReal (t ^ (p - 1)) := (hmeas F).mul hw
      rw [← lintegral_const_mul _ hm, ← lintegral_add_left (hm.const_mul _)]
      refine setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun t ht ↦ ?_)
      rw [← mul_assoc, ← add_mul]
      exact mul_le_mul_left (hlev t ht) _
    have hdiv (u : Ω → ℝ≥0∞) (c : ℝ≥0) (hc : (c : ℝ≥0∞) ≠ 0) :
        ∫⁻ ω, u ω ^ p ∂μ = (c : ℝ≥0∞) ^ p * ∫⁻ ω, (u ω / c) ^ p ∂μ := by
      rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.coe_ne_top)]
      refine lintegral_congr fun ω ↦ ?_
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.mul_div_cancel hc ENNReal.coe_ne_top]
    have hfin : ∫⁻ ω, F ω ^ p ∂μ ≠ ∞ := by
      refine ((lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow (min_le_right (f ω) (N : ℝ≥0∞))
        hp.le).trans_lt ?_).ne
      rw [lintegral_const]
      exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp.le (ENNReal.natCast_ne_top N))
        (measure_lt_top _ _)
    have hbd : ∫⁻ ω, F ω ^ p ∂μ
        ≤ 2⁻¹ * ∫⁻ ω, F ω ^ p ∂μ + ((β / δ) ^ p : ℝ≥0) * ∫⁻ ω, G ω ^ p ∂μ := by
      have hc : ((β / δ) ^ p : ℝ≥0) * (δ : ℝ≥0∞) ^ p = (β : ℝ≥0∞) ^ p := by
        rw [← ENNReal.coe_rpow_of_nonneg _ hp.le, ← ENNReal.coe_rpow_of_nonneg _ hp.le,
          ← ENNReal.coe_mul, ← NNReal.mul_rpow, div_mul_cancel₀ _ hδ.ne']
      calc ∫⁻ ω, F ω ^ p ∂μ
        _ = (β : ℝ≥0∞) ^ p * ∫⁻ ω, (F ω / β) ^ p ∂μ := hdiv F β hβ0
        _ ≤ (β : ℝ≥0∞) ^ p * (ε * ∫⁻ ω, F ω ^ p ∂μ + ∫⁻ ω, (G ω / δ) ^ p ∂μ) := by gcongr
        _ = (β : ℝ≥0∞) ^ p * ε * ∫⁻ ω, F ω ^ p ∂μ
            + ((β / δ) ^ p : ℝ≥0) * ∫⁻ ω, G ω ^ p ∂μ := by
          rw [hdiv G δ hδ0, ← mul_assoc _ _ (∫⁻ ω, (G ω / δ) ^ p ∂μ), hc, mul_add, mul_assoc]
        _ ≤ _ := by
          gcongr
          rw [← ENNReal.coe_rpow_of_nonneg _ hp.le, ← ENNReal.coe_mul]
          calc ((β ^ p * ε : ℝ≥0) : ℝ≥0∞) ≤ ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.2 hε
            _ = 2⁻¹ := by simp
    have hhalf : 2⁻¹ * ∫⁻ ω, F ω ^ p ∂μ ≤ ((β / δ) ^ p : ℝ≥0) * ∫⁻ ω, G ω ^ p ∂μ := by
      have h1 : 2⁻¹ * ∫⁻ ω, F ω ^ p ∂μ ≠ ∞ := ENNReal.mul_ne_top (by simp) hfin
      refine (ENNReal.add_le_add_iff_left h1).1 (le_trans (le_of_eq ?_) hbd)
      rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
    calc ∫⁻ ω, F ω ^ p ∂μ = 2 * (2⁻¹ * ∫⁻ ω, F ω ^ p ∂μ) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
      _ ≤ 2 * (((β / δ) ^ p : ℝ≥0) * ∫⁻ ω, g ω ^ p ∂μ) :=
          mul_le_mul_right (hhalf.trans (mul_le_mul_right (lintegral_mono fun ω ↦
            ENNReal.rpow_le_rpow (min_le_left _ _) hp.le) _)) _
      _ = _ := (mul_assoc _ _ _).symm
  -- let the level tend to infinity
  have hlim : Tendsto (fun N : ℕ ↦ ∫⁻ ω, min (f ω) N ^ p ∂μ) atTop (𝓝 (∫⁻ ω, f ω ^ p ∂μ)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun N ↦ (hf.min aemeasurable_const).pow_const p)
      (ae_of_all _ fun ω N N' hN ↦ ENNReal.rpow_le_rpow
        (min_le_min le_rfl (Nat.cast_le.2 hN)) hp.le) (ae_of_all _ fun ω ↦ ?_)
    have h1 : Tendsto (fun N : ℕ ↦ min (f ω) (N : ℝ≥0∞)) atTop (𝓝 (min (f ω) ∞)) :=
      tendsto_const_nhds.min ENNReal.tendsto_nat_nhds_top
    rw [min_eq_left le_top] at h1
    exact (ENNReal.continuous_rpow_const.tendsto _).comp h1
  exact le_of_tendsto' hlim hcut

end MathFinLib
