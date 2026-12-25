/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Martingales.DoobLp
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Doob's maximal inequality at the exponent one

Doob's inequality in `Lᵖ` bounds the `p`-th moment of a maximum with the constant `(p / (p - 1))^p`,
which is infinite at `p = 1` (`Probability/Martingales/DoobLp`). The mean of the maximum needs a
little more than the mean of the terminal value. For a nonnegative submartingale `Y` with
right-continuous paths and every time `T`

`E sup_{t ≤ T} Y_t ≤ e / (e - 1) (P(Ω) + E Y_T log⁺ Y_T)`,

on a finite measure space. The inequality is stated in `ℝ≥0∞`, so it needs no integrability
hypothesis and allows an infinite right side. For a martingale with values in a Banach space it
holds with `Y = ‖X‖`. Martingales with such a terminal value therefore have an integrable maximum.

The proof is the classical one. The weak-type inequality `t P(h ≥ t) ≤ ∫_{h ≥ t} f`, divided by `t`
and integrated over the levels `t ≥ 1`, gives `E h ≤ P(Ω) + E f log⁺ h` for a bounded `h`. Then
`a log⁺ b ≤ a log⁺ a + b / e`, and the term `E h / e` is moved to the left. A truncation removes the
bound on `h`.

## Main results

* `Real.mul_posLog_le`: `a log⁺ b ≤ a log⁺ a + b / e` for nonnegative `a` and `b`.
* `MeasureTheory.lintegral_le_posLog_of_weak_type`: a weak-type inequality bounds a mean.
* `MeasureTheory.Submartingale.lintegral_iSup_le_posLog_le`,
  `MeasureTheory.Martingale.lintegral_iSup_le_posLog_le`: the maximal inequality.

## References

* [J. L. Doob, *Stochastic Processes*][Doob1953], Chapter VII
* [D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*][RevuzYor], Chapter II

## Tags

Doob's maximal inequality, L log L, submartingale, martingale, integrable maximum, Hardy space,
MSC 60G44, MSC 60G42, MSC 60E15
-/

@[expose] public section

open Filter Function ProbabilityTheory Real
open scoped ENNReal NNReal

/-- For nonnegative `a` and `b`, `a log⁺ b ≤ a log⁺ a + b / e`. -/
theorem Real.mul_posLog_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * log⁺ b ≤ a * log⁺ a + b / exp 1 := by
  rcases le_or_gt b a with hba | hab
  · exact (mul_le_mul_of_nonneg_left (posLog_le_posLog (by linarith) hba) ha).trans
      (le_add_of_nonneg_right (by positivity))
  rcases ha.eq_or_lt with rfl | ha
  · simp only [zero_mul, zero_add]
    positivity
  have hb : 0 < b := ha.trans hab
  rcases le_or_gt b 1 with h1 | h1
  · rw [posLog_eq_zero_iff _ |>.2 (by rwa [abs_of_pos hb]), mul_zero]
    have := posLog_nonneg (x := a)
    positivity
  have h2 : log (b / a / exp 1) ≤ b / a / exp 1 - 1 := log_le_sub_one_of_pos (by positivity)
  rw [log_div (by positivity) (exp_ne_zero 1), log_exp, log_div hb.ne' ha.ne'] at h2
  have h3 : a * (log b - log a) ≤ b / exp 1 := by
    refine (mul_le_mul_of_nonneg_left (by linarith) ha.le).trans_eq (b := a * (b / a / exp 1)) ?_
    field_simp
  rw [posLog_eq_log (by rw [abs_of_pos hb]; exact h1.le)]
  have h4 : a * log a ≤ a * log⁺ a := mul_le_mul_of_nonneg_left (le_max_right 0 _) ha.le
  linarith

namespace MeasureTheory

/-- **Weak type gives a mean**: if `t · P(t ≤ h) ≤ ∫_{t ≤ h} f` for every `t ≥ 1`, then
`∫ h ≤ e / (e - 1) (P(Ω) + ∫ f log⁺ f)`. This is the step from Doob's maximal inequality to the
bound of the mean of a maximum. Neither side is assumed to be finite. -/
theorem lintegral_le_posLog_of_weak_type {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} {h : Ω → ℝ≥0∞} (hf : Measurable f) (hh : Measurable h)
    (hf0 : 0 ≤ f)
    (hweak : ∀ t : ℝ≥0, 1 ≤ t →
      t * P {ω | t ≤ h ω} ≤ ∫⁻ ω in {ω | t ≤ h ω}, ENNReal.ofReal (f ω) ∂P) :
    ∫⁻ ω, h ω ∂P ≤ ENNReal.ofReal (exp 1 / (exp 1 - 1)) *
      (P Set.univ + ∫⁻ ω, ENNReal.ofReal (f ω * log⁺ (f ω)) ∂P) := by
  set B := ∫⁻ ω, ENNReal.ofReal (f ω * log⁺ (f ω)) ∂P
  have he : 0 < exp 1 - 1 := sub_pos.2 (one_lt_exp_iff.2 one_pos)
  -- it is enough to bound the truncations
  suffices hN : ∀ N : ℕ, ∫⁻ ω, min (h ω) N ∂P
      ≤ ENNReal.ofReal (exp 1 / (exp 1 - 1)) * (P Set.univ + B) by
    have h1 : ∫⁻ ω, h ω ∂P = ⨆ N : ℕ, ∫⁻ ω, min (h ω) N ∂P := by
      rw [← lintegral_iSup (fun N ↦ hh.min measurable_const)
        fun N M hNM ω ↦ min_le_min le_rfl (Nat.cast_le.2 hNM)]
      exact lintegral_congr fun ω ↦ by rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
    exact h1 ▸ iSup_le hN
  intro N
  set A := ∫⁻ ω, min (h ω) N ∂P
  have hA : A ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _, N ∂P) ?_ (lintegral_mono fun ω ↦ min_le_right _ _)
    rw [lintegral_const]
    finiteness
  let k (ω : Ω) : ℝ := (min (h ω) N).toReal
  have hk (ω : Ω) : ENNReal.ofReal (k ω) = min (h ω) N :=
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) (min_le_right _ _))
  have hkm : Measurable k := (hh.min measurable_const).ennreal_toReal
  let u (ω : Ω) : ℝ := max (k ω - 1) 0
  have hum : Measurable u := (hkm.sub_const 1).max measurable_const
  have hu0 (ω : Ω) : 0 ≤ u ω := le_max_right _ _
  -- the layer cake above the level one, for `P` and for the measure with density `f`
  have h1 : ∫⁻ ω, ENNReal.ofReal (u ω) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (f ω) * ENNReal.ofReal (log⁺ (k ω)) ∂P := by
    let ν : Measure Ω := P.withDensity fun ω ↦ ENNReal.ofReal (f ω)
    have hlog (ω : Ω) : ∫ s in 0..u ω, (1 + s)⁻¹ = log⁺ (k ω) := by
      have h : ∫ s in 0..u ω, (1 + s)⁻¹ = ∫ s in (1 + 0)..(1 + u ω), s⁻¹ :=
        intervalIntegral.integral_comp_add_left (fun s ↦ s⁻¹) 1
      rw [h, add_zero, integral_inv_of_pos one_pos (by linarith [hu0 ω]), div_one,
        posLog_eq_log_max_one ENNReal.toReal_nonneg]
      congr 1
      rw [← max_add_add_left, add_sub_cancel, add_zero, max_comm]
    rw [lintegral_eq_lintegral_meas_le P (ae_of_all _ hu0) hum.aemeasurable]
    calc ∫⁻ t in Set.Ioi 0, P {ω | t ≤ u ω}
      _ ≤ ∫⁻ t in Set.Ioi 0, ν {ω | t ≤ u ω} * ENNReal.ofReal (1 + t)⁻¹ := by
        refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
        have ht1 : 0 < 1 + t := by linarith
        rw [withDensity_apply _ (measurableSet_le measurable_const hum),
          ENNReal.ofReal_inv_of_pos ht1,
          ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inl (by simpa using ht1))
            (.inl ENNReal.ofReal_ne_top), mul_comm]
        have hset : {ω | t ≤ u ω} = {ω | 1 + t ≤ k ω} := by
          ext ω
          simp only [Set.mem_ofPred_eq, u, le_max_iff, ht.not_ge, or_false, le_sub_iff_add_le']
        rw [hset]
        rcases le_or_gt (1 + t) N with htN | htN
        · have hset' : {ω | 1 + t ≤ k ω} = {ω | ((1 + t).toNNReal : ℝ≥0∞) ≤ h ω} := by
            ext ω
            change 1 + t ≤ k ω ↔ ENNReal.ofReal (1 + t) ≤ h ω
            rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, hk ω, le_min_iff,
              and_iff_left (by simpa using ENNReal.ofReal_le_ofReal htN)]
          rw [hset']
          exact hweak _ (Real.one_le_toNNReal.2 (by linarith))
        · have hset' : {ω | 1 + t ≤ k ω} = ∅ := by
            refine Set.eq_empty_of_forall_notMem fun ω (hω : 1 + t ≤ k ω) ↦ ?_
            have := ENNReal.toReal_mono (ENNReal.natCast_ne_top N) (min_le_right (h ω) N)
            rw [ENNReal.toReal_natCast] at this
            exact (htN.trans_le (hω.trans this)).false
          simp [hset']
      _ = ∫⁻ ω, ENNReal.ofReal (∫ s in 0..u ω, (1 + s)⁻¹) ∂ν := by
        refine (lintegral_comp_eq_lintegral_meas_le_mul ν (ae_of_all _ hu0) hum.aemeasurable
          (fun t ht ↦ ContinuousOn.intervalIntegrable ?_) ?_).symm
        · rw [Set.uIcc_of_le ht.le]
          exact (continuousOn_const.add continuousOn_id).inv₀ fun s hs ↦
            (add_pos_of_pos_of_nonneg one_pos hs.1).ne'
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
          positivity
      _ = _ := by
        simp only [hlog]
        exact lintegral_withDensity_eq_lintegral_mul _ hf.ennreal_ofReal
          (continuous_posLog.measurable.comp hkm).ennreal_ofReal
  have h2 : A ≤ P Set.univ + (B + ENNReal.ofReal (exp 1)⁻¹ * A) := by
    calc A ≤ ∫⁻ ω, 1 + ENNReal.ofReal (u ω) ∂P := by
          refine lintegral_mono fun ω ↦ ?_
          rw [← hk ω, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (hu0 ω)]
          exact ENNReal.ofReal_le_ofReal (by linarith [le_max_left (k ω - 1) 0])
      _ = P Set.univ + ∫⁻ ω, ENNReal.ofReal (u ω) ∂P := by
          rw [lintegral_add_left measurable_const, lintegral_const, one_mul]
      _ ≤ P Set.univ + ∫⁻ ω, (ENNReal.ofReal (f ω * log⁺ (f ω))
            + ENNReal.ofReal (exp 1)⁻¹ * min (h ω) N) ∂P := by
          refine add_le_add le_rfl (h1.trans (lintegral_mono fun ω ↦ ?_))
          rw [← hk ω, ← ENNReal.ofReal_mul (hf0 ω), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (mul_nonneg (hf0 ω) posLog_nonneg)
              (mul_nonneg (by positivity) ENNReal.toReal_nonneg)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_comm (exp 1)⁻¹, ← div_eq_mul_inv]
          exact mul_posLog_le (hf0 ω) ENNReal.toReal_nonneg
      _ = _ := by
          rw [lintegral_add_left (f := fun ω ↦ ENNReal.ofReal (f ω * log⁺ (f ω)))
            (hf.mul (continuous_posLog.measurable.comp hf)).ennreal_ofReal,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  -- solve for `A`
  rcases eq_or_ne B ∞ with hB | hB
  · rw [hB, add_top, ENNReal.mul_top (by simpa using div_pos (exp_pos 1) he)]
    exact le_top
  have hK : P Set.univ + B ≠ ∞ := by finiteness
  rw [← add_assoc] at h2
  have h3 := ENNReal.toReal_mono (by finiteness) h2
  rw [ENNReal.toReal_add hK (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)] at h3
  rw [← ENNReal.ofReal_toReal hA, ← ENNReal.ofReal_toReal hK, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ he]
  have h4 := mul_le_mul_of_nonneg_left h3 (exp_pos 1).le
  rw [mul_add, mul_inv_cancel_left₀ (exp_ne_zero 1)] at h4
  linarith

variable {ι Ω : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [IsFiniteMeasure P] {Y : ι → Ω → ℝ}

/-- **Doob's maximal inequality at the exponent one** for a nonnegative submartingale with
right-continuous paths, up to a time `T`:
`∫⁻ ⨆_{t ≤ T} Y_t ≤ e / (e - 1) (P(Ω) + ∫⁻ Y_T log⁺ Y_T)`. -/
theorem Submartingale.lintegral_iSup_le_posLog_le (hsub : Submartingale Y 𝓕 P) (hnonneg : 0 ≤ Y)
    (T : ι) (hY_cont : ∀ ω, IsRightContinuous (Y · ω)) :
    ∫⁻ ω, ⨆ t ≤ T, ENNReal.ofReal (Y t ω) ∂P ≤ ENNReal.ofReal (exp 1 / (exp 1 - 1)) *
      (P Set.univ + ∫⁻ ω, ENNReal.ofReal (Y T ω * log⁺ (Y T ω)) ∂P) := by
  have hYm (t : ι) : Measurable (Y t) := ((hsub.stronglyMeasurable t).mono (𝓕.le t)).measurable
  refine lintegral_le_posLog_of_weak_type (hYm T) (measurable_iSup_le_of_isRightContinuous
    (fun ω ↦ (hY_cont ω).continuous_comp ENNReal.continuous_ofReal)
    (fun t ↦ (hYm t).ennreal_ofReal) T) (hnonneg T) fun ε _ ↦ ?_
  have h := ENNReal.ofReal_le_ofReal (maximal_ineq_ennreal hsub hnonneg ε T hY_cont)
  simp only [iSup_subtype, Set.mem_Iic] at h
  rwa [ENNReal.ofReal_mul (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _), ofReal_integral_eq_lintegral_ofReal
      (hsub.integrable T).restrict (Eventually.of_forall fun ω ↦ hnonneg T ω)] at h

/-- **Doob's maximal inequality at the exponent one for a martingale** with right-continuous paths
in a Banach space, up to a time `T`:
`∫⁻ ⨆_{t ≤ T} ‖X_t‖ ≤ e / (e - 1) (P(Ω) + ∫⁻ ‖X_T‖ log⁺ ‖X_T‖)`. -/
theorem Martingale.lintegral_iSup_le_posLog_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {X : ι → Ω → E} (hmar : Martingale X 𝓕 P) (T : ι)
    (hX_cont : ∀ ω, IsRightContinuous (X · ω)) :
    ∫⁻ ω, ⨆ t ≤ T, ‖X t ω‖ₑ ∂P ≤ ENNReal.ofReal (exp 1 / (exp 1 - 1)) *
      (P Set.univ + ∫⁻ ω, ENNReal.ofReal (‖X T ω‖ * log⁺ ‖X T ω‖) ∂P) := by
  simpa only [ofReal_norm] using hmar.submartingale_norm.lintegral_iSup_le_posLog_le
    (fun _ _ ↦ norm_nonneg _) T fun ω ↦ (hX_cont ω).continuous_comp continuous_norm

end MeasureTheory
