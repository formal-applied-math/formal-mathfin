/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon, Raphael Coelho
-/
module

public import MathFinLib.Init
public import BrownianMotion.StochasticIntegral.DoobLp
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Doob's Lᵖ maximal inequality for right-continuous submartingales

Let `p > 1` and let `Y` be a non-negative submartingale with right-continuous paths, indexed by a
second-countable linear order such as `ℕ`, `ℝ≥0` or `ℝ`. Then
`∫⁻ (⨆_{t ≤ T} Y_t)^p ≤ (p / (p - 1))^p ∫⁻ Y_T^p` for every time `T`, and over all times
`∫⁻ (⨆_t Y_t)^p ≤ (p / (p - 1))^p ⨆_t ∫⁻ Y_t^p`. Both are stated in `ℝ≥0∞`, so they need no
integrability hypothesis and allow an infinite right side.

The weak-type inequality `ε P(⨆_{t ≤ T} Y_t ≥ ε) ≤ ∫_{⨆_{t ≤ T} Y_t ≥ ε} Y_T` is BrownianMotion's
`maximal_ineq_ennreal`. The passage from weak type to strong type `p` is
`lintegral_rpow_le_of_weak_of_bounded`: layer cake, Tonelli, then Hölder with the conjugate
exponent `p / (p - 1)`, for a bounded function. Truncating the supremum at `N` and letting
`N → ∞` removes the bound. The supremum over all times is reached through a countable cofinal set
of times.

For a martingale `X` with values in a Banach space, `‖X‖` is such a submartingale. This gives the
two statements that BrownianMotion's `StochasticIntegral/DoobLp` states and leaves `sorry` at the
pinned commit, `integral_iSup_le_norm_rpow_le` and `integral_iSup_norm_rpow_le`. Here they are
`Martingale.lintegral_iSup_le_enorm_rpow_le` and `Martingale.lintegral_iSup_enorm_rpow_le`.
Discrete-time Doob, `maximal_ineq_Lp` in `Probability/Discrete/DoobLpMaximalInequality`, is the
case `ι = ℕ`.

## Main results

* `MeasureTheory.lintegral_rpow_le_of_weak_of_bounded`: for a bounded non-negative function, weak
  type implies strong type `p` with constant `(p / (p - 1))^p`.
* `MeasureTheory.Submartingale.lintegral_iSup_le_rpow_le`: Doob's Lᵖ inequality up to a time `T`.
* `MeasureTheory.Submartingale.lintegral_iSup_rpow_le`: the same, over all times.
* `MeasureTheory.Martingale.lintegral_iSup_le_enorm_rpow_le`,
  `MeasureTheory.Martingale.lintegral_iSup_enorm_rpow_le`: the martingale forms, with the
  statements of BrownianMotion's `integral_iSup_le_norm_rpow_le` and `integral_iSup_norm_rpow_le`.

## Source

The proof is Anoop R. Menon's. He wrote it for MindFormal (v1.0.0, commit `f21542b`, file
`vendor/BrownianMotion/StochasticIntegral/DoobLp.lean`, Apache-2.0), where it proves Rémy Degenne
and Thomas Zhu's two statements in BrownianMotion's `DoobLp` without changing them. Changes in this
port: the inequalities are stated for non-negative right-continuous submartingales, with the
martingale statements as corollaries; the measurability lemma is stated for any right-continuous
family in `ℝ≥0∞`; the names live in `MeasureTheory`, because BrownianMotion's own names belong to
its sorried declarations. When BrownianMotion proves its two statements, the martingale
corollaries here go and their callers move to BrownianMotion's names.

## References

* [I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Theorem 1.3.8 (iv)

## Tags

Doob maximal inequality, Doob Lp inequality, right-continuous submartingale, running supremum,
layer cake, weak type, Hölder inequality, MSC 60G44, MSC 60G42
-/

@[expose] public section

open Filter Function ProbabilityTheory
open scoped ENNReal NNReal

namespace MeasureTheory

/-- `∫⁻ t in (0, a], t ^ (p - 2) = a ^ (p - 1) / (p - 1)` for `p > 1`, as a lower integral. -/
lemma lintegral_Ioc_rpow_sub_two {p : ℝ} (hp : 1 < p) {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ t in Set.Ioc 0 a, ENNReal.ofReal (t ^ (p - 2)) = ENNReal.ofReal (a ^ (p - 1) / (p - 1)) := by
  have hr : -1 < p - 2 := by linarith
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha).1
      (intervalIntegral.intervalIntegrable_rpow' hr))
    ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht ↦
      Real.rpow_nonneg ht.1.le _)),
    ← intervalIntegral.integral_of_le ha, integral_rpow (Or.inl hr),
    show p - 2 + 1 = p - 1 by ring, Real.zero_rpow (by linarith : p - 1 ≠ 0), sub_zero]

/-- **Weak type implies strong type `p`**, for a bounded function: if
`t · P(t ≤ h) ≤ ∫_{t ≤ h} f` for every `t > 0`, then `∫ h ^ p ≤ (p / (p - 1)) ^ p ∫ f ^ p`.
This is the step from Doob's maximal inequality to Doob's Lᵖ inequality. -/
lemma lintegral_rpow_le_of_weak_of_bounded {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {f h : Ω → ℝ} (hf : Measurable f) (hh : Measurable h) (hf0 : 0 ≤ f)
    (hh0 : 0 ≤ h) {N : ℝ} (hhN : ∀ ω, h ω ≤ N)
    (hweak : ∀ t : ℝ, 0 < t →
      ENNReal.ofReal t * P {ω | t ≤ h ω} ≤ ∫⁻ ω in {ω | t ≤ h ω}, ENNReal.ofReal (f ω) ∂P)
    {p : ℝ} (hp : 1 < p) :
    ∫⁻ ω, ENNReal.ofReal (h ω ^ p) ∂P
      ≤ ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ ω, ENNReal.ofReal (f ω ^ p) ∂P := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  set A := ∫⁻ ω, ENNReal.ofReal (h ω ^ p) ∂P with hA
  set B := ∫⁻ ω, ENNReal.ofReal (f ω ^ p) ∂P
  have hA_top : A ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _, ENNReal.ofReal (N ^ p) ∂P) ?_ ?_
    · rw [lintegral_const]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    · exact lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow (hh0 ω) (hhN ω) hp0.le)
  -- the layer cake, the weak inequality, and Tonelli
  have hjoint : Measurable (uncurry fun (t : ℝ) (ω : Ω) ↦
      ENNReal.ofReal (t ^ (p - 2)) * (if t ≤ h ω then ENNReal.ofReal (f ω) else 0)) :=
    (ENNReal.measurable_ofReal.comp (measurable_fst.pow_const (p - 2))).mul
      (Measurable.ite (measurableSet_le measurable_fst (hh.comp measurable_snd))
        (ENNReal.measurable_ofReal.comp (hf.comp measurable_snd)) measurable_const)
  have inner (ω : Ω) : ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (t ^ (p - 2)) *
      (if t ≤ h ω then ENNReal.ofReal (f ω) else 0)
        = ENNReal.ofReal (f ω) * ENNReal.ofReal (h ω ^ (p - 1) / (p - 1)) := by
    have : (fun t : ℝ ↦ ENNReal.ofReal (t ^ (p - 2)) *
        (if t ≤ h ω then ENNReal.ofReal (f ω) else 0))
        = fun t ↦ ENNReal.ofReal (f ω) * (Set.Iic (h ω)).indicator
            (fun t ↦ ENNReal.ofReal (t ^ (p - 2))) t := by
      ext t
      by_cases ht : t ≤ h ω <;> simp [ht, mul_comm]
    rw [this, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      Set.Iic_inter_Ioi, lintegral_Ioc_rpow_sub_two hp (hh0 ω)]
  have key : A ≤ ENNReal.ofReal (p / (p - 1)) *
      ∫⁻ ω, ENNReal.ofReal (f ω) * ENNReal.ofReal (h ω ^ (p - 1)) ∂P := by
    rw [hA, lintegral_rpow_eq_lintegral_meas_le_mul P (Eventually.of_forall hh0) hh.aemeasurable
      hp0]
    calc ENNReal.ofReal p * ∫⁻ t in Set.Ioi 0, P {a | t ≤ h a} * ENNReal.ofReal (t ^ (p - 1))
        ≤ ENNReal.ofReal p * ∫⁻ t in Set.Ioi 0, ∫⁻ ω, ENNReal.ofReal (t ^ (p - 2)) *
            (if t ≤ h ω then ENNReal.ofReal (f ω) else 0) ∂P := by
          gcongr 1
          refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
          have ht' : (0 : ℝ) < t := ht
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          have hset : (fun ω ↦ if t ≤ h ω then ENNReal.ofReal (f ω) else 0)
              = {ω | t ≤ h ω}.indicator fun ω ↦ ENNReal.ofReal (f ω) := by
            ext ω; simp [Set.indicator_apply]
          rw [hset, lintegral_indicator (measurableSet_le measurable_const hh),
            show t ^ (p - 1) = t ^ (p - 2) * t by
              rw [← Real.rpow_add_one ht'.ne']; ring_nf,
            ENNReal.ofReal_mul (Real.rpow_nonneg ht'.le _)]
          calc P {a | t ≤ h a} * (ENNReal.ofReal (t ^ (p - 2)) * ENNReal.ofReal t)
              = ENNReal.ofReal (t ^ (p - 2)) * (ENNReal.ofReal t * P {a | t ≤ h a}) := by ring
            _ ≤ _ := by gcongr; exact hweak t ht'
      _ = ENNReal.ofReal p * ∫⁻ ω, ENNReal.ofReal (f ω) *
            ENNReal.ofReal (h ω ^ (p - 1) / (p - 1)) ∂P := by
          rw [lintegral_lintegral_swap hjoint.aemeasurable]
          simp_rw [inner]
      _ = _ := by
          have (ω : Ω) : ENNReal.ofReal (f ω) * ENNReal.ofReal (h ω ^ (p - 1) / (p - 1))
              = ENNReal.ofReal (f ω) * ENNReal.ofReal (h ω ^ (p - 1)) *
                  ENNReal.ofReal (p - 1)⁻¹ := by
            rw [div_eq_mul_inv, ENNReal.ofReal_mul (Real.rpow_nonneg (hh0 ω) _), mul_assoc]
          simp_rw [this]
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, div_eq_mul_inv,
            ENNReal.ofReal_mul hp0.le]
          ring
  -- Hölder with the conjugate exponent `p / (p - 1)`
  have hq := Real.HolderConjugate.conjExponent hp
  have hqv : p.conjExponent = p / (p - 1) := rfl
  have holder : ∫⁻ ω, ENNReal.ofReal (f ω) * ENNReal.ofReal (h ω ^ (p - 1)) ∂P ≤
      (∫⁻ ω, ENNReal.ofReal (f ω) ^ p ∂P) ^ (1 / p) *
        (∫⁻ ω, ENNReal.ofReal (h ω ^ (p - 1)) ^ p.conjExponent ∂P) ^ (1 / p.conjExponent) :=
    ENNReal.lintegral_mul_le_Lp_mul_Lq P hq (f := fun ω ↦ ENNReal.ofReal (f ω))
      (g := fun ω ↦ ENNReal.ofReal (h ω ^ (p - 1)))
      (ENNReal.measurable_ofReal.comp hf).aemeasurable
      (ENNReal.measurable_ofReal.comp (hh.pow_const (p - 1))).aemeasurable
  have hF : ∫⁻ ω, ENNReal.ofReal (f ω) ^ p ∂P = B :=
    lintegral_congr fun ω ↦ ENNReal.ofReal_rpow_of_nonneg (hf0 ω) hp0.le
  have hG : ∫⁻ ω, ENNReal.ofReal (h ω ^ (p - 1)) ^ p.conjExponent ∂P = A := by
    refine lintegral_congr fun ω ↦ ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hh0 ω) _) (by rw [hqv]; positivity),
      ← Real.rpow_mul (hh0 ω), hqv, show (p - 1) * (p / (p - 1)) = p by field_simp]
  rw [hF, hG] at holder
  have hmain : A ≤ ENNReal.ofReal (p / (p - 1)) * (B ^ (1 / p) * A ^ (1 / p.conjExponent)) :=
    key.trans (mul_le_mul' le_rfl holder)
  rcases eq_or_ne A 0 with h0 | h0
  · rw [h0]; exact zero_le
  have hsplit : A = A ^ (1 / p) * A ^ (1 / p.conjExponent) := by
    rw [← ENNReal.rpow_add _ _ h0 hA_top, hq.one_div_add_one_div, one_div_one, ENNReal.rpow_one]
  have hApos : A ^ (1 / p.conjExponent) ≠ 0 :=
    (ENNReal.rpow_pos (pos_iff_ne_zero.2 h0) hA_top).ne'
  have hAfin : A ^ (1 / p.conjExponent) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by rw [hqv]; positivity) hA_top
  have h1 : A ^ (1 / p) ≤ ENNReal.ofReal (p / (p - 1)) * B ^ (1 / p) := by
    rw [← ENNReal.mul_le_mul_iff_left hApos hAfin, ← hsplit, mul_assoc]; exact hmain
  calc A = (A ^ (1 / p)) ^ p := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    _ ≤ (ENNReal.ofReal (p / (p - 1)) * B ^ (1 / p)) ^ p := ENNReal.rpow_le_rpow h1 hp0.le
    _ = ENNReal.ofReal ((p / (p - 1)) ^ p) * B := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
        ENNReal.rpow_one, ENNReal.ofReal_rpow_of_nonneg (div_pos hp0 hp1).le hp0.le]

variable {ι Ω : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}

/-- The running supremum up to `T` of a family of measurable functions with right-continuous
paths is measurable. -/
lemma measurable_iSup_le_of_isRightContinuous {f : ι → Ω → ℝ≥0∞}
    (hf_cont : ∀ ω, IsRightContinuous (f · ω)) (hf : ∀ t, Measurable (f t)) (T : ι) :
    Measurable fun ω ↦ ⨆ t ≤ T, f t ω := by
  have heq : (fun ω ↦ ⨆ t ≤ T, f t ω) = ⨆ t, fun ω ↦ f (min t T) ω := by
    ext ω
    rw [iSup_apply]
    refine le_antisymm (iSup₂_le fun t ht ↦ ?_) (iSup_le fun t ↦ ?_)
    · exact le_iSup_of_le t (by rw [min_eq_left ht])
    · exact le_iSup₂_of_le (min t T) (min_le_right _ _) le_rfl
  rw [heq]
  exact measurable_iSup_of_rightContinuous (fun ω ↦ (hf_cont ω).comp_of_monotone_of_continuous
    (monotone_id.min monotone_const) (continuous_id.min continuous_const)) fun t ↦ hf _

variable [IsFiniteMeasure P] {Y : ι → Ω → ℝ}

/-- **Doob's Lᵖ maximal inequality** for a non-negative submartingale with right-continuous
paths, up to a time `T`: `∫⁻ (⨆_{t ≤ T} Y_t)^p ≤ (p / (p - 1))^p ∫⁻ Y_T^p` for `p > 1`. -/
theorem Submartingale.lintegral_iSup_le_rpow_le (hsub : Submartingale Y 𝓕 P) (hnonneg : 0 ≤ Y)
    (T : ι) (hY_cont : ∀ ω, IsRightContinuous (Y · ω)) {p : ℝ} (hp : 1 < p) :
    ∫⁻ ω, (⨆ t ≤ T, ENNReal.ofReal (Y t ω)) ^ p ∂P ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ ω, ENNReal.ofReal (Y T ω) ^ p ∂P := by
  have hp0 : 0 < p := by linarith
  set S : Ω → ℝ≥0∞ := fun ω ↦ ⨆ t ≤ T, ENNReal.ofReal (Y t ω) with hS
  have hYm (t : ι) : Measurable (Y t) := ((hsub.stronglyMeasurable t).mono (𝓕.le t)).measurable
  have hSm : Measurable S := measurable_iSup_le_of_isRightContinuous
    (fun ω ↦ (hY_cont ω).continuous_comp ENNReal.continuous_ofReal)
    (fun t ↦ (hYm t).ennreal_ofReal) T
  -- the weak-type inequality for the running supremum, in `ℝ≥0∞`
  have hweakS (ε : ℝ≥0) : (ε : ℝ≥0∞) * P {ω | (ε : ℝ≥0∞) ≤ S ω}
      ≤ ∫⁻ ω in {ω | (ε : ℝ≥0∞) ≤ S ω}, ENNReal.ofReal (Y T ω) ∂P := by
    have hset : {ω | (ε : ℝ≥0∞) ≤ ⨆ i : Set.Iic T, ENNReal.ofReal (Y i ω)}
        = {ω | (ε : ℝ≥0∞) ≤ S ω} := by
      ext ω; simp only [Set.mem_ofPred_eq, hS, iSup_subtype, Set.mem_Iic]
    have h := maximal_ineq_ennreal hsub hnonneg ε T hY_cont
    rw [hset] at h
    have h' := ENNReal.ofReal_le_ofReal h
    rwa [ENNReal.ofReal_mul (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _), ofReal_integral_eq_lintegral_ofReal
        (hsub.integrable T).restrict (Eventually.of_forall fun ω ↦ hnonneg T ω)] at h'
  -- truncate at `N`, apply the bounded step, and let `N → ∞`
  have hN (N : ℕ) : ∫⁻ ω, (min (S ω) N) ^ p ∂P
      ≤ ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ ω, ENNReal.ofReal (Y T ω) ^ p ∂P := by
    have hmin_ne (ω : Ω) : min (S ω) N ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) (min_le_right _ _)
    have hbound (ω : Ω) : (min (S ω) N).toReal ≤ N :=
      ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg N)
        (by rw [ENNReal.ofReal_natCast]; exact min_le_right _ _)
    have hweak (t : ℝ) (ht : 0 < t) : ENNReal.ofReal t * P {ω | t ≤ (min (S ω) N).toReal}
        ≤ ∫⁻ ω in {ω | t ≤ (min (S ω) N).toReal}, ENNReal.ofReal (Y T ω) ∂P := by
      rcases le_or_gt t N with htN | htN
      · have hset : {ω | t ≤ (min (S ω) N).toReal}
            = {ω | ((t.toNNReal : ℝ≥0) : ℝ≥0∞) ≤ S ω} := by
          ext ω
          simp only [Set.mem_ofPred_eq]
          rw [← ENNReal.ofReal_le_iff_le_toReal (hmin_ne ω), le_min_iff]
          have : ENNReal.ofReal t ≤ N := by
            rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal htN
          simp only [this, and_true]
          rfl
        rw [hset]
        exact hweakS t.toNNReal
      · have hset : {ω | t ≤ (min (S ω) N).toReal} = ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
          exact (hbound ω).trans_lt htN
        simp [hset]
    have key := lintegral_rpow_le_of_weak_of_bounded (P := P) (f := Y T)
      (h := fun ω ↦ (min (S ω) N).toReal) (hYm T) (hSm.min measurable_const).ennreal_toReal
      (hnonneg T) (fun ω ↦ ENNReal.toReal_nonneg) hbound hweak hp
    have e1 : ∫⁻ ω, (min (S ω) N) ^ p ∂P = ∫⁻ ω, ENNReal.ofReal ((min (S ω) N).toReal ^ p) ∂P :=
      lintegral_congr fun ω ↦ by
        rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le,
          ENNReal.ofReal_toReal (hmin_ne ω)]
    have e2 : ∫⁻ ω, ENNReal.ofReal (Y T ω) ^ p ∂P = ∫⁻ ω, ENNReal.ofReal (Y T ω ^ p) ∂P :=
      lintegral_congr fun ω ↦ ENNReal.ofReal_rpow_of_nonneg (hnonneg T ω) hp0.le
    rw [e1, e2]
    exact key
  have hlim : ∫⁻ ω, S ω ^ p ∂P = ⨆ N : ℕ, ∫⁻ ω, (min (S ω) N) ^ p ∂P := by
    have h := lintegral_iSup (μ := P) (f := fun (N : ℕ) ω ↦ (min (S ω) N) ^ p)
      (fun N ↦ (hSm.min measurable_const).pow_const p)
      (fun N M hNM ω ↦ ENNReal.rpow_le_rpow (min_le_min le_rfl (Nat.cast_le.2 hNM)) hp0.le)
    beta_reduce at h
    rw [← h]
    refine lintegral_congr fun ω ↦ ?_
    have hsup : ⨆ N : ℕ, min (S ω) (N : ℝ≥0∞) = S ω := by
      rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
    rw [← Monotone.map_iSup_of_continuousAt (f := fun x : ℝ≥0∞ ↦ x ^ p)
      (g := fun N : ℕ ↦ min (S ω) (N : ℝ≥0∞)) ENNReal.continuous_rpow_const.continuousAt
      (ENNReal.monotone_rpow_of_nonneg hp0.le) (by simp [hp0]), hsup]
  change ∫⁻ ω, S ω ^ p ∂P ≤ _
  rw [hlim]
  exact iSup_le hN

/-- **Doob's Lᵖ maximal inequality over all times** for a non-negative submartingale with
right-continuous paths: `∫⁻ (⨆_t Y_t)^p ≤ (p / (p - 1))^p ⨆_t ∫⁻ Y_t^p` for `p > 1`. -/
theorem Submartingale.lintegral_iSup_rpow_le (hsub : Submartingale Y 𝓕 P) (hnonneg : 0 ≤ Y)
    (hY_cont : ∀ ω, IsRightContinuous (Y · ω)) {p : ℝ} (hp : 1 < p) :
    ∫⁻ ω, (⨆ t, ENNReal.ofReal (Y t ω)) ^ p ∂P ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ⨆ t, ∫⁻ ω, ENNReal.ofReal (Y t ω) ^ p ∂P := by
  have hp0 : 0 < p := by linarith
  -- a countable cofinal set of times: a dense countable set and the top element, if any
  obtain ⟨D₀, hD₀c, hD₀d⟩ := TopologicalSpace.exists_countable_dense ι
  set D : Set ι := D₀ ∪ {x | IsTop x}
  have hDc : D.Countable := hD₀c.union (Set.Subsingleton.countable fun x hx y hy ↦
    le_antisymm (hy x) (hx y))
  have hcof (t : ι) : ∃ d ∈ D, t ≤ d := by
    by_cases ht : IsTop t
    · exact ⟨t, Or.inr ht, le_rfl⟩
    · obtain ⟨s, hs⟩ : ∃ s, t < s := by simpa [IsTop] using ht
      obtain ⟨d, hdD, hd⟩ := hD₀d.exists_mem_open isOpen_Ioi ⟨s, hs⟩
      exact ⟨d, Or.inl hdD, le_of_lt hd⟩
  have : Countable D := hDc.to_subtype
  set F : D → Ω → ℝ≥0∞ := fun d ω ↦ (⨆ t ≤ (d : ι), ENNReal.ofReal (Y t ω)) ^ p
  have hFm (d : D) : Measurable (F d) :=
    (measurable_iSup_le_of_isRightContinuous
      (fun ω ↦ (hY_cont ω).continuous_comp ENNReal.continuous_ofReal)
      (fun t ↦ ((hsub.stronglyMeasurable t).mono (𝓕.le t)).measurable.ennreal_ofReal)
      d).pow_const p
  have hFmono : Monotone F := fun d e hde ω ↦ ENNReal.rpow_le_rpow
    (iSup₂_le fun t ht ↦ le_iSup₂_of_le (f := fun t (_ : t ≤ (e : ι)) ↦ ENNReal.ofReal (Y t ω))
      t (ht.trans hde) le_rfl) hp0.le
  have hsup (ω : Ω) : (⨆ t, ENNReal.ofReal (Y t ω)) ^ p = ⨆ d, F d ω := by
    have : ⨆ t, ENNReal.ofReal (Y t ω) = ⨆ d : D, ⨆ t ≤ (d : ι), ENNReal.ofReal (Y t ω) := by
      refine le_antisymm (iSup_le fun t ↦ ?_)
        (iSup_le fun d ↦ iSup₂_le fun t _ ↦ le_iSup (fun t ↦ ENNReal.ofReal (Y t ω)) t)
      obtain ⟨d, hdD, htd⟩ := hcof t
      exact le_iSup_of_le ⟨d, hdD⟩
        (le_iSup₂_of_le (f := fun t (_ : t ≤ d) ↦ ENNReal.ofReal (Y t ω)) t htd le_rfl)
    rw [this, Monotone.map_iSup_of_continuousAt (f := fun x : ℝ≥0∞ ↦ x ^ p)
      ENNReal.continuous_rpow_const.continuousAt (ENNReal.monotone_rpow_of_nonneg hp0.le)
      (by simp [hp0])]
  simp_rw [hsup]
  rw [lintegral_iSup_directed_of_measurable hFm hFmono.directed_le]
  refine iSup_le fun d ↦ (hsub.lintegral_iSup_le_rpow_le hnonneg d hY_cont hp).trans ?_
  exact mul_le_mul' le_rfl (le_iSup (fun t ↦ ∫⁻ ω, ENNReal.ofReal (Y t ω) ^ p ∂P) d)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {X : ι → Ω → E}

/-- **Doob's Lᵖ maximal inequality for a martingale** with right-continuous paths, up to a time
`T`: `∫⁻ (⨆_{t ≤ T} ‖X_t‖)^p ≤ (p / (p - 1))^p ∫⁻ ‖X_T‖^p` for `p > 1`. This is the statement of
BrownianMotion's `ProbabilityTheory.integral_iSup_le_norm_rpow_le`. -/
theorem Martingale.lintegral_iSup_le_enorm_rpow_le (hmar : Martingale X 𝓕 P) (T : ι)
    (hX_cont : ∀ ω, IsRightContinuous (X · ω)) {p : ℝ} (hp : 1 < p) :
    ∫⁻ ω, (⨆ t ≤ T, ‖X t ω‖ₑ) ^ p ∂P ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ ω, ‖X T ω‖ₑ ^ p ∂P := by
  simpa only [ofReal_norm] using hmar.submartingale_norm.lintegral_iSup_le_rpow_le
    (fun _ _ ↦ norm_nonneg _) T (fun ω ↦ (hX_cont ω).continuous_comp continuous_norm) hp

/-- **Doob's Lᵖ maximal inequality for a martingale over all times**:
`∫⁻ (⨆_t ‖X_t‖)^p ≤ (p / (p - 1))^p ⨆_t ∫⁻ ‖X_t‖^p` for `p > 1`. This is the statement of
BrownianMotion's `ProbabilityTheory.integral_iSup_norm_rpow_le`. -/
theorem Martingale.lintegral_iSup_enorm_rpow_le (hmar : Martingale X 𝓕 P)
    (hX_cont : ∀ ω, IsRightContinuous (X · ω)) {p : ℝ} (hp : 1 < p) :
    ∫⁻ ω, (⨆ t, ‖X t ω‖ₑ) ^ p ∂P ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ⨆ t, ∫⁻ ω, ‖X t ω‖ₑ ^ p ∂P := by
  simpa only [ofReal_norm] using hmar.submartingale_norm.lintegral_iSup_rpow_le
    (fun _ _ ↦ norm_nonneg _) (fun ω ↦ (hX_cont ω).continuous_comp continuous_norm) hp

end MeasureTheory
