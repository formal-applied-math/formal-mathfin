/-
Copyright (c) 2026 Tasqo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tasqo
-/
module

public import MathFin.Probability.Analysis.LogDominated
public import MathFin.Probability.Laws.ExpMomentIndices

/-!
# A law whose two exponential-moment indices differ

The scale `w u = u · 3 ^ ⌊u⌋` is positive on `(0, ∞)`, strictly increasing and dominates the
logarithm, and it triples at every integer: just below `n` it is at most `w n / 3`. Put mass
proportional to `exp (−w n)` at each `n = 1, 2, 3, …`. The atoms then sit where the scale has just
jumped, and the two indices of `ExpMomentIndices.lean` read different heights:

* `expMomentIndex = 1`: `exp (p · w)` is integrable exactly for `p < 1`, since the mass at `n`
  cancels `exp (w n)`;
* `tailExpMomentIndex = 3`: the inner integral `∫_0^n exp (p · w y) dy` only sees the scale below
  `n`, where it is at most `w n / 3`, so the tail integral is finite for `p < 3`; and it is
  infinite for `p > 3`, because the call price at the strike `n` is at least the mass of the atom
  `n + 1`, which is not `O(exp (−p · w n))`.

The law has all moments and unbounded support. It is the law behind the counterexample to
Piterbarg's conjecture (`PiterbargConjecture.lean`).

## Main definitions

* `TriplingScale.scale`: the scale `u ↦ u · 3 ^ ⌊u⌋`.
* `TriplingScale.law`: the law with mass proportional to `exp (−scale n)` at `n = 1, 2, 3, …`.

## Main results

* `TriplingScale.strictMono_scale`, `TriplingScale.tendsto_scale_div_log`: the scale is strictly
  increasing and dominates the logarithm.
* `TriplingScale.integrable_pow_law`, `TriplingScale.law_Ioi_ne_zero`: the law has all moments and
  unbounded support.
* `TriplingScale.expMomentIndex_law`: `expMomentIndex law scale = 1`.
* `TriplingScale.tailExpMomentIndex_law`: `tailExpMomentIndex law scale = 3`.
* `TriplingScale.integral_call_law_le`, `TriplingScale.frequently_mul_exp_le_integral_call_law`:
  the call prices are `O(exp (−p · scale K))` for every `p < 3`, and frequently at least a
  positive multiple of `exp (−p · scale K)` for every `p > 3`.

## References

* [Gulisashvili, *Asymptotic equivalence in Lee's moment formulas for the implied volatility and
  Piterbarg's conjecture*][Gulisashvili2010], Section 4

## Tags

exponential moment, tail index, atomic law, counterexample, step scale, all moments finite,
MSC 60E05, MSC 60E10
-/

@[expose] public section

namespace MathFin

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace TriplingScale

/-- **The tripling scale** `w u = u · 3 ^ ⌊u⌋`: positive on `(0, ∞)`, strictly increasing, and
tripling at every integer. -/
noncomputable def scale (u : ℝ) : ℝ := u * 3 ^ ⌊u⌋₊

lemma scale_natCast (n : ℕ) : scale n = n * 3 ^ n := by simp [scale]

lemma scale_succ (n : ℕ) : scale ((n : ℝ) + 1) = ((n : ℝ) + 1) * 3 ^ (n + 1) := by
  simpa using scale_natCast (n + 1)

lemma scale_pos {u : ℝ} (hu : 0 < u) : 0 < scale u := by
  unfold scale
  positivity

lemma le_scale {u : ℝ} (hu : 0 ≤ u) : u ≤ scale u :=
  le_mul_of_one_le_right hu (one_le_pow₀ (by norm_num))

lemma strictMono_scale : StrictMono scale := by
  intro u v huv
  unfold scale
  rcases le_or_gt u 0 with hu | hu
  · rcases le_or_gt v 0 with hv | hv
    · simp [Nat.floor_of_nonpos hu, Nat.floor_of_nonpos hv, huv]
    · have : 0 < v * 3 ^ ⌊v⌋₊ := by positivity
      simp only [Nat.floor_of_nonpos hu, pow_zero, mul_one]
      linarith
  · have hv : 0 < v := hu.trans huv
    calc u * 3 ^ ⌊u⌋₊ < v * 3 ^ ⌊u⌋₊ := by gcongr
      _ ≤ v * 3 ^ ⌊v⌋₊ := by
          gcongr
          norm_num

/-- Below the integer `n + 1` the scale is at most a third of its value there. -/
lemma scale_le_of_lt {n : ℕ} {y : ℝ} (hy0 : 0 ≤ y) (hy : y < n + 1) :
    scale y ≤ (n + 1) * 3 ^ n := by
  have hfl : ⌊y⌋₊ ≤ n := Nat.lt_succ_iff.1 ((Nat.floor_lt hy0).2 (by exact_mod_cast hy))
  calc y * 3 ^ ⌊y⌋₊ ≤ (n + 1) * 3 ^ ⌊y⌋₊ := by gcongr
    _ ≤ (n + 1) * 3 ^ n := by
        gcongr
        norm_num

lemma tendsto_scale_div_log : Tendsto (fun u ↦ scale u / Real.log u) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_div_log_atTop
  filter_upwards [eventually_gt_atTop 1] with u hu
  have hlog : 0 < Real.log u := Real.log_pos hu
  gcongr
  exact le_scale (by linarith)

/-- **The law on the jumps of the tripling scale**: mass proportional to `exp (−scale n)` at each
integer `n = 1, 2, 3, …`. -/
noncomputable def law : Measure ℝ := expAtomLaw scale fun n ↦ (n : ℝ) + 1

lemma succ_le_scale_succ (n : ℕ) : (n : ℝ) + 1 ≤ scale ((n : ℝ) + 1) := le_scale (by positivity)

instance : IsProbabilityMeasure law := isProbabilityMeasure_expAtomLaw succ_le_scale_succ

lemma ae_law_of_forall {P : ℝ → Prop} (h : ∀ n : ℕ, P ((n : ℝ) + 1)) : ∀ᵐ x ∂law, P x :=
  ae_expAtomLaw_of_forall h

/-- The law has all moments. -/
theorem integrable_pow_law (k : ℕ) : Integrable (fun x : ℝ ↦ x ^ k) law :=
  (integrable_expAtomLaw_iff succ_le_scale_succ).2
    ((summable_succ_pow_mul_exp_neg k one_pos).of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ by
      rw [abs_of_nonneg (by positivity), mul_comm]
      gcongr
      linarith [succ_le_scale_succ n])

lemma integrable_id_law : Integrable (fun x : ℝ ↦ x) law := by simpa using integrable_pow_law 1

/-- The law has unbounded support. -/
theorem law_Ioi_ne_zero (K : ℝ) : law (Ioi K) ≠ 0 :=
  expAtomLaw_ne_zero_of_mem succ_le_scale_succ measurableSet_Ioi (n := ⌈K⌉₊)
    (mem_Ioi.2 ((Nat.le_ceil K).trans_lt (lt_add_one _)))

lemma integral_id_law_pos : 0 < ∫ x, x ∂law :=
  one_pos.trans_le (by
    simpa using integral_mono_ae (integrable_const (1 : ℝ)) integrable_id_law
      (ae_law_of_forall fun n ↦ by simp))

/-- **The exponential-moment index of the law is `1`.** -/
theorem expMomentIndex_law : expMomentIndex law scale = 1 :=
  expMomentIndex_expAtomLaw succ_le_scale_succ

/-- The tail integral of the law is finite for every `p < 3`: below the atom `n + 1`
the scale is at most `(n + 1) · 3 ^ n`, a third of its value at the atom. -/
theorem lintegral_tail_law_lt_top {p : ℝ} (hp0 : 0 ≤ p) (hp : p < 3) :
    ∫⁻ x, (∫⁻ y in Ioo 0 x, ENNReal.ofReal (rexp (p * scale y))) ∂law < ∞ := by
  rw [law, lintegral_expAtomLaw_lt_top_iff succ_le_scale_succ]
  have hδ : 0 < 3 - p := sub_pos.2 hp
  refine (ENNReal.tsum_le_tsum fun n ↦ ?_).trans_lt
    ((ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)
      (summable_succ_pow_mul_exp_neg 1 hδ)).symm.trans_lt ENNReal.ofReal_lt_top)
  have hinner : ∫⁻ y in Ioo 0 ((n : ℝ) + 1), ENNReal.ofReal (rexp (p * scale y))
      ≤ ENNReal.ofReal ((n : ℝ) + 1) * ENNReal.ofReal (rexp (p * (((n : ℝ) + 1) * 3 ^ n))) :=
    calc ∫⁻ y in Ioo 0 ((n : ℝ) + 1), ENNReal.ofReal (rexp (p * scale y))
        ≤ ∫⁻ _ in Ioo 0 ((n : ℝ) + 1), ENNReal.ofReal (rexp (p * (((n : ℝ) + 1) * 3 ^ n))) :=
          setLIntegral_mono' measurableSet_Ioo fun y hy ↦ ENNReal.ofReal_le_ofReal
            (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (scale_le_of_lt hy.1.le hy.2) hp0))
      _ = ENNReal.ofReal ((n : ℝ) + 1) * ENNReal.ofReal (rexp (p * (((n : ℝ) + 1) * 3 ^ n))) := by
          rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm]
  calc ENNReal.ofReal (rexp (-scale ((n : ℝ) + 1))) *
        ∫⁻ y in Ioo 0 ((n : ℝ) + 1), ENNReal.ofReal (rexp (p * scale y))
      ≤ ENNReal.ofReal (rexp (-scale ((n : ℝ) + 1))) *
          (ENNReal.ofReal ((n : ℝ) + 1) *
            ENNReal.ofReal (rexp (p * (((n : ℝ) + 1) * 3 ^ n)))) := by gcongr
    _ = ENNReal.ofReal (((n : ℝ) + 1) * rexp (-(3 - p) * (((n : ℝ) + 1) * 3 ^ n))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (exp_pos _).le, scale_succ]
        congr 1
        rw [mul_left_comm, ← exp_add]
        congr 2
        ring
    _ ≤ ENNReal.ofReal (((n : ℝ) + 1) ^ 1 * rexp (-(3 - p) * ((n : ℝ) + 1))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [pow_one]
        have hle : ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) * 3 ^ n :=
          le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (by positivity)

/-- The call prices of the law are `O(exp (−p · scale K))` for every `p < 3`. -/
theorem integral_call_law_le {p K : ℝ} (hp0 : 0 ≤ p) (hp : p < 3) (hK : 0 < K) :
    ∫ x, max (x - K) 0 ∂law ≤
      (∫⁻ x, (∫⁻ y in Ioo 0 x, ENNReal.ofReal (rexp (p * scale y))) ∂law).toReal *
        rexp (-p * scale K) :=
  integral_call_le_mul_exp (strictMono_scale.monotone.monotoneOn _) hp0 hK
    (lintegral_tail_law_lt_top hp0 hp).ne

/-- At the integer strike `n` the call price is at least the mass of the next atom, and for
`p > 3` that mass eventually exceeds a constant times `exp (−p · scale n)`. -/
theorem frequently_mul_exp_le_integral_call_law {p : ℝ} (hp : 3 < p) :
    ∃ᶠ K in atTop,
      (expAtoms scale (fun n ↦ (n : ℝ) + 1) univ)⁻¹.toReal * rexp (-p * scale K)
        ≤ ∫ x, max (x - K) 0 ∂law := by
  refine tendsto_natCast_atTop_atTop.frequently (Eventually.frequently ?_)
  filter_upwards [eventually_ge_atTop ⌈3 / (p - 3)⌉₊] with n hn
  have hn' : 3 / (p - 3) ≤ n := Nat.ceil_le.1 hn
  have hle : scale ((n : ℝ) + 1) ≤ p * scale n := by
    rw [scale_succ, scale_natCast, pow_succ]
    have h3 : 3 ≤ (p - 3) * n := by
      have := (div_le_iff₀ (sub_pos.2 hp)).1 hn'
      linarith
    nlinarith [show (0 : ℝ) < 3 ^ n by positivity]
  have hint : Integrable (fun x : ℝ ↦ max (x - (n : ℝ)) 0) law :=
    (integrable_id_law.sub (integrable_const _)).pos_part
  calc (expAtoms scale (fun n ↦ (n : ℝ) + 1) univ)⁻¹.toReal * rexp (-p * scale n)
      ≤ (expAtoms scale (fun n ↦ (n : ℝ) + 1) univ)⁻¹.toReal *
          (rexp (-scale ((n : ℝ) + 1)) * max ((n : ℝ) + 1 - n) 0) := by
        rw [add_sub_cancel_left, max_eq_left zero_le_one, mul_one]
        gcongr
        linarith
    _ ≤ ∫ x, max (x - n) 0 ∂law := mul_exp_le_integral_call_expAtomLaw hint n

/-- **The tail exponential-moment index of the law is `3`.** -/
theorem tailExpMomentIndex_law : tailExpMomentIndex law scale = 3 := by
  refine le_antisymm (tailExpMomentIndex_le fun p hp ↦ ?_)
    (le_tailExpMomentIndex fun p hp ↦ lintegral_tail_law_lt_top p.2 (by exact_mod_cast hp))
  have hp3 : (3 : ℝ) < p := by exact_mod_cast hp
  by_contra hfin
  -- a finite tail integral at `p` would make the calls `O(exp (−p · scale))`, against the
  -- lower bound at rate `(3 + p) / 2`
  set M := (∫⁻ x, (∫⁻ y in Ioo 0 x, ENNReal.ofReal (rexp (p * scale y))) ∂law).toReal
  set Z := (expAtoms scale (fun n ↦ (n : ℝ) + 1) univ)⁻¹.toReal
  have hZ : 0 < Z := toReal_inv_expAtoms_univ_pos succ_le_scale_succ
  have hW : Tendsto scale atTop atTop := tendsto_atTop_of_tendsto_div_log tendsto_scale_div_log
  have hev : ∀ᶠ K in atTop, 0 < K ∧ Real.log (M / Z) / ((p - 3) / 2) < scale K := by
    filter_upwards [eventually_gt_atTop 0, hW.eventually_gt_atTop _] with K h1 h2 using ⟨h1, h2⟩
  obtain ⟨K, hK, hK0, hWK⟩ := ((frequently_mul_exp_le_integral_call_law
    (show 3 < (3 + (p : ℝ)) / 2 by linarith)).and_eventually hev).exists
  have hup := integral_call_le_mul_exp (strictMono_scale.monotone.monotoneOn _) p.2 hK0 hfin
  have h1 : Z * rexp (-((3 + p) / 2) * scale K) ≤ M * rexp (-p * scale K) := hK.trans hup
  have hM : 0 < M := by
    by_contra hM
    have : M * rexp (-p * scale K) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hM) (exp_pos _).le
    linarith [mul_pos hZ (exp_pos (-((3 + (p : ℝ)) / 2) * scale K))]
  have h2 : Real.log (M / Z) < (p - 3) / 2 * scale K := by
    have := (div_lt_iff₀ (by linarith : (0 : ℝ) < (p - 3) / 2)).1 hWK
    linarith
  have h3 : M / Z < rexp ((p - 3) / 2 * scale K) := by
    calc M / Z = rexp (Real.log (M / Z)) := (Real.exp_log (div_pos hM hZ)).symm
      _ < _ := Real.exp_lt_exp.2 h2
  have h4 : M * rexp (-p * scale K) < Z * rexp (-((3 + p) / 2) * scale K) := by
    have h5 : M < Z * rexp ((p - 3) / 2 * scale K) := by
      rwa [div_lt_iff₀ hZ, mul_comm] at h3
    calc M * rexp (-p * scale K) < Z * rexp ((p - 3) / 2 * scale K) * rexp (-p * scale K) := by
          gcongr
      _ = Z * rexp (-((3 + p) / 2) * scale K) := by
          rw [mul_assoc, ← exp_add]
          ring_nf
  linarith

end TriplingScale

end MathFin
