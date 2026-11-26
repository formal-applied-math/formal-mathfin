/-
Copyright (c) 2026 Tasqo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tasqo
-/
module

public import MathFin.Probability.Analysis.LogDominated
public import MathFin.Probability.Analysis.UnitCellGluing
public import MathFin.Probability.Laws.SharpRises

/-!
# A law whose two exponential-moment indices differ

The tripling scale is the function `u · 3 ^ ⌊u⌋` with each of its jumps replaced by a steep
ramp: on `[n, n + 1]` it is `u · 3 ^ n` until the last stretch, of length at most
`exp (−2 (n + 1) 3 ^ (n + 1))`, over which it climbs linearly to `(n + 1) · 3 ^ (n + 1)`. It is
continuous, strictly increasing, positive on `(0, ∞)` and dominates the logarithm, and over each
ramp it triples. Put mass proportional to `exp (−w n)` at each `n = 1, 2, 3, …`. The atoms then
sit at the top of the ramps, and the two indices of `ExpMomentIndices.lean` read different heights:

* `expMomentIndex = 1`: `exp (p · w)` is integrable exactly for `p < 1`, since the mass at `n`
  cancels `exp (w n)`;
* `tailExpMomentIndex = 3`: the inner integral `∫_0^n exp (p · w y) dy` sees the scale below `n`,
  where it is at most `w n / 3` except on a ramp too short to count, so the tail integral is
  finite for `p < 3`; and it is infinite for `p > 3`, because the call price at the strike `n` is
  at least the mass of the atom `n + 1`, which is not `O(exp (−p · w n))`.

The law has all moments and unbounded support. It is the law behind the counterexample to
Piterbarg's conjecture (`PiterbargConjecture.lean`). The scale is continuous, so none of this
depends on the value of the scale at a point of discontinuity.

## Main definitions

* `TriplingScale.scale`: the tripling scale; `TriplingScale.piece n` is its formula on the cell
  `[n, n + 1]` and `TriplingScale.rampWidth n` the width of the ramp that ends at `n + 1`.
* `TriplingScale.law`: the law with mass proportional to `exp (−scale n)` at `n = 1, 2, 3, …`.

## Main results

* `TriplingScale.continuous_scale`, `TriplingScale.strictMono_scale`,
  `TriplingScale.tendsto_scale_div_log`: the scale is continuous, strictly increasing and
  dominates the logarithm.
* `TriplingScale.scale_natCast`, `TriplingScale.scale_le_of_le_sub_rampWidth`: the scale is
  `n · 3 ^ n` at the integer `n`, and at most `(n + 1) · 3 ^ n` up to the ramp before `n + 1`.
* `TriplingScale.integrable_pow_law`, `TriplingScale.law_Ioi_ne_zero`: the law has all moments and
  unbounded support.
* `TriplingScale.expMomentIndex_law`: `expMomentIndex law scale = 1`.
* `TriplingScale.tailExpMomentIndex_law`: `tailExpMomentIndex law scale = 3`.
* `TriplingScale.not_hasNoSharpRises`: the scale fails Gulisashvili's condition (57).
* `TriplingScale.integral_call_law_le`, `TriplingScale.frequently_mul_exp_le_integral_call_law`:
  the call prices are `O(exp (−p · scale K))` for every `p < 3`, and frequently at least a
  positive multiple of `exp (−p · scale K)` for every `p > 3`.

## References

* [Gulisashvili, *Asymptotic equivalence in Lee's moment formulas for the implied volatility and
  Piterbarg's conjecture*][Gulisashvili2010], Section 4

## Tags

exponential moment, tail index, atomic law, counterexample, continuous scale, steep ramp,
all moments finite, MSC 60E05, MSC 60E10
-/

@[expose] public section

namespace MathFin

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace TriplingScale

/-! ### The scale -/

/-- The width `exp (−2 (n + 1) 3 ^ (n + 1))` of the stretch before the integer `n + 1` on which
the ramp lies. -/
noncomputable def rampWidth (n : ℕ) : ℝ := rexp (-(2 * (((n : ℝ) + 1) * 3 ^ (n + 1))))

lemma rampWidth_pos (n : ℕ) : 0 < rampWidth n := exp_pos _

lemma rampWidth_le_one (n : ℕ) : rampWidth n ≤ 1 :=
  Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))

/-- **The scale on the cell `[n, n + 1]`**: the larger of the line `u · 3 ^ n` and the ramp, the
line that vanishes at `n + 1 − rampWidth n` and reaches `(n + 1) · 3 ^ (n + 1)` at `n + 1`. -/
noncomputable def piece (n : ℕ) (u : ℝ) : ℝ :=
  max (u * 3 ^ n) (((n : ℝ) + 1) * 3 ^ (n + 1) * (1 - ((n : ℝ) + 1 - u) / rampWidth n))

lemma continuous_piece (n : ℕ) : Continuous (piece n) :=
  (continuous_id.mul continuous_const).max
    (continuous_const.mul (continuous_const.sub ((continuous_const.sub continuous_id).div_const _)))

lemma strictMono_piece (n : ℕ) : StrictMono (piece n) := fun u v huv ↦
  max_lt_max (mul_lt_mul_of_pos_right huv (by positivity))
    (mul_lt_mul_of_pos_left (sub_lt_sub_left
      (div_lt_div_of_pos_right (by linarith) (rampWidth_pos n)) _) (by positivity))

lemma piece_natCast (n : ℕ) : piece n n = n * 3 ^ n := by
  refine max_eq_left ((mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_).trans (by positivity))
  rw [add_sub_cancel_left, sub_nonpos, le_div_iff₀ (rampWidth_pos n), one_mul]
  exact rampWidth_le_one n

lemma piece_succ (n : ℕ) : piece n ((n : ℝ) + 1) = ((n : ℝ) + 1) * 3 ^ (n + 1) := by
  rw [piece, sub_self, zero_div, sub_zero, mul_one]
  exact max_eq_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) n.le_succ) (by positivity))

lemma piece_sub_rampWidth (n : ℕ) :
    piece n ((n : ℝ) + 1 - rampWidth n) = ((n : ℝ) + 1 - rampWidth n) * 3 ^ n := by
  rw [piece, sub_sub_cancel, div_self (rampWidth_pos n).ne', sub_self, mul_zero]
  exact max_eq_left (mul_nonneg (by linarith [rampWidth_le_one n, Nat.cast_nonneg (α := ℝ) n])
    (by positivity))

/-- **The tripling scale**: `u · 3 ^ ⌊u⌋` with each jump replaced by a steep ramp. On the cell
`[n, n + 1]` it is `piece n`: the line `u · 3 ^ n`, then a ramp over the last stretch of the cell
up to `(n + 1) · 3 ^ (n + 1)`. It is continuous, strictly increasing, positive on `(0, ∞)`, and
over each ramp it triples. -/
noncomputable def scale (u : ℝ) : ℝ := piece ⌊u⌋₊ u

lemma scale_eq_piece {n : ℕ} {u : ℝ} (hu : u ∈ Icc (n : ℝ) (n + 1)) : scale u = piece n u := by
  rcases hu.2.lt_or_eq with h | rfl
  · rw [scale, (Nat.floor_eq_iff ((Nat.cast_nonneg n).trans hu.1)).2 ⟨hu.1, h⟩]
  · have hfl : ⌊(n : ℝ) + 1⌋₊ = n + 1 := by exact_mod_cast Nat.floor_natCast (n + 1)
    rw [scale, hfl, piece_succ]
    simpa using piece_natCast (n + 1)

lemma scale_natCast (n : ℕ) : scale n = n * 3 ^ n := by
  rw [scale, Nat.floor_natCast, piece_natCast]

lemma scale_succ (n : ℕ) : scale ((n : ℝ) + 1) = ((n : ℝ) + 1) * 3 ^ (n + 1) := by
  simpa using scale_natCast (n + 1)

lemma le_scale {u : ℝ} (hu : 0 ≤ u) : u ≤ scale u :=
  (le_mul_of_one_le_right hu (one_le_pow₀ (by norm_num))).trans (le_max_left _ _)

lemma scale_pos {u : ℝ} (hu : 0 < u) : 0 < scale u := hu.trans_le (le_scale hu.le)

/-- The scale is strictly increasing: on a cell it is `piece n`, and it is below
`(n + 1) · 3 ^ (n + 1)` before `n + 1` and at least that from `n + 1` on. -/
lemma strictMono_scale : StrictMono scale := by
  intro u v huv
  rcases (Nat.floor_mono huv.le).eq_or_lt with h | h
  · rw [scale, scale, h]
    exact strictMono_piece _ huv
  · have hv1 : (1 : ℝ) ≤ v := Nat.floor_pos.1 (Nat.zero_lt_of_lt h)
    have hmv : (⌊v⌋₊ : ℝ) ≤ v := Nat.floor_le (zero_le_one.trans hv1)
    have hnm : ((⌊u⌋₊ : ℝ) + 1) ≤ ⌊v⌋₊ := by exact_mod_cast h
    calc scale u < piece ⌊u⌋₊ ((⌊u⌋₊ : ℝ) + 1) := strictMono_piece _ (Nat.lt_floor_add_one u)
      _ = ((⌊u⌋₊ : ℝ) + 1) * 3 ^ (⌊u⌋₊ + 1) := piece_succ _
      _ ≤ (⌊v⌋₊ : ℝ) * 3 ^ ⌊v⌋₊ :=
          mul_le_mul hnm (pow_le_pow_right₀ (by norm_num) h) (by positivity) (by positivity)
      _ ≤ v * 3 ^ ⌊v⌋₊ := mul_le_mul_of_nonneg_right hmv (by positivity)
      _ ≤ scale v := le_max_left _ _

/-- Up to the ramp before `n + 1` the scale is at most `(n + 1) · 3 ^ n`, a third of its value at
`n + 1`. -/
lemma scale_le_of_le_sub_rampWidth {n : ℕ} {y : ℝ} (hy : y ≤ n + 1 - rampWidth n) :
    scale y ≤ (n + 1) * 3 ^ n := by
  have hmem : (n : ℝ) + 1 - rampWidth n ∈ Icc (n : ℝ) (n + 1) :=
    ⟨by linarith [rampWidth_le_one n], by linarith [rampWidth_pos n]⟩
  calc scale y ≤ scale ((n : ℝ) + 1 - rampWidth n) := strictMono_scale.monotone hy
    _ = ((n : ℝ) + 1 - rampWidth n) * 3 ^ n := by rw [scale_eq_piece hmem, piece_sub_rampWidth]
    _ ≤ (n + 1) * 3 ^ n :=
        mul_le_mul_of_nonneg_right (by linarith [rampWidth_pos n]) (by positivity)

lemma scale_le_of_le_succ {n : ℕ} {y : ℝ} (hy : y ≤ n + 1) :
    scale y ≤ (n + 1) * 3 ^ (n + 1) :=
  (strictMono_scale.monotone hy).trans_eq (scale_succ n)

/-- **The tripling scale is continuous**: its pieces are continuous on their cells and agree at
the integers. -/
theorem continuous_scale : Continuous scale := by
  have h1 : ContinuousOn scale (Iic 0) :=
    (continuous_piece 0).continuousOn.congr fun u hu ↦ by rw [scale, Nat.floor_of_nonpos hu]
  have h2 : ContinuousOn scale (Ici 0) :=
    continuousOn_Ici_of_eqOn_Icc_natCast (fun n ↦ (continuous_piece n).continuousOn)
      fun n u hu ↦ scale_eq_piece hu
  rw [← continuousOn_univ, ← Iic_union_Ici (a := (0 : ℝ))]
  exact h1.union_of_isClosed h2 isClosed_Iic isClosed_Ici

lemma tendsto_scale_div_log : Tendsto (fun u ↦ scale u / Real.log u) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_div_log_atTop
  filter_upwards [eventually_gt_atTop 1] with u hu
  have hlog : 0 < Real.log u := Real.log_pos hu
  gcongr
  exact le_scale (by linarith)

/-! ### The law -/

/-- **The law on the ramps of the tripling scale**: mass proportional to `exp (−scale n)` at each
integer `n = 1, 2, 3, …`, the top of a ramp. -/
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

/-- The tail integral of the law is finite for every `0 ≤ p < 3`. Below the atom `n + 1` the
scale is at most `(n + 1) · 3 ^ n`, a third of its value at the atom, except on the ramp, whose
width `exp (−2 · scale (n + 1))` outweighs the height of the integrand there. -/
theorem lintegral_tail_law_lt_top {p : ℝ} (hp0 : 0 ≤ p) (hp : p < 3) :
    ∫⁻ x, (∫⁻ y in Ioo 0 x, ENNReal.ofReal (rexp (p * scale y))) ∂law < ∞ := by
  rw [law, lintegral_expAtomLaw_lt_top_iff succ_le_scale_succ]
  have hδ : 0 < 3 - p := sub_pos.2 hp
  refine (ENNReal.tsum_le_tsum (g := fun n : ℕ ↦
    ENNReal.ofReal (((n : ℝ) + 1) ^ 1 * rexp (-(3 - p) * ((n : ℝ) + 1)))
      + ENNReal.ofReal (((n : ℝ) + 1) ^ 0 * rexp (-(3 - p) * ((n : ℝ) + 1))))
    fun n ↦ ?_).trans_lt ?_
  · set a := ((n : ℝ) + 1) * 3 ^ (n + 1) with ha
    set b := ((n : ℝ) + 1) * 3 ^ n with hb
    have hab : a = 3 * b := by
      rw [ha, hb, pow_succ]
      ring
    have hb1 : (n : ℝ) + 1 ≤ b := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
    have hδn : rampWidth n = rexp (-(2 * a)) := rfl
    -- the inner integral: the cells below the ramp, then the ramp
    have hinner : ∫⁻ y in Ioo 0 ((n : ℝ) + 1), ENNReal.ofReal (rexp (p * scale y))
        ≤ ENNReal.ofReal (((n : ℝ) + 1) * rexp (p * b))
          + ENNReal.ofReal (rampWidth n * rexp (p * a)) :=
      calc ∫⁻ y in Ioo 0 ((n : ℝ) + 1), ENNReal.ofReal (rexp (p * scale y))
          ≤ ∫⁻ y in Ioc 0 ((n : ℝ) + 1 - rampWidth n) ∪ Ioo ((n : ℝ) + 1 - rampWidth n) (n + 1),
              ENNReal.ofReal (rexp (p * scale y)) :=
            lintegral_mono_set fun y hy ↦ (le_or_gt y ((n : ℝ) + 1 - rampWidth n)).elim
              (fun h ↦ .inl ⟨hy.1, h⟩) fun h ↦ .inr ⟨h, hy.2⟩
        _ ≤ (∫⁻ y in Ioc 0 ((n : ℝ) + 1 - rampWidth n), ENNReal.ofReal (rexp (p * scale y)))
              + ∫⁻ y in Ioo ((n : ℝ) + 1 - rampWidth n) (n + 1),
                ENNReal.ofReal (rexp (p * scale y)) := lintegral_union_le _ _ _
        _ ≤ (∫⁻ _ in Ioc 0 ((n : ℝ) + 1 - rampWidth n), ENNReal.ofReal (rexp (p * b)))
              + ∫⁻ _ in Ioo ((n : ℝ) + 1 - rampWidth n) (n + 1), ENNReal.ofReal (rexp (p * a)) :=
            add_le_add
              (setLIntegral_mono' measurableSet_Ioc fun y hy ↦ ENNReal.ofReal_le_ofReal
                (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
                  (scale_le_of_le_sub_rampWidth hy.2) hp0)))
              (setLIntegral_mono' measurableSet_Ioo fun y hy ↦ ENNReal.ofReal_le_ofReal
                (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
                  (scale_le_of_le_succ hy.2.le) hp0)))
        _ ≤ _ := by
            rw [setLIntegral_const, setLIntegral_const, Real.volume_Ioc, Real.volume_Ioo,
              sub_zero, sub_sub_cancel, mul_comm (ENNReal.ofReal (rexp (p * b))),
              mul_comm (ENNReal.ofReal (rexp (p * a))), ← ENNReal.ofReal_mul' (exp_pos _).le,
              ← ENNReal.ofReal_mul' (exp_pos _).le]
            gcongr
            linarith [rampWidth_pos n]
    calc ENNReal.ofReal (rexp (-scale ((n : ℝ) + 1))) *
          ∫⁻ y in Ioo 0 ((n : ℝ) + 1), ENNReal.ofReal (rexp (p * scale y))
        ≤ ENNReal.ofReal (rexp (-a)) * (ENNReal.ofReal (((n : ℝ) + 1) * rexp (p * b))
            + ENNReal.ofReal (rampWidth n * rexp (p * a))) := by
          rw [scale_succ]
          gcongr
      _ = ENNReal.ofReal (((n : ℝ) + 1) * rexp (-(3 - p) * b))
            + ENNReal.ofReal (rexp (-(3 - p) * a)) := by
          rw [mul_add, ← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le,
            hδn, mul_left_comm, ← exp_add, ← exp_add, ← exp_add, hab]
          ring_nf
      _ ≤ _ := by
          rw [pow_one, pow_zero, one_mul]
          refine add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.2 (by nlinarith)) (by positivity)))
            (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith)))
  · rw [ENNReal.tsum_add, ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)
      (summable_succ_pow_mul_exp_neg 1 hδ), ← ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ by positivity) (summable_succ_pow_mul_exp_neg 0 hδ)]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩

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

/-- **The tripling scale has sharp rises**: it fails Gulisashvili's condition (57), since its two
indices differ for the law on its ramps. -/
theorem not_hasNoSharpRises : ¬HasNoSharpRises scale := fun h ↦ by
  have := (forall_tailExpMomentIndex_eq_expMomentIndex_iff
    (strictMono_scale.monotone.monotoneOn _) (fun u hu ↦ (scale_pos hu).le)
    tendsto_scale_div_log).2 h law inferInstance (ae_law_of_forall fun n ↦ by positivity)
  rw [tailExpMomentIndex_law, expMomentIndex_law] at this
  norm_num at this

end TriplingScale

end MathFin
