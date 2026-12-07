/-
Copyright (c) 2026 Tasqo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tasqo
-/
module

public import MathFin.Probability.Analysis.LogDominated
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Topology.Instances.Int
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.LocallyFinite
public import Mathlib.Topology.Order.AtTopBotIxx
public import MathFin.Probability.Laws.ExpMoment.SharpRises
public import MathFin.Probability.Laws.ExpMoment.SpreadAtoms

/-!
# A law whose two exponential-moment indices differ

The tripling scale is the function `u · 3 ^ ⌊u⌋` with each of its jumps replaced by a steep
ramp: on `[n, n + 1]` it is `u · 3 ^ n` until the last stretch, of length at most
`exp (−2 (n + 1) 3 ^ (n + 1))`, over which it climbs linearly to `(n + 1) · 3 ^ (n + 1)`. It is
continuous, strictly increasing, positive on `(0, ∞)` and dominates the logarithm, and over each
ramp it triples. Put mass proportional to `exp (−w n)` at each `n = 1, 2, 3, …`. The atoms then
sit at the top of the ramps, and the two indices of `Indices.lean` read different heights:

* `expMomentIndex = 1`: `exp (p · w)` is integrable exactly for `p < 1`, since the mass at `n`
  cancels `exp (w n)`;
* `tailExpMomentIndex = 3`: the inner integral `∫_0^n exp (p · w y) dy` sees the scale below `n`,
  where it is at most `w n / 3` except on a ramp too short to count, so the tail integral is
  finite for `p < 3`; and it is infinite for `p > 3`, because the call price at the strike `n` is
  at least the mass of the atom `n + 1`, which is not `O(exp (−p · w n))`.

The law has all moments and unbounded support. With its atoms spread over short intervals
(`TriplingScale.spreadLaw 2`, below) it is the law of the counterexample to Piterbarg's formula
(`PiterbargConjecture.lean` (in `Models/ModelFree/LargeStrike/`)).

The scale is a relative of the example that closes Section 4 of Gulisashvili's paper, (63)–(65):
constant on `[n, n + 1 − δ_n]`, then a linear ramp, with heights `a_{n+1} = 3 a_n + 4 log (2n)`
and `δ_n = exp (−a_{n+1})`, which he gives to show that his condition (57) can fail. He puts no
law on it. Here the mass sits at the tops of the steep ramps. The atoms are a convenience: spread
the mass of each atom `n + 1` uniformly over the interval to its right of width
`min (1/2) (exp (−c · w (n + 1)))` (`TriplingScale.spreadLaw c`), and the law has a density and
its exponential-moment index is still `1`, while for `c ≥ 0` its tail index is `min (3, 1 + c)`
(`TriplingScale.tailExpMomentIndex_spreadLaw`). At `c = 2` the interval is as short as the
stretch that holds the ramp below the atom, and the indices are `1` and `3` as for the atoms; at
`c = 0` the intervals are the half cells `(n + 1, n + 3/2]` and both indices are `1`; in between
the tail index is `1 + c`. The general statements are in `SpreadAtoms.lean`.

## Main definitions

* `TriplingScale.scale`: the tripling scale; `TriplingScale.piece n` is its formula on the cell
  `[n, n + 1]` and `TriplingScale.rampWidth n` the width of the last stretch of that cell, on
  which the ramp lies.
* `TriplingScale.law`: the law with mass proportional to `exp (−scale n)` at `n = 1, 2, 3, …`.
* `TriplingScale.width`, `TriplingScale.spreadLaw`: the same masses spread uniformly over the
  intervals `(n, n + width c (n − 1)]`, of width `min (1/2) (exp (−c · scale n))`.

## Main results

* `TriplingScale.continuous_scale`, `TriplingScale.strictMono_scale`,
  `TriplingScale.tendsto_scale_div_log`: the scale is continuous, strictly increasing and
  dominates the logarithm.
* `TriplingScale.scale_natCast`, `TriplingScale.scale_eq_of_le_sub_rampWidth`,
  `TriplingScale.scale_le_of_le_sub_rampWidth`: the scale is `n · 3 ^ n` at the integer `n`, the
  line `u · 3 ^ n` on the cell `[n, n + 1]` up to the ramp, and so at most `(n + 1) · 3 ^ n`
  there.
* `TriplingScale.integrable_pow_law`, `TriplingScale.law_Ioi_ne_zero`: the law has all moments and
  unbounded support.
* `TriplingScale.expMomentIndex_law`: `expMomentIndex law scale = 1`.
* `TriplingScale.tailExpMomentIndex_law`: `tailExpMomentIndex law scale = 3`.
* `TriplingScale.not_hasNoSharpRises_scale`: the scale fails Gulisashvili's condition (57).
* `TriplingScale.lintegral_tail_law_lt_top`,
  `TriplingScale.frequently_mul_exp_le_integral_call_law`: the tail integral of the law is finite
  for every `0 ≤ p < 3`, and its call prices are frequently at least a positive multiple of
  `exp (−p · scale K)` for every `p > 3`.
* `TriplingScale.width_two`, `TriplingScale.width_of_nonpos`,
  `TriplingScale.spreadLaw_of_nonpos`, `TriplingScale.scale_succ_add_width_le`,
  `TriplingScale.eventually_scale_succ_add_width_le`: the width at `c = 2` is `rampWidth`, and at
  `c ≤ 0` it is `1/2`, so the laws with `c ≤ 0` are `spreadLaw 0`; over the interval after an
  atom the scale gains at most `e⁻¹ / c` when `c > 0`, and for every `c` a vanishing fraction of
  its height.
* `TriplingScale.spreadLaw_absolutelyContinuous`, `TriplingScale.integrable_exp_spreadLaw_iff`,
  `TriplingScale.integrable_pow_spreadLaw`, `TriplingScale.spreadLaw_Ioi_ne_zero`,
  `TriplingScale.expMomentIndex_spreadLaw`: every spread law has a density, all moments and
  unbounded support, `exp (p · scale)` is integrable for it exactly when `p < 1`, and its
  exponential-moment index is `1`.
* `TriplingScale.tailExpMomentIndex_spreadLaw`,
  `TriplingScale.tailExpMomentIndex_spreadLaw_of_le_two`,
  `TriplingScale.tailExpMomentIndex_spreadLaw_of_two_le`,
  `TriplingScale.tailExpMomentIndex_spreadLaw_zero`: for `c ≥ 0` the tail index of `spreadLaw c`
  is `min (3, 1 + c)`: `1 + c` up to `c = 2`, `3` from there on, and `1` over the half cells.

## References

* [Gulisashvili, *Asymptotic equivalence in Lee's moment formulas for the implied volatility and
  Piterbarg's conjecture*][Gulisashvili2010], Section 4, the example (63)–(65)

## Tags

exponential moment, tail exponential-moment index, call price decay rate, atomic law,
absolutely continuous law, counterexample, continuous scale, steep ramp, all moments finite,
MSC 60E05, MSC 60E10
-/

@[expose] public section

namespace MathFin

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-- The unit cells `[n, n + 1]`, `n : ℕ`, are a locally finite family of subsets of the line. -/
private theorem locallyFinite_Icc_natCast : LocallyFinite fun n : ℕ ↦ Icc (n : ℝ) (n + 1) := by
  have hZ : LocallyFinite fun n : ℤ ↦ Icc (n : ℝ) (n + 1) :=
    locallyFinite_Icc_of_tendsto tendsto_intCast_atTop_atTop
      (tendsto_atBot_add_const_right _ 1 (tendsto_intCast_atBot_iff.2 tendsto_id))
  simpa [Function.comp_def] using hZ.comp_injective Nat.cast_injective

/-- **Gluing on the unit cells.** A function that agrees on each cell `[n, n + 1]`, `n : ℕ`, with
a function continuous on that cell is continuous on `[0, ∞)`: the cells are a locally finite closed
cover of the half-line, so this is Mathlib's `LocallyFinite.continuousOn_iUnion`. -/
private theorem continuousOn_Ici_of_eqOn_Icc_natCast {Y : Type*} [TopologicalSpace Y] {g : ℝ → Y}
    {F : ℕ → ℝ → Y} (hF : ∀ n : ℕ, ContinuousOn (F n) (Icc n (n + 1)))
    (hg : ∀ n : ℕ, EqOn g (F n) (Icc n (n + 1))) : ContinuousOn g (Ici 0) := by
  have hcover : ⋃ n : ℕ, Icc (n : ℝ) (n + 1) = Ici 0 := by
    ext x
    simp only [mem_iUnion, mem_Icc, mem_Ici]
    exact ⟨fun ⟨n, hn, _⟩ ↦ (Nat.cast_nonneg n).trans hn,
      fun hx ↦ ⟨⌊x⌋₊, Nat.floor_le hx, (Nat.lt_floor_add_one x).le⟩⟩
  rw [← hcover]
  exact locallyFinite_Icc_natCast.continuousOn_iUnion (fun _ ↦ isClosed_Icc)
    fun n ↦ (hF n).congr (hg n)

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

/-- Below its ramp the piece is the line `u · 3 ^ n`. -/
lemma piece_eq_of_le_sub_rampWidth {n : ℕ} {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ n + 1 - rampWidth n) :
    piece n u = u * 3 ^ n := by
  refine max_eq_left ((mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_).trans
    (mul_nonneg hu0 (by positivity)))
  rw [sub_nonpos, le_div_iff₀ (rampWidth_pos n), one_mul]
  linarith

lemma piece_natCast (n : ℕ) : piece n n = n * 3 ^ n :=
  piece_eq_of_le_sub_rampWidth (Nat.cast_nonneg n) (by linarith [rampWidth_le_one n])

lemma piece_succ (n : ℕ) : piece n ((n : ℝ) + 1) = ((n : ℝ) + 1) * 3 ^ (n + 1) := by
  rw [piece, sub_self, zero_div, sub_zero, mul_one]
  exact max_eq_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) n.le_succ) (by positivity))

lemma piece_sub_rampWidth (n : ℕ) :
    piece n ((n : ℝ) + 1 - rampWidth n) = ((n : ℝ) + 1 - rampWidth n) * 3 ^ n :=
  piece_eq_of_le_sub_rampWidth (by linarith [rampWidth_le_one n, Nat.cast_nonneg (α := ℝ) n]) le_rfl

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

/-- On the cell `[n, n + 1]`, up to the ramp, the scale is the line `u · 3 ^ n`. -/
lemma scale_eq_of_le_sub_rampWidth {n : ℕ} {u : ℝ} (hn : (n : ℝ) ≤ u)
    (hu : u ≤ n + 1 - rampWidth n) : scale u = u * 3 ^ n := by
  rw [scale_eq_piece ⟨hn, hu.trans (by linarith [rampWidth_pos n])⟩,
    piece_eq_of_le_sub_rampWidth ((Nat.cast_nonneg n).trans hn) hu]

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
  integrable_pow_of_integrable_exp_mul_of_tendsto_div_log tendsto_scale_div_log
    (ae_law_of_forall fun n ↦ by positivity) (by norm_num : (0 : ℝ) < 1 / 2)
    ((integrable_exp_expAtomLaw_iff succ_le_scale_succ).2 (by norm_num)) k

lemma integrable_id_law : Integrable (fun x : ℝ ↦ x) law := by simpa using integrable_pow_law 1

/-- The law has unbounded support. -/
theorem law_Ioi_ne_zero (K : ℝ) : law (Ioi K) ≠ 0 :=
  expAtomLaw_Ioi_ne_zero succ_le_scale_succ (fun _ ↦ le_rfl) K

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
    ENNReal.ofReal (((n : ℝ) + 1) * rexp (-(3 - p) * ((n : ℝ) + 1)))
      + ENNReal.ofReal (rexp (-(3 - p) * ((n : ℝ) + 1))))
    fun n ↦ ?_).trans_lt ?_
  · set a := ((n : ℝ) + 1) * 3 ^ (n + 1) with ha
    set b := ((n : ℝ) + 1) * 3 ^ n
    have hab : a = 3 * b := by
      rw [ha, pow_succ]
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
      _ ≤ _ :=
          add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.2 (by nlinarith)) (by positivity)))
            (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith)))
  · rw [ENNReal.tsum_add, ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)
      (by simpa using summable_succ_pow_mul_exp_neg 1 hδ), ← ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ (exp_pos _).le) (Real.summable_exp_nat_mul_of_ge (neg_neg_of_pos hδ)
        fun n ↦ (lt_add_one (n : ℝ)).le)]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩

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

/-- **The tail exponential-moment index of the law is `3`.** Below `3` the tail integrals are
finite (`lintegral_tail_law_lt_top`); above `3` they are infinite, because the call prices are
frequently above a multiple of `exp (−p · scale K)` for every `p > 3`. -/
theorem tailExpMomentIndex_law : tailExpMomentIndex law scale = 3 :=
  le_antisymm
    (tailExpMomentIndex_le fun p hp ↦
      have hp3 : (3 : ℝ) < p := by exact_mod_cast hp
      lintegral_tail_eq_top_of_frequently_mul_exp_le_integral_call
        (strictMono_scale.monotone.monotoneOn _)
        (tendsto_atTop_of_tendsto_div_log tendsto_scale_div_log)
        (toReal_inv_expAtoms_univ_pos succ_le_scale_succ) p.2
        (show (3 + (p : ℝ)) / 2 < p by linarith)
        (frequently_mul_exp_le_integral_call_law (by linarith)))
    (le_tailExpMomentIndex fun p hp ↦ lintegral_tail_law_lt_top p.2 (by exact_mod_cast hp))

/-- **The tripling scale has sharp rises**: it fails Gulisashvili's condition (57), since its two
indices differ for the law on its ramps. -/
theorem not_hasNoSharpRises_scale : ¬HasNoSharpRises scale := fun h ↦ by
  have := (forall_tailExpMomentIndex_eq_expMomentIndex_iff
    (strictMono_scale.monotone.monotoneOn _) (fun u hu ↦ (scale_pos hu).le)
    tendsto_scale_div_log).2 h law inferInstance (ae_law_of_forall fun n ↦ by positivity)
    integrable_pow_law law_Ioi_ne_zero
  rw [tailExpMomentIndex_law, expMomentIndex_law] at this
  norm_num at this

/-! ### The same masses spread over intervals -/

lemma rampWidth_le_half (n : ℕ) : rampWidth n ≤ 1 / 2 := by
  have h1 : (1 : ℝ) ≤ 2 * (((n : ℝ) + 1) * 3 ^ (n + 1)) := by
    nlinarith [one_le_pow₀ (M₀ := ℝ) (by norm_num : (1 : ℝ) ≤ 3) (n := n + 1),
      Nat.cast_nonneg (α := ℝ) n]
  have h2 := Real.add_one_le_exp (2 * (((n : ℝ) + 1) * 3 ^ (n + 1)))
  rw [rampWidth, Real.exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
  norm_num
  linarith

/-- Over the first half of the cell after the atom `n + 1` the scale is the line
`u · 3 ^ (n + 1)`. -/
lemma scale_succ_add {n : ℕ} {v : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ 1 / 2) :
    scale ((n : ℝ) + 1 + v) = ((n : ℝ) + 1 + v) * 3 ^ (n + 1) := by
  refine scale_eq_of_le_sub_rampWidth (n := n + 1) (by push_cast; linarith) ?_
  push_cast
  linarith [rampWidth_le_half (n + 1)]

/-- The half cell after the atom `n + 1` adds a vanishing fraction of the height of the scale:
for every `ε > 0`, eventually `scale (n + 3/2) ≤ (1 + ε) · scale (n + 1)`, since
`scale (n + 3/2) = (1 + 1 / (2 (n + 1))) · scale (n + 1)` (`scale_succ_add`). -/
lemma eventually_scale_succ_add_half_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, scale ((n : ℝ) + 1 + 1 / 2) ≤ (1 + ε) * scale ((n : ℝ) + 1) := by
  filter_upwards [eventually_ge_atTop ⌈1 / (2 * ε)⌉₊] with n hn
  have h1 : 1 ≤ (n : ℝ) * (2 * ε) := (div_le_iff₀ (by positivity)).1 (Nat.ceil_le.1 hn)
  rw [scale_succ_add (by norm_num) le_rfl, scale_succ]
  nlinarith [show (0 : ℝ) < 3 ^ (n + 1) by positivity]

/-- **The width of the interval after the atom `n + 1`** in the law `spreadLaw c`: the smaller of
`1/2` and `exp (−c · scale (n + 1))`. At `c = 2` it is the width `rampWidth n` of the stretch
that holds the ramp ending at the atom (`width_two`), and for `c ≤ 0` it is `1/2`
(`width_of_nonpos`). -/
noncomputable def width (c : ℝ) (n : ℕ) : ℝ := min (1 / 2) (rexp (-c * scale ((n : ℝ) + 1)))

lemma width_pos (c : ℝ) (n : ℕ) : 0 < width c n := lt_min (by norm_num) (exp_pos _)

lemma width_le_half (c : ℝ) (n : ℕ) : width c n ≤ 1 / 2 := min_le_left _ _

lemma width_le_exp (c : ℝ) (n : ℕ) : width c n ≤ rexp (-c * scale ((n : ℝ) + 1)) :=
  min_le_right _ _

/-- For `c ≤ 0` the width is `1/2`: the interval is the half cell. -/
lemma width_of_nonpos {c : ℝ} (hc : c ≤ 0) (n : ℕ) : width c n = 1 / 2 :=
  min_eq_left ((by norm_num : (1 / 2 : ℝ) ≤ 1).trans (Real.one_le_exp
    (mul_nonneg (neg_nonneg.2 hc) (scale_pos (by positivity)).le)))

/-- For `c ≥ 0` the width is at least half of `exp (−c · scale (n + 1))`. -/
lemma half_mul_exp_le_width {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    1 / 2 * rexp (-c * scale ((n : ℝ) + 1)) ≤ width c n :=
  le_min (mul_le_of_le_one_right (by norm_num) (Real.exp_le_one_iff.2
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hc) (scale_pos (by positivity)).le)))
    (mul_le_of_le_one_left (exp_pos _).le (by norm_num))

/-- At `c = 2` the width is that of the stretch that holds the ramp ending at the atom. -/
lemma width_two (n : ℕ) : width 2 n = rampWidth n := by
  have h : rexp (-2 * scale ((n : ℝ) + 1)) = rampWidth n := by
    rw [scale_succ, neg_mul, rampWidth]
  rw [width, h]
  exact min_eq_right (rampWidth_le_half n)

/-- Over the interval of width `width c n` after the atom `n + 1` the scale gains at most
`e⁻¹ / c`, for `c > 0`: the gain is at most `s · exp (−c · s)` with `s = scale (n + 1)`. -/
lemma scale_succ_add_width_le {c : ℝ} (hc : 0 < c) (n : ℕ) :
    scale ((n : ℝ) + 1 + width c n) ≤ scale ((n : ℝ) + 1) + rexp (-1) / c := by
  have hs : (3 : ℝ) ^ (n + 1) ≤ scale ((n : ℝ) + 1) := by
    rw [scale_succ]
    exact le_mul_of_one_le_left (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h1 : width c n * 3 ^ (n + 1) ≤ rexp (-1) / c :=
    calc width c n * 3 ^ (n + 1)
        ≤ rexp (-c * scale ((n : ℝ) + 1)) * scale ((n : ℝ) + 1) :=
          mul_le_mul (width_le_exp c n) hs (by positivity) (exp_pos _).le
      _ ≤ rexp (-1) / c := by
          rw [le_div_iff₀ hc, neg_mul]
          calc rexp (-(c * scale ((n : ℝ) + 1))) * scale ((n : ℝ) + 1) * c
              = c * scale ((n : ℝ) + 1) * rexp (-(c * scale ((n : ℝ) + 1))) := by ring
            _ ≤ rexp (-1) := Real.mul_exp_neg_le_exp_neg_one _
  rw [scale_succ_add (width_pos c n).le (width_le_half c n), scale_succ]
  linarith

/-- Over the interval of width `width c n` after the atom `n + 1` the scale gains a vanishing
fraction of its height: for every `ε > 0`, eventually
`scale (n + 1 + width c n) ≤ (1 + ε) · scale (n + 1)`. For `c > 0` the gain is bounded
(`scale_succ_add_width_le`), and for `c ≤ 0` the interval is the half cell
(`eventually_scale_succ_add_half_le`). -/
lemma eventually_scale_succ_add_width_le (c ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, scale ((n : ℝ) + 1 + width c n) ≤ (1 + ε) * scale ((n : ℝ) + 1) := by
  rcases le_or_gt c 0 with hc | hc
  · simpa only [width_of_nonpos hc] using eventually_scale_succ_add_half_le ε hε
  · exact eventually_le_one_add_mul_of_le_add (w := scale) (x := fun n ↦ (n : ℝ) + 1)
      (δ := width c) succ_le_scale_succ (.of_forall (scale_succ_add_width_le hc)) ε hε

/-- **The laws just past the ramps, with a density**: the mass of each atom `n + 1` of `law`
spread uniformly over the interval `(n + 1, n + 1 + width c n]` to its right, of width
`min (1/2) (exp (−c · scale (n + 1)))`. At `c = 2` the interval is as short as the stretch that
holds the ramp ending at the atom (`width_two`); for `c ≤ 0` it is the half cell
`(n + 1, n + 3/2]` (`width_of_nonpos`), so the laws with `c ≤ 0` are one law
(`spreadLaw_of_nonpos`). -/
noncomputable def spreadLaw (c : ℝ) : Measure ℝ :=
  expSpreadLaw scale (fun n ↦ (n : ℝ) + 1) (width c)

instance (c : ℝ) : IsProbabilityMeasure (spreadLaw c) :=
  isProbabilityMeasure_expSpreadLaw succ_le_scale_succ (width_pos c)

/-- For `c ≤ 0` the law is `spreadLaw 0`: the widths are `1/2` for every `c ≤ 0`
(`width_of_nonpos`). -/
lemma spreadLaw_of_nonpos {c : ℝ} (hc : c ≤ 0) : spreadLaw c = spreadLaw 0 :=
  congrArg (expSpreadLaw scale fun n : ℕ ↦ (n : ℝ) + 1) <| funext fun n ↦
    (width_of_nonpos hc n).trans (width_of_nonpos le_rfl n).symm

/-- The spread laws have a density with respect to Lebesgue measure. -/
theorem spreadLaw_absolutelyContinuous (c : ℝ) : spreadLaw c ≪ volume :=
  expSpreadLaw_absolutelyContinuous

lemma ae_spreadLaw_pos (c : ℝ) : ∀ᵐ y ∂spreadLaw c, 0 < y :=
  ae_expSpreadLaw_pos fun n ↦ by positivity

/-- The spread laws have unbounded support. -/
theorem spreadLaw_Ioi_ne_zero (c K : ℝ) : spreadLaw c (Ioi K) ≠ 0 :=
  expSpreadLaw_Ioi_ne_zero succ_le_scale_succ (width_pos c) (fun _ ↦ le_rfl) K

/-- **`exp (p · scale)` is integrable for a spread law exactly when `p < 1`**: over each
interval the scale gains a vanishing fraction of its height. -/
theorem integrable_exp_spreadLaw_iff (c : ℝ) {p : ℝ} :
    Integrable (fun y ↦ rexp (p * scale y)) (spreadLaw c) ↔ p < 1 :=
  integrable_exp_expSpreadLaw_iff succ_le_scale_succ (fun n ↦ by positivity) (width_pos c)
    (strictMono_scale.monotone.monotoneOn _) (eventually_scale_succ_add_width_le c)

/-- The spread laws have all moments. -/
theorem integrable_pow_spreadLaw (c : ℝ) (k : ℕ) :
    Integrable (fun y : ℝ ↦ y ^ k) (spreadLaw c) :=
  integrable_pow_of_integrable_exp_mul_of_tendsto_div_log tendsto_scale_div_log
    ((ae_spreadLaw_pos c).mono fun _ h ↦ h.le) (by norm_num : (0 : ℝ) < 1 / 2)
    ((integrable_exp_spreadLaw_iff c).2 (by norm_num)) k

lemma integrable_id_spreadLaw (c : ℝ) : Integrable (fun y : ℝ ↦ y) (spreadLaw c) := by
  simpa using integrable_pow_spreadLaw c 1

lemma integral_id_spreadLaw_pos (c : ℝ) : 0 < ∫ y, y ∂spreadLaw c :=
  one_pos.trans_le (by
    simpa using integral_mono_ae (integrable_const (1 : ℝ)) (integrable_id_spreadLaw c)
      (ae_expSpreadLaw_of_forall fun n y hy ↦
        show (1 : ℝ) ≤ y by linarith [hy.1, Nat.cast_nonneg (α := ℝ) n]))

/-- **The exponential-moment index of every spread law is `1`**, as for the atoms. -/
theorem expMomentIndex_spreadLaw (c : ℝ) : expMomentIndex (spreadLaw c) scale = 1 :=
  expMomentIndex_eq_one_of_integrable_exp_iff fun _ ↦ integrable_exp_spreadLaw_iff c

/-- **The tail exponential-moment index of `spreadLaw c` is `min (3, 1 + c)`**, for `c ≥ 0`:
the tail index `3` of the atoms, capped by `1 + c`, where `c` is the exponential rate at which
the widths decay (`tailExpMomentIndex_expSpreadLaw_eq_min`). It runs from `1` at the half cells
(`c = 0`) to `3` from `c = 2` on. For `c < 0` the law is `spreadLaw 0` (`spreadLaw_of_nonpos`),
whose tail index is `1` (`tailExpMomentIndex_spreadLaw_zero`), not `1 + c`. -/
theorem tailExpMomentIndex_spreadLaw {c : ℝ} (hc : 0 ≤ c) :
    tailExpMomentIndex (spreadLaw c) scale = min 3 (ENNReal.ofReal (1 + c)) := by
  rw [← tailExpMomentIndex_law]
  exact tailExpMomentIndex_expSpreadLaw_eq_min succ_le_scale_succ (fun n ↦ by positivity)
    (width_pos c) (strictMono_scale.monotone.monotoneOn _) (fun _ hu ↦ (scale_pos hu).le)
    (eventually_scale_succ_add_width_le c)
    (eventually_le_exp_of_eventually_le_mul_exp succ_le_scale_succ (A := 1)
      (.of_forall fun n ↦ (width_le_exp c n).trans_eq (one_mul _).symm))
    (frequently_exp_le_of_frequently_mul_exp_le succ_le_scale_succ (a := 1 / 2) (by norm_num)
      (.of_forall (half_mul_exp_le_width hc)))

/-- For `0 ≤ c ≤ 2` the tail index of `spreadLaw c` is `1 + c`. -/
theorem tailExpMomentIndex_spreadLaw_of_le_two {c : ℝ} (hc0 : 0 ≤ c) (hc2 : c ≤ 2) :
    tailExpMomentIndex (spreadLaw c) scale = ENNReal.ofReal (1 + c) := by
  rw [tailExpMomentIndex_spreadLaw hc0]
  refine min_eq_right ((ENNReal.ofReal_le_ofReal (by linarith : 1 + c ≤ 3)).trans_eq ?_)
  rw [ENNReal.ofReal_ofNat]

/-- For `c ≥ 2` the tail index of `spreadLaw c` is `3`, that of the atoms: a law with a density
whose two indices are `1` and `3`. -/
theorem tailExpMomentIndex_spreadLaw_of_two_le {c : ℝ} (hc : 2 ≤ c) :
    tailExpMomentIndex (spreadLaw c) scale = 3 := by
  rw [tailExpMomentIndex_spreadLaw (zero_le_two.trans hc)]
  refine min_eq_left (le_trans (le_of_eq ?_)
    (ENNReal.ofReal_le_ofReal (by linarith : (3 : ℝ) ≤ 1 + c)))
  rw [ENNReal.ofReal_ofNat]

/-- **Over the half cells both indices are `1`**: the tail index of `spreadLaw 0`, whose mass is
spread over the half cells `(n + 1, n + 3/2]`, is `1`, its exponential-moment index
(`expMomentIndex_spreadLaw`), although the scale has sharp rises (`not_hasNoSharpRises_scale`). -/
theorem tailExpMomentIndex_spreadLaw_zero : tailExpMomentIndex (spreadLaw 0) scale = 1 := by
  rw [tailExpMomentIndex_spreadLaw_of_le_two le_rfl zero_le_two, add_zero, ENNReal.ofReal_one]

end TriplingScale

end MathFin
