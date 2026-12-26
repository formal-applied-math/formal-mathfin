/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Laws.LinearGrowth
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Data.EReal.Basic

/-!
# Lower semicontinuous functions are limits of continuous functions of linear growth

A function with values in `[-∞, ∞]` that is lower semicontinuous and at least `-C (1 + ‖x‖)` is the
supremum of an increasing sequence of continuous functions of linear growth: the infimal
convolutions of its truncations with the multiples of the norm.

## Main results

* `LowerSemicontinuous.exists_monotone_linGrowth`: the approximation.

## Tags

lower semicontinuity, infimal convolution, linear growth, MSC 49J45
-/

@[expose] public section

open Filter Topology

namespace MathFinLib

variable {X : Type*} [NormedAddCommGroup X]

/-- The truncation `min (Φ y) k` of `Φ` at level `k`, as a real number. -/
private noncomputable def truncAt (Φ : X → EReal) (k : ℕ) (y : X) : ℝ :=
  (min (Φ y) ((k : ℝ) : EReal)).toReal

/-- The infimum over `y` of `truncAt Φ k y + D (1 + ‖y‖) + k ‖x - y‖`. -/
private noncomputable def infPenalty (Φ : X → EReal) (D : ℝ)
    (k : ℕ) (x : X) : ℝ :=
  ⨅ y : X, (truncAt Φ k y + D * (1 + ‖y‖) + (k : ℝ) * ‖x - y‖)

/-- The approximating function `max (infPenalty - D (1 + ‖x‖)) (-C (1 + ‖x‖))`. -/
private noncomputable def approxFun (Φ : X → EReal) (C D : ℝ)
    (k : ℕ) (x : X) : ℝ :=
  max (infPenalty Φ D k x - D * (1 + ‖x‖)) (-(C * (1 + ‖x‖)))

/-- The truncation is `min (Φ y) k` under the lower bound `-D (1 + ‖y‖) ≤ Φ y`. -/
private lemma truncAt_coe {Φ : X → EReal} {D : ℝ} (hD : 0 ≤ D)
    (hlow : ∀ y, ((-(D * (1 + ‖y‖)) : ℝ) : EReal) ≤ Φ y) (k : ℕ) (y : X) :
    ((truncAt Φ k y : ℝ) : EReal) = min (Φ y) ((k : ℝ) : EReal) := by
  unfold truncAt
  have h1 : ((-(D * (1 + ‖y‖)) : ℝ) : EReal) ≤ min (Φ y) ((k : ℝ) : EReal) :=
    le_min (hlow y) (EReal.coe_le_coe_iff.2 ((neg_nonpos.2 (mul_nonneg hD (by positivity))).trans
      k.cast_nonneg))
  exact EReal.coe_toReal (lt_of_le_of_lt (min_le_right _ _) (EReal.coe_lt_top _)).ne
    (lt_of_lt_of_le (EReal.bot_lt_coe _) h1).ne'

/-- The truncation is bounded below by `-D (1 + ‖y‖)`. -/
private lemma neg_le_truncAt {Φ : X → EReal} {D : ℝ} (hD : 0 ≤ D)
    (hlow : ∀ y, ((-(D * (1 + ‖y‖)) : ℝ) : EReal) ≤ Φ y) (k : ℕ) (y : X) :
    -(D * (1 + ‖y‖)) ≤ truncAt Φ k y := by
  refine EReal.coe_le_coe_iff.1 ?_
  rw [truncAt_coe hD hlow k y]
  exact le_min (hlow y) (EReal.coe_le_coe_iff.2
    ((neg_nonpos.2 (mul_nonneg hD (by positivity))).trans k.cast_nonneg))

/-- The truncation is at most the level. -/
private lemma truncAt_le_natCast {Φ : X → EReal} {D : ℝ}
    (hD : 0 ≤ D) (hlow : ∀ y, ((-(D * (1 + ‖y‖)) : ℝ) : EReal) ≤ Φ y) (k : ℕ) (y : X) :
    truncAt Φ k y ≤ (k : ℝ) :=
  EReal.coe_le_coe_iff.1 ((truncAt_coe hD hlow k y).le.trans (min_le_right _ _))

/-- The truncation is at most `Φ y`. -/
private lemma truncAt_le_coe {Φ : X → EReal} {D : ℝ}
    (hD : 0 ≤ D) (hlow : ∀ y, ((-(D * (1 + ‖y‖)) : ℝ) : EReal) ≤ Φ y) (k : ℕ) (y : X) :
    ((truncAt Φ k y : ℝ) : EReal) ≤ Φ y := by
  rw [truncAt_coe hD hlow k y]
  exact min_le_left _ _

/-- The truncations increase with the level. -/
private lemma truncAt_mono {Φ : X → EReal} {D : ℝ}
    (hD : 0 ≤ D) (hlow : ∀ y, ((-(D * (1 + ‖y‖)) : ℝ) : EReal) ≤ Φ y) (k : ℕ) (y : X) :
    truncAt Φ k y ≤ truncAt Φ (k + 1) y := by
  refine EReal.coe_le_coe_iff.1 ?_
  rw [truncAt_coe hD hlow, truncAt_coe hD hlow]
  exact min_le_min_left _ (EReal.coe_le_coe_iff.2 (by push_cast; linarith))

/-- Each penalised term is nonnegative. -/
private lemma penalty_nonneg {Φ : X → EReal} {D : ℝ} (hD : 0 ≤ D)
    (hlow : ∀ y, ((-(D * (1 + ‖y‖)) : ℝ) : EReal) ≤ Φ y) (k : ℕ) (x y : X) :
    0 ≤ truncAt Φ k y + D * (1 + ‖y‖) + (k : ℝ) * ‖x - y‖ := by
  have h1 := neg_le_truncAt hD hlow k y
  have h2 := mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) (norm_nonneg (x - y))
  linarith

/-- The penalised terms are bounded below. -/
private lemma penalty_bddBelow {Φ : X → EReal} {D : ℝ}
    (hD : 0 ≤ D) (hlow : ∀ y, ((-(D * (1 + ‖y‖)) : ℝ) : EReal) ≤ Φ y) (k : ℕ) (x : X) :
    BddBelow (Set.range fun y : X ↦ truncAt Φ k y + D * (1 + ‖y‖) + (k : ℝ) * ‖x - y‖) :=
  ⟨0, by rintro _ ⟨y, rfl⟩; exact penalty_nonneg hD hlow k x y⟩

/-- A real lower bound for every penalised term is a lower bound for the infimum. -/
private lemma le_infPenalty {Φ : X → EReal} {D a : ℝ} {k : ℕ}
    {x : X} (h : ∀ y : X, a ≤ truncAt Φ k y + D * (1 + ‖y‖) + (k : ℝ) * ‖x - y‖) :
    a ≤ infPenalty Φ D k x :=
  le_ciInf h

/-- The infimum is at most each penalised term. -/
private lemma infPenalty_le_term {Φ : X → EReal} {D : ℝ}
    (hD : 0 ≤ D) (hlow : ∀ y, ((-(D * (1 + ‖y‖)) : ℝ) : EReal) ≤ Φ y) (k : ℕ) (x y : X) :
    infPenalty Φ D k x ≤ truncAt Φ k y + D * (1 + ‖y‖) + (k : ℝ) * ‖x - y‖ :=
  ciInf_le (penalty_bddBelow hD hlow k x) y

/-- The infimum is nonnegative. -/
private lemma infPenalty_nonneg {Φ : X → EReal} {D : ℝ}
    (hD : 0 ≤ D) (hlow : ∀ y, ((-(D * (1 + ‖y‖)) : ℝ) : EReal) ≤ Φ y) (k : ℕ) (x : X) :
    0 ≤ infPenalty Φ D k x :=
  le_infPenalty fun y ↦ penalty_nonneg hD hlow k x y

/-- The infimum is at most the truncation at `x` plus the penalty at `x`. -/
private lemma infPenalty_le_trunc {Φ : X → EReal} {D : ℝ}
    (hD : 0 ≤ D) (hlow : ∀ y, ((-(D * (1 + ‖y‖)) : ℝ) : EReal) ≤ Φ y) (k : ℕ) (x : X) :
    infPenalty Φ D k x ≤ truncAt Φ k x + D * (1 + ‖x‖) := by
  have h := infPenalty_le_term hD hlow k x x
  rwa [sub_self, norm_zero, mul_zero, add_zero] at h

/-- The infimum increases with the level. -/
private lemma infPenalty_mono {Φ : X → EReal} {D : ℝ}
    (hD : 0 ≤ D) (hlow : ∀ y, ((-(D * (1 + ‖y‖)) : ℝ) : EReal) ≤ Φ y) (k : ℕ) (x : X) :
    infPenalty Φ D k x ≤ infPenalty Φ D (k + 1) x := by
  unfold infPenalty
  refine ciInf_mono (penalty_bddBelow hD hlow k x) fun y ↦ ?_
  have h1 := truncAt_mono hD hlow k y
  have h2 : (k : ℝ) * ‖x - y‖ ≤ ((k + 1 : ℕ) : ℝ) * ‖x - y‖ :=
    mul_le_mul_of_nonneg_right (by push_cast; linarith) (norm_nonneg _)
  linarith

/-- The infimum moves by at most `k ‖x - x'‖`. -/
private lemma infPenalty_le_add {Φ : X → EReal} {D : ℝ}
    (hD : 0 ≤ D) (hlow : ∀ y, ((-(D * (1 + ‖y‖)) : ℝ) : EReal) ≤ Φ y) (k : ℕ) (x x' : X) :
    infPenalty Φ D k x ≤ infPenalty Φ D k x' + (k : ℝ) * ‖x - x'‖ := by
  have h : ∀ y : X, infPenalty Φ D k x - (k : ℝ) * ‖x - x'‖ ≤
      truncAt Φ k y + D * (1 + ‖y‖) + (k : ℝ) * ‖x' - y‖ := by
    intro y
    have h1 := infPenalty_le_term hD hlow k x y
    have h2 := norm_add_le (x - x') (x' - y)
    rw [sub_add_sub_cancel] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) k)
    linarith
  linarith [le_infPenalty h]

/-- The infimum is Lipschitz in `x` with constant `k`. -/
private lemma infPenalty_continuous {Φ : X → EReal} {D : ℝ}
    (hD : 0 ≤ D) (hlow : ∀ y, ((-(D * (1 + ‖y‖)) : ℝ) : EReal) ≤ Φ y) (k : ℕ) :
    Continuous (infPenalty Φ D k) := by
  have hL : ∀ x x' : X, dist (infPenalty Φ D k x) (infPenalty Φ D k x') ≤
      (k : ℝ) * dist x x' := by
    intro x x'
    rw [Real.dist_eq, dist_eq_norm, abs_sub_le_iff]
    constructor
    · linarith [infPenalty_le_add hD hlow k x x']
    · have := infPenalty_le_add hD hlow k x' x
      rw [norm_sub_rev] at this
      linarith
  exact (LipschitzWith.of_dist_le' hL).continuous

/-- The approximating function is continuous. -/
private lemma approxFun_continuous {Φ : X → EReal} {D : ℝ}
    (hD : 0 ≤ D) (hlow : ∀ y, ((-(D * (1 + ‖y‖)) : ℝ) : EReal) ≤ Φ y) (C : ℝ) (k : ℕ) :
    Continuous (approxFun Φ C D k) := by
  have h := infPenalty_continuous hD hlow k
  unfold approxFun
  exact (h.sub (by fun_prop)).max (by fun_prop)

/-- The approximating function has linear growth. -/
private lemma approxFun_growth {Φ : X → EReal} {D : ℝ}
    (hD : 0 ≤ D) (hlow : ∀ y, ((-(D * (1 + ‖y‖)) : ℝ) : EReal) ≤ Φ y) (C : ℝ) (k : ℕ)
    (x : X) : |approxFun Φ C D k x| ≤ ((k : ℝ) + |C| + D) * (1 + ‖x‖) := by
  have hL0 := infPenalty_nonneg hD hlow k x
  have hLk : infPenalty Φ D k x ≤ (k : ℝ) + D * (1 + ‖x‖) :=
    (infPenalty_le_trunc hD hlow k x).trans (by linarith [truncAt_le_natCast hD hlow k x])
  have hw1 : (1 : ℝ) ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have hw0 : (0 : ℝ) ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have hK : (k : ℝ) + |C| + D ≤ ((k : ℝ) + |C| + D) * (1 + ‖x‖) :=
    le_mul_of_one_le_right (by linarith [abs_nonneg C, Nat.cast_nonneg (α := ℝ) k]) hw1
  have hDw : D * (1 + ‖x‖) ≤ ((k : ℝ) + |C| + D) * (1 + ‖x‖) :=
    mul_le_mul_of_nonneg_right (by linarith [abs_nonneg C, Nat.cast_nonneg (α := ℝ) k]) hw0
  have hCw : -(C * (1 + ‖x‖)) ≤ ((k : ℝ) + |C| + D) * (1 + ‖x‖) := by
    have h1 : -C ≤ (k : ℝ) + |C| + D := by
      linarith [neg_le_abs C, Nat.cast_nonneg (α := ℝ) k]
    nlinarith [mul_le_mul_of_nonneg_right h1 hw0]
  unfold approxFun
  rw [abs_le]
  constructor
  · refine le_trans ?_ (le_max_left _ _)
    linarith [abs_nonneg C]
  · refine max_le ?_ hCw
    linarith [abs_nonneg C]

/-- The approximating function increases with the level. -/
private lemma approxFun_mono {Φ : X → EReal} {D : ℝ}
    (hD : 0 ≤ D) (hlow : ∀ y, ((-(D * (1 + ‖y‖)) : ℝ) : EReal) ≤ Φ y) (C : ℝ) (k : ℕ)
    (x : X) : approxFun Φ C D k x ≤ approxFun Φ C D (k + 1) x := by
  unfold approxFun
  exact max_le_max (sub_le_sub_right (infPenalty_mono hD hlow k x) _) le_rfl

/-- The approximating function lies below `Φ`. -/
private lemma approxFun_le_Phi {Φ : X → EReal} {D : ℝ}
    (hD : 0 ≤ D) (hlow : ∀ y, ((-(D * (1 + ‖y‖)) : ℝ) : EReal) ≤ Φ y) {C : ℝ}
    (hC : ∀ x, ((-(C * (1 + ‖x‖)) : ℝ) : EReal) ≤ Φ x) (k : ℕ) (x : X) :
    ((approxFun Φ C D k x : ℝ) : EReal) ≤ Φ x := by
  unfold approxFun
  rcases max_choice (infPenalty Φ D k x - D * (1 + ‖x‖)) (-(C * (1 + ‖x‖))) with h | h <;>
    rw [h]
  · have h1 : infPenalty Φ D k x - D * (1 + ‖x‖) ≤ truncAt Φ k x := by
      linarith [infPenalty_le_trunc hD hlow k x]
    exact (EReal.coe_le_coe_iff.2 h1).trans (truncAt_le_coe hD hlow k x)
  · exact hC x

/-- Every real number below `Φ x` is eventually below the approximations at `x`. -/
private lemma exists_le_approxFun {Φ : X → EReal}
    (hΦ : LowerSemicontinuous Φ) {D : ℝ} (hD : 0 ≤ D)
    (hlow : ∀ y, ((-(D * (1 + ‖y‖)) : ℝ) : EReal) ≤ Φ y) (C : ℝ) {x : X} {b : ℝ}
    (hb : (b : EReal) < Φ x) : ∃ k : ℕ, b ≤ approxFun Φ C D k x := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hΦ x b hb)
  obtain ⟨k, hk⟩ := exists_nat_ge (max (max b D) ((b + D * (1 + ‖x‖)) / δ))
  have hkD : max b D ≤ k := (le_max_left _ _).trans hk
  have hbk : b ≤ k := (le_max_left b D).trans hkD
  have hDk : D ≤ k := (le_max_right b D).trans hkD
  have hXk : (b + D * (1 + ‖x‖)) / δ ≤ k := (le_max_right _ _).trans hk
  have hkδ : b + D * (1 + ‖x‖) ≤ (k : ℝ) * δ := (div_le_iff₀ hδ).1 hXk
  have hle : b + D * (1 + ‖x‖) ≤ infPenalty Φ D k x := by
    refine le_infPenalty fun y ↦ ?_
    by_cases hy : ‖x - y‖ < δ
    · have hby : b ≤ truncAt Φ k y := by
        refine EReal.coe_le_coe_iff.1 ?_
        rw [truncAt_coe hD hlow k y]
        exact le_min (hball (y := y) (by rw [dist_eq_norm, norm_sub_rev]; exact hy)).le
          (EReal.coe_le_coe_iff.2 hbk)
      have hn : D * (‖x‖ - ‖y‖) ≤ D * ‖x - y‖ :=
        mul_le_mul_of_nonneg_left (norm_sub_norm_le x y) hD
      have hc : 0 ≤ ((k : ℝ) - D) * ‖x - y‖ := mul_nonneg (by linarith) (norm_nonneg _)
      linarith
    · have hy' : δ ≤ ‖x - y‖ := not_lt.1 hy
      have hm : (k : ℝ) * δ ≤ (k : ℝ) * ‖x - y‖ :=
        mul_le_mul_of_nonneg_left hy' (Nat.cast_nonneg k)
      have := neg_le_truncAt hD hlow k y
      linarith
  refine ⟨k, ?_⟩
  unfold approxFun
  exact (by linarith : b ≤ infPenalty Φ D k x - D * (1 + ‖x‖)).trans (le_max_left _ _)

/-- The supremum of the approximations is `Φ`. -/
private lemma iSup_approxFun {Φ : X → EReal}
    (hΦ : LowerSemicontinuous Φ) {D : ℝ} (hD : 0 ≤ D)
    (hlow : ∀ y, ((-(D * (1 + ‖y‖)) : ℝ) : EReal) ≤ Φ y) {C : ℝ}
    (hC : ∀ x, ((-(C * (1 + ‖x‖)) : ℝ) : EReal) ≤ Φ x) (x : X) :
    ⨆ k, ((approxFun Φ C D k x : ℝ) : EReal) = Φ x := by
  refine le_antisymm (iSup_le fun k ↦ approxFun_le_Phi hD hlow hC k x) ?_
  by_contra h
  push Not at h
  obtain ⟨b, hb1, hb2⟩ := EReal.lt_iff_exists_real_btwn.1 h
  obtain ⟨k, hk⟩ := exists_le_approxFun hΦ hD hlow C hb2
  have h3 : (b : EReal) ≤ ((approxFun Φ C D k x : ℝ) : EReal) := EReal.coe_le_coe_iff.2 hk
  exact lt_irrefl _ (hb1.trans_le
    (h3.trans (le_iSup (fun k ↦ ((approxFun Φ C D k x : ℝ) : EReal)) k)))

/-- **Lower semicontinuous functions are increasing limits of continuous functions of linear
growth.** A lower semicontinuous function with values in `[-∞, ∞]` that is bounded below by
`-C (1 + ‖x‖)` is the supremum of an increasing sequence of continuous functions of linear
growth. -/
theorem LowerSemicontinuous.exists_monotone_linGrowth
    {Φ : X → EReal} (hΦ : LowerSemicontinuous Φ) {C : ℝ}
    (hC : ∀ x, ((-(C * (1 + ‖x‖)) : ℝ) : EReal) ≤ Φ x) :
    ∃ F : ℕ → linGrowth X, (∀ x, Monotone fun k ↦ (F k).1 x) ∧
      (∀ k x, -(C * (1 + ‖x‖)) ≤ (F k).1 x) ∧ ∀ x, ⨆ k, ((F k).1 x : EReal) = Φ x := by
  have hD : (0 : ℝ) ≤ max C 0 := le_max_right C 0
  have hlow : ∀ y : X, ((-(max C 0 * (1 + ‖y‖)) : ℝ) : EReal) ≤ Φ y := fun y ↦ by
    have h : -(max C 0 * (1 + ‖y‖)) ≤ -(C * (1 + ‖y‖)) :=
      neg_le_neg (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
    exact (EReal.coe_le_coe_iff.2 h).trans (hC y)
  refine ⟨fun k ↦ ⟨⟨approxFun Φ C (max C 0) k, approxFun_continuous hD hlow C k⟩,
    (k : ℝ) + |C| + max C 0, fun x ↦ approxFun_growth hD hlow C k x⟩, ?_, ?_, ?_⟩
  · exact fun x ↦ monotone_nat_of_le_succ fun k ↦ approxFun_mono hD hlow C k x
  · exact fun k x ↦ le_max_right _ _
  · exact fun x ↦ iSup_approxFun hΦ hD hlow hC x

end MathFinLib
