/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# The worst case of a claim on a price index with bounded inflation

A central bank aims at a level `J` of the price index. A contract pays, per unit of time, the
squared relative gap `(1 - min (I / J) (J / I)) ^ 2` between the index `I` and its target, for ever,
and the payments are discounted at the rate `δ > 0`. The seller has no model for inflation. They
only know that the rate of inflation stays between `-κ` and `κ`, so the logarithm of the index is a
path with Lipschitz constant `κ`. How much can the payments cost?

Write `x` for the logarithm of the index, `L` for the one of the target and `y = |x - L|`.

* The largest discounted cost is `1 / δ - 2 * exp (-y) / (δ + κ) + exp (-2 * y) / (δ + 2 * κ)`. It
  arises when the index runs away from the target as fast as it can (`isGreatest_worstCost`).
* The payment is a continuously differentiable function of `x` (`contDiff_payment`), but for `κ > 0`
  the largest cost has a kink at the target, where the two directions are equally bad
  (`not_differentiableAt_worstCost`). The uncertainty makes the kink: at the target the largest cost
  has no derivative with respect to the index.
* So for `κ > 0` the Hamilton–Jacobi–Bellman equation `δ u - (κ |u'| + payment) = 0` has no bounded
  differentiable solution (`not_exists_bounded_classical_solution`).
* The largest cost is the only bounded viscosity solution of this equation
  (`isViscositySolution_iff`).

So among bounded functions the equation determines the largest cost, also when it has no bounded
classical solution. Without the bound there is no uniqueness: for `κ > δ` the equation has unbounded
`C²` solutions (`exists_unbounded_classical_solution`). The uniqueness is
`IsViscositySolution.eq_of_hjbOperator`, which follows from the comparison theorem for viscosity
solutions. The control is the rate of inflation and the noise is zero, which the theorem allows.

Limits: the contract is invented, and `κ` and `δ` are given numbers. The discount rate does not
depend on inflation, and there is no random noise in the index. So the equation is of first order,
and the second-order part of the comparison theorem is not used. That the value of a control problem
with noise is the viscosity solution is not shown here.

## Main definitions

* `payment`, `cost`: the payment and its discounted total on a path.
* `worstCost`: the largest total.
* `equation`: the Hamilton–Jacobi–Bellman equation.

## Main results

* `isGreatest_worstCost`: the largest cost over all paths, which is attained.
* `isViscositySolution_iff`: a bounded function is a viscosity solution exactly when it is the
  largest cost.
* `not_exists_bounded_classical_solution`: no bounded differentiable function solves the equation at
  every point if `κ > 0`.
* `exists_unbounded_classical_solution`: an unbounded `C²` function does if `κ > δ`.

## References

* [M. G. Crandall, H. Ishii and P.-L. Lions, *User's guide to viscosity solutions of second order
  partial differential equations*][CrandallIshiiLions1992]

## Tags

viscosity solution, Hamilton–Jacobi–Bellman equation, model uncertainty, worst case, inflation,
price index, MSC 49L25, MSC 91G80
-/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory Bornology MathFinLib
open scoped Topology NNReal Gradient

namespace MathFinLib.Examples.PriceLevelTarget

variable {δ L : ℝ} {κ : ℝ≥0}

/-- The payment per unit of time when the logarithm of the index is `x` and that of the target is
`L`: the square of `1 - min (I / J) (J / I)` for `I = exp x` and `J = exp L`. -/
def payment (L x : ℝ) : ℝ := (1 - Real.exp (-|x - L|)) ^ 2

/-- The discounted cost of all payments when the logarithm of the index follows the path `X`. -/
def cost (δ L : ℝ) (X : ℝ → ℝ) : ℝ := ∫ t in Ioi 0, Real.exp (-δ * t) * payment L (X t)

/-- The cost when the distance of the logarithms is `y` at first and grows at the rate `κ`. The
formula is also used for negative `κ`. -/
def awayCost (δ κ y : ℝ) : ℝ :=
  1 / δ - 2 * Real.exp (-y) / (δ + κ) + Real.exp (-(2 * y)) / (δ + 2 * κ)

/-- The largest cost when the index starts at `exp x` and inflation stays between `-κ` and `κ`. -/
def worstCost (δ : ℝ) (κ : ℝ≥0) (L x : ℝ) : ℝ := awayCost δ κ |x - L|

/-- The Hamilton–Jacobi–Bellman equation of the problem: the control is the rate of inflation, there
is no noise, the discount rate is `δ` and the running reward is `payment L`. -/
def equation (δ : ℝ) (κ : ℝ≥0) (L : ℝ) : ℝ → ℝ → ℝ → (ℝ →L[ℝ] ℝ) → ℝ :=
  hjbOperator (A := Icc (-κ : ℝ) κ) (G := ℝ) (fun a _ ↦ a) (fun _ _ ↦ 0) (fun _ _ ↦ δ)
    fun _ ↦ payment L

instance : Nonempty (Icc (-κ : ℝ) κ) := ⟨⟨0, by simp⟩⟩

/-! ### The payment -/

/-- The payment lies between `0` and `1`. -/
theorem payment_mem_Icc (L x : ℝ) : payment L x ∈ Icc 0 1 := by
  have h1 : Real.exp (-|x - L|) ≤ 1 := by simp
  have h2 := Real.exp_nonneg (-|x - L|)
  exact ⟨sq_nonneg _, pow_le_one₀ (by linarith) (by linarith)⟩

/-- A larger distance from the target gives a larger payment. -/
theorem payment_le {x y : ℝ} (h : |x - L| ≤ y) : payment L x ≤ (1 - Real.exp (-y)) ^ 2 := by
  have h1 : Real.exp (-|x - L|) ≤ 1 := by simp
  have h2 : Real.exp (-y) ≤ Real.exp (-|x - L|) := by gcongr
  exact pow_le_pow_left₀ (by linarith) (by linarith) 2

/-- The payment is Lipschitz in the logarithm of the index. -/
theorem lipschitzWith_payment (L : ℝ) : LipschitzWith 2 (payment L) := by
  refine LipschitzWith.of_le_add_mul 2 fun y x ↦
    (payment_le (y := |x - L| + |y - x|) (by linarith [abs_sub_le y x L])).trans ?_
  have h1 : Real.exp (-|x - L|) ≤ 1 := by simp
  have h2 := Real.add_one_le_exp (-|y - x|)
  have h3 : Real.exp (-|y - x|) ≤ 1 := by simp
  have h4 := Real.exp_nonneg (-|x - L|)
  have h5 := Real.exp_nonneg (-|y - x|)
  rw [Real.dist_eq, payment, neg_add, Real.exp_add]
  set a := Real.exp (-|x - L|)
  set b := Real.exp (-|y - x|)
  have h6 : a * (1 - b) ≤ |y - x| := by nlinarith
  have h7 : (1 - a * b) ^ 2 - (1 - a) ^ 2 = a * (1 - b) * ((1 - a * b) + (1 - a)) := by ring
  have h8 : 0 ≤ a * (1 - b) := mul_nonneg h4 (by linarith)
  have h9 : (1 - a * b) + (1 - a) ≤ 2 := by nlinarith [mul_nonneg h4 h5]
  have h10 := mul_le_mul_of_nonneg_left h9 h8
  push_cast
  linarith

/-- The payment is continuously differentiable in the logarithm of the index, also at the target. -/
theorem contDiff_payment (L : ℝ) : ContDiff ℝ 1 (payment L) := by
  have h (x : ℝ) : HasDerivAt (payment L)
      (2 * (Real.exp (min (x - L) 0) - Real.exp (-max (x - L) 0)) * Real.exp (-|x - L|)) x := by
    refine hasDerivAt_of_halfLines (L := L) (f₁ := fun z ↦ (1 - Real.exp (-(z - L))) ^ 2)
      (f₂ := fun z ↦ (1 - Real.exp (z - L)) ^ 2) (fun z hz ↦ ?_) (fun z hz ↦ ?_) (fun hx ↦ ?_)
      fun hx ↦ ?_
    · rw [payment, abs_of_nonneg (sub_nonneg.2 hz)]
    · rw [payment, abs_of_nonpos (sub_nonpos.2 hz), neg_neg]
    · refine ((((hasDerivAt_id x).sub_const L).fun_neg.exp.const_sub 1).fun_pow 2).congr_deriv ?_
      rw [min_eq_right (sub_nonneg.2 hx), max_eq_left (sub_nonneg.2 hx),
        abs_of_nonneg (sub_nonneg.2 hx)]
      simp
    · refine ((((hasDerivAt_id x).sub_const L).exp.const_sub 1).fun_pow 2).congr_deriv ?_
      rw [min_eq_left (sub_nonpos.2 hx), max_eq_right (sub_nonpos.2 hx),
        abs_of_nonpos (sub_nonpos.2 hx)]
      simp
      ring
  refine contDiff_one_iff_deriv.2 ⟨fun x ↦ (h x).differentiableAt, ?_⟩
  rw [funext fun x ↦ (h x).deriv]
  fun_prop

/-! ### The worst path -/

/-- **The worst case.** `worstCost δ κ L x` is the largest discounted cost over all paths of the
logarithm of the index which start at `x` and have inflation between `-κ` and `κ`. -/
theorem isGreatest_worstCost (hδ : 0 < δ) (x : ℝ) :
    IsGreatest (cost δ L '' {X | LipschitzOnWith κ X (Ici 0) ∧ X 0 = x})
      (worstCost δ κ L x) := by
  have hκ : 0 ≤ (κ : ℝ) := κ.coe_nonneg
  set y := |x - L| with hy
  have hint1 : IntegrableOn (fun t ↦ Real.exp (-δ * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hint2 : IntegrableOn (fun t ↦ 2 * Real.exp (-y) * Real.exp (-(δ + κ) * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _
  have hint3 : IntegrableOn (fun t ↦ Real.exp (-(2 * y)) * Real.exp (-(δ + 2 * κ) * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _
  have hsplit (t : ℝ) : Real.exp (-δ * t) - 2 * Real.exp (-y) * Real.exp (-(δ + κ) * t) +
      Real.exp (-(2 * y)) * Real.exp (-(δ + 2 * κ) * t) =
        Real.exp (-δ * t) * (1 - Real.exp (-(y + κ * t))) ^ 2 := by
    rw [show -(2 * y) = -y + -y by ring, show -(δ + κ) * t = -δ * t + -(κ * t) by ring,
      show -(δ + 2 * κ) * t = -δ * t + (-(κ * t) + -(κ * t)) by ring, neg_add]
    simp only [Real.exp_add]
    ring
  have heq : worstCost δ κ L x =
      ∫ t in Ioi 0, Real.exp (-δ * t) * (1 - Real.exp (-(y + κ * t))) ^ 2 := by
    simp only [← hsplit]
    refine Eq.symm ((integral_add (hint1.sub hint2) hint3).trans ?_)
    simp only [Pi.sub_apply]
    rw [integral_sub hint1 hint2, integral_const_mul, integral_const_mul,
      integral_exp_mul_Ioi (by linarith), integral_exp_mul_Ioi (by linarith),
      integral_exp_mul_Ioi (by linarith), worstCost, awayCost, ← hy]
    simp only [mul_zero, Real.exp_zero]
    field_simp
  constructor
  · -- the path that runs away from the target
    obtain ⟨s, hs, hsL⟩ : ∃ s : ℝ, |s| = 1 ∧ ∀ t, 0 ≤ t → |x + s * (κ * t) - L| = y + κ * t := by
      rcases le_total L x with h | h
      · refine ⟨1, by simp, fun t ht ↦ ?_⟩
        have : 0 ≤ κ * t := by positivity
        rw [hy, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        ring
      · refine ⟨-1, by simp, fun t ht ↦ ?_⟩
        have : 0 ≤ κ * t := by positivity
        rw [hy, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        ring
    refine ⟨fun t ↦ x + s * (κ * t), ⟨LipschitzOnWith.of_dist_le_mul fun t _ r _ ↦ ?_, by simp⟩, ?_⟩
    · rw [Real.dist_eq, Real.dist_eq, show x + s * (κ * t) - (x + s * (κ * r)) =
        s * (κ * (t - r)) by ring, abs_mul, abs_mul, hs, one_mul, abs_of_nonneg hκ]
    · rw [heq, cost]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      simp only [payment, hsL t (le_of_lt ht)]
  · rintro _ ⟨X, ⟨hX, hX0⟩, rfl⟩
    rw [heq, cost]
    have hmeas : AEStronglyMeasurable (fun t ↦ Real.exp (-δ * t) * payment L (X t))
        (volume.restrict (Ioi 0)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact (by fun_prop : Continuous fun t ↦ Real.exp (-δ * t)).continuousOn.mul
        ((lipschitzWith_payment L).continuous.comp_continuousOn
          (hX.continuousOn.mono Ioi_subset_Ici_self))
    refine setIntegral_mono_on (hint1.mono' hmeas (Eventually.of_forall fun t ↦ ?_))
      ((integrable_congr (Eventually.of_forall hsplit)).1 ((hint1.sub hint2).add hint3))
      measurableSet_Ioi fun t ht ↦ ?_
    · rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (payment_mem_Icc _ _).1)]
      exact mul_le_of_le_one_right (Real.exp_nonneg _) (payment_mem_Icc _ _).2
    · refine mul_le_mul_of_nonneg_left (payment_le ?_) (Real.exp_nonneg _)
      have h1 := hX.dist_le_mul t (le_of_lt ht) 0 self_mem_Ici
      rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg (le_of_lt ht), hX0] at h1
      linarith [abs_sub_le (X t) x L]

/-! ### The equation -/

/-- The equation in one dimension: `δ * u - (κ * |u'| + payment) = 0`. -/
theorem equation_apply (x r p : ℝ) (X : ℝ →L[ℝ] ℝ) :
    equation δ κ L x r p X = δ * r - (κ * |p| + payment L x) := by
  have hb (a : Icc (-κ : ℝ) κ) : |(a : ℝ)| ≤ κ := abs_le.2 a.2
  rw [equation, hjbOperator_const ⟨κ, forall_mem_range.2 hb⟩ (by simp) (by simp)]
  congr 1
  have hle (a : Icc (-κ : ℝ) κ) : p * a ≤ κ * |p| := by
    calc p * a ≤ |p * a| := le_abs_self _
      _ = |(a : ℝ)| * |p| := by rw [abs_mul, mul_comm]
      _ ≤ κ * |p| := mul_le_mul_of_nonneg_right (hb a) (abs_nonneg p)
  refine le_antisymm (ciSup_le fun a ↦ by simpa using hle a) ?_
  obtain ⟨s, hs, hsp⟩ : ∃ s : ℝ, |s| ≤ 1 ∧ p * s = |p| := by
    rcases le_total 0 p with h | h
    · exact ⟨1, by simp, by rw [abs_of_nonneg h, mul_one]⟩
    · exact ⟨-1, by simp, by rw [abs_of_nonpos h, mul_neg_one]⟩
  have hmem : κ * s ∈ Icc (-κ : ℝ) κ := by
    rw [mem_Icc, ← abs_le, abs_mul, abs_of_nonneg κ.coe_nonneg]
    exact mul_le_of_le_one_right κ.coe_nonneg hs
  refine le_ciSup_of_le ⟨κ * |p| + payment L x, forall_mem_range.2 fun a ↦ by simpa using hle a⟩
    ⟨κ * s, hmem⟩ ?_
  have : p * (κ * s) = κ * |p| := by rw [mul_left_comm, hsp]
  simp [this]

/-- The derivative of `awayCost` in the distance from the target. -/
def awaySlope (δ κ y : ℝ) : ℝ :=
  2 * Real.exp (-y) / (δ + κ) - 2 * Real.exp (-(2 * y)) / (δ + 2 * κ)

/-- `awaySlope` is the derivative of `awayCost`. -/
theorem hasDerivAt_awayCost {κ : ℝ} (y : ℝ) : HasDerivAt (awayCost δ κ) (awaySlope δ κ y) y := by
  have h1 := ((hasDerivAt_id y).fun_neg.exp.const_mul 2).div_const (δ + κ)
  have h2 := (((hasDerivAt_id y).const_mul 2).fun_neg.exp).div_const (δ + 2 * κ)
  refine ((h1.const_sub (1 / δ)).fun_add h2).congr_deriv ?_
  simp only [awaySlope, id_eq]
  ring

/-- The slope is nonnegative. -/
theorem awaySlope_nonneg (hδ : 0 < δ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ awaySlope δ κ y := by
  have hκ : 0 ≤ (κ : ℝ) := κ.coe_nonneg
  rw [awaySlope, sub_nonneg]
  gcongr <;> linarith

/-- `awayCost` increases with the distance. -/
theorem monotoneOn_awayCost (hδ : 0 < δ) : MonotoneOn (awayCost δ κ) (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun y _ ↦ (hasDerivAt_awayCost y).continuousAt.continuousWithinAt)
    (fun y _ ↦ (hasDerivAt_awayCost y).differentiableAt.differentiableWithinAt) fun y hy ↦ ?_
  rw [(hasDerivAt_awayCost y).deriv]
  exact awaySlope_nonneg hδ (interior_subset hy)

/-- The equation away from the target: `awayCost` solves `δ * g - κ * g' = (1 - exp (-y)) ^ 2`, for
positive and negative `κ`. -/
theorem awayCost_eq {κ : ℝ} (h₀ : δ ≠ 0) (h₁ : δ + κ ≠ 0) (h₂ : δ + 2 * κ ≠ 0) (y : ℝ) :
    δ * awayCost δ κ y - κ * awaySlope δ κ y = (1 - Real.exp (-y)) ^ 2 := by
  rw [awayCost, awaySlope, show -(2 * y) = -y + -y by ring, Real.exp_add]
  field_simp
  ring

/-- **Slopes of test functions.** Let `φ` have the derivative `p` at `x`. If `φ` touches `worstCost`
from below at `x`, then `|p| ≤ awaySlope`; if from above, then `awaySlope ≤ |p|`. -/
theorem slope_of_touches (hδ : 0 < δ) {φ : ℝ → ℝ} {p x : ℝ} (hφ : HasDerivAt φ p x) :
    (IsLocalMin (fun z ↦ worstCost δ κ L z - φ z) x → |p| ≤ awaySlope δ κ |x - L|) ∧
      (IsLocalMax (fun z ↦ worstCost δ κ L z - φ z) x → awaySlope δ κ |x - L| ≤ |p|) := by
  -- a function which is at least its value at `0` on the right of `0` has a nonnegative derivative
  have hright {g : ℝ → ℝ} {d : ℝ} (hg : HasDerivAt g d 0) (h : ∀ᶠ h in 𝓝[>] 0, g 0 ≤ g h) :
      0 ≤ d := by
    refine ge_of_tendsto (hg.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)) ?_
    filter_upwards [h, self_mem_nhdsWithin] with y hy hy0
    have hy0 : 0 < y := hy0
    rw [slope_def_field, sub_zero]
    exact div_nonneg (sub_nonneg.2 hy) hy0.le
  have hφs (s : ℝ) : HasDerivAt (fun h ↦ φ (x + s * h)) (s * p) 0 := by
    have h1 : HasDerivAt (fun h ↦ x + s * h) s 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul s).const_add x
    have h2 := HasDerivAt.comp (h₂ := φ) (h₂' := p) 0 (by simpa using hφ) h1
    rwa [mul_comm] at h2
  have hG : HasDerivAt (fun h ↦ awayCost δ κ (|x - L| + h)) (awaySlope δ κ |x - L|) 0 := by
    refine HasDerivAt.comp_const_add _ _ ?_
    simpa using hasDerivAt_awayCost (δ := δ) (κ := κ) |x - L|
  have hlim (s : ℝ) : Tendsto (fun h ↦ x + s * h) (𝓝[>] 0) (𝓝 x) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have key (s : ℝ) (hs : |s| = 1) : s * p ≤ awaySlope δ κ |x - L| := by
      refine sub_nonneg.1 (hright (hG.fun_sub (hφs s)) ?_)
      filter_upwards [(hlim s).eventually h, self_mem_nhdsWithin] with k hk hk0
      have hk0 : 0 < k := hk0
      have h1 : worstCost δ κ L (x + s * k) ≤ awayCost δ κ (|x - L| + k) := by
        refine monotoneOn_awayCost hδ (abs_nonneg _) (by positivity : 0 ≤ |x - L| + k) ?_
        calc |x + s * k - L| = |(x - L) + s * k| := by ring_nf
          _ ≤ |x - L| + |s * k| := abs_add_le _ _
          _ = |x - L| + k := by rw [abs_mul, hs, one_mul, abs_of_pos hk0]
      simp only [worstCost] at h1 hk
      simp only [mul_zero, add_zero]
      linarith
    exact abs_le.2 ⟨by linarith [key (-1) (by simp)], by linarith [key 1 (by simp)]⟩
  · obtain ⟨s, hs, hsL⟩ : ∃ s : ℝ, |s| = 1 ∧ ∀ k, 0 < k → |x + s * k - L| = |x - L| + k := by
      rcases le_total L x with hL | hL
      · refine ⟨1, by simp, fun k hk ↦ ?_⟩
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        ring
      · refine ⟨-1, by simp, fun k hk ↦ ?_⟩
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        ring
    have h1 : awaySlope δ κ |x - L| ≤ s * p := by
      refine sub_nonneg.1 (hright ((hφs s).fun_sub hG) ?_)
      filter_upwards [(hlim s).eventually h, self_mem_nhdsWithin] with k hk hk0
      simp only [worstCost, hsL k hk0] at hk
      simp only [mul_zero, add_zero]
      linarith
    calc _ ≤ s * p := h1
      _ ≤ |s * p| := le_abs_self _
      _ = |p| := by rw [abs_mul, hs, one_mul]

/-- **The worst case solves the equation in the viscosity sense.** -/
theorem isViscositySolution_worstCost (hδ : 0 < δ) :
    IsViscositySolution (equation δ κ L) univ (worstCost δ κ L) := by
  have hcont : Continuous (worstCost δ κ L) :=
    (continuous_iff_continuousAt.2 fun y ↦ (hasDerivAt_awayCost y).continuousAt).comp (by fun_prop)
  have hφ' {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (x : ℝ) : HasDerivAt φ (∇ φ x) x := by
    rw [gradient_eq_deriv']
    exact (hφ.differentiable (by simp) x).hasDerivAt
  have heq (x : ℝ) : δ * awayCost δ κ |x - L| - κ * awaySlope δ κ |x - L| =
      (1 - Real.exp (-|x - L|)) ^ 2 :=
    awayCost_eq hδ.ne' (by positivity) (by positivity) _
  refine ⟨⟨hcont.continuousOn.upperSemicontinuousOn, fun x _ φ hφ h ↦ ?_⟩,
    ⟨hcont.continuousOn.lowerSemicontinuousOn, fun x _ φ hφ h ↦ ?_⟩⟩
  · have h1 := mul_le_mul_of_nonneg_left
      ((slope_of_touches hδ (hφ' hφ x)).2 (h.isLocalMax univ_mem)) κ.coe_nonneg
    rw [equation_apply, worstCost, payment]
    linarith [heq x]
  · have h1 := mul_le_mul_of_nonneg_left
      ((slope_of_touches hδ (hφ' hφ x)).1 (h.isLocalMin univ_mem)) κ.coe_nonneg
    rw [equation_apply, worstCost, payment]
    linarith [heq x]

/-- The largest cost lies between `0` and `1 / δ`. -/
theorem worstCost_mem_Icc (hδ : 0 < δ) (x : ℝ) : worstCost δ κ L x ∈ Icc 0 (1 / δ) := by
  have hκ : 0 ≤ (κ : ℝ) := κ.coe_nonneg
  constructor
  · have h1 := monotoneOn_awayCost (κ := κ) hδ self_mem_Ici (abs_nonneg (x - L)) (abs_nonneg _)
    have h2 := awayCost_eq (κ := κ) hδ.ne' (by positivity) (by positivity) 0
    have h3 := mul_nonneg hκ (awaySlope_nonneg (κ := κ) hδ le_rfl)
    have h4 : 0 ≤ awayCost δ κ 0 := by
      refine nonneg_of_mul_nonneg_right ?_ hδ
      simp only [neg_zero, Real.exp_zero, sub_self] at h2
      nlinarith
    exact h4.trans h1
  · have h1 := awaySlope_nonneg (κ := κ) hδ (abs_nonneg (x - L))
    have h2 : 0 ≤ Real.exp (-(2 * |x - L|)) / (δ + 2 * κ) := by positivity
    rw [awaySlope, mul_div_assoc 2 (Real.exp (-(2 * |x - L|)))] at h1
    rw [worstCost, awayCost]
    linarith

/-- **The equation determines the worst case.** A bounded function solves the equation in the
viscosity sense exactly when it is the largest discounted cost. -/
theorem isViscositySolution_iff (hδ : 0 < δ) {v : ℝ → ℝ} (hv : IsBounded (range v)) :
    IsViscositySolution (equation δ κ L) univ v ↔ v = worstCost δ κ L := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ isViscositySolution_worstCost hδ⟩
  refine h.eq_of_hjbOperator (K := 0) hδ (fun a ↦ .const _) ?_ (fun a ↦ .const _) (by simp)
    (fun _ _ ↦ le_rfl) ?_ (by simp) ?_ (fun x ↦ by simp) (isViscositySolution_worstCost hδ) hv
    ((Metric.isBounded_Icc 0 (1 / δ)).subset (range_subset_iff.2 (worstCost_mem_Icc hδ)))
  · exact ⟨κ, forall_mem_range.2 fun a ↦ abs_le.2 a.2⟩
  · exact .comp (F := fun (_ : Unit) (_ : ℝ) ↦ δ)
      (uniformEquicontinuous_unique.2 uniformContinuous_const) fun _ ↦ ()
  · exact .comp (F := fun (_ : Unit) ↦ payment L)
      (uniformEquicontinuous_unique.2 (lipschitzWith_payment L).uniformContinuous) fun _ ↦ ()

/-- If inflation is uncertain, the worst case has a kink at the target. -/
theorem not_differentiableAt_worstCost (hδ : 0 < δ) (hκ : 0 < κ) :
    ¬ DifferentiableAt ℝ (worstCost δ κ L) L := by
  intro h
  have hκ : 0 < (κ : ℝ) := hκ
  have h1 : IsLocalMin (worstCost δ κ L) L := Eventually.of_forall fun y ↦
    monotoneOn_awayCost hδ (abs_nonneg _) (abs_nonneg _) (by simp)
  have h2 := (slope_of_touches (κ := κ) (L := L) hδ h.hasDerivAt).2
    (Eventually.of_forall fun y ↦ by simp)
  rw [h1.deriv_eq_zero, abs_zero, sub_self, abs_zero, awaySlope] at h2
  simp only [neg_zero, mul_zero, Real.exp_zero, mul_one] at h2
  have h3 : 2 / (δ + 2 * κ) < 2 / (δ + κ) := by gcongr; linarith
  linarith

/-- **No bounded classical solution.** If inflation is uncertain, no bounded differentiable function
solves `δ * w - (κ * |w'| + payment) = 0` at every point. -/
theorem not_exists_bounded_classical_solution (hδ : 0 < δ) (hκ : 0 < κ) :
    ¬ ∃ w : ℝ → ℝ, Differentiable ℝ w ∧ IsBounded (range w) ∧
      ∀ x, δ * w x - (κ * |deriv w x| + payment L x) = 0 := by
  rintro ⟨w, hw, hwb, heq⟩
  have h1 {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) {x : ℝ} (h : IsLocalExtr (fun y ↦ w y - φ y) x) :
      equation δ κ L x (w x) (∇ φ x) (fderiv ℝ (∇ φ) x) = 0 := by
    have h2 := h.deriv_eq_zero
    rw [deriv_fun_sub (hw x) (hφ.differentiable (by simp) x), sub_eq_zero] at h2
    rw [equation_apply, gradient_eq_deriv', ← h2]
    exact heq x
  have h2 : IsViscositySolution (equation δ κ L) univ w :=
    ⟨⟨hw.continuous.continuousOn.upperSemicontinuousOn, fun x _ φ hφ h ↦
      (h1 hφ (.inr (h.isLocalMax univ_mem))).le⟩,
    ⟨hw.continuous.continuousOn.lowerSemicontinuousOn, fun x _ φ hφ h ↦
      (h1 hφ (.inl (h.isLocalMin univ_mem))).ge⟩⟩
  exact not_differentiableAt_worstCost (L := L) hδ hκ ((isViscositySolution_iff hδ hwb).1 h2 ▸ hw L)

/-- **Unbounded classical solutions.** If inflation can exceed the discount rate, the equation has
an unbounded `C²` solution. With constants `A` and `B` it is
`awayCost δ κ (x - L) + A * exp (δ / κ * (x - L))` on the right of the target and
`awayCost δ (-κ) (L - x) + B * exp (δ / κ * (x - L))` on the left. -/
theorem exists_unbounded_classical_solution (hδ : 0 < δ) (hκ : δ < κ) :
    ∃ w : ℝ → ℝ, ContDiff ℝ 2 w ∧ ¬ IsBounded (range w) ∧
      ∀ x, δ * w x - (κ * |deriv w x| + payment L x) = 0 := by
  have hκ0 : 0 < (κ : ℝ) := hδ.trans hκ
  -- the solutions of the linear equation `δ * h - k * h' = (1 - exp (-y)) ^ 2`
  let h : ℝ → ℝ → ℝ → ℝ := fun k C y ↦ awayCost δ k y + C * Real.exp (δ / k * y)
  have hslope {k : ℝ} (C y : ℝ) (h₀ : k ≠ 0) (h₁ : δ + k ≠ 0) (h₂ : δ + 2 * k ≠ 0) :
      (δ * h k C y - (1 - Real.exp (-y)) ^ 2) / k =
        awaySlope δ k y + C * (Real.exp (δ / k * y) * (δ / k)) := by
    rw [← awayCost_eq hδ.ne' h₁ h₂]
    simp only [h]
    field_simp
    ring
  have hderiv {k : ℝ} (C y : ℝ) (h₀ : k ≠ 0) (h₁ : δ + k ≠ 0) (h₂ : δ + 2 * k ≠ 0) :
      HasDerivAt (h k C) ((δ * h k C y - (1 - Real.exp (-y)) ^ 2) / k) y := by
    rw [hslope C y h₀ h₁ h₂]
    simpa using (hasDerivAt_awayCost y).fun_add
      ((((hasDerivAt_id y).const_mul (δ / k)).exp).const_mul C)
  -- two of them which agree at the target
  set d := awayCost δ (-κ) 0 - awayCost δ κ 0 with hd
  let w : ℝ → ℝ := fun x ↦ if L ≤ x then h κ (|d| + d) (x - L) else h (-κ) |d| (L - x)
  have hw₁ (x : ℝ) (hx : L ≤ x) : w x = h κ (|d| + d) (x - L) := ite_eq_left hx
  have hw₂ (x : ℝ) (hx : x ≤ L) : w x = h (-κ) |d| (L - x) := by
    rcases hx.eq_or_lt with rfl | hx
    · simp only [hw₁ x le_rfl, h, hd, sub_self, mul_zero, Real.exp_zero]
      ring
    · exact ite_eq_right hx.not_ge
  have hw (x : ℝ) : HasDerivAt w ((δ * w x - payment L x) / κ) x := by
    refine hasDerivAt_of_halfLines hw₁ hw₂ (fun hx ↦ ?_) fun hx ↦ ?_
    · rw [hw₁ x hx, payment, abs_of_nonneg (sub_nonneg.2 hx)]
      exact (hderiv _ _ hκ0.ne' (by positivity) (by positivity)).comp_sub_const x L
    · rw [hw₂ x hx, payment, abs_of_nonpos (sub_nonpos.2 hx), neg_sub]
      simpa [div_neg] using (hderiv (k := -κ) |d| (L - x) (by linarith) (by linarith)
        (by linarith)).comp_const_sub L x
  have hw0 (x : ℝ) : 0 ≤ (δ * w x - payment L x) / κ := by
    rcases le_total L x with hx | hx
    · rw [hw₁ x hx, payment, abs_of_nonneg (sub_nonneg.2 hx),
        hslope _ _ hκ0.ne' (by positivity) (by positivity)]
      have := awaySlope_nonneg (κ := κ) hδ (sub_nonneg.2 hx)
      have : 0 ≤ |d| + d := by linarith [neg_abs_le d]
      positivity
    · have h1 : awaySlope δ (-κ) (L - x) ≤ 0 := by
        rw [awaySlope, sub_nonpos, show δ + -κ = -(κ - δ) by ring,
          show δ + 2 * -κ = -(2 * κ - δ) by ring, div_neg, div_neg, neg_le_neg_iff]
        gcongr <;> linarith
      have h2 := hslope (k := -κ) |d| (L - x) (by linarith) (by linarith) (by linarith)
      have h3 : 0 ≤ |d| * (Real.exp (δ / -κ * (L - x)) * (δ / κ)) := by positivity
      rw [hw₂ x hx, payment, abs_of_nonpos (sub_nonpos.2 hx), neg_sub]
      rw [div_neg, div_neg, mul_neg, mul_neg, ← div_neg δ] at h2
      linarith
  have hw' : deriv w = fun x ↦ (δ * w x - payment L x) / κ := funext fun x ↦ (hw x).deriv
  have hwd : Differentiable ℝ w := fun x ↦ (hw x).differentiableAt
  have hw1 : ContDiff ℝ 1 w := contDiff_one_iff_deriv.2 ⟨hwd, hw' ▸
    ((continuous_const.mul hwd.continuous).sub (contDiff_payment L).continuous).div_const _⟩
  have hw2 : ContDiff ℝ 2 w := (contDiff_succ_iff_deriv (n := 1)).2 ⟨hwd, by simp, hw' ▸
    ((contDiff_const.mul hw1).sub (contDiff_payment L)).div_const _⟩
  have heq (x : ℝ) : δ * w x - (κ * |deriv w x| + payment L x) = 0 := by
    rw [hw', abs_of_nonneg (hw0 x), mul_div_cancel₀ _ hκ0.ne']
    ring
  exact ⟨w, hw2, fun hb ↦ not_exists_bounded_classical_solution hδ hκ0 ⟨w, hwd, hb, heq⟩, heq⟩

end MathFinLib.Examples.PriceLevelTarget
