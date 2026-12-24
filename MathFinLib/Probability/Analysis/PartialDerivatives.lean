/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Functions with continuous partial derivatives

A function on `ι → ℝ` whose partial derivatives exist everywhere and are continuous is strictly
differentiable. If its partial derivatives have continuous partial derivatives too, then it is twice
continuously differentiable, and the entries of its second derivative are these partial
derivatives. A partial derivative is a line derivative along a coordinate vector, so nothing is
assumed about the function along other directions.

Mathlib has the corresponding statement for functions of two variables,
`hasStrictFDerivAt_uncurry_coprod`.

## Main results

* `MathFinLib.hasStrictFDerivAt_of_hasLineDerivAt`
* `MathFinLib.contDiff_two_of_hasLineDerivAt`

## Tags

partial derivative, line derivative, strict derivative, continuously differentiable, MSC 26B05
-/

@[expose] public section

namespace MathFinLib

open Filter Set Function
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {g : (ι → ℝ) → ℝ} {g' : ι → (ι → ℝ) → ℝ}
  {g'' : ι → ι → (ι → ℝ) → ℝ}

/-- A function on `ℝⁿ` with continuous partial derivatives is strictly differentiable. -/
theorem hasStrictFDerivAt_of_hasLineDerivAt
    (h : ∀ i y, HasLineDerivAt ℝ g (g' i y) y (Pi.single i 1)) (hc : ∀ i, Continuous (g' i))
    (u : ι → ℝ) :
    HasStrictFDerivAt g (∑ i, g' i u • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i)
      u := by
  have hup (w : ι → ℝ) (i : ι) (r : ℝ) :
      HasDerivAt (fun r ↦ g (update w i r)) (g' i (update w i r)) r := by
    have h1 := h i (update w i r)
    rw [HasLineDerivAt, ← sub_self r] at h1
    refine (h1.comp_sub_const r r).congr_of_eventuallyEq (.of_forall fun q ↦ congrArg g ?_)
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  -- change the coordinates one after the other
  have key (S : Finset ι) : (fun p : (ι → ℝ) × (ι → ℝ) ↦ g (S.piecewise p.1 p.2) - g p.2
      - ∑ i ∈ S, g' i u * (p.1 i - p.2 i)) =o[𝓝 (u, u)] fun p ↦ p.1 - p.2 := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      refine (ih.add (f₂ := fun p ↦ g (update (S.piecewise p.1 p.2) a (p.1 a))
        - g (update (S.piecewise p.1 p.2) a (p.2 a)) - g' a u * (p.1 a - p.2 a)) ?_).congr_left
          fun p ↦ ?_
      · rw [Asymptotics.isLittleO_iff]
        intro ε hε
        obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 (hc a).continuousAt ε hε
        filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds u hδ) (Metric.ball_mem_nhds u hδ)]
          with p hp
        have hp1 := (dist_pi_lt_iff hδ).1 (Metric.mem_ball.1 hp.1)
        have hp2 := (dist_pi_lt_iff hδ).1 (Metric.mem_ball.1 hp.2)
        have h2 := (convex_uIcc (p.2 a) (p.1 a)).norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun r ↦ g (update (S.piecewise p.1 p.2) a r) - g' a u * r) (C := ε)
          (fun r _ ↦ ((hup (S.piecewise p.1 p.2) a r).sub
            ((hasDerivAt_id r).const_mul (g' a u))).hasDerivWithinAt) (fun r hr ↦ ?_)
          left_mem_uIcc right_mem_uIcc
        · rw [show g (update (S.piecewise p.1 p.2) a (p.1 a))
            - g (update (S.piecewise p.1 p.2) a (p.2 a)) - g' a u * (p.1 a - p.2 a)
            = g (update (S.piecewise p.1 p.2) a (p.1 a)) - g' a u * p.1 a
              - (g (update (S.piecewise p.1 p.2) a (p.2 a)) - g' a u * p.2 a) by ring]
          exact h2.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (p.1 - p.2) a) hε.le)
        · rw [mul_one, ← dist_eq_norm]
          refine (hball ((dist_pi_lt_iff hδ).2 fun i ↦ ?_)).le
          by_cases hi : i = a
          · subst hi
            rw [update_self]
            have hb : Metric.ball (u i) δ = Ioo (u i - δ) (u i + δ) := Real.ball_eq_Ioo _ _
            have h3 : uIcc (p.2 i) (p.1 i) ⊆ Metric.ball (u i) δ := by
              rw [hb]
              exact ordConnected_Ioo.uIcc_subset (hb ▸ hp2 i) (hb ▸ hp1 i)
            exact h3 hr
          · rw [update_of_ne hi]
            by_cases hS : i ∈ S <;> simp [hS, hp1 i, hp2 i]
      · have e : update (S.piecewise p.1 p.2) a (p.2 a) = S.piecewise p.1 p.2 := by
          rw [update_eq_self_iff, Finset.piecewise_eq_of_notMem _ _ _ ha]
        rw [Finset.sum_insert ha, Finset.piecewise_insert, e]
        ring
  rw [hasStrictFDerivAt_iff_isLittleO]
  refine (key Finset.univ).congr_left fun p ↦ ?_
  simp

/-- **Continuous partial derivatives of the second order.** If the partial derivatives `∂ᵢg = g' i`
and `∂ₖ(g' i) = g'' i k` exist and are continuous, then `g` is twice continuously differentiable,
and the entries of its first and second derivative are `g' i` and `g'' k i`. -/
theorem contDiff_two_of_hasLineDerivAt
    (h : ∀ i y, HasLineDerivAt ℝ g (g' i y) y (Pi.single i 1)) (hc : ∀ i, Continuous (g' i))
    (h' : ∀ i k y, HasLineDerivAt ℝ (g' i) (g'' i k y) y (Pi.single k 1))
    (hc' : ∀ i k, Continuous (g'' i k)) :
    ContDiff ℝ 2 g ∧ (∀ i y, fderiv ℝ g y (Pi.single i 1) = g' i y) ∧
      ∀ i k y, fderiv ℝ (fderiv ℝ g) y (Pi.single i 1) (Pi.single k 1) = g'' k i y := by
  have h1 (y : ι → ℝ) := (hasStrictFDerivAt_of_hasLineDerivAt h hc y).hasFDerivAt
  have h2 (i : ι) (y : ι → ℝ) := (hasStrictFDerivAt_of_hasLineDerivAt (h' i) (hc' i) y).hasFDerivAt
  have hC (i : ι) : ContDiff ℝ 1 (g' i) := contDiff_one_iff_fderiv.2
    ⟨fun y ↦ (h2 i y).differentiableAt, by
      rw [show fderiv ℝ (g' i) = _ from funext fun y ↦ (h2 i y).fderiv]
      exact continuous_finsetSum _ fun k _ ↦ (hc' i k).smul continuous_const⟩
  have h3 : fderiv ℝ g = fun y ↦ ∑ i, g' i y • ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : ι ↦ ℝ) i := funext fun y ↦ (h1 y).fderiv
  have h4 : ContDiff ℝ 1 (fderiv ℝ g) := by
    rw [h3]
    exact ContDiff.sum fun i _ ↦ (hC i).smul contDiff_const
  have h5 (i : ι) (y : ι → ℝ) : fderiv ℝ g y (Pi.single i 1) = g' i y := by
    rw [h3]
    simp [Pi.single_apply]
  refine ⟨contDiff_succ_iff_fderiv.2 ⟨fun y ↦ (h1 y).differentiableAt, by simp, h4⟩, h5,
    fun i k y ↦ ?_⟩
  have h6 := ((h4.differentiable one_ne_zero y).hasFDerivAt.clm_apply
    (hasFDerivAt_const (Pi.single k (1 : ℝ)) y)).fderiv
  have h7 : (fun y ↦ fderiv ℝ g y (Pi.single k 1)) = g' k := funext (h5 k)
  rw [h7, (h2 k y).fderiv] at h6
  have h8 := DFunLike.congr_fun h6 (Pi.single i (1 : ℝ))
  simpa [Pi.single_apply] using h8.symm

end MathFinLib
