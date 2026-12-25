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

A function on an open set of `ι → ℝ` whose partial derivatives exist and are continuous there is
strictly differentiable. If its partial derivatives have continuous partial derivatives too, then it
is twice continuously differentiable, and the entries of its second derivative are these partial
derivatives. A partial derivative is a line derivative along a coordinate vector, so nothing is
assumed about the function along other directions.

A function of time and space is of class `C^{1,2}` if it has one continuous derivative in time and
two in space. `HasC12On` is this property with the derivatives named, as `HasDerivAt` is for one
variable.

Mathlib has the corresponding statement for functions of two variables,
`hasStrictFDerivAt_uncurry_coprod`.

## Main definitions

* `MathFinLib.HasC12On`: a function of time and space is of class `C^{1,2}` on a set, with given
  derivatives.

## Main results

* `MathFinLib.hasStrictFDerivAt_of_hasLineDerivAt`
* `MathFinLib.contDiffOn_two_of_hasLineDerivAt`
* `MathFinLib.HasC12On.mul_time`, `MathFinLib.HasC12On.neg`: the function times a factor that
  depends on time, and the function with the opposite sign.
* `MathFinLib.HasC12On.of_scalar`: one state, with the ordinary partial derivatives.

## Tags

partial derivative, line derivative, strict derivative, continuously differentiable, parabolic
regularity, MSC 26B05
-/

@[expose] public section

namespace MathFinLib

open Filter Set Function
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {g : (ι → ℝ) → ℝ} {g' : ι → (ι → ℝ) → ℝ}
  {g'' : ι → ι → (ι → ℝ) → ℝ} {D : Set (ι → ℝ)}

/-- A function with continuous partial derivatives on an open set of `ℝⁿ` is strictly differentiable
at each point of the set. -/
theorem hasStrictFDerivAt_of_hasLineDerivAt (hD : IsOpen D)
    (h : ∀ i, ∀ y ∈ D, HasLineDerivAt ℝ g (g' i y) y (Pi.single i 1))
    (hc : ∀ i, ContinuousOn (g' i) D) {u : ι → ℝ} (hu : u ∈ D) :
    HasStrictFDerivAt g (∑ i, g' i u • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i)
      u := by
  have hup (w : ι → ℝ) (i : ι) (r : ℝ) (hr : update w i r ∈ D) :
      HasDerivAt (fun r ↦ g (update w i r)) (g' i (update w i r)) r := by
    have h1 := h i (update w i r) hr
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
        obtain ⟨δ₁, hδ₁, hball⟩ := Metric.continuousAt_iff.1
          ((hc a).continuousAt (hD.mem_nhds hu)) ε hε
        obtain ⟨δ₂, hδ₂, hsub⟩ := Metric.isOpen_iff.1 hD u hu
        obtain ⟨δ, hδ, h1δ, h2δ⟩ : ∃ δ > 0, δ ≤ δ₁ ∧ δ ≤ δ₂ :=
          ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, min_le_left _ _, min_le_right _ _⟩
        filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds u hδ) (Metric.ball_mem_nhds u hδ)]
          with p hp
        have hp1 := (dist_pi_lt_iff hδ).1 (Metric.mem_ball.1 hp.1)
        have hp2 := (dist_pi_lt_iff hδ).1 (Metric.mem_ball.1 hp.2)
        -- the segment from `p.2 a` to `p.1 a` stays in the ball
        have hmem (r : ℝ) (hr : r ∈ uIcc (p.2 a) (p.1 a)) :
            dist (update (S.piecewise p.1 p.2) a r) u < δ := by
          refine (dist_pi_lt_iff hδ).2 fun i ↦ ?_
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
        have h2 := (convex_uIcc (p.2 a) (p.1 a)).norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun r ↦ g (update (S.piecewise p.1 p.2) a r) - g' a u * r) (C := ε)
          (fun r hr ↦ ((hup (S.piecewise p.1 p.2) a r
            (hsub (Metric.mem_ball.2 ((hmem r hr).trans_le h2δ)))).sub
              ((hasDerivAt_id r).const_mul (g' a u))).hasDerivWithinAt) (fun r hr ↦ ?_)
          left_mem_uIcc right_mem_uIcc
        · rw [show g (update (S.piecewise p.1 p.2) a (p.1 a))
            - g (update (S.piecewise p.1 p.2) a (p.2 a)) - g' a u * (p.1 a - p.2 a)
            = g (update (S.piecewise p.1 p.2) a (p.1 a)) - g' a u * p.1 a
              - (g (update (S.piecewise p.1 p.2) a (p.2 a)) - g' a u * p.2 a) by ring]
          exact h2.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (p.1 - p.2) a) hε.le)
        · rw [mul_one, ← dist_eq_norm]
          exact (hball ((hmem r hr).trans_le h1δ)).le
      · have e : update (S.piecewise p.1 p.2) a (p.2 a) = S.piecewise p.1 p.2 := by
          rw [update_eq_self_iff, Finset.piecewise_eq_of_notMem _ _ _ ha]
        rw [Finset.sum_insert ha, Finset.piecewise_insert, e]
        ring
  rw [hasStrictFDerivAt_iff_isLittleO]
  refine (key Finset.univ).congr_left fun p ↦ ?_
  simp

/-- **Continuous partial derivatives of the second order.** Let the partial derivatives
`∂ᵢg = g' i` and `∂ₖ(g' i) = g'' i k` exist and be continuous on an open set. Then `g` is twice
continuously differentiable there, and the entries of its first and second derivative are `g' i` and
`g'' k i`. -/
theorem contDiffOn_two_of_hasLineDerivAt (hD : IsOpen D)
    (h : ∀ i, ∀ y ∈ D, HasLineDerivAt ℝ g (g' i y) y (Pi.single i 1))
    (hc : ∀ i, ContinuousOn (g' i) D)
    (h' : ∀ i k, ∀ y ∈ D, HasLineDerivAt ℝ (g' i) (g'' i k y) y (Pi.single k 1))
    (hc' : ∀ i k, ContinuousOn (g'' i k) D) :
    ContDiffOn ℝ 2 g D ∧ (∀ i, ∀ y ∈ D, fderiv ℝ g y (Pi.single i 1) = g' i y) ∧
      ∀ i k, ∀ y ∈ D, fderiv ℝ (fderiv ℝ g) y (Pi.single i 1) (Pi.single k 1) = g'' k i y := by
  have h1 {y : ι → ℝ} (hy : y ∈ D) :=
    (hasStrictFDerivAt_of_hasLineDerivAt hD h hc hy).hasFDerivAt
  have h2 (i : ι) {y : ι → ℝ} (hy : y ∈ D) :=
    (hasStrictFDerivAt_of_hasLineDerivAt hD (h' i) (hc' i) hy).hasFDerivAt
  have hC (i : ι) : ContDiffOn ℝ 1 (g' i) D := by
    rw [← zero_add (1 : WithTop ℕ∞), contDiffOn_succ_iff_fderiv_of_isOpen hD, contDiffOn_zero]
    exact ⟨fun y hy ↦ (h2 i hy).differentiableAt.differentiableWithinAt, by simp,
      ContinuousOn.congr (f := fun y ↦ ∑ k, g'' i k y • ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : ι ↦ ℝ) k) (continuousOn_finsetSum _ fun k _ ↦
          (hc' i k).smul continuousOn_const) fun y hy ↦ (h2 i hy).fderiv⟩
  have h4 : ContDiffOn ℝ 1 (fderiv ℝ g) D :=
    ContDiffOn.congr (f := fun y ↦ ∑ i, g' i y • ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : ι ↦ ℝ) i) (ContDiffOn.sum fun i _ ↦ (hC i).smul contDiffOn_const)
        fun y hy ↦ (h1 hy).fderiv
  have h5 (i : ι) (y : ι → ℝ) (hy : y ∈ D) : fderiv ℝ g y (Pi.single i 1) = g' i y := by
    rw [(h1 hy).fderiv]
    simp [Pi.single_apply]
  have h6 : ContDiffOn ℝ (1 + 1) g D := (contDiffOn_succ_iff_fderiv_of_isOpen hD).2
    ⟨fun y hy ↦ (h1 hy).differentiableAt.differentiableWithinAt, by simp, h4⟩
  refine ⟨one_add_one_eq_two (R := WithTop ℕ∞) ▸ h6, h5, fun i k y hy ↦ ?_⟩
  have h7 := (((h4.contDiffAt (hD.mem_nhds hy)).differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const (Pi.single k (1 : ℝ)) y)).fderiv
  have h8 : (fun y ↦ fderiv ℝ g y (Pi.single k 1)) =ᶠ[𝓝 y] g' k := by
    filter_upwards [hD.mem_nhds hy] with z hz using h5 k z hz
  rw [h8.fderiv_eq, (h2 k hy).fderiv] at h7
  have h9 := DFunLike.congr_fun h7 (Pi.single i (1 : ℝ))
  simpa [Pi.single_apply] using h9.symm

/-! ### Functions of time and space -/

section TimeSpace

variable {ι : Type*} [DecidableEq ι]

/-- `f` is of class `C^{1,2}` on the set `U` of times and states: `f_t` is its derivative in time,
`f_x i` the derivative along the `i`-th coordinate, `f_xx i k` the derivative of `f_x i` along the
`k`-th coordinate, and all of them are continuous on `U`. The derivative in time is asked for in the
interior of `U` only, so `U = [0, t] × D` is allowed; for `t = 0` nothing is asked of `f_t` but that
it is continuous. -/
structure HasC12On (f f_t : ℝ × (ι → ℝ) → ℝ) (f_x : ι → ℝ × (ι → ℝ) → ℝ)
    (f_xx : ι → ι → ℝ × (ι → ℝ) → ℝ) (U : Set (ℝ × (ι → ℝ))) : Prop where
  time : ∀ p ∈ interior U, HasLineDerivAt ℝ f (f_t p) p (1, 0)
  space : ∀ i, ∀ p ∈ U, HasLineDerivAt ℝ f (f_x i p) p (0, Pi.single i 1)
  space_space : ∀ i k, ∀ p ∈ U, HasLineDerivAt ℝ (f_x i) (f_xx i k p) p (0, Pi.single k 1)
  continuousOn : ContinuousOn f U
  continuousOn_time : ContinuousOn f_t U
  continuousOn_space : ∀ i, ContinuousOn (f_x i) U
  continuousOn_space_space : ∀ i k, ContinuousOn (f_xx i k) U

variable {f f_t : ℝ × (ι → ℝ) → ℝ} {f_x : ι → ℝ × (ι → ℝ) → ℝ} {f_xx : ι → ι → ℝ × (ι → ℝ) → ℝ}
  {U V : Set (ℝ × (ι → ℝ))}

theorem HasC12On.mono (h : HasC12On f f_t f_x f_xx U) (hV : V ⊆ U) :
    HasC12On f f_t f_x f_xx V where
  time p hp := h.time p (interior_mono hV hp)
  space i p hp := h.space i p (hV hp)
  space_space i k p hp := h.space_space i k p (hV hp)
  continuousOn := h.continuousOn.mono hV
  continuousOn_time := h.continuousOn_time.mono hV
  continuousOn_space i := (h.continuousOn_space i).mono hV
  continuousOn_space_space i k := (h.continuousOn_space_space i k).mono hV

theorem HasC12On.neg (h : HasC12On f f_t f_x f_xx U) :
    HasC12On (fun p ↦ -f p) (fun p ↦ -f_t p) (fun i p ↦ -f_x i p) (fun i k p ↦ -f_xx i k p) U where
  time p hp := (h.time p hp).neg
  space i p hp := (h.space i p hp).neg
  space_space i k p hp := (h.space_space i k p hp).neg
  continuousOn := h.continuousOn.neg
  continuousOn_time := h.continuousOn_time.neg
  continuousOn_space i := (h.continuousOn_space i).neg
  continuousOn_space_space i k := (h.continuousOn_space_space i k).neg

/-- A function of class `C^{1,2}` times a continuously differentiable function of time. -/
theorem HasC12On.mul_time (h : HasC12On f f_t f_x f_xx U) {φ φ' : ℝ → ℝ}
    (hφ : ∀ t, HasDerivAt φ (φ' t) t) (hφ' : Continuous φ') :
    HasC12On (fun p ↦ φ p.1 * f p) (fun p ↦ φ' p.1 * f p + φ p.1 * f_t p)
      (fun i p ↦ φ p.1 * f_x i p) (fun i k p ↦ φ p.1 * f_xx i k p) U := by
  have hc : ContinuousOn (fun p : ℝ × (ι → ℝ) ↦ φ p.1) U :=
    ((continuous_iff_continuousAt.2 fun t ↦ (hφ t).continuousAt).comp continuous_fst).continuousOn
  have hl {v : ℝ × (ι → ℝ) → ℝ} {d : ℝ} {p : ℝ × (ι → ℝ)} {e : ι → ℝ}
      (hv : HasLineDerivAt ℝ v d p (0, e)) :
      HasLineDerivAt ℝ (fun p ↦ φ p.1 * v p) (φ p.1 * d) p (0, e) := by
    simpa [HasLineDerivAt] using HasDerivAt.const_mul (φ p.1) hv
  refine ⟨fun p hp ↦ ?_, fun i p hp ↦ hl (h.space i p hp),
    fun i k p hp ↦ hl (h.space_space i k p hp), hc.mul h.continuousOn,
    ((hφ'.comp continuous_fst).continuousOn.mul h.continuousOn).add (hc.mul h.continuousOn_time),
    fun i ↦ hc.mul (h.continuousOn_space i), fun i k ↦ hc.mul (h.continuousOn_space_space i k)⟩
  have h1 : HasDerivAt (fun r ↦ φ (p.1 + r)) (φ' p.1) 0 :=
    HasDerivAt.comp_const_add p.1 0 (by simpa using hφ p.1)
  simpa [HasLineDerivAt] using h1.fun_mul (h.time p hp)

/-- A function of time and one real state, with the ordinary partial derivatives, as a function of
time and a state with one coordinate. -/
theorem HasC12On.of_scalar {f f_t f_x f_xx : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (ht : ∀ p ∈ interior U, HasDerivAt (fun s ↦ f s p.2) (f_t p.1 p.2) p.1)
    (hx : ∀ p ∈ U, HasDerivAt (fun z ↦ f p.1 z) (f_x p.1 p.2) p.2)
    (hxx : ∀ p ∈ U, HasDerivAt (fun z ↦ f_x p.1 z) (f_xx p.1 p.2) p.2)
    (hc : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) U)
    (hct : ContinuousOn (fun p : ℝ × ℝ ↦ f_t p.1 p.2) U)
    (hcx : ContinuousOn (fun p : ℝ × ℝ ↦ f_x p.1 p.2) U)
    (hcxx : ContinuousOn (fun p : ℝ × ℝ ↦ f_xx p.1 p.2) U) :
    HasC12On (fun p : ℝ × (Unit → ℝ) ↦ f p.1 (p.2 ())) (fun p ↦ f_t p.1 (p.2 ()))
      (fun _ p ↦ f_x p.1 (p.2 ())) (fun _ _ p ↦ f_xx p.1 (p.2 ()))
      ((fun p ↦ (p.1, p.2 ())) ⁻¹' U) := by
  have hP : Continuous fun p : ℝ × (Unit → ℝ) ↦ (p.1, p.2 ()) := by fun_prop
  have hline {v v' : ℝ → ℝ → ℝ} (hv : ∀ p ∈ U, HasDerivAt (fun z ↦ v p.1 z) (v' p.1 p.2) p.2)
      (p : ℝ × (Unit → ℝ)) (hp : (p.1, p.2 ()) ∈ U) :
      HasLineDerivAt ℝ (fun p : ℝ × (Unit → ℝ) ↦ v p.1 (p.2 ())) (v' p.1 (p.2 ())) p
        (0, Pi.single () 1) := by
    have h : HasDerivAt (fun s ↦ v p.1 (p.2 () + s)) (v' p.1 (p.2 ())) 0 :=
      HasDerivAt.comp_const_add (p.2 ()) 0 (by rw [add_zero]; exact hv _ hp)
    simpa [HasLineDerivAt] using h
  refine ⟨fun p hp ↦ ?_, fun _ ↦ hline hx, fun _ _ ↦ hline hxx, hc.comp hP.continuousOn fun _ h ↦ h,
    hct.comp hP.continuousOn fun _ h ↦ h, fun _ ↦ hcx.comp hP.continuousOn fun _ h ↦ h,
    fun _ _ ↦ hcxx.comp hP.continuousOn fun _ h ↦ h⟩
  -- `(s, x) ↦ (s, fun _ ↦ x)` is continuous, so interior points go to interior points
  have hsub {p : ℝ × (Unit → ℝ)}
      (hp : p ∈ interior ((fun p : ℝ × (Unit → ℝ) ↦ (p.1, p.2 ())) ⁻¹' U)) : (p.1, p.2 ()) ∈ U :=
    interior_subset (s := (fun p : ℝ × (Unit → ℝ) ↦ (p.1, p.2 ())) ⁻¹' U) hp
  have hp' : (p.1, p.2 ()) ∈ interior U :=
    interior_maximal (t := (fun q : ℝ × ℝ ↦ ((q.1, fun _ ↦ q.2) : ℝ × (Unit → ℝ))) ⁻¹'
      interior ((fun p : ℝ × (Unit → ℝ) ↦ (p.1, p.2 ())) ⁻¹' U))
      (fun q hq ↦ hsub (p := (q.1, fun _ ↦ q.2)) hq) (isOpen_interior.preimage (by fun_prop)) hp
  have h : HasDerivAt (fun s ↦ f (p.1 + s) (p.2 ())) (f_t p.1 (p.2 ())) 0 :=
    HasDerivAt.comp_const_add p.1 0 (by rw [add_zero]; exact ht _ hp')
  simpa [HasLineDerivAt] using h

end TimeSpace

end MathFinLib
