/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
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
* `MathFinLib.lipschitzWith_of_hasLineDerivAt`: a function with bounded continuous partial
  derivatives is Lipschitz.
* `MathFinLib.norm_le_add_mul_norm_of_lipschitzWith`: a Lipschitz function grows at most linearly.
* `MathFinLib.contDiffOn_two_of_hasLineDerivAt`
* `MathFinLib.HasC12On.contDiffOn_slice`: at a fixed time the function is `C²` in the state, and
  `f_x` and `f_xx` are the entries of its first and second Fréchet derivative.
* `MathFinLib.HasC12On.mul_time`, `MathFinLib.HasC12On.neg`: the function times a factor that
  depends on time, and the function with the opposite sign.
* `MathFinLib.HasC12OnReal`, `MathFinLib.HasC12On.of_scalar`: one state, with the ordinary partial
  derivatives.
* `MathFinLib.HasC12On.congr_of_eqOn`, `MathFinLib.HasC12On.comp_const_add`: another function with
  the same values, and a shift in time.
* `MathFinLib.HasC12On.of_forall_lt`: from `[a, c] × D` for all `c < b` to `[a, b) × D`.

## Tags

partial derivative, line derivative, strict derivative, continuously differentiable, parabolic
regularity, MSC 26B05
-/

@[expose] public section

namespace MathFinLib

open Filter Set Function
open scoped NNReal Topology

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

/-- **A Lipschitz function grows at most linearly**, with its Lipschitz constant as the slope. For
`f 0 = 0` this is Mathlib's `LipschitzWith.norm_le_mul`. -/
theorem norm_le_add_mul_norm_of_lipschitzWith {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {f : E → F} {K : ℝ≥0} (h : LipschitzWith K f) (x : E) :
    ‖f x‖ ≤ ‖f 0‖ + K * ‖x‖ := by
  have h1 := h.norm_sub_le x 0
  rw [sub_zero] at h1
  exact (norm_le_norm_add_norm_sub' (f x) (f 0)).trans (by gcongr)

/-- The bound `norm_le_add_mul_norm_of_lipschitzWith` with one constant, as a growth condition. -/
theorem norm_le_mul_norm_add_one_of_lipschitzWith {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {f : E → F} {K : ℝ≥0} (h : LipschitzWith K f) (x : E) :
    ‖f x‖ ≤ (‖f 0‖ + K) * (‖x‖ + 1) := by
  linear_combination norm_le_add_mul_norm_of_lipschitzWith h x + K.coe_nonneg
    + mul_nonneg (norm_nonneg (f 0)) (norm_nonneg x)

/-- A function on `ℝ^ι` whose partial derivatives are continuous and at most `C` in absolute value
is Lipschitz with the constant `|ι| C`, for the maximum norm. -/
theorem lipschitzWith_of_hasLineDerivAt {f : (ι → ℝ) → ℝ} {f' : ι → (ι → ℝ) → ℝ}
    (h : ∀ i z, HasLineDerivAt ℝ f (f' i z) z (Pi.single i 1))
    (hc : ∀ i, Continuous (f' i)) {C : ℝ≥0} (hC : ∀ i z, |f' i z| ≤ C) :
    LipschitzWith (Fintype.card ι * C) f := by
  have h1 (z : ι → ℝ) := (hasStrictFDerivAt_of_hasLineDerivAt isOpen_univ (fun i y _ ↦ h i y)
    (fun i ↦ (hc i).continuousOn) (mem_univ z)).hasFDerivAt
  refine lipschitzWith_of_nnNorm_fderiv_le (𝕜 := ℝ) (fun z ↦ (h1 z).differentiableAt) fun z ↦ ?_
  rw [(h1 z).fderiv, ← NNReal.coe_le_coe, coe_nnNorm]
  refine ContinuousLinearMap.opNorm_le_bound _ (NNReal.coe_nonneg _) fun v ↦ ?_
  calc ‖(∑ i, f' i z • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) v‖
      = |∑ i, f' i z * v i| := by simp
    _ ≤ ∑ _i : ι, (C : ℝ) * ‖v‖ := (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]
          exact mul_le_mul (hC i z) (norm_le_pi_norm v i) (abs_nonneg _) C.2)
    _ = _ := by simp [mul_assoc]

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
`k`-th coordinate, and all of them are continuous on `U`. So in `f_xx i k` the first index is the
coordinate of the first differentiation; on the slices of a set `I × D` with `D` open the two
orders agree (`HasC12On.contDiffOn_slice`). The derivative in time is asked for in the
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

/-- At a fixed time a function of class `C^{1,2}` on `I × D`, with `D` open, is twice continuously
differentiable in the state on `D`, and `f_x i`, `f_xx i k` are the entries of its first and second
Fréchet derivative. -/
theorem HasC12On.contDiffOn_slice [Fintype ι] {I : Set ℝ} {D : Set (ι → ℝ)}
    (h : HasC12On f f_t f_x f_xx (I ×ˢ D)) (hD : IsOpen D) {s : ℝ} (hs : s ∈ I) :
    ContDiffOn ℝ 2 (fun y ↦ f (s, y)) D ∧
      (∀ i, ∀ y ∈ D, fderiv ℝ (fun y ↦ f (s, y)) y (Pi.single i 1) = f_x i (s, y)) ∧
      ∀ i k, ∀ y ∈ D, fderiv ℝ (fderiv ℝ fun y ↦ f (s, y)) y (Pi.single i 1) (Pi.single k 1)
        = f_xx i k (s, y) := by
  have h1 := contDiffOn_two_of_hasLineDerivAt hD (g := fun y ↦ f (s, y))
    (g' := fun i y ↦ f_x i (s, y)) (g'' := fun i k y ↦ f_xx i k (s, y))
    (fun i y hy ↦ by simpa [HasLineDerivAt] using h.space i (s, y) ⟨hs, hy⟩)
    (fun i ↦ (h.continuousOn_space i).comp (f := fun y ↦ (s, y)) (by fun_prop)
      fun y hy ↦ ⟨hs, hy⟩)
    (fun i k y hy ↦ by simpa [HasLineDerivAt] using h.space_space i k (s, y) ⟨hs, hy⟩)
    fun i k ↦ (h.continuousOn_space_space i k).comp (f := fun y ↦ (s, y)) (by fun_prop)
      fun y hy ↦ ⟨hs, hy⟩
  refine ⟨h1.1, h1.2.1, fun i k y hy ↦ ?_⟩
  have h2 : IsSymmSndFDerivAt ℝ (fun y ↦ f (s, y)) y :=
    (h1.1.contDiffAt (hD.mem_nhds hy)).isSymmSndFDerivAt (by simp)
  exact (h2 _ _).trans (h1.2.2 k i y hy)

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

/-- **Class `C^{1,2}` for one real state**: `HasC12On` for `f t x` with the derivatives `f_t`,
`f_x`, `f_xx` on the set `U` of pairs `(t, x)`, read on a state with one coordinate.
`HasC12On.of_scalar` gives it from ordinary derivatives. -/
abbrev HasC12OnReal (f f_t f_x f_xx : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  HasC12On (fun p : ℝ × (Unit → ℝ) ↦ f p.1 (p.2 ())) (fun p ↦ f_t p.1 (p.2 ()))
    (fun _ p ↦ f_x p.1 (p.2 ())) (fun _ _ p ↦ f_xx p.1 (p.2 ()))
    ((fun p ↦ (p.1, p.2 ())) ⁻¹' U)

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
    HasC12OnReal f f_t f_x f_xx U := by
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

/-- On an open set the property depends only on the values there. -/
theorem HasC12On.congr_of_eqOn [Finite ι] {f' : ℝ × (ι → ℝ) → ℝ}
    (h : HasC12On f f_t f_x f_xx U) (hU : IsOpen U) (he : EqOn f' f U) :
    HasC12On f' f_t f_x f_xx U := by
  have := Fintype.ofFinite ι
  exact ⟨fun p hp ↦ (h.time p hp).congr_of_eventuallyEq
      (eventually_of_mem (hU.mem_nhds (interior_subset hp)) he),
    fun i p hp ↦ (h.space i p hp).congr_of_eventuallyEq (eventually_of_mem (hU.mem_nhds hp) he),
    h.space_space, h.continuousOn.congr he, h.continuousOn_time, h.continuousOn_space,
    h.continuousOn_space_space⟩

/-- A function of class `C^{1,2}` moved in time. -/
theorem HasC12On.comp_const_add (h : HasC12On f f_t f_x f_xx U) (s : ℝ) :
    HasC12On (fun p ↦ f (s + p.1, p.2)) (fun p ↦ f_t (s + p.1, p.2))
      (fun i p ↦ f_x i (s + p.1, p.2)) (fun i k p ↦ f_xx i k (s + p.1, p.2))
      ((fun p ↦ (s + p.1, p.2)) ⁻¹' U) := by
  have hc : Continuous fun p : ℝ × (ι → ℝ) ↦ (s + p.1, p.2) := by fun_prop
  have hl {v : ℝ × (ι → ℝ) → ℝ} {d : ℝ} {p e : ℝ × (ι → ℝ)}
      (hv : HasLineDerivAt ℝ v d (s + p.1, p.2) e) :
      HasLineDerivAt ℝ (fun p ↦ v (s + p.1, p.2)) d p e := by
    simpa only [HasLineDerivAt, Prod.fst_add, Prod.snd_add, add_assoc, Prod.mk_add_mk,
      Prod.smul_def, Prod.smul_fst, Prod.smul_snd] using hv
  refine ⟨fun p hp ↦ hl (h.time _ ?_), fun i p hp ↦ hl (h.space i _ hp),
    fun i k p hp ↦ hl (h.space_space i k _ hp), h.continuousOn.comp hc.continuousOn fun _ h ↦ h,
    h.continuousOn_time.comp hc.continuousOn fun _ h ↦ h,
    fun i ↦ (h.continuousOn_space i).comp hc.continuousOn fun _ h ↦ h,
    fun i k ↦ (h.continuousOn_space_space i k).comp hc.continuousOn fun _ h ↦ h⟩
  exact (((Homeomorph.addLeft s).prodCongr
    (Homeomorph.refl (ι → ℝ))).preimage_interior U).ge hp

/-- A function that is of class `C^{1,2}` on `[a, c] × D` for each `c < b`, with the same
derivatives, is of class `C^{1,2}` on `[a, b) × D`. -/
theorem HasC12On.of_forall_lt {a b : ℝ} {D : Set (ι → ℝ)}
    (h : ∀ c ∈ Ico a b, HasC12On f f_t f_x f_xx (Icc a c ×ˢ D)) :
    HasC12On f f_t f_x f_xx (Ico a b ×ˢ D) := by
  have key {p : ℝ × (ι → ℝ)} (hp : p ∈ Ico a b ×ˢ D) :
      ∃ c ∈ Ico a b, p.1 < c ∧ p ∈ Icc a c ×ˢ D := by
    obtain ⟨c, hpc, hcb⟩ := exists_between hp.1.2
    exact ⟨c, ⟨hp.1.1.trans hpc.le, hcb⟩, hpc, ⟨hp.1.1, hpc.le⟩, hp.2⟩
  have hcont {v : ℝ × (ι → ℝ) → ℝ} (hv : ∀ c ∈ Ico a b, ContinuousOn v (Icc a c ×ˢ D)) :
      ContinuousOn v (Ico a b ×ˢ D) := fun p hp ↦ by
    obtain ⟨c, hc, hpc, hp'⟩ := key hp
    refine (hv c hc p hp').mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((isOpen_Iio.preimage continuous_fst).mem_nhds hpc)] with q hq hqc
      using ⟨⟨hq.1.1, le_of_lt hqc⟩, hq.2⟩
  refine ⟨fun p hp ↦ ?_, fun i p hp ↦ ?_, fun i k p hp ↦ ?_,
    hcont fun c hc ↦ (h c hc).continuousOn, hcont fun c hc ↦ (h c hc).continuousOn_time,
    fun i ↦ hcont fun c hc ↦ (h c hc).continuousOn_space i,
    fun i k ↦ hcont fun c hc ↦ (h c hc).continuousOn_space_space i k⟩
  · obtain ⟨c, hc, hpc, -⟩ := key (interior_subset hp)
    rw [interior_prod_eq, interior_Ico] at hp
    refine (h c hc).time p ?_
    rw [interior_prod_eq, interior_Icc]
    exact ⟨⟨hp.1.1, hpc⟩, hp.2⟩
  · obtain ⟨c, hc, -, hp'⟩ := key hp
    exact (h c hc).space i p hp'
  · obtain ⟨c, hc, -, hp'⟩ := key hp
    exact (h c hc).space_space i k p hp'

end TimeSpace

end MathFinLib
