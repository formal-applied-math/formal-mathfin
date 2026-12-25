/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.Viscosity.TheoremOnSums
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Viscosity solutions of second-order equations

The value function of a control problem need not be differentiable, so it cannot solve its
Hamilton–Jacobi–Bellman equation in the classical sense. A viscosity solution of
`F (x, u, Du, D²u) = 0` is a function `u` for which the equation is tested only where a `C²`
function `φ` touches `u`: from above it must satisfy `F (x, u x, Dφ x, D²φ x) ≤ 0`, from below the
opposite inequality. No derivative of `u` occurs.

The equation is given by a function `F (x, r, p, X)` of the point, the value, the gradient and the
second derivative, which is a continuous linear map from the space to itself. It is degenerate
elliptic if `X ↦ F (x, r, p, X)` is antitone for the Loewner order, as for `F = -tr X`. The
definitions do not ask for this. Without it a classical solution need not be a viscosity solution.

The set `O` on which the equation holds is any set, and "touches" is meant relative to `O`. For an
open set this is the usual notion. At a point of `O` that is not an interior point more test
functions touch, so the definition is a stronger condition there: on `[0, ∞)` the function `u x = x`
is not a subsolution of `u' - 1 = 0` (`not_isViscositySubsolution_id_Ici`). The source uses this for
state constraints. Prescribed boundary values are not part of the definitions.

## Main definitions

* `IsViscositySubsolution`, `IsViscositySupersolution`, `IsViscositySolution`.

## Main results

* `isViscositySupersolution_iff_neg`: supersolutions are the negatives of subsolutions of another
  equation.
* `isViscositySubsolution_iff_superjet`, `isViscositySubsolution_iff_closedSuperjet`,
  `isViscositySupersolution_iff_closedSubjet`: the definitions through jets and closed jets, which
  is the form in which Ishii's lemma applies.
* `isViscositySolution_iff_of_contDiffOn`: for a degenerate elliptic equation a `C²` function on an
  open set is a viscosity solution exactly when it is a classical solution.
* `IsViscositySubsolution.of_relaxedLimit`, `IsViscositySupersolution.of_relaxedLimit`: the upper
  relaxed limit of subsolutions is a subsolution, and the lower one of supersolutions is a
  supersolution.
* `IsViscositySolution.of_tendstoLocallyUniformlyOn`: locally uniform limits of viscosity solutions
  are viscosity solutions of the limit equation, without convergence of any derivative.

## References

* [M. G. Crandall, H. Ishii and P.-L. Lions, *User's guide to viscosity solutions of second order
  partial differential equations*][CrandallIshiiLions1992], sections 2 and 6

## Tags

viscosity solution, degenerate elliptic equation, stability, half-relaxed limit, superjet,
MSC 49L25, MSC 35D40
-/

@[expose] public section

namespace MathFinLib

open Filter Set Metric
open scoped Topology RealInnerProductSpace Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {O : Set E} {u v φ : E → ℝ}
  {x : E}

section General

variable [CompleteSpace E]

/-! ### Definitions -/

/-- `u` is a **viscosity subsolution** of `F (x, u, Du, D²u) = 0` in `O`: it is upper semicontinuous
on `O`, and `F (x, u x, Dφ x, D²φ x) ≤ 0` for every `x ∈ O` and every `C²` function `φ` such that
`u - φ` has a local maximum at `x` relative to `O`. -/
structure IsViscositySubsolution (F : E → ℝ → E → (E →L[ℝ] E) → ℝ) (O : Set E) (u : E → ℝ) :
    Prop where
  upperSemicontinuousOn : UpperSemicontinuousOn u O
  le_zero : ∀ ⦃x⦄, x ∈ O → ∀ ⦃φ : E → ℝ⦄, ContDiff ℝ 2 φ →
    IsLocalMaxOn (fun y ↦ u y - φ y) O x → F x (u x) (∇ φ x) (fderiv ℝ (∇ φ) x) ≤ 0

/-- `v` is a **viscosity supersolution** of `F (x, v, Dv, D²v) = 0` in `O`: it is lower
semicontinuous on `O`, and `0 ≤ F (x, v x, Dφ x, D²φ x)` for every `x ∈ O` and every `C²` function
`φ` such that `v - φ` has a local minimum at `x` relative to `O`. -/
structure IsViscositySupersolution (F : E → ℝ → E → (E →L[ℝ] E) → ℝ) (O : Set E) (v : E → ℝ) :
    Prop where
  lowerSemicontinuousOn : LowerSemicontinuousOn v O
  zero_le : ∀ ⦃x⦄, x ∈ O → ∀ ⦃φ : E → ℝ⦄, ContDiff ℝ 2 φ →
    IsLocalMinOn (fun y ↦ v y - φ y) O x → 0 ≤ F x (v x) (∇ φ x) (fderiv ℝ (∇ φ) x)

/-- A **viscosity solution** of `F (x, u, Du, D²u) = 0` in `O` is a subsolution and a supersolution.
-/
structure IsViscositySolution (F : E → ℝ → E → (E →L[ℝ] E) → ℝ) (O : Set E) (u : E → ℝ) :
    Prop where
  isViscositySubsolution : IsViscositySubsolution F O u
  isViscositySupersolution : IsViscositySupersolution F O u

variable {F : E → ℝ → E → (E →L[ℝ] E) → ℝ}

/-- A viscosity solution is continuous. -/
theorem IsViscositySolution.continuousOn (hu : IsViscositySolution F O u) : ContinuousOn u O :=
  continuousOn_iff_lower_upperSemicontinuousOn.2
    ⟨hu.2.lowerSemicontinuousOn, hu.1.upperSemicontinuousOn⟩

/-! ### Change of sign -/

/-- **Supersolutions are the negatives of subsolutions** of the equation with
`-F (x, -r, -p, -X)`. -/
theorem isViscositySupersolution_iff_neg : IsViscositySupersolution F O v ↔
    IsViscositySubsolution (fun x r p X ↦ -F x (-r) (-p) (-X)) O (-v) := by
  have hneg (φ : E → ℝ) : ∇ (-φ) = -∇ φ := funext fun y ↦ by
    rw [Pi.neg_apply, gradient, gradient, fderiv_neg, map_neg]
  refine ⟨fun h ↦ ⟨h.1.neg, fun x hx φ hφ hmax ↦ ?_⟩,
    fun h ↦ ⟨by simpa using h.1.neg, fun x hx φ hφ hmin ↦ ?_⟩⟩
  · have h1 := h.2 hx (φ := -φ) hφ.neg ?_
    · rw [hneg, fderiv_neg] at h1
      simpa using h1
    · filter_upwards [hmax] with y hy
      simp only [Pi.neg_apply] at hy ⊢
      linarith
  · have h1 := h.2 hx (φ := -φ) hφ.neg ?_
    · rw [hneg, fderiv_neg] at h1
      simpa using h1
    · filter_upwards [hmin] with y hy
      simp only [Pi.neg_apply] at hy ⊢
      linarith

/-! ### Jets and closed jets -/

/-- **Subsolutions through superjets.** If `X ↦ F (x, r, p, X)` is lower semicontinuous, then `u` is
a viscosity subsolution in `O` exactly when it is upper semicontinuous on `O` and
`F (x, u x, p, X) ≤ 0` for all `x ∈ O` and all `(p, X)` in the superjet of `u` at `x` relative to
`O`.

The source defines subsolutions by this condition. The hypothesis on `F` comes from the proof, which
touches with the parabola of the operator `X + 2 ε`. The source's remark that every element of the
superjet is the jet of a `C²` test function, which needs no hypothesis, is not proved. -/
theorem isViscositySubsolution_iff_superjet (hF : ∀ x r p, LowerSemicontinuous (F x r p)) :
    IsViscositySubsolution F O u ↔ UpperSemicontinuousOn u O ∧
      ∀ x ∈ O, ∀ q ∈ superjet O u x, F x (u x) q.1 q.2 ≤ 0 := by
  refine ⟨fun hu ↦ ⟨hu.1, fun x hx q hq ↦ ?_⟩, fun h ↦ ⟨h.1, fun x hx φ hφ hmax ↦ ?_⟩⟩
  · by_contra! hpos
    have hlim : Tendsto (fun ε : ℝ ↦ q.2 + (2 * ε) • (1 : E →L[ℝ] E)) (𝓝[>] 0) (𝓝 q.2) :=
      (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨ε, hε, hε0⟩ := ((hlim.eventually (hF x (u x) q.1 q.2 0 hpos)).and
      self_mem_nhdsWithin).exists
    have hε0 : 0 < ε := hε0
    -- the parabola with the slope `q.1` and the operator `q.2 + 2 ε` touches `u` from above
    have hsym : (q.2 + (2 * ε) • (1 : E →L[ℝ] E)).IsSymmetric :=
      hq.1.add (LinearMap.IsSymmetric.id.smul rfl)
    have hφ : ContDiff ℝ 2 fun y ↦ (0 : ℝ) + ⟪q.1, y - x⟫ +
        ⟪(q.2 + (2 * ε) • (1 : E →L[ℝ] E)) (y - x), y - x⟫ / 2 :=
      have h : ContDiff ℝ 2 fun y : E ↦ y - x := contDiff_id.sub contDiff_const
      (contDiff_const.add (contDiff_const.inner ℝ h)).add
        (((ContinuousLinearMap.contDiff _).comp h).inner ℝ h |>.div_const 2)
    have h1 := (hasSecondOrderExpansionAt_quadratic hsym 0 (x := x) (z := x) (p := q.1) (q := q.1)
      (by simp)).gradient_eq_and_fderiv_gradient_eq hsym hφ.contDiffAt
    have h2 := hu.le_zero hx hφ ?_
    · rw [h1.1, h1.2] at h2
      exact absurd hε (not_lt.2 h2)
    · filter_upwards [hq.2 ε hε0] with y hy
      simp only [sub_self, inner_zero_right, add_apply, smul_apply, one_apply_eq_self,
        inner_add_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq] at hy ⊢
      linarith
  · exact h.2 x hx _ (hφ.contDiffAt.hasSecondOrderExpansionAt.mem_superjet_of_isLocalMaxOn
      hφ.contDiffAt.isSymmetric_fderiv_gradient hmax)

/-- **Subsolutions through closed superjets.** If `F` is lower semicontinuous in all variables, then
`u` is a viscosity subsolution in `O` exactly when it is upper semicontinuous on `O` and
`F (x, u x, p, X) ≤ 0` for all `x ∈ O` and all `(p, X)` in the closed superjet of `u` at `x`
relative to `O`. -/
theorem isViscositySubsolution_iff_closedSuperjet
    (hF : LowerSemicontinuous fun z : E × ℝ × E × (E →L[ℝ] E) ↦ F z.1 z.2.1 z.2.2.1 z.2.2.2) :
    IsViscositySubsolution F O u ↔ UpperSemicontinuousOn u O ∧
      ∀ x ∈ O, ∀ q ∈ closedSuperjet O u x, F x (u x) q.1 q.2 ≤ 0 := by
  have hF' (x : E) (r : ℝ) (p : E) : LowerSemicontinuous (F x r p) :=
    hF.comp (g := fun X : E →L[ℝ] E ↦ (x, r, p, X)) (by fun_prop)
  rw [isViscositySubsolution_iff_superjet hF']
  refine and_congr_right fun _ ↦ ⟨fun h x _ q hq ↦ ?_, fun h x hx q hq ↦
    h x hx q (superjet_subset_closedSuperjet hx hq)⟩
  refine closure_minimal ?_ (hF.isClosed_preimage 0) hq
  rintro ⟨y, r, Q⟩ ⟨hy, hr, hQ⟩
  obtain rfl : r = u y := hr
  exact h y hy Q hQ

/-- **Supersolutions through closed subjets.** If `F` is upper semicontinuous in all variables, then
`v` is a viscosity supersolution in `O` exactly when it is lower semicontinuous on `O` and
`0 ≤ F (x, v x, p, X)` for all `x ∈ O` and all `(p, X)` in the closed subjet of `v` at `x` relative
to `O`. -/
theorem isViscositySupersolution_iff_closedSubjet
    (hF : UpperSemicontinuous fun z : E × ℝ × E × (E →L[ℝ] E) ↦ F z.1 z.2.1 z.2.2.1 z.2.2.2) :
    IsViscositySupersolution F O v ↔ LowerSemicontinuousOn v O ∧
      ∀ x ∈ O, ∀ q ∈ closedSubjet O v x, 0 ≤ F x (v x) q.1 q.2 := by
  rw [isViscositySupersolution_iff_neg, isViscositySubsolution_iff_closedSuperjet
    (LowerSemicontinuous.comp hF.neg (g := fun z : E × ℝ × E × (E →L[ℝ] E) ↦
      (z.1, -z.2.1, -z.2.2.1, -z.2.2.2)) (by fun_prop))]
  refine and_congr ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩
    (forall₂_congr fun x _ ↦ ⟨fun h q hq ↦ ?_, fun h q hq ↦ ?_⟩)
  · simpa using h (-q) hq
  · simpa using h (-q) (by simpa [closedSubjet] using hq)

/-! ### Classical solutions -/

/-- A function which is `Cⁿ` at `x` agrees near `x` with a function which is `Cⁿ` everywhere, on
every space with smooth bump functions. -/
theorem _root_.ContDiffAt.exists_contDiff_eventuallyEq {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [HasContDiffBump V] [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ}
    {φ : V → W} {x : V} (h : ContDiffAt ℝ n φ x) :
    ∃ ψ : V → W, ContDiff ℝ n ψ ∧ ψ =ᶠ[𝓝 x] φ := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h.eventually (by simp))
  let f : ContDiffBump x := ⟨r / 3, r / 2, by positivity, by linarith⟩
  refine ⟨fun y ↦ f y • φ y, contDiff_iff_contDiffAt.2 fun y ↦ ?_, ?_⟩
  · by_cases hy : y ∈ tsupport f
    · rw [f.tsupport_eq] at hy
      exact f.contDiffAt.smul (hball y (closedBall_subset_ball (half_lt_self hr) hy))
    · have h1 : (fun y ↦ f y • φ y) =ᶠ[𝓝 y] fun _ ↦ 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with z hz
        simp [hz]
      exact contDiffAt_const.congr_of_eventuallyEq h1
  · filter_upwards [f.eventuallyEq_one] with y hy
    simp [hy]

/-- In the definition of a subsolution the test function need only be `C²` near the point. -/
theorem IsViscositySubsolution.le_zero_of_contDiffAt (hu : IsViscositySubsolution F O u)
    (hx : x ∈ O) (hφ : ContDiffAt ℝ 2 φ x) (hmax : IsLocalMaxOn (fun y ↦ u y - φ y) O x) :
    F x (u x) (∇ φ x) (fderiv ℝ (∇ φ) x) ≤ 0 := by
  obtain ⟨ψ, hψ, hψφ⟩ := hφ.exists_contDiff_eventuallyEq (n := 2)
  rw [← hψφ.gradient_eq, ← hψφ.gradient.fderiv_eq]
  refine hu.le_zero hx hψ ?_
  filter_upwards [hmax, nhdsWithin_le_nhds hψφ] with y hy h1
  rwa [h1, hψφ.self_of_nhds]

/-- **Classical and viscosity subsolutions.** Let `F` be degenerate elliptic, which means that
`X ↦ F (x, r, p, X)` is antitone for the Loewner order. A function which is `C²` on the open set `O`
is a viscosity subsolution in `O` exactly when `F (x, u, Du, D²u) ≤ 0` at every point of `O`. -/
theorem isViscositySubsolution_iff_of_contDiffOn (hO : IsOpen O)
    (hu : ContDiffOn ℝ 2 u O) (hF : ∀ x r p, Antitone (F x r p)) :
    IsViscositySubsolution F O u ↔ ∀ x ∈ O, F x (u x) (∇ u x) (fderiv ℝ (∇ u) x) ≤ 0 := by
  have hu' (x : E) (hx : x ∈ O) : ContDiffAt ℝ 2 u x := hu.contDiffAt (hO.mem_nhds hx)
  refine ⟨fun h x hx ↦ h.le_zero_of_contDiffAt hx (hu' x hx) ?_, fun h ↦
    ⟨hu.continuousOn.upperSemicontinuousOn, fun x hx φ hφ hmax ↦ ?_⟩⟩
  · exact Eventually.of_forall fun y ↦ by simp
  · have h1 := (hu' x hx).hasSecondOrderExpansionAt.eq_and_inner_le
      hφ.contDiffAt.hasSecondOrderExpansionAt (hmax.isLocalMax (hO.mem_nhds hx))
    rw [← h1.1]
    refine (hF _ _ _ ?_).trans (h x hx)
    exact ⟨hφ.contDiffAt.isSymmetric_fderiv_gradient.sub (hu' x hx).isSymmetric_fderiv_gradient,
      fun k ↦ by simpa [ContinuousLinearMap.reApplyInnerSelf_apply, inner_sub_left] using h1.2 k⟩

/-- **Classical and viscosity supersolutions.** Let `F` be degenerate elliptic, which means that
`X ↦ F (x, r, p, X)` is antitone for the Loewner order. A function which is `C²` on the open set `O`
is a viscosity supersolution in `O` exactly when `0 ≤ F (x, v, Dv, D²v)` at every point of `O`. -/
theorem isViscositySupersolution_iff_of_contDiffOn (hO : IsOpen O)
    (hv : ContDiffOn ℝ 2 v O) (hF : ∀ x r p, Antitone (F x r p)) :
    IsViscositySupersolution F O v ↔ ∀ x ∈ O, 0 ≤ F x (v x) (∇ v x) (fderiv ℝ (∇ v) x) := by
  have hneg : ∇ (-v) = -∇ v := funext fun y ↦ by
    rw [Pi.neg_apply, gradient, gradient, fderiv_neg, map_neg]
  have hF' (x : E) (r : ℝ) (p : E) : Antitone fun X ↦ -F x (-r) (-p) (-X) :=
    fun X Y hXY ↦ neg_le_neg (hF _ _ _ (neg_le_neg hXY))
  rw [isViscositySupersolution_iff_neg,
    isViscositySubsolution_iff_of_contDiffOn (u := -v) hO hv.neg hF', hneg]
  refine forall₂_congr fun x _ ↦ ?_
  rw [fderiv_neg]
  simp

/-- **Classical and viscosity solutions.** Let `F` be degenerate elliptic, which means that
`X ↦ F (x, r, p, X)` is antitone for the Loewner order. A function which is `C²` on the open set `O`
is a viscosity solution in `O` exactly when it solves the equation at every point of `O`. -/
theorem isViscositySolution_iff_of_contDiffOn (hO : IsOpen O)
    (hu : ContDiffOn ℝ 2 u O) (hF : ∀ x r p, Antitone (F x r p)) :
    IsViscositySolution F O u ↔ ∀ x ∈ O, F x (u x) (∇ u x) (fderiv ℝ (∇ u) x) = 0 := by
  refine ⟨fun h x hx ↦ le_antisymm ((isViscositySubsolution_iff_of_contDiffOn hO hu hF).1 h.1 x hx)
    ((isViscositySupersolution_iff_of_contDiffOn hO hu hF).1 h.2 x hx), fun h ↦
    ⟨(isViscositySubsolution_iff_of_contDiffOn hO hu hF).2 fun x hx ↦ (h x hx).le,
      (isViscositySupersolution_iff_of_contDiffOn hO hu hF).2 fun x hx ↦ (h x hx).ge⟩⟩

/-- On a set that is not open a classical solution need not be a viscosity solution: `u x = x`
solves `u' - 1 = 0`, but it is not a viscosity subsolution on `[0, ∞)`, because `2 * x` touches it
from above at `0`. -/
theorem not_isViscositySubsolution_id_Ici :
    ¬ IsViscositySubsolution (fun (_ _ p : ℝ) (_ : ℝ →L[ℝ] ℝ) ↦ p - 1) (Ici 0) id := by
  intro h
  have h1 := h.le_zero (x := 0) self_mem_Ici (φ := fun y ↦ 2 * y) (by fun_prop) (by
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp only [id, mul_zero, sub_zero]
    linarith [mem_Ici.1 hy])
  rw [gradient_eq_deriv', deriv_const_mul_field, deriv_id''] at h1
  norm_num at h1

end General

/-! ### Stability -/

variable [FiniteDimensional ℝ E] {F : E → ℝ → E → (E →L[ℝ] E) → ℝ} {ι : Type*}
  {l : Filter ι} {w : ι → E → ℝ}
  {G : ι → E → ℝ → E → (E →L[ℝ] E) → ℝ}

/-- **Touching points converge.** Let the functions `w n` be upper semicontinuous on the locally
closed set `O`, and let `u` be their upper relaxed limit: `w n z < a` for `z` near `y` and large `n`
whenever `u y < a`, and at `x` the value `u x` is approached. If `φ` is continuous and touches `u`
at `x` from above with a quadratic gap, then for many `n` some `w n - φ` has a local maximum on `O`
at a point `y` near `x` with `w n y` near `u x`. -/
theorem frequently_exists_isLocalMaxOn_sub (hO : IsLocallyClosed O) (hx : x ∈ O)
    (hw : ∀ᶠ n in l, UpperSemicontinuousOn (w n) O)
    (hle : ∀ y ∈ O, ∀ a, u y < a → ∀ᶠ z in l ×ˢ 𝓝[O] y, w z.1 z.2 < a)
    (hge : ∀ a, a < u x → ∃ᶠ z in l ×ˢ 𝓝[O] x, a < w z.1 z.2) (hφ : Continuous φ) {ε : ℝ}
    (hε : 0 < ε) (hmax : IsLocalMaxOn (fun y ↦ u y - φ y + ε * ‖y - x‖ ^ 2) O x) {η : ℝ}
    (hη : 0 < η) :
    ∃ᶠ n in l, ∃ y ∈ O, ‖y - x‖ < η ∧ |w n y - u x| < η ∧
      IsLocalMaxOn (fun y ↦ w n y - φ y) O y := by
  -- a small compact neighbourhood `K` of `x` in `O`
  have hφx : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ y ∈ closedBall x r, |φ y - φ x| < η / 2 := by
    obtain ⟨r, hr, h1⟩ := Metric.continuousAt_iff.1 hφ.continuousAt (η / 2) (half_pos hη)
    filter_upwards [Ioo_mem_nhdsGT hr] with s hs y hy
    exact h1 ((mem_closedBall.1 hy).trans_lt hs.2)
  have hmax' : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ y ∈ O ∩ closedBall x r,
      u y - φ y + ε * ‖y - x‖ ^ 2 ≤ u x - φ x := by
    obtain ⟨r, hr, h1⟩ := Metric.mem_nhdsWithin_iff.1 hmax
    filter_upwards [Ioo_mem_nhdsGT hr] with s hs y hy
    simpa using h1 ⟨closedBall_subset_ball hs.2 hy.2, hy.1⟩
  have hux : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ n in l, ∀ y ∈ O ∩ closedBall x r, w n y < u x + η := by
    obtain ⟨s, hs, t, ht, h1⟩ := mem_prod_iff.1 (hle x hx (u x + η) (by linarith))
    obtain ⟨r, hr, h2⟩ := Metric.mem_nhdsWithin_iff.1 ht
    filter_upwards [Ioo_mem_nhdsGT hr] with q hq
    filter_upwards [hs] with n hn y hy
    exact h1 (mk_mem_prod hn (h2 ⟨closedBall_subset_ball hq.2 hy.2, hy.1⟩))
  have hη' : ∀ᶠ r : ℝ in 𝓝[>] 0, r < η := nhdsWithin_le_nhds (gt_mem_nhds hη)
  obtain ⟨r, hrη, hKc, hφr, hmaxr, huxr, hr⟩ := (hη'.and
    ((hO.eventually_isCompact_inter_closedBall hx).and (hφx.and (hmax'.and
      (hux.and self_mem_nhdsWithin))))).exists
  have hr : 0 < r := hr
  set K := O ∩ closedBall x r with hK
  have hxK : x ∈ K := ⟨hx, mem_closedBall_self hr.le⟩
  -- away from `x` the functions `w n - φ` are small, uniformly on `K`
  have hfar : ∀ᶠ n in l, ∀ y ∈ K, r ≤ ‖y - x‖ → w n y - φ y < u x - φ x - ε * r ^ 2 / 2 := by
    refine hKc.induction_on (p := fun S ↦ ∀ᶠ n in l, ∀ y ∈ S, r ≤ ‖y - x‖ →
      w n y - φ y < u x - φ x - ε * r ^ 2 / 2) (by simp) (fun s t hst ht ↦ ?_)
      (fun s t hs ht ↦ ?_) fun y hy ↦ ?_
    · filter_upwards [ht] with n hn y hy using hn y (hst hy)
    · filter_upwards [hs, ht] with n h1 h2 y hy using hy.elim (h1 y) (h2 y)
    · by_cases hyr : r ≤ ‖y - x‖
      · have h0 := hmaxr y hy
        have h1 : ε * r ^ 2 ≤ ε * ‖y - x‖ ^ 2 := by gcongr
        have h2 : 0 < ε * r ^ 2 := by positivity
        have h3 := hle y hy.1 (u y + ε * r ^ 2 / 4) (by linarith)
        have h4 : ∀ᶠ z in l ×ˢ 𝓝[O] y, φ y - ε * r ^ 2 / 4 < φ z.2 :=
          (tendsto_snd.mono_right nhdsWithin_le_nhds).eventually
            (hφ.continuousAt.eventually_const_lt (by linarith))
        obtain ⟨s, hs, t, ht, h5⟩ := mem_prod_iff.1 (h3.and h4)
        refine ⟨t, nhdsWithin_mono _ inter_subset_left ht, ?_⟩
        filter_upwards [hs] with n hn z hz _
        have := h5 (mk_mem_prod hn hz)
        simp only [mem_ofPred_eq] at this
        linarith [this.1, this.2]
      · refine ⟨{z | ‖z - x‖ < r}, nhdsWithin_le_nhds ?_, Eventually.of_forall fun n z hz h ↦
          absurd h (not_le.2 hz)⟩
        exact (isOpen_lt (by fun_prop) continuous_const).mem_nhds (not_le.1 hyr)
  -- near `x` they are large at some point, for many `n`
  set θ : ℝ := min (ε * r ^ 2 / 2) (η / 2) with hθ
  have hθ0 : 0 < θ := by positivity
  have hnear : ∃ᶠ n in l, ∃ y ∈ K, u x - φ x - θ < w n y - φ y := by
    have h0 : ∀ᶠ y in 𝓝[O] x, φ y < φ x + θ / 2 :=
      nhdsWithin_le_nhds (hφ.continuousAt.eventually_lt_const (by linarith))
    have h1 : ∀ᶠ z in l ×ˢ 𝓝[O] x, φ z.2 < φ x + θ / 2 ∧ z.2 ∈ K :=
      tendsto_snd.eventually (h0.and
        (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (closedBall_mem_nhds x hr))))
    intro hcon
    refine hge (u x - θ / 2) (by linarith) ?_
    filter_upwards [h1, tendsto_fst.eventually hcon] with z hz hz' hz''
    exact hz' ⟨z.2, hz.2, by linarith [hz.1]⟩
  refine ((hnear.and_eventually hfar).and_eventually (huxr.and hw)).mono ?_
  rintro n ⟨⟨⟨y₀, hy₀, h1⟩, h2⟩, h3, h4⟩
  have husc : UpperSemicontinuousOn (fun y ↦ w n y - φ y) K := by
    simp only [sub_eq_add_neg]
    exact (h4.mono inter_subset_left).add hφ.neg.continuousOn.upperSemicontinuousOn
  obtain ⟨y, hyK, hy⟩ := husc.exists_isMaxOn ⟨x, hxK⟩ hKc
  have h5 : u x - φ x - θ < w n y - φ y := h1.trans_le (hy hy₀)
  have h6 : ‖y - x‖ < r := by
    by_contra h
    linarith [h2 y hyK (not_lt.1 h), min_le_left (ε * r ^ 2 / 2) (η / 2)]
  refine ⟨y, hyK.1, h6.trans hrη, abs_lt.2 ⟨?_, by linarith [h3 y hyK]⟩, ?_⟩
  · linarith [(abs_lt.1 (hφr y hyK.2)).1, min_le_right (ε * r ^ 2 / 2) (η / 2)]
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (isOpen_ball.mem_nhds (mem_ball_iff_norm.2 h6))] with z hzO hz
    exact hy ⟨hzO, ball_subset_closedBall hz⟩

/-- **Stability under relaxed limits.** Let `w n` be viscosity subsolutions for `G n` in the locally
closed set `O`, for large `n`. Let `u` be the upper relaxed limit of the `w n` on `O`: `w n z < a`
for `z ∈ O` near `y` and large `n` whenever `u y < a`, and `a < w n z` for some `z ∈ O` arbitrarily
near `y` and arbitrarily large `n` whenever `a < u y`. If `F (x, u x, p, X) > 0` implies `G n > 0`
near `(x, u x, p, X)` for large `n`, then `u` is a viscosity subsolution for `F` in `O`.

The source writes the relaxed limit as the upper limit of `w n z` along `l ×ˢ 𝓝[O] y`. If this is
finite, it has the two properties by `Filter.eventually_lt_of_limsup_lt` and
`Filter.frequently_lt_of_lt_limsup`. -/
theorem IsViscositySubsolution.of_relaxedLimit (hO : IsLocallyClosed O)
    (hw : ∀ᶠ n in l, IsViscositySubsolution (G n) O (w n))
    (hle : ∀ y ∈ O, ∀ a, u y < a → ∀ᶠ z in l ×ˢ 𝓝[O] y, w z.1 z.2 < a)
    (hge : ∀ y ∈ O, ∀ a, a < u y → ∃ᶠ z in l ×ˢ 𝓝[O] y, a < w z.1 z.2)
    (hG : ∀ x ∈ O, ∀ p X, 0 < F x (u x) p X → ∀ᶠ z : ι × E × ℝ × E × (E →L[ℝ] E) in
      l ×ˢ 𝓝 (x, u x, p, X), 0 < G z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) :
    IsViscositySubsolution F O u := by
  refine ⟨fun y hy a hya ↦ ?_, fun x hx φ hφ hmax ↦ ?_⟩
  · obtain ⟨b, hyb, hba⟩ := exists_between hya
    obtain ⟨s, hs, t, ht, h1⟩ := mem_prod_iff.1 (hle y hy b hyb)
    filter_upwards [eventually_eventually_nhdsWithin.2 ht, self_mem_nhdsWithin] with z hz hzO
    refine lt_of_le_of_lt (not_lt.1 fun hbz ↦ ?_) hba
    refine hge z hzO b hbz ?_
    filter_upwards [prod_mem_prod hs hz] with q hq
    exact not_lt.2 (h1 hq).le
  · by_contra! hpos
    obtain ⟨s, hs, t, ht, h1⟩ := mem_prod_iff.1 (hG x hx _ _ hpos)
    have hgrad : ContDiff ℝ 1 (∇ φ) :=
      (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hφ.fderiv_right (m := 1) (by norm_num))
    have hhess : Continuous (fderiv ℝ (∇ φ)) := hgrad.continuous_fderiv (by simp)
    -- the jet of `φ + ε ‖· - x‖ ^ 2` at `y`, together with a value `r`
    let J : ℝ × E × ℝ → E × ℝ × E × (E →L[ℝ] E) := fun q ↦
      (q.2.1, q.2.2, ∇ φ q.2.1 + (2 * q.1) • (q.2.1 - x),
        fderiv ℝ (∇ φ) q.2.1 + (2 * q.1) • (1 : E →L[ℝ] E))
    have hJ : Tendsto J (𝓝 (0, x, u x)) (𝓝 (x, u x, ∇ φ x, fderiv ℝ (∇ φ) x)) :=
      Continuous.tendsto' (by have := hgrad.continuous; fun_prop) _ _ (by simp [J])
    obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhds_iff.1 (hJ ht)
    have hε : 0 < δ / 2 := half_pos hδ
    have hε2 : 0 < δ / 4 := by positivity
    set ε := δ / 2 with hεdef
    let ψ : E → ℝ := fun y ↦ φ y + ε * ‖y - x‖ ^ 2
    have hψ : ContDiff ℝ 2 ψ :=
      hφ.add (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ))
    have hsym : ((2 * ε) • (1 : E →L[ℝ] E)).IsSymmetric :=
      LinearMap.IsSymmetric.id.smul rfl
    have hψjet (y : E) : ∇ ψ y = ∇ φ y + (2 * ε) • (y - x) ∧
        fderiv ℝ (∇ ψ) y = fderiv ℝ (∇ φ) y + (2 * ε) • (1 : E →L[ℝ] E) := by
      refine HasSecondOrderExpansionAt.gradient_eq_and_fderiv_gradient_eq ?_
        (hφ.contDiffAt.isSymmetric_fderiv_gradient.add hsym) hψ.contDiffAt
      refine (hφ.contDiffAt.hasSecondOrderExpansionAt.add (hasSecondOrderExpansionAt_quadratic
        (p := 0) (z := x) hsym 0 (by simp))).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
      simp only [ψ, zero_add, inner_zero_left, smul_apply, one_apply_eq_self, inner_smul_left,
        conj_trivial, real_inner_self_eq_norm_sq]
      ring
    have hmax' : IsLocalMaxOn (fun y ↦ u y - ψ y + ε * ‖y - x‖ ^ 2) O x := by
      filter_upwards [hmax] with y hy
      simp only [ψ, sub_self, norm_zero]
      linarith
    obtain ⟨n, ⟨y, hyO, hyx, hyu, hy⟩, hn, hns⟩ := ((frequently_exists_isLocalMaxOn_sub hO hx
      (hw.mono fun n hn ↦ hn.1) hle (hge x hx) hψ.continuous hε hmax' hδ).and_eventually
        (hw.and hs)).exists
    have h3 := hn.le_zero hyO hψ hy
    rw [(hψjet y).1, (hψjet y).2] at h3
    have h4 : (ε, y, w n y) ∈ ball ((0 : ℝ), x, u x) δ := by
      rw [mem_ball, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff, dist_eq_norm, dist_eq_norm,
        dist_eq_norm, sub_zero, Real.norm_of_nonneg hε.le, Real.norm_eq_abs]
      exact ⟨half_lt_self hδ, hyx, hyu⟩
    exact absurd (h1 (mk_mem_prod hns (h2 h4))) (not_lt.2 h3)

/-- **Stability of supersolutions under relaxed limits.** Let `w n` be viscosity supersolutions for
`G n` in the locally closed set `O`, for large `n`. Let `v` be the lower relaxed limit of the `w n`
on `O`: `a < w n z` for `z ∈ O` near `y` and large `n` whenever `a < v y`, and `w n z < a` for some
`z ∈ O` arbitrarily near `y` and arbitrarily large `n` whenever `v y < a`. If `F (x, v x, p, X) < 0`
implies `G n < 0` near `(x, v x, p, X)` for large `n`, then `v` is a viscosity supersolution for `F`
in `O`. -/
theorem IsViscositySupersolution.of_relaxedLimit (hO : IsLocallyClosed O)
    (hw : ∀ᶠ n in l, IsViscositySupersolution (G n) O (w n))
    (hge : ∀ y ∈ O, ∀ a, a < v y → ∀ᶠ z in l ×ˢ 𝓝[O] y, a < w z.1 z.2)
    (hle : ∀ y ∈ O, ∀ a, v y < a → ∃ᶠ z in l ×ˢ 𝓝[O] y, w z.1 z.2 < a)
    (hG : ∀ x ∈ O, ∀ p X, F x (v x) p X < 0 → ∀ᶠ z : ι × E × ℝ × E × (E →L[ℝ] E) in
      l ×ˢ 𝓝 (x, v x, p, X), G z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 < 0) :
    IsViscositySupersolution F O v := by
  rw [isViscositySupersolution_iff_neg]
  refine .of_relaxedLimit (w := fun n ↦ -w n) hO
    (hw.mono fun n hn ↦ isViscositySupersolution_iff_neg.1 hn) (fun y hy a ha ↦ ?_)
    (fun y hy a ha ↦ ?_) fun x hx p X hpos ↦ ?_
  · filter_upwards [hge y hy (-a) (neg_lt.1 ha)] with z hz using neg_lt.1 hz
  · exact (hle y hy (-a) (lt_neg.1 ha)).mono fun z hz ↦ lt_neg.1 hz
  · have hneg : Tendsto (fun z : E × ℝ × E × (E →L[ℝ] E) ↦ (z.1, -z.2.1, -z.2.2.1, -z.2.2.2))
        (𝓝 (x, -v x, p, X)) (𝓝 (x, v x, -p, -X)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    have h1 := hG x hx (-p) (-X) (by simpa using hpos)
    filter_upwards [(tendsto_id.prodMap hneg).eventually h1] with z hz
    exact neg_pos.2 hz

/-- **Stability of subsolutions under locally uniform limits.** Let `w n` be viscosity subsolutions
for `G n` in the locally closed set `O`, for large `n`. If `w n → u` locally uniformly on `O`,
`G n → F` locally uniformly, and `F` is lower semicontinuous, then `u` is a viscosity subsolution
for `F` in `O`. -/
theorem IsViscositySubsolution.of_tendstoLocallyUniformlyOn [l.NeBot] (hO : IsLocallyClosed O)
    (hw : ∀ᶠ n in l, IsViscositySubsolution (G n) O (w n)) (hwu : TendstoLocallyUniformlyOn w u l O)
    (hG : TendstoLocallyUniformly (fun n (z : E × ℝ × E × (E →L[ℝ] E)) ↦
      G n z.1 z.2.1 z.2.2.1 z.2.2.2) (fun z ↦ F z.1 z.2.1 z.2.2.1 z.2.2.2) l)
    (hF : LowerSemicontinuous fun z : E × ℝ × E × (E →L[ℝ] E) ↦ F z.1 z.2.1 z.2.2.1 z.2.2.2) :
    IsViscositySubsolution F O u := by
  refine .of_relaxedLimit hO hw (fun y hy a hya ↦ ?_) (fun y hy a hya ↦ ?_) fun x hx p X hpos ↦ ?_
  · have hθ : 0 < (a - u y) / 4 := by linarith
    obtain ⟨t, ht, h1⟩ := Metric.tendstoLocallyUniformlyOn_iff.1 hwu _ hθ y hy
    obtain ⟨n, hn, hnt⟩ := (hw.and h1).exists
    have h2 : ∀ᶠ z in 𝓝[O] y, z ∈ t ∧ w n z < w n y + (a - u y) / 4 :=
      Filter.Eventually.and ht (hn.1 y hy _ (by linarith))
    filter_upwards [prod_mem_prod h1 h2] with q hq
    have h3 := abs_lt.1 (hq.1 q.2 hq.2.1)
    have h4 := abs_lt.1 (hnt q.2 hq.2.1)
    have h5 := abs_lt.1 (hnt y (mem_of_mem_nhdsWithin hy ht))
    linarith [hq.2.2, h3.1, h4.2, h5.1]
  · intro hcon
    obtain ⟨s, hs, t, ht, h1⟩ := mem_prod_iff.1 hcon
    obtain ⟨n, hn, hns⟩ := (((hwu.tendsto_at hy).eventually_const_lt hya).and hs).exists
    exact h1 (mk_mem_prod hns (mem_of_mem_nhdsWithin hy ht)) hn
  · obtain ⟨t, ht, h1⟩ := Metric.tendstoLocallyUniformly_iff.1 hG _ (half_pos hpos) (x, u x, p, X)
    filter_upwards [prod_mem_prod h1 (inter_mem ht (hF (x, u x, p, X) _ (half_lt_self hpos)))]
      with q hq
    have h2 := abs_lt.1 (hq.1 q.2 hq.2.1)
    have h3 : F x (u x) p X / 2 < F q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := hq.2.2
    linarith [h2.2]

/-- **Stability of supersolutions under locally uniform limits.** Let `w n` be viscosity
supersolutions for `G n` in the locally closed set `O`, for large `n`. If `w n → v` locally
uniformly on `O`, `G n → F` locally uniformly, and `F` is upper semicontinuous, then `v` is a
viscosity supersolution for `F` in `O`. -/
theorem IsViscositySupersolution.of_tendstoLocallyUniformlyOn [l.NeBot] (hO : IsLocallyClosed O)
    (hw : ∀ᶠ n in l, IsViscositySupersolution (G n) O (w n))
    (hwv : TendstoLocallyUniformlyOn w v l O)
    (hG : TendstoLocallyUniformly (fun n (z : E × ℝ × E × (E →L[ℝ] E)) ↦
      G n z.1 z.2.1 z.2.2.1 z.2.2.2) (fun z ↦ F z.1 z.2.1 z.2.2.1 z.2.2.2) l)
    (hF : UpperSemicontinuous fun z : E × ℝ × E × (E →L[ℝ] E) ↦ F z.1 z.2.1 z.2.2.1 z.2.2.2) :
    IsViscositySupersolution F O v := by
  have hneg : Continuous fun z : E × ℝ × E × (E →L[ℝ] E) ↦ (z.1, -z.2.1, -z.2.2.1, -z.2.2.2) := by
    fun_prop
  rw [isViscositySupersolution_iff_neg]
  exact .of_tendstoLocallyUniformlyOn hO (hw.mono fun n hn ↦ isViscositySupersolution_iff_neg.1 hn)
    (uniformContinuous_neg.comp_tendstoLocallyUniformlyOn hwv)
    (uniformContinuous_neg.comp_tendstoLocallyUniformly (hG.comp _ hneg))
    (LowerSemicontinuous.comp (f := fun z : E × ℝ × E × (E →L[ℝ] E) ↦
      -F z.1 z.2.1 z.2.2.1 z.2.2.2) hF.neg hneg)

/-- **Stability of viscosity solutions.** Let `w n` be viscosity solutions for `G n` in the locally
closed set `O`, for large `n`. If `w n → u` locally uniformly on `O`, `G n → F` locally uniformly,
and `F` is continuous, then `u` is a viscosity solution for `F` in `O`. No derivative of `w n` has
to converge. -/
theorem IsViscositySolution.of_tendstoLocallyUniformlyOn [l.NeBot] (hO : IsLocallyClosed O)
    (hw : ∀ᶠ n in l, IsViscositySolution (G n) O (w n)) (hwu : TendstoLocallyUniformlyOn w u l O)
    (hG : TendstoLocallyUniformly (fun n (z : E × ℝ × E × (E →L[ℝ] E)) ↦
      G n z.1 z.2.1 z.2.2.1 z.2.2.2) (fun z ↦ F z.1 z.2.1 z.2.2.1 z.2.2.2) l)
    (hF : Continuous fun z : E × ℝ × E × (E →L[ℝ] E) ↦ F z.1 z.2.1 z.2.2.1 z.2.2.2) :
    IsViscositySolution F O u :=
  ⟨.of_tendstoLocallyUniformlyOn hO (hw.mono fun _ hn ↦ hn.1) hwu hG hF.lowerSemicontinuous,
    .of_tendstoLocallyUniformlyOn hO (hw.mono fun _ hn ↦ hn.2) hwu hG hF.upperSemicontinuous⟩

end MathFinLib
