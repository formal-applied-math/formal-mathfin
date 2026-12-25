/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.AlexandrovTheorem

/-!
# Jensen's lemma on the maxima of semiconvex functions

Let `f + c / 2 * ‖·‖ ^ 2` be convex near `x₀`, and let `f` have a strict local maximum at `x₀`. Tilt
`f` by a small linear function `⟪p, ·⟫`: the tilted function still has a local maximum near `x₀`.
Jensen's lemma says that the points which arise in this way, for `‖p‖ < δ`, have positive measure.
Alexandrov's theorem says that `f` has a second-order expansion at almost every point. So there are
points as near to `x₀` as we like where `f` has an expansion with a small slope and a negative
semidefinite operator.

The proof is elementary. At a maximum `x` of the tilted function the convex function
`F = f + c / 2 * ‖·‖ ^ 2` lies above a plane through `(x, F x)` and below this plane plus the
parabola `c / 2 * ‖· - x‖ ^ 2`. Two such points give `‖p - p'‖ ≤ 3 * |c| * ‖x - x'‖`
(`norm_sub_le_of_tilted_max`). So the set of these points is mapped onto the ball of the tilts by a
Lipschitz map, and it cannot be null.

The maximum must be strict. The function `f (x, y) = -x ^ 2 * exp y` on the plane is smooth and has
a maximum at `0`, but no tilted function `f + ⟪p, ·⟫` has a local maximum off the line `x = 0`,
since the determinant of the Hessian of `f` is `-2 * x ^ 2 * exp (2 * y)`.

## Main results

* `measure_exists_isLocalMax_add_inner_pos`: Jensen's lemma.
* `exists_hasSecondOrderExpansionAt_of_strict_local_max`: Jensen's lemma together with Alexandrov's
  theorem.
* `norm_sub_le_of_tilted_max`: the Lipschitz estimate between tilts and maxima.

## References

* [M. G. Crandall, H. Ishii and P.-L. Lions, *User's guide to viscosity solutions of second order
  partial differential equations*][CrandallIshiiLions1992], Lemma A.3

## Tags

semiconvex function, Jensen's lemma, Alexandrov's theorem, maximum principle, MSC 26B25, MSC 49L25
-/

@[expose] public section

namespace MathFinLib

open Filter Set MeasureTheory Metric
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s : Set E} {f : E → ℝ}
  {c : ℝ} {x₀ : E} {r δ : ℝ}

/-- **The plane below a semiconvex function at a tilted maximum.** If `F = f + c / 2 * ‖·‖ ^ 2` is
convex on the open set `s` and `f + ⟪p, ·⟫` is largest on `s` at `x`, then `F` lies on `s` above the
plane through `(x, F x)` with the slope `c • x - p`. -/
theorem add_inner_le_of_tilted_max (hs : IsOpen s)
    (hf : ConvexOn ℝ s fun x ↦ f x + c / 2 * ‖x‖ ^ 2) {x p z : E} (hx : x ∈ s)
    (hmax : ∀ w ∈ s, f w + ⟪p, w⟫ ≤ f x + ⟪p, x⟫) (hz : z ∈ s) :
    f x + c / 2 * ‖x‖ ^ 2 + ⟪c • x - p, z - x⟫ ≤ f z + c / 2 * ‖z‖ ^ 2 := by
  have hlim : Tendsto (fun t : ℝ ↦ f z + c / 2 * ‖z‖ ^ 2 + t * (c / 2 * ‖z - x‖ ^ 2)) (𝓝[>] 0)
      (𝓝 (f z + c / 2 * ‖z‖ ^ 2)) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  have hmem : ∀ᶠ t : ℝ in 𝓝[>] 0, x - t • (z - x) ∈ s := by
    have h : Tendsto (fun t : ℝ ↦ x - t • (z - x)) (𝓝 0) (𝓝 x) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    exact (h.mono_left nhdsWithin_le_nhds).eventually (hs.mem_nhds hx)
  refine ge_of_tendsto hlim ?_
  filter_upwards [hmem, self_mem_nhdsWithin] with t ht ht0
  have ht0 : 0 < t := ht0
  have h1 := hf.2 hz ht (div_nonneg ht0.le (by positivity : 0 ≤ 1 + t))
    (div_nonneg zero_le_one (by positivity : 0 ≤ 1 + t)) (by field_simp; ring)
  have h2 : (t / (1 + t)) • z + (1 / (1 + t)) • (x - t • (z - x)) = x := by
    have : (1 : ℝ) + t ≠ 0 := by positivity
    rw [← smul_right_inj this, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ this,
      mul_div_cancel₀ _ this]
    module
  have h3 := hmax _ ht
  rw [h2] at h1
  simp only [smul_eq_mul] at h1
  rw [div_mul_eq_mul_div t, div_mul_eq_mul_div 1, ← add_div, le_div_iff₀ (by positivity)] at h1
  rw [inner_sub_right, inner_smul_right] at h3
  rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg ht0.le] at h1
  rw [inner_sub_left, inner_smul_left, conj_trivial]
  have h4 : t * (f x + c / 2 * ‖x‖ ^ 2 + (c * ⟪x, z - x⟫ - ⟪p, z - x⟫)) ≤
      t * (f z + c / 2 * ‖z‖ ^ 2 + t * (c / 2 * ‖z - x‖ ^ 2)) := by nlinarith
  exact le_of_mul_le_mul_left h4 ht0

/-- **Tilts depend on their maxima in a Lipschitz way.** Let `f + c / 2 * ‖·‖ ^ 2` be convex on the
ball of radius `3 * r` around `x₀`, and let `f + ⟪p, ·⟫` and `f + ⟪p', ·⟫` be largest on this ball
at the points `x` and `x'` of the ball of radius `r`. Then `‖p - p'‖ ≤ 3 * |c| * ‖x - x'‖`. In
particular `x` determines `p`. -/
theorem norm_sub_le_of_tilted_max
    (hf : ConvexOn ℝ (ball x₀ (3 * r)) fun x ↦ f x + c / 2 * ‖x‖ ^ 2) {x x' p p' : E}
    (hx : x ∈ ball x₀ r) (hx' : x' ∈ ball x₀ r)
    (hmax : ∀ w ∈ ball x₀ (3 * r), f w + ⟪p, w⟫ ≤ f x + ⟪p, x⟫)
    (hmax' : ∀ w ∈ ball x₀ (3 * r), f w + ⟪p', w⟫ ≤ f x' + ⟪p', x'⟫) :
    ‖p - p'‖ ≤ 3 * |c| * ‖x - x'‖ := by
  have hr : 0 < r := dist_nonneg.trans_lt hx
  have hsub : ball x₀ r ⊆ ball x₀ (3 * r) := ball_subset_ball (by linarith)
  set v := (c • x' - p') - (c • x - p) with hv
  have hd : ‖x - x'‖ < 2 * r := by
    rw [← dist_eq_norm]
    linarith [dist_triangle_right x x' x₀, mem_ball.1 hx, mem_ball.1 hx']
  have key : ‖v‖ ≤ 2 * |c| * ‖x - x'‖ := by
    have hlim : Tendsto (fun t : ℝ ↦ 2 * |c| * t) (𝓝[>] ‖x - x'‖) (𝓝 (2 * |c| * ‖x - x'‖)) :=
      (Continuous.tendsto (by fun_prop) _).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hd] with t ht
    have ht0 : 0 < t := (norm_nonneg _).trans_lt ht.1
    rcases eq_or_ne v 0 with h0 | h0
    · rw [h0, norm_zero]
      positivity
    have hv0 : 0 < ‖v‖ := norm_pos_iff.2 h0
    set z := x' + (t / ‖v‖) • v with hz
    have hzx' : ‖z - x'‖ = t := by
      rw [hz, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hv0.ne']
    have hzs : z ∈ ball x₀ (3 * r) := by
      rw [mem_ball]
      have h1 := dist_triangle z x' x₀
      rw [dist_eq_norm z x', hzx'] at h1
      linarith [mem_ball.1 hx', ht.2]
    have h1 := add_inner_le_of_tilted_max isOpen_ball hf (hsub hx') hmax' hzs
    have h2 := add_inner_le_of_tilted_max isOpen_ball hf (hsub hx) hmax (hsub hx')
    have h3 := hmax z hzs
    have h4 : ‖z - x‖ ≤ 2 * t := by
      have : z - x = (z - x') - (x - x') := by abel
      rw [this]
      linarith [norm_sub_le (z - x') (x - x'), ht.1]
    have h5 : ⟪v, z - x'⟫ = t * ‖v‖ := by
      rw [hz, add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
    have h6 : ‖z‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, z - x⟫ + ‖z - x‖ ^ 2 := by
      rw [← norm_add_sq_real, add_sub_cancel]
    have h7 : ⟪v, z - x'⟫ ≤ c / 2 * ‖z - x‖ ^ 2 := by
      have e1 : ⟪v, z - x'⟫ = ⟪c • x' - p', z - x'⟫ - ⟪c • x - p, z - x'⟫ := inner_sub_left _ _ _
      have e2 : ⟪c • x - p, z - x'⟫ = ⟪c • x - p, z - x⟫ - ⟪c • x - p, x' - x⟫ := by
        rw [← inner_sub_right]
        congr 1
        abel
      have e3 : ⟪c • x - p, z - x⟫ = c * ⟪x, z - x⟫ - (⟪p, z⟫ - ⟪p, x⟫) := by
        rw [inner_sub_left, inner_smul_left, conj_trivial, inner_sub_right p]
      rw [e1, e2, e3]
      rw [h6] at h1
      linarith
    have h8 : c / 2 * ‖z - x‖ ^ 2 ≤ |c| / 2 * (2 * t) ^ 2 := by
      gcongr
      exact le_abs_self c
    have h9 : t * ‖v‖ ≤ t * (2 * |c| * t) := by linarith
    exact le_of_mul_le_mul_left h9 ht0
  have h1 : p - p' = v + c • (x - x') := by
    rw [hv, smul_sub]
    abel
  calc ‖p - p'‖ ≤ ‖v‖ + ‖c • (x - x')‖ := h1 ▸ norm_add_le _ _
    _ ≤ 2 * |c| * ‖x - x'‖ + |c| * ‖x - x'‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        gcongr
    _ = 3 * |c| * ‖x - x'‖ := by ring

variable [FiniteDimensional ℝ E]

/-- **Jensen's lemma.** Let `f + c / 2 * ‖·‖ ^ 2` be convex on a neighbourhood `s` of `x₀`, and let
`f` have a strict local maximum at `x₀`. For all `r, δ > 0` the points of the ball of radius `r`
around `x₀` at which `f + ⟪p, ·⟫` has a local maximum for some `‖p‖ < δ` have positive measure. -/
theorem measure_exists_isLocalMax_add_inner_pos [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] (hf : ConvexOn ℝ s fun x ↦ f x + c / 2 * ‖x‖ ^ 2) (hs : s ∈ 𝓝 x₀)
    (hmax : ∀ᶠ x in 𝓝[≠] x₀, f x < f x₀) (hr : 0 < r) (hδ : 0 < δ) :
    0 < μ {x ∈ ball x₀ r | ∃ p ∈ ball (0 : E) δ, IsLocalMax (fun y ↦ f y + ⟪p, y⟫) x} := by
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem (interior_mem_nhds.2 hs) (eventually_nhdsWithin_iff.1 hmax))
  obtain ⟨ρ, hρ, hρr, hρR⟩ : ∃ ρ, 0 < ρ ∧ ρ ≤ r ∧ 3 * ρ < R :=
    ⟨min r (R / 4), by positivity, min_le_left _ _, by linarith [min_le_right r (R / 4)]⟩
  have hsub : closedBall x₀ (3 * ρ) ⊆ ball x₀ R := closedBall_subset_ball hρR
  have hcont : ContinuousOn f (closedBall x₀ (3 * ρ)) := by
    refine ((hf.continuousOn_interior.mono (hsub.trans fun x hx ↦ (hball hx).1)).sub
      (g := fun x : E ↦ c / 2 * ‖x‖ ^ 2) (by fun_prop)).congr fun x _ ↦ ?_
    simp
  have hconv : ConvexOn ℝ (ball x₀ (3 * ρ)) fun x ↦ f x + c / 2 * ‖x‖ ^ 2 :=
    hf.subset (fun x hx ↦ interior_subset (hball (hsub (ball_subset_closedBall hx))).1)
      (convex_ball _ _)
  -- away from `x₀` the function stays below its maximum by a fixed amount
  obtain ⟨a, ha, hKa⟩ : ∃ a < f x₀, ∀ x ∈ closedBall x₀ (3 * ρ) \ ball x₀ ρ, f x ≤ a := by
    refine IsCompact.exists_forall_le' (α := ℝᵒᵈ) ((isCompact_closedBall _ _).diff isOpen_ball)
      (hcont.mono sdiff_subset) fun x hx ↦ (hball (hsub hx.1)).2 ?_
    rintro rfl
    exact hx.2 (mem_ball_self hρ)
  obtain ⟨δ', hδ', hδδ, hδa⟩ : ∃ δ', 0 < δ' ∧ δ' ≤ δ ∧ δ' * (3 * ρ) < f x₀ - a := by
    refine ⟨min δ ((f x₀ - a) / (6 * ρ)), lt_min hδ (div_pos (by linarith) (by positivity)),
      min_le_left _ _, ?_⟩
    calc _ ≤ (f x₀ - a) / (6 * ρ) * (3 * ρ) := by
          gcongr
          exact min_le_right _ _
      _ = (f x₀ - a) / 2 := by field_simp; ring
      _ < f x₀ - a := by linarith
  let S : Set E := {x ∈ ball x₀ ρ | ∃ p ∈ ball (0 : E) δ',
    ∀ w ∈ ball x₀ (3 * ρ), f w + ⟪p, w⟫ ≤ f x + ⟪p, x⟫}
  have hex (p : E) (hp : p ∈ ball (0 : E) δ') :
      ∃ x ∈ ball x₀ ρ, ∀ w ∈ ball x₀ (3 * ρ), f w + ⟪p, w⟫ ≤ f x + ⟪p, x⟫ := by
    obtain ⟨x, hx, hxmax⟩ := (isCompact_closedBall x₀ (3 * ρ)).exists_isMaxOn
      ⟨x₀, mem_closedBall_self (by positivity)⟩
      (hcont.add (g := fun w ↦ ⟪p, w⟫) (by fun_prop))
    refine ⟨x, ?_, fun w hw ↦ hxmax (ball_subset_closedBall hw)⟩
    by_contra hxρ
    have h1 : f x₀ + ⟪p, x₀⟫ ≤ f x + ⟪p, x⟫ := hxmax (mem_closedBall_self (by positivity))
    have h2 := hKa x ⟨hx, hxρ⟩
    have h3 : ⟪p, x - x₀⟫ ≤ δ' * (3 * ρ) := by
      refine (real_inner_le_norm _ _).trans ?_
      gcongr
      · exact (mem_ball_zero_iff.1 hp).le
      · simpa [dist_eq_norm] using hx
    rw [inner_sub_right] at h3
    linarith
  have hSsub : S ⊆ {x ∈ ball x₀ r | ∃ p ∈ ball (0 : E) δ, IsLocalMax (fun y ↦ f y + ⟪p, y⟫) x} := by
    rintro x ⟨hx, p, hp, hxmax⟩
    refine ⟨ball_subset_ball hρr hx, p, ball_subset_ball hδδ hp, ?_⟩
    filter_upwards [isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hx :
      x ∈ ball x₀ (3 * ρ))] with w hw using hxmax w hw
  by_contra h0
  have hS0 : μ S = 0 := measure_mono_null hSsub (nonpos_iff_eq_zero.1 (not_lt.1 h0))
  choose! P hP hPmax using fun x (hx : x ∈ S) ↦ hx.2
  have hLip : LipschitzOnWith (3 * ‖c‖₊) P S := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx x' hx' ↦ ?_
    simpa [dist_eq_norm] using
      norm_sub_le_of_tilted_max hconv hx.1 hx'.1 (hPmax x hx) (hPmax x' hx')
  have himage : ball (0 : E) δ' ⊆ P '' S := by
    intro p hp
    obtain ⟨x, hx, hxmax⟩ := hex p hp
    have hxS : x ∈ S := ⟨hx, p, hp, hxmax⟩
    refine ⟨x, hxS, ?_⟩
    have := norm_sub_le_of_tilted_max hconv hx hx (hPmax x hxS) hxmax
    simpa [sub_eq_zero] using this
  exact (measure_ball_pos μ (0 : E) hδ').ne'
    (measure_mono_null himage (hLip.addHaar_image_eq_zero hS0))

/-- **Jensen's lemma together with Alexandrov's theorem.** Let `f + c / 2 * ‖·‖ ^ 2` be convex on a
neighbourhood `s` of `x₀`, and let `f` have a strict local maximum at `x₀`. For all `r, δ > 0` there
is a point `x` with `‖x - x₀‖ < r` at which `f` has a second-order expansion with a slope of norm
less than `δ` and a symmetric operator `A` between `-c` and `0`. -/
theorem exists_hasSecondOrderExpansionAt_of_strict_local_max
    (hf : ConvexOn ℝ s fun x ↦ f x + c / 2 * ‖x‖ ^ 2) (hs : s ∈ 𝓝 x₀)
    (hmax : ∀ᶠ x in 𝓝[≠] x₀, f x < f x₀) (hr : 0 < r) (hδ : 0 < δ) :
    ∃ x ∈ ball x₀ r, ∃ p ∈ ball (0 : E) δ, ∃ A : E →L[ℝ] E, A.IsSymmetric ∧
      (∀ h, -c * ‖h‖ ^ 2 ≤ ⟪A h, h⟫ ∧ ⟪A h, h⟫ ≤ 0) ∧ HasSecondOrderExpansionAt f p A x := by
  borelize E
  obtain ⟨r', hr', hball⟩ := Metric.mem_nhds_iff.1 (interior_mem_nhds.2 hs)
  let μ : Measure E := (stdOrthonormalBasis ℝ E).toBasis.addHaar
  have h1 := measure_exists_isLocalMax_add_inner_pos (μ := μ) hf hs hmax (lt_min hr hr') hδ
  have h2 := ae_exists_hasSecondOrderExpansionAt_of_convexOn_add (μ := μ) isOpen_interior
    (hf.subset interior_subset hf.1.interior)
  obtain ⟨x, ⟨hx, q, hq, hloc⟩, hexp⟩ :=
    ((frequently_ae_mem_iff.2 h1.ne').and_eventually h2).exists
  obtain ⟨p, A, hA, hcA, hexpA⟩ := hexp (hball (ball_subset_ball (min_le_right _ _) hx))
  have hplane : HasSecondOrderExpansionAt _ (-q) (0 : E →L[ℝ] E) x :=
    hasSecondOrderExpansionAt_quadratic (p := -q) (z := 0) .zero 0 (by simp)
  have h3 := hexpA.eq_and_inner_le hplane (by simpa using hloc)
  refine ⟨x, ball_subset_ball (min_le_left _ _) hx, p, ?_, A, hA, fun h ↦ ⟨hcA h, ?_⟩, hexpA⟩
  · rw [h3.1]
    simpa using hq
  · simpa using h3.2 h

end MathFinLib
