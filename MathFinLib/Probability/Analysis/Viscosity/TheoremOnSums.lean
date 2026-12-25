/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.Viscosity.JensenMaximum
public import MathFinLib.Probability.Analysis.Viscosity.SupConvolution
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Topology.LocallyClosed

/-!
# Ishii's lemma: the theorem on sums

Let `u` be upper semicontinuous and `v` lower semicontinuous, and let `u x - v y - φ (x, y)` have a
maximum at `(x, y)`. If `u` and `v` were smooth, the first derivatives would agree with those of `φ`
and the second derivatives would be ordered. Ishii's lemma says that the same holds without any
smoothness, for suitable limits of second-order superjets and subjets. It replaces the second
derivative test in the proof of comparison theorems for viscosity solutions.

The theorem on sums states this for finitely many functions `u i` on spaces `E i`. The proof has
four steps.

* The sup-convolutions of the functions `u i` are semiconvex, and their sum still lies below a
  quadratic polynomial, slightly larger than the one for the `u i` (`sum_supConvolution_le`).
* By Jensen's lemma and Alexandrov's theorem there are points near `x` at which all of them have a
  second-order expansion, with ordered operators (`exists_hasSecondOrderExpansionAt_of_sum_le`).
* These expansions are superjets of the `u i` at points near `x i` (`exists_mem_superjet_near`).
* The operators are bounded, so a subsequence converges.

## Main definitions

* `blockDiagonalOperator`: the operator with given diagonal blocks on a Hilbert sum.

## Main results

* `exists_mem_closedSuperjet_of_mem_superjet_sum`: the theorem on sums, for an element of the
  superjet of the sum.
* `exists_mem_closedSuperjet_of_isLocalMaxOn_sum`: the same with a `C²` test function.
* `blockDiagonalOperator_mem_Icc`: the bounds of the theorem in the order of operators.
* `exists_mem_closedSuperjet_closedSubjet_of_isLocalMaxOn`: Ishii's lemma for the penalty
  `α / 2 * ‖x - y‖ ^ 2`.

## References

* [M. G. Crandall, H. Ishii and P.-L. Lions, *User's guide to viscosity solutions of second order
  partial differential equations*][CrandallIshiiLions1992], Theorem 3.2 and appendix
* [M. G. Crandall and H. Ishii, *The maximum principle for semicontinuous
  functions*][CrandallIshii1990]

## Tags

Ishii's lemma, theorem on sums, superjet, sup-convolution, maximum principle, viscosity solution,
MSC 49L25, MSC 35D40
-/

@[expose] public section

namespace MathFinLib

open Filter Set Metric Asymptotics
open scoped Topology RealInnerProductSpace Gradient

/-! ### Quadratic forms -/

section QuadraticForm

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A symmetric operator with `|⟪T x, x⟫| ≤ C * ‖x‖ ^ 2` for all `x` has norm at most `C`. -/
theorem _root_.ContinuousLinearMap.norm_le_of_abs_inner_le {T : F →L[ℝ] F} (hT : T.IsSymmetric)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, |⟪T x, x⟫| ≤ C * ‖x‖ ^ 2) : ‖T‖ ≤ C := by
  rw [T.norm_eq_iSup_rayleighQuotient hT]
  refine ciSup_le fun x ↦ ?_
  rw [ContinuousLinearMap.rayleighQuotient, abs_div, abs_of_nonneg (sq_nonneg ‖x‖)]
  exact div_le_of_le_mul₀ (sq_nonneg _) hC (h x)

/-- The quadratic form of an operator is at most its norm times `‖v‖ ^ 2`. -/
theorem _root_.ContinuousLinearMap.inner_apply_self_le (T : F →L[ℝ] F) (v : F) :
    ⟪T v, v⟫ ≤ ‖T‖ * ‖v‖ ^ 2 := by
  refine (real_inner_le_norm _ _).trans ?_
  rw [pow_two, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (T.le_opNorm _) (norm_nonneg _)

/-- **The matrix inequality behind the theorem on sums.** The value of the quadratic form of `T` at
`a` is at most its value at `b`, plus `ε * ‖T b‖ ^ 2`, plus `1 / ε + ‖T‖` times `‖a - b‖ ^ 2`. -/
theorem inner_apply_le_add_mul_norm_sub_sq {T : F →L[ℝ] F} (hT : T.IsSymmetric) {ε : ℝ}
    (hε : 0 < ε) (a b : F) :
    ⟪T a, a⟫ ≤ ⟪T b, b⟫ + ε * ‖T b‖ ^ 2 + (1 / ε + ‖T‖) * ‖a - b‖ ^ 2 := by
  have h1 : ⟪T a, a⟫ = ⟪T b, b⟫ + 2 * ⟪T b, a - b⟫ + ⟪T (a - b), a - b⟫ := by
    have h2 := hT (a - b) b
    simp only [ContinuousLinearMap.coe_coe] at h2
    have h3 : a = b + (a - b) := by abel
    conv_lhs => rw [h3, map_add, inner_add_left, inner_add_right, inner_add_right, h2,
      real_inner_comm (T b) (a - b)]
    ring
  have h2 := T.inner_apply_self_le (a - b)
  have h3 : 2 * ⟪T b, a - b⟫ ≤ ε * ‖T b‖ ^ 2 + 1 / ε * ‖a - b‖ ^ 2 := by
    have h4 := real_inner_le_norm (T b) (a - b)
    have h5 := two_mul_le_add_sq (ε * ‖T b‖) ‖a - b‖
    have h6 : ε * (2 * ⟪T b, a - b⟫) ≤ ε * (ε * ‖T b‖ ^ 2 + 1 / ε * ‖a - b‖ ^ 2) := by
      rw [mul_add, ← mul_assoc ε (1 / ε), mul_one_div_cancel hε.ne']
      nlinarith
    exact le_of_mul_le_mul_left h6 hε
  linarith

/-- A nonnegative quadratic form, centred at any point, is convex. -/
theorem convexOn_inner_apply_sub {T : F →L[ℝ] F} (hT : ∀ v, 0 ≤ ⟪T v, v⟫) (x₀ : F) :
    ConvexOn ℝ univ fun x ↦ ⟪T (x - x₀), x - x₀⟫ := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h1 : a • x + b • y - x₀ = a • (x - x₀) + b • (y - x₀) :=
    calc _ = a • x + b • y - (a + b) • x₀ := by rw [hab, one_smul]
      _ = _ := by module
  have h2 : 0 ≤ a * b * ⟪T ((x - x₀) - (y - x₀)), (x - x₀) - (y - x₀)⟫ :=
    mul_nonneg (mul_nonneg ha hb) (hT _)
  simp only [h1, smul_eq_mul, map_add, map_sub, map_smul, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial] at h2 ⊢
  obtain rfl : b = 1 - a := by linarith
  linear_combination h2

/-- Semiconvexity may be tested with a parabola around any point `x₀`: if `f + c / 2 * ‖· - x₀‖ ^ 2`
is convex on `s`, then so is `f + c / 2 * ‖·‖ ^ 2`. -/
theorem convexOn_add_norm_sq_of_sub {s : Set F} {f : F → ℝ} {c : ℝ} {x₀ : F}
    (hf : ConvexOn ℝ s fun x ↦ f x + c / 2 * ‖x - x₀‖ ^ 2) :
    ConvexOn ℝ s fun x ↦ f x + c / 2 * ‖x‖ ^ 2 := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h1 := hf.2 hx hy ha hb hab
  simp only [norm_sub_sq_real, inner_add_left, inner_smul_left, conj_trivial, smul_eq_mul] at h1 ⊢
  obtain rfl : b = 1 - a := by linarith
  linear_combination h1

omit [InnerProductSpace ℝ F] in
/-- A locally closed set in a proper space has compact intersections with the small closed balls
around each of its points. -/
theorem _root_.IsLocallyClosed.eventually_isCompact_inter_closedBall [ProperSpace F] {O : Set F}
    (hO : IsLocallyClosed O) {x : F} (hx : x ∈ O) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, IsCompact (O ∩ closedBall x r) := by
  obtain ⟨U, Z, hU, hZ, rfl⟩ := hO
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 hU x hx.1
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
  have : U ∩ Z ∩ closedBall x r = Z ∩ closedBall x r := by
    rw [inter_assoc]
    exact inter_eq_right.2 fun y hy ↦ hball (closedBall_subset_ball hr.2 hy.2)
  rw [this]
  exact (isCompact_closedBall x r).inter_left hZ

end QuadraticForm

/-! ### Functions on a finite product -/

variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)]

/-- The **block diagonal operator** with the blocks `X i` on the Hilbert sum of the spaces `E i`. -/
noncomputable def blockDiagonalOperator (X : ∀ i, E i →L[ℝ] E i) : PiLp 2 E →L[ℝ] PiLp 2 E :=
  (PiLp.continuousLinearEquiv 2 ℝ E).symm ∘L .piMap X ∘L (PiLp.continuousLinearEquiv 2 ℝ E)

/-- The quadratic form of a block diagonal operator is the sum of the quadratic forms. -/
theorem inner_blockDiagonalOperator (X : ∀ i, E i →L[ℝ] E i) (h : PiLp 2 E) :
    ⟪blockDiagonalOperator X h, h⟫ = ∑ i, ⟪X i (h i), h i⟫ := rfl

/-- Expansions of `v i` at `ξ i` add up to an expansion of `y ↦ ∑ i, v i (y i)` at `ξ`, with the
block diagonal operator. -/
theorem hasSecondOrderExpansionAt_sum {v : ∀ i, E i → ℝ} {p ξ : PiLp 2 E}
    {X : ∀ i, E i →L[ℝ] E i} (h : ∀ i, HasSecondOrderExpansionAt (v i) (p i) (X i) (ξ i)) :
    HasSecondOrderExpansionAt (fun y : PiLp 2 E ↦ ∑ i, v i (y i)) p (blockDiagonalOperator X)
      ξ := by
  have h1 : (fun k : PiLp 2 E ↦ ∑ i, (v i (ξ i + k i) - v i (ξ i) - ⟪p i, k i⟫ -
      ⟪X i (k i), k i⟫ / 2)) =o[𝓝 0] fun k ↦ ‖k‖ ^ 2 := by
    refine IsLittleO.fun_sum fun i _ ↦ ?_
    have h2 : Tendsto (fun k : PiLp 2 E ↦ k i) (𝓝 0) (𝓝 0) :=
      (PiLp.proj 2 E i : PiLp 2 E →L[ℝ] E i).continuous.tendsto' _ _ (by simp)
    refine ((h i).comp_tendsto h2).trans_isBigO (IsBigO.of_bound 1 (Eventually.of_forall ?_))
    intro k
    simp only [Function.comp_apply, norm_pow, norm_norm, one_mul]
    gcongr
    exact PiLp.norm_apply_le k i
  refine h1.congr_left fun k ↦ ?_
  rw [inner_blockDiagonalOperator]
  simp only [PiLp.inner_apply, PiLp.add_apply, Finset.sum_sub_distrib, Finset.sum_div]

/-- The inner product with a vector that has one nonzero component. -/
theorem _root_.PiLp.inner_single_right [DecidableEq ι] (w : PiLp 2 E) (i : ι) (k : E i) :
    ⟪w, PiLp.single 2 i k⟫ = ⟪w i, k⟫ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

omit [∀ i, InnerProductSpace ℝ (E i)] in
/-- A product of closed balls of radius `ρ` lies in the ball of radius `r` of the Hilbert sum if `r`
is larger than `ρ` times the number of factors plus one. -/
theorem _root_.PiLp.mem_ball_of_forall_mem_closedBall {x y : PiLp 2 E} {ρ r : ℝ} (hρ : 0 ≤ ρ)
    (hr : ρ * (Fintype.card ι + 1) < r) (hy : ∀ i, y i ∈ closedBall (x i) ρ) : y ∈ ball x r := by
  have h1 : ‖y - x‖ ≤ ∑ i, ‖(y - x) i‖ := by
    refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ norm_nonneg _
  have h2 : ∑ i, ‖(y - x) i‖ ≤ Fintype.card ι * ρ :=
    (Finset.sum_le_card_nsmul _ _ ρ fun i _ ↦ by simpa [dist_eq_norm] using hy i).trans (by simp)
  rw [mem_ball, dist_eq_norm]
  linarith

/-- An expansion of `y ↦ ∑ i, v i (y i)` at `ξ` gives an expansion of each `v i` at `ξ i`. -/
theorem HasSecondOrderExpansionAt.exists_of_sum {v : ∀ i, E i → ℝ} {p ξ : PiLp 2 E}
    {H : PiLp 2 E →L[ℝ] PiLp 2 E}
    (h : HasSecondOrderExpansionAt (fun y : PiLp 2 E ↦ ∑ i, v i (y i)) p H ξ)
    (hH : H.IsSymmetric) (i : ι) :
    ∃ X : E i →L[ℝ] E i, X.IsSymmetric ∧ HasSecondOrderExpansionAt (v i) (p i) X (ξ i) := by
  classical
  let S : E i →L[ℝ] PiLp 2 E := ((PiLp.continuousLinearEquiv 2 ℝ E).symm :
    (∀ i, E i) →L[ℝ] PiLp 2 E) ∘L ContinuousLinearMap.single ℝ E i
  have hS (k : E i) : S k = PiLp.single 2 i k := rfl
  refine ⟨(PiLp.proj 2 E i : PiLp 2 E →L[ℝ] E i) ∘L H ∘L S, fun a b ↦ ?_, ?_⟩
  · have h1 := hH (S a) (S b)
    have h2 := PiLp.inner_single_right (H (S a)) i b
    have h3 := PiLp.inner_single_right (H (S b)) i a
    simp only [ContinuousLinearMap.coe_coe] at h1 ⊢
    calc _ = ⟪H (S a), S b⟫ := h2.symm
      _ = ⟪S a, H (S b)⟫ := h1
      _ = ⟪H (S b), S a⟫ := real_inner_comm _ _
      _ = _ := h3.trans (real_inner_comm _ _)
  refine (IsLittleO.comp_tendsto h (S.continuous.tendsto' 0 0 (map_zero S))).congr
    (fun k ↦ ?_) fun k ↦ ?_
  · have h2 : ∑ j, v j ((ξ + S k) j) - ∑ j, v j (ξ j) = v i (ξ i + k) - v i (ξ i) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · simp [hS]
      · intro j _ hj
        simp [hS, hj]
      · simp
    simp only [Function.comp_apply, h2]
    rw [hS, PiLp.inner_single_right, PiLp.inner_single_right]
    rfl
  · simp [hS]

variable [∀ i, FiniteDimensional ℝ (E i)]

/-- **The theorem on sums for semiconvex functions.** Let each `V i + c / 2 * ‖· - x i‖ ^ 2` be
convex, and let `∑ i, V i (ξ i) - ⟪D (ξ - x), ξ - x⟫ / 2` have a local maximum at `ξ = x`. Then for
all `r, τ > 0` there is a point `ξ` within `r` of `x` at which every `V i` has a second-order
expansion, with slopes of norm less than `r` and symmetric operators `X i` whose block diagonal
operator is at most `D + τ`. -/
theorem exists_hasSecondOrderExpansionAt_of_sum_le {V : ∀ i, E i → ℝ} {c : ℝ} {x : PiLp 2 E}
    (hV : ∀ i, ConvexOn ℝ univ fun y ↦ V i y + c / 2 * ‖y - x i‖ ^ 2)
    {D : PiLp 2 E →L[ℝ] PiLp 2 E} (hD : D.IsSymmetric)
    (hle : ∀ᶠ ξ in 𝓝 x, ∑ i, V i (ξ i) ≤ ∑ i, V i (x i) + ⟪D (ξ - x), ξ - x⟫ / 2)
    {r τ : ℝ} (hr : 0 < r) (hτ : 0 < τ) :
    ∃ (ξ Q : PiLp 2 E) (X : ∀ i, E i →L[ℝ] E i), ‖ξ - x‖ < r ∧ ‖Q‖ < r ∧
      (∀ i, (X i).IsSymmetric ∧ HasSecondOrderExpansionAt (V i) (Q i) (X i) (ξ i)) ∧
      ∀ h : PiLp 2 E, ∑ i, ⟪X i (h i), h i⟫ ≤ ⟪D h, h⟫ + τ * ‖h‖ ^ 2 := by
  set D' : PiLp 2 E →L[ℝ] PiLp 2 E := D + τ • 1 with hD'def
  have hinner (b : PiLp 2 E) : ⟪D' b, b⟫ = ⟪D b, b⟫ + τ * ‖b‖ ^ 2 := by
    simp [hD'def, inner_add_left, inner_smul_left]
  have hD' : D'.IsSymmetric := hD.add (LinearMap.IsSymmetric.id.smul rfl)
  -- the function to which Jensen's lemma applies
  let g : PiLp 2 E → ℝ := fun ξ ↦ ∑ i, V i (ξ i) - ⟪D' (ξ - x), ξ - x⟫ / 2
  have hgmax : ∀ᶠ ξ in 𝓝[≠] x, g ξ < g x := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hle] with ξ hξ h1
    have h2 : 0 < ‖ξ - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hξ)
    have h3 : 0 < τ / 2 * ‖ξ - x‖ ^ 2 := by positivity
    rw [show g x = ∑ i, V i (x i) by simp [g]]
    simp only [g, hinner]
    linarith
  have hgconv : ConvexOn ℝ univ fun ξ ↦ g ξ + (c + ‖D'‖) / 2 * ‖ξ‖ ^ 2 := by
    refine convexOn_add_norm_sq_of_sub (x₀ := x) ?_
    have h1 : ConvexOn ℝ univ fun ξ : PiLp 2 E ↦ ∑ i, (V i (ξ i) + c / 2 * ‖ξ i - x i‖ ^ 2) := by
      refine ⟨convex_univ, fun a _ b _ s t hs ht hst ↦ ?_⟩
      rw [smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ (hV i).2 (mem_univ (a i)) (mem_univ (b i)) hs ht hst
    let T : PiLp 2 E →L[ℝ] PiLp 2 E := (1 / 2 : ℝ) • (‖D'‖ • 1 - D')
    have hT (v : PiLp 2 E) : ⟪T v, v⟫ = 1 / 2 * (‖D'‖ * ‖v‖ ^ 2 - ⟪D' v, v⟫) := by
      simp [T, inner_smul_left, inner_sub_left]
    have h2 : ConvexOn ℝ univ fun ξ : PiLp 2 E ↦ ⟪T (ξ - x), ξ - x⟫ := by
      refine convexOn_inner_apply_sub (fun v ↦ ?_) x
      rw [hT]
      linarith [D'.inner_apply_self_le v]
    refine (h1.add h2).congr fun ξ _ ↦ ?_
    have h3 : ∑ i, ‖ξ i - x i‖ ^ 2 = ‖ξ - x‖ ^ 2 := (PiLp.norm_sq_eq_of_L2 _ (ξ - x)).symm
    simp only [g, Pi.add_apply, Finset.sum_add_distrib, ← Finset.mul_sum, hT, h3]
    ring
  obtain ⟨ξ, hξ, s, hs, H, hH, hH0, hexp⟩ :=
    exists_hasSecondOrderExpansionAt_of_strict_local_max hgconv univ_mem hgmax
      (r := min r (r / (2 * (‖D'‖ + 1)))) (δ := r / 2) (by positivity) (by positivity)
  rw [mem_ball, dist_eq_norm, lt_min_iff, lt_div_iff₀ (by positivity)] at hξ
  rw [mem_ball_zero_iff] at hs
  have hquad : HasSecondOrderExpansionAt _ (D' (ξ - x)) D' ξ :=
    hasSecondOrderExpansionAt_quadratic (p := 0) (z := x) hD' 0 (by simp)
  have hVexp : HasSecondOrderExpansionAt (fun y : PiLp 2 E ↦ ∑ i, V i (y i)) (s + D' (ξ - x))
      (H + D') ξ :=
    (hexp.add hquad).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp [g])
  choose X hXs hXexp using hVexp.exists_of_sum (hH.add hD')
  refine ⟨ξ, s + D' (ξ - x), X, hξ.1, ?_, fun i ↦ ⟨hXs i, hXexp i⟩, fun k ↦ ?_⟩
  · have h1 := D'.le_opNorm (ξ - x)
    have h2 : ‖s + D' (ξ - x)‖ ≤ ‖s‖ + ‖D' (ξ - x)‖ := norm_add_le _ _
    nlinarith [norm_nonneg (ξ - x)]
  · have h1 : HasSecondOrderExpansionAt g (s + D' (ξ - x) - D' (ξ - x))
        (blockDiagonalOperator X - D') ξ :=
      ((hasSecondOrderExpansionAt_sum hXexp).sub hquad).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp [g])
    have h2 := (h1.eq_and_inner_le hexp (Eventually.of_forall fun y ↦ by simp)).2 k
    rw [sub_apply, inner_sub_left, inner_blockDiagonalOperator, hinner] at h2
    linarith [(hH0 k).2]

omit [∀ i, FiniteDimensional ℝ (E i)] in
/-- **The sup-convolutions of a sum below a quadratic polynomial.** Let `w i` be upper
semicontinuous on the nonempty compact set `K i`, and let
`∑ i, w i (y i) ≤ a + ⟪B (y - x), y - x⟫ / 2` on the product of the `K i`. If `c ≥ 1 / ε + ‖B‖`,
then the sum of the sup-convolutions is at most `a + (⟪B (ξ - x), ξ - x⟫ + ε * ‖B (ξ - x)‖ ^ 2) / 2`
at every point `ξ`. -/
theorem sum_supConvolution_le {K : ∀ i, Set (E i)} (hK : ∀ i, IsCompact (K i))
    (hne : ∀ i, (K i).Nonempty) {w : ∀ i, E i → ℝ} (hw : ∀ i, UpperSemicontinuousOn (w i) (K i))
    {B : PiLp 2 E →L[ℝ] PiLp 2 E} (hB : B.IsSymmetric) {ε c a : ℝ} (hε : 0 < ε)
    (hc : 1 / ε + ‖B‖ ≤ c) {x : PiLp 2 E}
    (hle : ∀ y : PiLp 2 E, (∀ i, y i ∈ K i) → ∑ i, w i (y i) ≤ a + ⟪B (y - x), y - x⟫ / 2)
    (ξ : PiLp 2 E) : ∑ i, supConvolution (K i) c (w i) (ξ i) ≤
      a + (⟪B (ξ - x), ξ - x⟫ + ε * ‖B (ξ - x)‖ ^ 2) / 2 := by
  choose y hyK hyV _ using fun i ↦ exists_supConvolution_eq (hK i) (hne i) (hw i) c (ξ i)
  let Y : PiLp 2 E := WithLp.toLp 2 y
  have h1 := hle Y hyK
  have h2 : ∑ i, supConvolution (K i) c (w i) (ξ i) =
      ∑ i, w i (Y i) - c / 2 * ‖ξ - Y‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hyV i
  have h3 := inner_apply_le_add_mul_norm_sub_sq hB hε (Y - x) (ξ - x)
  have h4 : (1 / ε + ‖B‖) * ‖Y - x - (ξ - x)‖ ^ 2 ≤ c * ‖ξ - Y‖ ^ 2 := by
    rw [sub_sub_sub_cancel_right, norm_sub_rev]
    gcongr
  rw [h2]
  linarith

/-- **The theorem on sums before the limit.** Under the hypotheses of the theorem on sums there are,
for every `η > 0`, points `z i` of `O i` near `x i` and superjets `(q i, X i)` of `u i` at `z i`
with `q i` near `p i`, such that the bounds for the operators `X i` hold up to `η`. -/
theorem exists_mem_superjet_near {O : ∀ i, Set (E i)} (hO : ∀ i, IsLocallyClosed (O i))
    {u : ∀ i, E i → ℝ} (hu : ∀ i, UpperSemicontinuousOn (u i) (O i)) {x : PiLp 2 E}
    (hx : ∀ i, x i ∈ O i) {p : PiLp 2 E} {A : PiLp 2 E →L[ℝ] PiLp 2 E}
    (h : (p, A) ∈ superjet {y | ∀ i, y i ∈ O i} (fun y ↦ ∑ i, u i (y i)) x) {ε : ℝ}
    (hε : 0 < ε) {η : ℝ} (hη : 0 < η) :
    ∃ (z q : ∀ i, E i) (X : ∀ i, E i →L[ℝ] E i), (∀ i, z i ∈ O i ∧ ‖z i - x i‖ < η ∧
        |u i (z i) - u i (x i)| < η ∧ ‖q i - p i‖ < η ∧ (q i, X i) ∈ superjet (O i) (u i) (z i)) ∧
      ∀ k : PiLp 2 E, -(1 / ε + ‖A‖ + η) * ‖k‖ ^ 2 ≤ ∑ i, ⟪X i (k i), k i⟫ ∧
        ∑ i, ⟪X i (k i), k i⟫ ≤ ⟪A k, k⟫ + ε * ‖A k‖ ^ 2 + η * ‖k‖ ^ 2 := by
  -- a small parameter
  obtain ⟨τ, hτ, hτη, hτη'⟩ : ∃ τ, 0 < τ ∧ τ ≤ η ∧ 2 * τ + ε * (2 * ‖A‖ * τ + τ ^ 2) ≤ η := by
    have hpos : 1 ≤ 2 + ε * (2 * ‖A‖ + 1) := by nlinarith [norm_nonneg A]
    have hpos' : 0 < 2 + ε * (2 * ‖A‖ + 1) := by linarith
    refine ⟨min 1 (η / (2 + ε * (2 * ‖A‖ + 1))), by positivity,
      (min_le_right _ _).trans (div_le_self hη.le hpos), ?_⟩
    set τ := min 1 (η / (2 + ε * (2 * ‖A‖ + 1)))
    have h1 : τ ≤ 1 := min_le_left _ _
    have h2 : τ * (2 + ε * (2 * ‖A‖ + 1)) ≤ η := (le_div_iff₀ hpos').1 (min_le_right _ _)
    have h0 : 0 < τ := by positivity
    have h3 : ε * τ ^ 2 ≤ ε * τ := by
      gcongr
      nlinarith
    linarith
  set B : PiLp 2 E →L[ℝ] PiLp 2 E := A + τ • 1 with hBdef
  have hB : B.IsSymmetric := h.1.add (LinearMap.IsSymmetric.id.smul rfl)
  have hBle (v : PiLp 2 E) : ‖B v‖ ≤ ‖A v‖ + τ * ‖v‖ := by
    calc ‖B v‖ ≤ ‖A v‖ + ‖τ • v‖ := norm_add_le _ _
      _ = _ := by rw [norm_smul, Real.norm_of_nonneg hτ.le]
  have hBinner (v : PiLp 2 E) : ⟪B v, v⟫ = ⟪A v, v⟫ + τ * ‖v‖ ^ 2 := by
    simp [hBdef, inner_add_left, inner_smul_left]
  set c := 1 / ε + ‖A‖ + τ with hc
  have hc0 : 0 < c := by positivity
  have hBc : 1 / ε + ‖B‖ ≤ c := by
    have : ‖B‖ ≤ ‖A‖ + τ := B.opNorm_le_bound (by positivity) fun v ↦ by
      linarith [hBle v, A.le_opNorm v]
    linarith
  let D : PiLp 2 E →L[ℝ] PiLp 2 E := B + ε • (B ∘L B)
  have hDinner (b : PiLp 2 E) : ⟪D b, b⟫ = ⟪B b, b⟫ + ε * ‖B b‖ ^ 2 := by
    have h1 := hB (B b) b
    simp only [ContinuousLinearMap.coe_coe] at h1
    simp [D, inner_add_left, inner_smul_left, h1]
  have hD : D.IsSymmetric := by
    refine hB.add fun v w ↦ ?_
    have h1 := hB (B v) w
    have h2 := hB v (B w)
    simp only [ContinuousLinearMap.coe_coe] at h1 h2
    simp [inner_smul_left, inner_smul_right, h1, h2]
  -- compact pieces `K i` of the sets `O i` on which the superjet inequality holds
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 (h.2 (τ / 2) (half_pos hτ))
  obtain ⟨ρ, hρK, hρ⟩ := ((eventually_all.2 fun i ↦
    (hO i).eventually_isCompact_inter_closedBall (hx i)).and
    (Ioo_mem_nhdsGT (show 0 < r / (Fintype.card ι + 1) by positivity))).exists
  let K : ∀ i, Set (E i) := fun i ↦ O i ∩ closedBall (x i) ρ
  have hxK (i : ι) : x i ∈ K i := ⟨hx i, mem_closedBall_self hρ.1.le⟩
  have hne (i : ι) : (K i).Nonempty := ⟨_, hxK i⟩
  -- subtract the slopes and take sup-convolutions
  let w : ∀ i, E i → ℝ := fun i y ↦ u i y - ⟪p i, y⟫
  have hwK (i : ι) : UpperSemicontinuousOn (w i) (K i) := by
    have hcont : Continuous fun y ↦ -⟪p i, y⟫ := by fun_prop
    simpa only [w, sub_eq_add_neg] using
      ((hu i).mono inter_subset_left).add hcont.continuousOn.upperSemicontinuousOn
  have hwle (y : PiLp 2 E) (hy : ∀ i, y i ∈ K i) :
      ∑ i, w i (y i) ≤ ∑ i, w i (x i) + ⟪B (y - x), y - x⟫ / 2 := by
    have h1 : ∑ i, u i (y i) ≤ ∑ i, u i (x i) + ⟪p, y - x⟫ + ⟪A (y - x), y - x⟫ / 2 +
        τ / 2 * ‖y - x‖ ^ 2 := hball ⟨PiLp.mem_ball_of_forall_mem_closedBall hρ.1.le
          ((lt_div_iff₀ (by positivity)).1 hρ.2) fun i ↦ (hy i).2, fun i ↦ (hy i).1⟩
    rw [inner_sub_right, PiLp.inner_apply, PiLp.inner_apply] at h1
    simp only [w, Finset.sum_sub_distrib, hBinner]
    linarith
  let V : ∀ i, E i → ℝ := fun i ↦ supConvolution (K i) c (w i)
  have hVle (ξ : PiLp 2 E) :
      ∑ i, V i (ξ i) ≤ ∑ i, w i (x i) + ⟪D (ξ - x), ξ - x⟫ / 2 := by
    rw [hDinner]
    exact sum_supConvolution_le hρK hne hwK hB hε hBc hwle ξ
  have hVx (i : ι) : V i (x i) = w i (x i) := by
    have h1 (i : ι) : w i (x i) ≤ V i (x i) := by
      simpa using sub_le_supConvolution (c := c) (hρK i) (hwK i) (hxK i) (x i)
    have h2 : ∑ i, V i (x i) ≤ ∑ i, w i (x i) := by simpa using hVle x
    exact ((Finset.sum_eq_sum_iff_of_le fun i _ ↦ h1 i).1
      (le_antisymm (Finset.sum_le_sum fun i _ ↦ h1 i) h2) i (Finset.mem_univ i)).symm
  -- points with expansions, and the points where the suprema are attained
  have hV (i : ι) : ConvexOn ℝ univ fun y ↦ V i y + c / 2 * ‖y - x i‖ ^ 2 :=
    convexOn_supConvolution_add (hρK i) (hne i) (hwK i) c (x i)
  choose ξ Q X hξ hQ hXexp hXle using fun n : ℕ ↦
    exists_hasSecondOrderExpansionAt_of_sum_le hV hD
      (Eventually.of_forall fun ξ ↦ by simpa only [hVx] using hVle ξ)
      (r := 1 / ((n : ℝ) + 1)) (by positivity) hτ
  choose z hzK hslope hval hjet hlow using fun n i ↦
    exists_mem_superjet_of_mem_superjet_supConvolution (hρK i) (hne i) (hwK i)
      ((hXexp n i).2.mem_superjet_of_isLocalMaxOn (hXexp n i).1 (O := univ) (u := V i)
        (Eventually.of_forall fun y ↦ by simp))
  have hone : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hξx : Tendsto ξ atTop (𝓝 x) := tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hξ n).le) hone)
  have hQ0 : Tendsto Q atTop (𝓝 0) := squeeze_zero_norm (fun n ↦ (hQ n).le) hone
  have hcoord {y : ℕ → PiLp 2 E} {a : PiLp 2 E} (hy : Tendsto y atTop (𝓝 a)) (i : ι) :
      Tendsto (fun n ↦ y n i) atTop (𝓝 (a i)) :=
    ((PiLp.proj 2 E i : PiLp 2 E →L[ℝ] E i).continuous.tendsto a).comp hy
  have hzx (i : ι) : Tendsto (fun n ↦ z n i) atTop (𝓝 (x i)) := by
    have h1 := (hcoord hξx i).add ((hcoord hQ0 i).const_smul c⁻¹)
    simp only [PiLp.zero_apply, smul_zero, add_zero] at h1
    refine h1.congr fun n ↦ ?_
    rw [hslope n i, inv_smul_smul₀ hc0.ne', add_sub_cancel]
  have huz (i : ι) : Tendsto (fun n ↦ u i (z n i)) atTop (𝓝 (u i (x i))) := by
    have hVc : Continuous (V i) := by
      have h1 := (continuousOn_univ.1 ((hV i).continuousOn isOpen_univ)).sub
        (show Continuous fun y : E i ↦ c / 2 * ‖y - x i‖ ^ 2 by fun_prop)
      exact h1.congr fun y ↦ by simp [V, K]
    have h1 := ((hVc.tendsto (x i)).comp (hcoord hξx i)).add
      ((((hcoord hξx i).sub (hzx i)).norm.pow 2).const_mul (c / 2))
    have h2 := h1.add ((tendsto_const_nhds (x := p i)).inner (hzx i))
    rw [hVx] at h2
    simp only [sub_self, norm_zero, w, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero, sub_add_cancel] at h2
    refine h2.congr fun n ↦ ?_
    have h3 : V i (ξ n i) = w i (z n i) - c / 2 * ‖ξ n i - z n i‖ ^ 2 := hval n i
    simp only [Function.comp_apply, h3, w]
    ring
  -- one index at which everything is close
  have hev : ∀ᶠ n in atTop, ∀ i, z n i ∈ ball (x i) ρ ∧ z n i ∈ ball (x i) η ∧
      u i (z n i) ∈ ball (u i (x i)) η ∧ Q n i ∈ ball (0 : E i) η :=
    eventually_all.2 fun i ↦ ((hzx i).eventually (ball_mem_nhds _ hρ.1)).and
      (((hzx i).eventually (ball_mem_nhds _ hη)).and (((huz i).eventually (ball_mem_nhds _ hη)).and
        ((hcoord hQ0 i).eventually (ball_mem_nhds _ hη))))
  obtain ⟨n, hn⟩ := hev.exists
  refine ⟨z n, fun i ↦ Q n i + p i, X n, fun i ↦ ⟨(hzK n i).1, mem_ball_iff_norm.1 (hn i).2.1,
    mem_ball_iff_norm.1 (hn i).2.2.1, ?_, ?_⟩, fun k ↦ ⟨?_, ?_⟩⟩
  · simpa using (hn i).2.2.2
  · have haff : HasSecondOrderExpansionAt (fun y ↦ ⟪p i, y⟫) (p i) (0 : E i →L[ℝ] E i) (z n i) := by
      simpa using hasSecondOrderExpansionAt_quadratic (p := p i) (q := p i) (x := z n i)
        (A := (0 : E i →L[ℝ] E i)) (z := 0) .zero 0 (by simp)
    have h1 := add_mem_superjet (hjet n i) haff .zero
    simp only [w, sub_add_cancel, add_zero] at h1
    refine superjet_subset_of_nhdsWithin_le ?_ h1
    exact (nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (mem_of_superset
      (isOpen_ball.mem_nhds (hn i).1) ball_subset_closedBall))).ge
  · calc -(1 / ε + ‖A‖ + η) * ‖k‖ ^ 2 ≤ -c * ‖k‖ ^ 2 := by
          gcongr
          linarith
      _ = ∑ i, -c * ‖k i‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ hlow n i (k i)
  · have h1 : ‖B k‖ ^ 2 ≤ ‖A k‖ ^ 2 + (2 * ‖A‖ * τ + τ ^ 2) * ‖k‖ ^ 2 := by
      calc ‖B k‖ ^ 2 ≤ (‖A k‖ + τ * ‖k‖) ^ 2 := by
            gcongr
            exact hBle k
        _ = ‖A k‖ ^ 2 + 2 * ‖A k‖ * (τ * ‖k‖) + (τ * ‖k‖) ^ 2 := by ring
        _ ≤ ‖A k‖ ^ 2 + 2 * (‖A‖ * ‖k‖) * (τ * ‖k‖) + (τ * ‖k‖) ^ 2 := by
            gcongr
            exact A.le_opNorm k
        _ = _ := by ring
    have h2 := mul_le_mul_of_nonneg_left h1 hε.le
    have h3 := mul_le_mul_of_nonneg_right hτη' (sq_nonneg ‖k‖)
    have h4 := hXle n k
    rw [hDinner, hBinner] at h4
    linarith

/-- **The theorem on sums** (Crandall and Ishii). Let `u i` be upper semicontinuous on the locally
closed set `O i` of the finite-dimensional space `E i`, for `i` in a finite index set, and let
`(p, A)` belong to the superjet of `y ↦ ∑ i, u i (y i)` at a point `x` of the product. Then for
every `ε > 0` there are operators `X i` such that `(p i, X i)` belongs to the closed superjet of
`u i` at `x i` and the block diagonal operator with the blocks `X i` lies between `-(1 / ε + ‖A‖)`
and `A + ε * A ^ 2`.

The bounds are written with quadratic forms; `‖A k‖ ^ 2` is the one of `A ^ 2`, as `A` is symmetric.
The same bounds in the order of operators are `blockDiagonalOperator_mem_Icc`. -/
theorem exists_mem_closedSuperjet_of_mem_superjet_sum {O : ∀ i, Set (E i)}
    (hO : ∀ i, IsLocallyClosed (O i))
    {u : ∀ i, E i → ℝ} (hu : ∀ i, UpperSemicontinuousOn (u i) (O i)) {x : PiLp 2 E}
    (hx : ∀ i, x i ∈ O i) {p : PiLp 2 E} {A : PiLp 2 E →L[ℝ] PiLp 2 E}
    (h : (p, A) ∈ superjet {y | ∀ i, y i ∈ O i} (fun y ↦ ∑ i, u i (y i)) x) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ X : ∀ i, E i →L[ℝ] E i, (∀ i, (p i, X i) ∈ closedSuperjet (O i) (u i) (x i)) ∧
      ∀ k : PiLp 2 E, -(1 / ε + ‖A‖) * ‖k‖ ^ 2 ≤ ∑ i, ⟪X i (k i), k i⟫ ∧
        ∑ i, ⟪X i (k i), k i⟫ ≤ ⟪A k, k⟫ + ε * ‖A k‖ ^ 2 := by
  classical
  choose z q X hz hX using fun n : ℕ ↦ exists_mem_superjet_near hO hu hx h hε
    (η := 1 / ((n : ℝ) + 1)) (by positivity)
  have hone : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  -- the operators stay in a compact set
  set C := 1 / ε + ‖A‖ + 1 + ε * ‖A‖ ^ 2 with hC
  have hC0 : 0 ≤ C := by positivity
  have hXC (n : ℕ) (i : ι) : ‖X n i‖ ≤ C := by
    refine ContinuousLinearMap.norm_le_of_abs_inner_le (hz n i).2.2.2.2.1 hC0 fun k ↦ ?_
    have h1 := hX n (PiLp.single 2 i k)
    have h2 : ∑ j, ⟪X n j ((PiLp.single 2 i k : PiLp 2 E) j), (PiLp.single 2 i k : PiLp 2 E) j⟫ =
        ⟪X n i k, k⟫ := by
      rw [← inner_blockDiagonalOperator, PiLp.inner_single_right]
      simp [blockDiagonalOperator]
    have h3 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [n.cast_nonneg (α := ℝ)]
    have h4 : ‖(PiLp.single 2 i k : PiLp 2 E)‖ = ‖k‖ := PiLp.norm_single ..
    have h5 := A.le_opNorm (PiLp.single 2 i k)
    have h6 := real_inner_le_norm (A (PiLp.single 2 i k)) (PiLp.single 2 i k)
    rw [h4] at h5 h6
    rw [h2, h4] at h1
    have h7 : ‖A (PiLp.single 2 i k)‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖k‖ ^ 2 := by
      rw [← mul_pow]
      gcongr
    have h8 : ‖A (PiLp.single 2 i k)‖ * ‖k‖ ≤ ‖A‖ * ‖k‖ ^ 2 := by
      rw [pow_two, ← mul_assoc]
      gcongr
    have h9 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖k‖)
    have h10 := mul_le_mul_of_nonneg_left h7 hε.le
    have h11 : 0 ≤ 1 / ε * ‖k‖ ^ 2 := by positivity
    have h12 : 0 ≤ ε * (‖A‖ ^ 2 * ‖k‖ ^ 2) := by positivity
    rw [hC, abs_le]
    constructor <;> linarith [h1.1, h1.2]
  have : ProperSpace (∀ i, E i →L[ℝ] E i) := FiniteDimensional.proper_real _
  obtain ⟨X₀, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : ∀ i, E i →L[ℝ] E i) C).tendsto_subseq
    (x := X) fun n ↦ mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg hC0).2 (hXC n))
  have hone' := hone.comp hφ.tendsto_atTop
  have hXi (i : ι) : Tendsto (fun n ↦ X (φ n) i) atTop (𝓝 (X₀ i)) := (tendsto_pi_nhds.1 hlim) i
  refine ⟨X₀, fun i ↦ mem_closedSuperjet_iff_exists_seq.2 ⟨fun n ↦ z (φ n) i,
    fun n ↦ (q (φ n) i, X (φ n) i), fun n ↦ ⟨(hz (φ n) i).1, (hz (φ n) i).2.2.2.2⟩, ?_, ?_, ?_⟩,
    fun k ↦ ⟨?_, ?_⟩⟩
  · refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ (hz (φ n) i).2.1.le) hone')
  · refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ (hz (φ n) i).2.2.1.le) hone')
  · exact (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ (hz (φ n) i).2.2.2.1.le) hone')).prodMk_nhds (hXi i)
  all_goals
    have hsum : Tendsto (fun n ↦ ∑ i, ⟪X (φ n) i (k i), k i⟫) atTop (𝓝 (∑ i, ⟪X₀ i (k i), k i⟫)) :=
      tendsto_finsetSum _ fun i _ ↦
        (((ContinuousLinearMap.apply ℝ (E i) (k i)).continuous.tendsto _).comp (hXi i)).inner
          tendsto_const_nhds
  · have h1 : Tendsto (fun n ↦ -(1 / ε + ‖A‖ + 1 / ((φ n : ℝ) + 1)) * ‖k‖ ^ 2) atTop
        (𝓝 (-(1 / ε + ‖A‖ + 0) * ‖k‖ ^ 2)) := ((hone'.const_add _).neg).mul_const _
    rw [add_zero] at h1
    exact le_of_tendsto_of_tendsto' h1 hsum fun n ↦ (hX (φ n) k).1
  · have h1 : Tendsto (fun n ↦ ⟪A k, k⟫ + ε * ‖A k‖ ^ 2 + 1 / ((φ n : ℝ) + 1) * ‖k‖ ^ 2) atTop
        (𝓝 (⟪A k, k⟫ + ε * ‖A k‖ ^ 2 + 0 * ‖k‖ ^ 2)) := (hone'.mul_const _).const_add _
    rw [zero_mul, add_zero] at h1
    exact le_of_tendsto_of_tendsto' hsum h1 fun n ↦ (hX (φ n) k).2

/-- **The bounds of the theorem on sums in the order of operators.** For symmetric operators `X i`
and `A` the two inequalities between quadratic forms in
`exists_mem_closedSuperjet_of_mem_superjet_sum` say that the block diagonal operator lies between
`-(1 / ε + ‖A‖)` and `A + ε * A ^ 2`; here `C` is any constant in place of `1 / ε + ‖A‖`. -/
theorem blockDiagonalOperator_mem_Icc {X : ∀ i, E i →L[ℝ] E i} (hX : ∀ i, (X i).IsSymmetric)
    {A : PiLp 2 E →L[ℝ] PiLp 2 E} (hA : A.IsSymmetric) {C ε : ℝ} :
    blockDiagonalOperator X ∈ Icc (-C • 1) (A + ε • (A ∘L A)) ↔
      ∀ k : PiLp 2 E, -C * ‖k‖ ^ 2 ≤ ∑ i, ⟪X i (k i), k i⟫ ∧
        ∑ i, ⟪X i (k i), k i⟫ ≤ ⟪A k, k⟫ + ε * ‖A k‖ ^ 2 := by
  have hXs : (blockDiagonalOperator X).IsSymmetric := fun v w ↦
    show ∑ i, ⟪X i (v i), w i⟫ = ∑ i, ⟪v i, X i (w i)⟫ from
      Finset.sum_congr rfl fun i _ ↦ hX i (v i) (w i)
  have hAA (v w : PiLp 2 E) : ⟪A (A v), w⟫ = ⟪A v, A w⟫ := hA (A v) w
  have hAs : (A + ε • (A ∘L A)).IsSymmetric := hA.add fun v w ↦ by
    have h1 : ⟪A v, A w⟫ = ⟪v, A (A w)⟫ := hA v (A w)
    simp [inner_smul_left, inner_smul_right, hAA, h1]
  have h1 : (blockDiagonalOperator X - -C • 1).IsSymmetric :=
    hXs.sub (LinearMap.IsSymmetric.id.smul rfl)
  have h2 : (A + ε • (A ∘L A) - blockDiagonalOperator X).IsSymmetric := hAs.sub hXs
  rw [mem_Icc, ContinuousLinearMap.le_def, ContinuousLinearMap.le_def,
    ContinuousLinearMap.isPositive_def', ContinuousLinearMap.isPositive_def',
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric,
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric, and_iff_right h1, and_iff_right h2,
    ← forall_and]
  refine forall_congr' fun k ↦ ?_
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, ContinuousLinearMap.reApplyInnerSelf_apply]
  simp only [RCLike.re_to_real, sub_apply, add_apply, smul_apply, one_apply_eq_self, inner_sub_left,
    inner_add_left, inner_smul_left, conj_trivial, ContinuousLinearMap.comp_apply, hAA,
    real_inner_self_eq_norm_sq, inner_blockDiagonalOperator, sub_nonneg]

/-- **The theorem on sums with a test function**, Theorem 3.2 of the *User's guide*. If `φ` is `C²`
near `x` and `∑ i, u i (y i) - φ y` has a local maximum at `x` relative to the product of the `O i`,
then the conclusion of `exists_mem_closedSuperjet_of_mem_superjet_sum` holds with the gradient and
the Hessian of `φ` at `x`. -/
theorem exists_mem_closedSuperjet_of_isLocalMaxOn_sum {O : ∀ i, Set (E i)}
    (hO : ∀ i, IsLocallyClosed (O i)) {u : ∀ i, E i → ℝ}
    (hu : ∀ i, UpperSemicontinuousOn (u i) (O i)) {x : PiLp 2 E} (hx : ∀ i, x i ∈ O i)
    {φ : PiLp 2 E → ℝ} (hφ : ContDiffAt ℝ 2 φ x)
    (hmax : IsLocalMaxOn (fun y ↦ ∑ i, u i (y i) - φ y) {y | ∀ i, y i ∈ O i} x) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ X : ∀ i, E i →L[ℝ] E i, (∀ i, (∇ φ x i, X i) ∈ closedSuperjet (O i) (u i) (x i)) ∧
      ∀ h : PiLp 2 E, -(1 / ε + ‖fderiv ℝ (∇ φ) x‖) * ‖h‖ ^ 2 ≤ ∑ i, ⟪X i (h i), h i⟫ ∧
        ∑ i, ⟪X i (h i), h i⟫ ≤
          ⟪fderiv ℝ (∇ φ) x h, h⟫ + ε * ‖fderiv ℝ (∇ φ) x h‖ ^ 2 :=
  exists_mem_closedSuperjet_of_mem_superjet_sum hO hu hx
    (hφ.hasSecondOrderExpansionAt.mem_superjet_of_isLocalMaxOn hφ.isSymmetric_fderiv_gradient hmax)
    hε

/-! ### Two functions and a quadratic penalty -/

section Penalty

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The Hilbert sum of two copies of `E`. -/
local notation "E²" => PiLp 2 fun _ : Fin 2 ↦ E

/-- **Ishii's lemma for the penalty `α / 2 * ‖x - y‖ ^ 2`.** Let `u` be upper semicontinuous on `O`
and `v` lower semicontinuous on `O'`, both sets locally closed, and let
`u x - v y - α / 2 * ‖x - y‖ ^ 2` have a local maximum at `(x, y)` relative to `O × O'`. Then there
are operators `X ≤ Y` such that `(α • (x - y), X)` belongs to the closed superjet of `u` at `x`,
`(α • (x - y), Y)` belongs to the closed subjet of `v` at `y`, and
`-3α (‖h‖ ^ 2 + ‖k‖ ^ 2) ≤ ⟪X h, h⟫ - ⟪Y k, k⟫ ≤ 3α ‖h - k‖ ^ 2`. -/
theorem exists_mem_closedSuperjet_closedSubjet_of_isLocalMaxOn {O O' : Set E}
    (hO : IsLocallyClosed O) (hO' : IsLocallyClosed O') {u v : E → ℝ}
    (hu : UpperSemicontinuousOn u O) (hv : LowerSemicontinuousOn v O') {α : ℝ} (hα : 0 < α)
    {x y : E} (hx : x ∈ O) (hy : y ∈ O')
    (hmax : IsLocalMaxOn (fun z : E × E ↦ u z.1 - v z.2 - α / 2 * ‖z.1 - z.2‖ ^ 2)
      (O ×ˢ O') (x, y)) :
    ∃ X Y : E →L[ℝ] E, (α • (x - y), X) ∈ closedSuperjet O u x ∧
      (α • (x - y), Y) ∈ closedSubjet O' v y ∧ X ≤ Y ∧
      ∀ h k : E, -(3 * α) * (‖h‖ ^ 2 + ‖k‖ ^ 2) ≤ ⟪X h, h⟫ - ⟪Y k, k⟫ ∧
        ⟪X h, h⟫ - ⟪Y k, k⟫ ≤ 3 * α * ‖h - k‖ ^ 2 := by
  -- the second derivative of the penalty
  let A : E² →L[ℝ] E² := α • (((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 ↦ E).symm :
    (Fin 2 → E) →L[ℝ] E²) ∘L .pi ![.id ℝ E, -.id ℝ E] ∘L
      ((PiLp.proj 2 (fun _ : Fin 2 ↦ E) 0 : E² →L[ℝ] E) - PiLp.proj 2 (fun _ : Fin 2 ↦ E) 1))
  have hA0 (z : E²) : A z 0 = α • (z 0 - z 1) := rfl
  have hA1 (z : E²) : A z 1 = -(α • (z 0 - z 1)) :=
    show α • -(z 0 - z 1) = _ from smul_neg _ _
  have hinner (z w : E²) : ⟪A z, w⟫ = α * ⟪z 0 - z 1, w 0 - w 1⟫ := by
    rw [PiLp.inner_apply, Fin.sum_univ_two, hA0, hA1, inner_neg_left, inner_smul_left,
      inner_smul_left, conj_trivial, inner_sub_right]
    ring
  have hAs : A.IsSymmetric := fun z w ↦
    calc ⟪A z, w⟫ = ⟪A w, z⟫ := by rw [hinner, hinner, real_inner_comm]
      _ = ⟪z, A w⟫ := real_inner_comm _ _
  have hAsq (z : E²) : ‖A z‖ ^ 2 = 2 * α ^ 2 * ‖z 0 - z 1‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, hA0, hA1, norm_neg, norm_smul,
      Real.norm_of_nonneg hα.le]
    ring
  have hAn : ‖A‖ ≤ 2 * α := by
    refine A.opNorm_le_bound (by positivity) fun z ↦ ?_
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [hAsq, mul_pow, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    have h1 := parallelogram_law_with_norm ℝ (z 0) (z 1)
    nlinarith [sq_nonneg ‖z 0 + z 1‖, sq_nonneg α, mul_nonneg (sq_nonneg α)
      (sq_nonneg ‖z 0 + z 1‖)]
  let a : E² := WithLp.toLp 2 ![x, y]
  have hjet : (A a, A) ∈ superjet {z : E² | ∀ i, z i ∈ (![O, O'] : Fin 2 → Set E) i}
      (fun z ↦ ∑ i, (![u, -v] : Fin 2 → E → ℝ) i (z i)) a := by
    have hquad : HasSecondOrderExpansionAt _ (A a) A a :=
      hasSecondOrderExpansionAt_quadratic (p := 0) (z := 0) hAs 0 (by simp)
    refine hquad.mem_superjet_of_isLocalMaxOn hAs ?_
    have hlim : Tendsto (fun z : E² ↦ (z 0, z 1))
        (𝓝[{z : E² | ∀ i, z i ∈ (![O, O'] : Fin 2 → Set E) i}] a) (𝓝[O ×ˢ O'] (x, y)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact (Continuous.tendsto' (by fun_prop) _ _ (by simp [a])).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz
        exact ⟨hz 0, hz 1⟩
    filter_upwards [hlim.eventually hmax] with z hz
    simp only [Fin.sum_univ_two, sub_zero, hinner, real_inner_self_eq_norm_sq] at hz ⊢
    simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.neg_apply, inner_zero_left] at hz ⊢
    linarith
  obtain ⟨X, hX, hb⟩ := exists_mem_closedSuperjet_of_mem_superjet_sum
    (O := ![O, O']) (u := ![u, -v]) (x := a) (Fin.forall_fin_two.2 ⟨hO, hO'⟩)
    (Fin.forall_fin_two.2 ⟨hu, hv.neg⟩) (Fin.forall_fin_two.2 ⟨hx, hy⟩) hjet
    (one_div_pos.2 hα)
  have h0 := hX 0
  have h1 := hX 1
  rw [hA0] at h0
  rw [hA1] at h1
  have hbound (h k : E) : -(3 * α) * (‖h‖ ^ 2 + ‖k‖ ^ 2) ≤ ⟪X 0 h, h⟫ - ⟪(-X 1) k, k⟫ ∧
      ⟪X 0 h, h⟫ - ⟪(-X 1) k, k⟫ ≤ 3 * α * ‖h - k‖ ^ 2 := by
    have h2 := hb (WithLp.toLp 2 ![h, k])
    rw [hinner, hAsq, PiLp.norm_sq_eq_of_L2] at h2
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      real_inner_self_eq_norm_sq, one_div_one_div] at h2
    rw [neg_apply, inner_neg_left, sub_neg_eq_add]
    refine ⟨le_trans ?_ h2.1, h2.2.trans (le_of_eq ?_)⟩
    · have : 0 ≤ ‖h‖ ^ 2 + ‖k‖ ^ 2 := by positivity
      nlinarith
    · field_simp
      ring
  refine ⟨X 0, -X 1, h0, ?_, ?_, hbound⟩
  · simpa [closedSubjet, a] using h1
  · rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
    refine ⟨?_, fun k ↦ ?_⟩
    · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      refine LinearMap.IsSymmetric.sub (fun v w ↦ ?_) (isSymmetric_of_mem_closedSuperjet h0)
      have h2 := isSymmetric_of_mem_closedSuperjet h1 v w
      simp only [ContinuousLinearMap.coe_coe, neg_apply, inner_neg_left, inner_neg_right] at h2 ⊢
      rw [h2]
    · have h2 := (hbound k k).2
      simp only [sub_self, norm_zero] at h2
      rw [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply, inner_sub_left]
      simp only [RCLike.re_to_real]
      linarith

end Penalty

end MathFinLib
