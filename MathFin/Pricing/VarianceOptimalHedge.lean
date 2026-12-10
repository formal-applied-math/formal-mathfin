/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Pricing.FTAP.FTAPDiscrete
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Variance-optimal hedging in a finite-state market

In a discrete-time market on a finite sample space, the terminal wealth of a self-financing
strategy with initial capital `c` is `c + g`, with `g` in the attainable-gains subspace
`gainsSubspace 𝓕 S T` of `Ω → ℝ` (`Pricing/FTAP/FTAPDiscrete.lean`). The *variance-optimal hedge*
of a claim `X` is the strategy that minimises the expected squared hedging error
`𝔼_Q[(X − c − g)²]` under an equivalent martingale measure `Q`.

The space `L²(Q)` of a finite space is an inner-product space, so the hedge is an orthogonal
projection (the projection theorem, through `Submodule.starProjection`), and the work is to read the
statement on functions:

* the minimisers over a subspace `T` of `Ω → ℝ` are exactly the `g ∈ T` with the residual `X − g`
  orthogonal to `T` (normal equations); one exists and it is unique
  (`isMin_integral_sq_iff`, `existsUnique_isMin_integral_sq`);
* the gains of a market have `Q`-mean zero when `Q` is an equivalent martingale measure
  (`integral_eq_zero_of_mem_gainsSubspace`), so the constants are `Q`-orthogonal to the gains and
  the optimal initial capital is the risk-neutral price `𝔼_Q[X]`
  (`IsVarianceOptimal.initialCapital_eq_integral`, `isVarianceOptimal_iff`);
* the optimal hedge is the `L²(Q)`-projection of the claim on the gains, unique, and the residual
  variance is the variance of `X` less the variance of the hedge
  (`existsUnique_isVarianceOptimal`, `integral_sq_residual_eq`).

## Main definitions

* `IsVarianceOptimal`: `(c, g)` minimises `𝔼_Q[(X − (c' + h))²]` over `c' ∈ ℝ`, `h ∈ G`, for a
  subspace `G` of gains.

## Main results

* `isMin_integral_sq_iff`: the normal equations characterise the least-squares fit on a finite
  space.
* `isVarianceOptimal_iff`: under an equivalent martingale measure, `(c, g)` is variance-optimal
  iff `g` is a gain, `c = 𝔼_Q[X]` and `X − c − g` is `Q`-orthogonal to every gain.
* `existsUnique_isVarianceOptimal`: a variance-optimal hedge exists and is unique.
* `integral_sq_residual_eq`: the hedging error is `Var_Q(X) − 𝔼_Q[g²]`.

## References

* [W. Rudin, *Real and Complex Analysis*][Rudin1987], Thm 4.11 (the projection theorem)
* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  §1.2 (the gains of predictable strategies)

## Tags

variance-optimal hedging, quadratic hedging, orthogonal projection, normal equations, attainable
gains, equivalent martingale measure, finite state space, incomplete market, MSC 91G20,
MSC 46E30, MSC 15A63, JEL G13
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory

section LeastSquares

variable {Ω : Type*} [Finite Ω] {mΩ : MeasurableSpace Ω} [MeasurableSingletonClass Ω]
  (Q : Measure Ω) [IsFiniteMeasure Q]

/-- A function on a finite sample space, read as a class in `L²(Q)`: the linear map whose image of
a subspace is the subspace of `L²(Q)` the projection theorem is applied to. -/
noncomputable def toL2 : (Ω → ℝ) →ₗ[ℝ] Lp ℝ 2 Q where
  toFun f := MemLp.toLp f MemLp.of_discrete
  map_add' _ _ := MemLp.toLp_add MemLp.of_discrete MemLp.of_discrete
  map_smul' c _ := MemLp.toLp_const_smul c MemLp.of_discrete

theorem coeFn_toL2 (f : Ω → ℝ) : toL2 Q f =ᵐ[Q] f := MemLp.coeFn_toLp MemLp.of_discrete

/-- **The projection theorem on a finite space.** For every subspace `T` of `Ω → ℝ` and function
`X`, some `g ∈ T` has residual `X − g` orthogonal to `T` in `L²(Q)`: it is the orthogonal projection
of `X` on the image of `T` in `L²(Q)`. -/
theorem exists_integral_mul_eq_zero (T : Submodule ℝ (Ω → ℝ)) (X : Ω → ℝ) :
    ∃ g ∈ T, ∀ h ∈ T, ∫ ω, (X ω - g ω) * h ω ∂Q = 0 := by
  set K : Submodule ℝ (Lp ℝ 2 Q) := T.map (toL2 Q)
  have : FiniteDimensional ℝ K := inferInstanceAs (FiniteDimensional ℝ (T.map (toL2 Q)))
  have : CompleteSpace K := FiniteDimensional.completeSpace ℝ K
  obtain ⟨g, hg, hgp⟩ := Submodule.mem_map.1 (K.starProjection_apply_mem (toL2 Q X))
  refine ⟨g, hg, fun h hh ↦ ?_⟩
  have horth := Submodule.starProjection_inner_eq_zero (toL2 Q X) (toL2 Q h)
    (Submodule.mem_map_of_mem hh : toL2 Q h ∈ K)
  rw [← hgp, L2.inner_def] at horth
  have hae : ∀ᵐ ω ∂Q, inner ℝ ((toL2 Q X - toL2 Q g : Lp ℝ 2 Q) ω) (toL2 Q h ω) =
      (X ω - g ω) * h ω := by
    filter_upwards [Lp.coeFn_sub (toL2 Q X) (toL2 Q g), coeFn_toL2 Q X, coeFn_toL2 Q g,
      coeFn_toL2 Q h] with ω h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, h4]
    simp [RCLike.inner_apply, mul_comm]
  rwa [integral_congr_ae hae] at horth

theorem integral_sq_sub_eq_add {X g h : Ω → ℝ}
    (horth : ∫ ω, (X ω - g ω) * (g ω - h ω) ∂Q = 0) :
    ∫ ω, (X ω - h ω) ^ 2 ∂Q = ∫ ω, (X ω - g ω) ^ 2 ∂Q + ∫ ω, (g ω - h ω) ^ 2 ∂Q := by
  have hi (f : Ω → ℝ) : Integrable f Q := Integrable.of_finite
  have key : (fun ω ↦ (X ω - h ω) ^ 2) = fun ω ↦
      ((X ω - g ω) ^ 2 + 2 * ((X ω - g ω) * (g ω - h ω))) + (g ω - h ω) ^ 2 := by
    funext ω
    ring
  rw [key, integral_add (hi _) (hi _), integral_add (hi _) (hi _), integral_const_mul, horth]
  ring

/-- **Definiteness of the `L²(Q)` norm on a finite space with full support.** -/
theorem eq_zero_of_integral_sq_eq_zero (hQ : ∀ ω, 0 < Q {ω}) {f : Ω → ℝ}
    (h : ∫ ω, f ω ^ 2 ∂Q = 0) : f = 0 := by
  cases nonempty_fintype Ω
  rw [integral_fintype (μ := Q) Integrable.of_finite] at h
  simp only [smul_eq_mul] at h
  funext ω
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun ω _ ↦
    mul_nonneg measureReal_nonneg (sq_nonneg (f ω))).1 h ω (Finset.mem_univ ω)
  have hpos : 0 < Q.real {ω} := ENNReal.toReal_pos (hQ ω).ne' (measure_ne_top Q _)
  exact (pow_eq_zero_iff two_ne_zero).1 ((mul_eq_zero.1 h0).resolve_left hpos.ne')

/-- A minimiser over `T` equals any element of `T` whose residual is orthogonal to `T`. -/
theorem eq_of_isMin_integral_sq (hQ : ∀ ω, 0 < Q {ω}) {T : Submodule ℝ (Ω → ℝ)} {X g g₀ : Ω → ℝ}
    (hg₀ : g₀ ∈ T) (hg : g ∈ T) (hort : ∀ h ∈ T, ∫ ω, (X ω - g₀ ω) * h ω ∂Q = 0)
    (hmin : ∀ h ∈ T, ∫ ω, (X ω - g ω) ^ 2 ∂Q ≤ ∫ ω, (X ω - h ω) ^ 2 ∂Q) : g = g₀ := by
  have hid := integral_sq_sub_eq_add Q (X := X) (g := g₀) (h := g)
    (hort (g₀ - g) (T.sub_mem hg₀ hg))
  have hnn : 0 ≤ ∫ ω, (g₀ ω - g ω) ^ 2 ∂Q := integral_nonneg fun ω ↦ sq_nonneg _
  have h0 : ∫ ω, (g₀ ω - g ω) ^ 2 ∂Q = 0 := by linarith [hmin g₀ hg₀]
  funext ω
  have := congrFun (eq_zero_of_integral_sq_eq_zero Q hQ h0) ω
  simp only [Pi.zero_apply] at this
  linarith

/-- **The normal equations.** On a finite space with a full-support measure `Q`, an element `g`
of a subspace `T` of `Ω → ℝ` minimises the mean square error `𝔼_Q[(X − h)²]` over `h ∈ T` if and
only if the residual `X − g` is `Q`-orthogonal to every element of `T`. -/
theorem isMin_integral_sq_iff (hQ : ∀ ω, 0 < Q {ω}) {T : Submodule ℝ (Ω → ℝ)} {X g : Ω → ℝ}
    (hg : g ∈ T) :
    (∀ h ∈ T, ∫ ω, (X ω - g ω) ^ 2 ∂Q ≤ ∫ ω, (X ω - h ω) ^ 2 ∂Q) ↔
      ∀ h ∈ T, ∫ ω, (X ω - g ω) * h ω ∂Q = 0 := by
  constructor
  · intro hmin
    obtain ⟨g₀, hg₀, hort⟩ := exists_integral_mul_eq_zero Q T X
    rwa [eq_of_isMin_integral_sq Q hQ hg₀ hg hort hmin]
  · intro hort h hh
    have hid := integral_sq_sub_eq_add Q (X := X) (g := g) (h := h)
      (hort (g - h) (T.sub_mem hg hh))
    linarith [integral_nonneg (μ := Q) fun ω ↦ sq_nonneg (g ω - h ω)]

/-- **Existence and uniqueness of the least-squares fit on a finite space.** -/
theorem existsUnique_isMin_integral_sq (hQ : ∀ ω, 0 < Q {ω}) (T : Submodule ℝ (Ω → ℝ))
    (X : Ω → ℝ) :
    ∃! g, g ∈ T ∧ ∀ h ∈ T, ∫ ω, (X ω - g ω) ^ 2 ∂Q ≤ ∫ ω, (X ω - h ω) ^ 2 ∂Q := by
  obtain ⟨g₀, hg₀, hort⟩ := exists_integral_mul_eq_zero Q T X
  exact ⟨g₀, ⟨hg₀, (isMin_integral_sq_iff Q hQ hg₀).2 hort⟩,
    fun g ⟨hg, hmin⟩ ↦ eq_of_isMin_integral_sq Q hQ hg₀ hg hort hmin⟩

end LeastSquares

section Defs

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Variance-optimal hedge.** For a subspace `G` of gains (the terminal values of self-financing
strategies financed at no cost), a claim `X` and a measure `Q`, the pair `(c, g)` of an initial
capital `c` and a gain `g ∈ G` is variance-optimal if it minimises the mean square hedging error
`𝔼_Q[(X − (c' + h))²]` over all initial capitals `c'` and all gains `h ∈ G`. -/
def IsVarianceOptimal (Q : Measure Ω) (G : Submodule ℝ (Ω → ℝ)) (X : Ω → ℝ) (c : ℝ)
    (g : Ω → ℝ) : Prop :=
  g ∈ G ∧ ∀ c' : ℝ, ∀ h ∈ G,
    ∫ ω, (X ω - (c + g ω)) ^ 2 ∂Q ≤ ∫ ω, (X ω - (c' + h ω)) ^ 2 ∂Q

end Defs

section Hedging

variable {Ω : Type*} [Finite Ω] {mΩ : MeasurableSpace Ω} [MeasurableSingletonClass Ω]
  (𝓕 : Filtration ℕ mΩ) {P : Measure Ω} [IsProbabilityMeasure P] {S : ℕ → Ω → ℝ} {T : ℕ}
  {Q : Measure Ω}

omit [IsProbabilityMeasure P] in
/-- **The gains of a market have mean zero under an equivalent martingale measure.** Each
generator `𝟙_A (S_{t+1} − S_t)`, `A ∈ 𝓕_t`, of `gainsSubspace` has `Q`-mean zero by the martingale
property of `S`, and the mean is linear. -/
theorem integral_eq_zero_of_mem_gainsSubspace (hQ : IsEMM 𝓕 P S T Q) {g : Ω → ℝ}
    (hg : g ∈ gainsSubspace 𝓕 S T) : ∫ ω, g ω ∂Q = 0 := by
  have := hQ.isProb
  have hi (f : Ω → ℝ) : Integrable f Q := Integrable.of_finite
  have hi' (f : Ω → ℝ) (s : Set Ω) : Integrable f (Q.restrict s) := Integrable.of_finite
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t, htT, A, hA, rfl⟩ := hx
    have hind : incrementIndicator S t A = A.indicator fun ω ↦ S (t + 1) ω - S t ω := by
      funext ω
      by_cases hω : ω ∈ A <;> simp [incrementIndicator, hω]
    have hmart := hQ.martingale.setIntegral_eq (Nat.le_succ t) hA
    simp only [min_eq_left htT.le, min_eq_left (by omega : t + 1 ≤ T)] at hmart
    rw [hind, integral_indicator (𝓕.le t A hA), integral_sub (hi' _ _) (hi' _ _), hmart, sub_self]
  | zero => simp
  | add x y _ _ ihx ihy =>
    simp only [Pi.add_apply]
    rw [integral_add (hi x) (hi y), ihx, ihy, add_zero]
  | smul c x _ ih =>
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [integral_const_mul, ih, mul_zero]

omit [Finite Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure P] in
/-- An equivalent martingale measure of a finite sample space with full-support `P` charges every
state. -/
theorem IsEMM.pos_singleton (hQ : IsEMM 𝓕 P S T Q) (hP : ∀ ω, 0 < P {ω}) (ω : Ω) : 0 < Q {ω} :=
  pos_iff_ne_zero.2 fun h0 ↦ (hP ω).ne' (hQ.ac' h0)

omit [Finite Ω] in
/-- The terminal wealths of the strategies financed by a capital `c` and gains in `G` are the
elements of `G ⊔ ℝ·1`. -/
theorem mem_sup_span_one_iff (G : Submodule ℝ (Ω → ℝ)) (w : Ω → ℝ) :
    w ∈ G ⊔ ℝ ∙ (1 : Ω → ℝ) ↔ ∃ c : ℝ, ∃ h ∈ G, w = fun ω ↦ c + h ω := by
  constructor
  · intro hw
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hw
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
    exact ⟨a, y, hy, by funext ω; simp [add_comm]⟩
  · rintro ⟨c, h, hh, rfl⟩
    refine Submodule.mem_sup.2 ⟨h, hh, c • 1, Submodule.smul_mem _ _
      (Submodule.mem_span_singleton_self _), ?_⟩
    funext ω
    simp [add_comm]

omit [IsProbabilityMeasure P] in
/-- **Variance-optimal hedging, the characterisation.** Let `Q` be an equivalent martingale measure
of a finite-state market and `G = gainsSubspace 𝓕 S T` its attainable gains. A pair `(c, g)` of an
initial capital and a gain is variance-optimal for the claim `X` if and only if `c` is the
risk-neutral price `𝔼_Q[X]` and the hedging residual `X − c − g` is `Q`-orthogonal to every
attainable gain. -/
theorem isVarianceOptimal_iff (hQ : IsEMM 𝓕 P S T Q) (hP : ∀ ω, 0 < P {ω}) {X : Ω → ℝ} {c : ℝ}
    {g : Ω → ℝ} :
    IsVarianceOptimal Q (gainsSubspace 𝓕 S T) X c g ↔
      g ∈ gainsSubspace 𝓕 S T ∧ c = ∫ ω, X ω ∂Q ∧
        ∀ h ∈ gainsSubspace 𝓕 S T, ∫ ω, (X ω - (c + g ω)) * h ω ∂Q = 0 := by
  have := hQ.isProb
  have hi (f : Ω → ℝ) : Integrable f Q := Integrable.of_finite
  have hpos := hQ.pos_singleton 𝓕 hP
  set G := gainsSubspace 𝓕 S T
  have hwG : g ∈ G → (fun ω ↦ c + g ω) ∈ G ⊔ ℝ ∙ (1 : Ω → ℝ) := fun hg ↦
    (mem_sup_span_one_iff G _).2 ⟨c, g, hg, rfl⟩
  have hmean (hg : g ∈ G) : ∫ ω, (X ω - (c + g ω)) ∂Q = ∫ ω, X ω ∂Q - c := by
    rw [integral_sub (hi _) (hi _), integral_add (hi _) (hi _),
      integral_eq_zero_of_mem_gainsSubspace 𝓕 hQ hg]
    simp
  constructor
  · rintro ⟨hg, hopt⟩
    have hmin := (isMin_integral_sq_iff Q hpos (X := X) (hwG hg)).1 fun w hw ↦ by
      obtain ⟨c', h, hh, rfl⟩ := (mem_sup_span_one_iff G w).1 hw
      exact hopt c' h hh
    have h1 := hmin 1 (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    simp only [Pi.one_apply, mul_one] at h1
    rw [hmean hg] at h1
    exact ⟨hg, by linarith, fun h hh ↦ hmin h (Submodule.mem_sup_left hh)⟩
  · rintro ⟨hg, hc, hort⟩
    refine ⟨hg, fun c' h hh ↦ ?_⟩
    refine (isMin_integral_sq_iff Q hpos (X := X) (hwG hg)).2 (fun w hw ↦ ?_)
      (fun ω ↦ c' + h ω) ((mem_sup_span_one_iff G _).2 ⟨c', h, hh, rfl⟩)
    obtain ⟨a, h', hh', rfl⟩ := (mem_sup_span_one_iff G w).1 hw
    have hsplit : (fun ω ↦ (X ω - (c + g ω)) * (a + h' ω)) =
        fun ω ↦ a * (X ω - (c + g ω)) + (X ω - (c + g ω)) * h' ω := by
      funext ω
      ring
    change ∫ ω, (X ω - (c + g ω)) * (a + h' ω) ∂Q = 0
    rw [hsplit, integral_add (hi _) (hi _), integral_const_mul, hmean hg, hort h' hh', hc]
    simp

/-- **Variance-optimal hedging, existence and uniqueness.** In a finite-state market with an
equivalent martingale measure `Q` and full-support `P`, every claim `X` has a unique
variance-optimal hedge: the initial capital `𝔼_Q[X]` and the gain `g`, the `L²(Q)`-orthogonal
projection of `X − 𝔼_Q[X]` on the attainable gains. -/
theorem existsUnique_isVarianceOptimal (hQ : IsEMM 𝓕 P S T Q) (hP : ∀ ω, 0 < P {ω})
    (X : Ω → ℝ) :
    ∃! p : ℝ × (Ω → ℝ), IsVarianceOptimal Q (gainsSubspace 𝓕 S T) X p.1 p.2 := by
  have := hQ.isProb
  have hpos := hQ.pos_singleton 𝓕 hP
  set G := gainsSubspace 𝓕 S T
  have hsub (c : ℝ) (g : Ω → ℝ) (ω : Ω) : (X ω - c) - g ω = X ω - (c + g ω) := by ring
  obtain ⟨g₀, hg₀, hort₀⟩ := exists_integral_mul_eq_zero Q G fun ω ↦ X ω - ∫ ω', X ω' ∂Q
  refine ⟨(∫ ω, X ω ∂Q, g₀), (isVarianceOptimal_iff 𝓕 hQ hP).2 ⟨hg₀, rfl, fun h hh ↦ ?_⟩, ?_⟩
  · change ∫ ω, (X ω - (∫ ω', X ω' ∂Q + g₀ ω)) * h ω ∂Q = 0
    simpa only [hsub] using hort₀ h hh
  · rintro ⟨c, g⟩ hcg
    have hcg' : IsVarianceOptimal Q G X c g := hcg
    obtain ⟨hg, hc, hort⟩ := (isVarianceOptimal_iff 𝓕 hQ hP).1 hcg'
    obtain ⟨-, hopt⟩ := hcg'
    have hmin : ∀ h ∈ G, ∫ ω, (X ω - ∫ ω', X ω' ∂Q - g ω) ^ 2 ∂Q ≤
        ∫ ω, (X ω - ∫ ω', X ω' ∂Q - h ω) ^ 2 ∂Q := fun h hh ↦ by
      simpa only [hsub, ← hc] using hopt c h hh
    exact Prod.ext hc (eq_of_isMin_integral_sq Q hpos (X := fun ω ↦ X ω - ∫ ω', X ω' ∂Q)
      hg₀ hg hort₀ hmin)

/-- **The hedging error of the variance-optimal hedge.** The mean square residual is the variance
`𝔼_Q[(X − 𝔼_Q[X])²]` of the claim less the mean square `𝔼_Q[g²]` of the hedge's gains (Pythagoras
for the projection). -/
theorem integral_sq_residual_eq (hQ : IsEMM 𝓕 P S T Q) (hP : ∀ ω, 0 < P {ω}) {X : Ω → ℝ}
    {c : ℝ} {g : Ω → ℝ} (h : IsVarianceOptimal Q (gainsSubspace 𝓕 S T) X c g) :
    ∫ ω, (X ω - (c + g ω)) ^ 2 ∂Q = ∫ ω, (X ω - ∫ ω', X ω' ∂Q) ^ 2 ∂Q - ∫ ω, g ω ^ 2 ∂Q := by
  have := hQ.isProb
  obtain ⟨hg, hc, hort⟩ := (isVarianceOptimal_iff 𝓕 hQ hP).1 h
  have hid := integral_sq_sub_eq_add Q (X := X) (g := fun ω ↦ c + g ω) (h := fun _ ↦ c)
    (by simpa using hort g hg)
  rw [← hc]
  simp only [add_sub_cancel_left] at hid
  linarith

end Hedging

end MathFin
