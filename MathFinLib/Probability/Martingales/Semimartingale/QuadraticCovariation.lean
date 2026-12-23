/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Martingales.Semimartingale.IntegralRules
public import MathFinLib.Probability.Martingales.Semimartingale.LeftPointSums

/-!
# The quadratic covariation of two processes with jumps

Let `I` and `J` be integral operators for the adapted càdlàg processes `X` and `Y`. The covariation
`[X, Y] = XY - X₀Y₀ - ∫ Y₋ dX - ∫ X₋ dY` is defined by integration by parts. It is the limit of the
sums of the products of the increments of `X` and `Y` along deterministic grids, and most of its
properties are read off from these sums. No decomposition of `X` or `Y` is used, only the two
operators, and the filtration need not be right-continuous. Completeness is needed for the
finite-variation version of `[X, Y]` and the product rule's integral against it, and for the
comparisons with the bracket and with continuous semimartingales. The covariation is `0` at the time
`0`, almost surely. With the convention `X₀₋ = Y₀₋ = 0` of some texts it is larger by `X₀Y₀`.

If one of the processes has finite variation, `[A, X]_t = ∑_{0 < s ≤ t} ΔA_s ΔX_s`. This is proved
path by path: the sum of the products of the increments is the integral of a step function against
the measure of the path of `A`, and the step functions tend to the jumps of `X`.

**Relation to the bracket.** For a continuous local martingale `M` the library has the bracket
`IsLocalBracket`, the increasing continuous process `A` for which `M² - A` is a local martingale.
Then `[M, M] = A` (`IsLocalBracket.covariation_ae_eq`), and `[X, X] = A` for a continuous
semimartingale `X` with martingale part `M`. When `M` jumps, `[M, M]` jumps too. It is not the
predictable bracket `⟨M, M⟩`. BrownianMotion defines that one for locally square integrable
martingales (`ProbabilityTheory.predQuadVariation`); this module does not relate the two.

## Main definitions

* `productSum`: the sums of the products of the increments.
* `covariation`: the quadratic covariation `[X, Y]`.

## Main results

* `tendstoUcp_productSum`: the sums of the products of the increments converge to `[X, Y]`,
  uniformly on bounded intervals in probability.
* `covariation_comm`, `covariation_add_smul_ae_eq`: the covariation is symmetric and bilinear.
* `covariation_ae_eq`: it does not depend on the choice of the operators.
* `ae_monotone_covariation_self`: `[X, X]` is increasing.
* `ae_locallyBoundedVariationOn_covariation`: `[X, Y]` has locally bounded variation.
* `jump_covariation_ae_eq`: `Δ[X, Y] = ΔX ΔY`.
* `ae_tsum_sq_jump_le_covariation_self`: `∑_{s ≤ t} (ΔX_s)² ≤ [X, X]_t`.
* `ae_hasSum_covariation`: `[A, X]` is the sum of the common jumps if `A` has finite variation.
* `IsIntegralOperator.mul`, `exists_isIntegralOperator_mul`: the product rule. On a complete
  filtration, the product of two adapted càdlàg processes with integral operators has one.
* `covariation_ae_eq_of_isLocalMartingale_mul_sub`: for continuous local martingales, `[M, N]` is
  the continuous process `Q` of finite variation for which `M N - Q` is a local martingale.
* `IsLocalBracket.covariation_ae_eq`: `[M, M]` is the bracket of a continuous local martingale.
* `IsLocalBracket.tendsto_measure_sqSum`: the dyadic sums of the squared increments of a continuous
  local martingale converge to its bracket.
* `IsSemimartingaleDecomposition.covariation_ae_eq`: the covariation of two continuous
  semimartingales is the one of their martingale parts.

## References

* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapter II
* [I. Karatzas and S. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991], §1.5

## Tags

quadratic variation, quadratic covariation, bracket, integration by parts, product rule, finite
variation, jump, càdlàg process, polarisation, MSC 60H05, MSC 60G48
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {A X X' Y Y' : ℝ≥0 → Ω → ℝ} {I I' J J' K L : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ} {ω : Ω} {t : ℝ≥0}
  {b y : ℝ≥0 → ℝ}

/-! ### Sums of products of increments -/

/-- The sum of the products of the increments of `X` and `Y` over the first `n` steps of a grid,
stopped at `t`. -/
noncomputable def productSum (X Y : ℝ≥0 → Ω → ℝ) (g : ℕ → ℝ≥0) (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  pathProductSum (X · ω) (Y · ω) g n t

theorem productSum_comm (X Y : ℝ≥0 → Ω → ℝ) (g : ℕ → ℝ≥0) (n : ℕ) :
    productSum X Y g n = productSum Y X g n :=
  funext₂ fun _ _ ↦ by simp only [productSum, pathProductSum, cellProduct, mul_comm]

theorem productSum_add_smul_left (X X' Y : ℝ≥0 → Ω → ℝ) (a : ℝ) (g : ℕ → ℝ≥0) (n : ℕ) :
    productSum (X + a • X') Y g n = productSum X Y g n + a • productSum X' Y g n := by
  ext t ω
  simp only [productSum, pathProductSum, cellProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### The quadratic covariation -/

/-- The **quadratic covariation** `[X, Y] = XY - X₀Y₀ - ∫ Y₋ dX - ∫ X₋ dY`, for the integral
operators `I` of `X` and `J` of `Y`. For other maps `I` and `J` the term has no meaning. -/
noncomputable def covariation (I J : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ) (X Y : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  X t ω * Y t ω - X 0 ω * Y 0 ω - I (leftProcess Y) t ω - J (leftProcess X) t ω

/-- **Symmetry**: `[X, Y] = [Y, X]`, everywhere. -/
theorem covariation_comm (I J : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ) (X Y : ℝ≥0 → Ω → ℝ) :
    covariation I J X Y = covariation J I Y X := by
  ext t ω
  simp only [covariation]
  ring

theorem stronglyAdapted_covariation (hI : IsIntegralOperator 𝓕 P X I)
    (hJ : IsIntegralOperator 𝓕 P Y J) (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω))
    (hY : StronglyAdapted 𝓕 Y) (hYc : ∀ ω, IsCadlag (Y · ω)) :
    StronglyAdapted 𝓕 (covariation I J X Y) := fun t ↦
  ((((hX t).mul (hY t)).sub (((hX 0).mul (hY 0)).mono (𝓕.mono zero_le))).sub (hI.adapted _
    (stronglyMeasurable_leftProcess hY hYc) (isLocallyBounded_leftProcess hY hYc) t)).sub
    (hJ.adapted _ (stronglyMeasurable_leftProcess hX hXc) (isLocallyBounded_leftProcess hX hXc) t)

theorem isCadlag_covariation (hI : IsIntegralOperator 𝓕 P X I)
    (hJ : IsIntegralOperator 𝓕 P Y J) (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω))
    (hY : StronglyAdapted 𝓕 Y) (hYc : ∀ ω, IsCadlag (Y · ω)) (ω : Ω) :
    IsCadlag (covariation I J X Y · ω) :=
  ((((hXc ω).mul (hYc ω)).sub .const).sub (hI.cadlag _ (stronglyMeasurable_leftProcess hY hYc)
    (isLocallyBounded_leftProcess hY hYc) ω)).sub (hJ.cadlag _
      (stronglyMeasurable_leftProcess hX hXc) (isLocallyBounded_leftProcess hX hXc) ω)

/-- **The sums of the products of the increments converge to the quadratic covariation**, uniformly
on bounded intervals in probability, along deterministic grids. -/
theorem tendstoUcp_productSum [IsFiniteMeasure P] (hI : IsIntegralOperator 𝓕 P X I)
    (hJ : IsIntegralOperator 𝓕 P Y J) (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω))
    (hY : StronglyAdapted 𝓕 Y) (hYc : ∀ ω, IsCadlag (Y · ω)) {g : ℕ → ℕ → ℝ≥0} {n : ℕ → ℕ}
    (hg : IsGridSequence g n) :
    TendstoUcp P (fun m ↦ productSum X Y (g m) (n m)) atTop (covariation I J X Y) := by
  have h := (tendstoUcp_const (P := P) (l := atTop) fun t ω ↦ X t ω * Y t ω - X 0 ω * Y 0 ω).add
    (((hI.tendstoUcp_leftSum hY hYc hg).add (hJ.tendstoUcp_leftSum hX hXc hg)).const_smul (-1))
  refine TendstoUcp.congr (h.congr_of_eventually fun T ↦ ?_) (fun _ ↦ .of_forall fun _ _ ↦ rfl)
    (.of_forall fun ω t ↦ ?_)
  · filter_upwards [hg.tendsto_last.eventually_ge_atTop T] with m hm t ht ω
    rw [productSum, pathProductSum_eq _ _ (hg.mono m) (hg.zero m), min_eq_right (ht.trans hm)]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, leftSum]
    ring
  · simp only [covariation, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

section Laws

variable [IsFiniteMeasure P]

/-- The covariation starts at `0`, almost surely. -/
theorem ae_covariation_zero (hI : IsIntegralOperator 𝓕 P X I) (hJ : IsIntegralOperator 𝓕 P Y J)
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω)) (hY : StronglyAdapted 𝓕 Y)
    (hYc : ∀ ω, IsCadlag (Y · ω)) : ∀ᵐ ω ∂P, covariation I J X Y 0 ω = 0 := by
  obtain ⟨φ, -, h⟩ := (tendstoUcp_productSum hI hJ hX hXc hY hYc
    isGridSequence_dyadic).exists_subseq_ae_tendsto
  filter_upwards [h] with ω h1
  refine tendsto_nhds_unique (h1 0) (tendsto_const_nhds.congr fun m ↦ ?_)
  rw [productSum, pathProductSum, Finset.sum_eq_zero fun k _ ↦ ?_]
  exact cellProduct_eq_zero (isGridSequence_dyadic.mono (φ m)) zero_le

/-- **Bilinearity.** The covariation is linear in the first process. The operator `K` of
`X + a X'` may be any. By `covariation_comm` the same holds for the second process. -/
theorem covariation_add_smul_ae_eq {a : ℝ} (hK : IsIntegralOperator 𝓕 P (X + a • X') K)
    (hI : IsIntegralOperator 𝓕 P X I) (hI' : IsIntegralOperator 𝓕 P X' I')
    (hJ : IsIntegralOperator 𝓕 P Y J) (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω))
    (hX' : StronglyAdapted 𝓕 X') (hXc' : ∀ ω, IsCadlag (X' · ω)) (hY : StronglyAdapted 𝓕 Y)
    (hYc : ∀ ω, IsCadlag (Y · ω)) : ∀ᵐ ω ∂P, ∀ t, covariation K J (X + a • X') Y t ω
      = covariation I J X Y t ω + a * covariation I' J X' Y t ω := by
  have h1 := tendstoUcp_productSum hK hJ (fun t ↦ (hX t).add ((hX' t).const_smul a))
    (fun ω ↦ (hXc ω).add ((hXc' ω).const_smul a)) hY hYc isGridSequence_dyadic
  simp only [productSum_add_smul_left] at h1
  exact h1.ae_eq ((tendstoUcp_productSum hI hJ hX hXc hY hYc isGridSequence_dyadic).add
    ((tendstoUcp_productSum hI' hJ hX' hXc' hY hYc isGridSequence_dyadic).const_smul a))

/-- The covariation depends on the two processes only up to indistinguishability, and not on the
choice of the operators. -/
theorem covariation_ae_eq (hI : IsIntegralOperator 𝓕 P X I) (hI' : IsIntegralOperator 𝓕 P X' I')
    (hJ : IsIntegralOperator 𝓕 P Y J) (hJ' : IsIntegralOperator 𝓕 P Y' J')
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω)) (hX' : StronglyAdapted 𝓕 X')
    (hXc' : ∀ ω, IsCadlag (X' · ω)) (hY : StronglyAdapted 𝓕 Y) (hYc : ∀ ω, IsCadlag (Y · ω))
    (hY' : StronglyAdapted 𝓕 Y') (hYc' : ∀ ω, IsCadlag (Y' · ω))
    (hXX : ∀ᵐ ω ∂P, ∀ t, X t ω = X' t ω) (hYY : ∀ᵐ ω ∂P, ∀ t, Y t ω = Y' t ω) :
    ∀ᵐ ω ∂P, ∀ t, covariation I J X Y t ω = covariation I' J' X' Y' t ω := by
  refine (tendstoUcp_productSum hI hJ hX hXc hY hYc isGridSequence_dyadic).ae_eq
    ((tendstoUcp_productSum hI' hJ' hX' hXc' hY' hYc' isGridSequence_dyadic).congr (fun m ↦ ?_)
      (.of_forall fun _ _ ↦ rfl))
  filter_upwards [hXX, hYY] with ω h1 h2 t
  simp only [productSum, pathProductSum, cellProduct, h1, h2]

/-- For every real `a`, `[X, X] + 2 a [X, Y] + a² [Y, Y]` is increasing along almost every path: it
is the limit of the sums of the squared increments of `X + a Y`. -/
theorem ae_monotone_covariation_add_smul (hI : IsIntegralOperator 𝓕 P X I)
    (hJ : IsIntegralOperator 𝓕 P Y J) (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω))
    (hY : StronglyAdapted 𝓕 Y) (hYc : ∀ ω, IsCadlag (Y · ω)) (a : ℝ) :
    ∀ᵐ ω ∂P, Monotone fun t ↦ covariation I I X X t ω + 2 * a * covariation I J X Y t ω
      + a ^ 2 * covariation J J Y Y t ω := by
  have hg := isGridSequence_dyadic
  set g : ℕ → ℕ → ℝ≥0 := fun m i ↦ i / 2 ^ m
  set n : ℕ → ℕ := fun m ↦ m * 2 ^ m
  have h : TendstoUcp P (fun m ↦ productSum (X + a • Y) (X + a • Y) (g m) (n m)) atTop
      (covariation I I X X + (2 * a) • covariation I J X Y + a ^ 2 • covariation J J Y Y) := by
    have e (m : ℕ) : productSum (X + a • Y) (X + a • Y) (g m) (n m)
        = productSum X X (g m) (n m) + (2 * a) • productSum X Y (g m) (n m)
          + a ^ 2 • productSum Y Y (g m) (n m) := by
      rw [productSum_add_smul_left, productSum_comm X (X + a • Y), productSum_comm Y (X + a • Y),
        productSum_add_smul_left, productSum_add_smul_left, productSum_comm Y X]
      module
    simp only [e]
    exact ((tendstoUcp_productSum hI hI hX hXc hX hXc hg).add
      ((tendstoUcp_productSum hI hJ hX hXc hY hYc hg).const_smul _)).add
      ((tendstoUcp_productSum hJ hJ hY hYc hY hYc hg).const_smul _)
  obtain ⟨φ, hφ, h1⟩ := h.exists_subseq_ae_tendsto
  filter_upwards [h1] with ω h2
  have h3 : IsCadlag ((X + a • Y) · ω) := (hXc ω).add ((hYc ω).const_smul a)
  exact monotone_of_tendsto_pathProductSum h3 (hg.comp hφ) h2

/-- **`[X, X]` is increasing** along almost every path. -/
theorem ae_monotone_covariation_self (hI : IsIntegralOperator 𝓕 P X I) (hX : StronglyAdapted 𝓕 X)
    (hXc : ∀ ω, IsCadlag (X · ω)) : ∀ᵐ ω ∂P, Monotone (covariation I I X X · ω) := by
  simpa using ae_monotone_covariation_add_smul hI hI hX hXc hX hXc 0

/-- **The covariation has locally bounded variation** along almost every path. By polarisation it is
a difference of two increasing paths. -/
theorem ae_locallyBoundedVariationOn_covariation (hI : IsIntegralOperator 𝓕 P X I)
    (hJ : IsIntegralOperator 𝓕 P Y J) (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω))
    (hY : StronglyAdapted 𝓕 Y) (hYc : ∀ ω, IsCadlag (Y · ω)) :
    ∀ᵐ ω ∂P, LocallyBoundedVariationOn (covariation I J X Y · ω) univ := by
  filter_upwards [ae_monotone_covariation_add_smul hI hJ hX hXc hY hYc 4⁻¹,
    ae_monotone_covariation_add_smul hI hJ hX hXc hY hYc (-4⁻¹)] with ω h1 h2
  convert locallyBoundedVariationOn_sub (h1.monotoneOn univ).locallyBoundedVariationOn
    (h2.monotoneOn univ).locallyBoundedVariationOn using 1
  ext t
  ring

end Laws

/-! ### Jumps -/

/-- **The jumps of the covariation** are the products of the jumps: `Δ[X, Y] = ΔX ΔY`. -/
theorem jump_covariation_ae_eq (hI : IsIntegralOperator 𝓕 P X I)
    (hJ : IsIntegralOperator 𝓕 P Y J) (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω))
    (hY : StronglyAdapted 𝓕 Y) (hYc : ∀ ω, IsCadlag (Y · ω)) : ∀ᵐ ω ∂P, ∀ t,
      covariation I J X Y t ω - leftLim (covariation I J X Y · ω) t
        = (X t ω - leftLim (X · ω) t) * (Y t ω - leftLim (Y · ω) t) := by
  have hXm := stronglyMeasurable_leftProcess hX hXc
  have hYm := stronglyMeasurable_leftProcess hY hYc
  have hXb := isLocallyBounded_leftProcess (P := P) hX hXc
  have hYb := isLocallyBounded_leftProcess (P := P) hY hYc
  filter_upwards [hI.jump_ae_eq hYm hYb, hJ.jump_ae_eq hXm hXb] with ω h1 h2 t
  replace h1 := h1 t
  replace h2 := h2 t
  simp only [leftProcess] at h1 h2
  rcases eq_or_neBot (𝓝[<] t) with h0 | h0
  · simp only [leftLim_eq_of_eq_bot _ h0, sub_self, mul_zero]
  have h3 := ((((hXc ω).tendsto_nhdsLT_leftLim t).mul ((hYc ω).tendsto_nhdsLT_leftLim t)).sub_const
    (X 0 ω * Y 0 ω)).sub ((hI.cadlag _ hYm hYb ω).tendsto_nhdsLT_leftLim t) |>.sub
      ((hJ.cadlag _ hXm hXb ω).tendsto_nhdsLT_leftLim t)
  rw [show leftLim (covariation I J X Y · ω) t = _ from leftLim_eq_of_tendsto h3]
  simp only [covariation]
  linear_combination -h1 - h2

/-- `[X, Y]` is continuous at the times at which one of the two processes is. -/
theorem ae_continuousAt_covariation (hI : IsIntegralOperator 𝓕 P X I)
    (hJ : IsIntegralOperator 𝓕 P Y J) (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω))
    (hY : StronglyAdapted 𝓕 Y) (hYc : ∀ ω, IsCadlag (Y · ω)) : ∀ᵐ ω ∂P, ∀ t,
      ContinuousAt (X · ω) t ∨ ContinuousAt (Y · ω) t →
        ContinuousAt (covariation I J X Y · ω) t := by
  filter_upwards [jump_covariation_ae_eq hI hJ hX hXc hY hYc] with ω h t ht
  have hc := isCadlag_covariation hI hJ hX hXc hY hYc ω
  have h0 : covariation I J X Y t ω - leftLim (covariation I J X Y · ω) t = 0 := by
    rw [h t]
    rcases ht with ht | ht
    · rw [ht.continuousWithinAt.leftLim_eq, sub_self, zero_mul]
    · rw [ht.continuousWithinAt.leftLim_eq, sub_self, mul_zero]
  have hl := hc.tendsto_nhdsLT_leftLim t
  rw [← sub_eq_zero.1 h0] at hl
  exact continuousAt_iff_continuous_left'_right'.2 ⟨hl, hc.isRightContinuous t⟩

/-- **The squared jumps are summable** over bounded intervals, and their sum over `(s, t]` is at
most `[X, X]_t - [X, X]_s`, almost surely for all `s ≤ t` at once. So `[X, X]` without the sum of
the squared jumps is still increasing. -/
theorem ae_tsum_sq_jump_le_sub [IsFiniteMeasure P] (hI : IsIntegralOperator 𝓕 P X I)
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω)) : ∀ᵐ ω ∂P, ∀ s t, s ≤ t →
      Summable (fun r : Ioc s t ↦ (X r ω - leftLim (X · ω) r) ^ 2) ∧
        ∑' r : Ioc s t, (X r ω - leftLim (X · ω) r) ^ 2
          ≤ covariation I I X X t ω - covariation I I X X s ω := by
  filter_upwards [ae_monotone_covariation_self hI hX hXc,
    jump_covariation_ae_eq hI hI hX hXc hX hXc] with ω h1 h2 s t hst
  have h3 (u : Finset (Ioc s t)) : ∑ r ∈ u, (X r ω - leftLim (X · ω) r) ^ 2
      ≤ covariation I I X X t ω - covariation I I X X s ω := by
    have h4 := h1.sum_sub_leftLim_le (u.map (Embedding.subtype _)) hst fun r hr ↦ by
      obtain ⟨v, -, rfl⟩ := Finset.mem_map.1 hr
      exact v.2
    simp only [Finset.sum_map, h2, ← pow_two] at h4
    exact h4
  exact ⟨summable_of_sum_le (fun _ ↦ sq_nonneg _) h3,
    Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) h3⟩

/-- **The sum of the squared jumps** of `X` over `(0, t]` is at most `[X, X]_t`, almost surely for
all `t` at once. -/
theorem ae_tsum_sq_jump_le_covariation_self [IsFiniteMeasure P] (hI : IsIntegralOperator 𝓕 P X I)
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω)) : ∀ᵐ ω ∂P, ∀ t,
      Summable (fun s : Ioc 0 t ↦ (X s ω - leftLim (X · ω) s) ^ 2) ∧
        ∑' s : Ioc 0 t, (X s ω - leftLim (X · ω) s) ^ 2 ≤ covariation I I X X t ω := by
  filter_upwards [ae_tsum_sq_jump_le_sub hI hX hXc, ae_covariation_zero hI hI hX hXc hX hXc]
    with ω h1 h2 t
  simpa only [h2, sub_zero] using h1 0 t zero_le

/-! ### Processes of finite variation -/

/-- For a càdlàg `y` and an increasing right-continuous `b` the sum of `Δb Δy` over the jumps in
`(0, t]` converges absolutely, and the sums of the products of the increments tend to it. -/
theorem exists_hasSum_jump_mul_of_monotone (hy : IsCadlag y) (hb : Monotone b)
    (hbr : IsRightContinuous b) {g : ℕ → ℕ → ℝ≥0} {n : ℕ → ℕ} (hg : IsGridSequence g n)
    (t : ℝ≥0) : ∃ L, HasSum (fun s : Ioc 0 t ↦ (b s - leftLim b s) * (y s - leftLim y s)) L ∧
      Tendsto (fun m ↦ pathProductSum b y (g m) (n m) t) atTop (𝓝 L) := by
  let β : StieltjesFunction ℝ≥0 := ⟨b, hb, fun x ↦ continuousWithinAt_Ioi_iff_Ici.1 (hbr x)⟩
  set μ := β.measure.restrict (Ioc 0 t)
  have hμ : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ, StieltjesFunction.measure_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  obtain ⟨C, hC'⟩ := (isBounded_image_of_isCadlag_of_isCompact hy
    (isCompact_Icc (a := 0) (b := t))).exists_norm_le
  have hC (s : ℝ≥0) (hs : s ≤ t) : |y s| ≤ C := hC' _ (mem_image_of_mem _ ⟨zero_le, hs⟩)
  set F : ℕ → ℝ≥0 → ℝ := fun m s ↦ ∑ k ∈ Finset.range (n m), (Ioc (g m k) (g m (k + 1))).indicator
    (fun _ ↦ y (min (g m (k + 1)) t) - y (min (g m k) t)) s
  have hFm (m : ℕ) : Measurable (F m) :=
    Finset.measurable_fun_sum _ fun k _ ↦ measurable_const.indicator measurableSet_Ioc
  have hFb (m : ℕ) (s : ℝ≥0) (hs : 0 < s) : ‖F m s‖ ≤ C + C := by
    have h0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 zero_le)
    by_cases h : s ≤ g m (n m)
    · obtain ⟨k, hk, hk1⟩ := exists_mem_cell (hg.mono m) ⟨(hg.zero m).trans_lt hs, h⟩
      simp only [F]
      rw [sum_indicator_cell (hg.mono m) hk hk1 fun k ↦
        y (min (g m (k + 1)) t) - y (min (g m k) t)]
      exact (abs_sub _ _).trans (add_le_add (hC _ (min_le_right _ _)) (hC _ (min_le_right _ _)))
    · simp only [F]
      rw [Finset.sum_eq_zero fun i hi ↦ indicator_of_notMem (fun h1 ↦ h
        ((mem_Ioc.1 h1).2.trans (hg.mono m (Nat.succ_le_of_lt (Finset.mem_range.1 hi))))) _,
        norm_zero]
      exact add_nonneg h0 h0
  have hFl (s : ℝ≥0) (hs : s ∈ Ioc 0 t) :
      Tendsto (fun m ↦ F m s) atTop (𝓝 (y s - leftLim y s)) := by
    refine (hg.tendsto_increment hy hs.1 hs.2).congr' ?_
    filter_upwards [hg.eventually_cellIndex hs.1] with m hm
    exact (sum_indicator_cell (hg.mono m) hm.1 hm.2 fun k ↦
      y (min (g m (k + 1)) t) - y (min (g m k) t)).symm
  have hmem : ∀ᵐ s ∂μ, s ∈ Ioc 0 t := ae_restrict_mem measurableSet_Ioc
  have hlim : ∀ᵐ s ∂μ, Tendsto (fun m ↦ F m s) atTop (𝓝 (y s - leftLim y s)) :=
    hmem.mono fun s hs ↦ hFl s hs
  have hint : Integrable (fun s ↦ y s - leftLim y s) μ := by
    refine Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae atTop
      (fun m ↦ (hFm m).aestronglyMeasurable) hlim) (C + C) ?_
    filter_upwards [hmem] with s hs
    exact le_of_tendsto (hFl s hs).norm (.of_forall fun m ↦ hFb m s hs.1)
  refine ⟨∫ s, (y s - leftLim y s) ∂μ, ?_, ?_⟩
  · -- the jump times are countable, and a jump of `b` is the mass of a point
    set D := leftJumpSet y ∩ Ioc 0 t
    have hD : Countable D :=
      ((countable_leftJumpSet_of_isCadlag hy).mono inter_subset_left).to_subtype
    have h1 : ∫ s, (y s - leftLim y s) ∂μ = ∫ s in ⋃ s : D, {(s : ℝ≥0)}, (y s - leftLim y s)
        ∂β.measure := by
      rw [iUnion_of_singleton_coe]
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc inter_subset_right
        fun s hs ↦ ?_
      rw [sub_eq_zero]
      by_contra h
      exact hs.2 ⟨Ne.symm h, hs.1⟩
    have h2 := hasSum_integral_iUnion (μ := β.measure) (s := fun s : D ↦ {(s : ℝ≥0)})
      (f := fun s ↦ y s - leftLim y s) (fun _ ↦ measurableSet_singleton _)
      (fun r s hrs ↦ disjoint_singleton.2 (Subtype.coe_injective.ne hrs))
      (by
        rw [iUnion_of_singleton_coe]
        exact IntegrableOn.mono_set hint inter_subset_right)
    rw [← h1] at h2
    simp only [integral_singleton, measureReal_def, StieltjesFunction.measure_singleton,
      smul_eq_mul] at h2
    have h3 (s : ℝ≥0) : (ENNReal.ofReal (β s - leftLim β s)).toReal = b s - leftLim b s :=
      ENNReal.toReal_ofReal (sub_nonneg.2 (hb.leftLim_le le_rfl))
    simp only [h3] at h2
    set f : ℝ≥0 → ℝ := fun s ↦ (b s - leftLim b s) * (y s - leftLim y s)
    have h4 : D.indicator f = (Ioc 0 t).indicator f := by
      change (leftJumpSet y ∩ Ioc 0 t).indicator f = _
      rw [inter_comm, ← indicator_indicator]
      refine congrArg _ (indicator_eq_self.2 fun s hs ↦ ?_)
      exact Ne.symm (sub_ne_zero.1 (right_ne_zero_of_mul hs))
    have h6 := (hasSum_subtype_iff_indicator (f := f)).1 h2
    rw [h4] at h6
    exact (hasSum_subtype_iff_indicator (f := f)).2 h6
  · refine (tendsto_integral_of_dominated_convergence (fun _ ↦ C + C)
      (fun m ↦ (hFm m).aestronglyMeasurable) (integrable_const _)
      (fun m ↦ hmem.mono fun s hs ↦ hFb m s hs.1) hlim).congr fun m ↦ ?_
    simp only [F, pathProductSum, cellProduct]
    rw [integral_finsetSum _ fun k _ ↦ (integrable_const _).indicator measurableSet_Ioc]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul, measureReal_def,
      Measure.restrict_apply measurableSet_Ioc]
    have h : Ioc (g m k) (g m (k + 1)) ∩ Ioc 0 t = Ioc (min (g m k) t) (min (g m (k + 1)) t) := by
      ext s
      simp only [mem_inter_iff, mem_Ioc, le_min_iff, min_lt_iff]
      refine ⟨fun h ↦ ⟨.inl h.1.1, h.1.2, h.2.2⟩, fun h ↦ ?_⟩
      have h1 := h.1.resolve_right h.2.2.not_gt
      exact ⟨⟨h1, h.2.1⟩, zero_le.trans_lt h1, h.2.2⟩
    rw [h, StieltjesFunction.measure_Ioc, ENNReal.toReal_ofReal
      (sub_nonneg.2 (hb (min_le_min_right _ (hg.mono m k.le_succ))))]

/-- **The sum of `Δb Δy` over the jumps in `(0, t]`** converges absolutely, and the sums of the
products of the increments along fine grids tend to it. Here `y` is càdlàg, and `b` is
right-continuous and of locally bounded variation. -/
theorem tendsto_pathProductSum_of_boundedVariation (hy : IsCadlag y)
    (hb : LocallyBoundedVariationOn b univ) (hbr : IsRightContinuous b) {g : ℕ → ℕ → ℝ≥0}
    {n : ℕ → ℕ} (hg : IsGridSequence g n) (t : ℝ≥0) :
    Summable (fun s : Ioc 0 t ↦ (b s - leftLim b s) * (y s - leftLim y s)) ∧
      Tendsto (fun m ↦ pathProductSum b y (g m) (n m) t) atTop
        (𝓝 (∑' s : Ioc 0 t, (b s - leftLim b s) * (y s - leftLim y s))) := by
  -- `b` is the difference of two increasing right-continuous paths
  set v := variationOnFromTo b univ 0
  have hv : Monotone v := monotoneOn_univ.1 (variationOnFromTo.monotoneOn hb (mem_univ 0))
  have hw : Monotone (v - b) :=
    monotoneOn_univ.1 (variationOnFromTo.sub_self_monotoneOn hb (mem_univ 0))
  have hvr : IsRightContinuous v := isRightContinuous_variationOnFromTo hbr hb 0
  have hwr : IsRightContinuous (v - b) := fun x ↦ (hvr x).sub (hbr x)
  obtain ⟨L, h1, h2⟩ := exists_hasSum_jump_mul_of_monotone hy hv hvr hg t
  obtain ⟨M, h3, h4⟩ := exists_hasSum_jump_mul_of_monotone hy hw hwr hg t
  have hl (s : ℝ≥0) : leftLim b s = leftLim v s - leftLim (v - b) s := by
    have h := leftLim_add_mul ⟨hvr, fun t ↦ ⟨_, hv.tendsto_leftLim t⟩⟩
      ⟨hwr, fun t ↦ ⟨_, hw.tendsto_leftLim t⟩⟩ (-1) s
    rw [neg_one_mul, ← sub_eq_add_neg] at h
    rw [← h]
    congr 1
    ext r
    simp
  have h5 : HasSum (fun s : Ioc 0 t ↦ (b s - leftLim b s) * (y s - leftLim y s)) (L - M) :=
    (h1.sub h3).congr_fun fun s ↦ by
      rw [hl]
      simp only [Pi.sub_apply]
      ring
  refine ⟨h5.summable, ?_⟩
  rw [h5.tsum_eq]
  refine (h2.sub h4).congr fun m ↦ ?_
  rw [pathProductSum, pathProductSum, pathProductSum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [cellProduct, Pi.sub_apply]
  ring

/-- **The covariation with a process of finite variation is the sum of the common jumps**:
`[A, X]_t = ∑_{0 < s ≤ t} ΔA_s ΔX_s` for all `t`, almost surely, and the sum converges absolutely.
Only almost every path of `A` need have locally bounded variation. -/
theorem ae_hasSum_covariation [IsFiniteMeasure P] (hI : IsIntegralOperator 𝓕 P A I)
    (hJ : IsIntegralOperator 𝓕 P X J) (hA : StronglyAdapted 𝓕 A) (hAc : ∀ ω, IsCadlag (A · ω))
    (hAv : ∀ᵐ ω ∂P, LocallyBoundedVariationOn (A · ω) univ) (hX : StronglyAdapted 𝓕 X)
    (hXc : ∀ ω, IsCadlag (X · ω)) : ∀ᵐ ω ∂P, ∀ t,
      HasSum (fun s : Ioc 0 t ↦ (A s ω - leftLim (A · ω) s) * (X s ω - leftLim (X · ω) s))
        (covariation I J A X t ω) := by
  obtain ⟨φ, hφ, h⟩ := (tendstoUcp_productSum hI hJ hA hAc hX hXc
    isGridSequence_dyadic).exists_subseq_ae_tendsto
  filter_upwards [h, hAv] with ω h1 h2 t
  obtain ⟨h3, h4⟩ := tendsto_pathProductSum_of_boundedVariation (hXc ω) h2 (hAc ω).isRightContinuous
    (isGridSequence_dyadic.comp hφ) t
  rw [tendsto_nhds_unique (h1 t) h4]
  exact h3.hasSum

/-- **`[A, X] = 0` if `A` has finite variation and the two processes have no common jump**, in
particular if one of them is continuous. -/
theorem covariation_ae_eq_zero [IsFiniteMeasure P] (hI : IsIntegralOperator 𝓕 P A I)
    (hJ : IsIntegralOperator 𝓕 P X J) (hA : StronglyAdapted 𝓕 A) (hAc : ∀ ω, IsCadlag (A · ω))
    (hAv : ∀ᵐ ω ∂P, LocallyBoundedVariationOn (A · ω) univ) (hX : StronglyAdapted 𝓕 X)
    (hXc : ∀ ω, IsCadlag (X · ω))
    (h : ∀ᵐ ω ∂P, ∀ t, ContinuousAt (A · ω) t ∨ ContinuousAt (X · ω) t) :
    ∀ᵐ ω ∂P, ∀ t, covariation I J A X t ω = 0 := by
  filter_upwards [ae_hasSum_covariation hI hJ hA hAc hAv hX hXc, h] with ω h1 h2 t
  refine (h1 t).unique (hasSum_zero.congr_fun fun s ↦ ?_)
  rcases h2 s with h3 | h3
  · rw [h3.continuousWithinAt.leftLim_eq, sub_self, zero_mul]
  · rw [h3.continuousWithinAt.leftLim_eq, sub_self, mul_zero]

/-! ### The product rule -/

/-- **The product rule**: if `L` is an integral operator for `[X, Y]`, then
`∫ H d(XY) = ∫ H Y₋ dX + ∫ H X₋ dY + ∫ H d[X, Y]` is one for `XY`. -/
theorem IsIntegralOperator.mul (hI : IsIntegralOperator 𝓕 P X I) (hJ : IsIntegralOperator 𝓕 P Y J)
    (hL : IsIntegralOperator 𝓕 P (covariation I J X Y) L) (hX : StronglyAdapted 𝓕 X)
    (hXc : ∀ ω, IsCadlag (X · ω)) (hY : StronglyAdapted 𝓕 Y) (hYc : ∀ ω, IsCadlag (Y · ω)) :
    IsIntegralOperator 𝓕 P (X * Y) fun H ↦
      I (H * leftProcess Y) + J (H * leftProcess X) + L H := by
  refine (((hI.assoc (stronglyMeasurable_leftProcess hY hYc)
    (isLocallyBounded_leftProcess hY hYc)).add (hJ.assoc (stronglyMeasurable_leftProcess hX hXc)
      (isLocallyBounded_leftProcess hX hXc))).add hL).iff_of_sub_zero.2 (.of_forall fun ω t ↦ ?_)
  simp only [covariation, Pi.add_apply, Pi.mul_apply]
  ring

/-- If the filtration is complete, the covariation is indistinguishable from a process of finite
variation. -/
theorem exists_isCadlagFiniteVariation_covariation [IsFiniteMeasure P] [𝓕.IsComplete P]
    (hI : IsIntegralOperator 𝓕 P X I) (hJ : IsIntegralOperator 𝓕 P Y J)
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω)) (hY : StronglyAdapted 𝓕 Y)
    (hYc : ∀ ω, IsCadlag (Y · ω)) : ∃ A, IsCadlagFiniteVariation 𝓕 A ∧
      ∀ᵐ ω ∂P, ∀ t, covariation I J X Y t ω = A t ω := by
  obtain ⟨A, hA, hp, h⟩ := exists_stronglyAdapted_forall_of_ae (P := P)
    (stronglyAdapted_covariation hI hJ hX hXc hY hYc)
    (p := fun a ↦ IsCadlag a ∧ a 0 = 0 ∧ LocallyBoundedVariationOn a univ) (c := fun _ ↦ 0)
    ⟨.const, rfl, (monotone_const.monotoneOn _).locallyBoundedVariationOn⟩
    (by filter_upwards [ae_covariation_zero hI hJ hX hXc hY hYc,
        ae_locallyBoundedVariationOn_covariation hI hJ hX hXc hY hYc] with ω h0 hv using
      ⟨isCadlag_covariation hI hJ hX hXc hY hYc ω, h0, hv⟩)
  exact ⟨A, ⟨hA, fun ω ↦ (hp ω).1, fun ω ↦ (hp ω).2.1, fun ω ↦ (hp ω).2.2⟩, h⟩

/-- **The covariation has an integral operator** if the filtration is complete: the Stieltjes
integral along the paths. -/
theorem exists_isIntegralOperator_covariation [IsFiniteMeasure P] [𝓕.IsComplete P]
    (hI : IsIntegralOperator 𝓕 P X I) (hJ : IsIntegralOperator 𝓕 P Y J)
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω)) (hY : StronglyAdapted 𝓕 Y)
    (hYc : ∀ ω, IsCadlag (Y · ω)) : ∃ L, IsIntegralOperator 𝓕 P (covariation I J X Y) L := by
  obtain ⟨A, hA, h⟩ := exists_isCadlagFiniteVariation_covariation hI hJ hX hXc hY hYc
  exact ⟨_, hA.isIntegralOperator.iff_of_sub_zero.2
    (h.mono fun ω hω t ↦ by rw [hω, hω])⟩

/-- **The product of two adapted càdlàg processes with an integral operator has one**, if the
filtration is complete. -/
theorem exists_isIntegralOperator_mul [IsFiniteMeasure P] [𝓕.IsComplete P]
    (hI : IsIntegralOperator 𝓕 P X I) (hJ : IsIntegralOperator 𝓕 P Y J)
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω)) (hY : StronglyAdapted 𝓕 Y)
    (hYc : ∀ ω, IsCadlag (Y · ω)) : ∃ K, IsIntegralOperator 𝓕 P (X * Y) K := by
  obtain ⟨L, hL⟩ := exists_isIntegralOperator_covariation hI hJ hX hXc hY hYc
  exact ⟨_, hI.mul hJ hL hX hXc hY hYc⟩

/-! ### Continuous semimartingales -/

/-- **The covariation of two continuous local martingales** is the continuous process `Q` of finite
variation for which `M N - Q` is a local martingale. Indeed `M N = [M, N] + ∫ N dM + ∫ M dN` is
another such decomposition, and there is only one. -/
theorem covariation_ae_eq_of_isLocalMartingale_mul_sub [IsProbabilityMeasure P] [𝓕.IsComplete P]
    {M N Q : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale M 𝓕 P) (hMa : StronglyAdapted 𝓕 M)
    (hMc : ∀ ω, Continuous (M · ω)) (hM0 : ∀ ω, M 0 ω = 0) (hN : IsLocalMartingale N 𝓕 P)
    (hNa : StronglyAdapted 𝓕 N) (hNc : ∀ ω, Continuous (N · ω)) (hN0 : ∀ ω, N 0 ω = 0)
    (hQ : IsFiniteVariationProcess 𝓕 Q)
    (hMN : IsLocalMartingale (fun t ω ↦ M t ω * N t ω - Q t ω) 𝓕 P)
    (hI : IsIntegralOperator 𝓕 P M I) (hJ : IsIntegralOperator 𝓕 P N J) :
    ∀ᵐ ω ∂P, ∀ t, covariation I J M N t ω = Q t ω := by
  obtain ⟨A, hA, -⟩ := exists_isLocalBracket hM hMa hMc hM0
  obtain ⟨B, hB, -⟩ := exists_isLocalBracket hN hNa hNc hN0
  have hMd (ω : Ω) : IsCadlag (M · ω) := (hMc ω).isCadlag
  have hNd (ω : Ω) : IsCadlag (N · ω) := (hNc ω).isCadlag
  have h1 : IsIntegrandFor 𝓕 P M A (leftProcess N) := ⟨hM, hMa, hMc, hM0, hA,
    stronglyMeasurable_leftProcess hNa hNd, isLocallyBounded_leftProcess hNa hNd⟩
  have h2 : IsIntegrandFor 𝓕 P N B (leftProcess M) := ⟨hN, hNa, hNc, hN0, hB,
    stronglyMeasurable_leftProcess hMa hMd, isLocallyBounded_leftProcess hMa hMd⟩
  obtain ⟨U, hU⟩ := h1.exists_isLocalMartingaleIntegral
  obtain ⟨V, hV⟩ := h2.exists_isLocalMartingaleIntegral
  refine (ae_forall_eq_of_decomposition (isLocalMartingale_add hU.isLocalMartingale
    hV.isLocalMartingale) hMN (hU.adapted.add hV.adapted)
    (fun t ↦ ((hMa t).mul (hNa t)).sub (hQ.adapted t))
    (fun ω ↦ (hU.continuous ω).add (hV.continuous ω))
    (fun ω ↦ ((hMc ω).mul (hNc ω)).sub (hQ.continuous ω)) (fun ω ↦ by simp [hU.zero, hV.zero])
    (fun ω ↦ by simp [hM0, hQ.zero])
    (ae_locallyBoundedVariationOn_covariation hI hJ hMa hMd hNa hNd)
    (.of_forall hQ.boundedVariation) ?_).mono fun ω h t ↦ (h t).2
  filter_upwards [hU.ae_eq_of_isIntegralOperator hI, hV.ae_eq_of_isIntegralOperator hJ]
    with ω h h' t
  simp only [covariation, h t, h' t, hM0]
  ring

/-- **For a continuous local martingale `[M, M]` is the bracket**: the increasing continuous process
`A` for which `M² - A` is a local martingale. -/
theorem IsLocalBracket.covariation_ae_eq [IsProbabilityMeasure P] [𝓕.IsComplete P]
    {M : ℝ≥0 → Ω → ℝ} (hA : IsLocalBracket 𝓕 P M A) (hM : IsLocalMartingale M 𝓕 P)
    (had : StronglyAdapted 𝓕 M) (hc : ∀ ω, Continuous (M · ω)) (h0 : ∀ ω, M 0 ω = 0)
    (hI : IsIntegralOperator 𝓕 P M I) : ∀ᵐ ω ∂P, ∀ t, covariation I I M M t ω = A t ω :=
  covariation_ae_eq_of_isLocalMartingale_mul_sub hM had hc h0 hM had hc h0
    ⟨hA.toIsCadlagIncreasing.isCadlagFiniteVariation, hA.continuous⟩
    (by simpa only [pow_two] using hA.localMartingale) hI hI

/-- Up to `T` the sum of the squared increments of `M` along the dyadic grid of mesh `T / 2 ^ m` is
the library's `sqSum` over the dyadic nodes of `[0, T]`: the grid goes on after `T`, but these cells
contribute nothing. -/
theorem productSum_self_eq_sqSum (M : ℝ≥0 → Ω → ℝ) {T t : ℝ≥0} (ht : t ≤ T) {m : ℕ} (hm : 1 ≤ m)
    (ω : Ω) : productSum M M (fun i ↦ T * ((i : ℝ≥0) / 2 ^ m)) (m * 2 ^ m) t ω
      = sqSum M (fun k ↦ min (dyadicNode T m k) t) (2 ^ m) ω := by
  have hn (i : ℕ) : T * ((i : ℝ≥0) / 2 ^ m) = dyadicNode T m i := by
    rw [dyadicNode, unifPart, mul_comm, Nat.cast_pow, Nat.cast_ofNat]
  simp only [productSum, pathProductSum, cellProduct, hn, ← pow_two, sqSum]
  refine (Finset.sum_subset (Finset.range_subset_range.2 (Nat.le_mul_of_pos_left _ hm))
    fun i _ hi ↦ ?_).symm
  have hi' : t ≤ dyadicNode T m i := ht.trans ((dyadicNode_top T m).symm.trans_le
    (dyadicNode_mono T m (not_lt.1 fun h ↦ hi (Finset.mem_range.2 h))))
  rw [min_eq_right hi', min_eq_right (hi'.trans (dyadicNode_mono T m i.le_succ)), sub_self,
    zero_pow two_ne_zero]

/-- **The sums of squared increments of a continuous local martingale converge to its bracket**,
uniformly on `[0, T]` in probability, along the dyadic grids. -/
theorem IsLocalBracket.tendsto_measure_sqSum [IsProbabilityMeasure P] [𝓕.IsComplete P]
    {M : ℝ≥0 → Ω → ℝ} (hA : IsLocalBracket 𝓕 P M A) (hM : IsLocalMartingale M 𝓕 P)
    (had : StronglyAdapted 𝓕 M) (hc : ∀ ω, Continuous fun t ↦ M t ω) (h0 : ∀ ω, M 0 ω = 0)
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P {ω | ∃ t ≤ T,
      ε ≤ |sqSum M (fun k ↦ min (dyadicNode T n k) t) (2 ^ n) ω - A t ω|}) atTop (𝓝 0) := by
  rcases eq_or_ne T 0 with rfl | hT
  · refine tendsto_const_nhds.congr fun n ↦ (measure_mono_null ?_ measure_empty).symm
    rintro ω ⟨t, ht, h⟩
    obtain rfl := le_antisymm ht zero_le
    refine hε.not_ge (h.trans_eq ?_)
    simp [sqSum, hA.zero]
  have hMc (ω : Ω) : IsCadlag (M · ω) := (hc ω).isCadlag
  obtain ⟨I, hI⟩ := (isIntegrator_of_isLocalMartingale hM had hMc).exists_isIntegralOperator
  have hg := isGridSequence_dyadic.const_mul (pos_iff_ne_zero.2 hT)
  have h := (tendstoUcp_productSum hI hI had hMc had hMc hg).congr
    (fun _ ↦ .of_forall fun _ _ ↦ rfl) (hA.covariation_ae_eq hM had hc h0 hI)
  refine (tendstoUcp_iff_forall_exists_le.1 h T ε hε).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  refine congrArg P (Set.ext fun ω ↦ exists_congr fun t ↦ and_congr_right fun ht ↦ ?_)
  rw [productSum_self_eq_sqSum M ht hm]

/-- For a continuous semimartingale `X` with martingale part `M` and any integrator `Y`, jumps
allowed, `[X, Y] = [M, Y]`. -/
theorem IsSemimartingaleDecomposition.covariation_left_ae_eq [IsFiniteMeasure P] [𝓕.IsComplete P]
    {M F : ℝ≥0 → Ω → ℝ} (hX : IsSemimartingaleDecomposition 𝓕 P X M F)
    (hX0 : StronglyMeasurable[𝓕 0] (X 0)) (hI : IsIntegralOperator 𝓕 P X I)
    (hK : IsIntegralOperator 𝓕 P M K) (hJ : IsIntegralOperator 𝓕 P Y J) (hY : StronglyAdapted 𝓕 Y)
    (hYc : ∀ ω, IsCadlag (Y · ω)) :
    ∀ᵐ ω ∂P, ∀ t, covariation I J X Y t ω = covariation K J M Y t ω := by
  -- the part of finite variation, with the starting value
  set B : ℝ≥0 → Ω → ℝ := fun t ω ↦ X 0 ω + F t ω
  have e : X = M + (1 : ℝ) • B := funext₂ fun t ω ↦ by
    simp only [B, Pi.add_apply, one_smul]
    linarith [hX.eq_add t ω]
  have hF := hX.finiteVariation
  have hBc (ω : Ω) : Continuous (B · ω) := continuous_const.add (hF.continuous ω)
  have hB : StronglyAdapted 𝓕 B := fun t ↦ (hX0.mono (𝓕.mono zero_le)).add (hF.adapted t)
  have hBv (ω : Ω) : LocallyBoundedVariationOn (B · ω) univ := by
    simpa [B, add_comm] using locallyBoundedVariationOn_sub (hF.boundedVariation ω)
      ((monotone_const (c := -X 0 ω)).monotoneOn univ).locallyBoundedVariationOn
  have hBI := (hF.toIsCadlagFiniteVariation.isIntegralOperator (P := P)).iff_of_sub_zero (Y := B)
    |>.2 (.of_forall fun ω t ↦ by simp [B, hF.zero])
  rw [e] at hI ⊢
  filter_upwards [covariation_add_smul_ae_eq hI hK hBI hJ hX.adapted
    (fun ω ↦ (hX.continuous ω).isCadlag) hB (fun ω ↦ (hBc ω).isCadlag) hY hYc,
    covariation_ae_eq_zero hBI hJ hB (fun ω ↦ (hBc ω).isCadlag) (.of_forall hBv) hY hYc
      (.of_forall fun ω t ↦ .inl (hBc ω).continuousAt)] with ω h1 h2 t
  rw [h1 t, h2 t, mul_zero, add_zero]

/-- **The parts of finite variation do not contribute**: the covariation of two continuous
semimartingales is the one of their martingale parts. -/
theorem IsSemimartingaleDecomposition.covariation_ae_eq [IsFiniteMeasure P] [𝓕.IsComplete P]
    {M F N G : ℝ≥0 → Ω → ℝ} (hX : IsSemimartingaleDecomposition 𝓕 P X M F)
    (hY : IsSemimartingaleDecomposition 𝓕 P Y N G) (hX0 : StronglyMeasurable[𝓕 0] (X 0))
    (hY0 : StronglyMeasurable[𝓕 0] (Y 0)) (hI : IsIntegralOperator 𝓕 P X I)
    (hJ : IsIntegralOperator 𝓕 P Y J) (hK : IsIntegralOperator 𝓕 P M K)
    (hL : IsIntegralOperator 𝓕 P N L) :
    ∀ᵐ ω ∂P, ∀ t, covariation I J X Y t ω = covariation K L M N t ω := by
  have hYi := (hY.isSemimartingale hY0).isIntegrator
  filter_upwards [hX.covariation_left_ae_eq hX0 hI hK hJ hYi.adapted hYi.cadlag,
    hY.covariation_left_ae_eq hY0 hJ hL hK hX.adapted fun ω ↦ (hX.continuous ω).isCadlag]
    with ω h1 h2 t
  rw [h1 t, covariation_comm, h2 t, covariation_comm]

end MathFinLib
