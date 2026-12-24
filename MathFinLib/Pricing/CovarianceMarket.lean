/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Pricing.Market
public import MathFinLib.Probability.Brownian.Ito.Filtered.EnlargedRepresentation
public import MathFinLib.Probability.Gaussian.GaussianPartialMoments
import MathFinLib.Probability.Analysis.MeasurableCluster
import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoFormulaScalar
import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoLinear
import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoTransport
import MathFinLib.Probability.Brownian.Ito.Filtered.BrownianFamilySpace
import MathFinLib.Probability.Brownian.Ito.Filtered.CorrelatedMartingale
import MathFinLib.Probability.Martingales.FiniteVariationLocalMartingale
import MathFinLib.Probability.Martingales.MartingaleFrozen
import MathFinLib.Probability.Martingales.StochasticIntegral

/-!
# Markets given by the covariance rates of their prices

A desk estimates covariances of prices, not Brownian motions. This file starts from that side: a
`Market` whose deflated prices are continuous and have, under a pricing measure `Q`, the covariation
`∫₀ᵗ C i j ds` for a predictable matrix `C` (`Market.HasCovarianceRate`). By Doob's representation
of continuous local martingales
(`Probability/Brownian/Ito/Filtered/EnlargedRepresentation.lean`), every volatility matrix `σ` with
`σ σᵀ = C` then writes the prices as Itô integrals against independent Brownian motions
(`Market.HasCovarianceRate.exists_brownianFamily`), and for finitely many assets, if `C` is positive
semidefinite at every time and outcome, such a `σ` exists
(`Market.HasCovarianceRate.exists_volatility`). So a model given by its covariance rates is a model
given by a volatility matrix, and the choice of the square root, or of the number of factors, is no
assumption on the prices.

The Brownian motions live on an extension of the probability space. In general this cannot be
avoided: if `C` is zero, the prices are constant and the space may be a single point. Nor does a
matrix of full rank help: the Brownian motions run for all time and the prices are only described up
to `T`. The map from the extension preserves the measure and keeps every local martingale of the
market, so the joint law of the prices does not change.

When `C` is a constant matrix `C₀`, the deflated prices are those of the multi-asset Bachelier
market, up to `T` and on an extension of the space. A portfolio with the constant weights `w` has a
normal deflated gain of variance `wᵀ C₀ w T`, and in a money market a call on a basket, or on a
spread, has the Bachelier price at that variance (`Market.HasCovarianceRate.price_basketCall`). The
matrix may be singular, as it is when an index is quoted next to its members.

## Main definitions

* `Market.HasCovarianceRate`: the deflated prices have the covariation `∫₀ᵗ C i j ds` up to `T`.
* `Market.ofVolatilityMatrix`: the multi-asset Bachelier market with the volatility matrix `σ` and
  the interest rate `r`.

## Main results

* `Market.HasCovarianceRate.exists_brownianFamily`: prices with the covariance rate `σ σᵀ` are
  driven by Brownian motions with the volatility matrix `σ`.
* `Market.HasCovarianceRate.exists_volatility`: a positive semidefinite covariance rate has a
  predictable volatility matrix.
* `Market.HasCovarianceRate.exists_brownianFamily_const`,
  `Market.hasCovarianceRate_ofVolatilityMatrix`: a constant covariance rate `σ σᵀ` and the
  Bachelier market with the volatility matrix `σ`, each from the other.
* `Market.HasCovarianceRate.posSemidef`: a constant covariance rate is positive semidefinite.
* `Market.HasCovarianceRate.hasLaw_gain`: the law of the gain of a constant portfolio.
* `Market.HasCovarianceRate.price_basketCall`: the price of a basket call from the covariance
  matrix.
* `Market.exists_hasCovarianceRate`: every positive semidefinite matrix is the covariance rate of
  a market with a pricing measure.

## References

* [L. Bachelier, *Théorie de la spéculation*][Bachelier1900]
* [J. L. Doob, *Stochastic Processes*][Doob1953]
* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Theorem 3.4.2

## Tags

covariance matrix, volatility matrix, Bachelier model, basket option, spread option, martingale
representation, MSC 91G20, MSC 60G44, MSC 60H05, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory
open MathFinLib.AdaptedDrift MathFinLib.Contracts
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.LocalIto
open scoped NNReal ENNReal Matrix

universe u v

namespace Market

variable {Ω : Type u} {ι : Type*} {mΩ : MeasurableSpace Ω} {M : Market ι Ω} {T : ℝ≥0}
  {Q : Measure Ω} {C : ℝ≥0 → Ω → Matrix ι ι ℝ}

/-- **The covariance rate of the deflated prices up to `T`.** The deflated prices `X i` of the
market have continuous paths, and under `Q` the covariation of `X i` and `X j` up to `t ≤ T` is
`∫₀ᵗ C i j ds`, for a predictable matrix `C` with integrable diagonal on `(0, T]`: the product
`(X i - X i 0) (X j - X j 0)` less this integral, frozen at `T`, is a local martingale. If `C` is
positive semidefinite, its other entries are integrable too, by `2 |C i j| ≤ C i i + C j j`. This is
not asked of `C` here, and the integral of an entry that is not integrable counts as zero. The
definition says nothing about the drift of the prices. The condition is their covariation when the
deflated prices are local martingales under `Q`, as they are up to `T` for a pricing measure
(`Market.IsPricingMeasure`); the theorems below assume one. -/
structure HasCovarianceRate (M : Market ι Ω) (T : ℝ≥0) (Q : Measure Ω)
    (C : ℝ≥0 → Ω → Matrix ι ι ℝ) : Prop where
  continuous (i : ι) (ω : Ω) : Continuous fun t ↦ M.deflated i t ω
  predictable (i j : ι) : IsStronglyPredictable M.𝓕 fun t ω ↦ C t ω i j
  integrable (i : ι) (ω : Ω) : IntegrableOn (fun s ↦ C s ω i i) (Set.Ioc 0 T) timeMeasure
  covariation (i j : ι) : IsLocalMartingale (fun t ω ↦
    (M.deflated i (min t T) ω - M.deflated i 0 ω) * (M.deflated j (min t T) ω - M.deflated j 0 ω)
      - driftPath (fun s ω ↦ C s ω i j) (min t T) ω) M.𝓕 Q

/-- The deflated gain of an asset, frozen at `T`, is adapted. -/
theorem stronglyAdapted_deflated_sub (M : Market ι Ω) (T : ℝ≥0) (i : ι) :
    StronglyAdapted M.𝓕 fun t ω ↦ M.deflated i (min t T) ω - M.deflated i 0 ω := fun t ↦
  ((M.stronglyAdapted_deflated i (min t T)).mono (M.𝓕.mono (min_le_left t T))).sub
    ((M.stronglyAdapted_deflated i 0).mono (M.𝓕.mono zero_le))

/-- A predictable matrix `σ` with `σ σᵀ = C` has square integrable entries on `(0, T]`. -/
theorem HasCovarianceRate.pathwiseSquareIntegrable (h : M.HasCovarianceRate T Q C)
    {L : Type*} [Fintype L] {σ : ℝ≥0 → Ω → Matrix ι L ℝ}
    (hσ : ∀ i k, IsStronglyPredictable M.𝓕 fun t ω ↦ σ t ω i k)
    (hC : ∀ t ω, σ t ω * (σ t ω)ᵀ = C t ω) (i : ι) (k : L) :
    PathwiseSquareIntegrable M.𝓕 T fun t ω ↦ σ t ω i k := by
  refine ⟨hσ i k, fun ω ↦ (h.integrable i ω).mono' ?_ (ae_of_all _ fun s ↦ ?_)⟩
  · exact ((StronglyMeasurable.mono (hσ i k) M.𝓕.predictable_le_prod).comp_measurable
      measurable_prodMk_right).aestronglyMeasurable.pow 2
  · rw [Real.norm_of_nonneg (sq_nonneg _), ← hC, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, ← sq]
    exact Finset.single_le_sum (f := fun k ↦ σ s ω i k ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ k)

/-- The deflated prices less their initial values, frozen at `T`, have the bracket rates `σ σᵀ` up
to `T` and zero after it. -/
theorem HasCovarianceRate.hasMatrixBracket (h : M.HasCovarianceRate T Q C)
    (hQ : M.IsPricingMeasure T Q) {L : Type*} [Fintype L] {σ : ℝ≥0 → Ω → Matrix ι L ℝ}
    (hσ : ∀ i k, IsStronglyPredictable M.𝓕 fun t ω ↦ σ t ω i k)
    (hC : ∀ t ω, σ t ω * (σ t ω)ᵀ = C t ω) :
    HasMatrixBracket M.𝓕 Q (fun i t ω ↦ M.deflated i (min t T) ω - M.deflated i 0 ω)
      fun i k t ω ↦ (Set.Ioc 0 T).indicator (fun t ↦ σ t ω i k) t := by
  have := hQ.isProb
  have hcut (i j : ι) (s : ℝ≥0) (ω : Ω) : ∑ k, (Set.Ioc 0 T).indicator (fun t ↦ σ t ω i k) s
        * (Set.Ioc 0 T).indicator (fun t ↦ σ t ω j k) s
      = (Set.Ioc 0 T).indicator (fun s ↦ C s ω i j) s := by
    by_cases hs : s ∈ Set.Ioc 0 T
    · simp only [Set.indicator_of_mem hs, ← hC, Matrix.mul_apply, Matrix.transpose_apply]
    · simp only [Set.indicator_of_notMem hs, mul_zero, Finset.sum_const_zero]
  have h0 (i : ι) : Martingale (fun _ ↦ M.deflated i 0) M.𝓕 Q := by
    refine martingale_const_fun _ _ (M.stronglyAdapted_deflated i 0) ?_
    have := (hQ.martingale i).integrable 0
    rwa [min_eq_left zero_le] at this
  refine ⟨fun i t ↦ ?_, fun i ω ↦ ?_, fun i ω ↦ ?_, fun i ↦ ?_, fun i k T' ↦ ?_,
    fun i j ↦ ?_⟩
  · exact M.stronglyAdapted_deflated_sub T i t
  · exact ((h.continuous i ω).comp (continuous_id.min continuous_const)).sub continuous_const
  · rw [min_eq_left zero_le, sub_self]
  · exact Martingale.IsLocalMartingale ((hQ.martingale i).sub (h0 i)) fun ω ↦
      (((h.continuous i ω).comp (continuous_id.min continuous_const)).sub continuous_const).isCadlag
  · simpa only [cutIoc_coe_apply, Function.uncurry_apply_pair] using
      (h.pathwiseSquareIntegrable hσ hC i k).cut (τ := fun _ ↦ T) (T' := T')
        (fun _ ↦ MeasurableSet.const _) fun _ ↦ min_le_right _ _
  · simp only [hcut]
    have e (t : ℝ≥0) (ω : Ω) : driftPath (fun s ω ↦ (Set.Ioc 0 T).indicator
        (fun s ↦ C s ω i j) s) t ω = driftPath (fun s ω ↦ C s ω i j) (min t T) ω := by
      simpa only [cutIoc_coe_apply] using
        driftPath_cutIoc (fun _ ↦ T) (fun x ↦ C x.1 x.2 i j) t ω
    simp only [e]
    exact h.covariation i j

/-- **Prices given by their covariance rates are driven by Brownian motions.** Let `Q` be a pricing
measure of a market with finitely or countably many assets, let the deflated prices have the
covariance rate `C` up to `T`, and let `σ` be any predictable matrix with finitely many columns and
`σ σᵀ = C`. Then there are an extension `π : Ω₁ → Ω` of the probability space, in which every local
martingale of the market stays one, and independent Brownian motions `B k` on it with
`X i t = X i 0 + ∑ k, ∫₀ᵗ σ i k dB k` for all `t ≤ T`. -/
theorem HasCovarianceRate.exists_brownianFamily [Countable ι] (h : M.HasCovarianceRate T Q C)
    (hQ : M.IsPricingMeasure T Q) {L : Type v} [Fintype L] {σ : ℝ≥0 → Ω → Matrix ι L ℝ}
    (hσ : ∀ i k, IsStronglyPredictable M.𝓕 fun t ω ↦ σ t ω i k)
    (hC : ∀ t ω, σ t ω * (σ t ω)ᵀ = C t ω) :
    ∃ (Ω₁ : Type max u v) (m₁ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁)
      (_ : IsProbabilityMeasure P₁) (𝓕₁ : Filtration ℝ≥0 m₁) (π : Ω₁ → Ω),
      MeasurePreserving π P₁ Q ∧ (∀ t, @Measurable _ _ (𝓕₁ t) (M.𝓕 t) π) ∧
      (∀ Y : ℝ≥0 → Ω → ℝ, IsLocalMartingale Y M.𝓕 Q →
        IsLocalMartingale (fun t z ↦ Y t (π z)) 𝓕₁ P₁) ∧
      ∃ (B : L → ℝ≥0 → Ω₁ → ℝ) (hB : IsBrownianFamily B 𝓕₁ P₁)
        (hσ₁ : ∀ i k, PathwiseSquareIntegrable 𝓕₁ T fun t z ↦ σ t (π z) i k),
        (∀ k z, Continuous fun t ↦ B k t z) ∧
        ∀ i, ∀ᵐ z ∂P₁, ∀ t ≤ T, M.deflated i t (π z)
          = M.deflated i 0 (π z) + ∑ k, localItoMod (hB.filtered k) (hσ₁ i k) t z := by
  have := hQ.isProb
  obtain ⟨Ω₁, m₁, P₁, hP₁, 𝓕₁, π, hπ, -, hπm, hloc, B, hB, hσ', hBc, -, hrep⟩ :=
    (h.hasMatrixBracket hQ hσ hC).exists_extension
  have hσ₁ (i : ι) (k : L) : PathwiseSquareIntegrable 𝓕₁ T fun t z ↦ σ t (π z) i k := by
    simpa only [zero_add] using PathwiseSquareIntegrable.transport (r := 0) (φ := π)
      (fun t ↦ by rw [zero_add]; exact hπm t)
      (by rw [zero_add]; exact h.pathwiseSquareIntegrable hσ hC i k)
  refine ⟨Ω₁, m₁, P₁, hP₁, 𝓕₁, π, hπ, hπm, hloc, B, hB, hσ₁, hBc, fun i ↦ ?_⟩
  have hcut (k : L) := localItoMod_eq_until (hB.filtered k) (hBc k) (hσ' i k T) (hσ₁ i k)
    (τ := fun _ ↦ T) (fun _ ↦ MeasurableSet.const _)
    (ae_of_all _ fun z t ht _ ↦ Set.indicator_of_mem ht _)
  filter_upwards [hrep T i, ae_all_iff.2 hcut] with z h1 h2 t ht
  have h3 := h1 t ht
  rw [min_eq_left ht] at h3
  rw [← Finset.sum_congr rfl fun k _ ↦ h2 k t ht ht, ← h3]
  ring

/-- **A covariance rate has a volatility matrix.** If `C` is positive semidefinite at every time
and outcome, its positive semidefinite square root is predictable, so
`HasCovarianceRate.exists_brownianFamily` applies with as many Brownian motions as assets. -/
theorem HasCovarianceRate.exists_volatility [Fintype ι] (h : M.HasCovarianceRate T Q C)
    (hC : ∀ t ω, (C t ω).PosSemidef) :
    ∃ σ : ℝ≥0 → Ω → Matrix ι ι ℝ, (∀ i k, IsStronglyPredictable M.𝓕 fun t ω ↦ σ t ω i k) ∧
      ∀ t ω, σ t ω * (σ t ω)ᵀ = C t ω := by
  obtain ⟨R, hR, hRC⟩ := exists_measurable_matrixSqrt ι
  refine ⟨fun t ω ↦ R (C t ω), fun i k ↦ ?_, fun t ω ↦ hRC _ (hC t ω)⟩
  have hm : Measurable[M.𝓕.predictable] fun x : ℝ≥0 × Ω ↦ C x.1 x.2 :=
    @Measurable.of_eval _ _ _ M.𝓕.predictable _ _ fun i ↦
      @Measurable.of_eval _ _ _ M.𝓕.predictable _ _ fun j ↦ (h.predictable i j).measurable
  exact (((measurable_pi_apply k).comp (measurable_pi_apply i)).comp
    (hR.comp hm)).stronglyMeasurable

/-! ### Constant covariance rates -/

/-- **Constant covariance rates make a Bachelier market.** If the deflated prices have the constant
covariance rate `σ σᵀ` up to `T`, then on an extension `π : Ω₁ → Ω` of the space there are
independent Brownian motions `B k` with `X i t = X i 0 + ∑ k, σ i k * B k t` for all `t ≤ T`. This
is the form of the prices of `ofVolatilityMatrix`, except that `X i 0` may be random here. -/
theorem HasCovarianceRate.exists_brownianFamily_const [Countable ι] {L : Type v} [Fintype L]
    {σ : Matrix ι L ℝ} (h : M.HasCovarianceRate T Q fun _ _ ↦ σ * σᵀ)
    (hQ : M.IsPricingMeasure T Q) :
    ∃ (Ω₁ : Type max u v) (m₁ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁)
      (_ : IsProbabilityMeasure P₁) (𝓕₁ : Filtration ℝ≥0 m₁) (π : Ω₁ → Ω)
      (B : L → ℝ≥0 → Ω₁ → ℝ), MeasurePreserving π P₁ Q ∧ IsBrownianFamily B 𝓕₁ P₁ ∧
        ∀ i, ∀ᵐ z ∂P₁, ∀ t ≤ T,
          M.deflated i t (π z) = M.deflated i 0 (π z) + ∑ k, σ i k * B k t z := by
  obtain ⟨Ω₁, m₁, P₁, hP₁, 𝓕₁, π, hπ, -, -, B, hB, hσ, hBc, hrep⟩ :=
    h.exists_brownianFamily hQ (σ := fun _ _ ↦ σ) (fun i k ↦ stronglyMeasurable_const)
      fun _ _ ↦ rfl
  refine ⟨Ω₁, m₁, P₁, hP₁, 𝓕₁, π, B, hπ, hB, fun i ↦ ?_⟩
  have hone : PathwiseSquareIntegrable 𝓕₁ T fun _ _ ↦ (1 : ℝ) :=
    ⟨stronglyMeasurable_const, fun _ ↦ integrableOn_const
      (by rw [ItoIntegralL2.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top)⟩
  have hint (k : L) : ∀ᵐ z ∂P₁, ∀ t ≤ T, localItoMod (hB.filtered k) (hσ i k) t z
      = σ i k * B k t z := by
    have hmul : PathwiseSquareIntegrable 𝓕₁ T fun _ _ ↦ σ i k * (1 : ℝ) := by
      simpa only [mul_one] using hσ i k
    filter_upwards [localItoMod_const_mul (hB.filtered k) (hBc k) (σ i k) hone hmul,
      CommonIto.localItoMod_one (hB.filtered k) (hBc k) hone, (hB.law k).eval_zero_ae_eq_zero]
      with z h1 h2 h3 t ht
    have h4 := h1 t ht
    rw [h2 t ht, h3, sub_zero] at h4
    simpa only [mul_one] using h4
  filter_upwards [hrep i, ae_all_iff.2 hint] with z h1 h2 t ht
  rw [h1 t ht, Finset.sum_congr rfl fun k _ ↦ h2 k t ht]

/-- **A constant covariance rate is positive semidefinite**, if the horizon is positive. It is
symmetric because the covariation is, and `wᵀ C₀ w` is the rate of the square of the deflated gain
of the position `w`. -/
theorem HasCovarianceRate.posSemidef [Finite ι] [IsProbabilityMeasure Q] {C₀ : Matrix ι ι ℝ}
    (h : M.HasCovarianceRate T Q fun _ _ ↦ C₀) (hT : 0 < T) : C₀.PosSemidef := by
  have := Fintype.ofFinite ι
  have hcov (i j : ι) := h.covariation i j
  simp only [driftPath_const] at hcov
  have hsymm (i j : ι) : 0 ≤ C₀ i j - C₀ j i := by
    refine nonneg_of_isLocalMartingale_sub_mul (P := Q) (𝓕 := M.𝓕) (Z := fun _ _ ↦ 0)
      (fun _ ↦ stronglyMeasurable_const) (fun _ _ ↦ le_rfl) (fun _ ↦ rfl) hT ?_
    convert isLocalMartingale_sub (hcov i j) (hcov j i) using 3
    ring
  refine .of_dotProduct_mulVec_nonneg (Matrix.IsHermitian.ext fun i j ↦ ?_) fun w ↦ ?_
  · rw [star_trivial]
    linarith [hsymm i j, hsymm j i]
  · refine nonneg_of_isLocalMartingale_sub_mul (P := Q) (𝓕 := M.𝓕)
      (Z := fun t ω ↦ (∑ i, w i * (M.deflated i (min t T) ω - M.deflated i 0 ω)) ^ 2)
      (fun t ↦ (Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
        (M.stronglyAdapted_deflated_sub T i t).const_mul (w i)).pow 2)
      (fun _ _ ↦ sq_nonneg _) (fun ω ↦ by simp) hT ?_
    convert isLocalMartingale_linearCombination Finset.univ (fun (p : ι × ι) _ ↦ hcov p.1 p.2)
      (fun p ↦ w p.1 * w p.2) using 3 with t ω
    rw [star_trivial, Fintype.sum_prod_type, sq, Finset.sum_mul_sum, dotProduct, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **A portfolio is normal with the variance `wᵀ C₀ w T`.** If the deflated prices have the
constant covariance rate `C₀` up to `T`, a matrix of any rank, then under the pricing measure the
deflated gain at `T` of a constant position `w` has the law `N(0, wᵀ C₀ w T)`. -/
theorem HasCovarianceRate.hasLaw_gain [Fintype ι] {C₀ : Matrix ι ι ℝ}
    (h : M.HasCovarianceRate T Q fun _ _ ↦ C₀) (hQ : M.IsPricingMeasure T Q) (w : ι → ℝ) :
    HasLaw (fun ω ↦ ∑ i, w i * (M.deflated i T ω - M.deflated i 0 ω))
      (gaussianReal 0 (w ⬝ᵥ C₀ *ᵥ w * T).toNNReal) Q := by
  have := hQ.isProb
  rcases eq_or_ne T 0 with rfl | hT
  · simp only [sub_self, mul_zero, Finset.sum_const_zero, NNReal.coe_zero, Real.toNNReal_zero,
      gaussianReal_zero_var]
    exact ⟨aemeasurable_const, by rw [Measure.map_const, measure_univ, one_smul]⟩
  have hC₀ := h.posSemidef (pos_iff_ne_zero.2 hT)
  obtain ⟨σ, rfl⟩ : ∃ σ : Matrix ι ι ℝ, σ * σᵀ = C₀ :=
    let ⟨R, _, hR⟩ := exists_measurable_matrixSqrt ι
    ⟨R C₀, hR C₀ hC₀⟩
  obtain ⟨Ω₁, m₁, P₁, hP₁, 𝓕₁, π, B, hπ, hB, hrep⟩ := h.exists_brownianFamily_const hQ
  have hsum : w ⬝ᵥ (σ * σᵀ) *ᵥ w = ∑ k, (∑ i, w i * σ i k) ^ 2 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    exact Finset.sum_congr rfl fun k _ ↦ (sq _).symm
  have hmeas : Measurable fun ω ↦ ∑ i, w i * (M.deflated i T ω - M.deflated i 0 ω) :=
    Finset.measurable_fun_sum _ fun i _ ↦
      (((M.stronglyAdapted_deflated i T).mono (M.𝓕.le T)).measurable.sub
        ((M.stronglyAdapted_deflated i 0).mono (M.𝓕.le 0)).measurable).const_mul (w i)
  refine ⟨hmeas.aemeasurable, ?_⟩
  rw [← hπ.map_eq, Measure.map_map hmeas hπ.measurable, hsum,
    ← (hB.hasLaw_sum (fun k ↦ ∑ i, w i * σ i k) T).map_eq]
  refine Measure.map_congr ?_
  filter_upwards [ae_all_iff.2 hrep] with z hz
  simp only [Function.comp_apply, hz _ T le_rfl, add_sub_cancel_left, Finset.mul_sum,
    Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- **A basket call is priced from the covariance matrix alone.** In a money market at the rate `r`
with known spot prices `x`, let the deflated prices have the constant covariance rate `C₀` up to `T`
under the pricing measure `Q`, and let `v = wᵀ C₀ w T` be positive. The call on the basket `w` has
the Bachelier price `(w ⬝ x - e^{-rT} K) Φ(d) + √v φ(d)` with `d = (w ⬝ x - e^{-rT} K) / √v`. No
Brownian motion, volatility matrix or number of factors is part of the data. `C₀` may be singular;
that it is positive semidefinite follows (`HasCovarianceRate.posSemidef`). If `v = 0` the payoff is
almost surely constant under `Q`, and the formula does not apply. -/
theorem HasCovarianceRate.price_basketCall [Fintype ι] {C₀ : Matrix ι ι ℝ}
    (h : M.HasCovarianceRate T Q fun _ _ ↦ C₀) (hQ : M.IsPricingMeasure T Q) {r : ℝ}
    (hr : M.IsMoneyMarket r) {x : ι → ℝ} (hx : ∀ i, ∀ᵐ ω ∂Q, M.asset i 0 ω = x i)
    (w : ι → ℝ) (K : ℝ) {v : ℝ}
    (hv : w ⬝ᵥ C₀ *ᵥ w * T = v) (hv0 : 0 < v) :
    M.price Q (TerminalClaim.basketCall w K T)
      = (w ⬝ᵥ x - Real.exp (-r * T) * K) * Phi ((w ⬝ᵥ x - Real.exp (-r * T) * K) / √v)
        + √v * gaussianPDFReal 0 1 ((w ⬝ᵥ x - Real.exp (-r * T) * K) / √v) := by
  have hN (ω : Ω) : M.numeraire 0 ω = 1 := by simp [hr.numeraire_eq]
  have hlaw := gaussianReal_const_add (h.hasLaw_gain hQ w) (w ⬝ᵥ x)
  rw [hv, zero_add] at hlaw
  have hcall := gaussian_call_formula hlaw (Real.toNNReal_pos.2 hv0).ne' (Real.exp (-r * T) * K)
  rw [Real.coe_toNNReal _ hv0.le] at hcall
  rw [← hcall, price_terminalClaim]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.2 hx] with ω hω
  have hD : M.deflator T ω = Real.exp (-r * T) := deflator_of_numeraire_exp hr T ω
  have h0 (i : ι) : M.deflated i 0 ω = x i := by rw [deflated, hN, div_one, hω]
  have hT (i : ι) : M.deflated i T ω = M.deflator T ω * M.asset i T ω := by
    rw [deflated, deflator, hN, one_div, div_eq_inv_mul]
  change M.deflator T ω * max (∑ i, w i * M.asset i T ω - K) 0 = _
  rw [mul_max_of_nonneg _ _ (M.deflator_pos T ω).le, mul_zero, mul_sub, ← hD, Finset.mul_sum]
  congr 2
  simp only [h0, hT, mul_sub, Finset.sum_sub_distrib, dotProduct]
  rw [add_sub_cancel]
  exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _

/-! ### The Bachelier market with a volatility matrix -/

/-- **The multi-asset Bachelier market**: the money market at the rate `r` and assets with the
prices `e^{rt} (x i + ∑ k, σ i k * B k t)`, for processes `B k` adapted to `𝓕`. -/
noncomputable def ofVolatilityMatrix {L : Type*} [Fintype L] (P : Measure Ω)
    (𝓕 : Filtration ℝ≥0 mΩ) (r : ℝ) (x : ι → ℝ) (σ : Matrix ι L ℝ) (B : L → ℝ≥0 → Ω → ℝ)
    (hB : ∀ k, StronglyAdapted 𝓕 (B k)) : Market ι Ω where
  P := P
  𝓕 := 𝓕
  asset i t ω := Real.exp (r * t) * (x i + ∑ k, σ i k * B k t ω)
  numeraire t _ := Real.exp (r * t)
  numeraire_pos _ _ := Real.exp_pos _
  asset_adapted i t := (stronglyMeasurable_const.add
    (Finset.stronglyMeasurable_fun_sum _ fun k _ ↦ (hB k t).const_mul (σ i k))).const_mul _
  numeraire_adapted _ := stronglyMeasurable_const

section OfVolatilityMatrix

variable {L : Type*} [Fintype L] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (r : ℝ) (x : ι → ℝ)
  (σ : Matrix ι L ℝ) {B : L → ℝ≥0 → Ω → ℝ}

theorem isMoneyMarket_ofVolatilityMatrix (hB : ∀ k, StronglyAdapted 𝓕 (B k)) :
    (ofVolatilityMatrix P 𝓕 r x σ B hB).IsMoneyMarket r := ⟨fun _ _ ↦ rfl⟩

theorem deflated_ofVolatilityMatrix (hB : ∀ k, StronglyAdapted 𝓕 (B k)) (i : ι) (t : ℝ≥0) (ω : Ω) :
    (ofVolatilityMatrix P 𝓕 r x σ B hB).deflated i t ω = x i + ∑ k, σ i k * B k t ω := by
  exact mul_div_cancel_left₀ _ (Real.exp_pos _).ne'

variable [IsProbabilityMeasure P] (hB : IsBrownianFamily B 𝓕 P)

/-- The reference measure prices the multi-asset Bachelier market, at every horizon. -/
theorem isPricingMeasure_ofVolatilityMatrix (T : ℝ≥0) :
    (ofVolatilityMatrix P 𝓕 r x σ B fun k ↦ (hB.filtered k).stronglyAdapted).IsPricingMeasure
      T P := by
  refine .of_isEquivProbMeasure ⟨inferInstance, .rfl, .rfl⟩ fun i ↦
    martingale_min_of_martingale (S := (ofVolatilityMatrix P 𝓕 r x σ B _).deflated i) ?_ T
  have e : (ofVolatilityMatrix P 𝓕 r x σ B
      fun k ↦ (hB.filtered k).stronglyAdapted).deflated i
        = (fun _ _ ↦ x i) + ∑ k, σ i k • B k := by
    funext t ω
    rw [deflated_ofVolatilityMatrix]
    simp
  rw [e]
  refine (martingale_const 𝓕 P (x i)).add ?_
  refine Finset.sum_induction _ (fun X ↦ Martingale X 𝓕 P) (fun _ _ ↦ Martingale.add)
    (martingale_zero ℝ 𝓕 P) fun k _ ↦ ?_
  have := hB.filtered k
  exact (IsPreBrownianReal.isMartingale (B k) 𝓕 P).smul (σ i k)

/-- **The covariance rate of the multi-asset Bachelier market is `σ σᵀ`**, at every horizon. The
converse is `HasCovarianceRate.exists_brownianFamily_const`. -/
theorem hasCovarianceRate_ofVolatilityMatrix (hBc : ∀ k ω, Continuous fun t ↦ B k t ω)
    (hB0 : ∀ k ω, B k 0 ω = 0) (T : ℝ≥0) :
    (ofVolatilityMatrix P 𝓕 r x σ B fun k ↦ (hB.filtered k).stronglyAdapted).HasCovarianceRate
      T P fun _ _ ↦ σ * σᵀ := by
  classical
  refine ⟨fun i ω ↦ ?_, fun i j ↦ stronglyMeasurable_const, fun i ω ↦ integrableOn_const
    (by rw [ItoIntegralL2.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top), fun i j ↦ ?_⟩
  · simp only [deflated_ofVolatilityMatrix]
    fun_prop
  -- the products of two members, less their covariation, frozen at `T`
  have hpair (p : L × L) : IsLocalMartingale (fun t ω ↦ B p.1 (min t T) ω * B p.2 (min t T) ω
      - if p.1 = p.2 then ((min t T : ℝ≥0) : ℝ) else 0) 𝓕 P := by
    have hm : Martingale (fun t ω ↦ B p.1 t ω * B p.2 t ω - if p.1 = p.2 then (t : ℝ) else 0)
        𝓕 P := by
      by_cases hp : p.1 = p.2
      · have := hB.filtered p.2
        simpa only [hp, ite_true, ← sq] using
          IsFilteredPreBrownian.squareSubTime_isMartingale (X := B p.2) (𝓕 := 𝓕) (P := P)
      · simpa only [hp, ite_false, sub_zero] using hB.martingale_mul hp
    refine Martingale.IsLocalMartingale (martingale_min_of_martingale hm T) fun ω ↦
      Continuous.isCadlag ?_
    split_ifs <;> fun_prop
  have hsum := isLocalMartingale_linearCombination Finset.univ (fun p _ ↦ hpair p)
    fun p : L × L ↦ σ i p.1 * σ j p.2
  refine (congrArg (fun X ↦ IsLocalMartingale X 𝓕 P) (funext fun t ↦ funext fun ω ↦ ?_)).mp hsum
  simp only [deflated_ofVolatilityMatrix, hB0, mul_zero, Finset.sum_const_zero, add_zero,
    add_sub_cancel_left]
  rw [driftPath_const, Matrix.mul_apply, Finset.sum_mul_sum, ← Finset.sum_product', Finset.mul_sum]
  simp only [mul_sub, Finset.sum_sub_distrib, Fintype.sum_prod_type, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.transpose_apply, Finset.univ_product_univ]
  congr 1
  · exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  · exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

end OfVolatilityMatrix

/-- **Every positive semidefinite matrix is the covariance rate of a market**, for every interest
rate and all spot prices, so the hypotheses of `HasCovarianceRate.price_basketCall` can be met for
each of them. No other matrix is one, by `HasCovarianceRate.posSemidef`. -/
theorem exists_hasCovarianceRate {ι : Type v} [Finite ι] {C₀ : Matrix ι ι ℝ} (hC₀ : C₀.PosSemidef)
    (r : ℝ) (x : ι → ℝ) :
    ∃ (Ω : Type v) (_ : MeasurableSpace Ω) (M : Market ι Ω), M.IsMoneyMarket r ∧
      (∀ i ω, M.asset i 0 ω = x i) ∧
      ∀ T, M.IsPricingMeasure T M.P ∧ M.HasCovarianceRate T M.P fun _ _ ↦ C₀ := by
  have := Fintype.ofFinite ι
  obtain ⟨R, -, hR⟩ := exists_measurable_matrixSqrt ι
  obtain ⟨Ω, mΩ, P, hP, 𝓕, B, hB, hBc, hB0⟩ := exists_isBrownianFamily ι
  refine ⟨Ω, mΩ, ofVolatilityMatrix P 𝓕 r x (R C₀) B fun k ↦ (hB.filtered k).stronglyAdapted,
    isMoneyMarket_ofVolatilityMatrix .., fun i ω ↦ ?_, fun T ↦
    ⟨isPricingMeasure_ofVolatilityMatrix r x _ hB T, ?_⟩⟩
  · simp [ofVolatilityMatrix, hB0]
  · have := hasCovarianceRate_ofVolatilityMatrix r x (R C₀) hB hBc hB0 T
    rwa [hR C₀ hC₀] at this

end Market

end MathFinLib
