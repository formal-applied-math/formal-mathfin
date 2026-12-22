/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Risk.GaussianExpectedShortfall
public import MathFinLib.Risk.LawInvariance
public import MathFinLib.Risk.VaRSuperadditivity
public import MathFinLib.Choice.Portfolio.CovariancePSD
public import MathFinLib.Choice.Portfolio.Equicorrelation
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# For Gaussian losses, law-invariant homogeneous risk measures rank portfolios as Markowitz does

Let `ρ` be law invariant, cash additive and positively homogeneous, and let `κ` be its value on a
standard normal loss. For a Gaussian vector `X` of risk-factor changes, singular covariance
included,

  `ρ(⟨w, X⟩) = ∑ wᵢ E Xᵢ + √(wᵀ Σ w) · κ`   (`IsLawInvariant.portfolio_gaussian`).

So when `κ > 0`, minimizing `ρ` over portfolios of equal mean loss is minimizing variance.
Value-at-risk (`κ = Φ⁻¹(α)`) and expected shortfall are the two instances used below; neither
monotonicity nor subadditivity is needed.

Across probability spaces, VaR and ES satisfy the
**location–scale principle**: a loss whose law is that of `m + s Z` (`s ≥ 0`) has

  `VaR_α = m + s · VaR_α(Z)`   and   `ES_α = m + s · ES_α(Z)`

(`valueAtRisk_of_map_eq_affine`, `expectedShortfall_of_map_eq_affine`). So within a location–scale
family the risk measures order losses of equal mean by their scale, as soon as the standardized
risk is positive (`valueAtRisk_le_iff_of_map_eq_affine`,
`expectedShortfall_le_iff_of_map_eq_affine`).

A Gaussian vector of risk-factor changes `X = (X₁, …, X_d)` makes every linear portfolio loss
`⟨w, X⟩ = ∑ wᵢ Xᵢ` a member of the normal location–scale family. The loss is Gaussian
(`HasGaussianLaw.map_fun`), its mean is `∑ wᵢ E Xᵢ`, and its variance is the Markowitz double sum
`wᵀ Σ w` of the covariance kernel (`hasLaw_portfolio_gaussianReal`). The variance identification
is the self-dot identity of `Choice/Portfolio/CovariancePSD.lean`. Hence

  `VaR_α(⟨w, X⟩) = ∑ wᵢ E Xᵢ + √(wᵀ Σ w) · Φ⁻¹(α)`   (`valueAtRisk_portfolio_gaussian`).

Among portfolios with the same expected loss, VaR at levels `1/2 < α < 1` and ES at every level
`0 < α < 1` order portfolios as the portfolio variance does (`valueAtRisk_portfolio_le_iff`,
`expectedShortfall_portfolio_le_iff`). The ES coefficient is the positive standard normal
density at the quantile divided by `1 − α`. Thus the risk and variance minimizers agree on every
set of weights with a common expected loss. The VaR result specializes QRM Exercise 8.6.
The ES extension uses the normal ES formula in the hint to Exercise 8.17.

On the linear space of portfolio losses VaR is also **subadditive** for `1/2 ≤ α < 1`
(`valueAtRisk_portfolio_add_le`, QRM Exercise 8.4). Two portfolio losses of a Gaussian vector
are a jointly Gaussian pair (`hasGaussianLaw_portfolio_pair`), so this is the pair theorem
`valueAtRisk_add_le_of_hasGaussianLaw`, which rests on the subadditivity of the standard deviation
(`sqrt_variance_add_le`). Outside the Gaussian world subadditivity fails (`Risk/`
superadditivity examples).

Applying the VaR argument to elliptical factors in Exercise 8.6 requires a common
standardized law `Z` for the portfolio losses `m + s Z` and a strictly positive quantile
of `Z` at the level in question. This file verifies both inputs for the Gaussian family.

## Main results

* `valueAtRisk_of_map_eq_affine`, `expectedShortfall_of_map_eq_affine`: the location–scale
  principle.
* `valueAtRisk_le_iff_of_map_eq_affine`, `expectedShortfall_le_iff_of_map_eq_affine`: within a
  location–scale family and at equal means, the risk measures order losses by scale.
* `hasGaussianLaw_portfolio_pair`: two portfolio losses of a Gaussian vector are jointly Gaussian.
* `hasLaw_portfolio_gaussianReal`: `⟨w, X⟩ ~ N(∑ wᵢ E Xᵢ, wᵀ Σ w)` for a Gaussian vector `X`.
* `IsLawInvariant.eq_of_hasGaussianLaw`, `IsLawInvariant.portfolio_gaussian`: a law-invariant,
  cash-additive, positively homogeneous functional of a Gaussian loss is its mean plus its
  standard deviation times the functional's value on a standard normal loss.
* `portfolio_le_iff_of_meanStdDev`, `isMinOn_iff_isMinOn_dotProduct_mulVec_of_meanStdDev`: such an
  objective with a positive coefficient ranks equal-mean portfolios by variance.
* `valueAtRisk_portfolio_gaussian`, `expectedShortfall_portfolio_gaussian`: the closed forms.
* `valueAtRisk_portfolio_le_iff`, `expectedShortfall_portfolio_le_iff`: among equal-mean
  portfolios, variance determines the order of VaR above the median and ES throughout `(0, 1)`.
* `isMinOn_valueAtRisk_iff_isMinOn_dotProduct_mulVec`,
  `isMinOn_expectedShortfall_iff_isMinOn_dotProduct_mulVec`: VaR- and ES-optimal portfolios are the
  Markowitz portfolios.
* `valueAtRisk_portfolio_add_le`: VaR is subadditive on Gaussian portfolio losses for `1/2 ≤ α < 1`
  (QRM Ex. 8.4).
* `valueAtRisk_portfolio_equicorrelated`: the VaR of a Gaussian portfolio whose covariance is
  `σ²` times the equicorrelation matrix `C_ρ`, `∑ wᵢ 𝔼[Xᵢ] + σ √(wᵀ C_ρ w) Φ⁻¹(α)`.
* `valueAtRisk_equal_weight_equicorrelated`: the VaR of an equally weighted equicorrelated
  Gaussian portfolio, `m + σ √(ρ + (1 − ρ)/d) Φ⁻¹(α)` (QRM Ex. 6.16).

## References

* [A. J. McNeil, R. Frey and P. Embrechts, *Quantitative Risk Management: Concepts, Techniques and
  Tools*][McNeilFreyEmbrechts], Section 8.3
* [*QRM Exercise Book*][QRMExerciseBook], Ex. 8.4, 8.6 (VaR) and 8.17 (normal ES formula)

## Tags

value-at-risk, expected shortfall, location–scale family, Markowitz, subadditivity,
elliptical distributions, MSC 91G70, MSC 91G10, JEL G32
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set Matrix
open scoped NNReal

/-! ### The location–scale principle -/

section LocationScale

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω}
  {Q : Measure Ω'} {L L' : Ω → ℝ} {Z : Ω' → ℝ} {α m s s' : ℝ}

/-- VaR depends on a loss only through its law, across probability spaces. -/
lemma valueAtRisk_congr_map (h : P.map L = Q.map Z) (α : ℝ) :
    valueAtRisk L P α = valueAtRisk Z Q α := by
  rw [valueAtRisk, valueAtRisk, h]

/-- ES depends on a loss only through its law, across probability spaces. -/
lemma expectedShortfall_congr_map (h : P.map L = Q.map Z) (α : ℝ) :
    expectedShortfall L P α = expectedShortfall Z Q α := by
  simp only [expectedShortfall, valueAtRisk_congr_map h]

variable [IsProbabilityMeasure Q]

/-- **Location–scale principle for VaR**: a loss with the law of `m + s Z` (`s ≥ 0`) has
`VaR_α = m + s VaR_α(Z)`. -/
theorem valueAtRisk_of_map_eq_affine (hZ : AEMeasurable Z Q) (hs : 0 ≤ s)
    (h : P.map L = Q.map fun ω ↦ m + s * Z ω) (hα : α ∈ Ioo 0 1) :
    valueAtRisk L P α = m + s * valueAtRisk Z Q α := by
  rw [valueAtRisk_congr_map h, valueAtRisk_comp (h := fun z ↦ m + s * z) hZ
    (monotone_const.add (monotone_id.const_mul hs))
    (by fun_prop : Continuous fun z : ℝ ↦ m + s * z).lowerSemicontinuous hα]

/-- **Location–scale principle for ES**: a loss with the law of `m + s Z` (`s ≥ 0`, `Z`
integrable) has `ES_α = m + s ES_α(Z)`. Translation invariance and positive homogeneity of ES,
transported along the law. -/
theorem expectedShortfall_of_map_eq_affine (hZ : Integrable Z Q) (hs : 0 ≤ s)
    (h : P.map L = Q.map fun ω ↦ m + s * Z ω) (hα : α ∈ Ioo 0 1) :
    expectedShortfall L P α = m + s * expectedShortfall Z Q α :=
  calc expectedShortfall L P α = expectedShortfall (fun ω ↦ s * Z ω + m) Q α := by
        rw [expectedShortfall_congr_map h]; simp_rw [add_comm m]
    _ = expectedShortfall (fun ω ↦ s * Z ω) Q α + m :=
        expectedShortfall_add_const (hZ.const_mul s) hα m
    _ = m + s * expectedShortfall Z Q α := by
        rw [expectedShortfall_const_mul hZ hα hs, add_comm]

/-- **At equal means, VaR orders a location–scale family by scale**: if `L`, `L'` have the laws
of `m + s Z` and `m + s' Z` and `VaR_α(Z) > 0`, then `VaR_α(L) ≤ VaR_α(L') ↔ s ≤ s'`. -/
theorem valueAtRisk_le_iff_of_map_eq_affine (hZ : AEMeasurable Z Q) (hs : 0 ≤ s) (hs' : 0 ≤ s')
    (h : P.map L = Q.map fun ω ↦ m + s * Z ω) (h' : P.map L' = Q.map fun ω ↦ m + s' * Z ω)
    (hα : α ∈ Ioo 0 1) (hpos : 0 < valueAtRisk Z Q α) :
    valueAtRisk L P α ≤ valueAtRisk L' P α ↔ s ≤ s' := by
  rw [valueAtRisk_of_map_eq_affine hZ hs h hα, valueAtRisk_of_map_eq_affine hZ hs' h' hα,
    add_le_add_iff_left, mul_le_mul_iff_left₀ hpos]

/-- **At equal means, ES orders a location–scale family by scale**: if `L`, `L'` have the laws
of `m + s Z` and `m + s' Z` and `ES_α(Z) > 0`, then `ES_α(L) ≤ ES_α(L') ↔ s ≤ s'`. -/
theorem expectedShortfall_le_iff_of_map_eq_affine (hZ : Integrable Z Q) (hs : 0 ≤ s)
    (hs' : 0 ≤ s') (h : P.map L = Q.map fun ω ↦ m + s * Z ω)
    (h' : P.map L' = Q.map fun ω ↦ m + s' * Z ω) (hα : α ∈ Ioo 0 1)
    (hpos : 0 < expectedShortfall Z Q α) :
    expectedShortfall L P α ≤ expectedShortfall L' P α ↔ s ≤ s' := by
  rw [expectedShortfall_of_map_eq_affine hZ hs h hα,
    expectedShortfall_of_map_eq_affine hZ hs' h' hα, add_le_add_iff_left,
    mul_le_mul_iff_left₀ hpos]

end LocationScale

/-! ### Gaussian portfolios -/

section Portfolio

variable {ι : Type*} [Fintype ι] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : ι → Ω → ℝ} {α : ℝ}

/-- **Two portfolio losses of a Gaussian vector are jointly Gaussian**: `(∑ wᵢ Xᵢ, ∑ w'ᵢ Xᵢ)` is
the image of the Gaussian vector `X` under a linear map. -/
theorem hasGaussianLaw_portfolio_pair (hX : HasGaussianLaw (fun ω ↦ (X · ω)) P) (w w' : ι → ℝ) :
    HasGaussianLaw (fun ω ↦ (∑ i, w i * X i ω, ∑ i, w' i * X i ω)) P := by
  simpa using hX.map_fun
    ((∑ i, w i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).prod
      (∑ i, w' i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i))

/-- **A Gaussian portfolio loss**: if the risk-factor vector `X` is Gaussian, the portfolio loss
`∑ wᵢ Xᵢ` has law `N(∑ wᵢ E Xᵢ, wᵀ Σ w)`, with `Σ` the covariance kernel of `X`. -/
theorem hasLaw_portfolio_gaussianReal (hX : HasGaussianLaw (fun ω ↦ (X · ω)) P) (w : ι → ℝ) :
    HasLaw (fun ω ↦ ∑ i, w i * X i ω)
      (gaussianReal (∑ i, w i * P[X i])
        (w ⬝ᵥ (Matrix.of (fun i j ↦ cov[X i, X j; P]) *ᵥ w)).toNNReal) P := by
  have := hX.isProbabilityMeasure
  have hL := (hasGaussianLaw_portfolio_pair hX w w).fst
  refine ⟨hL.aemeasurable, ?_⟩
  rw [hL.map_eq_gaussianReal,
    dotProduct_mulVec_covariance_eq_variance w X fun i ↦ (hX.eval i).memLp_two]
  congr 1
  · rw [integral_finsetSum _ fun i _ ↦ (hX.eval i).integrable.const_mul (w i)]
    simp_rw [integral_const_mul]
  · congr 2
    ext ω
    simp

/-- The Markowitz variance of a Gaussian portfolio is nonnegative. -/
lemma dotProduct_mulVec_gaussian_nonneg (hX : HasGaussianLaw (fun ω ↦ (X · ω)) P) (w : ι → ℝ) :
    0 ≤ w ⬝ᵥ (Matrix.of (fun i j ↦ cov[X i, X j; P]) *ᵥ w) :=
  have := hX.isProbabilityMeasure
  dotProduct_mulVec_covariance_nonneg w X fun i ↦ (hX.eval i).memLp_two

/-- A Gaussian portfolio loss is `mean + (standard deviation) · Z` in law, `Z ~ N(0, 1)`. -/
lemma map_portfolio_eq_affine (hX : HasGaussianLaw (fun ω ↦ (X · ω)) P) (w : ι → ℝ) :
    P.map (fun ω ↦ ∑ i, w i * X i ω) =
      (gaussianReal 0 1).map fun z ↦
        ∑ i, w i * P[X i] + √(w ⬝ᵥ (Matrix.of (fun i j ↦ cov[X i, X j; P]) *ᵥ w)) * z := by
  rw [(hasLaw_portfolio_gaussianReal hX w).map_eq,
    gaussianReal_eq_map_standard (∑ i, w i * P[X i]),
    Real.coe_toNNReal _ (dotProduct_mulVec_gaussian_nonneg hX w)]
  congr 1
  ext z
  ring

/-! ### Every law-invariant, cash-additive, positively homogeneous risk functional -/

/-- **A Gaussian loss under a law-invariant risk functional**: let `ρ` be law invariant, cash
additive and positively homogeneous on the integrable losses, and let `κ` be its value on every
standard normal loss on `(Ω, P)`. Then a Gaussian loss `L` has `ρ(L) = E L + sd(L) κ`. A
degenerate `L` is allowed, and no standard normal loss has to exist on `(Ω, P)`. -/
theorem IsLawInvariant.eq_of_hasGaussianLaw {ρ : (Ω → ℝ) → ℝ} {κ : ℝ} {L : Ω → ℝ}
    (hρ : IsLawInvariant P ρ)
    (hcash : ∀ L, Integrable L P → ∀ c : ℝ, ρ (fun ω ↦ L ω + c) = ρ L + c)
    (hhom : ∀ L, Integrable L P → ∀ c : ℝ, 0 ≤ c → ρ (fun ω ↦ c * L ω) = c * ρ L)
    (hκ : ∀ Z, HasLaw Z (gaussianReal 0 1) P → ρ Z = κ) (hL : HasGaussianLaw L P) :
    ρ L = P[L] + √Var[L; P] * κ := by
  have := hL.isProbabilityMeasure
  rcases (variance_nonneg L P).eq_or_lt with hv | hv
  · rw [← hv, Real.sqrt_zero, zero_mul, add_zero, hρ.eq_of_map_eq_affine hcash hhom
      hL.aemeasurable (integrable_zero Ω ℝ P) le_rfl (m := P[L]) (Measure.map_congr ?_),
      zero_mul, add_zero]
    filter_upwards [ae_eq_integral_of_variance_eq_zero hL.memLp_two hv.symm] with ω hω
    simpa using hω
  set s := √Var[L; P] with hs
  have hs0 : s ≠ 0 := (Real.sqrt_pos.2 hv).ne'
  set Z : Ω → ℝ := fun ω ↦ s⁻¹ * (L ω + -P[L]) with hZdef
  have hlaw : HasLaw Z (gaussianReal 0 1) P := by
    have h := gaussianReal_const_mul (gaussianReal_add_const
      (⟨hL.aemeasurable, hL.map_eq_gaussianReal⟩ : HasLaw L _ P) (-P[L])) s⁻¹
    have hvar : NNReal.mk (s⁻¹ ^ 2) (sq_nonneg _) * Var[L; P].toNNReal = 1 := by
      ext
      rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ hv.le, inv_pow, hs,
        Real.sq_sqrt hv.le, NNReal.coe_one, inv_mul_cancel₀ hv.ne']
    rwa [add_neg_cancel, mul_zero, hvar] at h
  rw [← hκ Z hlaw]
  refine hρ.eq_of_map_eq_affine hcash hhom hL.aemeasurable
    (((hL.integrable.add (integrable_const _)).const_mul _)) (Real.sqrt_nonneg _)
    (congrArg (P.map ·) (funext fun ω ↦ ?_))
  rw [hZdef, mul_inv_cancel_left₀ hs0, neg_add_cancel_right]

/-- **A Gaussian portfolio under a law-invariant risk functional**: for a Gaussian vector `X`,
`ρ(∑ wᵢ Xᵢ) = ∑ wᵢ E Xᵢ + √(wᵀ Σ w) κ`, where `κ` is the value of `ρ` on standard normal
losses. The covariance `Σ` may be singular. Value-at-risk (`valueAtRisk_portfolio_gaussian`) and
expected shortfall (`expectedShortfall_portfolio_gaussian`) are instances. -/
theorem IsLawInvariant.portfolio_gaussian {ρ : (Ω → ℝ) → ℝ} {κ : ℝ} (hρ : IsLawInvariant P ρ)
    (hcash : ∀ L, Integrable L P → ∀ c : ℝ, ρ (fun ω ↦ L ω + c) = ρ L + c)
    (hhom : ∀ L, Integrable L P → ∀ c : ℝ, 0 ≤ c → ρ (fun ω ↦ c * L ω) = c * ρ L)
    (hκ : ∀ Z, HasLaw Z (gaussianReal 0 1) P → ρ Z = κ)
    (hX : HasGaussianLaw (fun ω ↦ (X · ω)) P) (w : ι → ℝ) :
    ρ (fun ω ↦ ∑ i, w i * X i ω) =
      ∑ i, w i * P[X i] + √(w ⬝ᵥ (Matrix.of (fun i j ↦ cov[X i, X j; P]) *ᵥ w)) * κ := by
  have := hX.isProbabilityMeasure
  have hL := hasLaw_portfolio_gaussianReal hX w
  rw [hρ.eq_of_hasGaussianLaw hcash hhom hκ (hasGaussianLaw_portfolio_pair hX w w).fst,
    hL.integral_eq, hL.variance_eq, integral_id_gaussianReal, variance_id_gaussianReal,
    Real.coe_toNNReal _ (dotProduct_mulVec_gaussian_nonneg hX w)]

/-- The VaR of the standard normal law is `Φ⁻¹(α)`. -/
lemma valueAtRisk_id_gaussianReal (α : ℝ) :
    valueAtRisk id (gaussianReal 0 1) α = PhiInv α := by
  rw [valueAtRisk, Measure.map_id, PhiInv]

/-- **VaR of a Gaussian portfolio**: `VaR_α(∑ wᵢ Xᵢ) = ∑ wᵢ E Xᵢ + √(wᵀ Σ w) · Φ⁻¹(α)`. -/
theorem valueAtRisk_portfolio_gaussian (hX : HasGaussianLaw (fun ω ↦ (X · ω)) P) (w : ι → ℝ)
    (hα : α ∈ Ioo 0 1) :
    valueAtRisk (fun ω ↦ ∑ i, w i * X i ω) P α =
      ∑ i, w i * P[X i] + √(w ⬝ᵥ (Matrix.of (fun i j ↦ cov[X i, X j; P]) *ᵥ w)) * PhiInv α :=
  have := hX.isProbabilityMeasure
  (isLawInvariant_valueAtRisk α).portfolio_gaussian
    (fun _ hL m ↦ valueAtRisk_add_const hL.aemeasurable hα m)
    (fun _ hL _ hc ↦ valueAtRisk_const_mul hL.aemeasurable hα hc)
    (fun _ hZ ↦ valueAtRisk_eq_quantile hZ) hX w

/-- **ES of a Gaussian portfolio**: `ES_α(∑ wᵢ Xᵢ) = ∑ wᵢ E Xᵢ + √(wᵀ Σ w) · ES_α(N(0, 1))`. -/
theorem expectedShortfall_portfolio_gaussian (hX : HasGaussianLaw (fun ω ↦ (X · ω)) P)
    (w : ι → ℝ) (hα : α ∈ Ioo 0 1) :
    expectedShortfall (fun ω ↦ ∑ i, w i * X i ω) P α =
      ∑ i, w i * P[X i] + √(w ⬝ᵥ (Matrix.of (fun i j ↦ cov[X i, X j; P]) *ᵥ w)) *
        expectedShortfall id (gaussianReal 0 1) α :=
  have := hX.isProbabilityMeasure
  (isLawInvariant_expectedShortfall α).portfolio_gaussian
    (fun _ hL m ↦ expectedShortfall_add_const hL hα m)
    (fun _ hL _ hc ↦ expectedShortfall_const_mul hL hα hc)
    (fun _ hZ ↦ expectedShortfall_congr_map (hZ.map_eq.trans Measure.map_id.symm) α) hX w

/-! ### Mean–standard-deviation objectives rank equal-mean portfolios by variance -/

/-- Let `F w = ∑ wᵢ E Xᵢ + √(wᵀ Σ w) κ` with `κ > 0`, as for every law-invariant risk functional
positive on standard normal losses (`IsLawInvariant.portfolio_gaussian`). Among portfolios with
the same expected loss, `F` orders portfolios as the variance does. -/
theorem portfolio_le_iff_of_meanStdDev [IsFiniteMeasure P] (hX : ∀ i, MemLp (X i) 2 P)
    {F : (ι → ℝ) → ℝ} {κ : ℝ}
    (hF : ∀ w, F w =
      ∑ i, w i * P[X i] + √(w ⬝ᵥ (Matrix.of (fun i j ↦ cov[X i, X j; P]) *ᵥ w)) * κ)
    (hκ : 0 < κ) {w w' : ι → ℝ} (hmean : ∑ i, w i * P[X i] = ∑ i, w' i * P[X i]) :
    F w ≤ F w' ↔
      w ⬝ᵥ (Matrix.of (fun i j ↦ cov[X i, X j; P]) *ᵥ w) ≤
        w' ⬝ᵥ (Matrix.of (fun i j ↦ cov[X i, X j; P]) *ᵥ w') := by
  rw [hF, hF, hmean, add_le_add_iff_left, mul_le_mul_iff_left₀ hκ,
    Real.sqrt_le_sqrt_iff (dotProduct_mulVec_covariance_nonneg w' X hX)]

/-- On a set of portfolios with a common expected loss, a mean–standard-deviation objective with
`κ > 0` and the Markowitz variance have the same minimizers. -/
theorem isMinOn_iff_isMinOn_dotProduct_mulVec_of_meanStdDev
    [IsFiniteMeasure P] (hX : ∀ i, MemLp (X i) 2 P) {F : (ι → ℝ) → ℝ} {κ : ℝ}
    (hF : ∀ w, F w =
      ∑ i, w i * P[X i] + √(w ⬝ᵥ (Matrix.of (fun i j ↦ cov[X i, X j; P]) *ᵥ w)) * κ)
    (hκ : 0 < κ) {S : Set (ι → ℝ)} {c : ℝ} (hS : ∀ w ∈ S, ∑ i, w i * P[X i] = c)
    {w₀ : ι → ℝ} (hw₀ : w₀ ∈ S) :
    IsMinOn F S w₀ ↔
      IsMinOn (fun w ↦ w ⬝ᵥ (Matrix.of (fun i j ↦ cov[X i, X j; P]) *ᵥ w)) S w₀ := by
  simp only [isMinOn_iff]
  exact forall₂_congr fun w hw ↦
    portfolio_le_iff_of_meanStdDev hX hF hκ ((hS w₀ hw₀).trans (hS w hw).symm)

/-- Above the median the standard normal VaR is positive. -/
lemma zero_lt_valueAtRisk_id_gaussianReal (hα : α ∈ Ioo (1 / 2) 1) :
    0 < valueAtRisk id (gaussianReal 0 1) α := by
  have hα' : α ∈ Ioo 0 1 := ⟨by linarith [hα.1], hα.2⟩
  rw [valueAtRisk_id_gaussianReal, PhiInv_pos_iff hα']
  exact hα.1

/-- **The bridge for VaR** (QRM Exercise 8.6): among Gaussian portfolios with the same expected
loss, VaR at a level `α > 1/2` orders portfolios exactly as the Markowitz variance does. -/
theorem valueAtRisk_portfolio_le_iff (hX : HasGaussianLaw (fun ω ↦ (X · ω)) P)
    (hα : α ∈ Ioo (1 / 2) 1) {w w' : ι → ℝ}
    (hmean : ∑ i, w i * P[X i] = ∑ i, w' i * P[X i]) :
    valueAtRisk (fun ω ↦ ∑ i, w i * X i ω) P α ≤ valueAtRisk (fun ω ↦ ∑ i, w' i * X i ω) P α ↔
      w ⬝ᵥ (Matrix.of (fun i j ↦ cov[X i, X j; P]) *ᵥ w) ≤
        w' ⬝ᵥ (Matrix.of (fun i j ↦ cov[X i, X j; P]) *ᵥ w') :=
  have := hX.isProbabilityMeasure
  portfolio_le_iff_of_meanStdDev (fun i ↦ (hX.eval i).memLp_two)
    (fun w ↦ valueAtRisk_portfolio_gaussian hX w ⟨by linarith [hα.1], hα.2⟩)
    (valueAtRisk_id_gaussianReal α ▸ zero_lt_valueAtRisk_id_gaussianReal hα) hmean

/-- **ES analogue of QRM Exercise 8.6**: among Gaussian portfolios with the same expected
loss, ES at any level in `(0, 1)` orders portfolios exactly as the Markowitz variance does. -/
theorem expectedShortfall_portfolio_le_iff (hX : HasGaussianLaw (fun ω ↦ (X · ω)) P)
    (hα : α ∈ Ioo 0 1) {w w' : ι → ℝ}
    (hmean : ∑ i, w i * P[X i] = ∑ i, w' i * P[X i]) :
    expectedShortfall (fun ω ↦ ∑ i, w i * X i ω) P α ≤
        expectedShortfall (fun ω ↦ ∑ i, w' i * X i ω) P α ↔
      w ⬝ᵥ (Matrix.of (fun i j ↦ cov[X i, X j; P]) *ᵥ w) ≤
        w' ⬝ᵥ (Matrix.of (fun i j ↦ cov[X i, X j; P]) *ᵥ w') :=
  have := hX.isProbabilityMeasure
  portfolio_le_iff_of_meanStdDev (fun i ↦ (hX.eval i).memLp_two)
    (fun w ↦ expectedShortfall_portfolio_gaussian hX w hα)
    (zero_lt_expectedShortfall_id_gaussianReal hα) hmean

/-- **VaR-optimal portfolios are Markowitz portfolios** (QRM Exercise 8.6): on any set of
admissible weights sharing a common expected loss, a portfolio minimizes VaR at a level
`α > 1/2` exactly when it minimizes the Markowitz variance. -/
theorem isMinOn_valueAtRisk_iff_isMinOn_dotProduct_mulVec (hX : HasGaussianLaw (fun ω ↦ (X · ω)) P)
    (hα : α ∈ Ioo (1 / 2) 1) {S : Set (ι → ℝ)} {c : ℝ} (hS : ∀ w ∈ S, ∑ i, w i * P[X i] = c)
    {w₀ : ι → ℝ} (hw₀ : w₀ ∈ S) :
    IsMinOn (fun w ↦ valueAtRisk (fun ω ↦ ∑ i, w i * X i ω) P α) S w₀ ↔
      IsMinOn (fun w ↦ w ⬝ᵥ (Matrix.of (fun i j ↦ cov[X i, X j; P]) *ᵥ w)) S w₀ :=
  have := hX.isProbabilityMeasure
  isMinOn_iff_isMinOn_dotProduct_mulVec_of_meanStdDev (fun i ↦ (hX.eval i).memLp_two)
    (fun w ↦ valueAtRisk_portfolio_gaussian hX w ⟨by linarith [hα.1], hα.2⟩)
    (valueAtRisk_id_gaussianReal α ▸ zero_lt_valueAtRisk_id_gaussianReal hα) hS hw₀

/-- **ES-optimal portfolios are Markowitz portfolios**: on any set of
admissible weights sharing a common expected loss, a portfolio minimizes ES at a level
`0 < α < 1` exactly when it minimizes the Markowitz variance. -/
theorem isMinOn_expectedShortfall_iff_isMinOn_dotProduct_mulVec
    (hX : HasGaussianLaw (fun ω ↦ (X · ω)) P) (hα : α ∈ Ioo 0 1) {S : Set (ι → ℝ)} {c : ℝ}
    (hS : ∀ w ∈ S, ∑ i, w i * P[X i] = c) {w₀ : ι → ℝ} (hw₀ : w₀ ∈ S) :
    IsMinOn (fun w ↦ expectedShortfall (fun ω ↦ ∑ i, w i * X i ω) P α) S w₀ ↔
      IsMinOn (fun w ↦ w ⬝ᵥ (Matrix.of (fun i j ↦ cov[X i, X j; P]) *ᵥ w)) S w₀ :=
  have := hX.isProbabilityMeasure
  isMinOn_iff_isMinOn_dotProduct_mulVec_of_meanStdDev (fun i ↦ (hX.eval i).memLp_two)
    (fun w ↦ expectedShortfall_portfolio_gaussian hX w hα)
    (zero_lt_expectedShortfall_id_gaussianReal hα) hS hw₀

/-- **VaR is subadditive on Gaussian portfolio losses** (QRM Exercise 8.4): on the linear space
`{∑ wᵢ Xᵢ}` of a Gaussian vector, `VaR_α(L + L') ≤ VaR_α(L) + VaR_α(L')` at every level
`α ∈ [1/2, 1)`. -/
theorem valueAtRisk_portfolio_add_le (hX : HasGaussianLaw (fun ω ↦ (X · ω)) P)
    (hα : α ∈ Ico (1 / 2) 1) (w w' : ι → ℝ) :
    valueAtRisk (fun ω ↦ ∑ i, w i * X i ω + ∑ i, w' i * X i ω) P α ≤
      valueAtRisk (fun ω ↦ ∑ i, w i * X i ω) P α +
        valueAtRisk (fun ω ↦ ∑ i, w' i * X i ω) P α :=
  valueAtRisk_add_le_of_hasGaussianLaw (hasGaussianLaw_portfolio_pair hX w w')
    ⟨by linarith [hα.1], hα.2⟩ hα.1

/-- **The VaR of an equicorrelated Gaussian portfolio.** If jointly Gaussian losses `Xᵢ` have a
common standard deviation `σ` and a common correlation `ρ`, the portfolio `∑ wᵢ Xᵢ` has
`VaR_α = ∑ wᵢ 𝔼[Xᵢ] + σ √(wᵀ C_ρ w) Φ⁻¹(α)`, with `C_ρ` the equicorrelation matrix (`1` on the
diagonal, `ρ` off it): the covariance matrix is `σ² C_ρ`. -/
theorem valueAtRisk_portfolio_equicorrelated [DecidableEq ι]
    (hX : HasGaussianLaw (fun ω ↦ (X · ω)) P) {σ ρ : ℝ} (hσ : 0 ≤ σ)
    (hvar : ∀ i, Var[X i; P] = σ ^ 2) (hcov : ∀ i j, i ≠ j → cov[X i, X j; P] = ρ * σ ^ 2)
    (w : ι → ℝ) (hα : α ∈ Ioo 0 1) :
    valueAtRisk (fun ω ↦ ∑ i, w i * X i ω) P α =
      ∑ i, w i * P[X i] + σ * √(w ⬝ᵥ (equicorrelationMatrix ι ρ *ᵥ w)) * PhiInv α := by
  rw [valueAtRisk_portfolio_gaussian hX w hα,
    dotProduct_mulVec_covariance_eq_mul_equicorrelation X (fun i ↦ (hX.eval i).aemeasurable) hvar
      hcov, Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ]

/-- **The diversification floor for VaR** (QRM Exercise 6.16): if `d` jointly Gaussian losses have
a common mean `m`, a common standard deviation `σ` and a common correlation `ρ`, their average
has `VaR_α = m + σ √(ρ + (1 − ρ)/d) Φ⁻¹(α)`. As `d` grows the idiosyncratic term `(1 − ρ)/d`
vanishes, but the common term `ρ` does not. -/
theorem valueAtRisk_equal_weight_equicorrelated [Nonempty ι]
    (hX : HasGaussianLaw (fun ω ↦ (X · ω)) P) {m σ ρ : ℝ} (hσ : 0 ≤ σ)
    (hmean : ∀ i, P[X i] = m) (hvar : ∀ i, Var[X i; P] = σ ^ 2)
    (hcov : ∀ i j, i ≠ j → cov[X i, X j; P] = ρ * σ ^ 2) (hα : α ∈ Ioo 0 1) :
    valueAtRisk (fun ω ↦ ∑ i, (Fintype.card ι : ℝ)⁻¹ * X i ω) P α =
      m + σ * √(ρ + (1 - ρ) / Fintype.card ι) * PhiInv α := by
  classical
  have hd : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [valueAtRisk_portfolio_equicorrelated hX hσ hvar hcov _ hα,
    dotProduct_mulVec_equicorrelation_equal_weights]
  simp only [hmean, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_inv_cancel₀ hd, one_mul]

end Portfolio

end MathFinLib
