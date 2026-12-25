/-
Copyright (c) 2026 Granville Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Granville Gu, Raphael Coelho
-/
module

public import MathFinLib.Models.StochVol.Heston.Definitions
public import MathFinLib.Pricing.DiffusionMarket
public import MathFinLib.Probability.Brownian.Ito.Filtered.CorrelatedNoise
public import MathFinLib.Probability.Brownian.SDE.SquareRootDiffusion
public import Mathlib.Data.Fin.Tuple.Reflection

/-!
# The Heston model as a stochastic differential equation

The log-price `X` and the variance `V` of the Heston model solve

`dX = (r - q - V/2) dt + √V (ρ dB⁰ + √(1 - ρ²) dB¹)`,
`dV = κ (θ - V) dt + ξ √V dB⁰`

for two independent Brownian motions `B⁰` and `B¹` on one filtration. This is an equation of
`WeakSolution.lean` in the plane, with the drift `hestonDrift` and the diffusion matrix
`√v · hestonLoading`, and a Heston state is a solution of it.

The equation is triangular. The variance is the square-root diffusion with the volatility vector
`(ξ, 0)`, so its existence, uniqueness and sign are those of `SquareRootDiffusion.lean`; the
log-price is then one integration. So on a filtration that contains the null sets at time zero there
is a solution from every start that is known at time zero. The equation has pathwise uniqueness, and
by the theorem of Yamada and Watanabe exactly one law of the solution for each law of the start. No
condition on the parameters is needed for this. `κ θ ≥ 0` and `v₀ ≥ 0` make the variance
nonnegative, and `|ρ| ≤ 1` makes `ρ` the correlation of the two driving noises.

## Main definitions

* `hestonDrift`, `hestonLoading`, `hestonDiffusion`, `hestonCovariance`: the coefficients.
* `IsHestonState hB T p x₀ v₀ X V`: the pair `(X, V)` is a Heston state on `[0, T]`.

## Main results

* `sum_hestonDiffusion_mul`: the covariance of the two noises at variance `v` is
  `v · hestonCovariance`.
* `exists_solvesSDE`: on a filtration with the null sets at time zero, a solution of the Heston
  equation on `[0, ∞)` from every start known at time zero.
* `sdePathwiseUnique`, `sdeUniqueInLaw`: pathwise uniqueness, and uniqueness in law.
* `existsUnique_isWeakSolutionLaw`: each law of the start gives exactly one law of the solution.
* `price_eq_of_solvesSDE`: a contract that pays at fixed dates has one price in every market whose
  asset follows the model.
* `exists_isHestonState`, `IsHestonState.ae_forall_eq`: existence and uniqueness for a pair of
  processes from a constant start.
* `IsHestonState.isSquareRootDiffusion`, `IsHestonState.ae_forall_nonneg`: the variance.

## References

* [S. Heston, *A closed-form solution for options with stochastic volatility*][Heston1993]
* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Propositions 5.2.13 and 5.3.20

## Tags

Heston model, stochastic volatility, stochastic differential equation, square-root diffusion,
pathwise uniqueness, uniqueness in law, law invariance, MSC 60H10, MSC 91G20, JEL G13
-/

@[expose] public section

noncomputable section

namespace MathFinLib.Heston

open MeasureTheory ProbabilityTheory Set
open MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonNoise
open MathFinLib.FilteredIto.CommonPredictable (timeMeasureT)
open MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal ENNReal

/-! ### The coefficients -/

/-- The drift of the log-price and of the variance at the state `z = (x, v)`:
`(r - q - v/2, κ (θ - v))`. -/
def hestonDrift (p : Parameters) (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![p.r - p.q - z 1 / 2, p.kappa * (p.theta - z 1)]

/-- The loadings of the log-price and of the variance on the two Brownian motions, at unit
variance. The rows are `(ρ, √(1 - ρ²))` and `(ξ, 0)`. -/
def hestonLoading (p : Parameters) : Fin 2 → Fin 2 → ℝ :=
  ![![p.rho, orthogonalWeight p.rho], ![p.xi, 0]]

/-- The diffusion matrix at the state `z = (x, v)`: the loadings times `√v`. -/
def hestonDiffusion (p : Parameters) (z : Fin 2 → ℝ) (i j : Fin 2) : ℝ :=
  hestonLoading p i j * √(z 1)

/-- The covariance matrix of the noises of the log-price and of the variance, at unit variance. -/
def hestonCovariance (p : Parameters) : Fin 2 → Fin 2 → ℝ :=
  ![![1, p.rho * p.xi], ![p.rho * p.xi, p.xi ^ 2]]

theorem continuous_hestonDrift (p : Parameters) : Continuous (hestonDrift p) :=
  continuous_pi (Fin.forall_fin_two.2
    ⟨(by fun_prop : Continuous fun z : Fin 2 → ℝ ↦ p.r - p.q - z 1 / 2),
      (by fun_prop : Continuous fun z : Fin 2 → ℝ ↦ p.kappa * (p.theta - z 1))⟩)

theorem continuous_hestonDiffusion (p : Parameters) : Continuous (hestonDiffusion p) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦
    (by fun_prop : Continuous fun z : Fin 2 → ℝ ↦ hestonLoading p i j * √(z 1))

/-- **The covariance of the noises**: at a state with variance `v ≥ 0` the diffusion matrix times
its transpose is `v` times the covariance matrix at unit variance. -/
theorem sum_hestonDiffusion_mul {p : Parameters} (hρ : |p.rho| ≤ 1) {z : Fin 2 → ℝ}
    (hz : 0 ≤ z 1) (i k : Fin 2) :
    ∑ j, hestonDiffusion p z i j * hestonDiffusion p z k j = hestonCovariance p i k * z 1 := by
  have h1 : ∀ i k, ∑ j, hestonLoading p i j * hestonLoading p k j = hestonCovariance p i k := by
    simp only [Fin.sum_univ_two]
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · change p.rho * p.rho + orthogonalWeight p.rho * orthogonalWeight p.rho = 1
      rw [← sq, ← sq, sq_add_orthogonalWeight_sq hρ]
    · change p.rho * p.xi + orthogonalWeight p.rho * 0 = p.rho * p.xi
      rw [mul_zero, add_zero]
    · change p.xi * p.rho + 0 * orthogonalWeight p.rho = p.rho * p.xi
      rw [zero_mul, add_zero, mul_comm]
    · change p.xi * p.xi + 0 * 0 = p.xi ^ 2
      rw [mul_zero, add_zero, sq]
  rw [← h1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hestonDiffusion, hestonDiffusion, mul_mul_mul_comm, Real.mul_self_sqrt hz]

/-- The coefficients can be integrated along every continuous path. -/
theorem isPathIntegrableCoeff_heston (p : Parameters) :
    IsPathIntegrableCoeff (fun _ ↦ hestonDrift p) fun _ ↦ hestonDiffusion p :=
  .of_continuous ((continuous_hestonDrift p).comp continuous_snd)
    ((continuous_hestonDiffusion p).comp continuous_snd)

/-! ### Existence and uniqueness -/

section Equation

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {p : Parameters}
  {y y' : Ω → Fin 2 → ℝ} {Z Z' : ℝ≥0 → Ω → Fin 2 → ℝ}

/-- **The variance is the square-root diffusion** with speed `κ`, level `θ` and volatility vector
`(ξ, 0)`: the second coordinate of a solution, from any start. -/
theorem isSquareRootDiffusion_of_isSDESolution {hB : IsBrownianFamily B ℱ μ}
    (h : IsSDESolution hB (fun _ ↦ hestonDrift p) (fun _ ↦ hestonDiffusion p) T y Z) :
    IsSquareRootDiffusion hB p.kappa p.theta ![p.xi, 0] T (fun ω ↦ y ω 1) fun t ω ↦ Z t ω 1 where
  adapted t := (@Measurable.of_eval _ _ _ (ℱ t) _ _ fun _ ↦
    (measurable_pi_apply 1).comp (h.adapted t).measurable).stronglyMeasurable
  continuous ω := continuous_pi fun _ ↦ (continuous_apply 1).comp (h.continuous ω)
  drift _ := h.drift 1
  diffusion _ := h.diffusion 1
  equation := h.equation.mono fun _ h1 t ht _ ↦ h1 t ht 1

/-- **Uniqueness**: two solutions of the Heston equation from one start agree on `[0, T]`, almost
surely. The variances agree as square-root diffusions, and then the log-prices are the same
integrals. -/
theorem ae_forall_eq_of_isSDESolution {hB : IsBrownianFamily B ℱ μ}
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsSDESolution hB (fun _ ↦ hestonDrift p) (fun _ ↦ hestonDiffusion p) T y Z)
    (h' : IsSDESolution hB (fun _ ↦ hestonDrift p) (fun _ ↦ hestonDiffusion p) T y' Z')
    (hy : y =ᵐ[μ] y') : ∀ᵐ ω ∂μ, ∀ t ≤ T, Z t ω = Z' t ω := by
  have hV := (isSquareRootDiffusion_of_isSDESolution h).ae_forall_eq hBc
    (isSquareRootDiffusion_of_isSDESolution h') (hy.mono fun _ h1 ↦ congrFun h1 1)
  have hI (j : Fin 2) : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T,
      hestonDiffusion p (Z s ω) 0 j = hestonDiffusion p (Z' s ω) 0 j := by
    filter_upwards [hV] with ω h1
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact congrArg (fun v ↦ hestonLoading p 0 j * √v) (h1 s hs.2)
  filter_upwards [hy, hV, h.equation, h'.equation, ae_all_iff.2 fun j ↦
    localItoMod_congr (hB.filtered j) (hBc j) (h'.diffusion 0 j) (h.diffusion 0 j) (hI j)]
    with ω h0 h1 h2 h3 h4 t ht
  refine funext (Fin.forall_fin_two.2 ⟨?_, h1 t ht⟩)
  refine (h2 t ht 0).trans (Eq.trans ?_ (h3 t ht 0).symm)
  rw [Finset.sum_congr rfl fun j _ ↦ h4 j t ht, h0]
  refine congrArg (_ + · + _) (setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_)
  exact congrArg (fun v ↦ p.r - p.q - v / 2) (h1 s (hs.2.trans ht))

/-- The solution on `[0, T]` that belongs to a variance process. -/
private theorem exists_isSDESolution_of_variance (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hB : IsBrownianFamily B ℱ μ) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hy : Measurable[ℱ 0] y) {V : ℝ≥0 → Ω → ℝ}
    (hV : IsSquareRootDiffusion hB p.kappa p.theta ![p.xi, 0] T (fun ω ↦ y ω 1) V) :
    ∃ Z, IsSDESolution hB (fun _ ↦ hestonDrift p) (fun _ ↦ hestonDiffusion p) T y Z := by
  have hc := isPathIntegrableCoeff_heston p T
  have had {Y : ℝ≥0 → Ω → ℝ} (hY : StronglyAdapted ℱ Y) :
      StronglyAdapted ℱ fun t ω ↦ ![Y t ω, V t ω] := fun t ↦ by
    have h1 := (hY t).measurable
    have h2 := (hV.adapted t).measurable
    let : MeasurableSpace Ω := ℱ t
    exact (Measurable.of_eval (Fin.forall_fin_two.2 ⟨h1, h2⟩)).stronglyMeasurable
  have hco {Y : ℝ≥0 → Ω → ℝ} (hY : ∀ ω, Continuous fun t ↦ Y t ω) (ω : Ω) :
      Continuous fun t ↦ ![Y t ω, V t ω] :=
    continuous_pi (Fin.forall_fin_two.2 ⟨hY ω, hV.continuous ω⟩)
  obtain ⟨Z, hZ, hZc, hσ, hs⟩ := exists_isPicardStep h0 hB hBc hc hy
    (had (Y := fun _ _ ↦ 0) fun _ ↦ stronglyMeasurable_const) (hco fun _ ↦ continuous_const)
  have hZV : ∀ᵐ ω ∂μ, ∀ t ≤ T, V t ω = Z t ω 1 := by
    filter_upwards [hs, IsSDESolution.equation hV] with ω h1 h2 t ht
    exact (h2 t ht ()).trans (h1 t ht 1).symm
  refine ⟨fun t ω ↦ ![Z t ω 0, V t ω], IsPicardStep.isSDESolution (Y := Z) hc
    (had fun t ↦ ((measurable_pi_apply 0).comp (hZ t).measurable).stronglyMeasurable)
    (hco fun ω ↦ (continuous_apply 0).comp (hZc ω)) ⟨hσ, hs⟩ ?_⟩
  filter_upwards [hZV] with ω h1 t ht
  rw [h1 t ht]
  exact FinVec.etaExpand_eq (Z t ω)

/-- **The Heston equation has a solution on `[0, ∞)`**, for all parameters: on a filtration that
contains the null sets at time zero, from every start that is known at time zero. The start needs no
moment. -/
theorem exists_solvesSDE (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (p : Parameters) (hy : Measurable[ℱ 0] y) :
    ∃ X, SolvesSDE hB (fun _ ↦ hestonDrift p) (fun _ ↦ hestonDiffusion p) X ∧
      ∀ᵐ ω ∂μ, X ω 0 = y ω := by
  obtain ⟨V, hV⟩ := exists_isSquareRootDiffusion h0 hB hBc p.kappa p.theta ![p.xi, 0]
    (y := fun ω ↦ y ω 1) ((measurable_pi_apply 1).comp hy)
  exact exists_solvesSDE_of_forall_nat h0 hBc (isPathIntegrableCoeff_heston p)
    (fun n ↦ exists_isSDESolution_of_variance h0 hB hBc hy (hV n))
    fun _ _ _ h h' ↦ ae_forall_eq_of_isSDESolution hBc h h' .rfl

end Equation

/-- **Pathwise uniqueness for the Heston equation**, for all parameters. -/
theorem sdePathwiseUnique (p : Parameters) :
    SDEPathwiseUnique (fun _ ↦ hestonDrift p) fun _ ↦ hestonDiffusion p := by
  intro Ω _ P _ ℱ B hB hBc X X' hX hX' _ _ h0
  exact ae_eq_of_forall_nat fun n ↦ ae_forall_eq_of_isSDESolution hBc (hX n) (hX' n) h0

/-- **Uniqueness in law for the Heston equation**, for all parameters: the law of the start
determines the law of the path of log-price and variance, on whatever space and for whatever
Brownian motions the equation is solved. -/
theorem sdeUniqueInLaw (p : Parameters) :
    SDEUniqueInLaw (fun _ ↦ hestonDrift p) fun _ ↦ hestonDiffusion p :=
  (sdePathwiseUnique p).sdeUniqueInLawOn (isPathIntegrableCoeff_heston p) .univ

/-- **Each law of the start gives exactly one law of the solution** of the Heston equation, for all
parameters. The start needs no moment. -/
theorem existsUnique_isWeakSolutionLaw (p : Parameters) (μ₀ : Measure (Fin 2 → ℝ))
    [IsProbabilityMeasure μ₀] :
    ∃! Q, IsWeakSolutionLaw (fun _ ↦ hestonDrift p) (fun _ ↦ hestonDiffusion p) Q ∧
      Q.map (fun x ↦ x 0) = μ₀ :=
  (sdeUniqueInLaw p).existsUnique_isWeakSolutionLaw <|
    exists_isWeakSolutionLaw_of_exists_solvesSDE
      (fun _ _ _ _ _ _ hB hBc h0 _ hy ↦ exists_solvesSDE h0 hB hBc p hy) μ₀

/-- **The Heston price does not depend on the space or on the driver.** Let `Z` and `Z'` solve the
Heston equation with the parameters `p` from the state `z₀`, each on its own probability space and
for its own Brownian motions with continuous paths. Take two markets with the bank account `e^{rt}`
whose asset is `e^X` for the log-prices `X` of `Z` and of `Z'`. A contract that pays at fixed dates
has one price in the two markets, for all parameters. That the measures are pricing measures is not
assumed and not proved. -/
theorem price_eq_of_solvesSDE (p : Parameters) {Ω Ω' : Type*} [mΩ : MeasurableSpace Ω]
    [mΩ' : MeasurableSpace Ω'] {Q : Measure Ω} [IsProbabilityMeasure Q] {Q' : Measure Ω'}
    [IsProbabilityMeasure Q'] {ℱ : Filtration ℝ≥0 mΩ} {ℱ' : Filtration ℝ≥0 mΩ'}
    {B : Fin 2 → ℝ≥0 → Ω → ℝ} {B' : Fin 2 → ℝ≥0 → Ω' → ℝ} {hB : IsBrownianFamily B ℱ Q}
    {hB' : IsBrownianFamily B' ℱ' Q'} (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hBc' : ∀ j ω, Continuous fun t ↦ B' j t ω) {Z : Ω → C(ℝ≥0, Fin 2 → ℝ)}
    {Z' : Ω' → C(ℝ≥0, Fin 2 → ℝ)} {z₀ : Fin 2 → ℝ}
    (hZ : SolvesSDE hB (fun _ ↦ hestonDrift p) (fun _ ↦ hestonDiffusion p) Z)
    (hZ0 : ∀ᵐ ω ∂Q, Z ω 0 = z₀)
    (hZ' : SolvesSDE hB' (fun _ ↦ hestonDrift p) (fun _ ↦ hestonDiffusion p) Z')
    (hZ'0 : ∀ᵐ ω ∂Q', Z' ω 0 = z₀) {M : Market Unit Ω} {M' : Market Unit Ω'} {r : ℝ}
    (hN : M.IsMoneyMarket r) (hN' : M'.IsMoneyMarket r)
    (hS : ∀ t, M.asset () t =ᵐ[Q] fun ω ↦ Real.exp (Z ω t 0))
    (hS' : ∀ t, M'.asset () t =ᵐ[Q'] fun ω ↦ Real.exp (Z' ω t 0)) {c : Contracts.Contract Unit}
    (hc : c.FixedDated) : M.price Q c = M'.price Q' c := by
  refine Market.price_eq_of_sdeUniqueInLawOn (sdeUniqueInLaw p) (isPathIntegrableCoeff_heston p)
    .univ hBc hZ (ae_of_all _ fun _ ↦ Set.mem_univ _) hBc' hZ' (ae_of_all _ fun _ ↦ Set.mem_univ _)
    ?_ (S := fun _ t x ↦ Real.exp (x t 0)) (N := fun t _ ↦ Real.exp (r * t)) (fun _ t ↦ ?_)
    (fun _ ↦ measurable_const) (fun _ ↦ hS) (fun t ↦ ae_of_all _ (hN.numeraire_eq t)) (fun _ ↦ hS')
    (fun t ↦ ae_of_all _ (hN'.numeraire_eq t)) hc
  · rw [Measure.map_congr hZ0, Measure.map_congr hZ'0, Measure.map_const, Measure.map_const,
      measure_univ, measure_univ]
  · exact Real.measurable_exp.comp
      ((measurable_pi_apply 0).comp (ContinuousMap.measurable_eval t))

/-! ### The state -/

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {p : Parameters} {x₀ v₀ : ℝ}
  {X V X' V' : ℝ≥0 → Ω → ℝ}

/-- **A Heston state on `[0, T]`**: the log-price `X` and the variance `V` solve the Heston
equation with the parameters `p` from the start `(x₀, v₀)`, for two independent Brownian motions
on one filtration. The sign of the variance is not part of the definition
(`IsHestonState.ae_forall_nonneg`); where `V` is negative its square root is zero. -/
def IsHestonState (hB : IsBrownianFamily B ℱ μ) (T : ℝ≥0) (p : Parameters) (x₀ v₀ : ℝ)
    (X V : ℝ≥0 → Ω → ℝ) : Prop :=
  IsSDESolution hB (fun _ ↦ hestonDrift p) (fun _ ↦ hestonDiffusion p) T (fun _ ↦ ![x₀, v₀])
    fun t ω ↦ ![X t ω, V t ω]

namespace IsHestonState

variable {hB : IsBrownianFamily B ℱ μ}

/-- The value of the log-price at time `t` is known at time `t`. -/
theorem measurable_logSpot (h : IsHestonState hB T p x₀ v₀ X V) (t : ℝ≥0) :
    Measurable[ℱ t] (X t) :=
  (measurable_pi_apply 0).comp (IsSDESolution.adapted h t).measurable

/-- The value of the variance at time `t` is known at time `t`. -/
theorem measurable_variance (h : IsHestonState hB T p x₀ v₀ X V) (t : ℝ≥0) :
    Measurable[ℱ t] (V t) :=
  (measurable_pi_apply 1).comp (IsSDESolution.adapted h t).measurable

/-- **The variance is the square-root diffusion** with speed `κ`, level `θ` and volatility vector
`(ξ, 0)`. -/
theorem isSquareRootDiffusion (h : IsHestonState hB T p x₀ v₀ X V) :
    IsSquareRootDiffusion hB p.kappa p.theta ![p.xi, 0] T (fun _ ↦ v₀) V :=
  isSquareRootDiffusion_of_isSDESolution (y := fun _ ↦ ![x₀, v₀]) (Z := fun t ω ↦ ![X t ω, V t ω]) h

/-- **The variance is nonnegative** if `κ θ ≥ 0` and `v₀ ≥ 0`. The Feller condition is not
needed. -/
theorem ae_forall_nonneg (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsHestonState hB T p x₀ v₀ X V) (hκθ : 0 ≤ p.kappa * p.theta) (hv₀ : 0 ≤ v₀) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, 0 ≤ V t ω :=
  h.isSquareRootDiffusion.ae_forall_nonneg hBc hκθ (ae_of_all _ fun _ ↦ hv₀)

/-- The state starts from `(x₀, v₀)`, almost surely. -/
theorem zero_ae (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (h : IsHestonState hB T p x₀ v₀ X V) :
    ∀ᵐ ω ∂μ, X 0 ω = x₀ ∧ V 0 ω = v₀ :=
  (IsSDESolution.zero_ae hBc h).mono fun _ h1 ↦ ⟨congrFun h1 0, congrFun h1 1⟩

/-- A Heston state on `[0, T]` is one on each shorter interval. -/
theorem mono_horizon (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsHestonState hB T p x₀ v₀ X V) {t : ℝ≥0} (ht : t ≤ T) :
    IsHestonState hB t p x₀ v₀ X V :=
  IsSDESolution.mono_horizon hBc h ht

/-- **Uniqueness**: two Heston states with one start agree on `[0, T]`, almost surely. -/
theorem ae_forall_eq (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsHestonState hB T p x₀ v₀ X V) (h' : IsHestonState hB T p x₀ v₀ X' V') :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = X' t ω ∧ V t ω = V' t ω :=
  (ae_forall_eq_of_isSDESolution hBc h h' .rfl).mono fun _ h1 t ht ↦
    ⟨congrFun (h1 t ht) 0, congrFun (h1 t ht) 1⟩

end IsHestonState

/-- **Heston states exist**, for all parameters and every start: on a filtration that contains the
null sets at time zero there is one pair of processes that is a Heston state on every `[0, T]`. -/
theorem exists_isHestonState (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (p : Parameters) (x₀ v₀ : ℝ) :
    ∃ X V, ∀ T, IsHestonState hB T p x₀ v₀ X V := by
  obtain ⟨W, hW, hW0⟩ :=
    exists_solvesSDE h0 hB hBc p (y := fun _ ↦ ![x₀, v₀]) measurable_const
  refine ⟨fun t ω ↦ W ω t 0, fun t ω ↦ W ω t 1, fun T ↦ ?_⟩
  have h : (fun t ω ↦ ![W ω t 0, W ω t 1]) = fun t ω ↦ W ω t :=
    funext₂ fun t ω ↦ FinVec.etaExpand_eq (W ω t)
  rw [IsHestonState, h]
  exact (forall_isSDESolution_iff hBc).2 ⟨hW, hW0⟩ T

end MathFinLib.Heston
