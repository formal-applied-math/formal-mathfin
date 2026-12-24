/-
Copyright (c) 2026 Granville Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Granville Gu, Raphael Coelho
-/
module

public import MathFinLib.Models.StochVol.Heston.Definitions
public import MathFinLib.Probability.Brownian.Ito.Filtered.CorrelatedNoise
public import MathFinLib.Probability.Brownian.SDE.LipschitzSolution
public import MathFinLib.Probability.Brownian.SDE.SquareRootDiffusion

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
log-price is then one integration. No condition on the parameters is needed for existence and
uniqueness. `κ θ ≥ 0` and `v₀ ≥ 0` make the variance nonnegative, and `|ρ| ≤ 1` makes `ρ` the
correlation of the two driving noises.

## Main definitions

* `hestonDrift`, `hestonLoading`, `hestonDiffusion`, `hestonCovariance`: the coefficients.
* `IsHestonState hB T p x₀ v₀ X V`: the pair `(X, V)` is a Heston state on `[0, T]`.

## Main results

* `sum_hestonDiffusion_mul`: the covariance of the two noises at variance `v` is
  `v · hestonCovariance`.
* `exists_isHestonState`: one pair of processes that is a Heston state on every `[0, T]`.
* `IsHestonState.ae_forall_eq`: two Heston states with one start agree.
* `IsHestonState.isSquareRootDiffusion`, `IsHestonState.ae_forall_nonneg`: the variance.

## References

* [S. Heston, *A closed-form solution for options with stochastic volatility*][Heston1993]

## Tags

Heston model, stochastic volatility, stochastic differential equation, square-root diffusion,
MSC 60H10, MSC 91G20, JEL G13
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
  .of_continuous (continuous_hestonDrift p) (continuous_hestonDiffusion p)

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

private lemma cons_eta (z : Fin 2 → ℝ) : ![z 0, z 1] = z :=
  funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

namespace IsHestonState

variable {hB : IsBrownianFamily B ℱ μ}

/-- The value of the log-price at time `t` is known at time `t`. -/
theorem measurable_logPrice (h : IsHestonState hB T p x₀ v₀ X V) (t : ℝ≥0) :
    Measurable[ℱ t] (X t) :=
  (measurable_pi_apply 0).comp (IsSDESolution.adapted h t).measurable

/-- The value of the variance at time `t` is known at time `t`. -/
theorem measurable_variance (h : IsHestonState hB T p x₀ v₀ X V) (t : ℝ≥0) :
    Measurable[ℱ t] (V t) :=
  (measurable_pi_apply 1).comp (IsSDESolution.adapted h t).measurable

/-- **The variance is the square-root diffusion** with speed `κ`, level `θ` and volatility vector
`(ξ, 0)`. -/
theorem isSquareRootDiffusion (h : IsHestonState hB T p x₀ v₀ X V) :
    IsSquareRootDiffusion hB p.kappa p.theta ![p.xi, 0] T (fun _ ↦ v₀) V where
  adapted t := by
    have h1 := h.measurable_variance t
    let : MeasurableSpace Ω := ℱ t
    exact (Measurable.of_eval fun _ ↦ h1).stronglyMeasurable
  continuous ω := continuous_pi fun _ ↦ (continuous_apply 1).comp (IsSDESolution.continuous h ω)
  drift _ := IsSDESolution.drift h 1
  diffusion _ := IsSDESolution.diffusion h 1
  equation := (IsSDESolution.equation h).mono fun _ h1 t ht _ ↦ h1 t ht 1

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
    ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = X' t ω ∧ V t ω = V' t ω := by
  have hV := h.isSquareRootDiffusion.ae_forall_eq hBc h'.isSquareRootDiffusion .rfl
  have hI (j : Fin 2) : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T,
      hestonDiffusion p ![X s ω, V s ω] 0 j = hestonDiffusion p ![X' s ω, V' s ω] 0 j := by
    filter_upwards [hV] with ω h1
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact congrArg (fun v ↦ hestonLoading p 0 j * √v) (h1 s hs.2)
  filter_upwards [hV, IsSDESolution.equation h, IsSDESolution.equation h', ae_all_iff.2 fun j ↦
    localItoMod_congr (hB.filtered j) (hBc j) (IsSDESolution.diffusion h' 0 j)
      (IsSDESolution.diffusion h 0 j) (hI j)] with ω h1 h2 h3 h4 t ht
  refine ⟨(h2 t ht 0).trans (Eq.trans ?_ (h3 t ht 0).symm), h1 t ht⟩
  rw [Finset.sum_congr rfl fun j _ ↦ h4 j t ht]
  refine congrArg (_ + · + _) (setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_)
  exact congrArg (fun v ↦ p.r - p.q - v / 2) (h1 s (hs.2.trans ht))

end IsHestonState

/-- The log-price on `[0, T]` that belongs to a variance process. -/
private theorem exists_isHestonState_of_variance (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hB : IsBrownianFamily B ℱ μ) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (x₀ : ℝ)
    (hV : IsSquareRootDiffusion hB p.kappa p.theta ![p.xi, 0] T (fun _ ↦ v₀) V) :
    ∃ X, IsHestonState hB T p x₀ v₀ X V := by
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
  obtain ⟨Z, hZ, hZc, hσ, hs⟩ := exists_isPicardStep h0 hB hBc hc (y := fun _ ↦ ![x₀, v₀])
    measurable_const (had (Y := fun _ _ ↦ 0) fun _ ↦ stronglyMeasurable_const)
    (hco fun _ ↦ continuous_const)
  have hZV : ∀ᵐ ω ∂μ, ∀ t ≤ T, V t ω = Z t ω 1 := by
    filter_upwards [hs, IsSDESolution.equation hV] with ω h1 h2 t ht
    exact (h2 t ht ()).trans (h1 t ht 1).symm
  refine ⟨fun t ω ↦ Z t ω 0, IsPicardStep.isSDESolution (Y := Z) hc
    (had fun t ↦ ((measurable_pi_apply 0).comp (hZ t).measurable).stronglyMeasurable)
    (hco fun ω ↦ (continuous_apply 0).comp (hZc ω)) ⟨hσ, hs⟩ ?_⟩
  filter_upwards [hZV] with ω h1 t ht
  rw [h1 t ht, cons_eta]

/-- **Heston states exist**, for all parameters and every start: on a filtration that contains the
null sets at time zero there is one pair of processes that is a Heston state on every `[0, T]`. -/
theorem exists_isHestonState (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (p : Parameters) (x₀ v₀ : ℝ) :
    ∃ X V, ∀ T, IsHestonState hB T p x₀ v₀ X V := by
  obtain ⟨V, hV⟩ := exists_isSquareRootDiffusion h0 hB hBc p.kappa p.theta ![p.xi, 0]
    (y := fun _ ↦ v₀) measurable_const
  obtain ⟨W, hW, hW0⟩ := exists_solvesSDE_of_forall_nat (hB := hB) (y := fun _ ↦ ![x₀, v₀]) h0 hBc
    (isPathIntegrableCoeff_heston p)
    (fun n ↦ (exists_isHestonState_of_variance h0 hB hBc x₀ (hV n)).elim fun _ h ↦ ⟨_, h⟩)
    fun n Z Z' h h' ↦ by
      have h1 : IsHestonState hB n p x₀ v₀ (fun t ω ↦ Z t ω 0) fun t ω ↦ Z t ω 1 := by
        simpa only [IsHestonState, cons_eta] using h
      have h2 : IsHestonState hB n p x₀ v₀ (fun t ω ↦ Z' t ω 0) fun t ω ↦ Z' t ω 1 := by
        simpa only [IsHestonState, cons_eta] using h'
      filter_upwards [h1.ae_forall_eq hBc h2] with ω h3 t ht
      exact funext (Fin.forall_fin_two.2 (h3 t ht))
  refine ⟨fun t ω ↦ W ω t 0, fun t ω ↦ W ω t 1, fun T ↦ ?_⟩
  simpa only [IsHestonState, cons_eta] using (forall_isSDESolution_iff hBc).2 ⟨hW, hW0⟩ T

end MathFinLib.Heston
