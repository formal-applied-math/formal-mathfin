/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.StochVol.Heston.CommonFeynmanKac
public import MathFinLib.Pricing.DiscountedSolution

/-!
# The discounted value of a solution of the Heston equation

For a Heston state `(X, V)` and a `C^{1,2}` function `u(t,x,v)` solving

`∂ₜu + (r − q − v/2) ∂ₓu + κ(θ − v) ∂ᵥu + ½ v ∂ₓₓu + ρ ξ v ∂ₓᵥu + ½ ξ² v ∂ᵥᵥu − r u = 0`

for `v ≥ 0`, the discounted value `e^{−rt} u(t,X_t,V_t) − u(0,x₀,v₀)`, frozen at the horizon, has a
version that is a continuous local martingale.  The filtration contains the `μ`-null sets at time
zero.  `IsHestonState.feynman_kac` is the expectation form for bounded `C²` solutions, on any
filtration.

## Main results

* `IsHestonState.exists_isLocalMartingale_discounted`

## References

* [S. Heston, *A closed-form solution for options with stochastic volatility*][Heston1993]

## Tags

Heston model, stochastic volatility, pricing equation, local martingale, MSC 91G20, MSC 60G44,
JEL G13
-/

@[expose] public section

noncomputable section
namespace MathFinLib.Heston
open MathFinLib.FilteredIto
namespace CommonAffineTransform

open MeasureTheory ProbabilityTheory
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.CommonIto
  MathFinLib.FilteredIto.LocalIto MathFinLib.Heston.CommonHestonIto
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B Z : ℝ≥0 → Ω → ℝ}

/-- **The discounted solution of the Heston equation is a local martingale.** Coordinates `0` and
`1` of the state argument of `u` are the log-price and the variance. -/
theorem IsHestonState.exists_isLocalMartingale_discounted {hP : IsBrownianFamily ![B, Z] ℱ μ}
    {T : ℝ≥0} {p : Parameters} {hρ : |p.rho| ≤ 1} {x₀ v₀ : ℝ} {X V : ℝ≥0 → Ω → ℝ}
    (hS : IsHestonState hP T p hρ x₀ v₀ X V) (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hBc : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω) (hZc : ∀ ω, Continuous fun t : ℝ≥0 ↦ Z t ω)
    {u u_t : ℝ × (Fin 2 → ℝ) → ℝ} {u_x : Fin 2 → ℝ × (Fin 2 → ℝ) → ℝ}
    {u_xx : Fin 2 → Fin 2 → ℝ × (Fin 2 → ℝ) → ℝ}
    (hu_t : ∀ z, HasLineDerivAt ℝ u (u_t z) z (1, 0))
    (hu_x : ∀ i z, HasLineDerivAt ℝ u (u_x i z) z (0, Pi.single i 1))
    (hu_xx : ∀ i k z, HasLineDerivAt ℝ (u_x i) (u_xx i k z) z (0, Pi.single k 1))
    (huc : Continuous u) (hu_tc : Continuous u_t) (hu_xc : ∀ i, Continuous (u_x i))
    (hu_xxc : ∀ i k, Continuous (u_xx i k))
    (hpde : ∀ (t : ℝ≥0) (x v : ℝ), t ≤ T → 0 ≤ v →
      u_t ((t : ℝ), ![x, v]) + (p.r - p.q - v / 2) * u_x 0 ((t : ℝ), ![x, v])
        + p.kappa * (p.theta - v) * u_x 1 ((t : ℝ), ![x, v])
        + 1 / 2 * (v * u_xx 0 0 ((t : ℝ), ![x, v])
          + p.rho * p.xi * v * (u_xx 0 1 ((t : ℝ), ![x, v]) + u_xx 1 0 ((t : ℝ), ![x, v]))
          + p.xi ^ 2 * v * u_xx 1 1 ((t : ℝ), ![x, v]))
        - p.r * u ((t : ℝ), ![x, v]) = 0) :
    ∃ M : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous fun t ↦ M t ω) ∧ StronglyAdapted ℱ M ∧
      IsLocalMartingale M ℱ μ ∧
      ∀ᵐ ω ∂μ, ∀ t, M t ω
        = Real.exp (-p.r * (min t T : ℝ≥0))
            * u (((min t T : ℝ≥0) : ℝ), ![X (min t T) ω, V (min t T) ω])
          - u (0, ![x₀, v₀]) := by
  obtain ⟨Hv, Hx, hHv, hHx, heqV, heqX⟩ := hS.kernels
  have hY := hestonItoProc hP hBc hZc p hρ hS.predX hS.predV hS.contX hS.contV hHv hHx heqV heqX
  -- a version of the variance with every path continuous
  obtain ⟨W, hWa, hWc, hW⟩ := exists_continuous_version (T := T) (μ := μ) h0
    (IsStronglyPredictable.stronglyAdapted hS.predV) hS.contV
  let y : Fin 2 → Ω → ℝ := fun i _ ↦ ![x₀, v₀] i
  let a : Fin 2 → ℝ≥0 → Ω → ℝ :=
    ![fun s ω ↦ (p.r - p.q) - (1 / 2 : ℝ) * W s ω, fun s ω ↦ p.kappa * (p.theta - W s ω)]
  let b : Fin 2 → Fin 2 → ℝ≥0 → Ω → ℝ := fun i ↦ hestonDiff p W i.succ
  have hy : ∀ i, Measurable[ℱ 0] (y i) := fun _ ↦ measurable_const
  have ha : ∀ i, StronglyAdapted ℱ (a i) := Fin.forall_fin_two.mpr
    ⟨fun t ↦ stronglyMeasurable_const.sub (stronglyMeasurable_const.mul (hWa t)),
      fun t ↦ stronglyMeasurable_const.mul (stronglyMeasurable_const.sub (hWa t))⟩
  have haC : ∀ i ω, Continuous fun t ↦ a i t ω := Fin.forall_fin_two.mpr
    ⟨fun ω ↦ continuous_const.sub (continuous_const.mul (hWc ω)),
      fun ω ↦ continuous_const.mul (continuous_const.sub (hWc ω))⟩
  have hsa (c : ℝ) : StronglyAdapted ℱ (fun s ω ↦ c * Real.sqrt (W s ω)) := fun t ↦
    stronglyMeasurable_const.mul (Real.continuous_sqrt.comp_stronglyMeasurable (hWa t))
  have hsc (c : ℝ) (ω : Ω) : Continuous fun s ↦ c * Real.sqrt (W s ω) :=
    continuous_const.mul (hWc ω).sqrt
  have hb : ∀ i j, StronglyAdapted ℱ (b i j) := Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨hsa _, hsa _⟩,
      Fin.forall_fin_two.mpr ⟨hsa _, fun _ ↦ stronglyMeasurable_const⟩⟩
  have hbC : ∀ i j ω, Continuous fun t ↦ b i j t ω := Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨hsc _, hsc _⟩,
      Fin.forall_fin_two.mpr ⟨hsc _, fun _ ↦ continuous_const⟩⟩
  have hBc' : ∀ j ω, Continuous fun t : ℝ≥0 ↦ ![B, Z] j t ω :=
    Fin.forall_fin_two.mpr ⟨hBc, hZc⟩
  have hbW : ∀ i j, StronglyAdapted ℱ (hestonDiff p W i j) := Fin.forall_fin_succ.mpr
    ⟨Fin.forall_fin_two.mpr ⟨fun _ ↦ stronglyMeasurable_const, fun _ ↦ stronglyMeasurable_const⟩,
      hb⟩
  have hbWC : ∀ i j ω, Continuous fun t ↦ hestonDiff p W i j t ω := Fin.forall_fin_succ.mpr
    ⟨Fin.forall_fin_two.mpr ⟨fun _ ↦ continuous_const, fun _ ↦ continuous_const⟩, hbC⟩
  -- the state is the `localState` of these coefficients
  have hstate : ∀ᵐ ω ∂μ, ∀ t ≤ T, (fun i ↦ localState hP y a
      (fun i j ↦ PathwiseSquareIntegrable.ofContinuous (T := T) (hb i j) (hbC i j)) i t ω)
        = ![X t ω, V t ω] := by
    have hsub : ∀ᵐ ω ∂μ, ∀ i : Fin 3, ∀ t ≤ T, hestonY X V i t ω
        = localState hP (fun i _ ↦ hestonY0 x₀ v₀ i) ![fun _ _ ↦ 1, a 0, a 1]
          (b := hestonDiff p W)
          (fun i j ↦ PathwiseSquareIntegrable.ofContinuous (T := T) (hbW i j) (hbWC i j))
          i t ω := by
      refine ae_eq_localState_of_itoProcFrom hBc' hY.toFrom hbW hbWC ?_ ?_
      · filter_upwards [hW] with ω h i s hs
        fin_cases i <;> simp [hestonDrift, a, h s hs]
      · filter_upwards [hW] with ω h i j s hs
        fin_cases i <;> fin_cases j <;> simp [hestonDiff, h s hs]
    filter_upwards [hsub] with ω h t ht
    funext i
    fin_cases i
    · exact (h 1 t ht).symm
    · exact (h 2 t ht).symm
  obtain ⟨M, hMc, hMa, hM, hMeq⟩ := exists_isLocalMartingale_discounted_of_pde (T := T) h0 hP
    hBc' hy ha haC hb hbC hu_t hu_x hu_xx huc hu_tc hu_xc hu_xxc p.r (by
      filter_upwards [hstate, hW, hS.nonneg] with ω hs hw hn s hsm
      have hsT := hsm.2
      have hv : W s ω = V s ω := hw s hsT
      have hsq : Real.sqrt (V s ω) ^ 2 = V s ω := Real.sq_sqrt (hn s hsT)
      have hos := sq_add_orthogonalWeight_sq hρ
      rw [hs s hsT]
      have h := hpde s (X s ω) (V s ω) hsT (hn s hsT)
      simp only [Fin.sum_univ_two, a, b, hestonDiff, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hv]
      linear_combination h
        + (1 / 2 * u_xx 0 0 ((s : ℝ), ![X s ω, V s ω]) * Real.sqrt (V s ω) ^ 2) * hos
        + (1 / 2 * u_xx 0 0 ((s : ℝ), ![X s ω, V s ω])
          + 1 / 2 * p.rho * p.xi * (u_xx 0 1 ((s : ℝ), ![X s ω, V s ω])
            + u_xx 1 0 ((s : ℝ), ![X s ω, V s ω]))
          + 1 / 2 * p.xi ^ 2 * u_xx 1 1 ((s : ℝ), ![X s ω, V s ω])) * hsq)
  refine ⟨M, hMc, hMa, hM, ?_⟩
  filter_upwards [hMeq, hstate] with ω h hs t
  have hy0 : (fun i ↦ y i ω) = ![x₀, v₀] := rfl
  rw [h t, hs _ (min_le_right _ _), hy0]

end CommonAffineTransform
end MathFinLib.Heston
