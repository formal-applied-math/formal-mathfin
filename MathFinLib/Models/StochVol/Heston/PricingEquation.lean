/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.StochVol.Heston.State
public import MathFinLib.Probability.Analysis.CondExpAgree
public import MathFinLib.Probability.Brownian.SDE.FeynmanKac

/-!
# The Heston pricing equation

Let `u(t, x, v)` solve the Heston equation

`∂ₜu + (r - q - v/2) ∂ₓu + κ (θ - v) ∂ᵥu + ½ v ∂ₓₓu + ρ ξ v ∂ₓᵥu + ½ ξ² v ∂ᵥᵥu = r u`

for `v ≥ 0`. Take a Heston state `(X, V)` with `|ρ| ≤ 1`, `κ θ ≥ 0` and `v₀ ≥ 0`. On a filtration
that contains the null sets at time zero the discounted value `e^{-rt} u(t, X_t, V_t)` then agrees
almost surely with a continuous local martingale. If one integrable variable dominates it at all
times, it is the conditional expectation of the discounted payoff; a bounded `u` is dominated by a
constant. Both are the general theorems of `FeynmanKac.lean`, on the state space `v ≥ 0` that the
variance does not leave.

At the boundary `v = 0`, which the variance may reach, the hypotheses are these: the equation holds
there too, and `u` is of class `C^{1,2}` on an open set that contains the points with `v = 0`. The
solution `u` is given. It is not constructed from a payoff, and that the price of a payoff has this
regularity is not proved.

## Main definitions

* `hestonOperator p u_t u_x u_xx t x v`: the left side of the equation at `(t, x, v)`.

## Main results

* `itoDriftND_heston`: the drift that Itô's formula gives along a Heston state is the left side of
  the equation.
* `IsHestonState.exists_isLocalMartingale_discounted`: the discounted value is a local martingale.
* `IsHestonState.condExp_discounted_eq`, `IsHestonState.integral_discounted_eq`: the Feynman–Kac
  formula, given `ℱ_t` and at time zero.

## References

* [S. Heston, *A closed-form solution for options with stochastic volatility*][Heston1993]
* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Theorem 5.7.6

## Tags

Heston model, pricing equation, Feynman–Kac formula, local martingale, stochastic volatility,
MSC 60H30, MSC 91G20, JEL G13
-/

@[expose] public section

noncomputable section

namespace MathFinLib.Heston

open MeasureTheory ProbabilityTheory Set
open MathFinLib.AdaptedDrift (driftPath driftPath_const)
open MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonNoise
open MathFinLib.FilteredIto.CommonIto (itoDriftND)
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal ENNReal

variable {u u_t : ℝ × (Fin 2 → ℝ) → ℝ} {u_x : Fin 2 → ℝ × (Fin 2 → ℝ) → ℝ}
  {u_xx : Fin 2 → Fin 2 → ℝ × (Fin 2 → ℝ) → ℝ} {p : Parameters}

/-- **The Heston operator** at `(t, x, v)`, the left side of the Heston equation, for a function
with the time derivative `u_t`, the gradient `u_x` and the second derivatives `u_xx`. The coordinate
`0` is the log-price and `1` is the variance. -/
def hestonOperator (p : Parameters) (u_t : ℝ × (Fin 2 → ℝ) → ℝ) (u_x : Fin 2 → ℝ × (Fin 2 → ℝ) → ℝ)
    (u_xx : Fin 2 → Fin 2 → ℝ × (Fin 2 → ℝ) → ℝ) (t x v : ℝ) : ℝ :=
  u_t (t, ![x, v]) + (p.r - p.q - v / 2) * u_x 0 (t, ![x, v])
    + p.kappa * (p.theta - v) * u_x 1 (t, ![x, v])
    + 1 / 2 * (v * u_xx 0 0 (t, ![x, v])
      + p.rho * p.xi * v * (u_xx 0 1 (t, ![x, v]) + u_xx 1 0 (t, ![x, v]))
      + p.xi ^ 2 * v * u_xx 1 1 (t, ![x, v]))

/-- **The Heston operator** is the drift of `u(t, X_t, V_t)` in Itô's formula, at a state with
variance `v ≥ 0`. -/
theorem itoDriftND_heston (hρ : |p.rho| ≤ 1) (t x : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    itoDriftND u_t u_x u_xx (t, ![x, v]) (hestonDrift p ![x, v]) (hestonDiffusion p ![x, v])
      = hestonOperator p u_t u_x u_xx t x v := by
  rw [itoDriftND, hestonOperator]
  simp only [sum_hestonDiffusion_mul hρ (z := ![x, v]) hv, Fin.sum_univ_two]
  change u_t _ + (u_x 0 _ * (p.r - p.q - v / 2) + u_x 1 _ * (p.kappa * (p.theta - v)))
    + 1 / 2 * (u_xx 0 0 _ * (1 * v) + u_xx 0 1 _ * (p.rho * p.xi * v)
      + (u_xx 1 0 _ * (p.rho * p.xi * v) + u_xx 1 1 _ * (p.xi ^ 2 * v))) = _
  ring

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {hB : IsBrownianFamily B ℱ μ} {T : ℝ≥0}
  {x₀ v₀ : ℝ} {X V : ℝ≥0 → Ω → ℝ} {U : Set (ℝ × (Fin 2 → ℝ))}

namespace IsHestonState

/-- A property of the states `(x, v)` with `v ≥ 0`, in the coordinates of the plane. -/
private lemma forall_of_forall {P : (Fin 2 → ℝ) → Prop} (h : ∀ x v : ℝ, 0 ≤ v → P ![x, v])
    (z : Fin 2 → ℝ) (hz : 0 ≤ z 1) : P z := by
  have he : ![z 0, z 1] = z := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  exact he ▸ h (z 0) (z 1) hz

/-- **The discounted solution of the Heston equation is a local martingale.** Let `|ρ| ≤ 1`,
`κ θ ≥ 0` and `v₀ ≥ 0`. Let `u` be of class `C^{1,2}` on an open set that contains
`[0, T] × ℝ × [0, ∞)`, and let it solve the Heston equation for `t ≤ T` and `v ≥ 0`. Then, on a
filtration that contains the null sets at time zero, `e^{-rt} u(t, X_t, V_t) - u(0, x₀, v₀)` agrees
on `[0, T]`, almost surely, with a continuous local martingale that starts at zero. Nothing is asked
of the size of `u`. A payoff with a kink at a later time is allowed. -/
theorem exists_isLocalMartingale_discounted (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (h : IsHestonState hB T p x₀ v₀ X V) (hρ : |p.rho| ≤ 1)
    (hκθ : 0 ≤ p.kappa * p.theta) (hv₀ : 0 ≤ v₀) (hU : IsOpen U) (hu : HasC12On u u_t u_x u_xx U)
    (hTU : ∀ t : ℝ≥0, t ≤ T → ∀ x v : ℝ, 0 ≤ v → ((t : ℝ), ![x, v]) ∈ U)
    (hpde : ∀ t : ℝ≥0, t ≤ T → ∀ x v : ℝ, 0 ≤ v →
      hestonOperator p u_t u_x u_xx t x v = p.r * u ((t : ℝ), ![x, v])) :
    ∃ M : ℝ≥0 → Ω → ℝ, IsLocalMartingale M ℱ μ ∧ StronglyAdapted ℱ M ∧
      (∀ ω, Continuous fun t ↦ M t ω) ∧ (∀ ω, M 0 ω = 0) ∧
      ∀ᵐ ω ∂μ, ∀ t ≤ T, Real.exp (-(p.r * t)) * u ((t : ℝ), ![X t ω, V t ω])
        = u (0, ![x₀, v₀]) + M t ω := by
  have hV := h.ae_forall_nonneg hBc hκθ hv₀
  obtain ⟨M, hM, hMa, hMc, hM0, hMe⟩ := HasItoDifferential.exists_isLocalMartingale_discounted
    (X := fun i t ω ↦ ![X t ω, V t ω] i) (ρ := fun _ _ ↦ p.r) hBc h0
    (IsSDESolution.hasItoDifferential (b := fun _ ↦ hestonDrift p) hBc
      ((continuous_hestonDrift p).measurable.comp measurable_snd) h)
    ⟨_, .const, fun _ ↦ memLp_const _, ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl⟩ hU hu
    (hV.mono fun ω h1 t ht ↦ hTU t ht _ _ (h1 t ht)) (by
      filter_upwards [hV] with ω h1
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact (itoDriftND_heston hρ s (X s ω) (h1 s hs.2)).trans (hpde s hs.2 _ _ (h1 s hs.2)))
  refine ⟨M, hM, hMa, hMc, hM0, ?_⟩
  filter_upwards [hMe, h.zero_ae hBc] with ω h1 h2 t ht
  have h3 := h1 t ht
  rw [driftPath_const, mul_comm (t : ℝ)] at h3
  refine h3.trans ?_
  change u (0, ![X 0 ω, V 0 ω]) + M t ω = _
  rw [h2.1, h2.2]

/-- **The Feynman–Kac formula for the Heston model.** Let `|ρ| ≤ 1`, `κ θ ≥ 0` and `v₀ ≥ 0`. Let `u`
be measurable in the state at each time, continuous on `[0, T] × ℝ × [0, ∞)`, of class `C^{1,2}` on
an open set that contains `[0, T) × ℝ × [0, ∞)`, and let it solve the Heston equation for
`0 < t < T` and `v ≥ 0`. If `|e^{-rt} u(t, X_t, V_t)|` is at most an integrable variable for all
`t ≤ T`, then
`E[e^{-rT} u(T, X_T, V_T) | ℱ_t] = e^{-rt} u(t, X_t, V_t)` for `t ≤ T`. -/
theorem condExp_discounted_eq (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsHestonState hB T p x₀ v₀ X V) (hρ : |p.rho| ≤ 1) (hκθ : 0 ≤ p.kappa * p.theta)
    (hv₀ : 0 ≤ v₀) (hU : IsOpen U) (hu : HasC12On u u_t u_x u_xx U)
    (hTU : ∀ t : ℝ≥0, t < T → ∀ x v : ℝ, 0 ≤ v → ((t : ℝ), ![x, v]) ∈ U)
    (huc : ContinuousOn u (Icc 0 (T : ℝ) ×ˢ {z | 0 ≤ z 1}))
    (hum : ∀ t : ℝ≥0, t ≤ T → Measurable fun z ↦ u ((t : ℝ), z))
    (hpde : ∀ t : ℝ≥0, 0 < t → t < T → ∀ x v : ℝ, 0 ≤ v →
      hestonOperator p u_t u_x u_xx t x v = p.r * u ((t : ℝ), ![x, v]))
    {G : Ω → ℝ} (hG : Integrable G μ)
    (hVG : ∀ᵐ ω ∂μ, ∀ t ≤ T, |Real.exp (-(p.r * t)) * u ((t : ℝ), ![X t ω, V t ω])| ≤ G ω)
    {t : ℝ≥0} (ht : t ≤ T) :
    μ[fun ω ↦ Real.exp (-(p.r * T)) * u ((T : ℝ), ![X T ω, V T ω]) | ℱ t]
      =ᵐ[μ] fun ω ↦ Real.exp (-(p.r * t)) * u ((t : ℝ), ![X t ω, V t ω]) := by
  have h1 := IsSDESolution.condExp_discounted_eq (c := fun _ _ ↦ p.r) (D := {z | 0 ≤ z 1}) hBc h
    ((continuous_hestonDrift p).measurable.comp measurable_snd) measurable_const
    (ae_of_all _ fun _ ↦ integrableOn_const (by
      rw [ItoIntegralL2.timeMeasure_Ioc]
      exact ENNReal.ofReal_ne_top))
    (h.ae_forall_nonneg hBc hκθ hv₀) hU hu
    (fun t ht ↦ forall_of_forall (P := fun z ↦ ((t : ℝ), z) ∈ U) (hTU t ht)) huc hum
    (fun t ht0 ht ↦ forall_of_forall
      (P := fun z ↦ itoDriftND u_t u_x u_xx ((t : ℝ), z) (hestonDrift p z) (hestonDiffusion p z)
        = p.r * u ((t : ℝ), z)) fun x v hv ↦
      (itoDriftND_heston hρ t x hv).trans (hpde t ht0 ht x v hv))
    hG (hVG.mono fun ω h2 s hs ↦ by
      rw [driftPath_const, mul_comm (s : ℝ)]
      exact h2 s hs) ht
  simpa only [driftPath_const, mul_comm] using h1

/-- **The Feynman–Kac formula for the Heston model at time zero**: under the hypotheses of
`condExp_discounted_eq`, `E[e^{-rT} u(T, X_T, V_T)] = u(0, x₀, v₀)`. -/
theorem integral_discounted_eq (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsHestonState hB T p x₀ v₀ X V) (hρ : |p.rho| ≤ 1) (hκθ : 0 ≤ p.kappa * p.theta)
    (hv₀ : 0 ≤ v₀) (hU : IsOpen U) (hu : HasC12On u u_t u_x u_xx U)
    (hTU : ∀ t : ℝ≥0, t < T → ∀ x v : ℝ, 0 ≤ v → ((t : ℝ), ![x, v]) ∈ U)
    (huc : ContinuousOn u (Icc 0 (T : ℝ) ×ˢ {z | 0 ≤ z 1}))
    (hum : ∀ t : ℝ≥0, t ≤ T → Measurable fun z ↦ u ((t : ℝ), z))
    (hpde : ∀ t : ℝ≥0, 0 < t → t < T → ∀ x v : ℝ, 0 ≤ v →
      hestonOperator p u_t u_x u_xx t x v = p.r * u ((t : ℝ), ![x, v]))
    {G : Ω → ℝ} (hG : Integrable G μ)
    (hVG : ∀ᵐ ω ∂μ, ∀ t ≤ T, |Real.exp (-(p.r * t)) * u ((t : ℝ), ![X t ω, V t ω])| ≤ G ω) :
    ∫ ω, Real.exp (-(p.r * T)) * u ((T : ℝ), ![X T ω, V T ω]) ∂μ = u (0, ![x₀, v₀]) := by
  refine integral_eq_of_condExp_ae_eq_const (ℱ.le 0) ?_
  filter_upwards [h.condExp_discounted_eq hBc hρ hκθ hv₀ hU hu hTU huc hum hpde hG hVG zero_le,
    h.zero_ae hBc] with ω h2 h3
  rw [h2, h3.1, h3.2, NNReal.coe_zero, mul_zero, neg_zero, Real.exp_zero, one_mul]

end IsHestonState

end MathFinLib.Heston
