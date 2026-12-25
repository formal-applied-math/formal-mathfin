/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.American.PremiumIntegral
public import MathFinLib.Models.BlackScholes.BlackScholesSDE
public import MathFinLib.Models.BlackScholes.PriceGreeks
public import MathFinLib.Models.BlackScholes.Put
public import MathFinLib.Probability.Brownian.SDE.ScalarFlow

/-!
# The delta of a call and a put along the paths of the Black–Scholes equation

The stock of the Black–Scholes model solves `dS = r S dt + σ S dB`. Its flow in the starting
point has a linearised flow `Y`, and `IsTangentFlow.hasDerivAt_integral_comp` differentiates the
mean of a payoff along the paths. The call and put payoffs have a kink at the strike, which the
stock at `T` does not charge, so the theorem applies to them, and the deltas it gives are `Φ(d₁)`
and `Φ(d₁) - 1`.

## Main results

* `BlackScholes.exists_hasDerivAt_europeanCall_europeanPut_of_tangentFlow`: the derivative in the
  spot of `e^{-rT} E[g(X_T)]` is `e^{-rT} E[g'(X_T) Y_T]` along the flow, for `g` the call or put
  payoff, and it equals `Φ(d₁)` for the call and `Φ(d₁) - 1` for the put.

## References

* [P. Glasserman, *Monte Carlo Methods in Financial Engineering*][Glasserman2003], chapter 7

## Tags

delta, pathwise derivative, stochastic flow, Black–Scholes, Monte Carlo Greeks, MSC 91G60,
MSC 60H10, JEL G13
-/

@[expose] public section

namespace MathFinLib.Contracts.BlackScholes

open MeasureTheory ProbabilityTheory Real Set
open MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonNoise
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.BlackScholes.AmericanPut.Stopping (gbmValue_ne_ae)
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}

/-- **The pathwise deltas of a Black–Scholes call and put.** On a filtration that contains the
null sets at time zero and carries a Brownian motion with continuous paths, the equation
`dS = r S dt + σ S dB` has a flow `X` of solutions, `X s` starting at `s`, with a linearised flow
`Y`. For `T, K, σ > 0` and every spot `s > 0`, the derivative in the spot of `e^{-rT} E[g(X_T)]` is
`e^{-rT} E[g'(X_T) Y_T]`, for `g x = (x - K)⁺` and for `g x = (K - x)⁺`. The number is `Φ(d₁)` for
the call and `Φ(d₁) - 1` for the put. -/
theorem exists_hasDerivAt_europeanCall_europeanPut_of_tangentFlow
    (hB : IsFilteredPreBrownian B ℱ μ) (hBc : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) {T : ℝ≥0} (hT : 0 < T) {K r σ : ℝ} (hK : 0 < K) (hσ : 0 < σ) :
    ∃ X Y, IsSDEFlow (.singleton hB) (fun _ x _ ↦ r * x ()) (fun _ x _ _ ↦ σ * x ()) X ∧
      IsTangentFlow (.singleton hB) (fun _ x _ ↦ r * x ()) (fun _ x _ _ ↦ σ * x ()) X Y ∧
      ∀ s : ℝ, 0 < s →
        (HasDerivAt (fun s ↦ exp (-r * T) * ∫ ω, max (X (fun _ ↦ s) ω T () - K) 0 ∂μ)
          (exp (-r * T) * ∫ ω, deriv (fun z ↦ max (z - K) 0) (X (fun _ ↦ s) ω T ())
            * Y (fun _ ↦ s) ω T 1 () ∂μ) s ∧
        exp (-r * T) * ∫ ω, deriv (fun z ↦ max (z - K) 0) (X (fun _ ↦ s) ω T ())
            * Y (fun _ ↦ s) ω T 1 () ∂μ = Phi (bsd1 s K r σ T)) ∧
        HasDerivAt (fun s ↦ exp (-r * T) * ∫ ω, max (K - X (fun _ ↦ s) ω T ()) 0 ∂μ)
          (exp (-r * T) * ∫ ω, deriv (fun z ↦ max (K - z) 0) (X (fun _ ↦ s) ω T ())
            * Y (fun _ ↦ s) ω T 1 () ∂μ) s ∧
        exp (-r * T) * ∫ ω, deriv (fun z ↦ max (K - z) 0) (X (fun _ ↦ s) ω T ())
            * Y (fun _ ↦ s) ω T 1 () ∂μ = Phi (bsd1 s K r σ T) - 1 := by
  have hc : IsDifferentiableCoeff (fun _ (x : Unit → ℝ) (_ : Unit) ↦ r * x ())
      (fun _ x _ (_ : Unit) ↦ σ * x ()) := by
    refine isDifferentiableCoeff_scalar (b := fun _ y ↦ r * y) (σ := fun _ y _ ↦ σ * y)
      (by unfold Function.uncurry; fun_prop)
      (measurable_pi_lambda _ fun _ ↦ measurable_snd.const_mul σ)
      (fun _ ↦ by fun_prop) (fun _ ↦ differentiable_pi.2 fun _ ↦ by fun_prop)
      (fun _ ↦ ⟨0, fun _ _ ↦ ⟨by simp, ?_⟩⟩) (fun _ ↦ ⟨max |r| |σ|, fun _ _ x ↦ ⟨?_, ?_⟩⟩)
    · exact (pi_norm_le_iff_of_nonneg le_rfl).2 fun _ ↦ by simp
    · have h : HasDerivAt (fun y : ℝ ↦ r * y) r x := by simpa using (hasDerivAt_id x).const_mul r
      change ‖deriv (fun y : ℝ ↦ r * y) x‖ ≤ max |r| |σ|
      rw [h.deriv, Real.norm_eq_abs]
      exact le_max_left _ _
    · have h : HasDerivAt (fun y (_ : Unit) ↦ σ * y) (fun _ ↦ σ) x :=
        hasDerivAt_pi.2 fun _ ↦ by simpa using (hasDerivAt_id x).const_mul σ
      change ‖deriv (fun y (_ : Unit) ↦ σ * y) x‖ ≤ max |r| |σ|
      rw [h.deriv]
      refine (pi_norm_le_iff_of_nonneg ((abs_nonneg r).trans (le_max_left _ _))).2 fun _ ↦ ?_
      rw [Real.norm_eq_abs]
      exact le_max_right _ _
  have hBc' : ∀ _ : Unit, ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω := fun _ ↦ hBc
  obtain ⟨X, hXs, hX0, hXc⟩ := hc.isLipschitzCoeff.exists_continuous_solutions h0
    (.singleton hB) hBc'
  obtain ⟨Y, hY⟩ := hc.exists_isTangentFlow h0 hBc' hXs
  refine ⟨X, Y, ⟨hXs, hX0, hXc⟩, hY, fun s hs ↦ ?_⟩
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hXT (a : ℝ) : ∀ᵐ ω ∂μ, X (fun _ ↦ a) ω T () = pathAssets a r σ B () T ω := by
    have h := SolvesSDE.isScalarSDESolution (b := fun _ y ↦ r * y) (σ := fun _ y _ ↦ σ * y)
      (y := fun _ ↦ a) hBc' (hXs fun _ ↦ a) (ae_of_all _ fun ω ↦ hX0 _ ω) T
    exact (ae_forall_eq_pathAssets hB hBc h).mono fun ω hω ↦ hω T le_rfl
  have hne : ∀ᵐ ω ∂μ, X (fun _ ↦ s) ω T () ≠ K := by
    filter_upwards [hXT s, gbmValue_ne_ae hB.toIsPreBrownianReal hσ.ne' hs.ne' r K hT] with ω h1 h2
    rw [h1]
    exact h2
  have hdiff (y : ℝ) (hy : y ≠ K) : DifferentiableAt ℝ (fun z ↦ max (z - K) 0) y ∧
      DifferentiableAt ℝ (fun z ↦ max (K - z) 0) y := by
    rcases hy.lt_or_gt with h | h
    · exact ⟨(differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq
        ((eventually_lt_nhds h).mono fun z hz ↦ max_eq_right (sub_nonpos.2 hz.le)),
        (differentiableAt_id.const_sub K).congr_of_eventuallyEq
          ((eventually_lt_nhds h).mono fun z hz ↦ max_eq_left (sub_nonneg.2 hz.le))⟩
    · exact ⟨(differentiableAt_id.sub_const K).congr_of_eventuallyEq
        ((eventually_gt_nhds h).mono fun z hz ↦ max_eq_left (sub_nonneg.2 hz.le)),
        (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq
          ((eventually_gt_nhds h).mono fun z hz ↦ max_eq_right (sub_nonpos.2 hz.le))⟩
  have hpath (g : ℝ → ℝ) {L : ℝ≥0} (hg : LipschitzWith L g)
      (hgd : ∀ y, y ≠ K → DifferentiableAt ℝ g y) :=
    (hY.hasDerivAt_integral_comp hXs (fun x ↦ ae_of_all _ (hX0 x)) hc hBc' hg T s
      (hne.mono fun _ h ↦ hgd _ h)).const_mul (exp (-r * T))
  have h1 := hpath (fun z ↦ max (z - K) 0)
    ((LipschitzWith.id.sub (LipschitzWith.const K)).max_const 0) fun y hy ↦ (hdiff y hy).1
  have h3 := hpath (fun z ↦ max (K - z) 0)
    (((LipschitzWith.const K).sub LipschitzWith.id).max_const 0) fun y hy ↦ (hdiff y hy).2
  have hZ : HasLaw (fun ω ↦ B T ω / √T) (gaussianReal 0 1) μ := by
    simpa using scaled_isPreBrownian_eval_law B hB.toIsPreBrownianReal hT'
  have hmean (f : ℝ → ℝ) (a : ℝ) : exp (-r * T) * ∫ ω, f (X (fun _ ↦ a) ω T ()) ∂μ
      = ∫ ω, exp (-r * T) * f (bsTerminal a r σ T (B T ω / √T)) ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae ((hXT a).mono fun ω h ↦ ?_)
    change exp (-r * T) * f (X (fun _ ↦ a) ω T ()) = _
    rw [h, pathAssets_eq_bsTerminal B hT']
  have hcall (a : ℝ) (ha : 0 < a) :
      exp (-r * T) * ∫ ω, max (X (fun _ ↦ a) ω T () - K) 0 ∂μ = bsCallFormula K r σ a T :=
    (hmean (fun z ↦ max (z - K) 0) a).trans
      (integral_bsCall_payoff_eq_bsCallFormula (Q := μ) ⟨⟨ha, hσ, hT', hZ⟩, hK⟩)
  have hput (a : ℝ) (ha : 0 < a) :
      exp (-r * T) * ∫ ω, max (K - X (fun _ ↦ a) ω T ()) 0 ∂μ
        = bsCallFormula K r σ a T - (a - K * exp (-r * T)) := by
    have hpar := bs_put_call_parity (Q := μ) (K := K) (⟨ha, hσ, hT', hZ⟩ :
      LognormalHyp μ a r σ T fun ω ↦ B T ω / √T)
    rw [integral_bsCall_payoff_eq_bsCallFormula (Q := μ) ⟨⟨ha, hσ, hT', hZ⟩, hK⟩] at hpar
    rw [hmean (fun z ↦ max (K - z) 0) a]
    linarith
  have h2 : HasDerivAt (fun s ↦ exp (-r * T) * ∫ ω, max (X (fun _ ↦ s) ω T () - K) 0 ∂μ)
      (Phi (bsd1 s K r σ T)) s :=
    (hasDerivAt_bsCallFormula_S hK hσ hs hT').congr_of_eventuallyEq
      ((eventually_gt_nhds hs).mono fun a ha ↦ hcall a ha)
  have h4 : HasDerivAt (fun s ↦ exp (-r * T) * ∫ ω, max (K - X (fun _ ↦ s) ω T ()) 0 ∂μ)
      (Phi (bsd1 s K r σ T) - 1) s :=
    ((hasDerivAt_bsCallFormula_S hK hσ hs hT').sub
      ((hasDerivAt_id s).sub_const (K * exp (-r * T)))).congr_of_eventuallyEq
      ((eventually_gt_nhds hs).mono fun a ha ↦ hput a ha)
  exact ⟨⟨h1, h1.unique h2⟩, h3, h3.unique h4⟩

end MathFinLib.Contracts.BlackScholes
