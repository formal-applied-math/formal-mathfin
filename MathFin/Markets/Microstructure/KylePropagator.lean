/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Markets.Execution.PropagatorNoManipulation
public import MathFin.Markets.Microstructure.Kyle

/-!
# Kyle's price impact is a manipulation-free propagator

In the one-period Gaussian Kyle model the equilibrium pricing rule is linear in the order flow,
`p y = m + λ y` with `λ = τ / (2σ) > 0` (`kyleEquilibrium_exists`). Read as a propagator in the
sense of `Markets/Execution/PropagatorNoManipulation.lean`, a linear impact that never decays is
the constant kernel `G ≡ λ`: a trade moves the price by `λ` per unit at every later time. That
kernel admits no price manipulation exactly when `λ ≥ 0` (`noPriceManipulation_const_iff`), so
the equilibrium impact of Kyle's model is one.

## Main results

* `kyleEquilibrium_noPriceManipulation`: the equilibrium of `kyleEquilibrium_exists` has a
  pricing rule `p y = m + λ y` with `λ > 0`, and the constant kernel `G ≡ λ` admits no price
  manipulation.

## References

* [A. S. Kyle, *Continuous auctions and insider trading*][Kyle1985]
* [Gatheral, *No-dynamic-arbitrage and market impact*][Gatheral2010], §2

## Tags

Kyle model, price impact, propagator, permanent impact, price manipulation, market microstructure,
JEL G14, MSC 91G80, MSC 91B26
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- **The Kyle equilibrium's impact, as a permanent propagator, admits no price manipulation.**
In the one-period Gaussian Kyle model there are a strategy `φ` and a pricing rule `p` forming an
equilibrium (`kyleEquilibrium_exists`) such that `p y = m + λ y` with `λ = τ / (2σ) > 0` and the
constant propagator `G ≡ λ` (a permanent linear impact of `λ` per unit traded) has nonnegative
impact cost for every finite schedule at distinct times. The model is the one-period Kyle model;
that the multi-period equilibrium impact is this constant kernel is not part of the statement. -/
theorem kyleEquilibrium_noPriceManipulation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (m : ℝ) {τ σ : ℝ≥0} (hτ : 0 < τ)
    (hσ : 0 < σ)
    {V U : Ω → ℝ} (hV : Measurable V) (hU : Measurable U)
    (hVlaw : μ.map V = gaussianReal m (τ ^ 2)) (hUlaw : μ.map U = gaussianReal 0 (σ ^ 2))
    (hindep : IndepFun V U μ) :
    ∃ φ p : ℝ → ℝ, Measurable φ ∧ Measurable p ∧ (∀ v, φ v = σ / τ * (v - m)) ∧
      (∀ v x : ℝ,
        ∫ ω, (v - p (x + U ω)) * x ∂μ ≤ ∫ ω, (v - p (φ v + U ω)) * φ v ∂μ) ∧
      (fun ω ↦ p (φ (V ω) + U ω)) =ᵐ[μ]
        μ[V | MeasurableSpace.comap (fun ω ↦ φ (V ω) + U ω) inferInstance] ∧
      ∃ lam : ℝ, 0 < lam ∧ (∀ y, p y = m + lam * y) ∧
        Propagator.NoPriceManipulation fun _ ↦ lam := by
  obtain ⟨φ, p, hφm, hpm, hφ, hp, hopt, heff, -⟩ :=
    kyleEquilibrium_exists m hτ hσ hV hU hVlaw hUlaw hindep
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.mpr hτ
  have hσ' : (0 : ℝ) < σ := NNReal.coe_pos.mpr hσ
  have hlam : (0 : ℝ) < τ / (2 * σ) := by positivity
  exact ⟨φ, p, hφm, hpm, hφ, hopt, heff, τ / (2 * σ), hlam, hp,
    (Propagator.noPriceManipulation_const_iff _).2 hlam.le⟩

end MathFin
