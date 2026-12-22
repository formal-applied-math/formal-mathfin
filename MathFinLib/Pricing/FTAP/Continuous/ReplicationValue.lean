/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.BoundedHedge
public import MathFinLib.Pricing.FTAP.Continuous.LocalizedGains
public import MathFinLib.Pricing.FTAP.Continuous.AdmissibleValue
import MathFinLib.Probability.Martingales.DominatedLimit

/-!
# A common value process for all pricing laws

A uniformly bounded sequence of hedges determines one adapted process, before
choosing a probability for valuation. Its paths are continuous almost surely.
If the elementary gains have mean zero, the process is a martingale. Hence its
value at any intermediate date is the conditional value of its terminal payoff
under every equivalent local martingale probability.

## Main results

* `BoundedReplication.exists_martingale` gives one adapted gain process for all
  absolutely continuous probabilities pricing elementary gains at zero.
* `BoundedReplication.integrable_and_integral_eq_zero` identifies the mean of the terminal gain.
* `BoundedReplication.exists_condExp_version` identifies the gain at every date as
  a version of the terminal gain's conditional expectation.

## References

* [J. M. Harrison and S. R. Pliska, *Martingales and stochastic integrals in the theory of
  continuous trading*][HarrisonPliska1981]
* [J. Jacod and M. Yor, *Étude des solutions extrémales et représentation intégrale des
  solutions pour certains problèmes de martingales*][JacodYor1977]

## Tags

hedging, conditional expectation, martingale representation, JEL G13, MSC 60G44
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace ProbabilityTheory

variable {Ω I J : Type*} {m : MeasurableSpace Ω} [ConditionallyCompleteLinearOrderBot I]
    [OrderTop I] [TopologicalSpace I] {𝓕 : Filtration I m}
    {P Q : Measure Ω} {G : Submodule ℝ (I → Ω → ℝ)}

/-- An exact bounded hedge produces one price process, continuous almost surely
under the reference probability and a martingale under all absolutely continuous
probabilities pricing the terminal space at zero. -/
theorem BoundedReplication.exists_martingale
    {g : Ω → ℝ} (h : BoundedReplication 𝓕 P G g) (hg : IsStableProcessSpace 𝓕 G) :
    ∃ X : I → Ω → ℝ, IsAdmissibleGain 𝓕 P G X ∧ X ⊤ =ᵐ[P] g ∧
      ∀ Q : Measure Ω, IsProbabilityMeasure Q → Q ≪ P →
        (∀ x ∈ terminalSpace P G, ∫ ω, x ω ∂Q = 0) → Martingale X 𝓕 Q := by
  obtain ⟨Z, C, hz, hb, hu, ht, hl⟩ := h
  obtain ⟨X, ha, h₀, hX⟩ := hg.exists_adapted_limit hz
  have hlim : ∀ᵐ ω ∂P,
      TendstoUniformly (fun n t ↦ Z n t ω) (fun t ↦ X t ω) atTop ∧ X ⊤ ω = g ω := by
    filter_upwards [hl] with ω ⟨y, hy, he⟩
    have hx := hX ω y hy
    exact ⟨hx.symm ▸ hy, (congrFun hx ⊤).trans he⟩
  refine ⟨X, ⟨ha, h₀, Z, -C, hz, ?_, hu, ht, hlim.mono fun _ hω ↦ hω.1⟩,
    hlim.mono fun _ hω ↦ hω.2, ?_⟩
  · exact fun n ↦ ae_of_all _ fun ω t ↦ (abs_le.mp (hb n t ω)).1
  intro Q _ hqp hQ
  exact Martingale.of_dominated_limits ha
    (fun n ↦ hg.martingale_of_integral_eq_zero hqp hQ (hz n))
    (fun t ↦ ⟨fun _ ↦ C, integrable_const _, fun n ↦ ae_of_all _ (hb n t)⟩)
    (fun t ↦ hqp.ae_le (hlim.mono fun _ hω ↦ hω.1.tendsto_at t))

/-- Every law annihilating the elementary gains also gives mean zero to any
exact hedge obtained with a common absolute wealth bound. -/
theorem BoundedReplication.integrable_and_integral_eq_zero [IsProbabilityMeasure Q]
    {g : Ω → ℝ} (h : BoundedReplication 𝓕 P G g) (hg : IsStableProcessSpace 𝓕 G)
    (hqp : Q ≪ P) (hQ : ∀ x ∈ terminalSpace P G, ∫ ω, x ω ∂Q = 0) :
    Integrable g Q ∧ ∫ ω, g ω ∂Q = 0 := by
  obtain ⟨X, hx, he, hm⟩ := h.exists_martingale hg
  have hX := hm Q inferInstance hqp hQ
  refine ⟨(hX.integrable ⊤).congr (hqp.ae_eq he), ?_⟩
  rw [← integral_congr_ae (hqp.ae_eq he)]
  simpa only [setIntegral_univ, hx.start, Pi.zero_apply, integral_zero] using
    (hX.setIntegral_eq (show (⊥ : I) ≤ ⊤ from bot_le)
      MeasurableSet.univ).symm

variable [OrderTopology I] [SecondCountableTopology I] [DenselyOrdered I]
    {S : J → I → Ω → ℝ}

/-- One adapted process represents the conditional expectation `Q`-almost surely
for each fixed date and each probability `Q ≪ P` making the prices local martingales. -/
theorem BoundedReplication.exists_condExp_version
    (ha : ∀ j, StronglyAdapted 𝓕 (S j))
    (hc : ∀ j ω, Continuous (fun t ↦ S j t ω)) {g : Ω → ℝ}
    (h : BoundedReplication 𝓕 P (localizedGains 𝓕 S) g) :
    ∃ X : I → Ω → ℝ, StronglyAdapted 𝓕 X ∧ X ⊥ = 0 ∧ X ⊤ =ᵐ[P] g ∧
      (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧
      ∀ Q : Measure Ω, IsProbabilityMeasure Q → Q ≪ P →
        (∀ j, IsLocalMartingale (S j) 𝓕 Q) →
        ∀ t, Q[g | 𝓕 t] =ᵐ[Q] X t := by
  have hg := isStableProcessSpace_localizedGains ha hc
  obtain ⟨X, hx, h₁, hm⟩ := h.exists_martingale hg
  refine ⟨X, hx.adapted, hx.start, h₁, hx.continuous hg, fun Q hi hqp hs t ↦ ?_⟩
  exact (condExp_congr_ae (hqp.ae_eq h₁).symm).trans
    ((hm Q hi hqp ((integral_zero_localizedGains_iff hqp ha hc).mpr hs)).2 t ⊤ le_top)

end ProbabilityTheory
