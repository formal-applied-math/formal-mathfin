/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.TerminalGains
public import MathFinLib.Probability.Martingales.LowerBoundedLimit
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# Admissible gains and their value processes

A sequence of elementary gains with a common lower bound has a single adapted
limit whenever it converges uniformly in time almost surely. The convergence
conditions also control trading against bounded predictable positions. A law
pricing the elementary gains at zero makes this limit a supermartingale.

If a claim covered by that gain has mean zero, no excess may remain at maturity
and expectations cannot fall. This gives both exact delivery and a martingale
version of the wealth process without a bound on the upside.

## Main definitions

* `IsAdmissibleGain` records an adapted limit with initial value zero and its
  approximation by trading subject to a common loss bound.

## Main results

* `covered_iff_exists_admissibleGain` characterizes coverage by a dominating terminal gain.
* `IsAdmissibleGain.supermartingale` gives the conditional bound under a separating law.
* `IsAdmissibleGain.eq_and_martingale` gives equality and a martingale at the fair cost.

## References

* [F. Delbaen and W. Schachermayer, *A general version of the fundamental theorem of asset
  pricing*][DelbaenSchachermayer1994]
* [C. Cuchiero and J. Teichmann, *A convergence result for the Emery topology and a variant of
  the proof of the fundamental theorem of asset pricing*][CuchieroTeichmann2015], Sections 2–3

## Tags

admissible trading, supermartingale, superhedging, JEL G13, MSC 60G44
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace ProbabilityTheory

variable {Ω I : Type*} {m : MeasurableSpace Ω} [ConditionallyCompleteLinearOrderBot I]
    [OrderTop I] {𝓕 : Filtration I m} {P Q : Measure Ω} {G : Submodule ℝ (I → Ω → ℝ)}
    {X : I → Ω → ℝ} {f : Ω → ℝ}

/-- A gain obtained by taking limits of trades with a common loss bound. -/
structure IsAdmissibleGain (𝓕 : Filtration I m) (P : Measure Ω)
    (G : Submodule ℝ (I → Ω → ℝ)) (X : I → Ω → ℝ) : Prop where
  /-- A single adapted version of the wealth increments. -/
  adapted : StronglyAdapted 𝓕 X
  /-- Trading gains start at zero. -/
  start : X ⊥ = 0
  /-- A sequence of gains subject to a common lower bound realizes this process. -/
  approximation : ∃ (Z : ℕ → I → Ω → ℝ) (b : ℝ), (∀ n, Z n ∈ G) ∧
    (∀ n, ∀ᵐ ω ∂P, ∀ t, b ≤ Z n t ω) ∧ CauchyUniformInProbability P Z ∧
    CauchyInTransforms 𝓕 P Z ∧
    ∀ᵐ ω ∂P, TendstoUniformly (fun n t ↦ Z n t ω) (fun t ↦ X t ω) atTop

/-- A dominating admissible gain covers a claim. -/
theorem IsAdmissibleGain.covered (h : IsAdmissibleGain 𝓕 P G X)
    (hle : f ≤ᵐ[P] X ⊤) : Covered 𝓕 P G f := by
  obtain ⟨Z, b, hz, hb, hu, ht, he⟩ := h.approximation
  refine ⟨Z, b, hz, hb, hu, ht, ?_⟩
  filter_upwards [hle, he] with ω hω hw ε hε
  exact (hw.tendsto_at ⊤).eventually (le_mem_nhds ((sub_lt_self _ hε).trans_le hω))

variable [TopologicalSpace I]

omit [OrderTop I] in
/-- Taking the limit separately at each date preserves adaptedness, without
any completeness assumption on the filtration. -/
lemma IsStableProcessSpace.exists_adapted_limit (hg : IsStableProcessSpace 𝓕 G)
    {Z : ℕ → I → Ω → ℝ} (hz : ∀ n, Z n ∈ G) :
    ∃ X, StronglyAdapted 𝓕 X ∧ X ⊥ = 0 ∧
      ∀ ω y, TendstoUniformly (fun n t ↦ Z n t ω) y atTop → (fun t ↦ X t ω) = y := by
  let X (t : I) (ω : Ω) := limUnder atTop (fun n ↦ Z n t ω)
  refine ⟨X, ?_, ?_, fun _ _ hy ↦ funext fun t ↦ (hy.tendsto_at t).limUnder_eq⟩
  · intro t
    let : MeasurableSpace Ω := 𝓕 t
    exact StronglyMeasurable.limUnder (f := fun n ↦ Z n t)
      (fun n ↦ hg.adapted _ (hz n) t)
  · ext ω
    exact (show Tendsto (fun n ↦ Z n ⊥ ω) atTop (𝓝 0) by
      simpa only [fun n ↦ hg.start _ (hz n) ω] using
        (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop (α := ℕ)))).limUnder_eq

/-- Coverage is equivalent to the existence of an admissible wealth process
dominating the payoff at maturity. -/
theorem covered_iff_exists_admissibleGain [IsProbabilityMeasure P]
    (hg : IsStableProcessSpace 𝓕 G) :
    Covered 𝓕 P G f ↔ ∃ X, IsAdmissibleGain 𝓕 P G X ∧ f ≤ᵐ[P] X ⊤ := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hx, hle⟩ ↦ hx.covered hle⟩
  obtain ⟨Z, b, hz, hb, hu, ht, he⟩ := h.uniform_limit
  obtain ⟨X, ha, h₀, hx⟩ := hg.exists_adapted_limit hz
  refine ⟨X, ⟨ha, h₀, Z, b, hz, hb, hu, ht, ?_⟩, ?_⟩
  · filter_upwards [he] with ω ⟨y, hy, _⟩
    exact (hx ω y hy).symm ▸ hy
  · filter_upwards [he] with ω ⟨y, hy, hle⟩
    exact hle.trans_eq (congrFun (hx ω y hy) ⊤).symm

namespace IsAdmissibleGain

variable (h : IsAdmissibleGain 𝓕 P G X) (hg : IsStableProcessSpace 𝓕 G)

include h hg

omit [OrderTop I] in
/-- The wealth process has continuous paths almost surely. -/
theorem continuous : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω := by
  obtain ⟨_, _, hz, _, _, _, he⟩ := h.approximation
  exact he.mono fun ω hy ↦
    hy.continuous (Eventually.of_forall fun n ↦ hg.continuous _ (hz n) ω).frequently

variable [IsProbabilityMeasure Q] (hqp : Q ≪ P)
    (hQ : ∀ x ∈ terminalSpace P G, ∫ ω, x ω ∂Q = 0)

include hqp hQ

/-- Every absolutely continuous probability pricing elementary gains at zero
makes an admissible gain a supermartingale. -/
theorem supermartingale : Supermartingale X 𝓕 Q := by
  obtain ⟨Z, b, hz, hb, _, _, he⟩ := h.approximation
  exact supermartingale_of_lower_bounded_limits h.adapted
    (fun n ↦ (hg.martingale_of_integral_eq_zero hqp hQ (hz n)).supermartingale)
    (fun n ↦ (integral_eq_zero_of_ae (.of_forall fun ω ↦ hg.start _ (hz n) ω)).le)
    (fun t ↦ ⟨fun _ ↦ b, integrable_const b, fun n ↦ hqp.ae_le ((hb n).mono fun _ hw ↦ hw t)⟩)
    (fun t ↦ hqp.ae_le (he.mono fun _ hw ↦ hw.tendsto_at t))

/-- Terminal gains have nonpositive mean. -/
theorem integral_nonpos : (∫ ω, X ⊤ ω ∂Q) ≤ 0 :=
  (h.supermartingale hg hqp hQ).integral_nonpos_of_bot (by rw [h.start]) ⊤

/-- No surplus is possible above a zero-mean claim. Equality at maturity also
gives the martingale property at all earlier dates. -/
theorem eq_and_martingale (hle : f ≤ᵐ[P] X ⊤)
    (hi : Integrable f Q) (he : ∫ ω, f ω ∂Q = 0) :
    X ⊤ =ᵐ[Q] f ∧ Martingale X 𝓕 Q := by
  have hs := h.supermartingale hg hqp hQ
  have hl := hqp.ae_le hle
  have heq := le_antisymm (integral_mono_ae hi (hs.integrable ⊤) hl)
    ((h.integral_nonpos hg hqp hQ).trans_eq he.symm)
  refine ⟨((integral_eq_iff_of_ae_le hi (hs.integrable ⊤) hl).mp heq).symm,
    hs.martingale_of_integral_top_eq_bot ?_⟩
  rw [← heq, he, h.start]
  simp

end IsAdmissibleGain

end ProbabilityTheory
