/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.TerminalGains
public import MathFinLib.Pricing.FTAP.ClaimExtension

/-!
# No free lunch with vanishing risk for continuous process spaces

Take a linear space of bounded continuous adapted processes starting at zero
and stable under stopping and bounded positions. Form bounded claims dominated
by admissible limits and take the norm closure in `L∞`. Absence of a nonzero
nonnegative claim in this closure is equivalent to an equivalent probability
under which the terminal values of all simple processes have mean zero.

In this case the dominated cone is already weak-star closed. Coverage of a
bounded claim from a given cash amount is equivalent to the corresponding upper
bound on all equivalent valuations.

## Main definitions

* `NoFreeLunchVanishingRisk` tests the norm closure of the covered cone.

## Main results

* `NoFreeLunchVanishingRisk.noSmallLoss` excludes arbitrarily cheap covers of an event.
* `IsStableProcessSpace.exists_equivalent_probability_iff_noFreeLunchVanishingRisk`
  equates the norm test with existence of a separating probability.
* `IsStableProcessSpace.covered_sub_const_iff` prices a cover by all separating probabilities.

## References

* [F. Delbaen and W. Schachermayer, *A general version of the fundamental theorem of asset
  pricing*][DelbaenSchachermayer1994]
* [C. Cuchiero and J. Teichmann, *A convergence result for the Emery topology and a variant of
  the proof of the fundamental theorem of asset pricing*][CuchieroTeichmann2015], Sections 2–3

## Tags

no free lunch with vanishing risk, NFLVR, separating probability, JEL G13, MSC 60G44
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {Ω I : Type*} {m : MeasurableSpace Ω} [ConditionallyCompleteLinearOrderBot I]
    [OrderTop I] {𝓕 : Filtration I m} {G : Submodule ℝ (I → Ω → ℝ)}
    {P : Measure Ω} [IsProbabilityMeasure P]

/-- The norm-closed cone of claims dominated by admissible limits contains
no nonzero positive payoff. The closure uses the essential supremum norm. -/
def NoFreeLunchVanishingRisk (𝓕 : Filtration I m) (P : Measure Ω)
    (G : Submodule ℝ (I → Ω → ℝ)) : Prop :=
  ∀ f : Lp ℝ ∞ P, 0 ≤ f → f ∈ closure (coveredCone 𝓕 P G) → f = 0

lemma null_of_indicator (h : NoFreeLunchVanishingRisk 𝓕 P G)
    {A : Set Ω} (hA : MeasurableSet A)
    (he : indicatorConstLp ∞ hA (measure_ne_top P A) (1 : ℝ) ∈
      closure (coveredCone 𝓕 P G)) : P A = 0 := by
  let e := indicatorConstLp ∞ hA (measure_ne_top P A) (1 : ℝ)
  have heq : e =ᵐ[P] A.indicator (fun _ ↦ (1 : ℝ)) := indicatorConstLp_coeFn
  have hp : 0 ≤ e := by
    apply (Lp.coeFn_nonneg _).mp
    filter_upwards [heq] with ω hw
    rw [hw]
    exact indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hz := h e hp he
  rw [hz] at heq
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [heq, Lp.coeFn_zero ℝ ∞ P] with ω hw hw'
  intro ha
  rw [indicator_of_mem ha] at hw
  exact zero_ne_one (hw'.symm.trans hw)

/-- Coverage without a limiting approximation is already excluded. -/
lemma NoFreeLunchVanishingRisk.noCoveredEvent (h : NoFreeLunchVanishingRisk 𝓕 P G) :
    NoCoveredEvent 𝓕 P G := by
  intro A hA hc
  refine null_of_indicator h hA (subset_closure ?_)
  exact (covered_congr indicatorConstLp_coeFn).mpr hc

variable [TopologicalSpace I]

/-- An event with arbitrarily cheap elementary covers must be null.
The closure is used only on an indicator minus a vanishing constant. -/
lemma NoFreeLunchVanishingRisk.noSmallLoss (h : NoFreeLunchVanishingRisk 𝓕 P G)
    (hg : IsStableProcessSpace 𝓕 G) :
    Payoff.NoSmallLoss P (PointedCone.ofSubmodule (G.map (LinearMap.proj ⊤))) := by
  intro A hA ha
  let e := indicatorConstLp ∞ hA (measure_ne_top P A) (1 : ℝ)
  let u := Lp.const ∞ P (1 : ℝ)
  let c (n : ℕ) := (1 / 2 : ℝ) ^ n
  have ht : Tendsto (fun n ↦ e - c n • u) atTop (𝓝 e) := by
    have hc : Tendsto c atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one one_half_pos.le one_half_lt_one
    simpa only [zero_smul, sub_zero] using
      (tendsto_const_nhds (x := e)).sub (hc.smul (tendsto_const_nhds (x := u)))
  refine null_of_indicator h hA (mem_closure_of_tendsto ht (Eventually.of_forall fun n ↦ ?_))
  obtain ⟨_, ⟨X, hx, rfl⟩, hle⟩ := ha (c n) (by unfold c; positivity)
  apply hg.covered_of_le hx
  have heq : e =ᵐ[P] A.indicator (fun _ ↦ (1 : ℝ)) := indicatorConstLp_coeFn
  have hu : u =ᵐ[P] fun _ ↦ (1 : ℝ) := Lp.coeFn_const ∞ P 1
  filter_upwards [hle, heq, hu, Lp.coeFn_smul (c n) u, Lp.coeFn_sub e (c n • u)]
    with ω hw hx' hu' hs he
  rw [he, Pi.sub_apply, hs, Pi.smul_apply, smul_eq_mul, hu', mul_one, hx']
  exact hw

omit [IsProbabilityMeasure P] in
lemma isClosed_weakStarClosure (C : Set (Lp ℝ ∞ P)) :
    IsClosed (Lp.weakStarClosure C) := by
  let J : Lp ℝ ∞ P → WeakBilin (Lp.integralPairing P) := fun f ↦ f
  have hc : Continuous J := WeakBilin.continuous_of_continuous_eval _ fun z ↦
    (((ContinuousLinearMap.mul ℝ ℝ).lpPairing P ∞ 1).flip z).continuous
  let D : Set (WeakBilin (Lp.integralPairing P)) := C
  have hd : IsClosed (closure D) := isClosed_closure
  exact hd.preimage hc

namespace IsStableProcessSpace

variable [OrderTopology I] [SecondCountableTopology I] [DenselyOrdered I]

/-- **First fundamental theorem for continuous process spaces.** A change
of probability preserving null sets and annihilating the elementary terminal
values exists precisely under no free lunch with vanishing risk. -/
theorem exists_equivalent_probability_iff_noFreeLunchVanishingRisk
    (hg : IsStableProcessSpace 𝓕 G) :
    (∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      ∀ g ∈ terminalSpace P G, ∫ ω, g ω ∂Q = 0) ↔ NoFreeLunchVanishingRisk 𝓕 P G := by
  rw [exists_equivalent_probability_iff_weakStarClosure]
  constructor
  · intro h f hf hc
    apply h f hf
    refine closure_minimal (fun x hx ↦ ?_) (isClosed_weakStarClosure _) hc
    exact (Lp.fatouClosure_lower_iff _ _).mp (hg.fatouClosure_of_covered hx)
  · intro h f hf hc
    rw [← hg.coveredCone_eq_weakStarClosure (h.noSmallLoss hg) h.noCoveredEvent] at hc
    exact h f hf (subset_closure hc)

/-- **Superhedging duality.** Every bound on all equivalent expectations is
attainable as a covering cost using an admissible limit. -/
theorem covered_sub_const_iff (hg : IsStableProcessSpace 𝓕 G)
    (h : NoFreeLunchVanishingRisk 𝓕 P G) (f : Lp ℝ ∞ P) (a : ℝ) :
    f - Lp.const ∞ P a ∈ coveredCone 𝓕 P G ↔
      ∀ Q : Measure Ω, IsProbabilityMeasure Q → Q ≪ P → P ≪ Q →
        (∀ g ∈ terminalSpace P G, ∫ ω, g ω ∂Q = 0) → (∫ ω, f ω ∂Q) ≤ a := by
  rw [hg.coveredCone_eq_weakStarClosure (h.noSmallLoss hg) h.noCoveredEvent,
    ← Lp.fatouClosure_lower_iff]
  exact fatouClosure_sub_const_iff_le _
    (hg.exists_equivalent_probability_iff_noFreeLunchVanishingRisk.mpr h) _ _

end IsStableProcessSpace

end ProbabilityTheory
