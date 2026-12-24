/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.AdmissibleValue
public import MathFinLib.Pricing.FTAP.Continuous.LocalizedGains

/-!
# Superhedging claims bounded from below

For measurable payoffs with a lower bound, the dual test for coverage
includes integrability under every equivalent local martingale law. A
nonintegrable payoff cannot have finite superhedging cost. Approximation
from below uses only bounded claims, with a common lower bound in passing
to the limit.

If a law attains the upper price, the covering process is an admissible
gain realizing the claim exactly, and is a martingale under every maximizing
law. No bound on the upside of that gain is imposed.

## Main results

* `covered_sub_const_iff_of_bddBelow` extends superhedging duality beyond bounded claims.
* `exists_admissibleGain_of_maximal_valuation` gives exact delivery at an attained upper price.

## References

* [F. Delbaen and W. Schachermayer, *The Mathematics of Arbitrage*][DelbaenSchachermayer]
* [F. Delbaen and W. Schachermayer, *A general version of the fundamental theorem of asset
  pricing*][DelbaenSchachermayer1994]
* [J. M. Harrison and S. R. Pliska, *Martingales and stochastic integrals in the theory of
  continuous trading*][HarrisonPliska1981]
* [C. Cuchiero and J. Teichmann, *A convergence result for the Emery topology and a variant of
  the proof of the fundamental theorem of asset pricing*][CuchieroTeichmann2015], Sections 2–3

## Tags

superhedging, admissible strategy, martingale measure, JEL G13, MSC 91G20
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

open MathFinLib

variable {Ω I J : Type*} {m : MeasurableSpace Ω} [ConditionallyCompleteLinearOrderBot I]
    [OrderTop I] [TopologicalSpace I] [OrderTopology I] [SecondCountableTopology I]
    [DenselyOrdered I] {𝓕 : Filtration I m} {S : J → I → Ω → ℝ}
    {P Q : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} {a b : ℝ}
    (ha : ∀ j, StronglyAdapted 𝓕 (S j)) (hc : ∀ j ω, Continuous (fun t ↦ S j t ω))
    (hf : Measurable f) (hb : ∀ᵐ ω ∂P, b ≤ f ω)

include ha hc hf hb

/-- **Superhedging duality with a lower bound.** Finite capital covers the claim
exactly when it is integrable under all equivalent local martingale laws and
all the corresponding expectations are at most that capital. -/
theorem covered_sub_const_iff_of_bddBelow
    (hn : NoFreeLunchVanishingRisk 𝓕 P (localizedGains 𝓕 S)) (a : ℝ) :
    Covered 𝓕 P (localizedGains 𝓕 S) (fun ω ↦ f ω - a) ↔
    ∀ Q ∈ localMartingaleLaws 𝓕 P S, Integrable f Q ∧ (∫ ω, f ω ∂Q) ≤ a := by
  have hg := isStableProcessSpace_localizedGains ha hc
  constructor
  · intro h Q hQ
    have := hQ.1.isProb
    obtain ⟨X, hx, hle⟩ := (covered_iff_exists_admissibleGain hg).mp h
    have hz := (integral_zero_localizedGains_iff hQ.1.ac ha hc).mpr hQ.2
    have hi := (hx.supermartingale hg hQ.1.ac hz).integrable ⊤
    have hl : f ≤ᵐ[Q] fun ω ↦ X ⊤ ω + a :=
      hQ.1.ac.ae_le (hle.mono fun _ hω ↦ sub_le_iff_le_add.mp hω)
    have hi' : Integrable (fun ω ↦ X ⊤ ω + a) Q := hi.add (integrable_const a)
    have hfi := integrable_of_le_of_le hf.aestronglyMeasurable (hQ.1.ac.ae_le hb) hl
      (integrable_const b) hi'
    refine ⟨hfi, (integral_mono_ae hfi hi' hl).trans ?_⟩
    rw [integral_add hi (integrable_const a), integral_const, probReal_univ, one_smul]
    exact add_le_of_nonpos_left (hx.integral_nonpos hg hQ.1.ac hz)
  intro hu
  let u (n : ℕ) (ω : Ω) := min (f ω) (b + n)
  have hm (n) : Measurable (u n) := hf.min measurable_const
  have hl (n) : ∀ᵐ ω ∂P, b ≤ u n ω :=
    hb.mono fun _ hw ↦ le_min hw (le_add_of_nonneg_right (Nat.cast_nonneg _))
  refine hg.covered_of_tendsto (hn.noSmallLoss hg) hn.noCoveredEvent
    (u := fun n ω ↦ u n ω - a) (b := b - a) (fun n ↦ (hm n).sub measurable_const)
    (hf.sub measurable_const) ?_ (fun n ↦ (hl n).mono fun _ hw ↦ sub_le_sub hw le_rfl) ?_
  · intro n
    have hn' : MemLp (u n) ∞ P := by
      refine MemLp.of_bound (hm n).aestronglyMeasurable (|b| + n) ?_
      filter_upwards [hl n] with ω hw
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [neg_abs_le b, Nat.cast_nonneg (α := ℝ) n],
        (min_le_right _ _).trans (add_le_add (le_abs_self b) le_rfl)⟩
    refine (covered_sub_const_iff_forall_local_martingales ha hc hn hn' a).mpr ?_
    intro R hR
    have := hR.1.isProb
    obtain ⟨hi, he⟩ := hu R hR
    exact (integral_mono_ae (hn'.integrable_of_ac_top hR.1.ac) hi
      (ae_of_all _ fun _ ↦ min_le_left _ _)).trans he
  · refine ae_of_all _ fun ω ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (f ω - b))]
      with n hn'
    simp only [u, min_eq_left (show f ω ≤ b + (n : ℝ) by linarith)]

/-- **Exact replication at a maximizing law.** One admissible strategy
delivers the claim and is a martingale under each maximizing law. -/
theorem exists_admissibleGain_of_maximal_valuation
    (hQ : Q ∈ localMartingaleLaws 𝓕 P S) (he : (∫ ω, f ω ∂Q) = a)
    (hu : ∀ R ∈ localMartingaleLaws 𝓕 P S, Integrable f R ∧ (∫ ω, f ω ∂R) ≤ a) :
    ∃ X, IsAdmissibleGain 𝓕 P (localizedGains 𝓕 S) X ∧
      X ⊤ =ᵐ[P] (fun ω ↦ f ω - a) ∧
      ∀ R ∈ localMartingaleLaws 𝓕 P S, (∫ ω, f ω ∂R) = a → Martingale X 𝓕 R := by
  have hg := isStableProcessSpace_localizedGains ha hc
  have hn := (exists_equivalent_local_martingale_iff_noFreeLunchVanishingRisk ha hc).mp
    ⟨Q, hQ⟩
  obtain ⟨X, hx, hle⟩ := (covered_iff_exists_admissibleGain hg).mp
    ((covered_sub_const_iff_of_bddBelow ha hc hf hb hn a).mpr hu)
  have h (R) (hR : R ∈ localMartingaleLaws 𝓕 P S) (hr : (∫ ω, f ω ∂R) = a) :
      X ⊤ =ᵐ[R] (fun ω ↦ f ω - a) ∧ Martingale X 𝓕 R := by
    have := hR.1.isProb
    have hi := (hu R hR).1
    refine hx.eq_and_martingale hg hR.1.ac
      ((integral_zero_localizedGains_iff hR.1.ac ha hc).mpr hR.2) hle
      (hi.sub (integrable_const a)) ?_
    rw [integral_sub hi (integrable_const a), integral_const, probReal_univ, one_smul,
      hr, sub_self]
  exact ⟨X, hx, hQ.1.ac'.ae_eq (h Q hQ he).1, fun R hR hr ↦ (h R hR hr).2⟩

end ProbabilityTheory
