/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.Market
public import MathFinLib.Pricing.FTAP.Continuous.LawUniqueness
public import MathFinLib.Probability.Martingales.BoundedChange

/-!
# Testing the pricing law without bounds on asset prices

A market pricing measure makes deflated prices true martingales. A local
pricing law requires only local martingales. If at least one pricing
measure exists, agreement on terminal events among pricing measures is
equivalent to agreement among local pricing laws. Indeed it suffices to
test equivalent changes with bounded density. Under those changes a true martingale
that remains a local martingale remains a true martingale.

Only the claims to be replicated need to be bounded. No deterministic or
integrable envelope on the family of asset prices is required.

## Main results

* `IsPricingMeasure.existsUnique_localPricingLaw_of_bounded_changes` reduces uniqueness
  to a comparison with pricing measures of bounded density.
* `IsPricingMeasure.existsUnique_localPricingLaw_of_withDensity` lifts a uniqueness test
  for densities in one `Lp` space to all local pricing laws.
* `trim_eq_of_unique_localPricingLaw` compares laws requiring only absolute continuity.
* `existsUnique_pricingLaw_iff_existsUnique_localPricingLaw` compares the two uniqueness tests.
* `IsPricingMeasure.existsUnique_pricingLaws` gets both uniqueness statements from a
  comparison of every pricing measure with one of them.
* `existsUnique_pricingLaw_iff_replication` gives the second theorem for true pricing measures.
* `boundedReplication_iff_pricingMeasures` tests agreement on a single terminal payoff.

## References

* [J. Jacod and M. Yor, *Étude des solutions extrémales et représentation intégrale des
  solutions pour certains problèmes de martingales*][JacodYor1977]
* [J. M. Harrison and S. R. Pliska, *Martingales and stochastic integrals in the theory of
  continuous trading*][HarrisonPliska1981]
* [F. Delbaen and W. Schachermayer, *The Mathematics of Arbitrage*][DelbaenSchachermayer]

## Tags

martingale measure, pricing law, completeness, replication, JEL G13, MSC 60G44
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace MathFinLib.Market

variable {ι Ω : Type*} {m' m : MeasurableSpace Ω} {M : Market ι Ω} {T : ℝ≥0}
    {Q R : Measure Ω} (hc : ∀ i ω, ContinuousOn (fun t ↦ M.deflated i t ω) (Icc 0 T))

include hc

/-- Local pricing laws obtained by a bounded change of a globally equivalent
pricing measure make the stopped deflated assets true martingales. -/
theorem IsPricingMeasure.of_bounded_change (hQ : M.IsPricingMeasure T Q)
    (hq : IsEquivProbMeasure M.P Q) (hR : R ∈ M.localPricingLaws T)
    {c : ℝ≥0∞} (hc' : c ≠ ∞) (hr : R ≤ c • Q) : M.IsPricingMeasure T R := by
  have := hq.isProb
  have := hR.1.isProb
  refine .of_isEquivProbMeasure hR.1 fun i ↦ martingale_interval_iff.mp ?_
  have hm := martingale_interval_iff.mpr (hQ.martingale i)
  exact hm.of_locally_of_le_smul
    (fun ω ↦ (continuousOn_iff_continuous_domRestrict.mp (hc i ω)).isRightContinuous)
    (hq.ac.trans hR.1.ac') hc' hr (Locally.mono (fun _ h ↦ h.1) (hR.2 i))

variable [IsProbabilityMeasure M.P]

/-- **Removing a density bound.** Start from one globally equivalent pricing
measure. If pricing measures dominated by twice that law agree with it on a
chosen information set, all equivalent local martingale laws agree there. -/
theorem IsPricingMeasure.existsUnique_localPricingLaw_of_bounded_changes
    {hm : m' ≤ m}
    (hQ : M.IsPricingMeasure T Q) (hq : IsEquivProbMeasure M.P Q)
    (hu : ∀ R, M.IsPricingMeasure T R → R ≤ (2 : ℝ≥0∞) • Q →
      R.trim hm = Q.trim hm) :
    ∃! ν, ∃ R ∈ M.localPricingLaws T, R.trim hm = ν :=
  existsUnique_trim_localMartingaleLaw_of_bounded_changes (M.stronglyAdapted_interval T)
    (fun i ω ↦ continuousOn_iff_continuous_domRestrict.mp (hc i ω))
    (hQ.mem_localPricingLaws hc hq) hm fun R hR hle ↦
      hu R (hQ.of_bounded_change hc hq hR (by norm_num) hle) hle

/-- **Removing an integrability assumption on densities.** If pricing measures
with an `Lp` density with respect to one globally equivalent pricing measure
agree with it on the chosen events, so does every equivalent local martingale law.
The exponent is arbitrary, including `∞`. -/
theorem IsPricingMeasure.existsUnique_localPricingLaw_of_withDensity
    {hm : m' ≤ m}
    (hQ : M.IsPricingMeasure T Q) (hq : IsEquivProbMeasure M.P Q) (p : ℝ≥0∞)
    (hu : ∀ R, M.IsPricingMeasure T R → ∀ D : Lp ℝ p Q, (∀ᵐ ω ∂Q, 0 ≤ D ω) →
      R = Q.withDensity (fun ω ↦ ENNReal.ofReal (D ω)) →
        R.trim hm = Q.trim hm) :
    ∃! ν, ∃ R ∈ M.localPricingLaws T, R.trim hm = ν := by
  have := hq.isProb
  apply hQ.existsUnique_localPricingLaw_of_bounded_changes hc hq
  intro R hR hb
  obtain ⟨D, hd, hr⟩ := exists_memLp_withDensity_of_le_smul p (by norm_num) hb
  exact hu R hR D hd hr

/-- A unique local pricing law on an information set also fixes the
restriction of every absolutely continuous law under which the stopped
assets are martingales. Such a law need not be equivalent to `M.P`. -/
theorem trim_eq_of_unique_localPricingLaw [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    {hm : m' ≤ m}
    (hu : ∃! ν, ∃ U ∈ M.localPricingLaws T, U.trim hm = ν)
    (hq : Q ≪ M.P) (hr : R ≪ M.P)
    (hQ : ∀ i, Martingale (fun t ↦ M.deflated i (min t T)) M.𝓕 Q)
    (hR : ∀ i, Martingale (fun t ↦ M.deflated i (min t T)) M.𝓕 R) :
    Q.trim hm = R.trim hm := by
  have ha := M.stronglyAdapted_interval T
  have hp (i : ι) (ω : Ω) : Continuous (fun t : Icc 0 T ↦ M.deflated i t ω) :=
    continuousOn_iff_continuous_domRestrict.mp (hc i ω)
  have he := (existsUnique_trim_localMartingaleLaw_iff_boundedReplication
    (P := M.P) ha hp hm).mp hu
  exact trim_eq_of_boundedReplication ha hp hm he.2 hq hr
    (fun i ↦ ProbabilityTheory.Martingale.IsLocalMartingale
      (martingale_interval_iff.mpr (hQ i)) fun ω ↦ (hp i ω).isCadlag)
    (fun i ↦ ProbabilityTheory.Martingale.IsLocalMartingale
      (martingale_interval_iff.mpr (hR i)) fun ω ↦ (hp i ω).isCadlag)

/-- Given one pricing measure, uniqueness on events observable at maturity is
the same for true and for local martingale laws. -/
theorem existsUnique_pricingLaw_iff_existsUnique_localPricingLaw
    (hex : ∃ Q, M.IsPricingMeasure T Q) :
    (∃! ν, ∃ Q, M.IsPricingMeasure T Q ∧ Q.trim (M.𝓕.le T) = ν) ↔
    ∃! ν, ∃ R ∈ M.localPricingLaws T, R.trim (M.𝓕.le T) = ν := by
  obtain ⟨Q, hQ⟩ := hex
  obtain ⟨R, hr, hR, he⟩ := hQ.exists_isEquivProbMeasure
  constructor
  · intro hu
    apply hR.existsUnique_localPricingLaw_of_bounded_changes hc hr
    exact fun S hS _ ↦ hu.unique ⟨S, hS, rfl⟩ ⟨R, hR, rfl⟩
  · intro hu
    refine ⟨Q.trim (M.𝓕.le T), ⟨Q, hQ, rfl⟩, ?_⟩
    rintro _ ⟨S, hS, rfl⟩
    obtain ⟨U, hU, e⟩ := hS.exists_mem_localPricingLaws hc
    exact hu.unique ⟨U, hU, e⟩ ⟨R, hR.mem_localPricingLaws hc hr, he⟩

/-- **One pricing measure to compare with.** If every pricing measure agrees with `Q` on the
information at maturity, there is one pricing law on it, and one local pricing law. -/
theorem IsPricingMeasure.existsUnique_pricingLaws (hQ : M.IsPricingMeasure T Q)
    (hu : ∀ R, M.IsPricingMeasure T R → R.trim (M.𝓕.le T) = Q.trim (M.𝓕.le T)) :
    (∃! ν, ∃ R, M.IsPricingMeasure T R ∧ R.trim (M.𝓕.le T) = ν) ∧
      ∃! ν, ∃ R ∈ M.localPricingLaws T, R.trim (M.𝓕.le T) = ν := by
  have h : ∃! ν, ∃ R, M.IsPricingMeasure T R ∧ R.trim (M.𝓕.le T) = ν := by
    refine ⟨Q.trim (M.𝓕.le T), ⟨Q, hQ, rfl⟩, ?_⟩
    rintro _ ⟨R, hR, rfl⟩
    exact hu R hR
  exact ⟨h, (existsUnique_pricingLaw_iff_existsUnique_localPricingLaw hc ⟨Q, hQ⟩).mp h⟩

/-- **Second fundamental theorem for market pricing measures.** A unique
terminal pricing law is equivalent to existence and bounded replication of
every bounded terminal payoff. The assets may be unbounded. -/
theorem existsUnique_pricingLaw_iff_replication :
    (∃! ν, ∃ Q, M.IsPricingMeasure T Q ∧ Q.trim (M.𝓕.le T) = ν) ↔
    (∃ Q, M.IsPricingMeasure T Q) ∧
    ∀ f : Ω → ℝ, Measurable[M.𝓕 T] f → MemLp f ∞ M.P → ∃ a : ℝ,
      BoundedReplication (M.intervalFiltration T) M.P (M.continuousGains T)
        (fun ω ↦ f ω - a) := by
  have he := existsUnique_trim_localMartingaleLaw_iff_boundedReplication (P := M.P)
    (M.stronglyAdapted_interval T) (fun i ω ↦ continuousOn_iff_continuous_domRestrict.mp
      (hc i ω)) (M.𝓕.le T)
  constructor
  · intro hu
    obtain ⟨_, Q, hQ, _⟩ := hu.exists
    exact ⟨⟨Q, hQ⟩, (he.mp
      ((existsUnique_pricingLaw_iff_existsUnique_localPricingLaw hc ⟨Q, hQ⟩).mp hu)).2⟩
  · rintro ⟨⟨Q, hQ⟩, hr⟩
    exact (existsUnique_pricingLaw_iff_existsUnique_localPricingLaw hc ⟨Q, hQ⟩).mpr
      (he.mpr ⟨hQ.noFreeLunchVanishingRisk hc, hr⟩)

/-- A single bounded terminal claim is replicable at a given cost exactly
when every pricing measure gives it that price. -/
theorem boundedReplication_iff_pricingMeasures (hex : ∃ Q, M.IsPricingMeasure T Q)
    {f : Ω → ℝ} (hm : Measurable[M.𝓕 T] f) (hf : MemLp f ∞ M.P) {a : ℝ} :
    BoundedReplication (M.intervalFiltration T) M.P (M.continuousGains T)
      (fun ω ↦ f ω - a) ↔ ∀ Q, M.IsPricingMeasure T Q → (∫ ω, f ω ∂Q) = a := by
  obtain ⟨Q, hQ⟩ := hex
  have hc' (i : ι) (ω : Ω) : Continuous (fun t : Icc 0 T ↦ M.deflated i t ω) :=
    continuousOn_iff_continuous_domRestrict.mp (hc i ω)
  have ha := M.stronglyAdapted_interval T
  constructor
  · intro h R hR
    obtain ⟨U, hU, e⟩ := hR.exists_mem_localPricingLaws hc
    rw [hm.stronglyMeasurable.integral_eq_of_trim_eq e.symm]
    exact (boundedReplication_iff_forall_local_martingales ha hc'
      (hQ.noFreeLunchVanishingRisk hc) hf a).mp h U hU
  · intro h
    obtain ⟨R, hr, hR, _⟩ := hQ.exists_isEquivProbMeasure
    rw [← h R hR]
    apply (boundedReplication_iff_bounded_changes ha hc' (hR.mem_localPricingLaws hc hr) hf).mpr
    exact fun U hU hle ↦ (h U (hR.of_bounded_change hc hr hU (by norm_num) hle)).trans
      (h R hR).symm

end MathFinLib.Market
