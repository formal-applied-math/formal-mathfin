/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Probability.Analysis.Sublinear
public import MathFinLib.Risk.ConvexRepresentation


/-!
# Delbaen's representation on essentially bounded losses

On a probability space, coherence and the Fatou property give a representation in the
`L∞`–`L¹` duality. A coherent risk measure is convex, so the representation of convex risk
measures with the least penalty applies (`convexRisk_representation`). Positive homogeneity
leaves only the values `0` and `∞` for that penalty: it is `0` at the measures whose expected
losses are dominated by the risk measure, and `∞` at all others
(`IsCoherentOnBoundedLosses.leastPenalty_eq`). A supremum with such a penalty is the least upper
bound of the expected losses over the measures of penalty zero.

The loss convention is related to Delbaen's monetary utility on gains by
`ρ(X) = -φ(-X)`. The four coherence axioms in the representation are on `L∞` itself:
`IsCoherentOnBoundedLosses`. The structure `IsCoherentRiskMeasure` asks for a finite risk of
every integrable loss, which a risk measure of bounded losses such as the essential supremum
does not give, so the two have different domains. A coherent risk measure on integrable losses
restricts to one on bounded losses.

## Main definitions

* `IsCoherentOnBoundedLosses`: monotonicity, translation invariance, positive homogeneity and
  subadditivity of a functional on `L∞(P)`.
* `riskRepresentingDensities` is the family of all nonnegative unit-mass integrable
  densities whose expected losses are dominated by the risk measure.

## Main results

* `IsCoherentRiskMeasure.on_bounded_losses`: the restriction to bounded losses is coherent.
* `IsCoherentOnBoundedLosses.isConvexOnBoundedLosses`: a coherent risk measure of bounded losses is
  convex.
* `IsCoherentOnBoundedLosses.leastPenalty_eq`: its least penalty takes only the values `0` and `∞`.
* `fatou_iff_weakStarClosure_riskAcceptance_eq` identifies the Fatou property with weak-star
  closedness of the acceptance cone.
* `delbaen_density_representation` represents coherent Fatou risk by the canonical
  densities.
* `delbaen_representation` represents it by expectations under absolutely continuous
  probability measures.
* `hasFatouProperty_of_isLUB_probabilities` proves the converse by dominated convergence.
* `exists_probabilities_of_isLUB_densities` turns a representing family of densities into one
  of probability measures.
* `isClosed_riskRepresentingDensities_weak` and `convex_riskRepresentingDensities` give the
  closedness and convexity of the largest representing family.

## References

* [F. Delbaen, *Coherent Risk Measures on General Probability Spaces*][Delbaen2002], Theorem 3.2.

## Tags

coherent risk measure, Fatou property, acceptance cone, weak-star topology, dual representation,
MSC 46E30, MSC 91G70, JEL G32
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The four axioms of a **coherent risk measure** on the bounded losses `L∞(P)`, in the loss
convention of `IsCoherentRiskMeasure`: monotonicity for the almost-sure order, translation
invariance, positive homogeneity and subadditivity. -/
structure IsCoherentOnBoundedLosses [IsFiniteMeasure P] (ρ : Lp ℝ ∞ P → ℝ) : Prop where
  mono : Monotone ρ
  add_const : ∀ (X : Lp ℝ ∞ P) (m : ℝ), ρ (X + Lp.const ∞ P m) = ρ X + m
  const_mul : ∀ (X : Lp ℝ ∞ P) (c : ℝ), 0 ≤ c → ρ (c • X) = c * ρ X
  add_le : ∀ X Y : Lp ℝ ∞ P, ρ (X + Y) ≤ ρ X + ρ Y

/-- All probability densities whose expectations lie below `ρ` on bounded losses. -/
def riskRepresentingDensities (ρ : Lp ℝ ∞ P → ℝ) : Set (Lp ℝ 1 P) :=
  {z | 0 ≤ z ∧ (∫ ω, z ω ∂P) = 1 ∧ ∀ X, Lp.integralPairing P X z ≤ ρ X}

/-- Restrict the library's coherent risk measure on integrable losses to `L∞`. -/
theorem IsCoherentRiskMeasure.on_bounded_losses [IsFiniteMeasure P]
    {r : (Ω → ℝ) → ℝ} (hr : IsCoherentRiskMeasure P r) :
    IsCoherentOnBoundedLosses (fun X : Lp ℝ ∞ P ↦ r X) := by
  have hI (X : Lp ℝ ∞ P) : Integrable X P :=
    (Lp.memLp X).integrable_of_ac_top Measure.AbsolutelyContinuous.rfl
  have hc := hr.toIsConvexRiskMeasure.on_bounded_losses
  refine ⟨hc.mono, hc.add_const, ?_, ?_⟩
  · intro X c hc
    exact (hr.toIsConvexRiskMeasure.congr_ae (hI _) ((hI X).const_mul c) (Lp.coeFn_smul c X)).trans
      (hr.const_mul (hI X) hc)
  · intro X Y
    exact (hr.toIsConvexRiskMeasure.congr_ae (hI _) ((hI X).add (hI Y)) (Lp.coeFn_add X Y)).trans_le
      (hr.add_le (hI X) (hI Y))

variable {ρ : Lp ℝ ∞ P → ℝ}

/-- A coherent risk measure of bounded losses is a convex one. -/
theorem IsCoherentOnBoundedLosses.isConvexOnBoundedLosses [IsFiniteMeasure P]
    (hρ : IsCoherentOnBoundedLosses ρ) : IsConvexOnBoundedLosses ρ where
  mono := hρ.mono
  add_const := hρ.add_const
  convexOn := convexOn_of_smul_of_add_le (by simp) (by simp) (fun X _ ↦ hρ.const_mul X)
    fun X _ Y _ ↦ hρ.add_le X Y

/-- **The least penalty of a coherent risk measure takes only the values `0` and `∞`.** At a finite
measure `Q ≪ P` it is `0` if `E_Q[X] ≤ ρ(X)` for every bounded loss `X`, and `∞` otherwise. -/
theorem IsCoherentOnBoundedLosses.leastPenalty_eq [IsFiniteMeasure P]
    (hρ : IsCoherentOnBoundedLosses ρ) {Q : Measure Ω} [IsFiniteMeasure Q] (hQP : Q ≪ P)
    [Decidable (∀ X : Lp ℝ ∞ P, ∫ ω, X ω ∂Q ≤ ρ X)] :
    leastPenalty ρ Q = if ∀ X : Lp ℝ ∞ P, ∫ ω, X ω ∂Q ≤ ρ X then 0 else ⊤ := by
  have zero := (sublevel_zero_of_smul_of_add_le hρ.const_mul hρ.add_le).1
  obtain ⟨z, -, -, hz⟩ := KrepsYan.exists_density hQP
  split_ifs with h
  · refine le_antisymm (iSup_le fun X ↦ ?_) ?_
    · rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
      exact sub_nonpos.2 (h X)
    · have := integral_sub_le_leastPenalty ρ Q 0
      rwa [← hz, zero, map_zero, LinearMap.zero_apply, sub_zero, EReal.coe_zero] at this
  · push Not at h
    obtain ⟨X, hX⟩ := h
    refine EReal.eq_top_iff_forall_lt _ |>.2 fun c ↦ ?_
    -- the excess of `E_Q[X]` over `ρ(X)` grows without bound along the multiples of `X`
    obtain ⟨n, hn⟩ := exists_nat_gt (c / (∫ ω, X ω ∂Q - ρ X))
    have h := integral_sub_le_leastPenalty ρ Q ((n : ℝ) • X)
    rw [← hz, map_smul, LinearMap.smul_apply, hz, smul_eq_mul, hρ.const_mul _ _ n.cast_nonneg,
      ← mul_sub] at h
    exact (EReal.coe_lt_coe_iff.2 ((div_lt_iff₀ (sub_pos.2 hX)).1 hn)).trans_le h

variable [IsProbabilityMeasure P]

/-- A coherent Fatou risk measure has a weak-star closed acceptance cone. -/
theorem weakStarClosure_riskAcceptance_eq (hρ : IsCoherentOnBoundedLosses ρ)
    (fatou : HasFatouProperty ρ) :
    Lp.weakStarClosure {X | ρ X ≤ 0} = {X | ρ X ≤ 0} :=
  hρ.isConvexOnBoundedLosses.weakStarClosure_acceptance_eq fatou

omit [IsProbabilityMeasure P] in
/-- For a coherent risk measure, representation by the least penalty is representation by the
expectations that the risk measure dominates. -/
theorem IsCoherentOnBoundedLosses.isLUB_of_isRepresentedByPenalty [IsFiniteMeasure P]
    (hρ : IsCoherentOnBoundedLosses ρ) (h : IsRepresentedByPenalty ρ (leastPenalty ρ))
    (X : Lp ℝ ∞ P) :
    IsLUB ((fun Q : Measure Ω ↦ ∫ ω, X ω ∂Q) ''
      {Q | (IsProbabilityMeasure Q ∧ Q ≪ P) ∧ ∀ Y : Lp ℝ ∞ P, ∫ ω, Y ω ∂Q ≤ ρ Y}) (ρ X) := by
  classical
  let S : Set (Measure Ω) :=
    {Q | (IsProbabilityMeasure Q ∧ Q ≪ P) ∧ ∀ Y : Lp ℝ ∞ P, ∫ ω, Y ω ∂Q ≤ ρ Y}
  refine (isRepresentedByPenalty_zero_top_iff (S := S) fun Q hQ ↦ hQ.1).1
    (h.congr fun Q hQ hQP ↦ ?_) X
  rw [hρ.leastPenalty_eq hQP]
  exact if_congr (and_iff_right ⟨hQ, hQP⟩).symm rfl rfl

/-- **Delbaen's representation theorem.** A coherent risk measure on `L∞(P)` with the
Fatou property is the supremum of expected loss over a common family of absolutely
continuous probability measures. This is the representation of convex risk measures with the least
penalty, which takes only the values `0` and `∞` here. -/
theorem delbaen_representation (hρ : IsCoherentOnBoundedLosses ρ) (fatou : HasFatouProperty ρ) :
    ∃ S : Set (Measure Ω), (∀ Q ∈ S, IsProbabilityMeasure Q ∧ Q ≪ P) ∧
      ∀ X : Lp ℝ ∞ P, IsLUB ((fun Q : Measure Ω ↦ ∫ ω, X ω ∂Q) '' S) (ρ X) :=
  ⟨{Q | (IsProbabilityMeasure Q ∧ Q ≪ P) ∧ ∀ Y : Lp ℝ ∞ P, ∫ ω, Y ω ∂Q ≤ ρ Y}, fun _ hQ ↦ hQ.1,
    hρ.isLUB_of_isRepresentedByPenalty
      (convexRisk_representation hρ.isConvexOnBoundedLosses fatou)⟩

/-- A coherent Fatou risk measure is the upper expectation over its canonical `L¹` densities. -/
theorem delbaen_density_representation (hρ : IsCoherentOnBoundedLosses ρ)
    (fatou : HasFatouProperty ρ) (X : Lp ℝ ∞ P) :
    IsLUB ((fun z ↦ Lp.integralPairing P X z) '' riskRepresentingDensities ρ) (ρ X) := by
  refine ⟨forall_mem_image.2 fun z hz ↦ hz.2.2 X, fun b hb ↦ ?_⟩
  refine (hρ.isLUB_of_isRepresentedByPenalty
    (convexRisk_representation hρ.isConvexOnBoundedLosses fatou) X).2 ?_
  rintro _ ⟨Q, ⟨⟨_, hQP⟩, hQ⟩, rfl⟩
  obtain ⟨z, hz0, -, hz⟩ := KrepsYan.exists_density hQP
  have hmass : (∫ ω, z ω ∂P) = 1 := by
    have h := hz (Lp.const ∞ P 1)
    rw [Lp.integralPairing_const, one_mul,
      integral_congr_ae (hQP.ae_eq (Lp.coeFn_const ∞ P 1))] at h
    simpa using h
  exact (hz X).symm.trans_le (hb ⟨z, ⟨hz0, hmass, fun Y ↦ (hz Y).trans_le (hQ Y)⟩, rfl⟩)

omit [IsProbabilityMeasure P] in
/-- Least upper bounds over a family of unit-mass densities are least upper bounds over the
absolutely continuous probabilities with those densities. -/
theorem exists_probabilities_of_isLUB_densities {D : Set (Lp ℝ 1 P)}
    (hD : ∀ z ∈ D, 0 ≤ z ∧ (∫ ω, z ω ∂P) = 1)
    (hρ : ∀ X, IsLUB ((fun z ↦ Lp.integralPairing P X z) '' D) (ρ X)) :
    ∃ S : Set (Measure Ω), (∀ Q ∈ S, IsProbabilityMeasure Q ∧ Q ≪ P) ∧
      ∀ X : Lp ℝ ∞ P, IsLUB ((fun Q : Measure Ω ↦ ∫ ω, X ω ∂Q) '' S) (ρ X) := by
  refine ⟨(fun z : Lp ℝ 1 P ↦ P.withDensity fun ω ↦ ENNReal.ofReal (z ω)) '' D, ?_, fun X ↦ ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨KrepsYan.isProbabilityMeasure_withDensity (hD z hz).1 (hD z hz).2,
      withDensity_absolutelyContinuous _ _⟩
  · rw [Set.image_image, Set.image_congr fun z hz ↦
      KrepsYan.integral_withDensity_eq_pairing (hD z hz).1 X]
    exact hρ X

omit [IsProbabilityMeasure P] in
/-- An upper expectation over absolutely continuous probabilities has the Fatou property: it is
represented by the penalty that is `0` on the family and `∞` elsewhere. -/
theorem hasFatouProperty_of_isLUB_probabilities {S : Set (Measure Ω)}
    (hS : ∀ Q ∈ S, IsProbabilityMeasure Q ∧ Q ≪ P)
    (hρ : ∀ X, IsLUB ((fun Q : Measure Ω ↦ ∫ ω, X ω ∂Q) '' S) (ρ X)) :
    HasFatouProperty ρ := by
  classical
  exact ((isRepresentedByPenalty_zero_top_iff hS).2 hρ).hasFatouProperty

omit [IsProbabilityMeasure P] in
/-- The Fatou property also follows from a representation by the canonical densities. -/
theorem hasFatouProperty_of_isLUB_riskRepresentingDensities
    (hρ : ∀ X, IsLUB ((fun z ↦ Lp.integralPairing P X z) '' riskRepresentingDensities ρ) (ρ X)) :
    HasFatouProperty ρ := by
  obtain ⟨S, hS, hrepr⟩ :=
    exists_probabilities_of_isLUB_densities (D := riskRepresentingDensities ρ)
    (fun _ hz ↦ ⟨hz.1, hz.2.1⟩) hρ
  exact hasFatouProperty_of_isLUB_probabilities hS hrepr

/-- For coherent risk measures, the Fatou property is equivalent to weak-star closedness
of the acceptance cone. The full list of equivalent conditions is `tfae_hasFatouProperty`. -/
theorem fatou_iff_weakStarClosure_riskAcceptance_eq (hρ : IsCoherentOnBoundedLosses ρ) :
    HasFatouProperty ρ ↔ Lp.weakStarClosure {X | ρ X ≤ 0} = {X | ρ X ≤ 0} :=
  hρ.isConvexOnBoundedLosses.hasFatouProperty_iff_weakStarClosure_acceptance_eq

/-- The Fatou property of a coherent risk measure on bounded losses is equivalent to
representation by absolutely continuous probabilities. The full list of equivalent conditions
is `tfae_hasFatouProperty`. -/
theorem fatou_iff_exists_probability_representation (hρ : IsCoherentOnBoundedLosses ρ) :
    HasFatouProperty ρ ↔
      ∃ S : Set (Measure Ω), (∀ Q ∈ S, IsProbabilityMeasure Q ∧ Q ≪ P) ∧
        ∀ X : Lp ℝ ∞ P, IsLUB ((fun Q : Measure Ω ↦ ∫ ω, X ω ∂Q) '' S) (ρ X) :=
  ⟨delbaen_representation hρ, fun ⟨_, hS, hrepr⟩ ↦
    hasFatouProperty_of_isLUB_probabilities hS hrepr⟩

private theorem riskRepresentingDensities_eq_intersections :
    riskRepresentingDensities ρ =
      (⋂ A : {s : Set Ω // MeasurableSet s},
        {z | 0 ≤ Lp.integralPairing P (indicatorConstLp ∞ A.2 (measure_ne_top P A.1) 1) z}) ∩
      {z | Lp.integralPairing P (Lp.const ∞ P 1) z = 1} ∩
      ⋂ X : Lp ℝ ∞ P, {z | Lp.integralPairing P X z ≤ ρ X} := by
  ext z
  simp [riskRepresentingDensities, KrepsYan.nonneg_iff_pair_indicator z,
    Lp.integralPairing_const, and_assoc]

/-- The family of all dominated probability densities is convex. By its defining dominance
inequalities it contains every other representing family of probability densities. -/
theorem convex_riskRepresentingDensities (ρ : Lp ℝ ∞ P → ℝ) :
    Convex ℝ (riskRepresentingDensities ρ) := by
  rw [riskRepresentingDensities_eq_intersections]
  exact ((convex_iInter fun _ ↦ convex_halfSpace_ge (Lp.integralPairing P _).isLinear 0).inter
    (convex_hyperplane (Lp.integralPairing P _).isLinear 1)).inter
    (convex_iInter fun X ↦ convex_halfSpace_le (Lp.integralPairing P X).isLinear (ρ X))

/-- The canonical representing densities are closed in `σ(L¹, L∞)`. Positivity is tested
against event indicators, unit mass against the constant one, and dominance against each
bounded loss. -/
theorem isClosed_riskRepresentingDensities_weak (ρ : Lp ℝ ∞ P → ℝ) :
    @IsClosed (WeakBilin (Lp.integralPairing P).flip) _ (riskRepresentingDensities ρ) := by
  have h (X : Lp ℝ ∞ P) :
      Continuous (fun z : WeakBilin (Lp.integralPairing P).flip ↦ Lp.integralPairing P X z) :=
    WeakBilin.eval_continuous (Lp.integralPairing P).flip X
  rw [riskRepresentingDensities_eq_intersections]
  exact ((isClosed_iInter fun _ ↦ isClosed_le continuous_const (h _)).inter
    (isClosed_eq (h _) continuous_const)).inter
    (isClosed_iInter fun X ↦ isClosed_le (h X) continuous_const)

/-- The canonical representing densities are also norm closed in `L¹`. -/
theorem isClosed_riskRepresentingDensities (ρ : Lp ℝ ∞ P → ℝ) :
    IsClosed (riskRepresentingDensities ρ) := by
  have h : Continuous (fun z : Lp ℝ 1 P ↦ (show WeakBilin (Lp.integralPairing P).flip from z)) :=
    WeakBilin.continuous_of_continuous_eval _ fun X ↦
      (((ContinuousLinearMap.mul ℝ ℝ).lpPairing P ∞ 1) X).continuous
  exact (isClosed_riskRepresentingDensities_weak ρ).preimage h

end MathFinLib
