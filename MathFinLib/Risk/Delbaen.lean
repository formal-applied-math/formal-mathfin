/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Analysis.BoundedConvergenceCone
public import MathFinLib.Risk.Coherent

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# Delbaen's representation on essentially bounded losses

On a probability space, coherence and the Fatou property give a representation in the
`L∞`–`L¹` duality. The acceptance cone is weak-star closed by Krein–Šmulian. Separating a
rejected loss from that cone produces a nonnegative integrable test, which has positive
mass because it separates strictly. Cash invariance then gives the least upper bound
over the normalized tests.

The loss convention is related to Delbaen's monetary utility on gains by
`ρ(X) = -φ(-X)`. The four coherence axioms in the representation are on `L∞` itself.

## Main definitions

* `HasFatouProperty` is lower semicontinuity along uniformly essentially bounded
  almost surely convergent sequences.
* `riskRepresentingDensities` is the family of all nonnegative unit-mass integrable
  densities whose expected losses are dominated by the risk measure.

## Main results

* `fatou_iff_weakStarClosure_riskAcceptance_eq` identifies the Fatou property with weak-star
  closedness of the acceptance cone.
* `delbaen_density_representation` represents coherent Fatou risk by the canonical
  densities.
* `delbaen_representation` represents it by expectations under absolutely continuous
  probability measures.
* `hasFatouProperty_of_isLUB_probabilities` proves the converse by dominated convergence.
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

/-- The Fatou property of a loss risk measure on `L∞(P)`. -/
def HasFatouProperty (ρ : Lp ℝ ∞ P → ℝ) : Prop :=
  ∀ (X : ℕ → Lp ℝ ∞ P) (Y : Lp ℝ ∞ P), (∃ C, ∀ n, ‖X n‖ ≤ C) →
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 (Y ω))) →
    ρ Y ≤ liminf (fun n ↦ ρ (X n)) atTop

/-- All probability densities whose expectations lie below `ρ` on bounded losses. -/
def riskRepresentingDensities (ρ : Lp ℝ ∞ P → ℝ) : Set (Lp ℝ 1 P) :=
  {z | 0 ≤ z ∧ (∫ ω, z ω ∂P) = 1 ∧ ∀ X, Lp.integralPairing P X z ≤ ρ X}

/-- A convex risk measure on integrable losses depends only on the almost-sure class. -/
theorem IsConvexRiskMeasure.congr_ae {r : (Ω → ℝ) → ℝ} (hr : IsConvexRiskMeasure P r)
    {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P)
    (hXY : X =ᵐ[P] Y) : r X = r Y :=
  (hr.mono hX hY (hXY.mono fun _ h ↦ h.le)).antisymm
    (hr.mono hY hX (hXY.symm.mono fun _ h ↦ h.le))

/-- Restrict the library's coherent risk measure on integrable losses to `L∞`. -/
theorem IsCoherentRiskMeasure.on_bounded_losses [IsFiniteMeasure P]
    {r : (Ω → ℝ) → ℝ} (hr : IsCoherentRiskMeasure P r) :
    let ρ : Lp ℝ ∞ P → ℝ := fun X ↦ r X
    Monotone ρ ∧
      (∀ (X : Lp ℝ ∞ P) (m : ℝ), ρ (X + Lp.const ∞ P m) = ρ X + m) ∧
      (∀ (X : Lp ℝ ∞ P) (c : ℝ), 0 ≤ c → ρ (c • X) = c * ρ X) ∧
      (∀ X Y : Lp ℝ ∞ P, ρ (X + Y) ≤ ρ X + ρ Y) := by
  intro ρ
  have hI (X : Lp ℝ ∞ P) : Integrable X P :=
    (Lp.memLp X).integrable_of_ac_top Measure.AbsolutelyContinuous.rfl
  refine ⟨fun X Y h ↦ hr.mono (hI X) (hI Y) ((Lp.coeFn_le X Y).mpr h), ?_, ?_, ?_⟩
  · intro X m
    have he : (X + Lp.const ∞ P m : Lp ℝ ∞ P) =ᵐ[P] fun ω ↦ X ω + m := by
      filter_upwards [Lp.coeFn_add X (Lp.const ∞ P m), Lp.coeFn_const ∞ P m] with ω h h'
      rw [h, Pi.add_apply, h', Function.const_apply]
    exact (hr.toIsConvexRiskMeasure.congr_ae (hI _) ((hI X).add (integrable_const m)) he).trans
      (hr.add_const (hI X) m)
  · intro X c hc
    exact (hr.toIsConvexRiskMeasure.congr_ae (hI _) ((hI X).const_mul c) (Lp.coeFn_smul c X)).trans
      (hr.const_mul (hI X) hc)
  · intro X Y
    exact (hr.toIsConvexRiskMeasure.congr_ae (hI _) ((hI X).add (hI Y)) (Lp.coeFn_add X Y)).trans_le
      (hr.add_le (hI X) (hI Y))

variable {ρ : Lp ℝ ∞ P → ℝ}

private theorem risk_zero
    (smul_nonneg : ∀ (X : Lp ℝ ∞ P) (c : ℝ), 0 ≤ c → ρ (c • X) = c * ρ X) :
    ρ 0 = 0 := by
  simpa using smul_nonneg 0 0 le_rfl

private theorem risk_acceptance_smul
    (smul_nonneg : ∀ (X : Lp ℝ ∞ P) (c : ℝ), 0 ≤ c → ρ (c • X) = c * ρ X)
    (c : ℝ) (hc : 0 ≤ c) (X : Lp ℝ ∞ P) (hX : ρ X ≤ 0) : ρ (c • X) ≤ 0 :=
  (smul_nonneg X c hc).trans_le (mul_nonpos_of_nonneg_of_nonpos hc hX)

private theorem convex_riskAcceptance
    (smul_nonneg : ∀ (X : Lp ℝ ∞ P) (c : ℝ), 0 ≤ c → ρ (c • X) = c * ρ X)
    (add_le : ∀ X Y : Lp ℝ ∞ P, ρ (X + Y) ≤ ρ X + ρ Y) :
    Convex ℝ {X | ρ X ≤ 0} :=
  fun X hX Y hY a b ha hb _ ↦
    (add_le (a • X) (b • Y)).trans (add_nonpos
      (risk_acceptance_smul smul_nonneg a ha X hX)
      (risk_acceptance_smul smul_nonneg b hb Y hY))

private theorem lp_nonneg_iff_indicators [IsFiniteMeasure P] (z : Lp ℝ 1 P) :
    0 ≤ z ↔ ∀ A : {s : Set Ω // MeasurableSet s},
      0 ≤ Lp.integralPairing P (indicatorConstLp ∞ A.2 (measure_ne_top P A.1) 1) z := by
  constructor
  · intro hz A
    rw [KrepsYan.pair_indicator]
    exact integral_nonneg_of_ae (ae_restrict_of_ae ((Lp.coeFn_nonneg z).mpr hz))
  · intro h
    apply (Lp.coeFn_nonneg z).mp
    refine ae_nonneg_of_forall_setIntegral_nonneg (L1.integrable_coeFn z) fun s hs _ ↦ ?_
    rw [← KrepsYan.pair_indicator s hs z]
    exact h ⟨s, hs⟩

variable [IsProbabilityMeasure P]

/-- A coherent Fatou risk measure has a weak-star closed acceptance cone. -/
theorem weakStarClosure_riskAcceptance_eq (mono : Monotone ρ)
    (add_const : ∀ (X : Lp ℝ ∞ P) (m : ℝ), ρ (X + Lp.const ∞ P m) = ρ X + m)
    (smul_nonneg : ∀ (X : Lp ℝ ∞ P) (c : ℝ), 0 ≤ c → ρ (c • X) = c * ρ X)
    (add_le : ∀ X Y : Lp ℝ ∞ P, ρ (X + Y) ≤ ρ X + ρ Y)
    (fatou : HasFatouProperty ρ) :
    Lp.weakStarClosure {X | ρ X ≤ 0} = {X | ρ X ≤ 0} := by
  refine (Lp.weakStarClosure_eq_iff_closedUnderBoundedConvergence (risk_zero smul_nonneg).le
    (convex_riskAcceptance smul_nonneg add_le) (risk_acceptance_smul smul_nonneg)).2 ?_
  rintro X Y hX ⟨C, hC⟩ hlim
  have hbounded (n : ℕ) : ‖X n‖ ≤ max C 0 := by
    simpa using Lp.norm_le_of_ae_bound (le_max_right C 0)
      ((hC n).mono fun _ h ↦ h.trans (le_max_left C 0))
  have hlower (n : ℕ) : -C ≤ ρ (X n) := by
    have hle : Lp.const ∞ P (-C) ≤ X n := by
      apply (Lp.coeFn_le _ _).mp
      filter_upwards [hC n, Lp.coeFn_const ∞ P (-C)] with ω hnorm hconst
      rw [hconst]
      exact (abs_le.mp hnorm).1
    have h := mono (show 0 + Lp.const ∞ P (-C) ≤ X n by simpa using hle)
    rwa [add_const, risk_zero smul_nonneg, zero_add] at h
  have hbelow : atTop.IsBoundedUnder (· ≥ ·) (fun n ↦ ρ (X n)) :=
    ⟨-C, (eventually_map.mpr (.of_forall hlower))⟩
  exact (fatou X Y ⟨max C 0, hbounded⟩ hlim).trans
    (liminf_le_of_frequently_le (.of_forall hX) hbelow)

private theorem pairing_const (c : ℝ) (z : Lp ℝ 1 P) :
    Lp.integralPairing P (Lp.const ∞ P c) z = c * ∫ ω, z ω ∂P := by
  rw [Lp.integralPairing_apply, ← integral_const_mul]
  exact integral_congr_ae ((Lp.coeFn_const ∞ P c).mono fun ω h ↦ congrArg (· * z ω) h)

/-- Every strict underbid of a coherent Fatou risk measure is exceeded by the expectation
under a nonnegative, normalized density which is dominated by the risk measure. -/
private theorem exists_density_of_lt_risk (mono : Monotone ρ)
    (add_const : ∀ (X : Lp ℝ ∞ P) (m : ℝ), ρ (X + Lp.const ∞ P m) = ρ X + m)
    (smul_nonneg : ∀ (X : Lp ℝ ∞ P) (c : ℝ), 0 ≤ c → ρ (c • X) = c * ρ X)
    (add_le : ∀ X Y : Lp ℝ ∞ P, ρ (X + Y) ≤ ρ X + ρ Y)
    (closed : Lp.weakStarClosure {Y | ρ Y ≤ 0} = {Y | ρ Y ≤ 0})
    (X : Lp ℝ ∞ P) {b : ℝ} (hb : b < ρ X) :
    ∃ z ∈ riskRepresentingDensities ρ, b < Lp.integralPairing P X z := by
  let A := {Y | ρ Y ≤ 0}
  have hX : X + Lp.const ∞ P (-b) ∉ Lp.weakStarClosure A := by
    rw [show Lp.weakStarClosure A = A from closed]
    change ¬ ρ (X + Lp.const ∞ P (-b)) ≤ 0
    rw [add_const, ← sub_eq_add_neg]
    exact (sub_pos.mpr hb).not_ge
  obtain ⟨z, hz, hpos⟩ := KrepsYan.separate (Lp.integralPairing P) A
    (risk_zero smul_nonneg).le (convex_riskAcceptance smul_nonneg add_le)
    (risk_acceptance_smul smul_nonneg) _ hX
  have hz_nonneg : 0 ≤ z := (lp_nonneg_iff_indicators z).2 fun B ↦ by
    let u := indicatorConstLp ∞ B.2 (measure_ne_top P B.1) (1 : ℝ)
    have hu : -u ∈ A :=
      (mono (neg_nonpos.mpr (KrepsYan.indicator_nonneg B.1 B.2))).trans_eq (risk_zero smul_nonneg)
    have h := hz (-u) hu
    rwa [map_neg, LinearMap.neg_apply, neg_nonpos] at h
  have hz0 : ∀ᵐ ω ∂P, 0 ≤ z ω := (Lp.coeFn_nonneg z).mpr hz_nonneg
  let mass := ∫ ω, z ω ∂P
  have hmass : 0 < mass := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae hz0) fun he ↦ ?_
    have hz' : z = 0 := Lp.ext
      (((integral_eq_zero_iff_of_nonneg_ae hz0 (L1.integrable_coeFn z)).1 he.symm).trans
        (Lp.coeFn_zero ℝ 1 P).symm)
    simp [hz'] at hpos
  let w : Lp ℝ 1 P := mass⁻¹ • z
  have hw_pair (Y : Lp ℝ ∞ P) :
      Lp.integralPairing P Y w = mass⁻¹ * Lp.integralPairing P Y z := by
    unfold w
    rw [map_smul, smul_eq_mul]
  have hw_mass : (∫ ω, w ω ∂P) = 1 := calc
    _ = ∫ ω, mass⁻¹ * z ω ∂P := integral_congr_ae (Lp.coeFn_smul _ _)
    _ = 1 := by rw [integral_const_mul, inv_mul_cancel₀ hmass.ne']
  have hshift (Y : Lp ℝ ∞ P) (r : ℝ) :
      Lp.integralPairing P (Y + Lp.const ∞ P (-r)) w = Lp.integralPairing P Y w - r := by
    rw [map_add, LinearMap.add_apply, pairing_const, hw_mass, mul_one, sub_eq_add_neg]
  refine ⟨w, ⟨?_, hw_mass, fun Y ↦ ?_⟩, ?_⟩
  · apply (Lp.coeFn_nonneg w).mp
    filter_upwards [hz0, Lp.coeFn_smul mass⁻¹ z] with ω hω he
    rw [he]
    exact mul_nonneg (inv_nonneg.mpr hmass.le) hω
  · have hY : Y + Lp.const ∞ P (-ρ Y) ∈ A :=
      ((add_const Y _).trans (add_neg_cancel _)).le
    apply sub_nonpos.mp
    rw [← hshift, hw_pair]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hmass.le) (hz _ hY)
  · apply sub_pos.mp
    rw [← hshift, hw_pair]
    exact mul_pos (inv_pos.mpr hmass) hpos

private theorem riskDensity_isLUB_of_weakStarClosure_eq (mono : Monotone ρ)
    (add_const : ∀ (X : Lp ℝ ∞ P) (m : ℝ), ρ (X + Lp.const ∞ P m) = ρ X + m)
    (smul_nonneg : ∀ (X : Lp ℝ ∞ P) (c : ℝ), 0 ≤ c → ρ (c • X) = c * ρ X)
    (add_le : ∀ X Y : Lp ℝ ∞ P, ρ (X + Y) ≤ ρ X + ρ Y)
    (closed : Lp.weakStarClosure {Y | ρ Y ≤ 0} = {Y | ρ Y ≤ 0}) (X : Lp ℝ ∞ P) :
    IsLUB ((fun z ↦ Lp.integralPairing P X z) '' riskRepresentingDensities ρ) (ρ X) := by
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hz.2.2 X
  · apply le_of_not_gt
    intro h
    obtain ⟨z, hz, ht⟩ := exists_density_of_lt_risk mono add_const smul_nonneg add_le closed X h
    exact ht.not_ge (hb ⟨z, hz, rfl⟩)

/-- A coherent Fatou risk measure is the upper expectation over its canonical `L¹` densities. -/
theorem delbaen_density_representation (mono : Monotone ρ)
    (add_const : ∀ (X : Lp ℝ ∞ P) (m : ℝ), ρ (X + Lp.const ∞ P m) = ρ X + m)
    (smul_nonneg : ∀ (X : Lp ℝ ∞ P) (c : ℝ), 0 ≤ c → ρ (c • X) = c * ρ X)
    (add_le : ∀ X Y : Lp ℝ ∞ P, ρ (X + Y) ≤ ρ X + ρ Y)
    (fatou : HasFatouProperty ρ) (X : Lp ℝ ∞ P) :
    IsLUB ((fun z ↦ Lp.integralPairing P X z) '' riskRepresentingDensities ρ) (ρ X) :=
  riskDensity_isLUB_of_weakStarClosure_eq mono add_const smul_nonneg add_le
    (weakStarClosure_riskAcceptance_eq mono add_const smul_nonneg add_le fatou) X

private noncomputable def measureOfDensity (z : Lp ℝ 1 P) : Measure Ω :=
  P.withDensity fun ω ↦ ENNReal.ofReal (z ω)

omit [IsProbabilityMeasure P] in
private theorem measureOfDensity_isProbabilityMeasure {z : Lp ℝ 1 P}
    (hz : 0 ≤ z) (hz1 : (∫ ω, z ω ∂P) = 1) : IsProbabilityMeasure (measureOfDensity z) := by
  refine ⟨?_⟩
  rw [measureOfDensity, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (L1.integrable_coeFn z) ((Lp.coeFn_nonneg z).mpr hz),
    hz1, ENNReal.ofReal_one]

omit [IsProbabilityMeasure P] in
private theorem integral_measureOfDensity {z : Lp ℝ 1 P} (hz : 0 ≤ z) (X : Lp ℝ ∞ P) :
    (∫ ω, X ω ∂measureOfDensity z) = Lp.integralPairing P X z := by
  rw [measureOfDensity, Lp.integralPairing_apply,
    integral_withDensity_eq_integral_toReal_smul
      (Lp.stronglyMeasurable z).measurable.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (((Lp.coeFn_nonneg z).mpr hz).mono fun ω hω ↦ ?_)
  change (ENNReal.ofReal (z ω)).toReal * X ω = X ω * z ω
  rw [ENNReal.toReal_ofReal hω, mul_comm]

omit [IsProbabilityMeasure P] in
private theorem exists_measure_representation
    (hρ : ∀ X, IsLUB ((fun z ↦ Lp.integralPairing P X z) '' riskRepresentingDensities ρ) (ρ X)) :
    ∃ S : Set (Measure Ω), (∀ Q ∈ S, IsProbabilityMeasure Q ∧ Q ≪ P) ∧
      ∀ X : Lp ℝ ∞ P, IsLUB ((fun Q : Measure Ω ↦ ∫ ω, X ω ∂Q) '' S) (ρ X) := by
  refine ⟨measureOfDensity '' riskRepresentingDensities ρ, ?_, fun X ↦ ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨measureOfDensity_isProbabilityMeasure hz.1 hz.2.1, withDensity_absolutelyContinuous _ _⟩
  · have he : (fun z : Lp ℝ 1 P ↦ ∫ ω, X ω ∂measureOfDensity z) '' riskRepresentingDensities ρ =
        (fun z ↦ Lp.integralPairing P X z) '' riskRepresentingDensities ρ :=
      Set.image_congr fun z hz ↦ integral_measureOfDensity hz.1 X
    rw [Set.image_image, he]
    exact hρ X

/-- **Delbaen's representation theorem.** A coherent risk measure on `L∞(P)` with the
Fatou property is the supremum of expected loss over a common family of absolutely
continuous probability measures. -/
theorem delbaen_representation (ρ : Lp ℝ ∞ P → ℝ)
    (mono : ∀ X Y : Lp ℝ ∞ P, (X : Ω → ℝ) ≤ᵐ[P] Y → ρ X ≤ ρ Y)
    (add_const : ∀ (X : Lp ℝ ∞ P) (m : ℝ), ρ (X + Lp.const ∞ P m) = ρ X + m)
    (smul_nonneg : ∀ (X : Lp ℝ ∞ P) (c : ℝ), 0 ≤ c → ρ (c • X) = c * ρ X)
    (add_le : ∀ X Y : Lp ℝ ∞ P, ρ (X + Y) ≤ ρ X + ρ Y)
    (fatou : HasFatouProperty ρ) :
    ∃ S : Set (Measure Ω), (∀ Q ∈ S, IsProbabilityMeasure Q ∧ Q ≪ P) ∧
      ∀ X : Lp ℝ ∞ P, IsLUB ((fun Q : Measure Ω ↦ ∫ ω, X ω ∂Q) '' S) (ρ X) :=
  exists_measure_representation
    (delbaen_density_representation (fun X Y h ↦ mono X Y ((Lp.coeFn_le X Y).mpr h))
      add_const smul_nonneg add_le fatou)

omit [IsProbabilityMeasure P] in
/-- An upper expectation over absolutely continuous probabilities has the Fatou property.
Each stress expectation converges by dominated convergence and is bounded above by the risk
along the sequence. -/
theorem hasFatouProperty_of_isLUB_probabilities {S : Set (Measure Ω)}
    (hS : ∀ Q ∈ S, IsProbabilityMeasure Q ∧ Q ≪ P)
    (hρ : ∀ X, IsLUB ((fun Q : Measure Ω ↦ ∫ ω, X ω ∂Q) '' S) (ρ X)) :
    HasFatouProperty ρ := by
  rintro X Y ⟨C, hC⟩ hlim
  have hbound (Q : Measure Ω) (hQ : Q ∈ S) (n : ℕ) :
      ∀ᵐ ω ∂Q, ‖X n ω‖ ≤ C :=
    (hS Q hQ).2.ae_le ((Lp.ae_le_norm_top (X n)).mono fun _ h ↦ h.trans (hC n))
  have hnorm (Q : Measure Ω) (hQ : Q ∈ S) (n : ℕ) : |∫ ω, X n ω ∂Q| ≤ C := by
    let := (hS Q hQ).1
    simpa using norm_integral_le_of_norm_le_const (hbound Q hQ n)
  have hupper (n : ℕ) : ρ (X n) ≤ C := by
    apply (hρ (X n)).2
    rintro _ ⟨Q, hQ, rfl⟩
    exact (abs_le.mp (hnorm Q hQ n)).2
  apply (hρ Y).2
  rintro _ ⟨Q, hQ, rfl⟩
  let := (hS Q hQ).1
  have hconv : Tendsto (fun n ↦ ∫ ω, X n ω ∂Q) atTop (𝓝 (∫ ω, Y ω ∂Q)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ C)
      (fun n ↦ (Lp.stronglyMeasurable (X n)).aestronglyMeasurable) (integrable_const C)
      (hbound Q hQ) ((hS Q hQ).2.ae_le hlim)
  have hbelow : atTop.IsBoundedUnder (· ≥ ·) (fun n ↦ ∫ ω, X n ω ∂Q) :=
    ⟨-C, eventually_map.mpr (.of_forall fun n ↦ (abs_le.mp (hnorm Q hQ n)).1)⟩
  change (∫ ω, Y ω ∂Q) ≤ _
  rw [← hconv.liminf_eq]
  exact liminf_le_liminf (.of_forall fun n ↦ (hρ (X n)).1 ⟨Q, hQ, rfl⟩)
    hbelow (isCoboundedUnder_ge_of_le atTop hupper)

omit [IsProbabilityMeasure P] in
/-- The Fatou property also follows from a representation by the canonical densities. -/
theorem hasFatouProperty_of_isLUB_riskRepresentingDensities
    (hρ : ∀ X, IsLUB ((fun z ↦ Lp.integralPairing P X z) '' riskRepresentingDensities ρ) (ρ X)) :
    HasFatouProperty ρ := by
  obtain ⟨S, hS, hrepr⟩ := exists_measure_representation hρ
  exact hasFatouProperty_of_isLUB_probabilities hS hrepr

/-- For coherent risk measures, the Fatou property is equivalent to weak-star closedness
of the acceptance cone. In the reverse direction, separation gives the canonical dual
representation and the Fatou inequality follows by dominated convergence. -/
theorem fatou_iff_weakStarClosure_riskAcceptance_eq (mono : Monotone ρ)
    (add_const : ∀ (X : Lp ℝ ∞ P) (m : ℝ), ρ (X + Lp.const ∞ P m) = ρ X + m)
    (smul_nonneg : ∀ (X : Lp ℝ ∞ P) (c : ℝ), 0 ≤ c → ρ (c • X) = c * ρ X)
    (add_le : ∀ X Y : Lp ℝ ∞ P, ρ (X + Y) ≤ ρ X + ρ Y) :
    HasFatouProperty ρ ↔ Lp.weakStarClosure {X | ρ X ≤ 0} = {X | ρ X ≤ 0} :=
  ⟨weakStarClosure_riskAcceptance_eq mono add_const smul_nonneg add_le, fun closed ↦
    hasFatouProperty_of_isLUB_riskRepresentingDensities
      (riskDensity_isLUB_of_weakStarClosure_eq mono add_const smul_nonneg add_le closed)⟩

/-- Delbaen's equivalence for a coherent risk measure on bounded losses. -/
theorem fatou_iff_exists_probability_representation (mono : Monotone ρ)
    (add_const : ∀ (X : Lp ℝ ∞ P) (m : ℝ), ρ (X + Lp.const ∞ P m) = ρ X + m)
    (smul_nonneg : ∀ (X : Lp ℝ ∞ P) (c : ℝ), 0 ≤ c → ρ (c • X) = c * ρ X)
    (add_le : ∀ X Y : Lp ℝ ∞ P, ρ (X + Y) ≤ ρ X + ρ Y) :
    HasFatouProperty ρ ↔
      ∃ S : Set (Measure Ω), (∀ Q ∈ S, IsProbabilityMeasure Q ∧ Q ≪ P) ∧
        ∀ X : Lp ℝ ∞ P, IsLUB ((fun Q : Measure Ω ↦ ∫ ω, X ω ∂Q) '' S) (ρ X) :=
  ⟨delbaen_representation ρ (fun X Y h ↦ mono ((Lp.coeFn_le X Y).mp h))
    add_const smul_nonneg add_le, fun ⟨_, hS, hrepr⟩ ↦
    hasFatouProperty_of_isLUB_probabilities hS hrepr⟩

private theorem riskRepresentingDensities_eq_intersections :
    riskRepresentingDensities ρ =
      (⋂ A : {s : Set Ω // MeasurableSet s},
        {z | 0 ≤ Lp.integralPairing P (indicatorConstLp ∞ A.2 (measure_ne_top P A.1) 1) z}) ∩
      {z | Lp.integralPairing P (Lp.const ∞ P 1) z = 1} ∩
      ⋂ X : Lp ℝ ∞ P, {z | Lp.integralPairing P X z ≤ ρ X} := by
  ext z
  simp [riskRepresentingDensities, lp_nonneg_iff_indicators z, pairing_const, and_assoc]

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
