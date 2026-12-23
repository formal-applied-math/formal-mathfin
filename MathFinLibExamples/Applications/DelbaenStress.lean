/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib

/-!
# Stress probabilities for a unit credit loss

A stylized loan loses one unit when a uniform factor on `[0, 1]` falls at or below `1/4`.
Its expected shortfall at level `1/2` is `1/2` units. A stress density of two on default
and two thirds elsewhere attains that value. Delbaen's theorem then yields an absolutely
continuous stress law whose default probability is above any proposed bound below `1/2`,
while its expectations on all bounded losses are dominated by the same risk measure.
The two-state version uses worst-case risk. Any full-support physical law then admits
a representing density assigning more than `9/10` of its probability to default. A
separate rule taking the larger of the physical mean and the default-conditional mean
also satisfies the Fatou property. If the second mean counts only after a deduction of one half,
the rule is convex and not coherent. Its least penalty at the equal mixture of the two laws is
`1/4`, although the penalty that defines the rule is infinite there.
The average of expected shortfall and the entropic risk is given by a formula, without scenarios.
The representation of convex risk measures supplies them: for every number below the capital of the
loan there is a law whose default probability, less a finite deduction, is above that number, and
the same deduction keeps the expectation of every bounded loss within the capital.

A second loan loses a further `2⁻ᵏ` when the factor falls at or below `4⁻⁽ᵏ⁺¹⁾`, for every `k`.
Continuity from below gives its capital, `4/7`, as the limit of the capital of the first `n`
layers, and the first `n` layers fall short of it by `(4/7) 8⁻ⁿ`. Losses that are one on
`[0, 1/(n+1)]` and zero elsewhere decrease to zero: their expected shortfall tends to zero while
their essential supremum stays one, so the worst-case measure is not continuous from above.

The illustrative loss, physical law and risk level refer to one settlement horizon.
-/

@[expose] public section

namespace MathFinLib.Examples.DelbaenStress

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

/-- The physical law of the stylized loan's factor. -/
noncomputable def physicalLaw : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

instance : IsProbabilityMeasure physicalLaw := by
  constructor
  rw [physicalLaw, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

/-- Default occurs in the bottom quarter of the physical factor. -/
noncomputable def defaultEvent : Set ℝ := Icc 0 (1 / 4)

private theorem defaultEvent_measurable : MeasurableSet defaultEvent := measurableSet_Icc

private theorem physicalLaw_Icc {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    physicalLaw.real (Icc 0 a) = a := by
  rw [measureReal_def, physicalLaw, Measure.restrict_apply measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Icc le_rfl h1), Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal h0]

private theorem defaultEvent_mass : physicalLaw.real defaultEvent = 1 / 4 :=
  physicalLaw_Icc (by norm_num) (by norm_num)

/-- The loan's one-unit default loss, as an essentially bounded random variable. -/
noncomputable def defaultLoss : Lp ℝ ∞ physicalLaw :=
  indicatorConstLp ∞ (show MeasurableSet defaultEvent from measurableSet_Icc)
    (measure_ne_top physicalLaw defaultEvent) 1

/-- Capital is assessed by expected shortfall at level one half. -/
noncomputable def capital (X : Lp ℝ ∞ physicalLaw) : ℝ :=
  expectedShortfall X physicalLaw (1 / 2)

private theorem half_interior : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num [Set.mem_Ioo]

/-- A nonnegative loss that occurs only in default carries capital equal to twice its expected
value: default has probability one quarter, so the whole loss lies in the upper half. -/
theorem capital_of_default_supported (X : Lp ℝ ∞ physicalLaw)
    (h0 : ∀ᵐ x ∂physicalLaw, 0 ≤ X x)
    (hsupp : ∀ᵐ x ∂physicalLaw, x ∉ defaultEvent → X x = 0) :
    capital X = 2 * ∫ x, X x ∂physicalLaw := by
  have hm : physicalLaw.real {x | 0 < X x} ≤ 1 - 1 / 2 := by
    refine (ENNReal.toReal_mono (measure_ne_top _ defaultEvent)
      (measure_mono_ae (hsupp.mono fun x hx (hpos : 0 < X x) ↦
        by_contra fun hd ↦ hpos.ne' (hx hd)))).trans ?_
    rw [← measureReal_def, defaultEvent_mass]
    norm_num
  rw [capital, expectedShortfall_eq_inv_mul_integral_of_nonneg
    ((Lp.memLp X).integrable_of_ac_top Measure.AbsolutelyContinuous.rfl) half_interior h0 hm]
  norm_num

private theorem defaultLoss_coe : defaultLoss =ᵐ[physicalLaw] defaultEvent.indicator 1 :=
  indicatorConstLp_coeFn

/-- The model's risk capital for the digital loss is half a unit. -/
theorem defaultLoss_capital : capital defaultLoss = 1 / 2 := by
  rw [capital_of_default_supported defaultLoss
    (defaultLoss_coe.mono fun x h ↦ h ▸ indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    (defaultLoss_coe.mono fun x h hx ↦ h.trans (indicator_of_notMem hx _)),
    integral_congr_ae defaultLoss_coe, integral_indicator_one defaultEvent_measurable,
    defaultEvent_mass]
  norm_num

/-- A bound strictly below one half misses a feasible stress probability of default.
The entire stress expectation is dominated by the same capital functional. -/
theorem defaultStress_exceeds {b : ℝ} (hb : b < 1 / 2) :
    ∃ Q : Measure ℝ, IsProbabilityMeasure Q ∧ Q ≪ physicalLaw ∧
      b < Q.real defaultEvent ∧ ∀ X : Lp ℝ ∞ physicalLaw, (∫ x, X x ∂Q) ≤ capital X := by
  have hρ : IsCoherentOnBoundedLosses capital :=
    (expectedShortfall_isCoherentRiskMeasure (P := physicalLaw) half_interior).on_bounded_losses
  obtain ⟨S, hS, hrep⟩ := delbaen_representation hρ
    (expectedShortfall_hasFatouProperty half_interior)
  obtain ⟨_, ⟨Q, hQ, rfl⟩, hgt, _⟩ :=
    (hrep defaultLoss).exists_between (defaultLoss_capital.symm ▸ hb)
  have hexpect : (∫ x, defaultLoss x ∂Q) = Q.real defaultEvent :=
    (integral_congr_ae ((hS Q hQ).2.ae_le defaultLoss_coe)).trans
      (integral_indicator_one defaultEvent_measurable)
  exact ⟨Q, (hS Q hQ).1, (hS Q hQ).2, hexpect ▸ hgt, fun X ↦ (hrep X).1 ⟨Q, hQ, rfl⟩⟩

private theorem defaultEvent_ne_zero : physicalLaw defaultEvent ≠ 0 := fun h ↦ by
  have hmass := defaultEvent_mass
  simp [measureReal_def, h] at hmass

/-- The law of the factor conditional on default. -/
noncomputable def defaultLaw : Measure ℝ := cond physicalLaw defaultEvent

instance : IsProbabilityMeasure defaultLaw :=
  cond_isProbabilityMeasure defaultEvent_ne_zero

private theorem defaultLaw_absolutelyContinuous : defaultLaw ≪ physicalLaw :=
  cond_absolutelyContinuous

private theorem isProbabilityMeasure_and_ac_of_mem_pair :
    ∀ R ∈ ({physicalLaw, defaultLaw} : Set (Measure ℝ)),
      IsProbabilityMeasure R ∧ R ≪ physicalLaw := by
  rintro R (rfl | rfl)
  · exact ⟨inferInstance, Measure.AbsolutelyContinuous.rfl⟩
  · exact ⟨inferInstance, defaultLaw_absolutelyContinuous⟩

/-- The larger of the physical expected loss and the expected loss conditional on default. -/
noncomputable def twoLawCapital (X : Lp ℝ ∞ physicalLaw) : ℝ :=
  max (∫ x, X x ∂physicalLaw) (∫ x, X x ∂defaultLaw)

/-- The two-scenario capital cannot jump up at a bounded almost-sure limit of loan losses. -/
theorem twoLawCapital_boundedLimit (X : ℕ → Lp ℝ ∞ physicalLaw) (Y : Lp ℝ ∞ physicalLaw)
    (hb : ∃ C, ∀ n, ‖X n‖ ≤ C)
    (ht : ∀ᵐ x ∂physicalLaw, Tendsto (fun n ↦ X n x) atTop (𝓝 (Y x))) :
    twoLawCapital Y ≤ liminf (fun n ↦ twoLawCapital (X n)) atTop := by
  refine hasFatouProperty_of_isLUB_probabilities isProbabilityMeasure_and_ac_of_mem_pair
    (fun Z ↦ ?_) X Y hb ht
  rw [Set.image_pair]
  exact isLUB_pair

/-! ### A convex rule that is not coherent -/

/-- The larger of the physical expected loss and the expected loss conditional on default after a
deduction of one half. -/
noncomputable def deductedCapital (X : Lp ℝ ∞ physicalLaw) : ℝ :=
  max (∫ x, X x ∂physicalLaw) (∫ x, X x ∂defaultLaw - 1 / 2)

private theorem defaultLaw_defaultEvent : defaultLaw.real defaultEvent = 1 := by
  rw [measureReal_def, defaultLaw, cond_apply_self defaultEvent_ne_zero (measure_ne_top _ _),
    ENNReal.toReal_one]

private theorem defaultLaw_ne_physicalLaw : defaultLaw ≠ physicalLaw := fun h ↦ by
  have := defaultLaw_defaultEvent
  rw [h, defaultEvent_mass] at this
  norm_num at this

open scoped Classical in
/-- The penalty that defines the rule: zero at the physical law, one half at the law conditional on
default, infinite at every other law. -/
noncomputable def deductedPenalty (R : Measure ℝ) : EReal :=
  if R ∈ ({physicalLaw, defaultLaw} : Set (Measure ℝ)) then
    ((if R = defaultLaw then 1 / 2 else 0 : ℝ) : EReal) else ⊤

/-- The rule is represented by its penalty. -/
theorem isRepresentedByPenalty_deductedCapital :
    IsRepresentedByPenalty deductedCapital deductedPenalty := by
  classical
  refine (isRepresentedByPenalty_ite_top_iff (fun R ↦ if R = defaultLaw then 1 / 2 else 0)
    isProbabilityMeasure_and_ac_of_mem_pair).2 fun X ↦ ?_
  rw [Set.image_pair, ite_eq_right defaultLaw_ne_physicalLaw.symm, ite_eq_left rfl, sub_zero]
  exact isLUB_pair

/-- The rule is a convex risk measure with the Fatou property. -/
theorem deductedCapital_isConvex_and_fatou :
    IsConvexOnBoundedLosses deductedCapital ∧ HasFatouProperty deductedCapital :=
  isConvexOnBoundedLosses_and_hasFatouProperty_iff.2 ⟨_, isRepresentedByPenalty_deductedCapital⟩

private theorem integral_smul_defaultLoss {R : Measure ℝ} (hR : R ≪ physicalLaw) (c : ℝ) :
    ∫ x, (c • defaultLoss : Lp ℝ ∞ physicalLaw) x ∂R = c * R.real defaultEvent := by
  rw [← integral_indicator_one defaultEvent_measurable, ← integral_const_mul]
  refine integral_congr_ae (hR.ae_le ?_)
  filter_upwards [Lp.coeFn_smul c defaultLoss, defaultLoss_coe] with x h h'
  rw [h, Pi.smul_apply, h', smul_eq_mul]

/-- The capital of `c` loans is `max (c/4) (c - 1/2)`. -/
theorem deductedCapital_smul_defaultLoss (c : ℝ) :
    deductedCapital (c • defaultLoss) = max (c / 4) (c - 1 / 2) := by
  rw [deductedCapital, integral_smul_defaultLoss Measure.AbsolutelyContinuous.rfl,
    integral_smul_defaultLoss defaultLaw_absolutelyContinuous, defaultEvent_mass,
    defaultLaw_defaultEvent, mul_one, mul_one_div]

/-- One loan needs the capital `1/2` and two loans need `3/2`, so the rule is not coherent. -/
theorem deductedCapital_not_isCoherent : ¬ IsCoherentOnBoundedLosses deductedCapital := fun h ↦ by
  have h2 := h.const_mul ((1 : ℝ) • defaultLoss) 2 zero_le_two
  rw [smul_smul, deductedCapital_smul_defaultLoss, deductedCapital_smul_defaultLoss] at h2
  norm_num at h2

/-- The equal mixture of the physical law and the law conditional on default. -/
noncomputable def mixedLaw : Measure ℝ := (2⁻¹ : ℝ≥0∞) • physicalLaw + (2⁻¹ : ℝ≥0∞) • defaultLaw

instance : IsProbabilityMeasure mixedLaw := ⟨by
  simp [mixedLaw, ENNReal.inv_two_add_inv_two]⟩

/-- The mixture is absolutely continuous with respect to the physical law. -/
theorem mixedLaw_absolutelyContinuous : mixedLaw ≪ physicalLaw :=
  Measure.smul_absolutelyContinuous.add_left
    (Measure.smul_absolutelyContinuous.trans defaultLaw_absolutelyContinuous)

private theorem integral_mixedLaw (X : Lp ℝ ∞ physicalLaw) :
    ∫ x, X x ∂mixedLaw = (∫ x, X x ∂physicalLaw + ∫ x, X x ∂defaultLaw) / 2 := by
  have hi {R : Measure ℝ} [IsFiniteMeasure R] (hR : R ≪ physicalLaw) :
      Integrable X ((2⁻¹ : ℝ≥0∞) • R) :=
    ((Lp.memLp X).integrable_of_ac_top hR).smul_measure (by simp)
  rw [mixedLaw, integral_add_measure (hi Measure.AbsolutelyContinuous.rfl)
    (hi defaultLaw_absolutelyContinuous), integral_smul_measure, integral_smul_measure]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- **The least penalty can be smaller than the penalty that defines a rule.** At the equal mixture
of the two laws, an absolutely continuous probability measure, the defining penalty is infinite and
the least penalty is `1/4`. The loss of `2/3` of a loan attains it. -/
theorem deductedPenalty_not_least :
    deductedPenalty mixedLaw = ⊤ ∧ leastPenalty deductedCapital mixedLaw = ((1 / 4 : ℝ) : EReal) ∧
      ∫ x, ((2 / 3 : ℝ) • defaultLoss : Lp ℝ ∞ physicalLaw) x ∂mixedLaw -
        deductedCapital ((2 / 3 : ℝ) • defaultLoss) = 1 / 4 := by
  have hloss (c : ℝ) : ∫ x, (c • defaultLoss : Lp ℝ ∞ physicalLaw) x ∂mixedLaw = c * (5 / 8) := by
    rw [integral_mixedLaw, integral_smul_defaultLoss Measure.AbsolutelyContinuous.rfl,
      integral_smul_defaultLoss defaultLaw_absolutelyContinuous, defaultEvent_mass,
      defaultLaw_defaultEvent]
    ring
  have hmass : mixedLaw.real defaultEvent = 5 / 8 := by
    simpa using (integral_smul_defaultLoss mixedLaw_absolutelyContinuous 1).symm.trans (hloss 1)
  have hattained : ∫ x, ((2 / 3 : ℝ) • defaultLoss : Lp ℝ ∞ physicalLaw) x ∂mixedLaw -
      deductedCapital ((2 / 3 : ℝ) • defaultLoss) = 1 / 4 := by
    rw [hloss, deductedCapital_smul_defaultLoss]
    norm_num
  refine ⟨ite_eq_right ?_, le_antisymm (iSup_le fun X ↦ ?_) ?_, hattained⟩
  · rintro (h | h) <;> rw [h] at hmass
    · rw [defaultEvent_mass] at hmass
      norm_num at hmass
    · rw [defaultLaw_defaultEvent] at hmass
      norm_num at hmass
  · rw [EReal.coe_le_coe_iff, integral_mixedLaw, deductedCapital]
    linarith [le_max_left (∫ x, X x ∂physicalLaw) (∫ x, X x ∂defaultLaw - 1 / 2),
      le_max_right (∫ x, X x ∂physicalLaw) (∫ x, X x ∂defaultLaw - 1 / 2)]
  · exact hattained ▸ integral_sub_le_leastPenalty deductedCapital mixedLaw _

/-! ### Scenarios for a rule given by a formula -/

/-- The average of expected shortfall at level one half and the entropic risk at risk aversion
one. -/
noncomputable def averagedCapital (X : Lp ℝ ∞ physicalLaw) : ℝ :=
  (capital X + entropicRisk X physicalLaw 1) / 2

/-- The averaged rule is a convex risk measure on bounded losses. -/
theorem averagedCapital_isConvex : IsConvexOnBoundedLosses averagedCapital := by
  have hS : IsConvexOnBoundedLosses capital := (expectedShortfall_isCoherentRiskMeasure
    (P := physicalLaw) half_interior).on_bounded_losses.isConvexOnBoundedLosses
  have hE := isConvexOnBoundedLosses_entropicRisk (P := physicalLaw) one_pos
  refine ⟨fun X Y h ↦ ?_, fun X m ↦ ?_, convex_univ, fun X _ Y _ a b ha hb hab ↦ ?_⟩
  · have h1 := hS.mono h
    have h2 := hE.mono h
    simp only [averagedCapital] at h2 ⊢
    linarith
  · have h1 := hS.add_const X m
    have h2 := hE.add_const X m
    simp only [averagedCapital] at h2 ⊢
    linarith
  · have h1 := hS.convexOn.2 (mem_univ X) (mem_univ Y) ha hb hab
    have h2 := hE.convexOn.2 (mem_univ X) (mem_univ Y) ha hb hab
    simp only [averagedCapital, smul_eq_mul] at h1 h2 ⊢
    linarith

/-- The averaged rule has the Fatou property, because both of its parts are continuous along
increasing losses. -/
theorem averagedCapital_hasFatouProperty : HasFatouProperty averagedCapital :=
  hasFatouProperty_of_tendsto_of_monotone averagedCapital_isConvex.mono fun _ _ hX ht ↦
    ((tendsto_expectedShortfall_of_monotone half_interior hX ht).add
      ((hasFatouProperty_entropicRisk one_pos).tendsto_of_monotone
        (isConvexOnBoundedLosses_entropicRisk one_pos).mono hX ht)).div_const 2

/-- The averaged capital of the loan. -/
theorem averagedCapital_defaultLoss :
    averagedCapital defaultLoss = (1 / 2 + Real.log ((3 + Real.exp 1) / 4)) / 2 := by
  have hexp : ∫ x, Real.exp (1 * defaultLoss x) ∂physicalLaw = (3 + Real.exp 1) / 4 := by
    have he : (fun x ↦ Real.exp (1 * defaultLoss x)) =ᵐ[physicalLaw]
        fun x ↦ 1 + defaultEvent.indicator (fun _ ↦ Real.exp 1 - 1) x := by
      filter_upwards [defaultLoss_coe] with x h
      by_cases hx : x ∈ defaultEvent <;> simp [h, hx]
    rw [integral_congr_ae he, integral_add (integrable_const _)
      ((integrable_const _).indicator defaultEvent_measurable), integral_const,
      integral_indicator_const _ defaultEvent_measurable, defaultEvent_mass, probReal_univ,
      smul_eq_mul, smul_eq_mul]
    ring
  rw [averagedCapital, defaultLoss_capital, entropicRisk, hexp, inv_one, one_mul]

/-- **Stress laws for the averaged rule.** For every number `b` below the averaged capital of the
loan there are an absolutely continuous probability law and a finite deduction `a` for which the
default probability less `a` exceeds `b`. The expectation of every bounded loss under this law, less
the same deduction, stays within its averaged capital. -/
theorem averagedStress_exceeds {b : ℝ}
    (hb : b < (1 / 2 + Real.log ((3 + Real.exp 1) / 4)) / 2) :
    ∃ (Q : Measure ℝ) (a : ℝ), IsProbabilityMeasure Q ∧ Q ≪ physicalLaw ∧
      b < Q.real defaultEvent - a ∧
        ∀ X : Lp ℝ ∞ physicalLaw, ∫ x, X x ∂Q - a ≤ averagedCapital X := by
  have hrep := (convexRisk_representation averagedCapital_isConvex
    averagedCapital_hasFatouProperty).isLUB_toReal
  obtain ⟨_, ⟨Q, hQ, rfl⟩, hgt, _⟩ :=
    (hrep defaultLoss).exists_between (averagedCapital_defaultLoss.symm ▸ hb)
  have hexpect := integral_smul_defaultLoss hQ.2.1 1
  rw [one_smul, one_mul] at hexpect
  exact ⟨Q, _, hQ.1, hQ.2.1, hexpect ▸ hgt, fun X ↦ (hrep X).1 ⟨Q, hQ, rfl⟩⟩

/-! ### Limits and mixtures of stress densities -/

/-- A weak limit is still a valid stress density and prices default at most at one half. -/
theorem defaultStress_weakLimit_bound (u : ℕ → Lp ℝ 1 physicalLaw) (z : Lp ℝ 1 physicalLaw)
    (hu : ∀ n, u n ∈ riskRepresentingDensities capital)
    (h : Tendsto (fun n ↦
      (show WeakBilin (Lp.integralPairing physicalLaw).flip from u n)) atTop
      (@nhds (WeakBilin (Lp.integralPairing physicalLaw).flip) _ z)) :
    z ∈ riskRepresentingDensities capital ∧
      (∫ x in defaultEvent, z x ∂physicalLaw) ≤ 1 / 2 := by
  have hz := (isClosed_riskRepresentingDensities_weak capital).mem_of_tendsto h (.of_forall hu)
  exact ⟨hz, (KrepsYan.pair_indicator defaultEvent defaultEvent_measurable z).symm.trans_le
    ((hz.2.2 defaultLoss).trans_eq defaultLoss_capital)⟩

/-- A mixture is a valid stress density and respects the same default price limit. -/
theorem defaultStress_mixture_bound {z w : Lp ℝ 1 physicalLaw}
    (hz : z ∈ riskRepresentingDensities capital) (hw : w ∈ riskRepresentingDensities capital)
    {a : ℝ} (ha : a ∈ Icc 0 1) :
    a • z + (1 - a) • w ∈ riskRepresentingDensities capital ∧
      (∫ x in defaultEvent, (a • z + (1 - a) • w : Lp ℝ 1 physicalLaw) x ∂physicalLaw) ≤
        1 / 2 := by
  have h := convex_riskRepresentingDensities capital hz hw ha.1 (sub_nonneg.mpr ha.2)
    (by ring)
  exact ⟨h, (KrepsYan.pair_indicator defaultEvent defaultEvent_measurable _).symm.trans_le
    ((h.2.2 defaultLoss).trans_eq defaultLoss_capital)⟩

/-- Under worst-case capital in the two-state model, a valid stress density can assign
more than nine tenths of all probability to default. This uses ADEH's finite representation
and the identification of its expected losses with the Delbaen expectations. -/
theorem binaryDefault_admits_highStress (P : Measure Bool) [IsProbabilityMeasure P]
    (hP : ∀ i, P {i} ≠ 0) :
    ∃ z ∈ riskRepresentingDensities (fun X : Lp ℝ ∞ P ↦ worstCase X),
      9 / 10 < P.real {true} * z true := by
  let X := indicatorConstLp ∞ (measurableSet_singleton true) (measure_ne_top P {true}) (1 : ℝ)
  have hX : (X : Bool → ℝ) = ({true} : Set Bool).indicator (1 : Bool → ℝ) :=
    funext ((ae_iff_forall_of_singleton_ne_zero hP).mp indicatorConstLp_coeFn)
  have hmax : worstCase X = 1 := by
    refine (worstCase_le ?_).antisymm ?_
    · intro i
      rw [hX]
      cases i <;> simp
    · convert le_worstCase (X : Bool → ℝ) true using 1
      rw [hX]
      simp
  have hρ := worstCase_isCoherent hP
  have hsup := coherentRisk_isLUB hρ (X : Bool → ℝ)
  rw [← finite_riskDensity_expectations_eq hρ X, hmax] at hsup
  obtain ⟨_, ⟨z, hz, rfl⟩, hgt, _⟩ :=
    hsup.exists_between (show (9 / 10 : ℝ) < 1 by norm_num)
  have hpair : Lp.integralPairing P X z = P.real {true} * z true := by
    rw [KrepsYan.pair_indicator, setIntegral_countable _ (Set.countable_singleton true)
      (L1.integrable_coeFn z).integrableOn]
    simp [smul_eq_mul]
  exact ⟨z, hz, hpair ▸ hgt⟩

/-! ### A loss with infinitely many layers -/

/-- The loss of the first `n` layers: layer `k` adds `2⁻ᵏ` when the factor is at most
`4⁻⁽ᵏ⁺¹⁾`. -/
noncomputable def layers (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (Icc (0 : ℝ) ((1 / 4) ^ (k + 1))).indicator (fun _ ↦ (1 / 2) ^ k) x

/-- The loss with all its layers. -/
noncomputable def allLayers (x : ℝ) : ℝ :=
  ∑' k : ℕ, (Icc (0 : ℝ) ((1 / 4) ^ (k + 1))).indicator (fun _ ↦ (1 / 2) ^ k) x

private theorem layer_bounds (k : ℕ) (x : ℝ) :
    0 ≤ (Icc (0 : ℝ) ((1 / 4) ^ (k + 1))).indicator (fun _ ↦ ((1 : ℝ) / 2) ^ k) x ∧
      (Icc (0 : ℝ) ((1 / 4) ^ (k + 1))).indicator (fun _ ↦ ((1 : ℝ) / 2) ^ k) x ≤ (1 / 2) ^ k :=
  ⟨indicator_nonneg (fun _ _ ↦ by positivity) x,
    indicator_le_self' (fun _ _ ↦ by positivity) x⟩

private theorem summable_layer (x : ℝ) : Summable fun k : ℕ ↦
    (Icc (0 : ℝ) ((1 / 4) ^ (k + 1))).indicator (fun _ ↦ ((1 : ℝ) / 2) ^ k) x :=
  Summable.of_nonneg_of_le (fun k ↦ (layer_bounds k x).1) (fun k ↦ (layer_bounds k x).2)
    summable_geometric_two

private theorem layers_bounds (n : ℕ) (x : ℝ) : 0 ≤ layers n x ∧ layers n x ≤ 2 :=
  ⟨Finset.sum_nonneg fun k _ ↦ (layer_bounds k x).1,
    (Finset.sum_le_sum fun k _ ↦ (layer_bounds k x).2).trans (sum_geometric_two_le n)⟩

/-- The first `n` layers are an essentially bounded loss. -/
theorem memLp_layers (n : ℕ) : MemLp (layers n) ∞ physicalLaw := by
  refine memLp_top_of_bound (Measurable.aestronglyMeasurable ?_) 2
    (.of_forall fun x ↦ ?_)
  · exact Finset.measurable_sum _ fun k _ ↦ measurable_const.indicator measurableSet_Icc
  · rw [Real.norm_of_nonneg (layers_bounds n x).1]
    exact (layers_bounds n x).2

/-- The loss with all its layers is essentially bounded, by two. -/
theorem memLp_allLayers : MemLp allLayers ∞ physicalLaw := by
  refine memLp_top_of_bound (Measurable.aestronglyMeasurable ?_) 2 (.of_forall fun x ↦ ?_)
  · exact measurable_of_tendsto_metrizable
      (fun n ↦ Finset.measurable_sum _ fun k _ ↦ measurable_const.indicator measurableSet_Icc)
      (tendsto_pi_nhds.mpr fun x ↦ (summable_layer x).hasSum.tendsto_sum_nat)
  · rw [allLayers, Real.norm_of_nonneg (tsum_nonneg fun k ↦ (layer_bounds k x).1)]
    exact ((summable_layer x).tsum_le_tsum (fun k ↦ (layer_bounds k x).2)
      summable_geometric_two).trans_eq tsum_geometric_two

/-- The first `n` layers as a bounded loss. -/
noncomputable def layeredLoss (n : ℕ) : Lp ℝ ∞ physicalLaw := (memLp_layers n).toLp _

/-- All layers as a bounded loss. -/
noncomputable def fullLoss : Lp ℝ ∞ physicalLaw := memLp_allLayers.toLp _

private theorem capital_layeredLoss (n : ℕ) :
    capital (layeredLoss n) = 4 / 7 * (1 - (1 / 8) ^ n) := by
  have he : layeredLoss n =ᵐ[physicalLaw] layers n := (memLp_layers n).coeFn_toLp
  have hint : (∫ x, layers n x ∂physicalLaw) =
      ∑ k ∈ Finset.range n, (1 / 4) * (1 / 8 : ℝ) ^ k := by
    unfold layers
    rw [integral_finsetSum _ fun k _ ↦ (integrable_const _).indicator measurableSet_Icc]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul,
      physicalLaw_Icc (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)), pow_succ',
      mul_assoc, ← mul_pow]
    norm_num
  rw [capital_of_default_supported _ (he.mono fun x h ↦ h ▸ (layers_bounds n x).1),
    integral_congr_ae he, hint, ← Finset.mul_sum, geom_sum_eq (by norm_num)]
  · ring
  · filter_upwards [he] with x h hx
    rw [h]
    refine Finset.sum_eq_zero fun k _ ↦ indicator_of_notMem (fun hk ↦ hx ?_) _
    exact Icc_subset_Icc le_rfl
      (pow_le_of_le_one (by norm_num) (by norm_num) k.succ_ne_zero) hk

/-- **Capital of the layered loss**, obtained from its finite layers by continuity from below. -/
theorem capital_fullLoss : capital fullLoss = 4 / 7 := by
  have hfin (n : ℕ) : layeredLoss n =ᵐ[physicalLaw] layers n := (memLp_layers n).coeFn_toLp
  have hfull : fullLoss =ᵐ[physicalLaw] allLayers := memLp_allLayers.coeFn_toLp
  have hmono : Monotone layeredLoss := monotone_nat_of_le_succ fun n ↦ by
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [hfin n, hfin (n + 1)] with x h h'
    rw [h, h', layers, layers, Finset.sum_range_succ]
    exact le_add_of_nonneg_right (layer_bounds n x).1
  have hlim : ∀ᵐ x ∂physicalLaw, Tendsto (fun n ↦ layeredLoss n x) atTop (𝓝 (fullLoss x)) := by
    filter_upwards [ae_all_iff.mpr hfin, hfull] with x h h'
    simp only [h, h']
    exact (summable_layer x).hasSum.tendsto_sum_nat
  refine tendsto_nhds_unique
    (tendsto_expectedShortfall_of_monotone half_interior hmono hlim) ?_
  change Tendsto (fun n ↦ capital (layeredLoss n)) atTop (𝓝 (4 / 7))
  simp only [capital_layeredLoss]
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 8 : ℝ)) (by norm_num)
    (by norm_num)).const_sub 1).const_mul (4 / 7 : ℝ)
  simpa using h

/-- Stopping at `n` layers understates the capital by `(4/7) 8⁻ⁿ`. -/
theorem capital_truncation_error (n : ℕ) :
    capital fullLoss - capital (layeredLoss n) = 4 / 7 * (1 / 8) ^ n := by
  rw [capital_fullLoss, capital_layeredLoss]
  ring

/-- Any bounded sequence of loss models converging in probability to the layered loss requires,
in the limit inferior, at least its capital `4/7`. -/
theorem four_sevenths_le_liminf_capital (X : ℕ → Lp ℝ ∞ physicalLaw)
    (hb : ∃ C, ∀ n, ‖X n‖ ≤ C)
    (ht : TendstoInMeasure physicalLaw (fun n ↦ (X n : ℝ → ℝ)) atTop fullLoss) :
    4 / 7 ≤ liminf (fun n ↦ capital (X n)) atTop :=
  capital_fullLoss ▸ expectedShortfall_le_liminf_of_tendstoInMeasure half_interior hb ht

/-! ### Continuity from above -/

/-- Losses of one unit on `[0, 1/(n+1)]` decrease to zero almost surely. Their expected
shortfall tends to zero and their essential supremum stays one. -/
theorem shrinkingDefault_separates :
    ∃ X : ℕ → Lp ℝ ∞ physicalLaw, Antitone X ∧
      (∀ᵐ x ∂physicalLaw, Tendsto (fun n ↦ X n x) atTop (𝓝 ((0 : Lp ℝ ∞ physicalLaw) x))) ∧
      (∀ n, essSupLoss physicalLaw (X n) = 1) ∧
      Tendsto (fun n ↦ capital (X n)) atTop (𝓝 0) := by
  let A (n : ℕ) : Set ℝ := Icc 0 (1 / (n + 1))
  have hn1 (n : ℕ) : (1 : ℝ) / (n + 1) ≤ 1 :=
    (div_le_one (by positivity)).mpr (le_add_of_nonneg_left n.cast_nonneg)
  have hmass (n : ℕ) : physicalLaw.real (A n) = 1 / (n + 1) :=
    physicalLaw_Icc (by positivity) (hn1 n)
  have hanti : Antitone A := fun m n h ↦
    Icc_subset_Icc le_rfl (Nat.one_div_le_one_div h)
  have hpos (n : ℕ) : physicalLaw (A n) ≠ 0 := fun h ↦ by
    have h' := hmass n
    rw [measureReal_def, h, ENNReal.toReal_zero] at h'
    exact (show (0 : ℝ) < 1 / (n + 1) by positivity).ne h'
  have hnull : physicalLaw (⋂ n, A n) = 0 := by
    have hsub : (⋂ n, A n) ⊆ {0} := fun x hx ↦ by
      have h := mem_iInter.mp hx
      exact le_antisymm (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun n ↦ (h n).2)
        (h 0).1
    exact measure_mono_null hsub
      ((Measure.restrict_apply_le _ _).trans_eq Real.volume_singleton |> nonpos_iff_eq_zero.mp)
  obtain ⟨X, hcoe, hX, hlim, hsup, _⟩ := exists_antitone_essSupLoss_eq_one
    (fun n ↦ measurableSet_Icc) hanti hpos hnull
  refine ⟨X, hX, hlim, hsup, ?_⟩
  have hcap (n : ℕ) (hn : 3 ≤ n) : capital (X n) = 2 * (1 / (n + 1)) := by
    have hsub : A n ⊆ defaultEvent := Icc_subset_Icc le_rfl <|
      (Nat.one_div_le_one_div hn).trans_eq (by norm_num)
    rw [capital_of_default_supported (X n)
      ((hcoe n).mono fun x h ↦ h ▸ indicator_nonneg (fun _ _ ↦ zero_le_one) x)
      ((hcoe n).mono fun x h hx ↦ h.trans (indicator_of_notMem (fun h' ↦ hx (hsub h')) _)),
      integral_congr_ae (hcoe n), integral_indicator_one measurableSet_Icc, hmass]
  have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
  rw [mul_zero] at h
  exact h.congr' ((eventually_ge_atTop 3).mono fun n hn ↦ (hcap n hn).symm)

end MathFinLib.Examples.DelbaenStress
