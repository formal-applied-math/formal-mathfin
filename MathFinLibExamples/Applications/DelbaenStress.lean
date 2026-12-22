/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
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
also satisfies the Fatou property.

The illustrative loss, physical law and risk level refer to one settlement horizon.
A one-state check instantiates every premise of the theorem with evaluation of a
certain loss.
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

private theorem defaultEvent_mass : physicalLaw.real defaultEvent = 1 / 4 := by
  have hsubset : defaultEvent ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl (by norm_num)
  have he : defaultEvent ∩ Icc (0 : ℝ) 1 = defaultEvent := inter_eq_left.mpr hsubset
  rw [measureReal_def, physicalLaw, Measure.restrict_apply defaultEvent_measurable, he,
    defaultEvent, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (by norm_num)]

/-- The loan's one-unit default loss, as an essentially bounded random variable. -/
noncomputable def defaultLoss : Lp ℝ ∞ physicalLaw :=
  indicatorConstLp ∞ (show MeasurableSet defaultEvent from measurableSet_Icc)
    (measure_ne_top physicalLaw defaultEvent) 1

/-- Capital is assessed by expected shortfall at level one half. -/
noncomputable def capital (X : Lp ℝ ∞ physicalLaw) : ℝ :=
  expectedShortfall X physicalLaw (1 / 2)

private theorem half_interior : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num [Set.mem_Ioo]

private noncomputable def defaultStress (x : ℝ) : ℝ :=
  2 * defaultEvent.indicator (1 : ℝ → ℝ) x +
    (2 / 3) * defaultEventᶜ.indicator (1 : ℝ → ℝ) x

private theorem defaultStress_nonneg_cap (x : ℝ) :
    0 ≤ defaultStress x ∧ defaultStress x ≤ (1 - (1 / 2 : ℝ))⁻¹ := by
  by_cases hx : x ∈ defaultEvent <;> norm_num [defaultStress, hx]

private theorem exists_defaultStress_density :
    ∃ z ∈ riskRepresentingDensities capital,
      Lp.integralPairing physicalLaw defaultLoss z = 1 / 2 := by
  have hI : Integrable (defaultEvent.indicator (1 : ℝ → ℝ)) physicalLaw :=
    (integrable_const (1 : ℝ)).indicator defaultEvent_measurable
  have hJ : Integrable (defaultEventᶜ.indicator (1 : ℝ → ℝ)) physicalLaw :=
    (integrable_const (1 : ℝ)).indicator defaultEvent_measurable.compl
  have hD : Integrable defaultStress physicalLaw :=
    (hI.const_mul (2 : ℝ)).add (hJ.const_mul (2 / 3 : ℝ))
  have hmass : (∫ x, defaultStress x ∂physicalLaw) = 1 := by
    simp only [defaultStress]
    rw [integral_add (hI.const_mul (2 : ℝ)) (hJ.const_mul (2 / 3 : ℝ)), integral_const_mul,
      integral_const_mul, integral_indicator_one defaultEvent_measurable,
      integral_indicator_one defaultEvent_measurable.compl,
      probReal_compl_eq_one_sub defaultEvent_measurable, defaultEvent_mass]
    norm_num
  let z := hD.toL1 defaultStress
  have hz : z =ᵐ[physicalLaw] defaultStress := hD.coeFn_toL1
  refine ⟨z, ?_, ?_⟩
  · unfold capital
    rw [riskRepresentingDensities_expectedShortfall half_interior]
    refine ⟨(Lp.coeFn_nonneg z).mp ?_, (integral_congr_ae hz).trans hmass, ?_⟩
    · exact hz.mono fun x hx ↦ hx.symm ▸ (defaultStress_nonneg_cap x).1
    · exact hz.mono fun x hx ↦ hx.symm ▸ (defaultStress_nonneg_cap x).2
  · calc
      Lp.integralPairing physicalLaw defaultLoss z = ∫ x in defaultEvent, z x ∂physicalLaw :=
        KrepsYan.pair_indicator defaultEvent defaultEvent_measurable z
      _ = ∫ x in defaultEvent, defaultStress x ∂physicalLaw :=
        integral_congr_ae (ae_restrict_of_ae hz)
      _ = ∫ _ in defaultEvent, (2 : ℝ) ∂physicalLaw :=
        setIntegral_congr_fun defaultEvent_measurable fun x hx ↦ by simp [defaultStress, hx]
      _ = 1 / 2 := by rw [setIntegral_const, smul_eq_mul, defaultEvent_mass]; norm_num

/-- The model's risk capital for the digital loss is half a unit. -/
theorem defaultLoss_capital : capital defaultLoss = 1 / 2 := by
  obtain ⟨z, hz, hzexp⟩ := exists_defaultStress_density
  obtain ⟨w, hw, hwexp⟩ :=
    (isGreatest_expectedShortfall_riskRepresentingDensities defaultLoss half_interior).1
  refine le_antisymm ?_ (hzexp ▸ hz.2.2 defaultLoss)
  have hwcap := (riskRepresentingDensities_expectedShortfall half_interior |>.le hw).2.2
  change Lp.integralPairing physicalLaw defaultLoss w = _ at hwexp
  change expectedShortfall defaultLoss physicalLaw (1 / 2) ≤ _
  rw [← hwexp, defaultLoss, KrepsYan.pair_indicator]
  calc
    (∫ x in defaultEvent, w x ∂physicalLaw) ≤
        ∫ _ in defaultEvent, (1 - (1 / 2 : ℝ))⁻¹ ∂physicalLaw :=
      integral_mono_ae (L1.integrable_coeFn w).integrableOn (integrable_const _)
        (ae_restrict_of_ae hwcap)
    _ = 1 / 2 := by rw [setIntegral_const, smul_eq_mul, defaultEvent_mass]; norm_num

/-- A bound strictly below one half misses a feasible stress probability of default.
The entire stress expectation is dominated by the same capital functional. -/
theorem defaultStress_exceeds {b : ℝ} (hb : b < 1 / 2) :
    ∃ Q : Measure ℝ, IsProbabilityMeasure Q ∧ Q ≪ physicalLaw ∧
      b < Q.real defaultEvent ∧ ∀ X : Lp ℝ ∞ physicalLaw, (∫ x, X x ∂Q) ≤ capital X := by
  obtain ⟨hm, hc, hs, ha⟩ :=
    (expectedShortfall_isCoherentRiskMeasure (P := physicalLaw) half_interior).on_bounded_losses
  obtain ⟨S, hS, hrep⟩ := delbaen_representation capital
    (fun X Y h ↦ hm ((Lp.coeFn_le X Y).mp h)) hc hs ha
    (expectedShortfall_hasFatouProperty half_interior)
  obtain ⟨_, ⟨Q, hQ, rfl⟩, hgt, _⟩ :=
    (hrep defaultLoss).exists_between (defaultLoss_capital.symm ▸ hb)
  have hexpect : (∫ x, defaultLoss x ∂Q) = Q.real defaultEvent :=
    (integral_congr_ae ((hS Q hQ).2.ae_le indicatorConstLp_coeFn)).trans
      (integral_indicator_one defaultEvent_measurable)
  exact ⟨Q, (hS Q hQ).1, (hS Q hQ).2, hexpect ▸ hgt, fun X ↦ (hrep X).1 ⟨Q, hQ, rfl⟩⟩

/-- The larger of the physical expected loss and the expected loss conditional on default. -/
noncomputable def twoLawCapital (X : Lp ℝ ∞ physicalLaw) : ℝ :=
  max (∫ x, X x ∂physicalLaw) (∫ x, X x ∂(cond physicalLaw defaultEvent))

/-- The two-scenario capital cannot jump up at a bounded almost-sure limit of loan losses. -/
theorem twoLawCapital_boundedLimit (X : ℕ → Lp ℝ ∞ physicalLaw) (Y : Lp ℝ ∞ physicalLaw)
    (hb : ∃ C, ∀ n, ‖X n‖ ≤ C)
    (ht : ∀ᵐ x ∂physicalLaw, Tendsto (fun n ↦ X n x) atTop (𝓝 (Y x))) :
    twoLawCapital Y ≤ liminf (fun n ↦ twoLawCapital (X n)) atTop := by
  let Q := cond physicalLaw defaultEvent
  have hQ : IsProbabilityMeasure Q :=
    cond_isProbabilityMeasure fun h ↦ by
      have hmass := defaultEvent_mass
      simp [measureReal_def, h] at hmass
  have hS (R : Measure ℝ) (hR : R ∈ ({physicalLaw, Q} : Set (Measure ℝ))) :
      IsProbabilityMeasure R ∧ R ≪ physicalLaw := by
    rcases hR with (rfl | rfl)
    · exact ⟨inferInstance, Measure.AbsolutelyContinuous.rfl⟩
    · exact ⟨hQ, cond_absolutelyContinuous⟩
  have hr (Z : Lp ℝ ∞ physicalLaw) :
      IsLUB ((fun R : Measure ℝ ↦ ∫ x, Z x ∂R) '' ({physicalLaw, Q} : Set (Measure ℝ)))
        (twoLawCapital Z) := by
    rw [Set.image_pair]
    exact isLUB_pair
  exact hasFatouProperty_of_isLUB_probabilities hS hr X Y hb ht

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

private theorem evaluate {p : Unit → Prop} (h : ∀ᵐ u ∂(Measure.dirac ()), p u) : p () := by
  simpa only [ae_dirac_eq, eventually_pure] using h

/-- On a one-state physical law the coherent risk is the certain loss itself.
The representation supplies a stress law that beats every strictly smaller capital level. -/
theorem certainLoss_stress_exceeds (X : Lp ℝ ∞ (Measure.dirac ())) {b : ℝ} (hb : b < X ()) :
    ∃ Q : Measure Unit, IsProbabilityMeasure Q ∧ Q ≪ Measure.dirac () ∧
      b < ∫ u, X u ∂Q := by
  let P : Measure Unit := Measure.dirac ()
  let ρ : Lp ℝ ∞ P → ℝ := fun Y ↦ Y ()
  have hcash (Y : Lp ℝ ∞ P) (m : ℝ) : ρ (Y + Lp.const ∞ P m) = ρ Y + m :=
    (evaluate (Lp.coeFn_add Y (Lp.const ∞ P m))).trans
      (congrArg (Y () + ·) (evaluate (Lp.coeFn_const ∞ P m)))
  have hFatou : HasFatouProperty ρ :=
    fun _ _ _ ht ↦ (evaluate ht).liminf_eq.ge
  obtain ⟨S, hS, hrep⟩ := delbaen_representation ρ (fun _ _ h ↦ evaluate h) hcash
    (fun Y c _ ↦ evaluate (Lp.coeFn_smul c Y))
    (fun Y Z ↦ (evaluate (Lp.coeFn_add Y Z)).le) hFatou
  obtain ⟨_, ⟨Q, hQ, rfl⟩, hgt, _⟩ := (hrep X).exists_between hb
  exact ⟨Q, (hS Q hQ).1, (hS Q hQ).2, hgt⟩

end MathFinLib.Examples.DelbaenStress
