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

A second loan loses a further `2⁻ᵏ` when the factor falls at or below `4⁻⁽ᵏ⁺¹⁾`, for every `k`.
Continuity from below gives its capital, `4/7`, as the limit of the capital of the first `n`
layers, and the first `n` layers fall short of it by `(4/7) 8⁻ⁿ`. Losses that are one on
`[0, 1/(n+1)]` and zero elsewhere decrease to zero: their expected shortfall tends to zero while
their essential supremum stays one, so the worst-case measure is not continuous from above.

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

private noncomputable def defaultStress (x : ℝ) : ℝ :=
  2 * defaultEvent.indicator (1 : ℝ → ℝ) x +
    (2 / 3) * defaultEventᶜ.indicator (1 : ℝ → ℝ) x

private theorem defaultStress_nonneg_cap (x : ℝ) :
    0 ≤ defaultStress x ∧ defaultStress x ≤ (1 - (1 / 2 : ℝ))⁻¹ := by
  by_cases hx : x ∈ defaultEvent <;> norm_num [defaultStress, hx]

private theorem exists_defaultStress_density :
    ∃ z ∈ riskRepresentingDensities capital, z =ᵐ[physicalLaw] defaultStress := by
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
  refine ⟨z, ?_, hz⟩
  unfold capital
  rw [riskRepresentingDensities_expectedShortfall half_interior]
  refine ⟨(Lp.coeFn_nonneg z).mp ?_, (integral_congr_ae hz).trans hmass, ?_⟩
  · exact hz.mono fun x hx ↦ hx.symm ▸ (defaultStress_nonneg_cap x).1
  · exact hz.mono fun x hx ↦ hx.symm ▸ (defaultStress_nonneg_cap x).2

/-- A nonnegative loss that occurs only in default carries capital equal to twice its expected
value: the stress density of two on default attains the largest value the cap allows. -/
theorem capital_of_default_supported (X : Lp ℝ ∞ physicalLaw)
    (h0 : ∀ᵐ x ∂physicalLaw, 0 ≤ X x)
    (hsupp : ∀ᵐ x ∂physicalLaw, x ∉ defaultEvent → X x = 0) :
    capital X = 2 * ∫ x, X x ∂physicalLaw := by
  obtain ⟨z, hz, hzd⟩ := exists_defaultStress_density
  obtain ⟨w, hw, hwexp⟩ :=
    (isGreatest_expectedShortfall_riskRepresentingDensities X half_interior).1
  have hlow : Lp.integralPairing physicalLaw X z = 2 * ∫ x, X x ∂physicalLaw := by
    rw [Lp.integralPairing_apply, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hzd, hsupp] with x hx hs
    by_cases hd : x ∈ defaultEvent
    · rw [hx]
      simp [defaultStress, hd, mul_comm]
    · simp [hs hd]
  refine le_antisymm ?_ (hlow ▸ hz.2.2 X)
  have hwcap := (riskRepresentingDensities_expectedShortfall half_interior |>.le hw).2.2
  change Lp.integralPairing physicalLaw X w = _ at hwexp
  change expectedShortfall X physicalLaw (1 / 2) ≤ _
  rw [← hwexp, Lp.integralPairing_apply, ← integral_const_mul]
  have hX : Integrable (X : ℝ → ℝ) physicalLaw :=
    (Lp.memLp X).integrable_of_ac_top Measure.AbsolutelyContinuous.rfl
  refine integral_mono_ae ((Lp.memLp X).integrable_mul (Lp.memLp w)) (hX.const_mul 2) ?_
  filter_upwards [hwcap, h0] with x hx hx0
  norm_num at hx
  exact (mul_le_mul_of_nonneg_left hx hx0).trans_eq (mul_comm _ _)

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
  obtain ⟨hm, hc, hs, ha⟩ :=
    (expectedShortfall_isCoherentRiskMeasure (P := physicalLaw) half_interior).on_bounded_losses
  obtain ⟨S, hS, hrep⟩ := delbaen_representation capital
    (fun X Y h ↦ hm ((Lp.coeFn_le X Y).mp h)) hc hs ha
    (expectedShortfall_hasFatouProperty half_interior)
  obtain ⟨_, ⟨Q, hQ, rfl⟩, hgt, _⟩ :=
    (hrep defaultLoss).exists_between (defaultLoss_capital.symm ▸ hb)
  have hexpect : (∫ x, defaultLoss x ∂Q) = Q.real defaultEvent :=
    (integral_congr_ae ((hS Q hQ).2.ae_le defaultLoss_coe)).trans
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
