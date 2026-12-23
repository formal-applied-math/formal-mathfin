/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Risk.Delbaen
public import MathFinLib.Risk.WorstCaseRisk
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.EssSup

import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Characterisations of the Fatou property of a coherent risk measure

Let `ρ` be a coherent risk measure of essentially bounded losses on a probability space. The
Fatou property along bounded almost surely convergent sequences, the same inequality along
bounded sequences converging in probability, continuity along losses increasing to their limit,
weak-star closedness of the acceptance cone, representation by absolutely continuous
probabilities, and representation by a convex, `L¹`-closed family of densities are equivalent.

The first three are equivalent for every monotone `ρ`, with no use of coherence: a subsequence
converging almost surely handles convergence in probability, and the running tail infima
`inf_{k ≥ n} X_k` increase to an almost sure limit.

Losses are signed as losses. In the notation of positions and monetary utilities,
`φ(X) = -ρ(-X)`, so continuity of `ρ` along increasing losses is continuity of `φ` along
positions decreasing to their limit.

Continuity along *decreasing* losses is a different matter. For a coherent `ρ` it implies the
Fatou property, and the converse fails: the essential supremum is coherent and has the Fatou
property, and on an atomless space it is not continuous along indicators of events shrinking to
a null set. Continuity along decreasing losses corresponds in the literature to weak
compactness of the representing set of densities; that correspondence is not proved here.

## Main definitions

* `essSupLoss`: the essential supremum of a bounded loss, the worst-case loss on any probability
  space that ignores null events. `worstCase` is the measure-free maximum over finitely many
  states, and is the one to use for the finite-state superhedging results. The essential supremum
  is defined here on `L∞` only, since an integrable loss can have no finite essential upper bound.

## Main results

* `HasFatouProperty.le_liminf_of_tendstoInMeasure`: the Fatou inequality under convergence in
  probability.
* `HasFatouProperty.tendsto_of_monotone`: continuity along increasing losses.
* `hasFatouProperty_of_tendsto_of_monotone`: the converse.
* `tfae_hasFatouProperty`: the six equivalent conditions.
* `hasFatouProperty_of_tendsto_of_antitone`: continuity along decreasing losses implies the
  Fatou property of a coherent risk measure.
* `essSupLoss_isCoherent`, `hasFatouProperty_essSupLoss`,
  `exists_antitone_essSupLoss_eq_one`, `exists_antitone_events_of_atomless`: the essential
  supremum separates the two continuity properties.
* `essSupLoss_eq_worstCase`: on finitely many states of positive mass the essential supremum is
  the worst-case loss.

## References

* [F. Delbaen, *Coherent Risk Measures on General Probability Spaces*][Delbaen2002], Theorem 3.2.
* [F. Delbaen, *Monetary Utility Functions*][Delbaen2011], Chapter 2.

## Tags

coherent risk measure, Fatou property, convergence in probability, continuity from below,
continuity from above, essential supremum, dual representation, MSC 46E30, MSC 91G70, JEL G32
-/

@[expose] public section

namespace MeasureTheory

open scoped ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- A bounded random variable of norm at most `C` lies between the constants `-C` and `C`. -/
theorem Lp.mem_Icc_const_of_norm_le [IsFiniteMeasure P] {X : Lp ℝ ∞ P} {C : ℝ} (h : ‖X‖ ≤ C) :
    X ∈ Set.Icc (Lp.const ∞ P (-C)) (Lp.const ∞ P C) := by
  have hX : ∀ᵐ ω ∂P, |X ω| ≤ C := (Lp.ae_le_norm_top X).mono fun _ hω ↦ hω.trans h
  constructor <;> apply (Lp.coeFn_le _ _).mp
  · filter_upwards [hX, Lp.coeFn_const ∞ P (-C)] with ω hω hc
    rw [hc]
    exact (abs_le.mp hω).1
  · filter_upwards [hX, Lp.coeFn_const ∞ P C] with ω hω hc
    rw [hc]
    exact (abs_le.mp hω).2

end MeasureTheory

namespace MathFinLib

open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ρ : Lp ℝ ∞ P → ℝ}

/-- A monotone functional is bounded along a uniformly bounded sequence. -/
theorem exists_mem_Icc_of_monotone [IsFiniteMeasure P] (mono : Monotone ρ)
    {X : ℕ → Lp ℝ ∞ P} (hb : ∃ C, ∀ n, ‖X n‖ ≤ C) :
    ∃ a b : ℝ, ∀ n, ρ (X n) ∈ Icc a b := by
  obtain ⟨C, hC⟩ := hb
  exact ⟨_, _, fun n ↦ ⟨mono (Lp.mem_Icc_const_of_norm_le (hC n)).1,
    mono (Lp.mem_Icc_const_of_norm_le (hC n)).2⟩⟩

/-- **Fatou under convergence in probability.** A monotone risk measure with the Fatou property
along almost surely convergent sequences has it along bounded sequences converging in
probability. -/
theorem HasFatouProperty.le_liminf_of_tendstoInMeasure [IsFiniteMeasure P]
    (fatou : HasFatouProperty ρ) (mono : Monotone ρ) {X : ℕ → Lp ℝ ∞ P} {Y : Lp ℝ ∞ P}
    (hb : ∃ C, ∀ n, ‖X n‖ ≤ C) (ht : TendstoInMeasure P (fun n ↦ (X n : Ω → ℝ)) atTop Y) :
    ρ Y ≤ liminf (fun n ↦ ρ (X n)) atTop := by
  obtain ⟨a, b, hab⟩ := exists_mem_Icc_of_monotone mono hb
  obtain ⟨ns, hns, hat⟩ := exists_seq_tendsto_liminf (f := atTop) (u := fun n ↦ ρ (X n))
    (isCoboundedUnder_ge_of_le atTop fun n ↦ (hab n).2)
    (isBoundedUnder_of ⟨a, fun n ↦ (hab n).1⟩)
  have hsub : TendstoInMeasure P (fun k ↦ (X (ns k) : Ω → ℝ)) atTop Y :=
    fun ε hε ↦ (ht ε hε).comp hat
  obtain ⟨ms, hms, hae⟩ := hsub.exists_seq_tendsto_ae
  have hlim := hns.comp hms.tendsto_atTop
  exact (fatou _ Y (hb.imp fun _ h k ↦ h (ns (ms k))) hae).trans_eq hlim.liminf_eq

/-- **Continuity from below.** A monotone risk measure with the Fatou property is continuous
along losses increasing to their limit almost surely. -/
theorem HasFatouProperty.tendsto_of_monotone [IsFiniteMeasure P] (fatou : HasFatouProperty ρ)
    (mono : Monotone ρ) {X : ℕ → Lp ℝ ∞ P} {Y : Lp ℝ ∞ P} (hX : Monotone X)
    (ht : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 (Y ω))) :
    Tendsto (fun n ↦ ρ (X n)) atTop (𝓝 (ρ Y)) := by
  have hXY (n : ℕ) : X n ≤ Y := by
    apply (Lp.coeFn_le _ _).mp
    have hstep : ∀ᵐ ω ∂P, ∀ m, n ≤ m → X n ω ≤ X m ω :=
      ae_all_iff.mpr fun m ↦ by
        by_cases h : n ≤ m
        · exact ((Lp.coeFn_le _ _).mpr (hX h)).mono fun _ hω _ ↦ hω
        · exact .of_forall fun _ h' ↦ (h h').elim
    filter_upwards [ht, hstep] with ω hω hmono
    exact ge_of_tendsto hω ((eventually_ge_atTop n).mono hmono)
  have hbdd : ∃ C, ∀ n, ‖X n‖ ≤ C := by
    refine ⟨max ‖X 0‖ ‖Y‖, fun n ↦ (Lp.norm_le_of_ae_bound (C := max ‖X 0‖ ‖Y‖)
      (le_max_of_le_left (norm_nonneg _)) ?_).trans_eq (by simp)⟩
    filter_upwards [(Lp.coeFn_le _ _).mpr (hX (Nat.zero_le n)), (Lp.coeFn_le _ _).mpr (hXY n),
      Lp.ae_le_norm_top (X 0), Lp.ae_le_norm_top Y] with ω h0 hY hn0 hnY
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(neg_le_neg (le_max_left _ _)).trans ((abs_le.mp hn0).1.trans h0),
      hY.trans ((abs_le.mp hnY).2.trans (le_max_right _ _))⟩
  have hm : Monotone fun n ↦ ρ (X n) := mono.comp hX
  have hb : BddAbove (range fun n ↦ ρ (X n)) := ⟨ρ Y, forall_mem_range.mpr fun n ↦ mono (hXY n)⟩
  have hsup := tendsto_atTop_ciSup hm hb
  rwa [le_antisymm ((fatou X Y hbdd ht).trans_eq hsup.liminf_eq)
    (ciSup_le fun n ↦ mono (hXY n))]

/-- **Continuity from below gives the Fatou property.** The tail infima of a bounded almost
surely convergent sequence increase to its limit and lie below the sequence. -/
theorem hasFatouProperty_of_tendsto_of_monotone [IsFiniteMeasure P] (mono : Monotone ρ)
    (cont : ∀ (X : ℕ → Lp ℝ ∞ P) (Y : Lp ℝ ∞ P), Monotone X →
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 (Y ω))) →
      Tendsto (fun n ↦ ρ (X n)) atTop (𝓝 (ρ Y))) :
    HasFatouProperty ρ := by
  intro X Y hb ht
  obtain ⟨a, b, hab⟩ := exists_mem_Icc_of_monotone mono hb
  obtain ⟨C, hC⟩ := hb
  have hbound : ∀ᵐ ω ∂P, ∀ n, |X n ω| ≤ C :=
    ae_all_iff.mpr fun n ↦ (Lp.ae_le_norm_top (X n)).mono fun _ h ↦ h.trans (hC n)
  let f (n : ℕ) (ω : Ω) : ℝ := ⨅ k, X (n + k) ω
  have hbdd (ω : Ω) (hω : ∀ n, |X n ω| ≤ C) (n : ℕ) : BddBelow (range fun k ↦ X (n + k) ω) :=
    ⟨-C, forall_mem_range.mpr fun k ↦ (abs_le.mp (hω _)).1⟩
  have hf (n : ℕ) : MemLp (f n) ∞ P := by
    refine memLp_top_of_bound (Measurable.iInf fun k ↦
      (Lp.stronglyMeasurable (X (n + k))).measurable).aestronglyMeasurable C ?_
    filter_upwards [hbound] with ω hω
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_ciInf fun k ↦ (abs_le.mp (hω _)).1,
      (ciInf_le (hbdd ω hω n) 0).trans (abs_le.mp (hω _)).2⟩
  let Z (n : ℕ) : Lp ℝ ∞ P := (hf n).toLp (f n)
  have hZ : ∀ᵐ ω ∂P, ∀ n, Z n ω = f n ω := ae_all_iff.mpr fun n ↦ (hf n).coeFn_toLp
  have hZX (n : ℕ) : Z n ≤ X n := by
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [hbound, hZ] with ω hω hz
    rw [hz]
    exact ciInf_le (hbdd ω hω n) 0
  have hZmono : Monotone Z := monotone_nat_of_le_succ fun n ↦ by
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [hbound, hZ] with ω hω hz
    rw [hz, hz]
    refine le_ciInf fun k ↦ ?_
    rw [Nat.add_right_comm]
    exact ciInf_le (hbdd ω hω n) (k + 1)
  have hZt : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Z n ω) atTop (𝓝 (Y ω)) := by
    filter_upwards [hbound, hZ, ht] with ω hω hz hlim
    simp only [hz]
    refine tendsto_order.mpr ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
    · obtain ⟨d, hcd, hd⟩ := exists_between hc
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually_const_le hd)
      filter_upwards [eventually_ge_atTop N] with n hn
      exact hcd.trans_le (le_ciInf fun k ↦ hN _ (hn.trans (Nat.le_add_right n k)))
    · filter_upwards [hlim.eventually_lt_const hc] with n hn
      exact (ciInf_le (hbdd ω hω n) 0).trans_lt hn
  have h := cont Z Y hZmono hZt
  rw [← h.liminf_eq]
  exact liminf_le_liminf (.of_forall fun n ↦ mono (hZX n)) h.isBoundedUnder_ge
    (isCoboundedUnder_ge_of_le atTop fun n ↦ (hab n).2)

/-- **The characterisations of the Fatou property** for a coherent risk measure on bounded
losses: along almost surely convergent sequences, along sequences converging in probability,
continuity from below, weak-star closedness of the acceptance cone, representation by
absolutely continuous probabilities, and representation by a convex `L¹`-closed family of
densities. -/
theorem tfae_hasFatouProperty [IsProbabilityMeasure P] (mono : Monotone ρ)
    (add_const : ∀ (X : Lp ℝ ∞ P) (m : ℝ), ρ (X + Lp.const ∞ P m) = ρ X + m)
    (smul_nonneg : ∀ (X : Lp ℝ ∞ P) (c : ℝ), 0 ≤ c → ρ (c • X) = c * ρ X)
    (add_le : ∀ X Y : Lp ℝ ∞ P, ρ (X + Y) ≤ ρ X + ρ Y) :
    [HasFatouProperty ρ,
      ∀ (X : ℕ → Lp ℝ ∞ P) (Y : Lp ℝ ∞ P), (∃ C, ∀ n, ‖X n‖ ≤ C) →
        TendstoInMeasure P (fun n ↦ (X n : Ω → ℝ)) atTop Y →
        ρ Y ≤ liminf (fun n ↦ ρ (X n)) atTop,
      ∀ (X : ℕ → Lp ℝ ∞ P) (Y : Lp ℝ ∞ P), Monotone X →
        (∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 (Y ω))) →
        Tendsto (fun n ↦ ρ (X n)) atTop (𝓝 (ρ Y)),
      Lp.weakStarClosure {X | ρ X ≤ 0} = {X | ρ X ≤ 0},
      ∃ S : Set (Measure Ω), (∀ Q ∈ S, IsProbabilityMeasure Q ∧ Q ≪ P) ∧
        ∀ X : Lp ℝ ∞ P, IsLUB ((fun Q : Measure Ω ↦ ∫ ω, X ω ∂Q) '' S) (ρ X),
      ∃ D : Set (Lp ℝ 1 P), Convex ℝ D ∧ IsClosed D ∧
        (∀ z ∈ D, 0 ≤ z ∧ (∫ ω, z ω ∂P) = 1) ∧
        ∀ X : Lp ℝ ∞ P, IsLUB ((fun z ↦ Lp.integralPairing P X z) '' D) (ρ X)].TFAE := by
  tfae_have 1 → 2 := fun h _ _ hb ht ↦ h.le_liminf_of_tendstoInMeasure mono hb ht
  tfae_have 2 → 1 := fun h X Y hb ht ↦ h X Y hb <| tendstoInMeasure_of_tendsto_ae
    (fun n ↦ (Lp.stronglyMeasurable (X n)).aestronglyMeasurable) ht
  tfae_have 1 → 3 := fun h _ _ hX ht ↦ h.tendsto_of_monotone mono hX ht
  tfae_have 3 → 1 := hasFatouProperty_of_tendsto_of_monotone mono
  tfae_have 1 ↔ 4 := fatou_iff_weakStarClosure_riskAcceptance_eq mono add_const smul_nonneg add_le
  tfae_have 1 ↔ 5 := fatou_iff_exists_probability_representation mono add_const smul_nonneg add_le
  tfae_have 1 → 6 := fun h ↦ ⟨riskRepresentingDensities ρ, convex_riskRepresentingDensities ρ,
    isClosed_riskRepresentingDensities ρ, fun _ hz ↦ ⟨hz.1, hz.2.1⟩,
    delbaen_density_representation mono add_const smul_nonneg add_le h⟩
  tfae_have 6 → 5 := fun ⟨_, _, _, hD, hρ⟩ ↦ exists_probabilities_of_isLUB_densities hD hρ
  tfae_finish

/-- A coherent risk measure continuous along losses decreasing to their limit has the Fatou
property. The converse fails, see `exists_antitone_essSupLoss_eq_one`. -/
theorem hasFatouProperty_of_tendsto_of_antitone [IsFiniteMeasure P] (mono : Monotone ρ)
    (smul_nonneg : ∀ (X : Lp ℝ ∞ P) (c : ℝ), 0 ≤ c → ρ (c • X) = c * ρ X)
    (add_le : ∀ X Y : Lp ℝ ∞ P, ρ (X + Y) ≤ ρ X + ρ Y)
    (cont : ∀ (X : ℕ → Lp ℝ ∞ P) (Y : Lp ℝ ∞ P), Antitone X →
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 (Y ω))) →
      Tendsto (fun n ↦ ρ (X n)) atTop (𝓝 (ρ Y))) :
    HasFatouProperty ρ := by
  refine hasFatouProperty_of_tendsto_of_monotone mono fun X Y hX ht ↦ ?_
  have hzero : ρ 0 = 0 := by simpa using smul_nonneg 0 0 le_rfl
  -- the shortfalls `Y - X n` decrease to zero
  have hW : Antitone fun n ↦ Y - X n := fun _ _ h ↦ sub_le_sub_left (hX h) Y
  have hWt : ∀ᵐ ω ∂P, Tendsto (fun n ↦ (Y - X n : Lp ℝ ∞ P) ω) atTop
      (𝓝 ((0 : Lp ℝ ∞ P) ω)) := by
    filter_upwards [ht, ae_all_iff.mpr fun n ↦ Lp.coeFn_sub Y (X n),
      Lp.coeFn_zero ℝ ∞ P] with ω hω he h0
    simp only [he, h0, Pi.sub_apply, Pi.zero_apply]
    simpa using (tendsto_const_nhds (x := Y ω)).sub hω
  have h0 := cont _ 0 hW hWt
  rw [hzero] at h0
  have hXY (n : ℕ) : X n ≤ Y := by
    have h := (antitone_iff_forall_lt.mp hW)
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [ht, ae_all_iff.mpr fun m ↦ show ∀ᵐ ω ∂P, n ≤ m → X n ω ≤ X m ω by
      by_cases hm : n ≤ m
      · exact ((Lp.coeFn_le _ _).mpr (hX hm)).mono fun _ hω _ ↦ hω
      · exact .of_forall fun _ h' ↦ (hm h').elim] with ω hω hmono
    exact ge_of_tendsto hω ((eventually_ge_atTop n).mono hmono)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun n ↦ ρ Y - ρ (Y - X n)) (by simpa using tendsto_const_nhds.sub h0)
    (tendsto_const_nhds (x := ρ Y)) (fun n ↦ ?_) fun n ↦ mono (hXY n)
  have h := add_le (X n) (Y - X n)
  rw [add_sub_cancel] at h
  linarith

/-! ### The essential supremum -/

/-- The largest loss that is not almost surely excluded. -/
noncomputable def essSupLoss (P : Measure Ω) (X : Lp ℝ ∞ P) : ℝ := essSup (X : Ω → ℝ) P

variable [IsProbabilityMeasure P]

/-- A level dominates the essential supremum exactly when it dominates the loss almost
surely. -/
theorem essSupLoss_le_iff {X : Lp ℝ ∞ P} {c : ℝ} :
    essSupLoss P X ≤ c ↔ ∀ᵐ ω ∂P, X ω ≤ c := by
  have hX : ∀ᵐ ω ∂P, |X ω| ≤ ‖X‖ := Lp.ae_le_norm_top X
  have hu : IsBoundedUnder (· ≤ ·) (ae P) (X : Ω → ℝ) :=
    ⟨‖X‖, eventually_map.mpr (hX.mono fun _ h ↦ (abs_le.mp h).2)⟩
  have hl : IsBoundedUnder (· ≥ ·) (ae P) (X : Ω → ℝ) :=
    ⟨-‖X‖, eventually_map.mpr (hX.mono fun _ h ↦ (abs_le.mp h).1)⟩
  exact ⟨fun h ↦ (ae_le_essSup hu).mono fun _ hω ↦ hω.trans h,
    fun h ↦ essSup_le_of_ae_le c h hl.isCoboundedUnder_le⟩

/-- The loss is almost surely at most its essential supremum. -/
theorem ae_le_essSupLoss (X : Lp ℝ ∞ P) : ∀ᵐ ω ∂P, X ω ≤ essSupLoss P X :=
  essSupLoss_le_iff.mp le_rfl

/-- The essential supremum is coherent on bounded losses. -/
theorem essSupLoss_isCoherent :
    Monotone (essSupLoss P) ∧
      (∀ (X : Lp ℝ ∞ P) (m : ℝ), essSupLoss P (X + Lp.const ∞ P m) = essSupLoss P X + m) ∧
      (∀ (X : Lp ℝ ∞ P) (c : ℝ), 0 ≤ c → essSupLoss P (c • X) = c * essSupLoss P X) ∧
      (∀ X Y : Lp ℝ ∞ P, essSupLoss P (X + Y) ≤ essSupLoss P X + essSupLoss P Y) := by
  have hmono : Monotone (essSupLoss P) := fun X Y h ↦ essSupLoss_le_iff.mpr <| by
    filter_upwards [(Lp.coeFn_le X Y).mpr h, ae_le_essSupLoss Y] with ω h₁ h₂
    exact h₁.trans h₂
  have hadd (X Y : Lp ℝ ∞ P) :
      essSupLoss P (X + Y) ≤ essSupLoss P X + essSupLoss P Y := essSupLoss_le_iff.mpr <| by
    filter_upwards [Lp.coeFn_add X Y, ae_le_essSupLoss X, ae_le_essSupLoss Y] with ω he h₁ h₂
    rw [he]
    exact add_le_add h₁ h₂
  have hconst (m : ℝ) : essSupLoss P (Lp.const ∞ P m) ≤ m :=
    essSupLoss_le_iff.mpr ((Lp.coeFn_const ∞ P m).mono fun _ h ↦ h.le)
  have hsmul (X : Lp ℝ ∞ P) {c : ℝ} (hc : 0 ≤ c) :
      essSupLoss P (c • X) ≤ c * essSupLoss P X := essSupLoss_le_iff.mpr <| by
    filter_upwards [Lp.coeFn_smul c X, ae_le_essSupLoss X] with ω he h
    rw [he]
    exact mul_le_mul_of_nonneg_left h hc
  refine ⟨hmono, fun X m ↦ ?_, fun X c hc ↦ ?_, hadd⟩
  · refine ((hadd _ _).trans (add_le_add le_rfl (hconst m))).antisymm ?_
    have h := (hadd (X + Lp.const ∞ P m) (Lp.const ∞ P (-m))).trans
      (add_le_add le_rfl (hconst (-m)))
    have he : X + Lp.const ∞ P m + Lp.const ∞ P (-m) = X := by
      rw [add_assoc, ← map_add, add_neg_cancel, map_zero, add_zero]
    rw [he] at h
    linarith
  · refine (hsmul X hc).antisymm ?_
    rcases hc.eq_or_lt with rfl | hc'
    · have h0 : essSupLoss P 0 = 0 := by
        refine le_antisymm (by simpa using hconst 0) (le_of_not_gt fun h ↦ ?_)
        obtain ⟨ω, h₁, h₂⟩ := ((ae_le_essSupLoss (0 : Lp ℝ ∞ P)).and
          (Lp.coeFn_zero ℝ ∞ P)).exists
        rw [h₂] at h₁
        exact h.not_ge h₁
      simp [h0]
    · have h := hsmul (c • X) (inv_nonneg.mpr hc)
      rw [inv_smul_smul₀ hc'.ne'] at h
      exact (le_inv_mul_iff₀ hc').mp h

/-- The essential supremum has the Fatou property. -/
theorem hasFatouProperty_essSupLoss : HasFatouProperty (essSupLoss P) := by
  intro X Y hb ht
  obtain ⟨a, b, hab⟩ := exists_mem_Icc_of_monotone essSupLoss_isCoherent.1 hb
  have hco : IsCoboundedUnder (· ≥ ·) atTop fun n ↦ essSupLoss P (X n) :=
    isCoboundedUnder_ge_of_le atTop fun n ↦ (hab n).2
  refine essSupLoss_le_iff.mpr ?_
  filter_upwards [ht, ae_all_iff.mpr fun n ↦ ae_le_essSupLoss (X n)] with ω hω hle
  rw [← hω.liminf_eq]
  exact liminf_le_liminf (.of_forall hle) hω.isBoundedUnder_ge hco

/-- **Failure of continuity from above.** Along indicators of events of positive probability
shrinking to a null set, the losses decrease to zero almost surely while their essential
supremum stays one. -/
theorem exists_antitone_essSupLoss_eq_one {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet (A n))
    (hanti : Antitone A) (hpos : ∀ n, P (A n) ≠ 0) (hnull : P (⋂ n, A n) = 0) :
    ∃ X : ℕ → Lp ℝ ∞ P, (∀ n, X n =ᵐ[P] (A n).indicator 1) ∧ Antitone X ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 ((0 : Lp ℝ ∞ P) ω))) ∧
      (∀ n, essSupLoss P (X n) = 1) ∧ essSupLoss P 0 = 0 := by
  let X (n : ℕ) : Lp ℝ ∞ P := indicatorConstLp ∞ (hA n) (measure_ne_top P (A n)) 1
  have hX : ∀ᵐ ω ∂P, ∀ n, X n ω = (A n).indicator (fun _ ↦ (1 : ℝ)) ω :=
    ae_all_iff.mpr fun n ↦ indicatorConstLp_coeFn
  refine ⟨X, fun _ ↦ indicatorConstLp_coeFn, fun m n h ↦ ?_, ?_, fun n ↦ ?_, ?_⟩
  · apply (Lp.coeFn_le _ _).mp
    filter_upwards [hX] with ω hω
    rw [hω, hω]
    exact indicator_le_indicator_of_subset (hanti h) (fun _ ↦ zero_le_one) ω
  · filter_upwards [hX, Lp.coeFn_zero ℝ ∞ P, measure_eq_zero_iff_ae_notMem.mp hnull]
      with ω hω h0 hmem
    obtain ⟨N, hN⟩ : ∃ N, ω ∉ A N := by simpa using hmem
    simp only [h0, Pi.zero_apply]
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn ↦ ?_)
    exact ((hω n).trans (indicator_of_notMem (fun h ↦ hN (hanti hn h)) _)).symm
  · refine le_antisymm (essSupLoss_le_iff.mpr (hX.mono fun ω hω ↦ ?_)) (le_of_not_gt fun h ↦ ?_)
    · rw [hω]
      exact indicator_le_self' (fun _ _ ↦ zero_le_one) ω
    · refine hpos n (measure_eq_zero_iff_ae_notMem.mpr ?_)
      filter_upwards [hX, ae_le_essSupLoss (X n)] with ω hω hle hmem
      rw [hω, indicator_of_mem hmem] at hle
      exact h.not_ge hle
  · simpa using essSupLoss_isCoherent.2.2.1 (0 : Lp ℝ ∞ P) 0 le_rfl

/-- An atomless probability space, in the sense that every event of positive probability splits
into two of positive probability, has events of positive probability shrinking to a null set. -/
theorem exists_antitone_events_of_atomless
    (h : ∀ B : Set Ω, MeasurableSet B → P B ≠ 0 →
      ∃ C ⊆ B, MeasurableSet C ∧ P C ≠ 0 ∧ P (B \ C) ≠ 0) :
    ∃ A : ℕ → Set Ω, (∀ n, MeasurableSet (A n)) ∧ Antitone A ∧ (∀ n, P (A n) ≠ 0) ∧
      P (⋂ n, A n) = 0 := by
  -- every event of positive probability has a part of positive, at most half, probability
  have half (B : {B : Set Ω // MeasurableSet B ∧ P B ≠ 0}) :
      ∃ C : {B : Set Ω // MeasurableSet B ∧ P B ≠ 0}, C.1 ⊆ B.1 ∧ 2 * P C.1 ≤ P B.1 := by
    obtain ⟨C, hCB, hC, h₁, h₂⟩ := h B.1 B.2.1 B.2.2
    have hsum : P C + P (B.1 \ C) = P B.1 := by
      rw [← measure_inter_add_sdiff B.1 hC, inter_eq_right.mpr hCB]
    rcases le_total (P C) (P (B.1 \ C)) with hle | hle
    · exact ⟨⟨C, hC, h₁⟩, hCB, by rw [two_mul]; exact (add_le_add le_rfl hle).trans_eq hsum⟩
    · exact ⟨⟨B.1 \ C, B.2.1.diff hC, h₂⟩, sdiff_subset,
        by rw [two_mul]; exact (add_le_add hle le_rfl).trans_eq hsum⟩
  choose f hsub hhalf using half
  let A (n : ℕ) := f^[n] ⟨univ, MeasurableSet.univ, by simp⟩
  have hA (n : ℕ) : A (n + 1) = f (A n) := Function.iterate_succ_apply' f n _
  have hmass (n : ℕ) : P (A n).1 ≤ 2⁻¹ ^ n := by
    induction n with
    | zero => simp [A]
    | succ n ih =>
      rw [hA, pow_succ']
      refine le_trans ?_ (mul_le_mul_right ih 2⁻¹)
      rw [mul_comm, ← div_eq_mul_inv,
        ENNReal.le_div_iff_mul_le (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top), mul_comm]
      exact hhalf _
  refine ⟨fun n ↦ (A n).1, fun n ↦ (A n).2.1,
    antitone_nat_of_succ_le fun n ↦ by rw [hA]; exact hsub _, fun n ↦ (A n).2.2, ?_⟩
  refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (2 : ℝ≥0∞)⁻¹ < 1 by norm_num)) fun n ↦ ?_) bot_le
  exact (measure_mono (iInter_subset _ n)).trans (hmass n)

omit [IsProbabilityMeasure P] in
/-- On finitely many states, each of positive probability, the essential supremum is the
worst-case loss. -/
theorem essSupLoss_eq_worstCase {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {P : Measure ι} [IsProbabilityMeasure P]
    (hP : ∀ i, P {i} ≠ 0) (X : Lp ℝ ∞ P) : essSupLoss P X = worstCase (X : ι → ℝ) := by
  refine le_antisymm (essSupLoss_le_iff.mpr (.of_forall (le_worstCase _))) (worstCase_le ?_)
  exact (ae_iff_forall_of_singleton_ne_zero hP).mp (ae_le_essSupLoss X)

end MathFinLib
