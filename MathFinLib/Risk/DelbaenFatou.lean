/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Probability.Analysis.AtomlessEvents
public import MathFinLib.Risk.Delbaen
public import MathFinLib.Risk.WorstCaseRisk
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.EssSup

import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Characterisations of the Fatou property of convex and coherent risk measures

Let `ρ` be a convex risk measure of essentially bounded losses on a probability space. The
Fatou property along bounded almost surely convergent sequences, the same inequality along
bounded sequences converging in probability, continuity along losses increasing to their limit,
weak-star lower semicontinuity, weak-star closedness of the acceptance set, representation by some
penalty on the absolutely continuous probabilities, and representation by the least penalty are
equivalent. For a coherent `ρ` they are also equivalent to representation by the expectations under
a family of absolutely continuous probabilities, and to representation by a convex, `L¹`-closed
family of densities.

The first three are equivalent for every monotone `ρ`, with no use of convexity: a subsequence
converging almost surely handles convergence in probability, and the running tail infima
`inf_{k ≥ n} X_k` increase to an almost sure limit.

Losses are signed as losses. In the notation of positions and monetary utilities,
`φ(X) = -ρ(-X)`, so continuity of `ρ` along increasing losses is continuity of `φ` along
positions decreasing to their limit.

Continuity along *decreasing* losses is a different matter. For a coherent `ρ` it implies the
Fatou property (monotonicity, subadditivity and `ρ 0 = 0` are enough), and the converse fails:
the essential supremum is coherent and has the Fatou property, and on an atomless space it is
not continuous along indicators of events shrinking to a null set. Continuity along decreasing
losses corresponds in the literature to weak compactness of the representing set of densities;
that correspondence is not proved here.

## Main definitions

* `essSupLoss`: the essential supremum of a bounded loss, the worst-case loss on any probability
  space that ignores null events. `worstCase` is the measure-free maximum over finitely many
  states, and is the one to use for the finite-state superhedging results. The essential supremum
  is defined here on `L∞` only, since an integrable loss can have no finite essential upper bound.

## Main results

* `tfae_hasFatouProperty_of_convex`: the seven equivalent conditions for a convex risk measure.
* `Lp.le_of_monotone_of_ae_tendsto`: a monotone almost everywhere convergent sequence in `Lᵖ`
  lies below its limit.
* `HasFatouProperty.le_liminf_of_tendstoInMeasure`: the Fatou inequality under convergence in
  probability.
* `HasFatouProperty.tendsto_of_monotone`: continuity along increasing losses.
* `hasFatouProperty_of_tendsto_of_monotone`: the converse.
* `tfae_hasFatouProperty`: the six equivalent conditions for a coherent risk measure.
* `hasFatouProperty_of_tendsto_of_antitone`: continuity along decreasing losses implies the
  Fatou property of a monotone subadditive risk measure with `ρ 0 = 0`.
* `essSupLoss_fatou_not_continuousFromAbove`: on an atomless space the essential supremum is
  coherent, has the Fatou property and is not continuous from above.
* `essSupLoss_isCoherent`, `hasFatouProperty_essSupLoss`, `exists_antitone_essSupLoss_eq_one`:
  its three ingredients.
* `essSupLoss_eq_worstCase`: on finitely many states of positive mass the essential supremum is
  the worst-case loss.

## References

* [F. Delbaen, *Coherent Risk Measures on General Probability Spaces*][Delbaen2002], Theorem 3.2.
* [F. Delbaen, *Monetary Utility Functions*][Delbaen2011], Chapter 2.
* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete
  Time*][FollmerSchied], Theorem 4.33.

## Tags

convex risk measure, coherent risk measure, Fatou property, convergence in probability,
continuity from below, continuity from above, essential supremum, dual representation, MSC 46E30,
MSC 91G70, JEL G32
-/

@[expose] public section

namespace MeasureTheory

open Filter
open scoped ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- A monotone sequence in `Lᵖ` converging almost everywhere lies below its limit. -/
theorem Lp.le_of_monotone_of_ae_tendsto {p : ℝ≥0∞} {X : ℕ → Lp ℝ p P} {Y : Lp ℝ p P}
    (hX : Monotone X) (ht : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 (Y ω))) (n : ℕ) :
    X n ≤ Y := by
  have hmono : ∀ᵐ ω ∂P, Monotone fun n ↦ X n ω := by
    have h : ∀ᵐ ω ∂P, ∀ m, X m ω ≤ X (m + 1) ω :=
      ae_all_iff.mpr fun m ↦ (Lp.coeFn_le _ _).mpr (hX m.le_succ)
    exact h.mono fun _ hω ↦ monotone_nat_of_le_succ hω
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [ht, hmono] with ω hω hm
  exact hm.ge_of_tendsto hω n

end MeasureTheory

namespace MathFinLib

open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ρ : Lp ℝ ∞ P → ℝ}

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
  have hXY : ∀ n, X n ≤ Y := Lp.le_of_monotone_of_ae_tendsto hX ht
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

/-- **The characterisations of the Fatou property** for a convex risk measure on bounded losses
(compare Föllmer and Schied, Theorem 4.33, for positions): along almost surely convergent
sequences, along sequences converging in probability, continuity along increasing losses (for
positions, continuity from above), lower semicontinuity for the weak-star topology, weak-star
closedness of the acceptance set, representation by some penalty on the absolutely continuous
probabilities, and representation by the least penalty. -/
theorem tfae_hasFatouProperty_of_convex [IsProbabilityMeasure P] (hρ : IsConvexOnBoundedLosses ρ) :
    [HasFatouProperty ρ,
      ∀ (X : ℕ → Lp ℝ ∞ P) (Y : Lp ℝ ∞ P), (∃ C, ∀ n, ‖X n‖ ≤ C) →
        TendstoInMeasure P (fun n ↦ (X n : Ω → ℝ)) atTop Y →
        ρ Y ≤ liminf (fun n ↦ ρ (X n)) atTop,
      ∀ (X : ℕ → Lp ℝ ∞ P) (Y : Lp ℝ ∞ P), Monotone X →
        (∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 (Y ω))) →
        Tendsto (fun n ↦ ρ (X n)) atTop (𝓝 (ρ Y)),
      @LowerSemicontinuous (WeakBilin (Lp.integralPairing P)) _ _ _ ρ,
      Lp.weakStarClosure {X | ρ X ≤ 0} = {X | ρ X ≤ 0},
      ∃ α, IsRepresentedByPenalty ρ α,
      IsRepresentedByPenalty ρ (leastPenalty ρ)].TFAE := by
  tfae_have 1 → 2 := fun h _ _ hb ht ↦ h.le_liminf_of_tendstoInMeasure hρ.mono hb ht
  tfae_have 2 → 1 := fun h X Y hb ht ↦ h X Y hb <| tendstoInMeasure_of_tendsto_ae
    (fun n ↦ (Lp.stronglyMeasurable (X n)).aestronglyMeasurable) ht
  tfae_have 1 → 3 := fun h _ _ hX ht ↦ h.tendsto_of_monotone hρ.mono hX ht
  tfae_have 3 → 1 := hasFatouProperty_of_tendsto_of_monotone hρ.mono
  tfae_have 1 → 4 := fun h ↦ (lowerSemicontinuous_iff_isClosed_preimage
    (α := WeakBilin (Lp.integralPairing P))).2 fun c ↦ by
      have hc := weakStarClosure_sublevel_eq_of_fatou hρ.mono h (c := c)
        (by simpa using hρ.convexOn.convex_le c)
      exact closure_eq_iff_isClosed.1 hc
  tfae_have 4 → 5 := fun h ↦ (((lowerSemicontinuous_iff_isClosed_preimage
    (α := WeakBilin (Lp.integralPairing P))).1 h) 0).closure_eq
  tfae_have 5 → 7 := hρ.isRepresentedByPenalty_of_weakStarClosure_eq
  tfae_have 7 → 6 := fun h ↦ ⟨_, h⟩
  tfae_have 6 → 1 := fun ⟨_, h⟩ ↦ h.hasFatouProperty
  tfae_finish

/-- **The characterisations of the Fatou property** for a coherent risk measure on bounded
losses: along almost surely convergent sequences, along sequences converging in probability,
continuity from below, weak-star closedness of the acceptance cone, representation by
absolutely continuous probabilities, and representation by a convex `L¹`-closed family of
densities. -/
theorem tfae_hasFatouProperty [IsProbabilityMeasure P] (hρ : IsCoherentOnBoundedLosses ρ) :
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
  have h := tfae_hasFatouProperty_of_convex hρ.isConvexOnBoundedLosses
  tfae_have 1 ↔ 2 := h.out 1 2
  tfae_have 1 ↔ 3 := h.out 1 3
  tfae_have 1 ↔ 4 := h.out 1 5
  tfae_have 1 ↔ 5 := fatou_iff_exists_probability_representation hρ
  tfae_have 1 → 6 := fun h ↦ ⟨riskRepresentingDensities ρ, convex_riskRepresentingDensities ρ,
    isClosed_riskRepresentingDensities ρ, fun _ hz ↦ ⟨hz.1, hz.2.1⟩,
    delbaen_density_representation hρ h⟩
  tfae_have 6 → 5 := fun ⟨_, _, _, hD, hρ⟩ ↦ exists_probabilities_of_isLUB_densities hD hρ
  tfae_finish

/-- A monotone subadditive risk measure with `ρ 0 = 0`, in particular a coherent one, that is
continuous along losses decreasing to their limit has the Fatou property. The converse fails,
see `essSupLoss_fatou_not_continuousFromAbove`. -/
theorem hasFatouProperty_of_tendsto_of_antitone [IsFiniteMeasure P] (mono : Monotone ρ)
    (zero : ρ 0 = 0) (add_le : ∀ X Y : Lp ℝ ∞ P, ρ (X + Y) ≤ ρ X + ρ Y)
    (cont : ∀ (X : ℕ → Lp ℝ ∞ P) (Y : Lp ℝ ∞ P), Antitone X →
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 (Y ω))) →
      Tendsto (fun n ↦ ρ (X n)) atTop (𝓝 (ρ Y))) :
    HasFatouProperty ρ := by
  refine hasFatouProperty_of_tendsto_of_monotone mono fun X Y hX ht ↦ ?_
  -- the shortfalls `Y - X n` decrease to zero
  have hW : Antitone fun n ↦ Y - X n := fun _ _ h ↦ sub_le_sub_left (hX h) Y
  have hWt : ∀ᵐ ω ∂P, Tendsto (fun n ↦ (Y - X n : Lp ℝ ∞ P) ω) atTop
      (𝓝 ((0 : Lp ℝ ∞ P) ω)) := by
    filter_upwards [ht, ae_all_iff.mpr fun n ↦ Lp.coeFn_sub Y (X n),
      Lp.coeFn_zero ℝ ∞ P] with ω hω he h0
    simp only [he, h0, Pi.sub_apply, Pi.zero_apply]
    simpa using (tendsto_const_nhds (x := Y ω)).sub hω
  have h0 := cont _ 0 hW hWt
  rw [zero] at h0
  have hXY : ∀ n, X n ≤ Y := Lp.le_of_monotone_of_ae_tendsto hX ht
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
theorem essSupLoss_isCoherent : IsCoherentOnBoundedLosses (essSupLoss P) := by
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
  obtain ⟨a, b, hab⟩ := exists_mem_Icc_of_monotone essSupLoss_isCoherent.mono hb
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
  · simpa using essSupLoss_isCoherent.const_mul (0 : Lp ℝ ∞ P) 0 le_rfl

/-- **The essential supremum separates the two continuity properties.** On an atomless
probability space, in the sense that every event of positive probability splits into two of
positive probability, the essential supremum is a coherent risk measure with the Fatou
property, and some bounded losses decrease to zero without their essential supremum tending to
that of zero. -/
theorem essSupLoss_fatou_not_continuousFromAbove
    (atomless : ∀ B : Set Ω, MeasurableSet B → P B ≠ 0 →
      ∃ C ⊆ B, MeasurableSet C ∧ P C ≠ 0 ∧ P (B \ C) ≠ 0) :
    IsCoherentOnBoundedLosses (essSupLoss P) ∧ HasFatouProperty (essSupLoss P) ∧
      ∃ X : ℕ → Lp ℝ ∞ P, Antitone X ∧
        (∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 ((0 : Lp ℝ ∞ P) ω))) ∧
        ¬ Tendsto (fun n ↦ essSupLoss P (X n)) atTop (𝓝 (essSupLoss P 0)) := by
  obtain ⟨A, hA, hanti, hpos, hnull⟩ := exists_antitone_events_of_atomless atomless
  obtain ⟨X, -, hX, hlim, hone, hzero⟩ := exists_antitone_essSupLoss_eq_one hA hanti hpos hnull
  refine ⟨essSupLoss_isCoherent, hasFatouProperty_essSupLoss, X, hX, hlim, fun h ↦ ?_⟩
  simp only [hone, hzero] at h
  exact one_ne_zero (tendsto_const_nhds_iff.mp h)

omit [IsProbabilityMeasure P] in
/-- On finitely many states, each of positive probability, the essential supremum is the
worst-case loss. -/
theorem essSupLoss_eq_worstCase {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι]
    {P : Measure ι} [IsProbabilityMeasure P] (hP : ∀ i, P {i} ≠ 0) (X : Lp ℝ ∞ P) :
    essSupLoss P X = worstCase (X : ι → ℝ) := by
  refine le_antisymm (essSupLoss_le_iff.mpr (.of_forall (le_worstCase _))) (worstCase_le ?_)
  exact (ae_iff_forall_of_singleton_ne_zero hP).mp (ae_le_essSupLoss X)

end MathFinLib
