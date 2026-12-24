/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import BrownianMotion.StochasticIntegral.Quasimartingale.Basic
public import MathFinLib.Probability.Martingales.Semimartingale.Integral
import MathFinLib.Probability.Analysis.CondExpAgree
import MathFinLib.Probability.Martingales.LocalBracket
import MathFinLib.Probability.Martingales.RightContinuousStopping
import MathFinLib.Probability.Martingales.Semimartingale.BoundedInProbability
import MathFinLib.Probability.Martingales.Semimartingale.DensityProcess
import MathFinLib.Probability.Martingales.Semimartingale.ItoFormulaComplete
import MathFinLib.Probability.Martingales.Semimartingale.LocalSemimartingale
import MathFinLib.Probability.Martingales.Semimartingale.MeanVariation
import MathFinLib.Probability.Martingales.Semimartingale.QuasimartingaleDecomposition

/-!
# The theorem of Bichteler and Dellacherie

Let `P` be a finite measure and let the filtration be right-continuous and complete for `P`. An
adapted càdlàg process `X` is a semimartingale if and only if, for each `T`, the elementary
integrals `∫₀ᵀ V dX` of the simple predictable `V` with deterministic times and `|V| ≤ 1` are
bounded in probability (`IsBoundedInProbability`). The integrators of the library, which have a
control measure on each `[0, T]`, are therefore exactly the semimartingales. What is easy to prove
for integrators then holds for semimartingales.

* **Change of measure.** A semimartingale for `P` is one for every finite `Q ≪ P`.
* **Smaller filtrations.** A semimartingale is one for each smaller filtration to which it is
  adapted, if that filtration is right-continuous and complete (Stricker's theorem).
* **Localisation.** An adapted càdlàg process which is locally a semimartingale is one.
* **Quasimartingales.** Every càdlàg quasimartingale is a semimartingale (Rao's theorem), and so is
  every càdlàg submartingale or supermartingale. Uniform integrability is not assumed.

If the filtration `𝓕` is complete but not right-continuous, the integrators are the `𝓕`-adapted
semimartingales of `𝓕₊`. Whether they also have a decomposition with parts adapted to `𝓕` is not
treated here.

## Main definitions

* `IsBoundedInProbability`: the elementary integrals of the simple `V` with `|V| ≤ 1` are bounded in
  probability, for each horizon.

## Main results

* `isSemimartingale_iff_bounded_in_probability`: the theorem of Bichteler and Dellacherie.
* `IsIntegrator.isBoundedInProbability`: the easy direction, for every filtration.
* `isIntegrator_iff_isSemimartingale`, `IsIntegrator.isSemimartingale`: integrators are
  semimartingales.
* `isIntegrator_iff_isSemimartingale_rightCont`: filtrations which are not right-continuous.
* `IsSemimartingale.of_absolutelyContinuous`: change of measure.
* `IsSemimartingale.of_le`: Stricker's theorem.
* `isSemimartingale_of_locally`: to be a semimartingale is a local property.
* `isSemimartingale_of_isRealQuasimartingale`: Rao's theorem.
* `isSemimartingale_of_submartingale`, `isSemimartingale_of_supermartingale`.

## Implementation notes

The proof has five steps. The set of the elementary integrals is convex and bounded in probability,
so there is a weight `g` with values in `(0, 1]` such that the integrals `∫ g ∫₀ᵀ V dX dP` are
bounded (`exists_pos_weight_of_convex`). `X` is replaced by the process `Z` which is `X` before the
time `ρ` at which `|X|` reaches `n`, and `0` from `ρ` on. It is bounded, and its elementary
integrals are integrals of `X` up to one value of `X`. Let `G` be the density process of the measure
with the density `g` (`IsDensityProcess`). The process `G Z` is a bounded quasimartingale, so a
semimartingale (`isSemimartingale_of_sum_integral_abs_condExp_le`). `G` stays away from `0` on
almost every path, and `Z = (G Z) / G` is a semimartingale by Itô's formula. At last the processes
`Z` are pasted together (`isSemimartingale_of_forall_lt`).

Rao's theorem follows, since a quasimartingale has transforms along the grids which are bounded in
probability (`mul_measure_le_martingaleTransform_le_add_sum`).

## References

* [K. Bichteler, *Stochastic Integration and Lᵖ-Theory of Semimartingales*][Bichteler1981]
* [M. Beiglböck, W. Schachermayer and B. Veliyev, *A direct proof of the Bichteler–Dellacherie
  theorem and connections to arbitrage*][BeiglbockSchachermayerVeliyev2011], Theorem 1.2
* [M. Beiglböck and P. Siorpaes, *Riemann-integration and a new proof of the Bichteler–Dellacherie
  theorem*][BeiglbockSiorpaes2014], §2 for the route through a change of measure, Lemma 5.1 for the
  localisation, Lemma 6.1 for integrands which are moved to the right
* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapter III
* [C. Stricker, *Quasimartingales, martingales locales, semimartingales et filtration
  naturelle*][Stricker1977]
* [K. M. Rao, *Quasi-martingales*][Rao1969]

## Tags

Bichteler–Dellacherie theorem, semimartingale, integrator, bounded in probability, quasimartingale,
submartingale, Stricker's theorem, Rao's theorem, change of measure, localisation, MSC 60G48,
MSC 60H05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology MeasureTheory.Filtration

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P Q : Measure Ω} {𝓕 𝓖 : Filtration ℝ≥0 mΩ}
  {X : ℝ≥0 → Ω → ℝ}

/-! ### Killing a process -/

/-- Bounded integrands known at the beginning of each interval give a simple process with the same
bound. -/
private lemma exists_simpleInt_eq_sum {t : ℕ → ℝ≥0} (ht : Monotone t) {W : ℕ → Ω → ℝ}
    (hW : ∀ i, Measurable[𝓕 (t i)] (W i)) (hWb : ∀ i ω, |W i ω| ≤ 1) (n : ℕ) {T : ℝ≥0}
    (hT : ∀ i, t i ≤ T) : ∃ V : SimpleProcess ℝ 𝓕, (∀ s ω, |V s ω| ≤ 1) ∧
      ∀ (Z : ℝ≥0 → Ω → ℝ) ω, simpleInt V Z T ω
        = ∑ i ∈ Finset.range n, W i ω * (Z (t (i + 1)) ω - Z (t i) ω) := by
  classical
  obtain ⟨V, hV, hVi⟩ := exists_stepProcess (𝓕 := 𝓕) t ht W hW (fun i ↦ ⟨1, hWb i⟩) n
  refine ⟨V, fun s ω ↦ ?_, fun Z ω ↦ ?_⟩
  · rw [hV]
    by_cases h : ∃ i ∈ Finset.range n, s ∈ Ioc (t i) (t (i + 1))
    · obtain ⟨i, hi, hs⟩ := h
      have hdj (j : ℕ) (hji : j ≠ i) : s ∉ Ioc (t j) (t (j + 1)) := fun hsj ↦
        (Monotone.pairwise_disjoint_on_Ioc_succ ht hji).le_bot ⟨hsj, hs⟩
      rw [Finset.sum_eq_single_of_mem i hi fun j _ hji ↦ indicator_of_notMem (hdj j hji) _,
        indicator_of_mem hs]
      exact hWb i ω
    · rw [Finset.sum_eq_zero fun i hi ↦ indicator_of_notMem (fun hs ↦ h ⟨i, hi, hs⟩) _, abs_zero]
      exact zero_le_one
  · rw [simpleInt, hVi]
    simp only [min_eq_left (hT _)]

/-- The process `X` before the time `τ`, and `0` from `τ` on. -/
private noncomputable def killed (X : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ :=
  {ω | (t : WithTop ℝ≥0) < τ ω}.indicator (X t) ω

private lemma killed_of_lt {τ : Ω → WithTop ℝ≥0} {t : ℝ≥0} {ω : Ω}
    (h : (t : WithTop ℝ≥0) < τ ω) : killed X τ t ω = X t ω :=
  indicator_of_mem (s := {ω | (t : WithTop ℝ≥0) < τ ω}) h _

private lemma killed_of_le {τ : Ω → WithTop ℝ≥0} {t : ℝ≥0} {ω : Ω}
    (h : τ ω ≤ (t : WithTop ℝ≥0)) : killed X τ t ω = 0 :=
  indicator_of_notMem (s := {ω | (t : WithTop ℝ≥0) < τ ω}) (not_lt.2 h) _

private lemma stronglyAdapted_killed (ha : StronglyAdapted 𝓕 X) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) : StronglyAdapted 𝓕 (killed X τ) := fun t ↦
  (ha t).indicator (hτ.measurableSet_gt t)

private lemma isCadlag_killed (hc : ∀ ω, IsCadlag (X · ω)) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    IsCadlag (killed X τ · ω) where
  isRightContinuous x := by
    rcases lt_or_ge (x : WithTop ℝ≥0) (τ ω) with h | h
    · refine ((hc ω).isRightContinuous x).congr_of_eventuallyEq ?_ (killed_of_lt h)
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((WithTop.continuous_coe.tendsto x).eventually (eventually_lt_nhds h))] with t ht
      exact killed_of_lt ht
    · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_ (killed_of_le h)
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact killed_of_le (h.trans (WithTop.coe_le_coe.2 (le_of_lt ht)))
  tendsto_nhdsLT x := by
    rcases le_or_gt (x : WithTop ℝ≥0) (τ ω) with h | h
    · obtain ⟨l, hl⟩ := (hc ω).tendsto_nhdsLT x
      refine ⟨l, hl.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (killed_of_lt ((WithTop.coe_lt_coe.2 (mem_Iio.1 ht)).trans_le h)).symm
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((WithTop.continuous_coe.tendsto x).eventually (eventually_gt_nhds h))] with t ht
      exact (killed_of_le (le_of_lt ht)).symm

/-- An elementary integral of the killed process is one of `X`, up to one value of `X`. -/
private lemma exists_abs_simpleInt_killed_le {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    (T : ℝ≥0) {V : SimpleProcess ℝ 𝓕} (hV : ∀ t ω, |V t ω| ≤ 1) :
    ∃ W : SimpleProcess ℝ 𝓕, (∀ t ω, |W t ω| ≤ 1) ∧ ∀ ω,
      ‖simpleInt V (killed X τ) T ω‖ₑ ≤ ‖simpleInt W X T ω‖ₑ + supUpTo T X ω := by
  classical
  obtain ⟨t, N, h⟩ := exists_isGrid (endpoints V) T
  let A (i : ℕ) : Set Ω := {ω | (t i : WithTop ℝ≥0) < τ ω}
  obtain ⟨W, hW, hWi⟩ := exists_simpleInt_eq_sum (𝓕 := 𝓕) h.mono
    (W := fun i ↦ (A i).indicator (V (t (i + 1))))
    (fun i ↦ ((h.stronglyMeasurable subset_rfl i).indicator (hτ.measurableSet_gt _)).measurable)
    (fun i ω ↦ (norm_indicator_le_norm_self (V (t (i + 1))) ω).trans (hV _ ω)) N h.le
  refine ⟨W, hW, fun ω ↦ ?_⟩
  -- the interval in which `τ` lies
  let R (i : ℕ) : ℝ := if (t i : WithTop ℝ≥0) < τ ω ∧ τ ω ≤ t (i + 1)
    then V (t (i + 1)) ω * X (t (i + 1)) ω else 0
  have h1 : simpleInt V (killed X τ) T ω = simpleInt W X T ω - ∑ i ∈ Finset.range N, R i := by
    rw [← h.eq_of_le N le_rfl, h.simpleInt_eq subset_rfl, h.eq_of_le N le_rfl, hWi,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hle : (t i : WithTop ℝ≥0) ≤ t (i + 1) := WithTop.coe_le_coe.2 (h.mono i.le_succ)
    rcases lt_or_ge (t i : WithTop ℝ≥0) (τ ω) with h2 | h2
    · rw [indicator_of_mem (s := A i) h2, killed_of_lt h2]
      rcases lt_or_ge (t (i + 1) : WithTop ℝ≥0) (τ ω) with h3 | h3
      · simp only [R, killed_of_lt h3, h3.not_ge, and_false, ite_false, sub_zero]
      · simp only [R, killed_of_le h3, h2, h3, and_self, ite_true]
        ring
    · rw [indicator_of_notMem (s := A i) h2.not_gt, killed_of_le h2, killed_of_le (h2.trans hle)]
      simp only [R, h2.not_gt, false_and, ite_false, sub_self, mul_zero, zero_mul]
  have h2 : ‖∑ i ∈ Finset.range N, R i‖ₑ ≤ supUpTo T X ω := by
    by_cases h3 : ∃ i ∈ Finset.range N, (t i : WithTop ℝ≥0) < τ ω ∧ τ ω ≤ t (i + 1)
    · obtain ⟨i, hi, h4, h5⟩ := h3
      have h6 (j : ℕ) (hji : j ≠ i) : R j = 0 := ite_eq_right fun ⟨h6, h7⟩ ↦ by
        rcases lt_or_gt_of_ne hji with h8 | h8
        · exact ((h7.trans (WithTop.coe_le_coe.2 (h.mono h8))).trans_lt h4).false
        · exact ((h5.trans (WithTop.coe_le_coe.2 (h.mono h8))).trans_lt h6).false
      have h7 : ‖V (t (i + 1)) ω‖ₑ ≤ 1 := by
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_one.2 (hV _ ω)
      rw [Finset.sum_eq_single_of_mem i hi fun j _ hji ↦ h6 j hji,
        show R i = V (t (i + 1)) ω * X (t (i + 1)) ω from ite_eq_left ⟨h4, h5⟩, eNorm_mul]
      exact (mul_le_mul' h7 (enorm_le_supUpTo X (h.le (i + 1)) ω)).trans_eq (one_mul _)
    · rw [Finset.sum_eq_zero fun i hi ↦ ite_eq_right fun h4 ↦ h3 ⟨i, hi, h4⟩, eNorm_zero]
      exact zero_le
  rw [h1]
  exact eNorm_sub_le.trans (add_le_add_right h2 _)

/-- **The elementary integrals of `X` are bounded in probability**: for each horizon `T`, the
integrals `∫₀ᵀ V dX` of the simple `V` with `|V| ≤ 1` reach high levels with small probability only,
uniformly in `V`. The simple processes are BrownianMotion's `SimpleProcess`: finite sums of
`(s, t]` with deterministic `s ≤ t`, times a bounded random variable known at `s`. -/
def IsBoundedInProbability (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ T : ℝ≥0, ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ≥0, ∀ V : SimpleProcess ℝ 𝓕, (∀ t ω, |V t ω| ≤ 1) →
    P {ω | R ≤ ‖simpleInt V X T ω‖ₑ} ≤ ε

/-- **The elementary integrals of an integrator are bounded in probability.** The measure and the
filtration are arbitrary. -/
theorem IsIntegrator.isBoundedInProbability (hX : IsIntegrator 𝓕 P X) :
    IsBoundedInProbability 𝓕 P X := fun T _ hε ↦
  (hX.exists_forall_measure_le T hε).imp fun R hR V hV ↦ (measure_mono fun ω hω ↦
    (show (R : ℝ≥0∞) ≤ _ from hω).trans (enorm_le_supUpTo _ le_rfl ω)).trans (hR V hV)

private lemma IsBoundedInProbability.killed [IsFiniteMeasure P] (ha : StronglyAdapted 𝓕 X)
    (hc : ∀ ω, IsCadlag (X · ω)) (h : IsBoundedInProbability 𝓕 P X) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) : IsBoundedInProbability 𝓕 P (killed X τ) := fun T ε hε ↦ by
  obtain ⟨R, hR⟩ := h T (ε / 2) (ENNReal.half_pos hε.ne')
  have hm : Measurable (supUpTo T X) :=
    (measurable_supUpTo ha (fun ω ↦ (hc ω).isRightContinuous) T).mono (𝓕.le T) le_rfl
  obtain ⟨n, hn⟩ := exists_nat_forall_measure_le (P := P) hm
    (fun ω ↦ (supUpTo_lt_top (hc ω) T).ne) (ENNReal.half_pos hε.ne')
  replace hn := hn n le_rfl
  refine ⟨R + n, fun V hV ↦ ?_⟩
  obtain ⟨W, hW, hWV⟩ := exists_abs_simpleInt_killed_le (X := X) hτ T hV
  refine (measure_mono (t := {ω | R ≤ ‖simpleInt W X T ω‖ₑ} ∪ {ω | n ≤ supUpTo T X ω})
    fun ω hω ↦ ?_).trans ((measure_union_le _ _).trans ((add_le_add (hR W hW) hn).trans_eq
      (ENNReal.add_halves ε)))
  by_contra h1
  rw [mem_union, not_or] at h1
  have h2 := ENNReal.add_lt_add (not_le.1 h1.1) (not_le.1 h1.2)
  refine ((hWV ω).trans_lt h2).not_ge ?_
  have h3 : ((R + n : ℝ≥0) : ℝ≥0∞) ≤ ‖simpleInt V (MathFinLib.killed X τ) T ω‖ₑ := hω
  rwa [ENNReal.coe_add, ENNReal.coe_natCast] at h3

/-! ### Bounded processes -/

/-- A bounded process that vanishes from `T` on, with elementary integrals which are bounded in
probability, is a semimartingale. -/
private theorem isSemimartingale_of_isBoundedInProbability [IsFiniteMeasure P] [𝓕.IsComplete P]
    [𝓕.IsRightContinuous] {Z : ℝ≥0 → Ω → ℝ} (ha : StronglyAdapted 𝓕 Z)
    (hc : ∀ ω, IsCadlag (Z · ω)) {c : ℝ} (hb : ∀ t ω, |Z t ω| ≤ c) {T : ℝ≥0}
    (hT : ∀ t ω, T ≤ t → Z t ω = 0) (h : IsBoundedInProbability 𝓕 P Z) :
    IsSemimartingale 𝓕 P Z := by
  classical
  -- the weight
  obtain ⟨g, hgm, hg01, C, hC⟩ := exists_pos_weight_of_convex (P := P)
    (K := {ξ | ∃ V : SimpleProcess ℝ 𝓕, (∀ t ω, |V t ω| ≤ 1) ∧ ξ = simpleInt V Z T})
    (by
      rintro _ ⟨V, hV, rfl⟩ _ ⟨W, hW, rfl⟩ a b ha hb hab
      refine ⟨a • V + b • W, fun t ω ↦ ?_, by simp [simpleInt]⟩
      simp only [SimpleProcess.coe_add, SimpleProcess.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      calc |a * V t ω + b * W t ω| ≤ a * |V t ω| + b * |W t ω| := by
            refine (abs_add_le _ _).trans_eq ?_
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * 1 + b * 1 := by gcongr; exacts [hV t ω, hW t ω]
        _ = 1 := by rw [mul_one, mul_one, hab])
    (by
      rintro _ ⟨V, -, rfl⟩
      exact (memLp_simpleInt (p := 1) (fun t ↦ .of_bound
        ((ha t).mono (𝓕.le t)).aestronglyMeasurable c (.of_forall (hb t))) V T).integrable le_rfl)
    (fun ε hε ↦ by
      obtain ⟨R, hR⟩ := h T ε hε
      refine ⟨R, ?_⟩
      rintro _ ⟨V, hV, rfl⟩
      refine (measure_mono fun ω hω ↦ ?_).trans (hR V hV)
      have hω' : (R : ℝ) < simpleInt V Z T ω := hω
      change (R : ℝ≥0∞) ≤ _
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (hω'.le.trans (le_abs_self _)))
  have hgi : Integrable g P := .of_bound hgm.aestronglyMeasurable 1
    (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hg01 ω).1.le]; exact (hg01 ω).2)
  -- the density process of the measure with the density `g`
  set Q := P.withDensity fun ω ↦ ENNReal.ofReal (g ω) with hQ
  have : IsFiniteMeasure Q := isFiniteMeasure_withDensity_ofReal hgi.2
  have hPQ : P ≪ Q := withDensity_absolutelyContinuous' hgm.ennreal_ofReal.aemeasurable
    (.of_forall fun ω ↦ (ENNReal.ofReal_pos.2 (hg01 ω).1).ne')
  have hQi (f : Ω → ℝ) {A : Set Ω} (hA : MeasurableSet A) :
      ∫ ω in A, f ω ∂Q = ∫ ω in A, f ω * g ω ∂P :=
    setIntegral_withDensity_ofReal hgm.aestronglyMeasurable (fun ω ↦ (hg01 ω).1.le) f hA
  obtain ⟨D, hD⟩ := exists_isDensityProcess (𝓕 := 𝓕) (withDensity_absolutelyContinuous P _ : Q ≪ P)
  have hD1 (t : ℝ≥0) : ∀ᵐ ω ∂P, D t ω ≤ 1 := by
    have h1 : D t =ᵐ[P] P[g | 𝓕 t] :=
      ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le t) hgi
        (fun _ _ _ ↦ (hD.martingale.integrable t).integrableOn) (fun A hA _ ↦ by
          have h2 := (hD.setIntegral_eq (f := fun _ ↦ 1) stronglyMeasurable_const hA).symm.trans
            (hQi (fun _ ↦ 1) (𝓕.le t A hA))
          simpa only [one_mul] using h2) (hD.adapted t).aestronglyMeasurable
    filter_upwards [h1, condExp_mono (m := 𝓕 t) hgi (integrable_const (1 : ℝ))
      (.of_forall fun ω ↦ (hg01 ω).2)] with ω h2 h3
    rw [h2]
    exact h3.trans_eq (by rw [condExp_const (𝓕.le t)])
  -- on almost every path it has values in an interval `[δ, 1]`, `δ > 0`
  have hD2 : ∀ᵐ ω ∂P, IsCadlag (D · ω) ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ t, D t ω ∈ Icc δ 1 := by
    obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
    filter_upwards [hPQ.ae_le hD.ae_exists_pos_forall_le, (ae_ball_iff hSc).2 fun t _ ↦ hD1 t]
      with ω ⟨δ, hδ, h1⟩ h2
    exact ⟨hD.cadlag ω, δ, hδ, fun t ↦ ⟨h1 t, sub_nonneg.1 (nonneg_of_isRightContinuous_of_dense
      (IsCadlag.const.sub (hD.cadlag ω)).isRightContinuous hSd
      (fun s hs ↦ sub_nonneg.2 (h2 s hs)) t)⟩⟩
  obtain ⟨G, hGa, hG, hGe⟩ := exists_stronglyAdapted_forall_of_ae (P := P) hD.adapted
    (p := fun f ↦ IsCadlag f ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ t, f t ∈ Icc δ 1) (c := fun _ ↦ 1)
    ⟨IsCadlag.const, 1, one_pos, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩ hD2
  have hGc (ω : Ω) : IsCadlag (G · ω) := (hG ω).1
  have hGD (t : ℝ≥0) : G t =ᵐ[P] D t := hGe.mono fun ω h ↦ (h t).symm
  have hGm : Martingale G 𝓕 P := ⟨hGa, fun s t hst ↦
    (condExp_congr_ae (hGD t)).trans ((hD.martingale.2 s t hst).trans (hGD s).symm)⟩
  have hGs : IsSemimartingale 𝓕 P G := by
    refine ⟨hGa 0, fun t ω ↦ G t ω - G 0 ω, 0, ?_, fun t ↦
      (hGa t).sub ((hGa 0).mono (𝓕.mono zero_le)), fun ω ↦ (hGc ω).sub .const, fun ω ↦ sub_self _,
      ⟨fun _ ↦ stronglyMeasurable_const, fun _ ↦ .const, fun _ ↦ rfl,
        fun _ ↦ (monotone_const.monotoneOn _).locallyBoundedVariationOn⟩, fun t ω ↦ by simp⟩
    exact Martingale.IsLocalMartingale
      (hGm.sub (martingale_const_fun 𝓕 P (hGa 0) (hGm.integrable 0)))
      fun ω ↦ (hGc ω).sub .const
  -- the product is a quasimartingale
  have hYs : IsSemimartingale 𝓕 P fun t ω ↦ G t ω * Z t ω := by
    have hYb (t : ℝ≥0) (ω : Ω) : |G t ω * Z t ω| ≤ c := by
      obtain ⟨δ, hδ, hG'⟩ := (hG ω).2
      rw [abs_mul, abs_of_nonneg (hδ.le.trans (hG' t).1)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hG' t).2).trans (hb t ω)
    have hYa : StronglyAdapted 𝓕 fun t ω ↦ G t ω * Z t ω := fun t ↦ (hGa t).mul (ha t)
    have hYi (t : ℝ≥0) : Integrable (fun ω ↦ G t ω * Z t ω) P :=
      .of_bound ((hYa t).mono (𝓕.le t)).aestronglyMeasurable c (.of_forall (hYb t))
    refine isSemimartingale_of_sum_integral_abs_condExp_le hYa
      (fun ω ↦ (hGc ω).mul (hc ω)) (fun S ↦ ⟨c, fun t _ ω ↦ hYb t ω⟩) fun S ↦ ⟨C, fun t ht _ n ↦ ?_⟩
    let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ G t ω * Z t ω
    let a (k : ℕ) : Ω → ℝ := P[Y (t (k + 1)) - Y (t k) | 𝓕 (t k)]
    let W (k : ℕ) (ω : Ω) : ℝ := if t k < T then (if 0 ≤ a k ω then 1 else -1) else 0
    have hWb (k : ℕ) (ω : Ω) : |W k ω| ≤ 1 := by
      simp only [W]
      split_ifs <;> simp
    have hWm (k : ℕ) : Measurable[𝓕 (min (t k) T)] (W k) := by
      by_cases hk : t k < T
      · have h0 : Measurable[𝓕 (t k)] (a k) := stronglyMeasurable_condExp.measurable
        rw [min_eq_left hk.le]
        simp only [W, hk, ite_true]
        exact Measurable.ite (h0 measurableSet_Ici) measurable_const measurable_const
      · simp only [W, hk, ite_false]
        exact measurable_const
    have hZT (s : ℝ≥0) (ω : Ω) : Z (min s T) ω = Z s ω := by
      rcases le_total s T with hs | hs
      · rw [min_eq_left hs]
      · rw [min_eq_right hs, hT T ω le_rfl, hT s ω hs]
    have hWm' (k : ℕ) {s : ℝ≥0} (hs : t k ≤ s) : Measurable[𝓕 s] (W k) :=
      (hWm k).mono (𝓕.mono ((min_le_left _ _).trans hs)) le_rfl
    have hZi (k : ℕ) (s : ℝ≥0) (hs : t k ≤ s) :
        Integrable (fun ω ↦ g ω * (W k ω * Z s ω)) P := by
      refine .of_bound (hgm.aestronglyMeasurable.mul
        ((((hWm' k hs).mono (𝓕.le s) le_rfl).aestronglyMeasurable).mul
          ((ha s).mono (𝓕.le s)).aestronglyMeasurable)) c (.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (hg01 ω).1]
      exact (mul_le_of_le_one_left (by positivity) (hg01 ω).2).trans
        ((mul_le_of_le_one_left (abs_nonneg _) (hWb k ω)).trans (hb s ω))
    have h1 (k : ℕ) : ∫ ω, |a k ω| ∂P
        = ∫ ω, g ω * (W k ω * (Z (t (k + 1)) ω - Z (t k) ω)) ∂P := by
      have hk := ht k.le_succ
      have hWY (s : ℝ≥0) : Integrable (fun ω ↦ W k ω * Y s ω) P := (hYi s).bdd_mul (c := 1)
        ((hWm' k le_rfl).mono (𝓕.le _) le_rfl).aestronglyMeasurable (.of_forall (hWb k))
      have h2 (s : ℝ≥0) (hs : t k ≤ s) :
          ∫ ω, W k ω * Y s ω ∂P = ∫ ω, g ω * (W k ω * Z s ω) ∂P := by
        have h3 := hD.setIntegral_eq (f := fun ω ↦ W k ω * Z s ω)
          ((hWm' k hs).stronglyMeasurable.mul (ha s)) MeasurableSet.univ
        rw [hQi _ MeasurableSet.univ, setIntegral_univ, setIntegral_univ] at h3
        calc ∫ ω, W k ω * Y s ω ∂P = ∫ ω, W k ω * Z s ω * D s ω ∂P :=
              integral_congr_ae ((hGD s).mono fun ω h ↦ by simp only [Y, h]; ring)
          _ = ∫ ω, W k ω * Z s ω * g ω ∂P := h3.symm
          _ = _ := by simp only [mul_comm]
      calc ∫ ω, |a k ω| ∂P = ∫ ω, W k ω * a k ω ∂P := by
            refine integral_congr_ae (.of_forall fun ω ↦ ?_)
            by_cases hkT : t k < T
            · simp only [W, hkT, ite_true]
              split_ifs with h0
              · rw [abs_of_nonneg h0, one_mul]
              · rw [abs_of_neg (not_le.1 h0), neg_one_mul]
            · have h0 : Y (t (k + 1)) - Y (t k) = 0 := funext fun ω ↦ by
                simp only [Y, Pi.sub_apply, hT _ ω (not_lt.1 hkT),
                  hT _ ω ((not_lt.1 hkT).trans hk), mul_zero, sub_self, Pi.zero_apply]
              simp only [a, h0, condExp_zero, Pi.zero_apply, abs_zero, mul_zero]
        _ = ∫ ω, W k ω * (Y (t (k + 1)) - Y (t k)) ω ∂P :=
            integral_mul_condExp (C := 1) (𝓕.le _) ((hYi _).sub (hYi _)) (hWm' k le_rfl) (hWb k)
        _ = ∫ ω, W k ω * Y (t (k + 1)) ω ∂P - ∫ ω, W k ω * Y (t k) ω ∂P := by
            rw [← integral_sub (hWY _) (hWY _)]
            simp only [Pi.sub_apply, mul_sub]
        _ = _ := by
            rw [h2 _ hk, h2 _ le_rfl, ← integral_sub (hZi k _ hk) (hZi k _ le_rfl)]
            simp only [mul_sub]
    obtain ⟨V, hV, hVi⟩ := exists_simpleInt_eq_sum (𝓕 := 𝓕) (t := fun k ↦ min (t k) T)
      (fun i j hij ↦ min_le_min_right T (ht hij)) hWm hWb n (T := T) fun i ↦ min_le_right _ _
    calc ∑ k ∈ Finset.range n, ∫ ω, |a k ω| ∂P
        = ∫ ω, g ω * simpleInt V Z T ω ∂P := by
          simp only [h1, hVi, hZT, Finset.mul_sum]
          refine (integral_finsetSum _ fun k _ ↦ ?_).symm
          simp only [mul_sub]
          exact (hZi k _ (ht k.le_succ)).sub (hZi k _ le_rfl)
      _ ≤ C := hC _ ⟨V, hV, rfl⟩
  -- divide by the weight
  have ho : IsOpen {x : Fin 2 → ℝ | 0 < x 1} := isOpen_lt continuous_const (continuous_apply 1)
  have hf : ContDiffOn ℝ 2 (fun x : Fin 2 → ℝ ↦ x 0 / x 1) {x | 0 < x 1} :=
    ContDiffOn.div (by fun_prop) (by fun_prop) fun x (hx : 0 < x 1) ↦ hx.ne'
  have h2 := isSemimartingale_comp (P := P) (X := ![fun t ω ↦ G t ω * Z t ω, G])
    (Fin.forall_fin_two.2 ⟨hYs, hGs⟩) ho hf fun t ω ↦ by
      obtain ⟨δ, hδ, hG'⟩ := (hG ω).2
      refine ⟨hδ.trans_le (hG' t).1, ?_⟩
      change 0 < leftProcess G (t, ω)
      rcases eq_or_neBot (𝓝[<] t) with h | h
      · rw [leftProcess, leftLim_eq_of_eq_bot _ h]
        exact hδ.trans_le (hG' t).1
      · exact hδ.trans_le (ge_of_tendsto' ((hGc ω).tendsto_nhdsLT_leftLim t) fun s ↦ (hG' s).1)
  convert h2 using 3 with t ω
  obtain ⟨δ, hδ, hG'⟩ := (hG ω).2
  exact (mul_div_cancel_left₀ _ (hδ.trans_le (hG' t).1).ne').symm

/-! ### The theorem -/

/-- **The theorem of Bichteler and Dellacherie.** Let `P` be a finite measure and let the filtration
be right-continuous and complete for `P`. An adapted càdlàg process `X` is a semimartingale if and
only if for each `T` the elementary integrals `∫₀ᵀ V dX` of the simple `V` with `|V| ≤ 1` are
bounded in probability. The simple processes have deterministic times, so the hypothesis is weaker
than the one with stopping times. That the integrals with stopping times are bounded too is not
stated here. -/
theorem isSemimartingale_iff_bounded_in_probability [IsFiniteMeasure P] [𝓕.IsComplete P]
    [𝓕.IsRightContinuous] (ha : StronglyAdapted 𝓕 X) (hc : ∀ ω, IsCadlag (X · ω)) :
    IsSemimartingale 𝓕 P X ↔ IsBoundedInProbability 𝓕 P X := by
  refine ⟨fun hX ↦ hX.isIntegrator.isBoundedInProbability, fun h ↦ ?_⟩
  let ρ (n : ℕ) (ω : Ω) : WithTop ℝ≥0 := min (supReachTime X n ω) ((n : ℝ≥0) : WithTop ℝ≥0)
  have hρ : IsLocalizingSequence 𝓕 ρ P :=
    (isLocalizingSequence_supReachTime ha hc).min (isLocalizingSequence_natCast 𝓕 P)
  refine isSemimartingale_of_forall_lt ha hc hρ.toIsPreLocalizingSequence (fun n ↦ ?_)
    fun n ↦ .of_forall fun ω t ht ↦ (killed_of_lt ht).symm
  refine isSemimartingale_of_isBoundedInProbability (c := n) (T := n)
    (stronglyAdapted_killed ha (hρ.isStoppingTime n)) (isCadlag_killed hc _) (fun t ω ↦ ?_)
    (fun t ω ht ↦ killed_of_le ((min_le_right _ _).trans (WithTop.coe_le_coe.2 ht)))
    (h.killed ha hc (hρ.isStoppingTime n))
  by_cases ht : (t : WithTop ℝ≥0) < ρ n ω
  · exact (congrArg abs (killed_of_lt ht)).trans_le
      (abs_le_of_lt_supReachTime (hc ω).isRightContinuous (ht.trans_le (min_le_left _ _)))
  · exact ((congrArg abs (killed_of_le (not_lt.1 ht))).trans abs_zero).trans_le n.cast_nonneg

/-- **Integrators are semimartingales, and conversely**, for a finite measure and a filtration which
is right-continuous and complete. -/
theorem isIntegrator_iff_isSemimartingale [IsFiniteMeasure P] [𝓕.IsComplete P]
    [𝓕.IsRightContinuous] : IsIntegrator 𝓕 P X ↔ IsSemimartingale 𝓕 P X :=
  ⟨fun hX ↦ (isSemimartingale_iff_bounded_in_probability hX.adapted hX.cadlag).2
    hX.isBoundedInProbability, IsSemimartingale.isIntegrator⟩

/-- An integrator is a semimartingale, for a finite measure and a filtration which is
right-continuous and complete. -/
theorem IsIntegrator.isSemimartingale [IsFiniteMeasure P] [𝓕.IsComplete P]
    [𝓕.IsRightContinuous] (hX : IsIntegrator 𝓕 P X) : IsSemimartingale 𝓕 P X :=
  isIntegrator_iff_isSemimartingale.1 hX

/-- **Semimartingales and absolutely continuous measures.** A semimartingale for a finite measure
`P` is one for each finite measure `Q ≪ P`, if the filtration is right-continuous and complete for
`Q`. -/
theorem IsSemimartingale.of_absolutelyContinuous [IsFiniteMeasure P] [IsFiniteMeasure Q]
    [𝓕.IsComplete Q] [𝓕.IsRightContinuous] (hX : IsSemimartingale 𝓕 P X) (h : Q ≪ P) :
    IsSemimartingale 𝓕 Q X :=
  (hX.isIntegrator.of_absolutelyContinuous h).isSemimartingale

/-- **Stricker's theorem.** For a finite measure, a semimartingale is a semimartingale for each
smaller filtration to which it is adapted, if that filtration is right-continuous and complete.
Nothing is assumed about the larger filtration. -/
theorem IsSemimartingale.of_le [IsFiniteMeasure P] [𝓖.IsComplete P] [𝓖.IsRightContinuous]
    (hX : IsSemimartingale 𝓕 P X) (h : 𝓖 ≤ 𝓕) (ha : StronglyAdapted 𝓖 X) :
    IsSemimartingale 𝓖 P X :=
  (hX.isIntegrator.of_le h ha).isSemimartingale

/-- **To be a semimartingale is a local property** of an adapted càdlàg process, for a finite
measure and a filtration which is right-continuous and complete. -/
theorem isSemimartingale_of_locally [IsFiniteMeasure P] [𝓕.IsComplete P] [𝓕.IsRightContinuous]
    (ha : StronglyAdapted 𝓕 X) (hc : ∀ ω, IsCadlag (X · ω))
    (h : Locally (IsSemimartingale 𝓕 P) 𝓕 X P) : IsSemimartingale 𝓕 P X :=
  IsIntegrator.isSemimartingale ⟨ha, hc, exists_isControlMeasure_of_locally
    (h.mono fun _ hY ↦ hY.isIntegrator.control)⟩

/-! ### Quasimartingales -/

/-- **Quasimartingales are semimartingales** (Rao). Let `P` be a finite measure and let the
filtration be right-continuous and complete for `P`. A càdlàg quasimartingale, in the sense of
BrownianMotion's `IsRealQuasimartingale`, is a semimartingale. -/
theorem isSemimartingale_of_isRealQuasimartingale [IsFiniteMeasure P] [𝓕.IsComplete P]
    [𝓕.IsRightContinuous] (hX : IsRealQuasimartingale 𝓕 X P) (hc : ∀ ω, IsCadlag (X · ω)) :
    IsSemimartingale 𝓕 P X := by
  refine (isSemimartingale_iff_bounded_in_probability hX.stronglyAdapted hc).2 fun T ε hε ↦ ?_
  obtain ⟨C, hC⟩ := exists_forall_sum_integral_abs_condExp_le hX T
  -- the bound in the weak-type inequality for the transforms along the grids
  set K : ℝ≥0∞ := 4 * ∫⁻ ω, ‖X T ω - X 0 ω‖ₑ ∂P + 6 * ENNReal.ofReal C with hK
  have hKt : K / ε ≠ ∞ := ENNReal.div_ne_top
    (by finiteness [((hX.integrable T).sub (hX.integrable 0)).2]) hε.ne'
  set R : ℝ≥0 := (K / ε).toNNReal + 1 with hR
  have hR0 : (R : ℝ≥0∞) ≠ 0 := by simp [hR]
  have hKR : K / ε ≤ R := by
    rw [hR, ENNReal.coe_add, ENNReal.coe_toNNReal hKt]
    exact le_self_add
  refine ⟨R, fun V hV ↦ ?_⟩
  obtain ⟨t, N, hg⟩ := exists_isGrid (endpoints V) T
  have hN := hg.eq_of_le N le_rfl
  have h1 := mul_measure_le_martingaleTransform_le_add_sum (P := P) (𝓖 := 𝓕.indexComap hg.mono)
    (f := fun n ↦ X (t n)) (v := fun n ↦ V (t n)) (fun n ↦ hX.stronglyAdapted (t n))
    (fun n ↦ hX.integrable _) (hg.stronglyMeasurable subset_rfl) (fun n ω ↦ hV _ ω) N (r := R)
  have h2 : R * P {ω | R ≤ ‖simpleInt V X T ω‖ₑ} ≤ K := by
    refine le_trans (mul_le_mul_right (measure_mono ?_) _) (h1.trans ?_)
    · refine fun ω (hω : (R : ℝ≥0∞) ≤ _) ↦ ⟨N, le_rfl, hω.trans_eq (congrArg _ ?_)⟩
      rw [martingaleTransform_real, ← hN, hg.simpleInt_eq subset_rfl]
    · rw [hN, hg.zero]
      refine add_le_add_right (mul_le_mul_right ?_ 6) _
      refine (Finset.sum_congr rfl fun k _ ↦
        (ofReal_integral_norm_eq_lintegral_eNorm integrable_condExp).symm).trans_le ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ integral_nonneg fun ω ↦ norm_nonneg _]
      exact ENNReal.ofReal_le_ofReal (hC t hg.mono N hg.zero hN)
  have h3 : K ≤ R * ε := (ENNReal.div_le_iff_le_mul (.inl hε.ne') (.inr hR0)).1 hKR
  exact (ENNReal.mul_le_mul_iff_right hR0 ENNReal.coe_ne_top).1 (h2.trans h3)

/-- **Càdlàg submartingales are semimartingales**, for a finite measure and a filtration which is
right-continuous and complete. -/
theorem isSemimartingale_of_submartingale [IsFiniteMeasure P] [𝓕.IsComplete P]
    [𝓕.IsRightContinuous] (hX : Submartingale X 𝓕 P) (hc : ∀ ω, IsCadlag (X · ω)) :
    IsSemimartingale 𝓕 P X :=
  isSemimartingale_of_isRealQuasimartingale hX.isRealQuasimartingale hc

/-- **Càdlàg supermartingales are semimartingales**, for a finite measure and a filtration which is
right-continuous and complete. -/
theorem isSemimartingale_of_supermartingale [IsFiniteMeasure P] [𝓕.IsComplete P]
    [𝓕.IsRightContinuous] (hX : Supermartingale X 𝓕 P) (hc : ∀ ω, IsCadlag (X · ω)) :
    IsSemimartingale 𝓕 P X := by
  have hc' (ω : Ω) : IsCadlag ((-X) · ω) := by
    have e : ((-X) · ω) = (-1 : ℝ) • (X · ω) := funext fun t ↦ (neg_one_mul (X t ω)).symm
    exact e ▸ (hc ω).const_smul (-1)
  have h := ((isSemimartingale_of_submartingale hX.neg hc').isIntegrator.const_smul
    (-1)).isSemimartingale
  rwa [neg_one_smul, neg_neg] at h

/-! ### Filtrations which are not right-continuous -/

/-- **Integrators for a filtration which is not right-continuous.** For a finite measure and a
complete filtration `𝓕`, the integrators are the `𝓕`-adapted semimartingales of the right-continuous
filtration `𝓕₊`. -/
theorem isIntegrator_iff_isSemimartingale_rightCont [IsFiniteMeasure P] [𝓕.IsComplete P] :
    IsIntegrator 𝓕 P X ↔ StronglyAdapted 𝓕 X ∧ IsSemimartingale 𝓕₊ P X := by
  have : 𝓕₊.IsComplete P := ⟨fun s hs t ↦
    𝓕.le_rightCont t _ (Filtration.IsComplete.measurableSet_of_null hs t)⟩
  refine ⟨fun hX ↦ ⟨hX.adapted, ?_⟩, fun ⟨ha, hX⟩ ↦ hX.isIntegrator.of_le 𝓕.le_rightCont ha⟩
  refine (isSemimartingale_iff_bounded_in_probability
    (fun t ↦ (hX.adapted t).mono (𝓕.le_rightCont t)) hX.cadlag).2 fun T ε hε ↦ ?_
  obtain ⟨R, hR⟩ := hX.exists_forall_measure_le (T + 1) hε
  refine ⟨R + 1, fun V hV ↦ ?_⟩
  obtain ⟨t, N, h⟩ := exists_isGrid (endpoints V) T
  -- hold the same amounts a little later
  let u (n : ℕ) : ℝ≥0 := 1 / ((n : ℝ≥0) + 1)
  have hu0 (n : ℕ) : 0 < u n := by positivity
  have hu : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hu1 (n : ℕ) : u n ≤ 1 := div_le_one_of_le₀ (le_add_of_nonneg_left n.cast_nonneg) zero_le
  have h1 (n : ℕ) := exists_simpleInt_eq_sum (𝓕 := 𝓕) (t := fun i ↦ t i + u n)
    (fun i j hij ↦ add_le_add_left (h.mono hij) _) (W := fun i ↦ V (t (i + 1)))
    (fun i ↦ ((h.stronglyMeasurable subset_rfl i).mono
      (rightCont_le_of_lt 𝓕 (lt_add_of_pos_right _ (hu0 n)))).measurable)
    (fun i ω ↦ hV _ ω) N (T := T + 1) fun i ↦ add_le_add (h.le i) (hu1 n)
  choose W hW hWi using h1
  suffices hS : ∀ ω, Tendsto (fun n ↦ simpleInt (W n) X (T + 1) ω) atTop (𝓝 (simpleInt V X T ω)) by
    -- the events for the level `R + 1` lie in the lower limit of those for the level `R`
    have h2 : {ω | ((R + 1 : ℝ≥0) : ℝ≥0∞) ≤ ‖simpleInt V X T ω‖ₑ}
        ⊆ ⋃ n, ⋂ m ≥ n, {ω | R ≤ ‖simpleInt (W m) X (T + 1) ω‖ₑ} := fun ω hω ↦ by
      obtain ⟨n, hn⟩ := eventually_atTop.1 ((hS ω).eNorm.eventually
        (lt_mem_nhds ((ENNReal.coe_lt_coe.2 (lt_add_one R)).trans_le hω)))
      exact mem_iUnion.2 ⟨n, mem_iInter₂.2 fun m hm ↦ (hn m hm).le⟩
    have h3 : Monotone fun n ↦ ⋂ m ≥ n, {ω | R ≤ ‖simpleInt (W m) X (T + 1) ω‖ₑ} :=
      fun m n hmn ω hω ↦ mem_iInter₂.2 fun k hk ↦ mem_iInter₂.1 hω k (hmn.trans hk)
    refine (measure_mono h2).trans (h3.measure_iUnion.trans_le (iSup_le fun n ↦ ?_))
    exact (measure_mono fun ω hω ↦ (show (R : ℝ≥0∞) ≤ _ from mem_iInter₂.1 hω n le_rfl).trans
      (enorm_le_supUpTo _ le_rfl ω)).trans (hR _ (hW n))
  intro ω
  have hr (s : ℝ≥0) : Tendsto (fun n ↦ X (s + u n) ω) atTop (𝓝 (X s ω)) :=
    ((hX.cadlag ω).isRightContinuous s).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨by simpa only [add_zero] using hu.const_add s,
        .of_forall fun n ↦ lt_add_of_pos_right s (hu0 n)⟩)
  have e : simpleInt V X T ω
      = ∑ i ∈ Finset.range N, V (t (i + 1)) ω * (X (t (i + 1)) ω - X (t i) ω) := by
    rw [← h.eq_of_le N le_rfl, h.simpleInt_eq subset_rfl]
  simp only [hWi, e]
  exact tendsto_finsetSum _ fun i _ ↦ ((hr (t (i + 1))).sub (hr (t i))).const_mul _

end MathFinLib
