/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Laws.WeakTransport.Tightness
public import MathFinLib.Probability.Analysis.MeasurableSubspaceField
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Limits of transport plans

A transport plan from `μ` to `ν` is a measurable family of laws of the target, indexed by the
source, whose mixture under `μ` is `ν`. No topology is assumed on the source. If the targets
converge as weighted laws, then convex combinations of later plans converge almost everywhere to a
plan to the limit target. Hence the cost of a plan, when convex and lower semicontinuous in the
conditional law, is lower semicontinuous along converging targets.

## Main definitions

* `IsTransportPlan`: transport plans from a measure to a weighted law.

## Main results

* `exists_mix_isTransportPlan_ae_tendsto`: compactness of transport plans up to convex combinations.
* `exists_isTransportPlan_lintegral_le_liminf`: lower semicontinuity of the transport cost.

## References

* [J. Backhoff-Veraguas, M. Beiglböck and G. Pammer, *Existence, duality, and cyclical monotonicity
  for weak transport costs*][BackhoffBeiglbockPammer2019]

## Tags

weak optimal transport, transport plan, Komlós lemma, lower semicontinuity, MSC 49Q22, MSC 60B10
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace MathFinLib

variable {Y : Type*} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-! ### Transport plans -/

/-- A transport plan from `μ` to `ν`: a measurable choice of the law of the target given the source,
whose mixture under `μ` is `ν`. -/
structure IsTransportPlan {X : Type*} [MeasurableSpace X] {w : C(Y, ℝ)} (μ : Measure X)
    (ν : WeightedLaw w) (q : X → WeightedLaw w) : Prop where
  measurable : Measurable q
  bind_eq : μ.bind (fun x ↦ (q x).toMeasure) = ν.toMeasure

/-! ### Compactness of plans -/

/-- Let `φ` have compact sets of laws with bounded mean. Laws whose means of `φ` do not tend to
infinity and whose integrals against a convergence determining family converge, converge weakly. -/
theorem exists_tendsto_of_liminf_lintegral_ne_top {w : C(Y, ℝ)} {ψ : ℕ → Y →ᵇ ℝ}
    (hψ : ∀ (u : ℕ → ProbabilityMeasure Y) (p : ProbabilityMeasure Y),
      (∀ j, Tendsto (fun n ↦ ∫ y, ψ j y ∂(u n : Measure Y)) atTop
        (𝓝 (∫ y, ψ j y ∂(p : Measure Y)))) → Tendsto u atTop (𝓝 p))
    {φ : Y → ℝ≥0∞} (hφ : ∀ M : ℝ≥0, IsCompact {p : WeightedLaw w | ∫⁻ y, φ y ∂p.toMeasure ≤ M})
    {u : ℕ → WeightedLaw w} (hu : liminf (fun n ↦ ∫⁻ y, φ y ∂(u n).toMeasure) atTop ≠ ∞)
    (hl : ∀ j, ∃ l, Tendsto (fun n ↦ ∫ y, ψ j y ∂(u n).toMeasure) atTop (𝓝 l)) :
    ∃ p, Tendsto (fun n ↦ (u n).1) atTop (𝓝 p) := by
  obtain ⟨M, hM, hMtop⟩ := exists_between hu.lt_top
  lift M to ℝ≥0 using hMtop.ne
  obtain ⟨n, hn, hnM⟩ := extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (h := hM))
  obtain ⟨p, -, m, hm, hp⟩ := (hφ M).tendsto_subseq (x := u ∘ n) fun k ↦ (hnM k).le
  refine ⟨p.1, hψ _ _ fun j ↦ ?_⟩
  obtain ⟨l, hlj⟩ := hl j
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
    ((WeightedLaw.continuous_val.tendsto p).comp hp) (ψ j)
  rwa [tendsto_nhds_unique h (hlj.comp (hn.comp hm).tendsto_atTop)]

/-- A sequence of nonnegative functions whose lower limit is almost everywhere at least `F`, and
whose integrals converge to the finite integral of `F`, has a subsequence converging to `F`. -/
theorem exists_strictMono_ae_tendsto_of_le_liminf {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : ℕ → X → ℝ≥0∞} {G : X → ℝ≥0∞} (hF : ∀ n, Measurable (F n)) (hG : Measurable G)
    (hle : ∀ᵐ x ∂μ, G x ≤ liminf (fun n ↦ F n x) atTop) (hGtop : ∫⁻ x, G x ∂μ ≠ ∞)
    (hint : Tendsto (fun n ↦ ∫⁻ x, F n x ∂μ) atTop (𝓝 (∫⁻ x, G x ∂μ))) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ ∀ᵐ x ∂μ, Tendsto (fun n ↦ F (m n) x) atTop (𝓝 (G x)) := by
  have hmin : ∀ᵐ x ∂μ, Tendsto (fun n ↦ min (F n x) (G x)) atTop (𝓝 (G x)) := by
    filter_upwards [hle] with x hx
    refine tendsto_of_le_liminf_of_limsup_le ?_
      (limsup_le_of_le (h := .of_forall fun n ↦ min_le_right _ _))
    refine le_of_forall_lt fun c hc ↦ ?_
    obtain ⟨d, hcd, hd⟩ := exists_between hc
    exact hcd.trans_le (le_liminf_of_le (h := (eventually_lt_of_lt_liminf (hd.trans_le hx)).mono
      fun n hn ↦ le_min hn.le hd.le))
  have hminint : Tendsto (fun n ↦ ∫⁻ x, min (F n x) (G x) ∂μ) atTop (𝓝 (∫⁻ x, G x ∂μ)) :=
    tendsto_lintegral_of_dominated_convergence G (fun n ↦ (hF n).min hG)
      (fun n ↦ ae_of_all _ fun x ↦ min_le_right _ _) hGtop hmin
  set D : ℕ → X → ℝ≥0∞ := fun n x ↦ F n x - min (F n x) (G x)
  have hD (n) : Measurable (D n) := (hF n).sub ((hF n).min hG)
  have hDint : Tendsto (fun n ↦ ∫⁻ x, D n x ∂μ) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.sub hint hminint (Or.inl hGtop)
    rw [tsub_self] at h
    refine h.congr fun n ↦ (lintegral_sub ((hF n).min hG) ?_
      (ae_of_all _ fun x ↦ min_le_left _ _)).symm
    exact ne_top_of_le_ne_top hGtop (lintegral_mono fun x ↦ min_le_right _ _)
  obtain ⟨m, hm, hmD⟩ := extraction_forall_of_eventually
    (P := fun n k ↦ ∫⁻ x, D k x ∂μ < 2⁻¹ ^ n) fun n ↦
      hDint.eventually (gt_mem_nhds (ENNReal.pow_pos (by simp) n))
  refine ⟨m, hm, ?_⟩
  have hsum : ∫⁻ x, ∑' n, D (m n) x ∂μ ≠ ∞ := by
    rw [lintegral_tsum fun n ↦ (hD _).aemeasurable]
    exact ne_top_of_le_ne_top (by simp [ENNReal.tsum_geometric])
      (tsum_le_tsum fun n ↦ (hmD n).le)
  filter_upwards [hmin, ae_lt_top (Measurable.tsum fun n ↦ hD (m n)) hsum] with x h1 h2
  have h := (h1.comp hm.tendsto_atTop).add (ENNReal.tendsto_atTop_zero_of_tsum_ne_top h2.ne)
  rw [add_zero] at h
  exact h.congr fun n ↦ add_tsub_cancel_of_le (min_le_left _ _)

variable {X : Type*} [MeasurableSpace X] {w : C(Y, ℝ)} {μ : Measure X}

omit [PolishSpace Y] [BorelSpace Y] in
/-- A mixture of transport plans is a plan to the mixture of their targets. -/
theorem isTransportPlan_mix {ι : Type*} {s : Finset ι} {a : ι → ℝ≥0} (ha : ∑ i ∈ s, a i = 1)
    {ν : ι → WeightedLaw w} {q : ι → X → WeightedLaw w} (hq : ∀ i, IsTransportPlan μ (ν i) (q i)) :
    IsTransportPlan μ (WeightedLaw.mix s a ha ν) fun x ↦ WeightedLaw.mix s a ha fun i ↦ q i x := by
  have hm := WeightedLaw.measurable_mix s a ha fun i ↦ (hq i).measurable
  refine ⟨hm, Measure.ext fun t ht ↦ ?_⟩
  have h (i) : Measurable fun x ↦ (q i x).toMeasure :=
    WeightedLaw.measurable_toMeasure.comp (hq i).measurable
  rw [Measure.bind_apply (f := fun x ↦ (WeightedLaw.mix s a ha fun i ↦ q i x).toMeasure) ht
    (WeightedLaw.measurable_toMeasure.comp hm).aemeasurable]
  simp only [WeightedLaw.toMeasure_mix, FunLike.coe_sum, Finset.sum_apply,
    smul_apply, ENNReal.smul_def, smul_eq_mul]
  have ht' (i) : Measurable fun x ↦ (q i x).toMeasure t := (Measure.measurable_coe ht).comp (h i)
  rw [lintegral_finsetSum _ fun i _ ↦ (ht' i).const_mul _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lintegral_const_mul _ (ht' i), ← (hq i).bind_eq, Measure.bind_apply ht (h i).aemeasurable]

omit [PolishSpace Y] [BorelSpace Y] in
/-- Integrating against the target of a plan is integrating twice. -/
theorem IsTransportPlan.lintegral_eq {ν : WeightedLaw w} {q : X → WeightedLaw w}
    (hq : IsTransportPlan μ ν q) {f : Y → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂ν.toMeasure = ∫⁻ x, ∫⁻ y, f y ∂(q x).toMeasure ∂μ := by
  rw [← hq.bind_eq]
  exact Measure.lintegral_bind
    (WeightedLaw.measurable_toMeasure.comp hq.measurable).aemeasurable hf.aemeasurable

/-- The almost everywhere weak limit of plans whose targets converge weakly is a mixture
decomposition of the limit. -/
theorem bind_eq_of_ae_tendsto [IsProbabilityMeasure μ] {ν : ℕ → WeightedLaw w}
    {ν₀ : ProbabilityMeasure Y} (hν : Tendsto (fun n ↦ (ν n).1) atTop (𝓝 ν₀))
    {q : ℕ → X → WeightedLaw w} (hq : ∀ n, IsTransportPlan μ (ν n) (q n))
    {r : X → ProbabilityMeasure Y} (hr : Measurable r)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ (q n x).1) atTop (𝓝 (r x))) :
    μ.bind (fun x ↦ (r x : Measure Y)) = ν₀ := by
  have hr' : Measurable fun x ↦ (r x : Measure Y) := measurable_subtype_coe.comp hr
  let κ : ProbabilityTheory.Kernel X Y := ⟨fun x ↦ (r x : Measure Y), hr'⟩
  have : ProbabilityTheory.IsMarkovKernel κ := ⟨fun x ↦ (r x).2⟩
  have : IsProbabilityMeasure (μ.bind fun x ↦ (r x : Measure Y)) :=
    isProbabilityMeasure_bind hr'.aemeasurable (ae_of_all _ fun x ↦ (r x).2)
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ ↦ ?_
  have hcomp (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel κ] :
      ∫ y, φ y ∂μ.bind κ = ∫ x, ∫ y, φ y ∂κ x ∂μ :=
    ProbabilityTheory.Kernel.integral_comp (κ := ProbabilityTheory.Kernel.const Unit μ)
      (η := κ) (a := ()) (φ.integrable _)
  have h1 : Tendsto (fun n ↦ ∫ y, φ y ∂(ν n).toMeasure) atTop
      (𝓝 (∫ y, φ y ∂(ν₀ : Measure Y))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hν φ
  have h2 : Tendsto (fun n ↦ ∫ y, φ y ∂(ν n).toMeasure) atTop
      (𝓝 (∫ x, ∫ y, φ y ∂(r x : Measure Y) ∂μ)) := by
    have hqm (n) : Measurable fun x ↦ (q n x).toMeasure :=
      WeightedLaw.measurable_toMeasure.comp (hq n).measurable
    let κq : ℕ → ProbabilityTheory.Kernel X Y := fun n ↦
      ⟨fun x ↦ (q n x).toMeasure, hqm n⟩
    have : ∀ n, ProbabilityTheory.IsMarkovKernel (κq n) := fun n ↦ ⟨fun x ↦ (q n x).1.2⟩
    have h (n) : ∫ y, φ y ∂(ν n).toMeasure = ∫ x, ∫ y, φ y ∂κq n x ∂μ := by
      rw [← hcomp (κq n), ← (hq n).bind_eq]
      rfl
    simp_rw [h]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖φ‖)
      (fun n ↦ (φ.continuous.stronglyMeasurable.integral_kernel
        (κ := κq n)).aestronglyMeasurable) (integrable_const _)
      (fun n ↦ ae_of_all _ fun x ↦ ?_) ?_
    · have : IsProbabilityMeasure (κq n x) := (q n x).1.2
      exact φ.norm_integral_le_norm _
    · filter_upwards [hlim] with x hx
      exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hx φ
  exact (hcomp κ).trans (tendsto_nhds_unique h2 h1)

/-- Plans whose targets converge and which converge weakly almost everywhere have a subsequence
converging almost everywhere to a plan, in the topology of weighted laws. -/
theorem exists_isTransportPlan_ae_tendsto [IsProbabilityMeasure μ] (hw : ∀ y, 1 ≤ w y)
    {ν : ℕ → WeightedLaw w} {ν₀ : WeightedLaw w} (hν : Tendsto ν atTop (𝓝 ν₀))
    {q : ℕ → X → WeightedLaw w} (hq : ∀ n, IsTransportPlan μ (ν n) (q n))
    (hlim : ∀ᵐ x ∂μ, ∃ p, Tendsto (fun n ↦ (q n x).1) atTop (𝓝 p)) :
    ∃ q₀, IsTransportPlan μ ν₀ q₀ ∧ ∃ m : ℕ → ℕ, StrictMono m ∧
      ∀ᵐ x ∂μ, Tendsto (fun n ↦ q (m n) x) atTop (𝓝 (q₀ x)) := by
  have : Nonempty (ProbabilityMeasure Y) := ⟨ν₀.1⟩
  have hq1 (n) : Measurable fun x ↦ (q n x).1 :=
    WeightedLaw.continuous_val.measurable.comp (hq n).measurable
  obtain ⟨r, hr, hrlim⟩ :=
    measurable_limit_of_tendsto_metrizable_ae (fun n ↦ (hq1 n).aemeasurable) hlim
  rw [WeightedLaw.tendsto_iff] at hν
  have hbind := bind_eq_of_ae_tendsto hν.1 hq hr hrlim
  set W : Y → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (w y)
  have hW : Measurable W := w.continuous.measurable.ennreal_ofReal
  have hw0 (y) : 0 ≤ w y := zero_le_one.trans (hw y)
  have hofReal (p : WeightedLaw w) :
      ENNReal.ofReal (∫ y, w y ∂p.toMeasure) = ∫⁻ y, W y ∂p.toMeasure :=
    WeightedLaw.ofReal_integral_weight hw p
  have hrm : Measurable fun x ↦ (r x : Measure Y) := measurable_subtype_coe.comp hr
  have hGm : Measurable fun x ↦ ∫⁻ y, W y ∂(r x : Measure Y) :=
    (Measure.measurable_lintegral hW).comp hrm
  have hG : ∫⁻ x, ∫⁻ y, W y ∂(r x : Measure Y) ∂μ = ∫⁻ y, W y ∂ν₀.toMeasure := by
    rw [← Measure.lintegral_bind hrm.aemeasurable hW.aemeasurable, hbind]
    rfl
  have hGtop : ∫⁻ x, ∫⁻ y, W y ∂(r x : Measure Y) ∂μ ≠ ∞ := by
    rw [hG, ← hofReal]
    exact ENNReal.ofReal_ne_top
  have hint (p : ProbabilityMeasure Y) (hp : ∫⁻ y, W y ∂(p : Measure Y) < ∞) :
      Integrable w (p : Measure Y) :=
    (lintegral_ofReal_ne_top_iff_integrable w.continuous.aestronglyMeasurable
      (ae_of_all _ hw0)).1 hp.ne
  classical
  set r' : X → ProbabilityMeasure Y :=
    fun x ↦ if ∫⁻ y, W y ∂(r x : Measure Y) < ∞ then r x else ν₀.1
  have hr' (x) : Integrable w (r' x : Measure Y) := by
    simp only [r']
    split_ifs with h
    exacts [hint _ h, ν₀.2]
  set q₀ : X → WeightedLaw w := fun x ↦ ⟨r' x, hr' x⟩
  have hae : ∀ᵐ x ∂μ, (q₀ x).1 = r x := by
    filter_upwards [ae_lt_top hGm hGtop] with x hx
    exact ite_eq_left hx
  have hq₀ : IsTransportPlan μ ν₀ q₀ := by
    refine ⟨Measurable.subtype_mk (Measurable.ite (measurableSet_lt hGm measurable_const)
      hr measurable_const), ?_⟩
    refine (Measure.bind_congr_right ?_).trans hbind
    filter_upwards [hae] with x hx
    exact congrArg ProbabilityMeasure.toMeasure hx
  have hHm (n) : Measurable fun x ↦ ∫⁻ y, W y ∂(q n x).toMeasure :=
    (Measure.measurable_lintegral hW).comp
      (WeightedLaw.measurable_toMeasure.comp (hq n).measurable)
  have hG₀m : Measurable fun x ↦ ∫⁻ y, W y ∂(q₀ x).toMeasure :=
    (Measure.measurable_lintegral hW).comp
      (WeightedLaw.measurable_toMeasure.comp hq₀.measurable)
  have hle : ∀ᵐ x ∂μ, ∫⁻ y, W y ∂(q₀ x).toMeasure ≤
      liminf (fun n ↦ ∫⁻ y, W y ∂(q n x).toMeasure) atTop := by
    filter_upwards [hae, hrlim] with x hx hxl
    rw [← hx] at hxl
    exact lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure w.continuous
      hw0 fun G hG ↦ ProbabilityMeasure.le_liminf_measure_open_of_tendsto hxl hG
  have htot : Tendsto (fun n ↦ ∫⁻ x, ∫⁻ y, W y ∂(q n x).toMeasure ∂μ) atTop
      (𝓝 (∫⁻ x, ∫⁻ y, W y ∂(q₀ x).toMeasure ∂μ)) := by
    simp_rw [← (hq _).lintegral_eq hW, ← hq₀.lintegral_eq hW, ← hofReal]
    exact ENNReal.tendsto_ofReal hν.2
  have htop : ∫⁻ x, ∫⁻ y, W y ∂(q₀ x).toMeasure ∂μ ≠ ∞ := by
    rw [← hq₀.lintegral_eq hW, ← hofReal]
    exact ENNReal.ofReal_ne_top
  obtain ⟨m, hm, hmlim⟩ := exists_strictMono_ae_tendsto_of_le_liminf hHm hG₀m hle htop htot
  refine ⟨q₀, hq₀, m, hm, ?_⟩
  filter_upwards [hae, hrlim, hmlim] with x hx hxr hxm
  rw [WeightedLaw.tendsto_iff, hx]
  refine ⟨hxr.comp hm.tendsto_atTop, ?_⟩
  have htr (p : WeightedLaw w) : (∫⁻ y, W y ∂p.toMeasure).toReal = ∫ y, w y ∂p.toMeasure := by
    rw [← hofReal, ENNReal.toReal_ofReal (integral_nonneg hw0)]
  have hfin : ∫⁻ y, W y ∂(q₀ x).toMeasure ≠ ∞ := by
    rw [← hofReal]
    exact ENNReal.ofReal_ne_top
  simpa only [Function.comp_def, htr] using (ENNReal.tendsto_toReal hfin).comp hxm

/-- Plans with converging targets have convex combinations of later terms that converge almost
everywhere to a plan, in the topology of weighted laws. -/
theorem exists_mix_isTransportPlan_ae_tendsto [IsProbabilityMeasure μ] (hw : ∀ y, 1 ≤ w y)
    {ν : ℕ → WeightedLaw w} {ν₀ : WeightedLaw w} (hν : Tendsto ν atTop (𝓝 ν₀))
    {q : ℕ → X → WeightedLaw w} (hq : ∀ n, IsTransportPlan μ (ν n) (q n)) :
    ∃ (s : ℕ → Finset ℕ) (a : ℕ → ℕ → ℝ≥0) (ha : ∀ n, ∑ k ∈ s n, a n k = 1)
      (q₀ : X → WeightedLaw w) (m : ℕ → ℕ), (∀ n, ∀ k ∈ s n, n ≤ k) ∧ StrictMono m ∧
      IsTransportPlan μ ν₀ q₀ ∧ ∀ᵐ x ∂μ,
        Tendsto (fun n ↦ WeightedLaw.mix (s (m n)) (a (m n)) (ha _) fun k ↦ q k x) atTop
          (𝓝 (q₀ x)) := by
  obtain ⟨ψ, hψ1, hψ⟩ := exists_seq_forall_tendsto_integral_imp (Y := Y)
  have hqm (k) : Measurable fun x ↦ (q k x).toMeasure :=
    WeightedLaw.measurable_toMeasure.comp (hq k).measurable
  obtain ⟨s, b, hs, hb, hblim⟩ := exists_convexCombination_ae_tendsto_of_countable_abs_le_one
    (μ := μ) (f := fun j k x ↦ ∫ y, ψ j y ∂(q k x).toMeasure)
    (fun j k ↦ by
      let κ : ProbabilityTheory.Kernel X Y := ⟨fun x ↦ (q k x).toMeasure, hqm k⟩
      have : ProbabilityTheory.IsMarkovKernel κ := ⟨fun x ↦ (q k x).1.2⟩
      exact ((ψ j).continuous.stronglyMeasurable.integral_kernel (κ := κ)).measurable)
    (fun j k x ↦ by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ (hψ1 j))).trans ?_
      simp)
  set a : ℕ → ℕ → ℝ≥0 := fun n k ↦ (b n k).toNNReal
  have hab (n k) (hk : k ∈ s n) : (a n k : ℝ) = b n k := Real.coe_toNNReal _ (hs n k hk).2
  have ha (n) : ∑ k ∈ s n, a n k = 1 := by
    rw [← NNReal.coe_inj, NNReal.coe_sum, Finset.sum_congr rfl (hab n), hb n, NNReal.coe_one]
  have hmix (n) (p : ℕ → WeightedLaw w) {f : Y → ℝ} (hf : ∀ k, Integrable f (p k).toMeasure) :
      ∫ y, f y ∂(WeightedLaw.mix (s n) (a n) (ha n) p).toMeasure
        = ∑ k ∈ s n, b n k * ∫ y, f y ∂(p k).toMeasure := by
    rw [WeightedLaw.integral_mix _ _ _ _ hf]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [hab n k hk]
  set ν' := fun n ↦ WeightedLaw.mix (s n) (a n) (ha n) ν
  have hν' : Tendsto ν' atTop (𝓝 ν₀) := by
    rw [WeightedLaw.tendsto_iff] at hν ⊢
    refine ⟨hψ _ _ fun j ↦ ?_, ?_⟩
    · refine (tendsto_sum_mul_of_forall_le
        (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hν.1 (ψ j)) hs hb).congr
          fun n ↦ ?_
      exact (hmix n ν fun k ↦ (ψ j).integrable _).symm
    · exact (tendsto_sum_mul_of_forall_le hν.2 hs hb).congr fun n ↦
        (hmix n ν fun k ↦ (ν k).2).symm
  have hq' (n) := isTransportPlan_mix (s := s n) (ha n) hq
  have hν'1 := (WeightedLaw.tendsto_iff.1 hν').1
  obtain ⟨V, hVlsc, hVν, -, hVc⟩ := WeightedLaw.exists_lintegral_le_one_isCompact hw hν
  have hV : Measurable V := hVlsc.measurable
  have hVν' (n) : ∫⁻ y, V y ∂(ν' n).toMeasure ≤ 1 := by
    rw [WeightedLaw.lintegral_mix]
    refine (Finset.sum_le_sum fun k _ ↦ mul_le_mul_right (hVν k) _).trans_eq ?_
    rw [← Finset.sum_mul, ← ENNReal.ofNNReal_finsetSum, ha n, ENNReal.coe_one, one_mul]
  have hVm (n) : Measurable fun x ↦
      ∫⁻ y, V y ∂(WeightedLaw.mix (s n) (a n) (ha n) fun k ↦ q k x).toMeasure :=
    (Measure.measurable_lintegral hV).comp
      (WeightedLaw.measurable_toMeasure.comp (hq' n).measurable)
  have hfatou : ∫⁻ x, liminf (fun n ↦
      ∫⁻ y, V y ∂(WeightedLaw.mix (s n) (a n) (ha n) fun k ↦ q k x).toMeasure) atTop ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top
      ((lintegral_liminf_le hVm).trans (liminf_le_of_frequently_le' (.of_forall fun n ↦ ?_)))
    rw [← (hq' n).lintegral_eq hV]
    exact hVν' n
  have hlim : ∀ᵐ x ∂μ, ∃ p, Tendsto
      (fun n ↦ (WeightedLaw.mix (s n) (a n) (ha n) fun k ↦ q k x).1) atTop (𝓝 p) := by
    filter_upwards [hblim, ae_lt_top (.liminf hVm) hfatou] with x hx hxV
    refine exists_tendsto_of_liminf_lintegral_ne_top hψ hVc hxV.ne fun j ↦ ?_
    obtain ⟨l, hl⟩ := hx j
    exact ⟨l, hl.congr fun n ↦ (hmix n _ fun k ↦ (ψ j).integrable _).symm⟩
  obtain ⟨q₀, hq₀, m, hm, hmlim⟩ := exists_isTransportPlan_ae_tendsto hw hν' hq' hlim
  exact ⟨s, a, ha, q₀, m, fun n k hk ↦ (hs n k hk).1, hm, hq₀, hmlim⟩

/-- **The cost of a plan is lower semicontinuous.** Let the weight be at least one and the cost
jointly measurable, and convex and lower semicontinuous in the conditional law. If the targets
`ν n` converge and `q n` are plans from `μ` to `ν n`, there is a plan to the limit whose cost is at
most the lower limit of the costs. -/
theorem exists_isTransportPlan_lintegral_le_liminf {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {w : C(Y, ℝ)} (hw : ∀ y, 1 ≤ w y) {C : X → WeightedLaw w → ℝ≥0∞}
    (hCm : Measurable (Function.uncurry C)) (hC : ∀ x, LowerSemicontinuous (C x))
    (hCc : ∀ x, WeightedLaw.IsConvex (C x)) {ν : ℕ → WeightedLaw w} {ν₀ : WeightedLaw w}
    (hν : Tendsto ν atTop (𝓝 ν₀)) {q : ℕ → X → WeightedLaw w}
    (hq : ∀ n, IsTransportPlan μ (ν n) (q n)) :
    ∃ q₀, IsTransportPlan μ ν₀ q₀ ∧
      ∫⁻ x, C x (q₀ x) ∂μ ≤ liminf (fun n ↦ ∫⁻ x, C x (q n x) ∂μ) atTop := by
  obtain ⟨φ, hL, hφ⟩ := exists_seq_tendsto_liminf
    (f := atTop) (u := fun n ↦ ∫⁻ x, C x (q n x) ∂μ)
  set L := liminf (fun n ↦ ∫⁻ x, C x (q n x) ∂μ) atTop
  obtain ⟨s, a, ha, q₀, m, hs, hm, hq₀, hlim⟩ :=
    exists_mix_isTransportPlan_ae_tendsto hw (hν.comp hφ) fun n ↦ hq (φ n)
  refine ⟨q₀, hq₀, ?_⟩
  have hCq (k) : Measurable fun x ↦ C x (q (φ k) x) :=
    hCm.comp (measurable_id.prodMk (hq (φ k)).measurable)
  set S : ℕ → X → ℝ≥0∞ := fun n x ↦ ∑ k ∈ s (m n), a (m n) k * C x (q (φ k) x)
  have hS (n) : Measurable (S n) := Finset.measurable_fun_sum _ fun k _ ↦ (hCq k).const_mul _
  have hpt : ∀ᵐ x ∂μ, C x (q₀ x) ≤ liminf (fun n ↦ S n x) atTop := by
    filter_upwards [hlim] with x hx
    exact ((hC x).le_liminf _).trans ((liminf_le_liminf_of_le hx).trans (liminf_le_liminf
      (.of_forall fun n ↦ (hCc x).le_sum _ _ _ (ha _) (WeightedLaw.toMeasure_mix _ _ _ _))))
  refine (lintegral_mono_ae hpt).trans ((lintegral_liminf_le hS).trans ?_)
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hL.eventually (gt_mem_nhds hb))
  refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [lintegral_finsetSum _ fun k _ ↦ (hCq k).const_mul _]
  simp_rw [lintegral_const_mul _ (hCq _)]
  refine (Finset.sum_le_sum fun k hk ↦ mul_le_mul_right
    (hN k ((hn.trans (hm.id_le n)).trans (hs _ k hk))).le _).trans_eq ?_
  rw [← Finset.sum_mul, ← ENNReal.ofNNReal_finsetSum, ha, ENNReal.coe_one, one_mul]

end MathFinLib
