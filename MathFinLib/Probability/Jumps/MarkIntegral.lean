/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.Order.Cadlag

/-!
# Integrals over times and marks as processes

A measure `m ω` on `ℝ × E` which depends on the scenario `ω` describes marks `x` at times `s`: the
jumps of a process, the points of a Poisson random measure, or a deterministic density `dt ⊗ ν`. The
integral of a field `G ((s, ω), x)` over `(0, t] × E` against `m ω` is a process in `t`, with values
in a real normed space. In a scenario in which the field is integrable over bounded times the path
is càdlàg, its left limit at `t` is the integral over `(0, t) × E`, and its jump at `t` is the
integral over the marks at the time `t`.

Nothing is assumed on `m` here. With `m = ∑ δ_(Tᵢ, Yᵢ)` and `G = x` the process is a sum of jumps
`∑ Yᵢ 1_{Tᵢ ≤ t}`; with an indicator of a set `A` of marks as a factor only the jumps in `A` are
counted (`markIntegral_indicator`).

## Main definitions

* `markPoint`: the point of the space of times, scenarios and marks over a pair of time and mark.
* `markIntegral`: the integral over `(0, t] × E` as a process.
* `IsMarkIntegrable`: a field is integrable over bounded times in a scenario.

## Main results

* `IsMarkIntegrable.tendsto_nhdsLT`, `IsMarkIntegrable.isCadlag`: left limits and regularity of the
  paths.
* `IsMarkIntegrable.sub_leftLim`: the jump of an integral at a time.
* `markIntegral_sub`: the increments.
* `isMarkIntegrable_indicator_iff`, `markIntegral_indicator`: marks in a given set.

## References

* [J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*][JacodShiryaev2003],
  chapter II
* [R. Cont and P. Tankov, *Financial Modelling with Jump Processes*][ContTankov2004], chapter 2

## Tags

random measure, marked point process, integral against a random measure, càdlàg path, jump,
MSC 60G57, MSC 60G55
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory Set Filter
open scoped NNReal Topology

variable {Ω E F : Type*} {mE : MeasurableSpace E} [NormedAddCommGroup F]
  {m : Ω → Measure (ℝ × E)} {G : (ℝ≥0 × Ω) × E → F} {ω : Ω} {s t : ℝ≥0}

/-- The point `((s, ω), x)` of the space of times, scenarios and marks which belongs to the point
`(s, x)` of a random measure in the scenario `ω`. -/
def markPoint (ω : Ω) (z : ℝ × E) : (ℝ≥0 × Ω) × E := ((z.1.toNNReal, ω), z.2)

theorem measurable_markPoint_uncurry {mΩ : MeasurableSpace Ω} :
    Measurable fun p : Ω × (ℝ × E) ↦ (markPoint p.1 p.2 : (ℝ≥0 × Ω) × E) := by
  unfold markPoint
  fun_prop

/-- `G` is integrable over `(0, t] × E` against `m ω` for every `t`. -/
def IsMarkIntegrable (m : Ω → Measure (ℝ × E)) (G : (ℝ≥0 × Ω) × E → F) (ω : Ω) : Prop :=
  ∀ t : ℝ≥0, IntegrableOn (fun z ↦ G (markPoint ω z)) (Ioc (0 : ℝ) t ×ˢ univ) (m ω)

private theorem indicator_markPoint (A : Set E) (z : ℝ × E) :
    (univ ×ˢ A).indicator G (markPoint ω z) =
      (univ ×ˢ A).indicator (fun z ↦ G (markPoint ω z)) z := by
  by_cases hz : z.2 ∈ A <;> simp [markPoint, hz]

/-- A field which is cut to the marks in `A` is integrable over bounded times if and only if the
field is integrable over `(0, t] × A` for every `t`. -/
theorem isMarkIntegrable_indicator_iff {A : Set E} (hA : MeasurableSet A) :
    IsMarkIntegrable m ((univ ×ˢ A).indicator G) ω ↔
      ∀ t : ℝ≥0, IntegrableOn (fun z ↦ G (markPoint ω z)) (Ioc (0 : ℝ) t ×ˢ A) (m ω) := by
  refine forall_congr' fun t ↦ ?_
  simp only [indicator_markPoint]
  rw [IntegrableOn, integrable_indicator_iff (MeasurableSet.univ.prod hA), IntegrableOn,
    Measure.restrict_restrict (MeasurableSet.univ.prod hA), prod_inter_prod, univ_inter, inter_univ,
    IntegrableOn]

/-! ### The integral as a process -/

variable [NormedSpace ℝ F]

/-- The integral `∫_{(0, t] × E} G(s, ω, x) m(ω; ds, dx)` against the random measure `m`. -/
noncomputable def markIntegral (m : Ω → Measure (ℝ × E)) (G : (ℝ≥0 × Ω) × E → F) (t : ℝ≥0)
    (ω : Ω) : F :=
  ∫ z in Ioc (0 : ℝ) t ×ˢ univ, G (markPoint ω z) ∂m ω

@[simp]
theorem markIntegral_zero_time : markIntegral m G 0 ω = 0 := by
  simp [markIntegral]

/-- The integral of a field which is cut to the marks in `A` is the integral over `(0, t] × A`. -/
theorem markIntegral_indicator {A : Set E} (hA : MeasurableSet A) (t : ℝ≥0) :
    markIntegral m ((univ ×ˢ A).indicator G) t ω =
      ∫ z in Ioc (0 : ℝ) t ×ˢ A, G (markPoint ω z) ∂m ω := by
  simp only [markIntegral, indicator_markPoint]
  rw [setIntegral_indicator (MeasurableSet.univ.prod hA), prod_inter_prod, univ_inter, inter_univ]

/-! ### Paths -/

/-- The integrals over `(0, s] × E` converge along a filter if each point is in or out of the boxes
from some place on. -/
private theorem IsMarkIntegrable.tendsto_of_eventually (h : IsMarkIntegrable m G ω)
    {l : Filter ℝ≥0} [l.IsCountablyGenerated] {T : ℝ≥0} (hT : ∀ᶠ s in l, s ≤ T) {S : Set (ℝ × E)}
    (hS : MeasurableSet S) (hl : ∀ z : ℝ × E, ∀ᶠ s : ℝ≥0 in l, z.1 ∈ Ioc (0 : ℝ) s ↔ z ∈ S) :
    Tendsto (markIntegral m G · ω) l (𝓝 (∫ z in S, G (markPoint ω z) ∂m ω)) := by
  have h1 (s : ℝ≥0) : MeasurableSet (Ioc (0 : ℝ) s ×ˢ (univ : Set E)) :=
    measurableSet_Ioc.prod MeasurableSet.univ
  simp only [markIntegral, ← integral_indicator (h1 _), ← integral_indicator hS]
  refine tendsto_integral_filter_of_dominated_convergence
    ((Ioc (0 : ℝ) T ×ˢ univ).indicator fun z ↦ ‖G (markPoint ω z)‖)
    (.of_forall fun s ↦ (aestronglyMeasurable_indicator_iff (h1 s)).2 (h s).aestronglyMeasurable)
    ?_ ((integrable_indicator_iff (h1 T)).2 (h T).norm)
    (ae_of_all _ fun z ↦ tendsto_const_nhds.congr' ?_)
  · filter_upwards [hT] with s hs
    refine ae_of_all _ fun z ↦ ?_
    rw [norm_indicator_eq_indicator_norm]
    exact indicator_le_indicator_of_subset (prod_mono (Ioc_subset_Ioc_right
      (NNReal.coe_le_coe.2 hs)) le_rfl) (fun _ ↦ norm_nonneg _) z
  · filter_upwards [hl z] with s hs
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz, indicator_of_mem (mk_mem_prod (hs.2 hz) trivial)]
    · rw [indicator_of_notMem hz,
        indicator_of_notMem fun hz' : _ ∈ Ioc (0 : ℝ) s ×ˢ univ ↦ hz (hs.1 hz'.1)]

/-- The left limit of `∫_{(0, s] × E} G dm` at `t` is the integral over `(0, t) × E`. -/
theorem IsMarkIntegrable.tendsto_nhdsLT (h : IsMarkIntegrable m G ω) (t : ℝ≥0) :
    Tendsto (markIntegral m G · ω) (𝓝[<] t)
      (𝓝 (∫ z in Ioo (0 : ℝ) t ×ˢ univ, G (markPoint ω z) ∂m ω)) := by
  refine h.tendsto_of_eventually (T := t) ?_ (measurableSet_Ioo.prod MeasurableSet.univ) fun z ↦ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs using (show s < t from hs).le
  · by_cases hz : z.1 < t
    · have h1 : ∀ᶠ s : ℝ≥0 in 𝓝[<] t, z.1 < s :=
        (NNReal.continuous_coe.tendsto t |>.eventually_const_lt hz).filter_mono
          nhdsWithin_le_nhds
      filter_upwards [h1] with s hs
      simp [hz, hs.le]
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have h2 : (s : ℝ) < t := NNReal.coe_lt_coe.2 hs
      simp [hz, h2.trans_le (not_lt.1 hz)]

/-- **The paths of an integral against a random measure are càdlàg** where the integral exists. -/
theorem IsMarkIntegrable.isCadlag (h : IsMarkIntegrable m G ω) :
    IsCadlag (markIntegral m G · ω) := by
  refine ⟨fun t ↦ ?_, fun t ↦ ⟨_, h.tendsto_nhdsLT t⟩⟩
  refine h.tendsto_of_eventually (T := t + 1) ?_
    (measurableSet_Ioc.prod MeasurableSet.univ) fun z ↦ ?_
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_add_one t))] with s hs
    exact (show s < t + 1 from hs).le
  · by_cases hz : z.1 ≤ t
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have h2 : (t : ℝ) < s := NNReal.coe_lt_coe.2 hs
      simp [hz, hz.trans h2.le]
    · have h1 : ∀ᶠ s : ℝ≥0 in 𝓝[>] t, (s : ℝ) < z.1 :=
        (NNReal.continuous_coe.tendsto t |>.eventually_lt_const (not_le.1 hz)).filter_mono
          nhdsWithin_le_nhds
      filter_upwards [h1] with s hs
      simp [hz, hs]

/-- The increment of an integral over `(s, t]` is the integral over `(s, t] × E`. -/
theorem markIntegral_sub (hst : s ≤ t)
    (h : IntegrableOn (fun z ↦ G (markPoint ω z)) (Ioc (0 : ℝ) t ×ˢ univ) (m ω)) :
    markIntegral m G t ω - markIntegral m G s ω =
      ∫ z in Ioc (s : ℝ) t ×ˢ univ, G (markPoint ω z) ∂m ω := by
  have hu : Ioc (0 : ℝ) t ×ˢ (univ : Set E) = Ioc (0 : ℝ) s ×ˢ univ ∪ Ioc (s : ℝ) t ×ˢ univ := by
    rw [← union_prod, Ioc_union_Ioc_eq_Ioc (NNReal.coe_nonneg s) (NNReal.coe_le_coe.2 hst)]
  have hd : Disjoint (Ioc (0 : ℝ) s ×ˢ (univ : Set E)) (Ioc (s : ℝ) t ×ˢ univ) :=
    disjoint_prod.2 (.inl (Ioc_disjoint_Ioc_of_le le_rfl))
  rw [hu] at h
  rw [markIntegral, markIntegral, hu, setIntegral_union hd
    (measurableSet_Ioc.prod MeasurableSet.univ) h.left_of_union h.right_of_union,
    add_sub_cancel_left]

/-- **The jump of an integral** `∫_{(0, t]} ∫ G dm` at the time `t > 0` is the integral over the
marks at this time. -/
theorem IsMarkIntegrable.sub_leftLim (h : IsMarkIntegrable m G ω) (ht : 0 < t) :
    markIntegral m G t ω - Function.leftLim (markIntegral m G · ω) t =
      ∫ z in {(t : ℝ)} ×ˢ univ, G (markPoint ω z) ∂m ω := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  have h1 : (Ioc (0 : ℝ) t ×ˢ univ : Set (ℝ × E)) = Ioo (0 : ℝ) t ×ˢ univ ∪ {(t : ℝ)} ×ˢ univ := by
    rw [← union_prod, Ioo_union_right (NNReal.coe_pos.2 ht)]
  have h2 := h t
  rw [h1] at h2
  rw [leftLim_eq_of_tendsto (h.tendsto_nhdsLT t), markIntegral, h1,
    setIntegral_union (disjoint_prod.2 (.inl (by simp)))
      ((measurableSet_singleton _).prod MeasurableSet.univ) h2.left_of_union h2.right_of_union,
    add_sub_cancel_left]

end MathFinLib
