/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Laws.WeakTransport.Compactness
public import MathFinLib.Probability.Analysis.UpperSemianalytic

/-!
# Weak optimal transport: existence and duality

The cost of a plan from `μ` to `ν` depends on the conditional law of the target given the source. If
the cost is jointly measurable, and convex and lower semicontinuous in that law, an optimal plan
exists and the least cost is the supremum of `∫ R_ψ dμ - ∫ ψ dν` over continuous test functions `ψ`.

## Main definitions

* `weakTransportCost`: the least cost of a transport plan from `μ` to `ν`.
* `costTransform`: the transform `R_ψ` of a test function under the cost.

## Main results

* `exists_isTransportPlan_lintegral_eq`: an optimal plan exists.
* `isConvex_weakTransportCost`, `lowerSemicontinuous_weakTransportCost`: the least cost is convex
  and lower semicontinuous in the target.
* `aemeasurable_costTransform`: the transform is a.e. measurable.
* `exists_weakTransportCost_add_le`: the infimum over targets may be taken inside the integral.
* `weakTransportCost_eq_iSup`: duality.

## References

* [J. Backhoff-Veraguas, M. Beiglböck and G. Pammer, *Existence, duality, and cyclical monotonicity
  for weak transport costs*][BackhoffBeiglbockPammer2019]. The proofs here are different.

## Tags

weak optimal transport, duality, MSC 49Q22, MSC 60B10
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace MathFinLib

variable {X : Type*} [MeasurableSpace X] {Y : Type*} [TopologicalSpace Y] [PolishSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] {w : C(Y, ℝ)} {μ : Measure X} [IsProbabilityMeasure μ]
  {C : X → WeightedLaw w → ℝ≥0∞}

/-- The least cost of a transport plan from `μ` to `ν`, when the cost depends on the conditional law
of the target. -/
noncomputable def weakTransportCost (μ : Measure X) (C : X → WeightedLaw w → ℝ≥0∞)
    (ν : WeightedLaw w) : ℝ≥0∞ :=
  ⨅ (q : X → WeightedLaw w) (_ : IsTransportPlan μ ν q), ∫⁻ x, C x (q x) ∂μ

/-- The transform of `ψ` under the cost: the least value of `∫ ψ dp + C x p` over the laws `p`. -/
noncomputable def costTransform (C : X → WeightedLaw w → ℝ≥0∞) (ψ : Y → ℝ) (x : X) : ℝ≥0∞ :=
  ⨅ p : WeightedLaw w, ∫⁻ y, ENNReal.ofReal (ψ y) ∂p.toMeasure + C x p

omit [PolishSpace Y] [BorelSpace Y] in
/-- The constant plan. -/
theorem isTransportPlan_const (μ : Measure X) [IsProbabilityMeasure μ] (ν : WeightedLaw w) :
    IsTransportPlan μ ν fun _ ↦ ν := by
  exact ⟨measurable_const, by simp [Measure.bind_const]⟩

omit [PolishSpace Y] [BorelSpace Y] [IsProbabilityMeasure μ] in
/-- The least cost is at most the cost of any plan. -/
theorem weakTransportCost_le {ν : WeightedLaw w} {q : X → WeightedLaw w}
    (hq : IsTransportPlan μ ν q) : weakTransportCost μ C ν ≤ ∫⁻ x, C x (q x) ∂μ := by
  rw [weakTransportCost]
  exact iInf₂_le_of_le q hq le_rfl

/-- **An optimal plan exists** if the cost is jointly measurable, and convex and lower
semicontinuous in the conditional law, and the weight is at least one. -/
theorem exists_isTransportPlan_lintegral_eq (hw : ∀ y, 1 ≤ w y)
    (hCm : Measurable (Function.uncurry C)) (hC : ∀ x, LowerSemicontinuous (C x))
    (hCc : ∀ x, WeightedLaw.IsConvex (C x)) (ν : WeightedLaw w) :
    ∃ q, IsTransportPlan μ ν q ∧ ∫⁻ x, C x (q x) ∂μ = weakTransportCost μ C ν := by
  set S := (fun q ↦ ∫⁻ x, C x (q x) ∂μ) '' {q | IsTransportPlan μ ν q} with hS
  have hV : weakTransportCost μ C ν = sInf S := by rw [hS, sInf_image]; rfl
  obtain ⟨u, -, hu, huS⟩ := exists_seq_tendsto_sInf
    (S := S) ⟨_, _, isTransportPlan_const μ ν, rfl⟩ (OrderBot.bddBelow _)
  choose q hq hqu using huS
  obtain ⟨q₀, hq₀, hle⟩ := exists_isTransportPlan_lintegral_le_liminf hw hCm hC hCc
    (tendsto_const_nhds (x := ν)) hq
  simp only [hqu] at hle
  rw [hu.liminf_eq, ← hV] at hle
  exact ⟨q₀, hq₀, hle.antisymm (weakTransportCost_le hq₀)⟩

omit [PolishSpace Y] [BorelSpace Y] in
/-- The least cost is convex in the target. -/
theorem isConvex_weakTransportCost (hCm : Measurable (Function.uncurry C))
    (hCc : ∀ x, WeightedLaw.IsConvex (C x)) : WeightedLaw.IsConvex (weakTransportCost μ C) := by
  intro p p' r a b hab hr
  have hV : ∀ ν : WeightedLaw w, weakTransportCost μ C ν =
      ⨅ q : {q // IsTransportPlan μ ν q}, ∫⁻ x, C x (q.1 x) ∂μ := fun ν ↦ by
    rw [weakTransportCost, iInf_subtype']
  have hne : ∀ ν : WeightedLaw w, Nonempty {q // IsTransportPlan μ ν q} :=
    fun ν ↦ ⟨⟨_, isTransportPlan_const μ ν⟩⟩
  have := hne p
  have := hne p'
  rw [hV p, hV p', ENNReal.mul_iInf (by simp), ENNReal.mul_iInf (by simp)]
  refine ENNReal.le_iInf_add_iInf fun q q' ↦ ?_
  have hab' : ∑ i, ![a, b] i = 1 := by simpa using hab
  have hr' : WeightedLaw.mix _ _ hab' ![p, p'] = r := WeightedLaw.ext <| by
    simp [WeightedLaw.toMeasure_mix, hr]
  set m : X → WeightedLaw w := fun x ↦ WeightedLaw.mix _ _ hab' fun i ↦ ![q.1, q'.1] i x
  have hplan : IsTransportPlan μ r m := hr' ▸ isTransportPlan_mix hab'
    (ν := ![p, p']) (q := ![q.1, q'.1]) fun i ↦ by fin_cases i; exacts [q.2, q'.2]
  have hc : ∀ q : X → WeightedLaw w, Measurable q → Measurable fun x ↦ C x (q x) :=
    fun q hq ↦ hCm.comp (measurable_id.prodMk hq)
  calc weakTransportCost μ C r ≤ ∫⁻ x, C x (m x) ∂μ := weakTransportCost_le hplan
    _ ≤ ∫⁻ x, a * C x (q.1 x) + b * C x (q'.1 x) ∂μ :=
      lintegral_mono fun x ↦ hCc x _ _ _ a b hab (by simp [m, WeightedLaw.toMeasure_mix])
    _ = _ := by
      rw [lintegral_add_left ((hc _ q.2.measurable).const_mul _),
        lintegral_const_mul _ (hc _ q.2.measurable), lintegral_const_mul _ (hc _ q'.2.measurable)]

/-- The least cost is lower semicontinuous in the target. -/
theorem lowerSemicontinuous_weakTransportCost (hw : ∀ y, 1 ≤ w y)
    (hCm : Measurable (Function.uncurry C)) (hC : ∀ x, LowerSemicontinuous (C x))
    (hCc : ∀ x, WeightedLaw.IsConvex (C x)) : LowerSemicontinuous (weakTransportCost μ C) := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun r ↦ IsSeqClosed.isClosed ?_
  intro u ν hu hlim
  choose q hq hqu using fun n ↦ exists_isTransportPlan_lintegral_eq (μ := μ) hw hCm hC hCc (u n)
  obtain ⟨q₀, hq₀, hle⟩ := exists_isTransportPlan_lintegral_le_liminf hw hCm hC hCc hlim hq
  refine (weakTransportCost_le hq₀).trans (hle.trans ?_)
  exact liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦ (hqu n).trans_le (hu n))

omit [PolishSpace Y] [IsProbabilityMeasure μ] in
/-- **Weak duality.** The integral of the transform of `ψ` is at most the least cost to `ν` plus
`∫ ψ⁺ dν`. -/
theorem lintegral_costTransform_le {ψ : C(Y, ℝ)} {ν : WeightedLaw w} :
    ∫⁻ x, costTransform C ψ x ∂μ ≤
      weakTransportCost μ C ν + ∫⁻ y, ENNReal.ofReal (ψ y) ∂ν.toMeasure := by
  rw [weakTransportCost, iInf_subtype', ENNReal.iInf_add]
  refine le_iInf fun ⟨q, hq⟩ ↦ ?_
  have hf : Measurable fun y ↦ ENNReal.ofReal (ψ y) := by fun_prop
  rw [hq.lintegral_eq hf, ← lintegral_add_right]
  · refine lintegral_mono fun x ↦ ?_
    rw [add_comm]
    exact iInf_le _ (q x)
  · exact (Measure.measurable_lintegral hf).comp (WeightedLaw.measurable_toMeasure.comp
      hq.measurable)

/-- The negated cost of choosing the law `z.2` at the point `z.1`, as a function to maximise. -/
private noncomputable def negCost (C : X → WeightedLaw w → ℝ≥0∞) (ψ : Y → ℝ)
    (z : X × WeightedLaw w) : EReal :=
  -((∫⁻ y, ENNReal.ofReal (ψ y) ∂z.2.toMeasure + C z.1 z.2 : ℝ≥0∞) : EReal)

omit [PolishSpace Y] [BorelSpace Y] [MeasurableSpace X] in
private theorem neg_sectionSup_negCost (ψ : Y → ℝ) (x : X) :
    -sectionSup (negCost C ψ) univ x = (costTransform C ψ x : EReal) := by
  have h0 : 0 ≤ -sectionSup (negCost C ψ) univ x := by
    rw [← neg_zero (G := EReal), EReal.neg_le_neg_iff]
    exact iSup₂_le fun p _ ↦
      (EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_nonneg _)).trans_eq neg_zero
  refine le_antisymm ?_ ?_
  · rw [← EReal.coe_toENNReal h0, EReal.coe_ennreal_le_coe_ennreal_iff]
    refine le_iInf fun p ↦ ?_
    rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_toENNReal h0, EReal.neg_le]
    exact le_sectionSup (f := negCost C ψ) (A := univ) (mem_univ (x, p))
  · rw [EReal.le_neg]
    refine iSup₂_le fun p _ ↦ ?_
    rw [negCost, EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
    exact iInf_le _ p

omit [PolishSpace Y] in
private theorem isUpperSemianalyticOn_negCost (hCm : Measurable (Function.uncurry C))
    (ψ : C(Y, ℝ)) : IsUpperSemianalyticOn (negCost C ψ) univ := by
  have hf : Measurable fun y ↦ ENNReal.ofReal (ψ y) := by fun_prop
  have h : Measurable (negCost C ψ) :=
    ((((Measure.measurable_lintegral hf).comp WeightedLaw.measurable_toMeasure).comp
      measurable_snd).add hCm).coe_ereal_ennreal.neg
  exact isUpperSemianalyticOn_univ.2 h.isUpperSemianalytic

omit [IsProbabilityMeasure μ] in
/-- The transform of a test function is a.e. measurable. -/
theorem aemeasurable_costTransform [SFinite μ] (hCm : Measurable (Function.uncurry C))
    (ψ : C(Y, ℝ)) : AEMeasurable (costTransform C ψ) μ := by
  have h := (isUpperSemianalyticOn_negCost hCm ψ
    ).isUpperSemianalytic_sectionSup.aemeasurable_of_sFinite μ
  refine h.neg.ereal_toENNReal.congr (ae_of_all _ fun x ↦ ?_)
  simp [neg_sectionSup_negCost]

/-- A measurable choice of laws that is `ε`-optimal almost everywhere. -/
private theorem exists_measurable_le_costTransform_add [Nonempty (WeightedLaw w)]
    (hCm : Measurable (Function.uncurry C)) (ψ : C(Y, ℝ))
    (hfin : ∫⁻ x, costTransform C ψ x ∂μ ≠ ∞) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ q : X → WeightedLaw w, Measurable q ∧ ∀ᵐ x ∂μ,
      ∫⁻ y, ENNReal.ofReal (ψ y) ∂(q x).toMeasure + C x (q x) ≤ costTransform C ψ x + ε := by
  obtain ⟨g, hg, hgx⟩ := (isUpperSemianalyticOn_negCost hCm ψ).exists_selection_sectionSup
    MeasurableSet.univ.isMeasurableAnalytic (ε := ε) (mod_cast hε)
  have hgm : AEMeasurable g μ := measurable_universalCompletion_iff.1 hg μ inferInstance
  refine ⟨hgm.mk g, hgm.measurable_mk, ?_⟩
  filter_upwards [hgm.ae_eq_mk, ae_lt_top' (aemeasurable_costTransform hCm ψ) hfin] with x hx hTx
  set T := costTransform C ψ
  have hS : sectionSup (negCost C ψ) univ x = -(T x : EReal) := by
    rw [← neg_sectionSup_negCost, neg_neg]
  have h := (hgx x ⟨(x, Classical.arbitrary _), mem_univ _, rfl⟩).2.2.1
    (by rw [hS, Ne, EReal.neg_eq_top_iff]; exact EReal.coe_ennreal_ne_bot _)
  rw [hS, hx] at h
  generalize hgm.mk g x = p at h ⊢
  simp only [negCost] at h
  generalize ∫⁻ y, ENNReal.ofReal (ψ y) ∂p.toMeasure + C x p = s at h ⊢
  lift T x to ℝ≥0 using hTx.ne with t
  have hs : s ≠ ∞ := by
    rintro rfl
    rw [EReal.coe_ennreal_top, EReal.neg_top, EReal.bot_add, le_bot_iff,
      EReal.neg_eq_bot_iff] at h
    exact EReal.coe_ne_top (t : ℝ) h
  lift s to ℝ≥0 using hs
  change -((t : ℝ) : EReal) ≤ -((s : ℝ) : EReal) + ((ε : ℝ) : EReal) at h
  rw [← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  have : (s : ℝ) ≤ t + ε := by linarith
  exact_mod_cast this

/-- **The infimum may be taken inside the integral.** If `ψ` is at least a positive multiple of the
weight and the integral of the transform is finite, then up to `ε` the integral is the value of the
cost plus `∫ ψ dν` at some target `ν`. -/
theorem exists_weakTransportCost_add_le (hw : ∀ y, 1 ≤ w y)
    (hCm : Measurable (Function.uncurry C)) {ψ : C(Y, ℝ)} {δ : ℝ} (hδ : 0 < δ)
    (hψ : ∀ y, δ * w y ≤ ψ y)
    (hfin : ∫⁻ x, costTransform C ψ x ∂μ ≠ ∞) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ ν : WeightedLaw w, weakTransportCost μ C ν + ∫⁻ y, ENNReal.ofReal (ψ y) ∂ν.toMeasure ≤
      ∫⁻ x, costTransform C ψ x ∂μ + ε := by
  have : Nonempty (WeightedLaw w) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [costTransform] at hfin
  have hf : Measurable fun y ↦ ENNReal.ofReal (ψ y) := by fun_prop
  obtain ⟨q, hq, hle⟩ := exists_measurable_le_costTransform_add hCm ψ hfin hε
  have hqm : Measurable fun x ↦ (q x).toMeasure := WeightedLaw.measurable_toMeasure.comp hq
  have hsum : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (ψ y) ∂(q x).toMeasure + C x (q x) ∂μ ≤
      ∫⁻ x, costTransform C ψ x ∂μ + ε := by
    refine (lintegral_mono_ae hle).trans_eq ?_
    rw [lintegral_add_right _ measurable_const]
    simp
  have hbind : ∫⁻ y, ENNReal.ofReal (ψ y) ∂(μ.bind fun x ↦ (q x).toMeasure) =
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (ψ y) ∂(q x).toMeasure ∂μ :=
    Measure.lintegral_bind hqm.aemeasurable hf.aemeasurable
  have hψfin : ∫⁻ y, ENNReal.ofReal (ψ y) ∂(μ.bind fun x ↦ (q x).toMeasure) ≠ ∞ := by
    rw [hbind]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hfin, ENNReal.coe_ne_top⟩)
      ((lintegral_mono fun x ↦ le_self_add).trans hsum)
  have hprob : IsProbabilityMeasure (μ.bind fun x ↦ (q x).toMeasure) :=
    isProbabilityMeasure_bind hqm.aemeasurable (ae_of_all _ fun x ↦ inferInstance)
  have hw0 : ∀ y, 0 ≤ w y := fun y ↦ zero_le_one.trans (hw y)
  have hψint : Integrable ψ (μ.bind fun x ↦ (q x).toMeasure) :=
    (lintegral_ofReal_ne_top_iff_integrable ψ.continuous.aestronglyMeasurable
      (ae_of_all _ fun y ↦ (mul_nonneg hδ.le (hw0 y)).trans (hψ y))).1 hψfin
  have hwint : Integrable w (μ.bind fun x ↦ (q x).toMeasure) := by
    refine (hψint.const_mul δ⁻¹).mono' w.continuous.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (hw0 y), le_inv_mul_iff₀ hδ]
    exact hψ y
  let ν : WeightedLaw w := ⟨⟨_, hprob⟩, hwint⟩
  have hplan : IsTransportPlan μ ν q := ⟨hq, rfl⟩
  refine ⟨ν, (add_le_add (weakTransportCost_le hplan) hbind.le).trans (le_trans ?_ hsum)⟩
  have hg : Measurable fun x ↦ ∫⁻ y, ENNReal.ofReal (ψ y) ∂(q x).toMeasure :=
    (Measure.measurable_lintegral hf).comp hqm
  rw [← lintegral_add_right _ hg]
  simp only [add_comm, le_refl]

omit [PolishSpace Y] in
/-- Below `c - ∫ φ dν` there is `c + k - ∫ ψ dν`, where `ψ` dominates `φ + k` and a positive
multiple of the weight. -/
private theorem exists_shifted_test (hw : ∀ y, 1 ≤ w y) {ν : WeightedLaw w} {φ : C(Y, ℝ)}
    {a c r : ℝ} (hφ : ∀ y, |φ y| ≤ a * w y) (hr : r < c - ∫ y, φ y ∂ν.toMeasure) :
    ∃ (ψ : C(Y, ℝ)) (k δ b : ℝ), 0 < δ ∧ (∀ y, δ * w y ≤ ψ y) ∧ (∀ y, ψ y ≤ b * w y) ∧
      (∀ y, φ y + k ≤ ψ y) ∧ r < c + k - ∫ y, ψ y ∂ν.toMeasure := by
  have hw0 : ∀ y, 0 ≤ w y := fun y ↦ zero_le_one.trans (hw y)
  have : Nonempty Y := nonempty_of_isProbabilityMeasure ν.toMeasure
  have ha : 0 ≤ a := by
    obtain ⟨y⟩ := this
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hφ y)) (zero_lt_one.trans_le (hw y))
  let k : ℕ → ℝ := fun n ↦ n + 1
  have hk1 : ∀ n, 1 ≤ k n := fun n ↦ by simp [k]
  have hk0 : ∀ n, 0 < k n := fun n ↦ zero_lt_one.trans_le (hk1 n)
  let φ' : ℕ → C(Y, ℝ) := fun n ↦
    ⟨fun y ↦ max (φ y) (-k n) + (k n)⁻¹ * w y, by fun_prop⟩
  have hmax : ∀ n y, |max (φ y) (-k n)| ≤ a * w y := fun n y ↦ by
    have h := abs_le.1 (hφ y)
    refine abs_le.2 ⟨h.1.trans (le_max_left _ _), max_le h.2 ?_⟩
    linarith [mul_nonneg ha (hw0 y), hk0 n]
  have hφ' : ∀ n y, |φ' n y| ≤ (a + 1) * w y := fun n y ↦ by
    have h1 : (k n)⁻¹ * w y ≤ w y := mul_le_of_le_one_left (hw0 y) (inv_le_one_of_one_le₀ (hk1 n))
    have h2 : 0 ≤ (k n)⁻¹ * w y := mul_nonneg (inv_nonneg.2 (hk0 n).le) (hw0 y)
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg h2, add_one_mul]
    exact add_le_add (hmax n y) h1
  have hlim : Tendsto (fun n ↦ ∫ y, φ' n y ∂ν.toMeasure) atTop (𝓝 (∫ y, φ y ∂ν.toMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun y ↦ (a + 1) * w y)
      (fun n ↦ (φ' n).continuous.aestronglyMeasurable) (ν.2.const_mul _)
      (fun n ↦ ae_of_all _ (hφ' n)) (ae_of_all _ fun y ↦ ?_)
    have h1 : Tendsto (fun n ↦ (k n)⁻¹ * w y) atTop (𝓝 0) := by
      simpa [k, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (w y)
    have h2 : Tendsto (fun n ↦ max (φ y) (-k n)) atTop (𝓝 (φ y)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (-φ y)] with n hn
      exact (max_eq_left (by simp only [k]; linarith)).symm
    simpa [φ'] using h2.add h1
  obtain ⟨n, hn⟩ := ((hlim.const_sub c).eventually_const_lt hr).exists
  let ψ : C(Y, ℝ) := φ' n + .const Y (k n)
  have hψ : ∀ y, ψ y = φ' n y + k n := fun _ ↦ rfl
  have hψlow : ∀ y, (k n)⁻¹ * w y ≤ ψ y := fun y ↦ by
    have := le_max_right (φ y) (-k n)
    change _ ≤ max (φ y) (-k n) + (k n)⁻¹ * w y + k n
    linarith
  have hψup : ∀ y, ψ y ≤ (a + 1 + k n) * w y := fun y ↦ by
    rw [hψ, add_mul _ (k n)]
    exact add_le_add ((le_abs_self _).trans (hφ' n y)) (le_mul_of_one_le_right (hk0 n).le (hw y))
  have hψν : ∫ y, ψ y ∂ν.toMeasure = ∫ y, φ' n y ∂ν.toMeasure + k n := by
    simp only [hψ]
    rw [integral_add (WeightedLaw.integrable_of_abs_le (hφ' n) ν) (integrable_const _)]
    simp
  refine ⟨ψ, k n, (k n)⁻¹, _, inv_pos.2 (hk0 n), hψlow, hψup, fun y ↦ ?_, by linarith⟩
  have := le_max_left (φ y) (-k n)
  have := mul_nonneg (inv_nonneg.2 (hk0 n).le) (hw0 y)
  change φ y + k n ≤ max (φ y) (-k n) + (k n)⁻¹ * w y + k n
  linarith

/-- An affine minorant of the least cost bounds the integral of the transform from below. -/
private theorem ofReal_le_lintegral_costTransform (hw : ∀ y, 1 ≤ w y)
    (hCm : Measurable (Function.uncurry C)) {φ ψ : C(Y, ℝ)} {a b c k δ : ℝ}
    (hφ : ∀ y, |φ y| ≤ a * w y)
    (haff : ∀ p : WeightedLaw w,
      (c : EReal) ≤ (weakTransportCost μ C p : EReal) + ((∫ y, φ y ∂p.toMeasure : ℝ) : EReal))
    (hδ : 0 < δ) (hψlow : ∀ y, δ * w y ≤ ψ y) (hψup : ∀ y, ψ y ≤ b * w y)
    (hle : ∀ y, φ y + k ≤ ψ y) :
    ENNReal.ofReal (c + k) ≤ ∫⁻ x, costTransform C ψ x ∂μ := by
  rcases eq_or_ne (∫⁻ x, costTransform C ψ x ∂μ) ∞ with htop | hfin
  · exact htop ▸ le_top
  have hψ0 : ∀ y, 0 ≤ ψ y := fun y ↦
    (mul_nonneg hδ.le (zero_le_one.trans (hw y))).trans (hψlow y)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨p, hp⟩ := exists_weakTransportCost_add_le (μ := μ) hw hCm hδ hψlow hfin hε
  refine le_trans ?_ hp
  have hV : weakTransportCost μ C p ≠ ∞ := ne_top_of_le_ne_top
    (ENNReal.add_ne_top.2 ⟨hfin, ENNReal.coe_ne_top⟩) (le_self_add.trans hp)
  have h1 := haff p
  lift weakTransportCost μ C p to ℝ≥0 using hV with v
  change (c : EReal) ≤ ((v : ℝ) : EReal) + _ at h1
  rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h1
  have hφi := WeightedLaw.integrable_of_abs_le hφ p
  have hψi : Integrable ψ p.toMeasure := WeightedLaw.integrable_of_abs_le (a := b)
    (fun y ↦ by rw [abs_of_nonneg (hψ0 y)]; exact hψup y) p
  have h2 : ∫ y, φ y ∂p.toMeasure + k ≤ ∫ y, ψ y ∂p.toMeasure := by
    have hi : Integrable (fun y ↦ φ y + k) p.toMeasure := hφi.add (integrable_const _)
    refine le_of_eq_of_le ?_ (integral_mono hi hψi hle)
    rw [integral_add hφi (integrable_const _)]
    simp
  rw [← ofReal_integral_eq_lintegral_ofReal hψi (ae_of_all _ hψ0), ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_add (NNReal.coe_nonneg v) (integral_nonneg hψ0)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Duality for weak optimal transport.** Let the cost be jointly measurable, and convex and lower
semicontinuous in the conditional law. The least cost of a plan from `μ` to `ν` is the supremum of
`∫ R_ψ dμ - ∫ ψ dν` over the continuous `ψ ≥ 0` of the growth of the weight, where `R_ψ` is the
transform of `ψ` under the cost. -/
theorem weakTransportCost_eq_iSup (hw : ∀ y, 1 ≤ w y) (hCm : Measurable (Function.uncurry C))
    (hC : ∀ x, LowerSemicontinuous (C x)) (hCc : ∀ x, WeightedLaw.IsConvex (C x))
    (ν : WeightedLaw w) :
    (weakTransportCost μ C ν : EReal) =
      ⨆ (ψ : C(Y, ℝ)) (_ : (∀ y, 0 ≤ ψ y) ∧ ∃ a, ∀ y, ψ y ≤ a * w y),
        ((∫⁻ x, costTransform C ψ x ∂μ : ℝ≥0∞) : EReal) -
          ((∫ y, ψ y ∂ν.toMeasure : ℝ) : EReal) := by
  set R := ⨆ (ψ : C(Y, ℝ)) (_ : (∀ y, 0 ≤ ψ y) ∧ ∃ a, ∀ y, ψ y ≤ a * w y),
    ((∫⁻ x, costTransform C ψ x ∂μ : ℝ≥0∞) : EReal) - ((∫ y, ψ y ∂ν.toMeasure : ℝ) : EReal)
  have hR : ∀ ψ : C(Y, ℝ), (∀ y, 0 ≤ ψ y) → ∀ a : ℝ, (∀ y, ψ y ≤ a * w y) →
      ((∫⁻ x, costTransform C ψ x ∂μ : ℝ≥0∞) : EReal) -
        ((∫ y, ψ y ∂ν.toMeasure : ℝ) : EReal) ≤ R := fun ψ h0 a h1 ↦
    le_iSup₂_of_le ψ ⟨h0, a, h1⟩ le_rfl
  refine le_antisymm (le_of_forall_lt fun c' hc' ↦ ?_) (iSup₂_le fun ψ ⟨h0, a, h1⟩ ↦ ?_)
  swap
  · refine EReal.sub_le_of_le_add ?_
    have h := lintegral_costTransform_le (μ := μ) (C := C) (ν := ν) (ψ := ψ)
    rw [← WeightedLaw.ofReal_integral_eq_lintegral h0 h1,
      ← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_add,
      EReal.coe_ennreal_ofReal, max_eq_left (integral_nonneg h0)] at h
    exact h
  have h0R : 0 ≤ R := by
    have h := hR 0 (fun _ ↦ le_rfl) 0 (fun _ ↦ by simp)
    simp only [ContinuousMap.zero_apply, integral_zero, EReal.coe_zero, sub_zero] at h
    exact (EReal.coe_ennreal_nonneg _).trans h
  -- it suffices to exceed every positive real below the cost
  suffices ∀ r : ℝ≥0, (r : ℝ≥0∞) < weakTransportCost μ C ν → ((r : ℝ) : EReal) < R ∨
      R = ⊤ by
    rcases le_or_gt c' 0 with hc0 | hc0
    · rcases eq_or_ne (weakTransportCost μ C ν) 0 with hV | hV
      · rw [hV] at hc'
        exact hc'.trans_le h0R
      rcases this 0 (pos_iff_ne_zero.2 hV) with h | h
      · exact hc0.trans_lt (by simpa using h)
      · rw [h]; exact hc'.trans_le le_top
    lift c' to ℝ using ⟨ne_top_of_lt hc', (bot_lt_of_lt hc0).ne'⟩ with t
    have ht : 0 ≤ t := (EReal.coe_pos.1 hc0).le
    lift t to ℝ≥0 using ht
    rcases this t (EReal.coe_ennreal_lt_coe_ennreal_iff.1 hc') with h | h
    · exact h
    · rw [h]; exact EReal.coe_lt_top _
  intro r hr
  obtain ⟨φ, a, c, hφ, haff, hrc⟩ :=
    (isConvex_weakTransportCost (μ := μ) hCm hCc).exists_affine_le hw
      (lowerSemicontinuous_weakTransportCost hw hCm hC hCc) hr
  obtain ⟨ψ, k, δ, b, hδ, hψlow, hψup, hle, hrk⟩ := exists_shifted_test hw hφ hrc
  have hψ0 : ∀ y, 0 ≤ ψ y := fun y ↦
    (mul_nonneg hδ.le (zero_le_one.trans (hw y))).trans (hψlow y)
  have hval := hR ψ hψ0 _ hψup
  have key := ofReal_le_lintegral_costTransform (μ := μ) hw hCm hφ haff hδ hψlow hψup hle
  rcases eq_or_ne (∫⁻ x, costTransform C ψ x ∂μ) ∞ with htop | hfin
  · rw [htop, EReal.coe_ennreal_top, EReal.top_sub_coe, top_le_iff] at hval
    exact .inr hval
  refine .inl (lt_of_lt_of_le ?_ hval)
  lift ∫⁻ x, costTransform C ψ x ∂μ to ℝ≥0 using hfin with t
  rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg t)] at key
  change _ < ((t : ℝ) : EReal) - _
  rw [← EReal.coe_sub, EReal.coe_lt_coe_iff]
  linarith

end MathFinLib
