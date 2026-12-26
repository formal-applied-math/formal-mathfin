/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Laws.WeakTransport.Coupling
public import MathFinLib.Probability.Laws.WeakTransport.Duality
public import Mathlib.MeasureTheory.Measure.DiracProba

/-!
# Weak optimal transport: lower semicontinuity in both laws

The least cost of a transport plan is lower semicontinuous jointly in the source law and the target
law when the cost is jointly lower semicontinuous and convex in the conditional law. Consequently
the cost of a coupling is lower semicontinuous along weakly convergent couplings whose targets
converge as weighted laws, although their conditional laws need not converge.

## Main results

* `lowerSemicontinuous_uncurry_weakTransportCost`: joint lower semicontinuity of the least cost.
* `lintegral_le_liminf_of_tendsto_compProd`: lower semicontinuity along couplings.

## References

* [J. Backhoff-Veraguas, M. Beiglböck and G. Pammer, *Existence, duality, and cyclical monotonicity
  for weak transport costs*][BackhoffBeiglbockPammer2019], Proposition 2.8 and Theorem 2.9. The
  proofs here are different.

## Tags

weak optimal transport, lower semicontinuity, tightness, MSC 49Q22, MSC 60B10
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace MathFinLib

variable {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  {Y : Type*} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {w : C(Y, ℝ)} {C : X → WeightedLaw w → ℝ≥0∞}

omit [MeasurableSpace X] [BorelSpace X] in
/-- The transform of a test function is lower semicontinuous if the cost is jointly lower
semicontinuous and, for each `M`, the laws `p` with `C x p ≤ M` for some `x` lie in one compact
set. -/
theorem lowerSemicontinuous_costTransform (hC : LowerSemicontinuous (Function.uncurry C))
    {ψ : C(Y, ℝ)}
    (hK : ∀ M : ℝ≥0, ∃ K : Set (WeightedLaw w), IsCompact K ∧ ∀ x p, C x p ≤ M → p ∈ K) :
    LowerSemicontinuous (costTransform C ψ) := by
  set F : X × WeightedLaw w → ℝ≥0∞ := fun z ↦
    ∫⁻ y, ENNReal.ofReal (ψ y) ∂z.2.toMeasure + C z.1 z.2
  have hF : LowerSemicontinuous F := by
    have h : LowerSemicontinuous fun y ↦ ENNReal.ofReal (ψ y) :=
      (ENNReal.continuous_ofReal.comp ψ.continuous).lowerSemicontinuous
    exact ((lowerSemicontinuous_lintegral_probabilityMeasure h).comp
      (WeightedLaw.continuous_val.comp continuous_snd)).add hC
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun r ↦ IsSeqClosed.isClosed
    fun u x hu hx ↦ ?_
  change costTransform C ψ x ≤ r
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  obtain ⟨c, hrc, hcb⟩ := exists_between hb
  have hp (n) : ∃ p, F (u n, p) < c := iInf_lt_iff.1 ((show costTransform C ψ (u n) ≤ r from
    hu n).trans_lt hrc)
  choose p hp using hp
  have hc : c ≠ ∞ := (hcb.trans_le le_top).ne
  obtain ⟨K, hKc, hKm⟩ := hK c.toNNReal
  obtain ⟨q, -, m, hm, hq⟩ := hKc.tendsto_subseq (x := p) fun n ↦
    hKm (u n) _ (by rw [ENNReal.coe_toNNReal hc]; exact le_add_self.trans (hp n).le)
  have hlim : Tendsto (fun n ↦ (u (m n), p (m n))) atTop (𝓝 (x, q)) :=
    (hx.comp hm.tendsto_atTop).prodMk_nhds hq
  have hclosed := (hF.isClosed_preimage c).mem_of_tendsto hlim (.of_forall fun n ↦ (hp (m n)).le)
  exact (iInf_le _ q).trans (le_trans hclosed hcb.le)

/-- A bound on the least cost passes to the limit of the source and target laws if the cost is
jointly lower semicontinuous and convex in the law and, for each `M`, the laws `p` with `D x p ≤ M`
for some `x` lie in one compact set. -/
theorem weakTransportCost_le_of_tendsto (hw : ∀ y, 1 ≤ w y)
    {D : X → WeightedLaw w → ℝ≥0∞} (hD : LowerSemicontinuous (Function.uncurry D))
    (hDc : ∀ x, WeightedLaw.IsConvex (D x))
    (hK : ∀ M : ℝ≥0, ∃ K : Set (WeightedLaw w), IsCompact K ∧ ∀ x p, D x p ≤ M → p ∈ K)
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X} {νs : ℕ → WeightedLaw w}
    {ν : WeightedLaw w} (hμ : Tendsto μs atTop (𝓝 μ)) (hν : Tendsto νs atTop (𝓝 ν)) {b : ℝ≥0∞}
    (hb : ∀ n, weakTransportCost (μs n : Measure X) D (νs n) ≤ b) :
    weakTransportCost (μ : Measure X) D ν ≤ b := by
  have hDm (x) : LowerSemicontinuous (D x) := hD.comp (Continuous.prodMk_right x)
  rw [← EReal.coe_ennreal_le_coe_ennreal_iff,
    weakTransportCost_eq_iSup hw hD.measurable hDm hDc]
  refine iSup₂_le fun ψ ⟨h0, a, h1⟩ ↦ EReal.sub_le_of_le_add ?_
  have hψ (y) : |ψ y| ≤ a * w y := by
    rw [abs_of_nonneg (h0 y)]
    exact h1 y
  have hof (p : WeightedLaw w) :
      ∫⁻ y, ENNReal.ofReal (ψ y) ∂p.toMeasure = ENNReal.ofReal (∫ y, ψ y ∂p.toMeasure) :=
    (WeightedLaw.ofReal_integral_eq_lintegral h0 h1 p).symm
  have hlim : Tendsto (fun n ↦ b + ENNReal.ofReal (∫ y, ψ y ∂(νs n).toMeasure)) atTop
      (𝓝 (b + ENNReal.ofReal (∫ y, ψ y ∂ν.toMeasure))) :=
    (ENNReal.tendsto_ofReal
      (((WeightedLaw.continuous_integral hψ).tendsto ν).comp hν)).const_add _
  have hR : LowerSemicontinuous (costTransform D ψ) := lowerSemicontinuous_costTransform hD hK
  have h : ∫⁻ x, costTransform D ψ x ∂(μ : Measure X)
      ≤ b + ENNReal.ofReal (∫ y, ψ y ∂ν.toMeasure) := by
    refine (((lowerSemicontinuous_lintegral_probabilityMeasure hR).le_liminf μ).trans
      (liminf_le_liminf_of_le hμ)).trans ?_
    rw [← hlim.liminf_eq, ← liminf_comp]
    refine liminf_le_liminf (.of_forall fun n ↦ ?_)
    refine (lintegral_costTransform_le (ν := νs n)).trans ?_
    rw [hof]
    exact add_le_add (hb n) le_rfl
  rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_add _ (ENNReal.ofReal _),
    EReal.coe_ennreal_ofReal, max_eq_left (integral_nonneg h0)] at h
  exact h

/-- **The least cost is lower semicontinuous in both laws**, if the cost is jointly lower
semicontinuous and convex in the conditional law. -/
theorem lowerSemicontinuous_uncurry_weakTransportCost (hw : ∀ y, 1 ≤ w y)
    (hC : LowerSemicontinuous (Function.uncurry C)) (hCc : ∀ x, WeightedLaw.IsConvex (C x)) :
    LowerSemicontinuous fun z : ProbabilityMeasure X × WeightedLaw w ↦
      weakTransportCost (z.1 : Measure X) C z.2 := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun r ↦ IsSeqClosed.isClosed
    fun u z hu hz ↦ ?_
  obtain ⟨μ, ν⟩ := z
  set μs := fun n ↦ (u n).1
  set νs := fun n ↦ (u n).2
  have hμ : Tendsto μs atTop (𝓝 μ) := (continuous_fst.tendsto _).comp hz
  have hν : Tendsto νs atTop (𝓝 ν) := (continuous_snd.tendsto _).comp hz
  change weakTransportCost (μ : Measure X) C ν ≤ r
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hr ↦ ?_
  obtain ⟨φ, hφ, hφn, hφν, hφc⟩ := WeightedLaw.exists_lintegral_le_one_isCompact hw hν
  set f : Y → ℝ≥0∞ := fun y ↦ ε * φ y
  have hf : LowerSemicontinuous f :=
    (ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp_lowerSemicontinuous hφ
      fun _ _ h ↦ mul_le_mul_right h _
  set D : X → WeightedLaw w → ℝ≥0∞ := fun x p ↦ C x p + ∫⁻ y, f y ∂p.toMeasure
  have hfint (p : WeightedLaw w) : ∫⁻ y, f y ∂p.toMeasure = ε * ∫⁻ y, φ y ∂p.toMeasure :=
    lintegral_const_mul _ hφ.measurable
  have hflsc := (lowerSemicontinuous_lintegral_probabilityMeasure hf).comp
    (WeightedLaw.continuous_val :
      Continuous fun p : WeightedLaw w ↦ p.1)
  have hD : LowerSemicontinuous (Function.uncurry D) := hC.add (hflsc.comp continuous_snd)
  have hDc (x) : WeightedLaw.IsConvex (D x) := fun p q s a b hab hs ↦ by
    have h : ∫⁻ y, f y ∂s.toMeasure
        = a * ∫⁻ y, f y ∂p.toMeasure + b * ∫⁻ y, f y ∂q.toMeasure := by
      rw [hs, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
      rfl
    refine (add_le_add (hCc x p q s a b hab hs) h.le).trans_eq ?_
    simp only [D, mul_add]
    exact add_add_add_comm _ _ _ _
  have hDn (n) : weakTransportCost (μs n : Measure X) D (νs n) ≤ r + ε := by
    have h : weakTransportCost (μs n : Measure X) D (νs n)
        ≤ weakTransportCost (μs n : Measure X) C (νs n) + ε := by
      simp only [weakTransportCost, ENNReal.iInf_add]
      refine le_iInf₂ fun q hq ↦ iInf₂_le_of_le q hq ?_
      have hCq : Measurable fun x ↦ C x (q x) :=
        hC.measurable.comp (measurable_id.prodMk hq.measurable)
      rw [lintegral_add_left hCq, ← hq.lintegral_eq hf.measurable, hfint]
      exact add_le_add le_rfl (mul_le_of_le_one_right' (hφn n))
    exact h.trans (add_le_add (hu n) le_rfl)
  have hK (M : ℝ≥0) : ∃ K : Set (WeightedLaw w), IsCompact K ∧ ∀ x p, D x p ≤ M → p ∈ K := by
    refine ⟨_, hφc (M / ε), fun x p h ↦ ?_⟩
    have h' : ε * ∫⁻ y, φ y ∂p.toMeasure ≤ M := hfint p ▸ le_add_self.trans h
    rw [mem_ofPred_eq, ENNReal.coe_div hε.ne', ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.coe_ne_zero.2 hε.ne')) (Or.inl ENNReal.coe_ne_top), mul_comm]
    exact h'
  refine (show weakTransportCost (μ : Measure X) C ν ≤ weakTransportCost (μ : Measure X) D ν from
    iInf₂_mono fun q _ ↦ lintegral_mono fun x ↦ le_self_add).trans ?_
  exact weakTransportCost_le_of_tendsto hw hD hDc hK hμ hν hDn

/-- The weight on a product that only looks at the target. -/
private abbrev sndWeight (X : Type*) [TopologicalSpace X] (w : C(Y, ℝ)) : C(X × Y, ℝ) :=
  w.comp ⟨Prod.snd, continuous_snd⟩

/-- The second marginal of a weighted law on a product. -/
private noncomputable def sndLaw (r : WeightedLaw (sndWeight X w)) : WeightedLaw w :=
  ⟨⟨r.toMeasure.snd, inferInstanceAs (IsProbabilityMeasure (r.toMeasure.map Prod.snd))⟩,
    (integrable_map_measure w.continuous.aestronglyMeasurable measurable_snd.aemeasurable).2 r.2⟩

omit [PolishSpace X] in
private theorem continuous_sndLaw : Continuous (sndLaw : WeightedLaw (sndWeight X w) → _) := by
  refine continuous_iff_continuousAt.2 fun r ↦ WeightedLaw.tendsto_iff.2 ⟨?_, ?_⟩
  · exact ((ProbabilityMeasure.continuous_map continuous_snd).comp
      WeightedLaw.continuous_val).tendsto r
  · have h (s : WeightedLaw (sndWeight X w)) :
        ∫ y, w y ∂(sndLaw s).toMeasure = ∫ z, sndWeight X w z ∂s.toMeasure :=
      integral_map measurable_snd.aemeasurable w.continuous.aestronglyMeasurable
    simp only [h]
    exact (WeightedLaw.tendsto_iff.1 tendsto_id).2

open Classical in
/-- The cost on joint laws: that of the second marginal if the first is the Dirac law at the source,
and infinite otherwise. -/
private noncomputable def jointCost (C : X → WeightedLaw w → ℝ≥0∞) (x : X)
    (r : WeightedLaw (sndWeight X w)) : ℝ≥0∞ :=
  if r.toMeasure.fst = Measure.dirac x then C x (sndLaw r) else ∞

private theorem lowerSemicontinuous_jointCost
    (hC : LowerSemicontinuous (Function.uncurry C)) :
    LowerSemicontinuous (Function.uncurry (jointCost C)) := by
  classical
  have hS : IsClosed
      {z : X × WeightedLaw (sndWeight X w) | z.2.toMeasure.fst = Measure.dirac z.1} := by
    have h : {z : X × WeightedLaw (sndWeight X w) | z.2.toMeasure.fst = Measure.dirac z.1}
        = {z | z.2.1.map Prod.fst = diracProba z.1} := by
      ext z
      exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg ProbabilityMeasure.toMeasure h⟩
    rw [h]
    exact isClosed_eq (((ProbabilityMeasure.continuous_map continuous_fst).comp
      WeightedLaw.continuous_val).comp continuous_snd) (continuous_diracProba.comp continuous_fst)
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c ↦ ?_
  rcases eq_or_ne c ∞ with rfl | hc
  · simp
  have h : Function.uncurry (jointCost C) ⁻¹' Iic c
      = {z | z.2.toMeasure.fst = Measure.dirac z.1} ∩
        (fun z ↦ (z.1, sndLaw z.2)) ⁻¹' (Function.uncurry C ⁻¹' Iic c) := by
    ext ⟨x, r⟩
    by_cases h : r.toMeasure.fst = Measure.dirac x <;> simp [jointCost, h, hc]
  rw [h]
  exact hS.inter ((hC.isClosed_preimage c).preimage
    (continuous_fst.prodMk (continuous_sndLaw.comp continuous_snd)))

omit [PolishSpace X] [BorelSpace X] [PolishSpace Y] in
private theorem isConvex_jointCost (hCc : ∀ x, WeightedLaw.IsConvex (C x)) (x : X) :
    WeightedLaw.IsConvex (jointCost C x) := fun p p' r a b hab hr ↦ by
  classical
  rcases eq_or_ne a 0 with rfl | ha
  · rw [zero_add] at hab
    rw [WeightedLaw.ext (show r.toMeasure = p'.toMeasure by simpa [hab] using hr)]
    simp [hab]
  rcases eq_or_ne b 0 with rfl | hb
  · rw [add_zero] at hab
    rw [WeightedLaw.ext (show r.toMeasure = p.toMeasure by simpa [hab] using hr)]
    simp [hab]
  by_cases hp : p.toMeasure.fst = Measure.dirac x
  swap
  · simp [jointCost, hp, ENNReal.mul_top (ENNReal.coe_ne_zero.2 ha)]
  by_cases hp' : p'.toMeasure.fst = Measure.dirac x
  swap
  · simp [jointCost, hp', ENNReal.mul_top (ENNReal.coe_ne_zero.2 hb)]
  have hfst : r.toMeasure.fst = Measure.dirac x := by
    rw [hr, Measure.fst_add, Measure.fst, Measure.fst,
        Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_smul _ measurable_fst.aemeasurable,
      ← Measure.fst, ← Measure.fst, hp, hp', ← add_smul, hab, one_smul]
  have hsnd : (sndLaw r).toMeasure = a • (sndLaw p).toMeasure + b • (sndLaw p').toMeasure := by
    change r.toMeasure.snd = a • p.toMeasure.snd + b • p'.toMeasure.snd
    rw [hr, Measure.snd_add, Measure.snd, Measure.snd,
      Measure.map_smul _ measurable_snd.aemeasurable,
      Measure.map_smul _ measurable_snd.aemeasurable]
    rfl
  simp only [jointCost, hp, hp', hfst, ite_true]
  exact hCc x _ _ _ a b hab hsnd

omit [BorelSpace X] [PolishSpace Y] in
/-- A plan to the target gives a plan to the joint law with the same cost. -/
private theorem weakTransportCost_jointCost_le {μ₀ : Measure X} [IsProbabilityMeasure μ₀]
    {ν₀ : WeightedLaw w} {q₀ : X → WeightedLaw w} (hq₀ : IsTransportPlan μ₀ ν₀ q₀)
    {P : WeightedLaw (sndWeight X w)} (hP : P.toMeasure = μ₀ ⊗ₘ hq₀.kernel) :
    weakTransportCost μ₀ (jointCost C) P ≤ ∫⁻ x, C x (q₀ x) ∂μ₀ := by
  classical
  set κ : Kernel X (X × Y) := Kernel.id ×ₖ hq₀.kernel
  have hκ (x) : κ x = ((q₀ x).toMeasure).map (Prod.mk x) := by
    rw [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod]
    rfl
  have hκp (x) : IsProbabilityMeasure (κ x) := by
    rw [hκ]
    infer_instance
  have hsndκ (x) : (κ x).snd = (q₀ x).toMeasure := by
    rw [hκ, Measure.snd, Measure.map_map measurable_snd measurable_prodMk_left]
    exact Measure.map_id
  have hfstκ (x) : (κ x).fst = Measure.dirac x := by
    rw [hκ, Measure.fst, Measure.map_map measurable_fst measurable_prodMk_left]
    simp [Function.comp_def]
  have hκi (x) : Integrable (sndWeight X w) (κ x) := by
    have h : Integrable w ((κ x).map Prod.snd) :=
      (show (κ x).map Prod.snd = _ from hsndκ x).symm ▸ (q₀ x).2
    exact (integrable_map_measure w.continuous.aestronglyMeasurable
      measurable_snd.aemeasurable).1 h
  set r : X → WeightedLaw (sndWeight X w) := fun x ↦ ⟨⟨κ x, hκp x⟩, hκi x⟩
  have hr : IsTransportPlan μ₀ P r := by
    refine ⟨(κ.measurable.subtype_mk (h := hκp)).subtype_mk (h := hκi), ?_⟩
    change μ₀.bind κ = P.toMeasure
    rw [hP, Measure.compProd_eq_comp_prod]
  refine (weakTransportCost_le hr).trans_eq (lintegral_congr fun x ↦ ?_)
  have h : sndLaw (r x) = q₀ x := WeightedLaw.ext (hsndκ x)
  change (if (κ x).fst = Measure.dirac x then C x (sndLaw (r x)) else ∞) = _
  rw [ite_eq_left (hfstκ x), h]

/-- No plan to the joint law is cheaper than the conditional laws of the joint law. -/
private theorem le_weakTransportCost_jointCost (hC : LowerSemicontinuous (Function.uncurry C))
    {μ₀ : Measure X} [IsProbabilityMeasure μ₀] {ν₀ : WeightedLaw w} {q₀ : X → WeightedLaw w}
    (hq₀ : IsTransportPlan μ₀ ν₀ q₀) {P : WeightedLaw (sndWeight X w)}
    (hP : P.toMeasure = μ₀ ⊗ₘ hq₀.kernel) :
    ∫⁻ x, C x (q₀ x) ∂μ₀ ≤ weakTransportCost μ₀ (jointCost C) P := by
  classical
  refine le_iInf₂ fun r hr ↦ ?_
  rcases eq_or_ne (∫⁻ x, jointCost C x (r x) ∂μ₀) ∞ with h | h
  · exact h ▸ le_top
  have hrm : Measurable fun x ↦ jointCost C x (r x) :=
    (lowerSemicontinuous_jointCost hC).measurable.comp (measurable_id.prodMk hr.measurable)
  have hfst : ∀ᵐ x ∂μ₀, (r x).toMeasure.fst = Measure.dirac x := by
    filter_upwards [ae_lt_top hrm h] with x hx
    by_contra hc
    exact hx.ne (ite_eq_right hc)
  have hp : IsTransportPlan μ₀ ν₀ fun x ↦ sndLaw (r x) := by
    have hm : Measurable fun x ↦ sndLaw (r x) := continuous_sndLaw.measurable.comp hr.measurable
    refine ⟨hm, Measure.ext fun t ht ↦ ?_⟩
    have h1 : Measurable fun x ↦ (sndLaw (r x)).toMeasure :=
      WeightedLaw.measurable_toMeasure.comp hm
    have h2 : P.toMeasure.snd = ν₀.toMeasure := by
      rw [hP]
      exact hq₀.compProd_kernel.2
    rw [Measure.bind_apply ht h1.aemeasurable, ← h2, Measure.snd_apply ht,
      show P.toMeasure = μ₀.bind fun x ↦ (r x).toMeasure from
        hr.bind_eq.symm, Measure.bind_apply (f := fun x ↦ (r x).toMeasure) (measurable_snd ht)
        (WeightedLaw.measurable_toMeasure.comp hr.measurable).aemeasurable]
    exact lintegral_congr fun x ↦ Measure.snd_apply ht
  have hdirac : ∀ᵐ x ∂μ₀,
      (r x).toMeasure = (Kernel.id ×ₖ hp.kernel) x := by
    filter_upwards [hfst] with x hx
    rw [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod]
    have h1 : ∀ᵐ z ∂(r x).toMeasure, z.1 = x := by
      have h2 : ∀ᵐ a ∂(r x).toMeasure.fst, a = x := by
        rw [hx]
        exact (ae_dirac_iff (measurableSet_singleton x)).2 rfl
      exact ae_of_ae_map measurable_fst.aemeasurable h2
    change (r x).toMeasure = ((r x).toMeasure.map Prod.snd).map (Prod.mk x)
    rw [Measure.map_map measurable_prodMk_left measurable_snd]
    conv_lhs => rw [← Measure.map_id (μ := (r x).toMeasure)]
    exact Measure.map_congr (h1.mono fun z hz ↦ Prod.ext hz rfl)
  have hcomp : μ₀ ⊗ₘ hp.kernel = μ₀ ⊗ₘ hq₀.kernel := by
    rw [← hP, Measure.compProd_eq_comp_prod,
      show P.toMeasure = μ₀.bind fun x ↦ (r x).toMeasure from
        hr.bind_eq.symm]
    exact (Measure.bind_congr_right hdirac).symm
  have : Nonempty Y := nonempty_of_isProbabilityMeasure ν₀.toMeasure
  refine lintegral_mono_ae ?_
  filter_upwards [hp.ae_eq_of_compProd_eq hq₀ hcomp, hfst] with x h1 hxf
  change C x (q₀ x) ≤ if (r x).toMeasure.fst = Measure.dirac x then C x (sndLaw (r x)) else ∞
  rw [ite_eq_left hxf, h1]

/-- **The cost is lower semicontinuous along couplings that converge weakly and whose targets
converge as weighted laws**, when the cost is jointly lower semicontinuous and convex in the
conditional law; the conditional laws need not converge. -/
theorem lintegral_le_liminf_of_tendsto_compProd (hw : ∀ y, 1 ≤ w y)
    (hC : LowerSemicontinuous (Function.uncurry C)) (hCc : ∀ x, WeightedLaw.IsConvex (C x))
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X} {νs : ℕ → WeightedLaw w}
    {ν : WeightedLaw w} {qs : ℕ → X → WeightedLaw w} {q : X → WeightedLaw w}
    (hqs : ∀ n, IsTransportPlan (μs n : Measure X) (νs n) (qs n))
    (hq : IsTransportPlan (μ : Measure X) ν q) (hν : Tendsto νs atTop (𝓝 ν))
    {πs : ℕ → ProbabilityMeasure (X × Y)} {π : ProbabilityMeasure (X × Y)}
    (hπs : ∀ n, (πs n : Measure (X × Y)) = (μs n : Measure X) ⊗ₘ (hqs n).kernel)
    (hπ : (π : Measure (X × Y)) = (μ : Measure X) ⊗ₘ hq.kernel)
    (hlim : Tendsto πs atTop (𝓝 π)) :
    ∫⁻ x, C x (q x) ∂(μ : Measure X) ≤ liminf (fun n ↦ ∫⁻ x, C x (qs n x) ∂(μs n : Measure X)) atTop
      := by
  set w' : C(X × Y, ℝ) := sndWeight X w
  have hint (μ₀ : Measure X) [IsProbabilityMeasure μ₀] (ν₀ : WeightedLaw w)
      (q₀ : X → WeightedLaw w) (hq₀ : IsTransportPlan μ₀ ν₀ q₀)
      (π₀ : ProbabilityMeasure (X × Y)) (hπ₀ : (π₀ : Measure (X × Y)) = μ₀ ⊗ₘ hq₀.kernel) :
      Integrable w' (π₀ : Measure (X × Y)) ∧
        ∫ z, w' z ∂(π₀ : Measure (X × Y)) = ∫ y, w y ∂ν₀.toMeasure := by
    have h : (π₀ : Measure (X × Y)).map Prod.snd = ν₀.toMeasure := by
      rw [hπ₀]
      exact hq₀.compProd_kernel.2
    have hi : Integrable w ((π₀ : Measure (X × Y)).map Prod.snd) := h.symm ▸ ν₀.2
    refine ⟨(integrable_map_measure w.continuous.aestronglyMeasurable
      measurable_snd.aemeasurable).1 hi, ?_⟩
    rw [← h, integral_map measurable_snd.aemeasurable w.continuous.aestronglyMeasurable]
    rfl
  set Ps : ℕ → WeightedLaw w' := fun n ↦
    ⟨πs n, (hint _ _ _ (hqs n) _ (hπs n)).1⟩
  set P₀ : WeightedLaw w' := ⟨π, (hint _ _ _ hq _ hπ).1⟩
  have hP : Tendsto Ps atTop (𝓝 P₀) := by
    refine WeightedLaw.tendsto_iff.2 ⟨hlim, ?_⟩
    change Tendsto (fun n ↦ ∫ z, w' z ∂(πs n : Measure (X × Y))) atTop
      (𝓝 (∫ z, w' z ∂(π : Measure (X × Y))))
    simp only [fun n ↦ (hint _ _ _ (hqs n) _ (hπs n)).2, (hint _ _ _ hq _ hπ).2]
    exact (WeightedLaw.tendsto_iff.1 hν).2
  have ht : Tendsto (fun n ↦ (μs n, Ps n)) atTop (𝓝 (μ, P₀)) := by
    refine Tendsto.prodMk_nhds ?_ hP
    have hfst (μ₀ : ProbabilityMeasure X) (π₀ : ProbabilityMeasure (X × Y)) (κ : Kernel X Y)
        [IsMarkovKernel κ] (h : (π₀ : Measure (X × Y)) = (μ₀ : Measure X) ⊗ₘ κ) :
        π₀.map Prod.fst = μ₀ := by
      refine Subtype.ext ?_
      change (π₀ : Measure (X × Y)).fst = μ₀
      rw [h, Measure.fst_compProd]
    have h := ((ProbabilityMeasure.continuous_map continuous_fst).tendsto π).comp hlim
    rw [hfst μ π _ hπ] at h
    exact h.congr fun n ↦ hfst _ _ _ (hπs n)
  refine (le_weakTransportCost_jointCost hC hq (P := P₀) hπ).trans
    ((((lowerSemicontinuous_uncurry_weakTransportCost (X := X) (w := w') (fun z ↦ hw z.2)
      (lowerSemicontinuous_jointCost hC) (isConvex_jointCost hCc)).le_liminf _).trans
      (liminf_le_liminf_of_le ht)).trans ?_)
  rw [← liminf_comp]
  exact liminf_le_liminf (.of_forall fun n ↦
    weakTransportCost_jointCost_le (hqs n) (P := Ps n) (hπs n))

end MathFinLib
