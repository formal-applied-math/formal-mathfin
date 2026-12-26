/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Laws.WeakTransport.Coupling
public import MathFinLib.Probability.Martingales.Immersion
public import MathFinLib.Probability.Martingales.MartingaleSetIntegral
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.Probability.Independence.Conditional

/-!
# Causal couplings of filtered spaces

A joint law of `x` and `y` is causal from a filtration `𝓕` of the first space to a filtration `𝓖`
of the second if, given the whole of `x`, the probability of an event of `𝓖 t` depends on `x` only
through `𝓕 t`, up to null sets.

## Main definitions

* `IsCausalCoupling`, `IsBicausal`: causal and bicausal couplings.
* `jointFiltration`: the filtration of the pair.

## Main results

* `isCausalCoupling_iff_condIndep`: causality is conditional independence.
* `isCausalCoupling_comp`, `isCausalCoupling_prod`, `isCausalCoupling_diag`: composition of the
  conditional laws, the product and the diagonal.
* `isCausalCoupling_map_graph`: the coupling carried by an adapted map.
* `IsCausalCoupling.isImmersion_fst`, `IsCausalCoupling.isImmersion_snd`: the pair is an immersion
  over its marginals.
* `IsBicausal.exists_glue`: gluing along the common coordinate.

## References

* [J. Backhoff-Veraguas, D. Bartl, M. Beiglböck and M. Eder, *Adapted Wasserstein distances and
  stability in mathematical finance*][BackhoffBartlBeiglbockEder2020], Definition 1.2.

## Tags

causal transport, bicausal coupling, immersion, MSC 49Q22, MSC 60G07
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace MathFinLib

/-- Conditional independence given a smaller σ-algebra: conditioning an event of `m₁` on `m₂` is
conditioning it on `m'`. -/
theorem condIndep_iff_condExp_indicator_eq {Ω : Type*} {m' m₁ m₂ mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (h' : m' ≤ m₂) (h₁ : m₁ ≤ mΩ)
    (h₂ : m₂ ≤ mΩ) :
    CondIndep m' m₁ m₂ (h'.trans h₂) μ ↔ ∀ S, MeasurableSet[m₁] S →
      μ[S.indicator fun _ ↦ (1 : ℝ) | m₂] =ᵐ[μ] μ[S.indicator fun _ ↦ (1 : ℝ) | m'] := by
  have hm := h'.trans h₂
  rw [condIndep_iff _ _ _ hm h₁ h₂]
  have hind (S B : Set Ω) : (S ∩ B).indicator (fun _ ↦ (1 : ℝ))
      = (B.indicator fun _ ↦ 1) * S.indicator fun _ ↦ 1 := by
    ext z
    rw [inter_comm, Pi.mul_apply, ← inter_indicator_mul]
    simp
  have hint {S : Set Ω} (hS : MeasurableSet S) :
      Integrable (S.indicator fun _ ↦ (1 : ℝ)) μ := (integrable_const 1).indicator hS
  constructor
  · intro h S hS
    set a : Ω → ℝ := S.indicator fun _ ↦ 1
    refine (ae_eq_condExp_of_forall_setIntegral_eq h₂ (hint (h₁ _ hS))
      (fun _ _ _ ↦ integrable_condExp.integrableOn) (fun B hB _ ↦ ?_)
      (stronglyMeasurable_condExp.mono h').aestronglyMeasurable).symm
    set b : Ω → ℝ := B.indicator fun _ ↦ 1
    have e : b * μ[a | m'] = B.indicator (μ[a | m']) := by
      ext z
      by_cases hz : z ∈ B <;> simp [b, hz]
    have hpull := condExp_mul_of_stronglyMeasurable_right (μ := μ) (m := m') (f := b)
      stronglyMeasurable_condExp (e ▸ integrable_condExp.indicator (h₂ _ hB)) (hint (h₂ _ hB))
    calc ∫ z in B, μ[a | m'] z ∂μ = ∫ z, (b * μ[a | m']) z ∂μ := by
          rw [e, integral_indicator (h₂ _ hB)]
      _ = ∫ z, μ[(S ∩ B).indicator fun _ ↦ (1 : ℝ) | m'] z ∂μ := by
          rw [← integral_condExp hm]
          refine integral_congr_ae (hpull.trans ?_)
          filter_upwards [h S B hS hB] with z hz
          rw [hz, Pi.mul_apply, Pi.mul_apply, mul_comm]
      _ = ∫ z in B, a z ∂μ := by
          rw [integral_condExp hm, ← integral_indicator (h₂ _ hB), indicator_indicator,
            inter_comm]
  · intro h S B hS hB
    set a : Ω → ℝ := S.indicator fun _ ↦ 1
    set b : Ω → ℝ := B.indicator fun _ ↦ 1
    have hbm : StronglyMeasurable[m₂] b := stronglyMeasurable_const.indicator hB
    have hab : Integrable (b * a) μ := hind S B ▸ hint ((h₁ _ hS).inter (h₂ _ hB))
    have h3 : μ[b * a | m₂] =ᵐ[μ] b * μ[a | m'] :=
      (condExp_mul_of_stronglyMeasurable_left hbm hab (hint (h₁ _ hS))).trans
        (EventuallyEq.rfl.mul (h S hS))
    change μ[(S ∩ B).indicator fun _ ↦ (1 : ℝ) | m'] =ᵐ[μ] μ[a | m'] * μ[b | m']
    rw [hind, mul_comm (μ[a | m'])]
    exact (condExp_condExp_of_le h' h₂).symm.trans ((condExp_congr_ae h3).trans
      (condExp_mul_of_stronglyMeasurable_right stronglyMeasurable_condExp
        (integrable_condExp.congr h3) (hint (h₂ _ hB))))

variable {ι X Y Z : Type*} [Preorder ι] {mX : MeasurableSpace X} {mY : MeasurableSpace Y}
  {mZ : MeasurableSpace Z} {𝓕 : Filtration ι mX} {𝓖 : Filtration ι mY} {𝓗 : Filtration ι mZ}

/-- The filtration of the pair: at `t` it knows `𝓕 t` of the first coordinate and `𝓖 t` of the
second. -/
def jointFiltration (𝓕 : Filtration ι mX) (𝓖 : Filtration ι mY) :
    Filtration ι (inferInstance : MeasurableSpace (X × Y)) where
  seq t := (𝓕 t).comap Prod.fst ⊔ (𝓖 t).comap Prod.snd
  mono' _ _ h := sup_le_sup (MeasurableSpace.comap_mono (𝓕.mono h))
    (MeasurableSpace.comap_mono (𝓖.mono h))
  le' t := sup_le ((MeasurableSpace.comap_mono (𝓕.le t)).trans measurable_fst.comap_le)
    ((MeasurableSpace.comap_mono (𝓖.le t)).trans measurable_snd.comap_le)

/-- A joint law of `x` and `y` is **causal** from `𝓕` to `𝓖` if, given the whole of `x`, the
probability of an event of `𝓖 t` is, up to a null set, a function measurable for `𝓕 t`. -/
def IsCausalCoupling [StandardBorelSpace Y] [Nonempty Y] (𝓕 : Filtration ι mX)
    (𝓖 : Filtration ι mY) (π : Measure (X × Y)) [IsFiniteMeasure π] : Prop :=
  ∀ t E, MeasurableSet[𝓖 t] E →
    AEStronglyMeasurable[𝓕 t] (fun x ↦ (π.condKernel x).real E) π.fst

/-- Conditioning an event of `y` on the whole of `x` is integrating against the conditional
law. -/
theorem condExp_indicator_snd_ae_eq_condKernel [StandardBorelSpace Y] [Nonempty Y]
    (π : Measure (X × Y)) [IsFiniteMeasure π] {E : Set Y} (hE : MeasurableSet E) :
    π[(Prod.snd ⁻¹' E).indicator fun _ ↦ (1 : ℝ) | mX.comap Prod.fst]
      =ᵐ[π] fun z ↦ (π.condKernel z.1).real E := by
  have hc : condDistrib Prod.snd Prod.fst π =ᵐ[π.map Prod.fst] π.condKernel := by
    refine condDistrib_ae_eq_of_measure_eq_compProd measurable_fst.aemeasurable
      measurable_snd.aemeasurable ?_
    change π.map id = π.fst ⊗ₘ π.condKernel
    rw [Measure.map_id]
    exact (π.disintegrate π.condKernel).symm
  refine (condExp_ae_eq_integral_condDistrib measurable_fst measurable_snd.aemeasurable
    (f := E.indicator fun _ ↦ (1 : ℝ)) (stronglyMeasurable_const.indicator hE)
    ((integrable_const (1 : ℝ)).indicator (measurable_snd hE))).trans ?_
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hc] with z hz
  rw [hz]
  exact integral_indicator_one hE

/-- **Causality is conditional independence**: `𝓖 t` of the second coordinate is independent of
the whole first coordinate given `𝓕 t` of it. -/
theorem isCausalCoupling_iff_condIndep [StandardBorelSpace X] [StandardBorelSpace Y] [Nonempty Y]
    (π : Measure (X × Y)) [IsFiniteMeasure π] :
    IsCausalCoupling 𝓕 𝓖 π ↔ ∀ t,
      CondIndep ((𝓕 t).comap Prod.fst) ((𝓖 t).comap Prod.snd) (mX.comap Prod.fst)
        ((MeasurableSpace.comap_mono (𝓕.le t)).trans measurable_fst.comap_le) π := by
  refine forall_congr' fun t ↦ ?_
  have h' : (𝓕 t).comap (Prod.fst : X × Y → X) ≤ mX.comap Prod.fst :=
    MeasurableSpace.comap_mono (𝓕.le t)
  have h₂ : mX.comap (Prod.fst : X × Y → X) ≤ (inferInstance : MeasurableSpace (X × Y)) :=
    measurable_fst.comap_le
  rw [condIndep_iff_condExp_indicator_eq h'
    ((MeasurableSpace.comap_mono (𝓖.le t)).trans measurable_snd.comap_le) h₂]
  have hfst {q : X → Prop} (hq : MeasurableSet {x | q x}) :
      (∀ᵐ x ∂π.fst, q x) ↔ ∀ᵐ z ∂π, q z.1 := ae_map_iff measurable_fst.aemeasurable hq
  constructor
  · rintro h S ⟨E, hE, rfl⟩
    obtain ⟨G, hG, hGe⟩ := h E hE
    have ha : π[(Prod.snd ⁻¹' E).indicator fun _ ↦ (1 : ℝ) | mX.comap Prod.fst]
        =ᵐ[π] G ∘ Prod.fst :=
      (condExp_indicator_snd_ae_eq_condKernel π (𝓖.le t _ hE)).trans
        (ae_of_ae_map measurable_fst.aemeasurable hGe)
    have hGm : StronglyMeasurable[(𝓕 t).comap Prod.fst] (G ∘ (Prod.fst : X × Y → X)) :=
      hG.comp_measurable (comap_measurable _)
    refine ha.trans (EventuallyEq.symm ?_)
    refine (condExp_condExp_of_le h' h₂).symm.trans ((condExp_congr_ae ha).trans ?_)
    rw [condExp_of_stronglyMeasurable (h'.trans h₂) hGm (integrable_condExp.congr ha)]
  · intro h E hE
    have hm : StronglyMeasurable[(𝓕 t).comap Prod.fst]
        (π[(Prod.snd ⁻¹' E).indicator fun _ ↦ (1 : ℝ) | (𝓕 t).comap (Prod.fst : X × Y → X)]) :=
      stronglyMeasurable_condExp
    obtain ⟨G, hG, hGe⟩ := hm.exists_eq_measurable_comp (mY := 𝓕 t) (f := Prod.fst)
    refine ⟨G, hG, (hfst ?_).2 ?_⟩
    · exact measurableSet_eq_fun (Kernel.measurable_coe _ (𝓖.le t _ hE)).ennreal_toReal
        (hG.mono (𝓕.le t)).measurable
    · filter_upwards [condExp_indicator_snd_ae_eq_condKernel π (𝓖.le t _ hE),
        h _ ⟨E, hE, rfl⟩] with z h1 h2
      rw [← h1, h2, hGe]
      rfl

/-- Integrals of a bounded function of `𝓖 t` against the conditional law of a causal coupling are
functions of `𝓕 t`. -/
theorem IsCausalCoupling.aestronglyMeasurable_integral [StandardBorelSpace Y] [Nonempty Y]
    {π : Measure (X × Y)} [IsFiniteMeasure π] (hπ : IsCausalCoupling 𝓕 𝓖 π) {t : ι} {g : Y → ℝ}
    (hg : StronglyMeasurable[𝓖 t] g) (hgb : ∀ y, ‖g y‖ ≤ 1) :
    AEStronglyMeasurable[𝓕 t] (fun x ↦ ∫ y, g y ∂π.condKernel x) π.fst := by
  set s := hg.approxBounded 1
  have hle := 𝓖.le t
  have hs (n : ℕ) : AEStronglyMeasurable[𝓕 t] (fun x ↦ ∫ y, s n y ∂π.condKernel x) π.fst := by
    have e : (fun x ↦ ∫ y, s n y ∂π.condKernel x) = fun x ↦
        ∑ c ∈ ((s n).toLargerSpace hle).range, (π.condKernel x).real (s n ⁻¹' {c}) * c := by
      funext x
      have hi : Integrable ((s n).toLargerSpace hle) (π.condKernel x) :=
        SimpleFunc.integrable_of_isFiniteMeasure _
      exact (SimpleFunc.integral_eq_sum _ hi).trans
        (Finset.sum_congr rfl fun c _ ↦ smul_eq_mul _ _)
    rw [e, ← Finset.sum_fn]
    refine Finset.sum_induction _ (fun f ↦ AEStronglyMeasurable[𝓕 t] f π.fst)
      (fun _ _ h h' ↦ h.add h') aestronglyMeasurable_const fun c _ ↦ ?_
    exact (hπ t _ (@SimpleFunc.measurableSet_fiber _ _ (𝓖 t) (s n) c)).mul_const c
  have hlim (x : X) : Tendsto (fun n ↦ ∫ y, s n y ∂π.condKernel x) atTop
      (𝓝 (∫ y, g y ∂π.condKernel x)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
      (fun n ↦ ((s n).toLargerSpace hle).stronglyMeasurable.aestronglyMeasurable)
      (integrable_const _)
      (fun n ↦ .of_forall fun y ↦ hg.norm_approxBounded_le zero_le_one n y)
      (.of_forall fun y ↦ hg.tendsto_approxBounded_of_norm_le (hgb y))
  set F : X → ℝ := fun x ↦
    limUnder atTop fun n ↦ (hs n).mk (fun x ↦ ∫ y, s n y ∂π.condKernel x) x
  have hF : StronglyMeasurable[𝓕 t] F := by
    have h (n : ℕ) := (hs n).stronglyMeasurable_mk
    let _ : MeasurableSpace X := 𝓕 t
    exact StronglyMeasurable.limUnder h
  refine ⟨F, hF, ?_⟩
  filter_upwards [ae_all_iff.2 fun n ↦ (hs n).ae_eq_mk] with x hx
  exact (((hlim x).congr hx).limUnder_eq).symm

/-- A kernel which disintegrates a measure is its conditional kernel almost everywhere. -/
theorem ae_eq_condKernel_of_eq_compProd {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [StandardBorelSpace B] [Nonempty B] {π : Measure (A × B)} [IsFiniteMeasure π] {μ : Measure A}
    [IsFiniteMeasure μ] {ν : Kernel A B} [IsMarkovKernel ν] (e : π = μ ⊗ₘ ν) :
    ∀ᵐ x ∂μ, ν x = π.condKernel x := by
  have hfst : π.fst = μ := by rw [e, Measure.fst_compProd]
  have h := eq_condKernel_of_measure_eq_compProd (ρ := π) ν (by rw [hfst]; exact e)
  rwa [hfst] at h

/-- Composing the conditional laws of two causal couplings gives a causal coupling. -/
theorem isCausalCoupling_comp [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace Z]
    [Nonempty Z] {π₁ : Measure (X × Y)} {π₂ : Measure (Y × Z)} {π₃ : Measure (X × Z)}
    [IsFiniteMeasure π₁] [IsFiniteMeasure π₂] [IsFiniteMeasure π₃]
    (h₁ : IsCausalCoupling 𝓕 𝓖 π₁) (h₂ : IsCausalCoupling 𝓖 𝓗 π₂) {P : Measure X}
    {Q : Measure Y} [IsFiniteMeasure P] [IsFiniteMeasure Q] {η : Kernel X Y} {κ : Kernel Y Z}
    [IsMarkovKernel η] [IsMarkovKernel κ] (e₁ : π₁ = P ⊗ₘ η) (e₂ : π₂ = Q ⊗ₘ κ)
    (hQ : η ∘ₘ P = Q) (e₃ : π₃ = P ⊗ₘ (κ ∘ₖ η)) : IsCausalCoupling 𝓕 𝓗 π₃ := by
  intro t E hE
  have hEm : MeasurableSet E := 𝓗.le t _ hE
  have h₂' := h₂ t E hE
  have f₂ : π₂.fst = Q := by rw [e₂, Measure.fst_compProd]
  rw [f₂] at h₂'
  set k := h₂'.mk _ with hk
  set g : Y → ℝ := fun y ↦ max 0 (min (k y) 1) with hgdef
  have hg : StronglyMeasurable[𝓖 t] g :=
    (continuous_const.max (continuous_id.min continuous_const)).comp_stronglyMeasurable
      h₂'.stronglyMeasurable_mk
  have hgb (y : Y) : ‖g y‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_right _ _)
  have hκ : ∀ᵐ y ∂Q, (κ y).real E = g y := by
    filter_upwards [ae_eq_condKernel_of_eq_compProd e₂, h₂'.ae_eq_mk] with y h1 h2
    have e : k y = (κ y).real E := by
      rw [hk, ← h2, h1]
    simp only [hgdef, e]
    rw [min_eq_left measureReal_le_one, max_eq_right measureReal_nonneg]
  have h := h₁.aestronglyMeasurable_integral hg hgb
  have f₁ : π₁.fst = P := by rw [e₁, Measure.fst_compProd]
  have f₃ : π₃.fst = P := by rw [e₃, Measure.fst_compProd]
  rw [f₁] at h
  rw [f₃]
  refine h.congr ?_
  rw [← hQ] at hκ
  filter_upwards [ae_eq_condKernel_of_eq_compProd e₁,
    ae_eq_condKernel_of_eq_compProd e₃, Measure.ae_ae_of_ae_comp hκ] with x hx₁ hx₃ hx
  rw [← hx₁, ← hx₃, ← integral_congr_ae hx, measureReal_def, Kernel.comp_apply' _ _ _ hEm]
  exact integral_toReal (κ.measurable_coe hEm).aemeasurable
    (.of_forall fun _ ↦ measure_lt_top _ _)

/-- The product of two laws is causal. -/
theorem isCausalCoupling_prod [StandardBorelSpace Y] [Nonempty Y] (μ : Measure X)
    [IsFiniteMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν] :
    IsCausalCoupling 𝓕 𝓖 (μ.prod ν) := by
  intro t E _
  have hfst : (μ.prod ν).fst = μ := by simp
  have h : ∀ᵐ x ∂μ, Kernel.const _ ν x = (μ.prod ν).condKernel x :=
    ae_eq_condKernel_of_eq_compProd Measure.compProd_const.symm
  rw [hfst]
  refine (aestronglyMeasurable_const (b := ν.real E)).congr (h.mono fun x hx ↦ ?_)
  change ν.real E = ((μ.prod ν).condKernel x).real E
  rw [← hx, Kernel.const_apply]

/-- A coupling which carries `x` to `r x` is causal if `r` does not look into the future. -/
theorem isCausalCoupling_map_graph [StandardBorelSpace Y] [Nonempty Y] (μ : Measure X)
    [IsFiniteMeasure μ] {r : X → Y} (hr : Measurable r) (h : ∀ t, Measurable[𝓕 t, 𝓖 t] r) :
    IsCausalCoupling 𝓕 𝓖 (μ.map fun x ↦ (x, r x)) := by
  intro t E hE
  have hfst : (μ.map fun x ↦ (x, r x)).fst = μ :=
    (Measure.fst_map_prodMk measurable_id hr).trans Measure.map_id
  have hk : ∀ᵐ x ∂μ, Kernel.deterministic r hr x = (μ.map fun x ↦ (x, r x)).condKernel x :=
    ae_eq_condKernel_of_eq_compProd (Measure.compProd_deterministic hr).symm
  rw [hfst]
  have hi : StronglyMeasurable[𝓕 t] ((r ⁻¹' E).indicator fun _ ↦ (1 : ℝ)) :=
    stronglyMeasurable_const.indicator (h t hE)
  refine hi.aestronglyMeasurable.congr (hk.mono fun x hx ↦ ?_)
  change _ = ((μ.map fun x ↦ (x, r x)).condKernel x).real E
  rw [← hx, Kernel.deterministic_apply, measureReal_def, Measure.dirac_apply' _ (𝓖.le t _ hE)]
  by_cases hxE : r x ∈ E <;> simp [hxE]

/-- The diagonal coupling of a law with itself is causal. -/
theorem isCausalCoupling_diag [StandardBorelSpace X] [Nonempty X] (μ : Measure X)
    [IsFiniteMeasure μ] : IsCausalCoupling 𝓕 𝓕 (μ.map fun x ↦ (x, x)) :=
  isCausalCoupling_map_graph μ measurable_id fun _ ↦ measurable_id

/-- Under a causal law, conditioning a function of `x` on the past of the pair is conditioning it
on the past of `x`. -/
theorem IsCausalCoupling.setIntegral_eq [StandardBorelSpace Y] [Nonempty Y] {π : Measure (X × Y)}
    [IsProbabilityMeasure π] (hπ : IsCausalCoupling 𝓕 𝓖 π) (t : ι) {U : X → ℝ}
    (hU : Integrable U π.fst) {S : Set (X × Y)}
    (hS : MeasurableSet[jointFiltration 𝓕 𝓖 t] S) :
    ∫ z in S, U z.1 ∂π = ∫ z in S, π.fst[U | 𝓕 t] z.1 ∂π := by
  have hle := 𝓕.le t
  set V := π.fst[U | 𝓕 t] with hVdef
  have hV : Integrable V π.fst := integrable_condExp
  have hint {W : X → ℝ} (hW : Integrable W π.fst) : Integrable (fun z : X × Y ↦ W z.1) π :=
    hW.comp_measurable measurable_fst
  have hdis : π.fst ⊗ₘ π.condKernel = π := π.disintegrate π.condKernel
  have hrect {W : X → ℝ} (hW : Integrable W π.fst) {C : Set X} {E : Set Y}
      (hC : MeasurableSet C) (hE : MeasurableSet E) :
      ∫ z in C ×ˢ E, W z.1 ∂π = ∫ x in C, W x * (π.condKernel x).real E ∂π.fst := by
    have h := Measure.setIntegral_compProd (μ := π.fst) (κ := π.condKernel)
      (f := fun z : X × Y ↦ W z.1) hC hE (hdis.symm ▸ hint hW).integrableOn
    rw [hdis] at h
    rw [h]
    exact integral_congr_ae (.of_forall fun x ↦ by
      simp only [setIntegral_const, smul_eq_mul, mul_comm])
  have key {C : Set X} {E : Set Y} (hC : MeasurableSet[𝓕 t] C) (hE : MeasurableSet[𝓖 t] E) :
      ∫ z in C ×ˢ E, U z.1 ∂π = ∫ z in C ×ˢ E, V z.1 ∂π := by
    rw [hrect hU (hle _ hC) (𝓖.le t _ hE), hrect hV (hle _ hC) (𝓖.le t _ hE)]
    set g := fun x ↦ (π.condKernel x).real E
    have hg : AEStronglyMeasurable[𝓕 t] g π.fst := hπ t E hE
    have hgb : ∀ᵐ x ∂π.fst, ‖g x‖ ≤ 1 := .of_forall fun x ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
    have hUg : Integrable (g * U) π.fst := hU.bdd_mul (hg.mono hle) hgb
    have hpull : π.fst[g * U | 𝓕 t] =ᵐ[π.fst] g * V :=
      condExp_mul_of_aestronglyMeasurable_left hg hUg hU
    have h1 := setIntegral_condExp hle hUg hC
    rw [integral_congr_ae (ae_restrict_of_ae hpull)] at h1
    simpa only [Pi.mul_apply, mul_comm] using h1.symm
  refine setIntegral_eq_of_isPiSystem ((jointFiltration 𝓕 𝓖).le t)
    (C := image2 (· ×ˢ ·) {C | MeasurableSet[𝓕 t] C} {E | MeasurableSet[𝓖 t] E}) ?_ ?_
    (hint hU) (hint hV) ?_ ?_ hS
  · exact (@generateFrom_prod _ _ (𝓕 t) (𝓖 t)).symm
  · exact @isPiSystem_prod _ _ (𝓕 t) (𝓖 t)
  · have h := key (C := univ) (E := univ) .univ .univ
    rwa [univ_prod_univ, setIntegral_univ, setIntegral_univ] at h
  · rintro _ ⟨C, hC, E, hE, rfl⟩
    exact key hC hE

/-- Under a causal law the pair is an immersion over the law of the first coordinate. -/
theorem IsCausalCoupling.isImmersion_fst [StandardBorelSpace Y] [Nonempty Y] {π : Measure (X × Y)}
    [IsProbabilityMeasure π] (hπ : IsCausalCoupling 𝓕 𝓖 π) :
    IsImmersion Prod.fst (jointFiltration 𝓕 𝓖) π 𝓕 π.fst := by
  have hp : MeasurePreserving Prod.fst π π.fst := ⟨measurable_fst, rfl⟩
  have hcl (t : ι) : (𝓕 t).comap Prod.fst ≤ jointFiltration 𝓕 𝓖 t := le_sup_left
  refine .of_generateFrom hp hcl (𝒞 := {s | MeasurableSet s})
    MeasurableSpace.generateFrom_measurableSet.symm MeasurableSpace.isPiSystem_measurableSet
    fun t B hB ↦ ?_
  set U : X → ℝ := B.indicator fun _ ↦ 1
  have hU : Integrable U π.fst := (integrable_const 1).indicator hB
  have hV : Integrable (π.fst[U | 𝓕 t] ∘ Prod.fst) π :=
    hp.integrable_comp_of_integrable integrable_condExp
  exact (ae_eq_condExp_of_forall_setIntegral_eq ((jointFiltration 𝓕 𝓖).le t)
    (hp.integrable_comp_of_integrable hU) (fun _ _ _ ↦ hV.integrableOn)
    (fun S hS _ ↦ (hπ.setIntegral_eq t hU hS).symm)
    (stronglyMeasurable_condExp.comp_measurable
      (Measurable.of_comap_le (hcl t))).aestronglyMeasurable).symm

/-- If the swapped law is causal, the pair is an immersion over the law of the second
coordinate. -/
theorem IsCausalCoupling.isImmersion_snd [StandardBorelSpace X] [Nonempty X] {π : Measure (X × Y)}
    [IsProbabilityMeasure π] (hπ : IsCausalCoupling 𝓖 𝓕 (π.map Prod.swap)) :
    IsImmersion Prod.snd (jointFiltration 𝓕 𝓖) π 𝓖 π.snd := by
  have := (Measure.isProbabilityMeasure_map_iff (μ := π) measurable_swap.aemeasurable).2
    inferInstance
  have h' := hπ.isImmersion_fst
  rw [Measure.fst_map_swap] at h'
  have hsw (t : ι) : Measurable[jointFiltration 𝓕 𝓖 t, jointFiltration 𝓖 𝓕 t]
      (Prod.swap : X × Y → Y × X) := by
    refine .of_comap_le ?_
    change MeasurableSpace.comap Prod.swap ((𝓖 t).comap Prod.fst ⊔ (𝓕 t).comap Prod.snd) ≤ _
    rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
    exact sup_le le_sup_right le_sup_left
  have hp : MeasurePreserving Prod.snd π π.snd := ⟨measurable_snd, rfl⟩
  have hcl (t : ι) : (𝓖 t).comap Prod.snd ≤ jointFiltration 𝓕 𝓖 t := le_sup_right
  refine ⟨hp, hcl, fun t W hW ↦ ?_⟩
  have hV : Integrable (π.snd[W | 𝓖 t] ∘ Prod.snd) π :=
    hp.integrable_comp_of_integrable integrable_condExp
  have hWp : Integrable (W ∘ Prod.snd) π := hp.integrable_comp_of_integrable hW
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((jointFiltration 𝓕 𝓖).le t) hWp
    (fun _ _ _ ↦ hV.integrableOn) (fun S hS _ ↦ ?_)
    (stronglyMeasurable_condExp.comp_measurable
      (Measurable.of_comap_le (hcl t))).aestronglyMeasurable).symm
  set e : X × Y ≃ᵐ Y × X := MeasurableEquiv.prodComm
  set S' : Set (Y × X) := Prod.swap ⁻¹' S
  have hsw' : Measurable[jointFiltration 𝓖 𝓕 t, jointFiltration 𝓕 𝓖 t]
      (Prod.swap : Y × X → X × Y) := by
    refine .of_comap_le ?_
    change MeasurableSpace.comap Prod.swap ((𝓕 t).comap Prod.fst ⊔ (𝓖 t).comap Prod.snd) ≤ _
    rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
    exact sup_le le_sup_right le_sup_left
  have hS' : MeasurableSet[jointFiltration 𝓖 𝓕 t] S' := hsw' hS
  have hint (f : Y × X → ℝ) : ∫ z in S', f z ∂π.map Prod.swap = ∫ z in S, f z.swap ∂π := by
    change ∫ z in S', f z ∂π.map e = _
    rw [setIntegral_map_equiv]
    rfl
  have h2 : ∫ z in S', π.snd[W | 𝓖 t] z.1 ∂π.map Prod.swap
      = ∫ z in S', W z.1 ∂π.map Prod.swap := by
    rw [← setIntegral_condExp ((jointFiltration 𝓖 𝓕).le t)
      (show Integrable (fun z : Y × X ↦ W z.1) (π.map Prod.swap) from
        h'.measurePreserving.integrable_comp_of_integrable hW) hS']
    exact setIntegral_congr_ae ((jointFiltration 𝓖 𝓕).le t _ hS')
      ((h'.condExp_comp t W hW).mono fun _ h _ ↦ h.symm)
  rw [hint, hint] at h2
  exact h2

/-- A coupling of `P` and `Q` which is causal in both directions. -/
structure IsBicausal [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y] [Nonempty Y]
    (𝓕 : Filtration ι mX) (𝓖 : Filtration ι mY) (P : Measure X) (Q : Measure Y)
    (π : Measure (X × Y)) [IsFiniteMeasure π] : Prop where
  /-- The first coordinate has law `P`. -/
  fst_eq : π.fst = P
  /-- The second coordinate has law `Q`. -/
  snd_eq : π.snd = Q
  /-- The second coordinate does not look into the future of the first. -/
  causal : IsCausalCoupling 𝓕 𝓖 π
  /-- The first coordinate does not look into the future of the second. -/
  causal_swap : IsCausalCoupling 𝓖 𝓕 (π.map Prod.swap)

/-- Swapping the two coordinates of a bicausal coupling gives a bicausal coupling. -/
theorem IsBicausal.swap [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y] [Nonempty Y]
    {P : Measure X} {Q : Measure Y} {π : Measure (X × Y)} [IsFiniteMeasure π]
    (h : IsBicausal 𝓕 𝓖 P Q π) : IsBicausal 𝓖 𝓕 Q P (π.map Prod.swap) := by
  have hs : (π.map Prod.swap).map Prod.swap = π := by
    rw [Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id]
  exact ⟨by rw [Measure.fst_map_swap, h.snd_eq], by rw [Measure.snd_map_swap, h.fst_eq],
    h.causal_swap, by simpa only [hs] using h.causal⟩

/-- **Gluing**: two bicausal couplings are glued along the common coordinate. The law `Λ` of
`(y, x, z)` has the two couplings and the glued one as marginals. -/
theorem IsBicausal.exists_glue [StandardBorelSpace X] [Nonempty X]
    {𝓕 𝓖 𝓗 : Filtration ι mX} {P Q R : Measure X} {π₁ π₂ : Measure (X × X)}
    [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂] (h₁ : IsBicausal 𝓕 𝓖 P Q π₁)
    (h₂ : IsBicausal 𝓖 𝓗 Q R π₂) :
    ∃ (π₃ : Measure (X × X)) (_ : IsProbabilityMeasure π₃) (Λ : Measure (X × (X × X))),
      IsProbabilityMeasure Λ ∧ IsBicausal 𝓕 𝓗 P R π₃ ∧
      MeasurePreserving (fun w ↦ (w.2.1, w.1)) Λ π₁ ∧
      MeasurePreserving (fun w ↦ (w.1, w.2.2)) Λ π₂ ∧
      MeasurePreserving Prod.snd Λ π₃ := by
  set κ := (π₁.map Prod.swap).condKernel
  set ρ := π₂.condKernel
  have hQ₂ : π₂.fst = Q := h₂.fst_eq
  have hQ₁ : π₁.snd = Q := h₁.snd_eq
  have : IsProbabilityMeasure Q := hQ₂ ▸ inferInstance
  have hss : ∀ ν : Measure (X × X), (ν.map Prod.swap).map Prod.swap = ν := fun ν ↦ by
    rw [Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id]
  have hsw (ν : Measure (X × X)) [IsProbabilityMeasure ν] :
      IsProbabilityMeasure (ν.map Prod.swap) :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  have := hsw π₁
  have := hsw π₂
  have hκ : Q ⊗ₘ κ = π₁.map Prod.swap := by
    have := (π₁.map Prod.swap).disintegrate (π₁.map Prod.swap).condKernel
    rwa [Measure.fst_map_swap, hQ₁] at this
  have hρ : Q ⊗ₘ ρ = π₂ := hQ₂ ▸ π₂.disintegrate π₂.condKernel
  set G := (κ ×ₖ ρ) ∘ₘ Q with hG
  have := hsw G
  have hGs : G.map Prod.swap = (ρ ×ₖ κ) ∘ₘ Q := by
    rw [hG, Measure.map_comp _ _ measurable_swap, Kernel.map_prod_swap]
  have hG₁ : G = π₁.fst ⊗ₘ (ρ ∘ₖ π₁.condKernel) := by
    rw [hG, ← hQ₂]
    exact glue_eq_compProd π₁ π₂ (hQ₁.trans hQ₂.symm)
  have hG₂ : G.map Prod.swap =
      (π₂.map Prod.swap).fst ⊗ₘ (κ ∘ₖ (π₂.map Prod.swap).condKernel) := by
    have h := glue_eq_compProd (π₂.map Prod.swap) (π₁.map Prod.swap)
      (by rw [Measure.snd_map_swap, Measure.fst_map_swap, hQ₂, hQ₁])
    simp only [hss] at h
    rw [Measure.fst_map_swap, hQ₁] at h
    rw [hGs]
    exact h
  have h₃ : IsBicausal 𝓕 𝓗 P R G := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hG₁, Measure.fst_compProd]
      exact h₁.fst_eq
    · rw [← Measure.fst_map_swap, hG₂, Measure.fst_compProd, Measure.fst_map_swap]
      exact h₂.snd_eq
    · refine isCausalCoupling_comp h₁.causal h₂.causal (π₁.disintegrate π₁.condKernel).symm
        hρ.symm ?_ hG₁
      rw [← Measure.snd_compProd, π₁.disintegrate π₁.condKernel, hQ₁]
    · have hd := (π₂.map Prod.swap).disintegrate (π₂.map Prod.swap).condKernel
      refine isCausalCoupling_comp h₂.causal_swap h₁.causal_swap hd.symm hκ.symm ?_ hG₂
      rw [← Measure.snd_compProd, hd, Measure.snd_map_swap, hQ₂]
  have hint : ∀ F : X × (X × X) → ℝ≥0∞, Measurable F →
      ∫⁻ w, F w ∂Q ⊗ₘ (κ ×ₖ ρ) = ∫⁻ y, ∫⁻ x, ∫⁻ z, F (y, x, z) ∂ρ y ∂κ y ∂Q := by
    intro F hF
    rw [Measure.lintegral_compProd hF]
    refine lintegral_congr fun y ↦ ?_
    rw [Kernel.prod_apply, lintegral_prod _ (by fun_prop)]
  refine ⟨G, inferInstance, Q ⊗ₘ (κ ×ₖ ρ), inferInstance, h₃, ?_, ?_, ?_⟩
  · have hm : Measurable fun w : X × (X × X) ↦ (w.2.1, w.1) := by fun_prop
    refine ⟨hm, Measure.ext_of_lintegral _ fun c hc ↦ ?_⟩
    rw [lintegral_map hc hm, hint _ (by fun_prop), ← hss π₁, ← hκ,
      lintegral_map hc measurable_swap, Measure.lintegral_compProd (by fun_prop)]
    simp
  · have hm : Measurable fun w : X × (X × X) ↦ (w.1, w.2.2) := by fun_prop
    refine ⟨hm, Measure.ext_of_lintegral _ fun c hc ↦ ?_⟩
    rw [lintegral_map hc hm, hint _ (by fun_prop), ← hρ, Measure.lintegral_compProd hc]
    simp
  · exact ⟨measurable_snd, by rw [← Measure.snd, Measure.snd_compProd]⟩

end MathFinLib
