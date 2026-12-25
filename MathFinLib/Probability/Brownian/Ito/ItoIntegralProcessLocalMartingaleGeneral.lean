/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Probability.Brownian.Ito.ItoIntegralProcessContinuousModification
public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonContinuous
public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonProcess
public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonProcessMartingale
public import MathFinLib.Probability.Martingales.CompletedFiltration
import MathFinLib.Probability.Martingales.MartingaleSetIntegral

/-!
# The general-integrand Itô integral as a continuous local martingale

The continuous modification (`itoContinuousMod`) is a martingale that is
continuous only *almost surely* — its `limUnder` paths are junk off the
convergence set. Degenne's `Martingale.IsLocalMartingale` needs paths càdlàg for
**every** `ω`, which forces an everywhere-continuous representative; but the
modification on a null set can only be repaired while staying adapted if the
filtration carries the null sets. This file works with the **null-augmented
filtration** `𝓕 ⊔ 𝓝` (`nullAugmentation`, from `Martingales/CompletedFiltration`) —
the **completeness** half of the "usual conditions" (right-continuity, the other
half, is neither added nor needed here) — and proves the
cond-expectation-invariance under it. This is the measure-theoretic core of the
everywhere-continuous local-martingale upgrade in
`exists_continuous_localMartingale_modification`.

## Main definitions

* `augFiltration`: the null-augmented Brownian filtration `𝓕ᴮ ⊔ 𝓝`.
* `itoLocalMod`: the everywhere-defined representative of the continuous modification, clamped to
  `[0,T]` via `min · T` and zeroed off a good set `G`.

## Main results

* `condExp_sup_nulls`: conditioning on `m₁ ⊔ 𝓝` agrees `μ`-almost everywhere with conditioning on
  `m₁`.
* `martingale_nullAugmentation_of_ac` allows the martingale law to be absolutely continuous
  with respect to the law used to augment the filtration, and
  `isLocalMartingale_nullAugmentation_of_ac` is the same for local martingales.
* `supermartingale_nullAugmentation`: a supermartingale stays one under the null augmentation of
  its filtration.
* `condExp_itoProcessCLM_min`: the `L²` Itô process frozen at `T` satisfies the martingale
  identity `E[M_{j∧T} | 𝓕_i] = M_{i∧T}` a.e. for `i ≤ j`.
* `condExp_itoLocalMod`: `itoLocalMod` satisfies the martingale identity on the null
  augmentation, for any co-null `G`.
* `exists_continuous_localMartingale_modification`: the general-integrand Itô process on `[0,T]`
  has a modification with everywhere-continuous paths that is an `IsLocalMartingale` for the
  null-augmented Brownian filtration `augFiltration`.

## References

* [Y. F. Saporito, *Stochastic Processes*][Saporito], Ch 7

## Tags

null-augmented filtration, usual conditions, completeness, local martingale,
continuous modification, Itô integral, MSC 60G44, MSC 60G07, MSC 60H05
-/

@[expose] public section

open MathFinLib.ItoIntegralL2 (natFiltration)
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT)
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace MathFinLib
namespace ItoLocalMartingale

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Cond-expectation invariance under the null augmentation.** Conditioning on
the null-augmented σ-algebra `m₁ ⊔ 𝓝` agrees `μ`-a.e. with conditioning on `m₁`:
the extra information is only null sets, which carry no information. Proof:
`μ[f | m₁]` is `m₁`-measurable (hence `(m₁ ⊔ 𝓝)`-measurable) and satisfies the
`(m₁ ⊔ 𝓝)`-set-integral characterisation of the conditional expectation, because
every `(m₁ ⊔ 𝓝)`-set is `=ᵐ` an `m₁`-set (`exists_ae_eq_of_sup_nulls`) over which
the `m₁`-characterisation already holds. -/
theorem condExp_sup_nulls [IsFiniteMeasure μ] {m₁ : MeasurableSpace Ω} (hm₁ : m₁ ≤ m0)
    {f : Ω → ℝ} (hf : Integrable f μ) :
    μ[f | m₁ ⊔ nullsAlg m0 μ] =ᵐ[μ] μ[f | m₁] := by
  have hm : m₁ ⊔ nullsAlg m0 μ ≤ m0 := sup_le hm₁ nullsAlg_le
  have : SigmaFinite (μ.trim hm₁) := (isFiniteMeasure_trim hm₁).toSigmaFinite
  have : SigmaFinite (μ.trim hm) := (isFiniteMeasure_trim hm).toSigmaFinite
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hf
    (fun s _ _ ↦ integrable_condExp.integrableOn) (fun s hs _ ↦ ?_)
    ((stronglyMeasurable_condExp.mono le_sup_left).aestronglyMeasurable)).symm
  obtain ⟨t, htm, hst⟩ := exists_ae_eq_of_sup_nulls hs
  rw [setIntegral_congr_set hst, setIntegral_condExp hm₁ hf htm]
  exact (setIntegral_congr_set hst).symm

/-- Adding the null events of `μ` preserves every martingale whose law is
absolutely continuous with respect to `μ`. -/
theorem martingale_nullAugmentation_of_ac {Q : Measure Ω} [IsFiniteMeasure Q]
    {𝓕 : Filtration ℝ≥0 m0} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {X : ℝ≥0 → Ω → E} (hQ : Q ≪ μ) (hX : Martingale X 𝓕 Q) :
    Martingale X (nullAugmentation 𝓕 μ) Q := by
  refine martingale_iff_setIntegral_eq.mpr
    ⟨fun t ↦ (hX.stronglyAdapted t).mono le_sup_left, hX.integrable, ?_⟩
  intro i j hij A hA
  obtain ⟨B, hB, he⟩ := exists_ae_eq_of_sup_nulls (m₁ := 𝓕 i) (μ := μ) hA
  have he' : A =ᵐ[Q] B := hQ.ae_le he
  rw [setIntegral_congr_set he', setIntegral_congr_set he']
  exact hX.setIntegral_eq hij hB

/-- Adding the null events of `μ` preserves every local martingale whose law is absolutely
continuous with respect to `μ`. -/
theorem isLocalMartingale_nullAugmentation_of_ac {Q : Measure Ω} [IsFiniteMeasure Q]
    {𝓕 : Filtration ℝ≥0 m0} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {X : ℝ≥0 → Ω → E} (hQ : Q ≪ μ) (hX : IsLocalMartingale X 𝓕 Q) :
    IsLocalMartingale X (nullAugmentation 𝓕 μ) Q := by
  obtain ⟨σ, hσ, hm⟩ := hX
  have hle (t : ℝ≥0) : 𝓕 t ≤ nullAugmentation 𝓕 μ t := le_sup_left
  exact ⟨σ, ⟨⟨fun n t ↦ hle t _ (hσ.isStoppingTime n t), hσ.tendsto_top⟩, hσ.mono⟩,
    fun n ↦ ⟨martingale_nullAugmentation_of_ac hQ (hm n).1, (hm n).2⟩⟩

/-- **A supermartingale stays one under the null augmentation**: adaptedness is inherited, and
conditioning on `𝓕 i ⊔ 𝓝` agrees a.e. with conditioning on `𝓕 i` (`condExp_sup_nulls`). -/
theorem supermartingale_nullAugmentation [IsFiniteMeasure μ] {𝓕 : Filtration ℝ≥0 m0}
    {U : ℝ≥0 → Ω → ℝ} (hU : Supermartingale U 𝓕 μ) :
    Supermartingale U (nullAugmentation 𝓕 μ) μ := by
  refine ⟨fun t => (hU.stronglyAdapted t).mono le_sup_left, ?_, hU.integrable⟩
  intro i j hij
  exact (condExp_sup_nulls (𝓕.le i) (hU.integrable j)).trans_le (hU.2.1 i j hij)

/-- **An almost-sure property holds on a co-null set of the null σ-algebra**: a measurable
null set covers the exceptional set (`exists_measurable_superset_of_null`), and its complement is
a set of `nullsAlg`. Zeroing a process off such a set keeps it adapted to the null augmentation. -/
theorem exists_nullsAlg_of_ae {p : Ω → Prop} (h : ∀ᵐ ω ∂μ, p ω) :
    ∃ G : Set Ω, MeasurableSet[nullsAlg m0 μ] G ∧ μ Gᶜ = 0 ∧ ∀ ω ∈ G, p ω := by
  obtain ⟨N, hsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  exact ⟨Nᶜ, (MeasurableSpace.measurableSet_generateFrom
    (show N ∈ {s | MeasurableSet[m0] s ∧ μ s = 0} from ⟨hNm, hN0⟩)).compl,
    by rwa [compl_compl], fun ω hω ↦ not_not.mp fun h ↦ hω (hsub h)⟩

/-- A process continuous on `[0, T]` along the paths of `G`, frozen at `T` and zeroed off `G`, has
every path continuous. -/
theorem continuous_indicator_min {G : Set Ω} {T : ℝ≥0} {X : ℝ≥0 → Ω → ℝ}
    (hX : ∀ ω ∈ G, ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T)) (ω : Ω) :
    Continuous fun t ↦ G.indicator (X (min t T)) ω := by
  by_cases hω : ω ∈ G
  · simp only [Set.indicator_of_mem hω]
    exact (hX ω hω).comp_continuous (continuous_id.min continuous_const)
      fun t ↦ ⟨zero_le, min_le_right _ _⟩
  · simpa only [Set.indicator_of_notMem hω] using continuous_const

end ItoLocalMartingale

namespace ItoIntegralProcessLocalMartingaleGeneral

open ItoIntegralL2 ItoIntegralCLM ItoIntegralProcessGeneral
open ItoIntegralProcessContinuousModification ItoLocalMartingale
open MathFinLib.FilteredIto.CommonContinuous (approxSeq itoContinuousMod
    itoContinuousMod_continuousOn
    itoContinuousMod_tendsto)
open MathFinLib.FilteredIto.CommonProcess (itoSimpleProcess itoSimpleProcess_isMartingale)

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)

/-- The **null-augmented Brownian filtration** `𝓕ᴮ ⊔ 𝓝`: at each time it adjoins the
`μ`-null measurable sets to `𝓕ᴮ_t`. This supplies the **completeness** (null-set
augmentation) needed to repair the a.e.-continuous modification into an
everywhere-continuous *adapted* process; right-continuity, the other half of the
"usual conditions", is not added and not needed here. -/
noncomputable def augFiltration (hBmeas : ∀ t, Measurable (B t)) : Filtration ℝ≥0 m0 :=
  nullAugmentation (natFiltration hBmeas) μ

omit [IsProbabilityMeasure μ] in
@[simp] lemma augFiltration_apply (hBmeas : ∀ t, Measurable (B t)) (i : ℝ≥0) :
    augFiltration (μ := μ) hBmeas i = natFiltration hBmeas i ⊔ nullsAlg m0 μ := rfl

/-- The **everywhere-defined representative**: the continuous modification clamped to
`[0,T]` via `min · T` (constant past `T`), zeroed off the good set `G`. On `G` it is the
genuine continuous path; off the `μ`-null `Gᶜ` it is `0`. -/
noncomputable def itoLocalMod (G : Set Ω) (T t : ℝ≥0) (hBmeas : ∀ s, Measurable (B s))
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))) (ω : Ω) : ℝ :=
  G.indicator (fun ω ↦ itoContinuousMod T hBmeas φ (min t T) ω) ω

/-- **The `L²` Itô process frozen at `T` is a martingale**: at times `min i T ≤ min j T` it is the
martingale `itoProcessCLM` (`itoIntegralProcessGen_isMartingale`), and past `T` it is constant. -/
theorem condExp_itoProcessCLM_min (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))) {i j : ℝ≥0} (hij : i ≤ j) :
    μ[(itoProcessCLM hB T (min j T) hBmeas φ : Ω → ℝ) | natFiltration hBmeas i]
      =ᵐ[μ] (itoProcessCLM hB T (min i T) hBmeas φ : Ω → ℝ) := by
  by_cases hiT : i ≤ T
  · rw [min_eq_left hiT]
    exact itoIntegralProcessGen_isMartingale hB T hBmeas φ (le_min hij hiT)
  · have hTi : T ≤ i := (not_le.mp hiT).le
    rw [min_eq_right (hTi.trans hij), min_eq_right hTi]
    refine condExp_of_aestronglyMeasurable' ((natFiltration hBmeas).le i) ?_
      ((Lp.memLp _).integrable (by norm_num))
    obtain ⟨g, hg, hfg⟩ := itoProcessCLM_aeStronglyMeasurable hB T T hBmeas φ
    exact ⟨g, hg.mono ((natFiltration hBmeas).mono hTi), hfg⟩

/-- Off a null set `Gᶜ`, the representative `itoLocalMod` is a modification of the `L²` Itô process
frozen at `T`. -/
theorem itoLocalMod_ae_eq (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω) {G : Set Ω} (hG : μ Gᶜ = 0)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))) (i : ℝ≥0) :
    (fun ω ↦ itoLocalMod G T i hBmeas φ ω)
      =ᵐ[μ] (itoProcessCLM hB T (min i T) hBmeas φ : Ω → ℝ) := by
  refine EventuallyEq.trans ?_
    (itoContinuousMod_modification hB T hBmeas hBcont φ (min_le_right i T))
  filter_upwards [show ∀ᵐ ω ∂μ, ω ∈ G by rw [ae_iff]; exact hG] with ω hω
  simp only [itoLocalMod, Set.indicator_of_mem hω]

include hB in
/-- **The martingale identity of `itoLocalMod` on the null augmentation**, for any co-null `G`:
conditioning on `𝓕ᴮ_i ⊔ 𝓝` is conditioning on `𝓕ᴮ_i` (`condExp_sup_nulls`), where the frozen
`L²` process is a martingale (`condExp_itoProcessCLM_min`). -/
theorem condExp_itoLocalMod (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω) {G : Set Ω} (hG : μ Gᶜ = 0)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))) {i j : ℝ≥0} (hij : i ≤ j) :
    μ[(fun ω ↦ itoLocalMod G T j hBmeas φ ω) | augFiltration (μ := μ) hBmeas i]
      =ᵐ[μ] (fun ω ↦ itoLocalMod G T i hBmeas φ ω) :=
  calc μ[(fun ω ↦ itoLocalMod G T j hBmeas φ ω) | augFiltration (μ := μ) hBmeas i]
      =ᵐ[μ] μ[(itoProcessCLM hB T (min j T) hBmeas φ : Ω → ℝ)
          | natFiltration hBmeas i ⊔ nullsAlg m0 μ] :=
        condExp_congr_ae (itoLocalMod_ae_eq hB T hBmeas hBcont hG φ j)
    _ =ᵐ[μ] μ[(itoProcessCLM hB T (min j T) hBmeas φ : Ω → ℝ) | natFiltration hBmeas i] :=
        condExp_sup_nulls ((natFiltration hBmeas).le i) ((Lp.memLp _).integrable (by norm_num))
    _ =ᵐ[μ] (itoProcessCLM hB T (min i T) hBmeas φ : Ω → ℝ) :=
        condExp_itoProcessCLM_min hB T hBmeas φ hij
    _ =ᵐ[μ] (fun ω ↦ itoLocalMod G T i hBmeas φ ω) :=
        (itoLocalMod_ae_eq hB T hBmeas hBcont hG φ i).symm

/-- **The general-integrand Itô process has an everywhere-continuous local-martingale
representative.** There is a process `X : ℝ≥0 → Ω → ℝ` that (i) is a **modification** of
the `L²` Itô process on the horizon — `X t =ᵐ itoProcessCLM T t φ` for every `t ≤ T`;
(ii) has **everywhere**-continuous paths; (iii) is a genuine `IsLocalMartingale` for the
**null-augmented** Brownian filtration `augFiltration` (the martingale property holds globally
on `ℝ≥0`, the clamp `min · T` freezing it past `T`; only the modification clause (i) is
horizon-scoped); and (iv) is `StronglyMeasurable[augFiltration i]` at each `i` — the per-horizon
adaptedness, exposed explicitly so the `[0,∞)` gluing arc can consume it. This upgrades the gate
(`exists_continuous_modification_itoProcess`, an
a.e.-continuous *modification*) to Degenne's local-martingale interface, whose `∀ ω, IsCadlag`
hypothesis forces the everywhere-continuous representative: its **adaptedness** the null
augmentation supplies (the repaired good set `G ∈ 𝓝`), its **martingale property** transferring
across the augmentation via `condExp_sup_nulls`. -/
theorem exists_continuous_localMartingale_modification (T : ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))) :
    ∃ X : ℝ≥0 → Ω → ℝ,
      (∀ t, t ≤ T → X t =ᵐ[μ] itoProcessCLM hB T t hBmeas φ) ∧
      (∀ ω, Continuous fun t ↦ X t ω) ∧
      IsLocalMartingale X (augFiltration (μ := μ) hBmeas) μ ∧
      (∀ i, StronglyMeasurable[augFiltration (μ := μ) hBmeas i] (X i)) := by
  -- a co-null good set of the null σ-algebra: pointwise convergence and continuity on `[0, T]`
  obtain ⟨G, hGaug, hGnull, hGgood⟩ := exists_nullsAlg_of_ae (μ := μ)
    (p := fun ω ↦ (∀ t : ℝ≥0, t ≤ T → Tendsto
        (fun n ↦ itoSimpleProcess hBmeas ((approxSeq T hBmeas φ).choose n).val t ω) atTop
        (𝓝 (itoContinuousMod T hBmeas φ t ω)))
      ∧ ContinuousOn (fun t ↦ itoContinuousMod T hBmeas φ t ω) (Set.Icc 0 T)) <| by
    filter_upwards [itoContinuousMod_tendsto (hB.isFilteredPreBrownian hBmeas) T hBmeas hBcont φ,
      itoContinuousMod_continuousOn (hB.isFilteredPreBrownian hBmeas) T hBmeas hBcont φ] with ω h1
          h2 using ⟨h1, h2⟩
  -- adaptedness to the augmented filtration: a pointwise limit of `G.indicator` of the simple
  -- integrals, each `natFiltration`-measurable
  have hadapt : ∀ i : ℝ≥0, StronglyMeasurable[natFiltration hBmeas i ⊔ nullsAlg m0 μ]
      (fun ω ↦ itoLocalMod G T i hBmeas φ ω) := by
    intro i
    refine stronglyMeasurable_of_tendsto atTop
      (f := fun n ↦ G.indicator
        (fun ω ↦ itoSimpleProcess hBmeas ((approxSeq T hBmeas φ).choose n).val (min i T) ω))
      (fun n ↦ ?_) ?_
    · exact (((itoSimpleProcess_isMartingale (hB.isFilteredPreBrownian hBmeas) hBmeas
          ((approxSeq T hBmeas φ).choose n).val).1 (min i T)).mono
        (((natFiltration hBmeas).mono (min_le_left i T)).trans le_sup_left)).indicator
        ((le_sup_right : nullsAlg m0 μ ≤ natFiltration hBmeas i ⊔ nullsAlg m0 μ) _ hGaug)
    · refine tendsto_pi_nhds.mpr (fun ω ↦ ?_)
      by_cases hω : ω ∈ G
      · simp only [Set.indicator_of_mem hω, itoLocalMod]
        exact (hGgood ω hω).1 (min i T) (min_le_right i T)
      · simp only [Set.indicator_of_notMem hω, itoLocalMod]
        exact tendsto_const_nhds
  have hcont : ∀ ω, Continuous (fun t ↦ itoLocalMod G T t hBmeas φ ω) :=
    continuous_indicator_min fun ω hω ↦ (hGgood ω hω).2
  refine ⟨fun t ω ↦ itoLocalMod G T t hBmeas φ ω, fun t ht ↦ ?_, hcont, ?_, hadapt⟩
  · simpa only [min_eq_left ht] using itoLocalMod_ae_eq hB T hBmeas hBcont hGnull φ t
  · exact Martingale.IsLocalMartingale ⟨hadapt, fun i j hij ↦
      condExp_itoLocalMod hB T hBmeas hBcont hGnull φ hij⟩ fun ω ↦ (hcont ω).isCadlag

end ItoIntegralProcessLocalMartingaleGeneral
end MathFinLib
