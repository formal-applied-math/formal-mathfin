/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.Rates.HJMDiscountExpectation

/-!
# Deterministic volatility: the regularity hypotheses of the HJM log-bond dynamics hold

`HJMModel.integral_discount_eq` (`HJMDiscountExpectation`) proves `𝔼[D(t)] = P(0,t)` from the
fixed-time log-bond dynamics, which take three integrability hypotheses on the family of truncated
volatilities `w ↦ 𝟙_{(0,w]} σ(·,w)` (`volTrunc`, `truncVol`) and on the stochastic terms
`S(w ∧ t, w)`. This file derives them from a **deterministic volatility**
`σ(s,u)(ω) = σ(s,u)` that is square integrable on `(0,t]²`, and from one joint measurability
condition on the stochastic term, which the bundle does not give (it asks adaptedness of
`f(t,T)` for each `(t,T)` only).

* The truncated volatility of maturity `w` is the `L²(trim_H)` image, under the isometry
  `D : L²(τ_H) → L²(trim_H)` of the time coordinate, of the kernel `v ↦ 𝟙_{v ≤ w} σ(v,w)`. The
  kernel is jointly measurable in `(w,v)`, so `w ↦ [kernel w]` is Borel measurable into the
  separable space `L²(τ_H)` (`measurable_toLp_kernel`), and its norm is integrable by Tonelli
  from `∬ σ² < ∞`. Hence `w ↦ volTrunc w = D [kernel w]` is Bochner integrable.
* Joint integrability of the representatives and of the stochastic terms then follows from the
  Bochner integrability and a jointly measurable representative
  (`jointIntegrable_of_integrable_lp`); for the stochastic terms the measurability is the
  hypothesis `hS`.
* The integrated volatility `σ*(s,t) = ∫_{(s,t]} σ(s,u) du` is the deterministic function that
  the Bochner integral `∫ [kernel w] dw` represents, which puts it in `L²((0,H])`.

**What is assumed.** The joint measurability of the stochastic term
`(s,u,ω) ↦ S(s,u)(ω) = f(s,u) − f(0,u) − ∫₀ˢ α(v,u) dv` (`hS`; `measurable_stochTerm` derives it
from the joint measurability of the forward curve and of the drift), the drift integrability and
the integrated drift condition (hypotheses of `integral_discount_eq`), and that `σ` is square
integrable. The volatility itself is deterministic: random volatilities are not covered.

## Main definitions

* `detTrunc`: the kernel `v ↦ 𝟙_{v ≤ w} σ(v,w)`.

## Main results

* `HJMModel.integrable_volTrunc_of_detVol`: `w ↦ volTrunc w` is Bochner integrable.
* `HJMModel.jointIntegrable_truncVol_of_detVol`: its representatives are jointly integrable.
* `HJMModel.jointIntegrable_stochTerm`: the stochastic terms are jointly integrable, given the
  Bochner integrability and joint measurability.
* `HJMModel.exists_memLp_starVol_of_detVol`: the integrated volatility is a deterministic
  `L²((0,H])` function.
* `HJMModel.integral_discount_eq_of_detVol`: the drift condition and a deterministic square
  integrable volatility give `𝔼[D(t)] = P(0,t)`; of the integrability hypotheses only the drift
  integrability and the joint measurability of the stochastic term remain.
* `Contracts.value_fixedFlows_hjm_of_detVol`: the same for the coupon bond.

## References

* [P. Bilokon, *The Contract Is Not the Model*][Bilokon2026]
* [Heath–Jarrow–Morton, *Bond pricing and the term structure*][HeathJarrowMorton1992], §3
* [D. Brigo, F. Mercurio, *Interest Rate Models*][BrigoMercurio2006], §5.1
* [M. Veraar, *The stochastic Fubini theorem revisited*][Veraar2012], Thm 2.2

## Tags

Heath–Jarrow–Morton, deterministic volatility, stochastic Fubini theorem, discount factor,
JEL E43, MSC 91G30, MSC 60H05
-/

@[expose] public section

open MathFinLib.ItoIntegralL2 (natFiltration)
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT timeMeasureT)
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace MathFinLib
namespace HJM

open ItoIntegralL2 StochasticFubini
open FilteredIto.CommonProcessGeneral (itoProcessCLM)

/-- **The volatility of maturity `w`, switched off after `w`, as a kernel in the time variable**:
`v ↦ 𝟙_{v ≤ w} σ(v,w)`. For a deterministic volatility it is the kernel of `volTrunc w`. -/
noncomputable def detTrunc (σ : ℝ≥0 → ℝ≥0 → ℝ) (w v : ℝ≥0) : ℝ := if v ≤ w then σ v w else 0

lemma measurable_detTrunc {σ : ℝ≥0 → ℝ≥0 → ℝ} (hσm : Measurable fun p : ℝ≥0 × ℝ≥0 ↦ σ p.1 p.2) :
    Measurable fun q : ℝ≥0 × ℝ≥0 ↦ detTrunc σ q.1 q.2 := by
  have h : Measurable fun q : ℝ≥0 × ℝ≥0 ↦ σ q.2 q.1 :=
    hσm.comp (measurable_snd.prodMk measurable_fst)
  change Measurable fun q : ℝ≥0 × ℝ≥0 ↦ if q.2 ≤ q.1 then σ q.2 q.1 else 0
  exact Measurable.ite (measurableSet_le measurable_snd measurable_fst) h measurable_const

namespace HJMModel

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsPreBrownianReal B μ} {hBmeas : ∀ t, Measurable (B t)} {H : ℝ≥0}
  (M : HJMModel μ hB hBmeas H) {σ : ℝ≥0 → ℝ≥0 → ℝ}

/-- A deterministic volatility is jointly measurable. -/
lemma measurable_of_detVol (hσ : ∀ s u ω, M.vol s u ω = σ s u) :
    Measurable fun p : ℝ≥0 × ℝ≥0 ↦ σ p.1 p.2 := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  simpa only [hσ] using M.vol_meas ω₀

/-- For a deterministic volatility the truncated volatility depends on the time coordinate only. -/
lemma truncVol_eq (hσ : ∀ s u ω, M.vol s u ω = σ s u) (w : ℝ≥0) (p : ℝ≥0 × Ω) :
    M.truncVol w p = detTrunc σ w p.1 := by
  simp only [truncVol, detTrunc, Set.indicator, Set.mem_Ici, hσ]

/-- **The kernel of a truncated volatility is square integrable on the horizon.** -/
private lemma memLp_detTrunc (hσ : ∀ s u ω, M.vol s u ω = σ s u) (w : ℝ≥0) :
    MemLp (detTrunc σ w) 2 (timeMeasureT H) := by
  have hmeas : Measurable (detTrunc σ w) :=
    (measurable_detTrunc (M.measurable_of_detVol hσ)).comp (measurable_const.prodMk measurable_id)
  have h1 : MemLp (fun p : ℝ≥0 × Ω ↦ detTrunc σ w p.1) 2
      (trimMeasureT (μ := μ) H (natFiltration hBmeas)) :=
    (Lp.memLp (M.volTrunc w)).ae_eq
      ((M.volTrunc_ae w).trans (Filter.Eventually.of_forall (M.truncVol_eq hσ w)))
  rw [memLp_iff,
    ← eLpNorm_comp_measurePreserving hmeas.aestronglyMeasurable
      (WienerIntegralIto.measurePreserving_fst_trimMeasure (μ := μ) H hBmeas)]
  exact h1

/-- The kernel of `volTrunc w` as an element of `L²(τ_H)`. -/
private noncomputable def detKernelLp (hσ : ∀ s u ω, M.vol s u ω = σ s u) (w : ℝ≥0) :
    Lp ℝ 2 (timeMeasureT H) :=
  (M.memLp_detTrunc hσ w).toLp (detTrunc σ w)

/-- The isometry `L²(τ_H) → L²(trim_H)` of the time coordinate. -/
private noncomputable abbrev timeEmbed :
    Lp ℝ 2 (timeMeasureT H) →ₗᵢ[ℝ] Lp ℝ 2 (trimMeasureT (μ := μ) H (natFiltration hBmeas)) :=
  Lp.compMeasurePreservingₗᵢ ℝ Prod.fst
    (WienerIntegralIto.measurePreserving_fst_trimMeasure (μ := μ) H hBmeas)

/-- **`volTrunc w` is the time-coordinate image of its kernel.** -/
private lemma volTrunc_eq_timeEmbed (hσ : ∀ s u ω, M.vol s u ω = σ s u) (w : ℝ≥0) :
    M.volTrunc w
      = timeEmbed (μ := μ) (hBmeas := hBmeas) (H := H) (M.detKernelLp hσ w) := by
  letI : MeasurableSpace (ℝ≥0 × Ω) := (natFiltration hBmeas).predictable
  have hfst := WienerIntegralIto.measurePreserving_fst_trimMeasure (μ := μ) H hBmeas
  refine Lp.ext ?_
  have h1 := Lp.coeFn_compMeasurePreserving (M.detKernelLp hσ w) hfst
  have h2 := hfst.quasiMeasurePreserving.ae_eq_comp (M.memLp_detTrunc hσ w).coeFn_toLp
  filter_upwards [M.volTrunc_ae w, h1, h2] with p hp1 hp2 hp3
  rw [hp1, M.truncVol_eq hσ]
  exact (hp2.trans hp3).symm

/-- The squared kernel norms are integrable in the maturity when `σ²` is integrable on
`(0,T]²`. -/
private lemma integrable_integral_sq_detTrunc (hσ : ∀ s u ω, M.vol s u ω = σ s u) {T : ℝ≥0}
    (hσ2 : IntegrableOn (fun p : ℝ≥0 × ℝ≥0 ↦ σ p.1 p.2 ^ 2) (Ioc 0 T ×ˢ Ioc 0 T)
      (timeMeasure.prod timeMeasure)) :
    Integrable (fun w ↦ ∫ v, detTrunc σ w v ^ 2 ∂(timeMeasureT H))
      (timeMeasure.restrict (Ioc 0 T)) := by
  have hdt := measurable_detTrunc (M.measurable_of_detVol hσ)
  refine Integrable.integral_prod_left
    (f := fun q : ℝ≥0 × ℝ≥0 ↦ detTrunc σ q.1 q.2 ^ 2) ?_
  have hprod : (timeMeasure.restrict (Ioc 0 T)).prod (timeMeasureT H)
      = (timeMeasure.prod timeMeasure).restrict (Ioc 0 T ×ˢ Ioc 0 H) := by
    rw [timeMeasureT, Measure.prod_restrict]
  rw [hprod]
  have hg : Integrable (fun q : ℝ≥0 × ℝ≥0 ↦
      (Ioc 0 T ×ˢ Ioc 0 T).indicator (fun p : ℝ≥0 × ℝ≥0 ↦ σ p.1 p.2 ^ 2) q.swap)
      (timeMeasure.prod timeMeasure) :=
    ((integrable_indicator_iff (measurableSet_Ioc.prod measurableSet_Ioc)).2 hσ2).swap
  refine Integrable.mono' (hg.mono_measure Measure.restrict_le_self)
    (hdt.pow_const 2).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun q hq ↦ ?_
  change ‖detTrunc σ q.1 q.2 ^ 2‖ ≤
    (Ioc 0 T ×ˢ Ioc 0 T).indicator (fun p : ℝ≥0 × ℝ≥0 ↦ σ p.1 p.2 ^ 2) q.swap
  by_cases hvw : q.2 ≤ q.1
  · have hmem : q.swap ∈ Ioc 0 T ×ˢ Ioc 0 T := ⟨⟨hq.2.1, hvw.trans hq.1.2⟩, hq.1⟩
    rw [Set.indicator_of_mem hmem, Real.norm_of_nonneg (sq_nonneg _)]
    simp [detTrunc, hvw]
  · have h0 : detTrunc σ q.1 q.2 ^ 2 = 0 := by simp [detTrunc, hvw]
    rw [h0, norm_zero]
    exact Set.indicator_nonneg (fun p _ ↦ sq_nonneg (σ p.1 p.2)) _

/-- **The family of kernels is Bochner integrable in the maturity.** -/
private lemma integrable_detKernelLp (hσ : ∀ s u ω, M.vol s u ω = σ s u) {T : ℝ≥0}
    (hσ2 : IntegrableOn (fun p : ℝ≥0 × ℝ≥0 ↦ σ p.1 p.2 ^ 2) (Ioc 0 T ×ˢ Ioc 0 T)
      (timeMeasure.prod timeMeasure)) :
    Integrable (fun w ↦ M.detKernelLp hσ w) (timeMeasure.restrict (Ioc 0 T)) := by
  have : IsFiniteMeasure (timeMeasure.restrict (Ioc 0 T)) :=
    inferInstanceAs (IsFiniteMeasure (timeMeasureT T))
  have hdt := measurable_detTrunc (M.measurable_of_detVol hσ)
  have hKmeas : AEStronglyMeasurable (fun w ↦ M.detKernelLp hσ w)
      (timeMeasure.restrict (Ioc 0 T)) :=
    aestronglyMeasurable_toLp_kernel (k := detTrunc σ) hdt (M.memLp_detTrunc hσ) _
  rw [← integrable_norm_iff hKmeas]
  refine Integrable.mono'
    ((integrable_const (1 : ℝ)).add (M.integrable_integral_sq_detTrunc hσ hσ2))
    hKmeas.norm (Filter.Eventually.of_forall fun w ↦ ?_)
  have h1 := lp_two_norm_sq (M.detKernelLp hσ w)
  have h2 : ∫ v, (M.detKernelLp hσ w v) ^ 2 ∂(timeMeasureT H)
      = ∫ v, detTrunc σ w v ^ 2 ∂(timeMeasureT H) :=
    integral_congr_ae
      (((M.memLp_detTrunc hσ w).coeFn_toLp :
        ⇑(M.detKernelLp hσ w) =ᵐ[timeMeasureT H] detTrunc σ w).mono
        fun v (hv : M.detKernelLp hσ w v = detTrunc σ w v) ↦ by
          beta_reduce
          rw [hv])
  change ‖‖M.detKernelLp hσ w‖‖ ≤ 1 + ∫ v, detTrunc σ w v ^ 2 ∂(timeMeasureT H)
  rw [Real.norm_of_nonneg (norm_nonneg _), ← h2, ← h1]
  nlinarith [norm_nonneg (M.detKernelLp hσ w), sq_nonneg (‖M.detKernelLp hσ w‖ - 1)]

/-- **The truncated volatilities are Bochner integrable in the maturity** (`hφ` of the log-bond
dynamics): for a deterministic volatility with `σ²` integrable on `(0,T]²`, `T ≤ H`. -/
theorem integrable_volTrunc_of_detVol (hσ : ∀ s u ω, M.vol s u ω = σ s u) {T : ℝ≥0}
    (hσ2 : IntegrableOn (fun p : ℝ≥0 × ℝ≥0 ↦ σ p.1 p.2 ^ 2) (Ioc 0 T ×ˢ Ioc 0 T)
      (timeMeasure.prod timeMeasure)) :
    Integrable (fun w ↦ M.volTrunc w) (timeMeasure.restrict (Ioc 0 T)) := by
  have h := (timeEmbed (μ := μ) (hBmeas := hBmeas) (H := H)).toContinuousLinearMap.integrable_comp
    (M.integrable_detKernelLp hσ hσ2)
  refine h.congr (Filter.Eventually.of_forall fun w ↦ ?_)
  exact (M.volTrunc_eq_timeEmbed hσ w).symm

/-- **The representatives of the truncated volatilities are jointly integrable** (`hψ` of the
log-bond dynamics): a Bochner integrable family with a jointly measurable representative. -/
theorem jointIntegrable_truncVol_of_detVol (hσ : ∀ s u ω, M.vol s u ω = σ s u) {T : ℝ≥0}
    (hφ : Integrable (fun w ↦ M.volTrunc w) (timeMeasure.restrict (Ioc 0 T))) :
    JointIntegrable M.truncVol (timeMeasure.restrict (Ioc 0 T))
      (trimMeasureT (μ := μ) H (natFiltration hBmeas)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := (natFiltration hBmeas).predictable
  have hdt := measurable_detTrunc (M.measurable_of_detVol hσ)
  refine jointIntegrable_of_integrable_lp (fun w ↦ M.volTrunc w) hφ M.truncVol ?_
    (Filter.Eventually.of_forall M.volTrunc_ae)
  have e : Function.uncurry M.truncVol = fun q : ℝ≥0 × (ℝ≥0 × Ω) ↦ detTrunc σ q.1 q.2.1 :=
    funext fun q ↦ M.truncVol_eq hσ q.1 q.2
  rw [e]
  exact (hdt.comp (measurable_fst.prodMk
    ((WienerIntegralIto.measurable_fst_predictable (natFiltration hBmeas)).comp
      measurable_snd))).aestronglyMeasurable

/-- **The stochastic terms are jointly integrable** (`hX` of the log-bond dynamics): given the
Bochner integrability of the truncated volatilities and the joint measurability `hS` of the
stochastic term. `S(w ∧ t, w)` is the Itô integral of `volTrunc w` up to `t`
(`coeFn_itoProcessCLM_volTrunc`), so it is a Bochner integrable family in `L²(μ)`. -/
theorem jointIntegrable_stochTerm {t T : ℝ≥0} (ht : t ≤ H)
    (hφ : Integrable (fun w ↦ M.volTrunc w) (timeMeasure.restrict (Ioc 0 T)))
    (hS : Measurable fun q : ℝ≥0 × ℝ≥0 × Ω ↦ M.stochTerm q.1 q.2.1 q.2.2) :
    JointIntegrable (fun w ω ↦ M.stochTerm (min w t) w ω) (timeMeasure.restrict (Ioc 0 T)) μ := by
  refine jointIntegrable_of_integrable_lp
    (fun w ↦ itoProcessCLM (hB.isFilteredPreBrownian hBmeas) H t (M.volTrunc w))
    ((itoProcessCLM (hB.isFilteredPreBrownian hBmeas) H t).integrable_comp hφ) _ ?_
    (Filter.Eventually.of_forall fun w ↦ M.coeFn_itoProcessCLM_volTrunc ht w)
  exact (hS.comp ((measurable_fst.min measurable_const).prodMk
    (measurable_fst.prodMk measurable_snd))).aestronglyMeasurable

/-- **The integrated volatility of a deterministic volatility is a deterministic `L²` function**:
`σ*(s,T) = F(s)` for every scenario, with `F ∈ L²((0,H])`. The Bochner integral
`∫ [kernel w] dw` in `L²(τ_H)` represents `s ↦ ∫ kernel w s dw = σ*(s,T)`. -/
theorem exists_memLp_starVol_of_detVol (hσ : ∀ s u ω, M.vol s u ω = σ s u) {T : ℝ≥0}
    (hσ2 : IntegrableOn (fun p : ℝ≥0 × ℝ≥0 ↦ σ p.1 p.2 ^ 2) (Ioc 0 T ×ˢ Ioc 0 T)
      (timeMeasure.prod timeMeasure)) :
    ∃ F : ℝ → ℝ, MemLp F 2 (volume.restrict (Ioc (0 : ℝ) H)) ∧
      ∀ (s : ℝ≥0) ω, M.starVol s T ω = F s := by
  have : IsFiniteMeasure (timeMeasure.restrict (Ioc 0 T)) :=
    inferInstanceAs (IsFiniteMeasure (timeMeasureT T))
  have hdt := measurable_detTrunc (M.measurable_of_detVol hσ)
  have hKint := M.integrable_detKernelLp hσ hσ2
  have hjoint : JointIntegrable (fun w v ↦ detTrunc σ w v) (timeMeasure.restrict (Ioc 0 T))
      (timeMeasureT H) :=
    jointIntegrable_of_integrable_lp (fun w ↦ M.detKernelLp hσ w) hKint _ hdt.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w ↦ (M.memLp_detTrunc hσ w).coeFn_toLp)
  have hf := coeFn_integral_ae_eq (fun w ↦ M.detKernelLp hσ w) hKint (fun w v ↦ detTrunc σ w v)
    hjoint (Filter.Eventually.of_forall fun w ↦ (M.memLp_detTrunc hσ w).coeFn_toLp)
  have hFn : MemLp (fun v : ℝ≥0 ↦ ∫ w, detTrunc σ w v ∂(timeMeasure.restrict (Ioc 0 T)))
      2 (timeMeasureT H) :=
    (Lp.memLp (∫ w, M.detKernelLp hσ w ∂(timeMeasure.restrict (Ioc 0 T)))).ae_eq hf
  refine ⟨fun x ↦ ∫ w, detTrunc σ w x.toNNReal ∂(timeMeasure.restrict (Ioc 0 T)), ?_, ?_⟩
  · have h1 : MemLp ((fun x : ℝ ↦ ∫ w, detTrunc σ w x.toNNReal
        ∂(timeMeasure.restrict (Ioc 0 T))) ∘ ((↑) : ℝ≥0 → ℝ)) 2 (timeMeasureT H) := by
      simpa only [Function.comp_def, Real.toNNReal_coe] using hFn
    have h2 := (ItoIntegralL2.measurableEmbedding_nnrealCoe.memLp_map_measure_iff).2 h1
    rwa [(WienerIntegralIto.measurePreserving_coe_timeMeasureHorizon H).map_eq] at h2
  · intro s ω
    simp only [Real.toNNReal_coe]
    exact (M.integral_truncVol T (s, ω)).symm.trans
      (integral_congr_ae (Filter.Eventually.of_forall fun w ↦ M.truncVol_eq hσ w (s, ω)))

/-- **The joint measurability of the stochastic term** `S(s,u)(ω) = f(s,u)(ω) − f(0,u)(ω) −
∫₀ˢ α(v,u)(ω) dv` follows from that of the forward curve and of the drift in `(s,u,ω)`. -/
theorem measurable_stochTerm
    (hfwd : Measurable fun q : ℝ≥0 × ℝ≥0 × Ω ↦ M.fwd q.1 q.2.1 q.2.2)
    (hdrift : Measurable fun q : ℝ≥0 × ℝ≥0 × Ω ↦ M.drift q.1 q.2.1 q.2.2) :
    Measurable fun q : ℝ≥0 × ℝ≥0 × Ω ↦ M.stochTerm q.1 q.2.1 q.2.2 := by
  have h0 : Measurable fun q : ℝ≥0 × ℝ≥0 × Ω ↦ M.fwd 0 q.2.1 q.2.2 :=
    hfwd.comp (measurable_const.prodMk measurable_snd)
  have hS : MeasurableSet {x : (ℝ≥0 × ℝ≥0 × Ω) × ℝ≥0 | x.2 ∈ Ioc 0 x.1.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
  have hg : Measurable fun x : (ℝ≥0 × ℝ≥0 × Ω) × ℝ≥0 ↦
      {x : (ℝ≥0 × ℝ≥0 × Ω) × ℝ≥0 | x.2 ∈ Ioc 0 x.1.1}.indicator
        (fun x ↦ M.drift x.2 x.1.2.1 x.1.2.2) x :=
    (hdrift.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).indicator hS
  have hI : Measurable fun q : ℝ≥0 × ℝ≥0 × Ω ↦ ∫ v in Ioc 0 q.1, M.drift v q.2.1 q.2.2
      ∂timeMeasure := by
    have e : ∀ q : ℝ≥0 × ℝ≥0 × Ω, ∫ v in Ioc 0 q.1, M.drift v q.2.1 q.2.2 ∂timeMeasure
        = ∫ v, {x : (ℝ≥0 × ℝ≥0 × Ω) × ℝ≥0 | x.2 ∈ Ioc 0 x.1.1}.indicator
            (fun x ↦ M.drift x.2 x.1.2.1 x.1.2.2) (q, v) ∂timeMeasure := fun q ↦ by
      rw [← integral_indicator measurableSet_Ioc]
      rfl
    have hm := (hg.stronglyMeasurable.integral_prod_right' (ν := timeMeasure)).measurable
    convert hm using 1
    exact funext e
  exact (hfwd.sub h0).sub hI

/-- **`𝔼[D(t)] = P(0,t)` for a deterministic volatility** (the drift condition with no
integrability hypothesis). Let `t ≤ H`, `P(0,t) = P` deterministic, the volatility deterministic,
`σ(s,u)(ω) = σ(s,u)`, with `σ²` integrable on `(0,t]²`, the stochastic term jointly measurable,
the drift jointly integrable on `(0,t]²` in almost every scenario, and the integrated drift
condition `α*(s,t) = ½σ*(s,t)²` for `s ∈ (0,t]` almost surely. Then
`𝔼[exp(-∫₀ᵗ f(s,s) ds)] = P`. This is `integral_discount_eq` with its regularity hypotheses
derived and its integrated volatility `σ*(·,t) ∈ L²` deterministic by construction. -/
theorem integral_discount_eq_of_detVol {t : ℝ≥0} (htH : t ≤ H) {P : ℝ}
    (hP : ∀ ω, M.bond 0 t ω = P)
    (hα : ∀ᵐ ω ∂μ, IntegrableOn (fun p : ℝ≥0 × ℝ≥0 ↦ M.drift p.1 p.2 ω)
      (Ioc 0 t ×ˢ Ioc 0 t) (timeMeasure.prod timeMeasure))
    (hσ : ∀ s u ω, M.vol s u ω = σ s u)
    (hσ2 : IntegrableOn (fun p : ℝ≥0 × ℝ≥0 ↦ σ p.1 p.2 ^ 2) (Ioc 0 t ×ˢ Ioc 0 t)
      (timeMeasure.prod timeMeasure))
    (hS : Measurable fun q : ℝ≥0 × ℝ≥0 × Ω ↦ M.stochTerm q.1 q.2.1 q.2.2)
    (hcond : ∀ᵐ ω ∂μ, ∀ s ∈ Ioc 0 t, M.starDrift s t ω = M.starVol s t ω ^ 2 / 2) :
    ∫ ω, M.discount t ω ∂μ = P := by
  have hφ := M.integrable_volTrunc_of_detVol hσ hσ2
  obtain ⟨F, hF, hdet⟩ := M.exists_memLp_starVol_of_detVol hσ hσ2
  exact M.integral_discount_eq htH hP hα hφ (M.jointIntegrable_truncVol_of_detVol hσ hφ)
    (M.jointIntegrable_stochTerm htH hφ hS) hF hdet hcond

end HJMModel

end HJM

namespace Contracts

open HJM ItoIntegralL2

variable {ι : Type*} {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {hB : IsPreBrownianReal B μ}
  {hBmeas : ∀ t, Measurable (B t)} {H : ℝ≥0}

/-- **Fixed cash flows in an HJM model with deterministic square integrable volatility: no
pricing hypothesis.** `value_fixedFlows_hjm` without `hprice`, from the
drift condition at each payment date (`HJMModel.integral_discount_eq_of_detVol`): the schedule is
worth `∑ P(tᵢ) cᵢ`. -/
theorem value_fixedFlows_hjm_of_detVol (M : HJMModel μ hB hBmeas H)
    (X : ι → ℝ≥0 → Ω → ℝ) (t : ℕ → ℝ≥0) (c : ℕ → ℝ) (n : ℕ) {P : ℝ≥0 → ℝ}
    {σ : ℝ≥0 → ℝ≥0 → ℝ}
    (htH : ∀ i < n, t i ≤ H) (hP : ∀ i < n, ∀ ω, M.bond 0 (t i) ω = P (t i))
    (hα : ∀ i < n, ∀ᵐ ω ∂μ, IntegrableOn (fun p : ℝ≥0 × ℝ≥0 ↦ M.drift p.1 p.2 ω)
      (Ioc 0 (t i) ×ˢ Ioc 0 (t i)) (timeMeasure.prod timeMeasure))
    (hσ : ∀ s u ω, M.vol s u ω = σ s u)
    (hσ2 : ∀ i < n, IntegrableOn (fun p : ℝ≥0 × ℝ≥0 ↦ σ p.1 p.2 ^ 2)
      (Ioc 0 (t i) ×ˢ Ioc 0 (t i)) (timeMeasure.prod timeMeasure))
    (hS : Measurable fun q : ℝ≥0 × ℝ≥0 × Ω ↦ M.stochTerm q.1 q.2.1 q.2.2)
    (hcond : ∀ i < n, ∀ᵐ ω ∂μ, ∀ s ∈ Ioc 0 (t i),
      M.starDrift s (t i) ω = M.starVol s (t i) ω ^ 2 / 2) :
    (fixedFlows t c n : Contract ι).value μ M.discount X
      = ∑ i ∈ Finset.range n, P (t i) * c i :=
  value_fixedFlows_hjm M X t c n hP fun i hi ↦
    M.integral_discount_eq_of_detVol (htH i hi) (hP i hi) (hα i hi) hσ (hσ2 i hi) hS (hcond i hi)

end Contracts
end MathFinLib
