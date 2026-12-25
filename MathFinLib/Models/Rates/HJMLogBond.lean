/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.Rates.HJM

/-!
# The log-bond identity of the Heath–Jarrow–Morton model

For an `HJM.HJMModel`, `log P(t,T) = -∫_t^T f(t,u) du`. Substituting the forward-rate dynamics
`f(t,u) = f(0,u) + ∫₀ᵗ α(v,u) dv + S(t,u)` (`S` the stochastic term, `HJMModel.stochTerm`) and
interchanging the two time integrals, one gets the log-bond dynamics in integrated form

  `log P(t,T) = log P(0,T) + ∫₀ᵗ (r_s - α*(s,T)) ds - Ξ(t,T)`,

with `Ξ(t,T) = ∫₀ᵀ S(w ∧ t, w) dw` (`HJMModel.logBondNoise`), the parameter integral of the
stochastic terms. This file proves that identity **pathwise** (`HJMModel.log_bond_eq`): it is two
deterministic facts about one scenario.

* The two integrals `∫_t^T f(t,u) du` and `∫₀ᵗ f(s,s) ds` (the bank account) are one integral
  `∫₀ᵀ f(w ∧ t, w) dw` over the maturity `w`: on `(0,t]` the forward curve is read on its
  diagonal, `f(w,w) = r_w`, and on `(t,T]` at time `t`. The moving lower limit of `∫_t^T f(t,u) du`
  is exactly where the short rate enters the bond dynamics, `shortRate`.
* The drift part of `∫₀ᵀ f(w ∧ t, w) dw` is `∫₀ᵀ ∫₀^{w∧t} α(v,w) dv dw`, and Fubini on the strip
  `{0 < v ≤ t, v < w ≤ T}` turns it into `∫₀ᵗ α*(v,T) dv`
  (`integral_integral_Ioc_min_swap`, for a drift jointly integrable on `(0,T]²`).

**What is not proved in this module**: that `Ξ(t,T)` is the Itô integral `∫₀ᵗ σ*(v,T) dW_v` of the
integrated volatility. That is the stochastic Fubini interchange for the family of integrals
`w ↦ ∫₀^{w∧t} σ(v,w) dW_v`. `HJMLogBondDynamics` proves it almost surely at each fixed `t`, under
integrability hypotheses (`logBondNoise_ae_eq`), and
`HJMModel.IsRegular.hasItoDifferential_log_bond` (`Models/Rates/HJMBondDynamics.lean`) gives the
differential of the log bond for regular models. Here
`Ξ` is only named, and `stochTerm_ae_eq` records that `S(s,u)` is, almost surely, the Itô integral
of `σ(·,u)` up to `s`, which is the hypothesis `fwd_ito` of the model bundle.

## Main definitions

* `HJMModel.stochTerm`: the stochastic term `S(s,u) = f(s,u) - f(0,u) - ∫₀ˢ α(v,u) dv`.
* `HJMModel.logBondNoise`: the bracket `Ξ(t,T) = ∫₀ᵀ S(w ∧ t, w) dw`.

## Main results

* `integral_integral_Ioc_min_swap`: Fubini on the strip,
  `∫₀ᵀ ∫₀^{w∧t} a(v,w) dv dw = ∫₀ᵗ ∫_v^T a(v,w) dw dv`, with the integrability of both sides.
* `HJMModel.stochTerm_ae_eq`: `S(s,u)` is a.s. the Itô integral of the volatility of maturity `u`.
* `HJMModel.log_bond_eq`: `log P(t,T) = log P(0,T) + ∫₀ᵗ (r_s - α*(s,T)) ds - Ξ(t,T)`.

## References

* [Heath–Jarrow–Morton, *Bond pricing and the term structure*][HeathJarrowMorton1992], §3
* [D. Brigo, F. Mercurio, *Interest Rate Models*][BrigoMercurio2006], §5.1

## Tags

Heath–Jarrow–Morton, log bond, forward rate dynamics, Fubini, moving boundary, short rate,
JEL E43, MSC 91G30
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace MathFinLib
namespace HJM

open ItoIntegralL2
open FilteredIto.CommonProcessGeneral (itoProcessCLM)

section Fubini

/-- The strip `{0 < v ≤ t, v < w ≤ T}` of the `(v, w)` plane. -/
private def strip (t T : ℝ≥0) : Set (ℝ≥0 × ℝ≥0) :=
  {p | 0 < p.1} ∩ {p | p.1 ≤ t} ∩ {p | p.1 < p.2} ∩ {p | p.2 ≤ T}

private lemma measurableSet_strip (t T : ℝ≥0) : MeasurableSet (strip t T) := by
  have h1 : MeasurableSet {p : ℝ≥0 × ℝ≥0 | 0 < p.1} :=
    measurableSet_lt measurable_const measurable_fst
  have h2 : MeasurableSet {p : ℝ≥0 × ℝ≥0 | p.1 ≤ t} :=
    measurableSet_le measurable_fst measurable_const
  have h3 : MeasurableSet {p : ℝ≥0 × ℝ≥0 | p.1 < p.2} :=
    measurableSet_lt measurable_fst measurable_snd
  have h4 : MeasurableSet {p : ℝ≥0 × ℝ≥0 | p.2 ≤ T} :=
    measurableSet_le measurable_snd measurable_const
  exact ((h1.inter h2).inter h3).inter h4

private lemma mem_strip {t T v w : ℝ≥0} : (v, w) ∈ strip t T ↔ v ∈ Ioc 0 t ∧ w ∈ Ioc v T := by
  simp only [strip, mem_inter_iff, mem_ofPred_eq, mem_Ioc]
  tauto

/-- **Fubini on the strip.** For `a` integrable on `(0,T]²` and `t ≤ T`,
`∫_{(0,T]} ∫_{(0, w ∧ t]} a(v,w) dv dw = ∫_{(0,t]} ∫_{(v,T]} a(v,w) dw dv`; and both iterated
integrands are integrable. -/
theorem integral_integral_Ioc_min_swap {a : ℝ≥0 → ℝ≥0 → ℝ} {t T : ℝ≥0} (ht : t ≤ T)
    (ha : IntegrableOn (fun p : ℝ≥0 × ℝ≥0 ↦ a p.1 p.2) (Ioc 0 T ×ˢ Ioc 0 T)
      (timeMeasure.prod timeMeasure)) :
    (∫ w in Ioc 0 T, ∫ v in Ioc 0 (min w t), a v w ∂timeMeasure ∂timeMeasure
      = ∫ v in Ioc 0 t, ∫ w in Ioc v T, a v w ∂timeMeasure ∂timeMeasure) ∧
    IntegrableOn (fun w ↦ ∫ v in Ioc 0 (min w t), a v w ∂timeMeasure) (Ioc 0 T) timeMeasure ∧
    IntegrableOn (fun v ↦ ∫ w in Ioc v T, a v w ∂timeMeasure) (Ioc 0 t) timeMeasure := by
  have hsub : strip t T ⊆ Ioc 0 T ×ˢ Ioc 0 T := by
    rintro ⟨v, w⟩ hvw
    obtain ⟨hv, hw⟩ := mem_strip.1 hvw
    exact ⟨⟨hv.1, hv.2.trans ht⟩, ⟨hv.1.trans hw.1, hw.2⟩⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ≥0 × ℝ≥0 → ℝ, G = (strip t T).indicator fun p ↦ a p.1 p.2 :=
    ⟨_, rfl⟩
  have hGi : Integrable G (timeMeasure.prod timeMeasure) := by
    rw [hG]
    exact (integrable_indicator_iff (measurableSet_strip t T)).2 (ha.mono_set hsub)
  have hG1 {v : ℝ≥0} (w : ℝ≥0) (h1 : v ∈ Ioc 0 t) :
      G (v, w) = (Ioc v T).indicator (a v) w := by
    rw [hG]
    by_cases h2 : w ∈ Ioc v T
    · rw [indicator_of_mem (show (v, w) ∈ strip t T from mem_strip.2 ⟨h1, h2⟩),
        indicator_of_mem h2]
    · rw [indicator_of_notMem (show (v, w) ∉ strip t T from fun h ↦ h2 (mem_strip.1 h).2),
        indicator_of_notMem h2]
  have hG2 {v : ℝ≥0} (w : ℝ≥0) (h1 : v ∉ Ioc 0 t) : G (v, w) = 0 := by
    rw [hG]
    exact indicator_of_notMem (show (v, w) ∉ strip t T from fun h ↦ h1 (mem_strip.1 h).1) _
  -- the inner integral over `w`
  have hR (v : ℝ≥0) : ∫ w, G (v, w) ∂timeMeasure
      = (Ioc 0 t).indicator (fun v ↦ ∫ w in Ioc v T, a v w ∂timeMeasure) v := by
    by_cases hv : v ∈ Ioc 0 t
    · rw [indicator_of_mem hv, ← integral_indicator measurableSet_Ioc]
      exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ hG1 w hv)
    · rw [indicator_of_notMem hv]
      exact (integral_congr_ae (g := fun _ ↦ (0 : ℝ))
        (Filter.Eventually.of_forall fun w ↦ hG2 w hv)).trans (integral_zero _ _)
  -- the inner integral over `v`
  have hL (w : ℝ≥0) : ∫ v, G (v, w) ∂timeMeasure
      = (Ioc 0 T).indicator (fun w ↦ ∫ v in Ioc 0 (min w t), a v w ∂timeMeasure) w := by
    by_cases hw : w ∈ Ioc 0 T
    · rw [indicator_of_mem hw]
      have h1 : Ioc 0 (min w t) = Ioc 0 t ∩ Iic w := by
        ext v
        simp only [mem_Ioc, mem_inter_iff, mem_Iic, le_min_iff]
        tauto
      have h2 : Ioc 0 t ∩ Iio w =ᵐ[timeMeasure] Ioc 0 t ∩ Iic w :=
        (Filter.EventuallyEqSet.rfl (s := Ioc (0 : ℝ≥0) t)).inter
          (Iio_ae_eq_Iic' (timeMeasure_singleton w))
      have h3 (v : ℝ≥0) : G (v, w) = (Ioc 0 t ∩ Iio w).indicator (fun v ↦ a v w) v := by
        by_cases h4 : v ∈ Ioc 0 t
        · by_cases h5 : v < w
          · rw [indicator_of_mem (show v ∈ Ioc 0 t ∩ Iio w from ⟨h4, h5⟩), hG1 w h4,
              indicator_of_mem (show w ∈ Ioc v T from ⟨h5, hw.2⟩)]
          · rw [indicator_of_notMem (show v ∉ Ioc 0 t ∩ Iio w from fun h ↦ h5 h.2), hG1 w h4,
              indicator_of_notMem (show w ∉ Ioc v T from fun h ↦ h5 h.1)]
        · rw [hG2 w h4, indicator_of_notMem (show v ∉ Ioc 0 t ∩ Iio w from fun h ↦ h4 h.1)]
      rw [h1, ← setIntegral_congr_set h2,
        ← integral_indicator (measurableSet_Ioc.inter measurableSet_Iio)]
      exact integral_congr_ae (Filter.Eventually.of_forall h3)
    · rw [indicator_of_notMem hw]
      refine (integral_congr_ae (g := fun _ ↦ (0 : ℝ))
        (Filter.Eventually.of_forall fun v ↦ ?_)).trans (integral_zero _ _)
      by_cases hv : v ∈ Ioc 0 t
      · rw [hG1 w hv,
          indicator_of_notMem (show w ∉ Ioc v T from fun h ↦ hw ⟨hv.1.trans h.1, h.2⟩)]
      · exact hG2 w hv
  have hswap := integral_integral_swap (f := fun v w ↦ G (v, w)) hGi
  have e1 : ∫ v, ∫ w, G (v, w) ∂timeMeasure ∂timeMeasure
      = ∫ v in Ioc 0 t, ∫ w in Ioc v T, a v w ∂timeMeasure ∂timeMeasure := by
    simp_rw [hR]
    exact integral_indicator measurableSet_Ioc
  have e2 : ∫ w, ∫ v, G (v, w) ∂timeMeasure ∂timeMeasure
      = ∫ w in Ioc 0 T, ∫ v in Ioc 0 (min w t), a v w ∂timeMeasure ∂timeMeasure := by
    simp_rw [hL]
    exact integral_indicator measurableSet_Ioc
  refine ⟨e2.symm.trans (hswap.symm.trans e1), ?_, ?_⟩
  · refine (integrable_indicator_iff measurableSet_Ioc).1 ?_
    exact hGi.integral_prod_right.congr (Filter.Eventually.of_forall hL)
  · refine (integrable_indicator_iff measurableSet_Ioc).1 ?_
    exact hGi.integral_prod_left.congr (Filter.Eventually.of_forall hR)

end Fubini

namespace HJMModel

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsPreBrownianReal B μ} {hBmeas : ∀ t, Measurable (B t)} {H : ℝ≥0}
  (M : HJMModel μ hB hBmeas H)

/-- **The stochastic term of the forward rate**
`S(s,u) = f(s,u) - f(0,u) - ∫₀ˢ α(v,u) dv`. By the dynamics of the bundle it is, for `s ≤ u`,
almost surely the Itô integral `∫₀ˢ σ(v,u) dB_v` (`stochTerm_ae_eq`). -/
noncomputable def stochTerm (s u : ℝ≥0) (ω : Ω) : ℝ :=
  M.fwd s u ω - M.fwd 0 u ω - ∫ v in Ioc 0 s, M.drift v u ω ∂timeMeasure

/-- **The stochastic bracket of the log bond** `Ξ(t,T) = ∫₀ᵀ S(w ∧ t, w) dw`: the parameter
integral of the stochastic terms `S(w ∧ t, w) = ∫₀^{w∧t} σ(v,w) dB_v` over the maturity `w`. The
stochastic Fubini interchange identifies it with the Itô integral `∫₀ᵗ σ*(v,T) dB_v`, almost surely
at each fixed `t` (`logBondNoise_ae_eq`, in `HJMLogBondDynamics`). -/
noncomputable def logBondNoise (t T : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ w in Ioc 0 T, M.stochTerm (min w t) w ω ∂timeMeasure

/-- The stochastic term is almost surely the Itô integral of the volatility: for `s ≤ u` and
`s ≤ H`, `S(s,u) = (∫₀ˢ σ(·,u) dB)` in `L²(μ)`, the dynamics `fwd_ito` of the bundle. -/
theorem stochTerm_ae_eq {s u : ℝ≥0} (hsu : s ≤ u) (hsH : s ≤ H) :
    M.stochTerm s u =ᵐ[μ] ⇑(itoProcessCLM (hB.isFilteredPreBrownian hBmeas) H s (M.volLp u)) := by
  filter_upwards [M.fwd_ito u s hsu hsH] with ω h
  rw [stochTerm, h]
  ring

/-- **The log-bond identity, pathwise.** For a scenario `ω` in which the drift is jointly
integrable on `(0,T]²`, and `t ≤ T ≤ H`,

`log P(t,T) = log P(0,T) + ∫₀ᵗ (r_s - α*(s,T)) ds - Ξ(t,T)`,

with `r_s = f(s,s)` the short rate, `α*(s,T) = ∫_s^T α(s,u) du` and `Ξ` the stochastic bracket
(`logBondNoise`). The short rate enters through the moving lower limit of `∫_t^T f(t,u) du`; the
drift term is Fubini on the strip (`integral_integral_Ioc_min_swap`). No stochastic integral is
involved: `Ξ` is the parameter integral of `f(w ∧ t, w)` minus its deterministic parts. -/
theorem log_bond_eq {t T : ℝ≥0} (ht : t ≤ T) (hT : T ≤ H) {ω : Ω}
    (hα : IntegrableOn (fun p : ℝ≥0 × ℝ≥0 ↦ M.drift p.1 p.2 ω) (Ioc 0 T ×ˢ Ioc 0 T)
      (timeMeasure.prod timeMeasure)) :
    Real.log (M.bond t T ω) = Real.log (M.bond 0 T ω)
      + ∫ s in Ioc 0 t, (M.shortRate s ω - M.starDrift s T ω) ∂timeMeasure
      - M.logBondNoise t T ω := by
  obtain ⟨hswap, hDint, hAint⟩ :=
    integral_integral_Ioc_min_swap (a := fun v w ↦ M.drift v w ω) ht hα
  have hr : IntegrableOn (fun s ↦ M.shortRate s ω) (Ioc 0 t) timeMeasure :=
    (M.shortRate_integrable ω).mono_set (Ioc_subset_Ioc_right (ht.trans hT))
  have hf0 : IntegrableOn (fun w ↦ M.fwd 0 w ω) (Ioc 0 T) timeMeasure :=
    (M.fwd_integrable 0 ω).mono_set (Ioc_subset_Ioc_right hT)
  have hft : IntegrableOn (fun u ↦ M.fwd t u ω) (Ioc t T) timeMeasure :=
    (M.fwd_integrable t ω).mono_set (Ioc_subset_Ioc_right hT)
  have hg1 : EqOn (fun w ↦ M.fwd (min w t) w ω) (fun w ↦ M.shortRate w ω) (Ioc 0 t) :=
    fun w hw ↦ congrArg (fun s ↦ M.fwd s w ω) (min_eq_left hw.2)
  have hg2 : EqOn (fun w ↦ M.fwd (min w t) w ω) (fun u ↦ M.fwd t u ω) (Ioc t T) :=
    fun w hw ↦ congrArg (fun s ↦ M.fwd s w ω) (min_eq_right hw.1.le)
  have hgr : IntegrableOn (fun w ↦ M.fwd (min w t) w ω) (Ioc 0 t) timeMeasure :=
    hr.congr_fun hg1.symm measurableSet_Ioc
  have hgt : IntegrableOn (fun w ↦ M.fwd (min w t) w ω) (Ioc t T) timeMeasure :=
    hft.congr_fun hg2.symm measurableSet_Ioc
  have hgi : IntegrableOn (fun w ↦ M.fwd (min w t) w ω) (Ioc 0 T) timeMeasure := by
    rw [← Ioc_union_Ioc_eq_Ioc (show (0 : ℝ≥0) ≤ t from zero_le) ht]
    exact hgr.union hgt
  have hgint : ∫ w in Ioc 0 T, M.fwd (min w t) w ω ∂timeMeasure
      = ∫ s in Ioc 0 t, M.shortRate s ω ∂timeMeasure
        + ∫ u in Ioc t T, M.fwd t u ω ∂timeMeasure := by
    rw [← Ioc_union_Ioc_eq_Ioc (show (0 : ℝ≥0) ≤ t from zero_le) ht,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hgr hgt,
      setIntegral_congr_fun measurableSet_Ioc hg1, setIntegral_congr_fun measurableSet_Ioc hg2]
  have hgf : IntegrableOn (fun w ↦ M.fwd (min w t) w ω - M.fwd 0 w ω) (Ioc 0 T) timeMeasure :=
    hgi.sub hf0
  have hnoise : M.logBondNoise t T ω
      = (∫ w in Ioc 0 T, M.fwd (min w t) w ω ∂timeMeasure)
        - (∫ w in Ioc 0 T, M.fwd 0 w ω ∂timeMeasure)
        - ∫ w in Ioc 0 T, ∫ v in Ioc 0 (min w t), M.drift v w ω ∂timeMeasure ∂timeMeasure := by
    rw [logBondNoise]
    simp only [stochTerm]
    rw [integral_sub hgf hDint, integral_sub hgi hf0]
  have hA : ∫ v in Ioc 0 t, M.starDrift v T ω ∂timeMeasure
      = ∫ v in Ioc 0 t, ∫ w in Ioc v T, M.drift v w ω ∂timeMeasure ∂timeMeasure := rfl
  have hrA := integral_sub hr hAint
  have hb (s : ℝ≥0) : Real.log (M.bond s T ω)
      = -∫ u in Ioc s T, M.fwd s u ω ∂timeMeasure := by
    rw [bond, Real.log_exp]
  rw [hb t, hb 0]
  have hrA' : ∫ s in Ioc 0 t, (M.shortRate s ω - M.starDrift s T ω) ∂timeMeasure
      = ∫ s in Ioc 0 t, M.shortRate s ω ∂timeMeasure
        - ∫ v in Ioc 0 t, M.starDrift v T ω ∂timeMeasure := hrA
  rw [hrA']
  linarith

end HJMModel

end HJM
end MathFinLib
