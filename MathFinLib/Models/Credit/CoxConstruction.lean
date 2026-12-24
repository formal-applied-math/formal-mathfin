/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Models.Credit.Cox
public import MathFinLib.Models.Rates.ShortRate
public import MathFinLib.Probability.Analysis.CondExpAgree
public import MathFinLib.Probability.Analysis.IndepFreezing
public import MathFinLib.Probability.Martingales.DoleansMeasure
public import MathFinLib.Probability.Martingales.DriftPath
public import Mathlib.Probability.Process.HittingTime

/-!
# The default time with a random intensity

`Λ` is the cumulative hazard of a name, adapted to the market information `𝓕`, and `ξ` is a unit
exponential variable independent of it, the clock. The name defaults at the first time `Λ` reaches
`ξ` (`defaultTime`). For an intensity `h`, `Λ_t = ∫₀ᵗ h_s ds`.

* Given the market, survival is the exponential of the hazard:
  `P(τ > t | 𝓕_t) = e^{−Λ_t}` (`IsHazardProcess.condExp_lt_defaultTime`).
* Given the market and what the default history has shown up to `s ≤ t`,
  `P(τ > t | 𝓕_t ∨ ℋ_s) = 1{τ > s} e^{−(Λ_t − Λ_s)}`
  (`IsHazardProcess.condExp_lt_sup_defaultHistory`).
* A claim `X` paid at `T` if `τ > T` is worth `X` discounted at the short rate plus the intensity,
  `𝔼[e^{−∫₀ᵀ r} X 1{τ > T}] = 𝔼[e^{−∫₀ᵀ (r + h)} X]` (`IsIntensity.value_defaultable`).

The deterministic case is `coxDefaultTime` of `Models/Credit/Cox.lean`
(`defaultTime_eq_coxDefaultTime`).

## What the hypotheses say

* **The hazard is finite at every date.** For an intensity this is the integrability of `h` on
  `(0, t]` for every `t`, and it is needed. If `∫₀¹ h = 1` and `∫₀ᵗ h = ∞` for every `t > 1`, then
  the first time an extended-valued `Λ` reaches a clock `ξ > 1` is `τ = 1`, although `Λ_1 < ξ`: the
  event `{τ > 1}` is empty, and its probability is not `e^{−1}`.
* **The hazard may stay bounded**, and then the name may never default: `τ` takes values in
  `WithTop ℝ≥0`, and `P(τ = ⊤)` can be positive. The construction for a deterministic intensity
  assumes a divergent hazard instead.
* **The hazard may jump or be flat.** `IsHazardProcess` asks for a right-continuous nondecreasing
  path, no more. If `Λ` jumps at a fixed date, default at that date has positive probability.
* **An intensity is progressive**, not only adapted. This is what makes `∫₀ᵗ h` known at `t`. An
  adapted intensity with continuous paths is progressive (`IsIntensity.of_continuous`).
* **The clock is independent of the information at the date of the statement**, `𝓕_t` or `𝓕_T`, not
  of the information at all dates.

## The default history

`defaultHistory τ` is the filtration of the indicators `1{τ ≤ t}`. On `{τ > s}` it says nothing up
to `s`, every indicator being `0`; the conditional formulas then follow from the conditional
expectation given a σ-algebra that is trivial on an event (`condExp_indicator_sup_of_comap_eq_bot`,
`Probability/Analysis/CondExpAgree.lean`).

`defaultTime Λ ξ` is measurable when every path of `Λ` is right-continuous and nondecreasing
(`measurable_defaultTime`), and almost everywhere measurable when almost every path is
(`IsHazardProcess.aemeasurable_defaultTime`). The filtration needs a measurable time, so the
conditional formulas are stated for any measurable `τ` that is almost surely `defaultTime Λ ξ`.

## Main definitions

* `defaultTime`: the first time the cumulative hazard reaches the clock.
* `IsHazardProcess`, `IsIntensity`: cumulative hazards and intensities.
* `defaultProcess`, `defaultHistory`: the default indicator and the filtration it generates.
* `defaultable`, `withDefault`: a terminal claim made subject to default, and the model of the
  assets with the default indicator.
* `marketHistory`: the market information on the product of the market with the clock.

## Main results

* `lt_defaultTime_iff`: `τ > t` exactly when `Λ_t < ξ`.
* `IsHazardProcess.condExp_lt_defaultTime`: `P(τ > t | 𝓕_t) = e^{−Λ_t}`.
* `isCadlagIncreasing_defaultProcess`: the default indicator is an increasing process from `0`.
* `IsHazardProcess.condExp_survival_sup_defaultHistory`: the value of a claim paid on survival,
  given the market and the default history; with the hazard inside the conditional expectation it is
  `IsHazardProcess.condExp_survival_sup_defaultHistory_eq_condExp_sub`.
* `IsHazardProcess.condExp_lt_sup_defaultHistory`:
  `P(τ > t | 𝓕_t ∨ ℋ_s) = 1{τ > s} e^{−(Λ_t − Λ_s)}`.
* `IsHazardProcess.value_defaultable`, `IsIntensity.value_defaultable`: the pricing lemma.
* `condExp_lt_defaultTime_prod`, `measure_lt_defaultTime_prod`: every hazard process has a default
  time, on the product with an exponential clock, and `P(τ > t) = 𝔼[e^{−Λ_t}]` there.

## References

* [D. Lando, *On Cox processes and credit risky bonds*][Lando1994], (2.2)–(2.4), Lemma 3.1
  and (3.2)
* [D. Lando, *Credit Risk Modeling: Theory and Applications*][Lando2004]

## Tags

credit risk, Cox process, doubly stochastic default time, stochastic intensity, hazard process,
reduced-form model, conditional survival probability, defaultable claim, MSC 91G40, MSC 60G55,
MSC 60G44, JEL G12, JEL G33
-/

@[expose] public section

namespace MathFinLib.Cox

open MeasureTheory ProbabilityTheory Real Set Filter Topology MathFinLib Contracts
open MathFinLib.AdaptedDrift MathFinLib.ItoIntegralL2
open scoped NNReal ENNReal

/-! ### An exponential clock against a known level -/

section Clock

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {L ξ : Ω → ℝ}

omit [IsFiniteMeasure μ] in
/-- The event that the clock is beyond a known level is almost everywhere measurable. -/
theorem nullMeasurableSet_lt_clock (hm : m ≤ mΩ) (hL : Measurable[m] L)
    (hξ : HasLaw ξ (expMeasure 1) μ) : NullMeasurableSet {ω | L ω < ξ ω} μ :=
  nullMeasurableSet_lt (hL.mono hm le_rfl).aemeasurable hξ.aemeasurable

/-- **The information on the event that the clock is beyond a known level.** For `L ≥ 0` known in
`m` and a unit exponential `ξ` independent of `m`, `μ(A ∩ {L < ξ}) = ∫_A e^{−L} dμ` for `A ∈ m`: on
the events of `m`, restricting `μ` to `{L < ξ}` is giving it the density `e^{−L}`. -/
theorem restrict_lt_clock_apply (hm : m ≤ mΩ) (hL : Measurable[m] L) (hL0 : ∀ᵐ ω ∂μ, 0 ≤ L ω)
    (hξ : HasLaw ξ (expMeasure 1) μ) (hi : Indep (MeasurableSpace.comap ξ inferInstance) m μ)
    {A : Set Ω} (hA : MeasurableSet[m] A) :
    μ.restrict {ω | L ω < ξ ω} A
      = μ.withDensity (fun ω ↦ ENNReal.ofReal (rexp (-L ω))) A := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hL' : Measurable L := hL.mono hm le_rfl
  have hs : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} := measurableSet_lt measurable_fst measurable_snd
  have h := DFunLike.congr_fun (map_restrict_prodMk_of_indep hm hL hξ.aemeasurable hi hA)
    {p : ℝ × ℝ | p.1 < p.2}
  rw [Measure.map_apply_of_aemeasurable (hL'.aemeasurable.prodMk hξ.aemeasurable).restrict hs,
    Measure.restrict_apply' (hm A hA), Measure.prod_apply hs, hξ.map_eq,
    lintegral_map (measurable_measure_prodMk_left hs) hL'] at h
  rw [Measure.restrict_apply (hm A hA), inter_comm, withDensity_apply _ (hm A hA)]
  refine h.trans (setLIntegral_congr_fun_ae (hm A hA) (hL0.mono fun ω hω _ ↦ ?_))
  exact expClock_Ioi hω

variable (hm : m ≤ mΩ) (hL : Measurable[m] L) (hL0 : ∀ᵐ ω ∂μ, 0 ≤ L ω)
  (hξ : HasLaw ξ (expMeasure 1) μ) (hi : Indep (MeasurableSpace.comap ξ inferInstance) m μ)
  {Y : Ω → ℝ} (hY : Measurable[m] Y)

include hm hL hL0 hξ hi hY

/-- **Integrating out the clock**: for `L ≥ 0` and `Y` known in `m`,
`𝔼[Y 1{L < ξ}] = 𝔼[e^{−L} Y]`. Without integrability both sides are `0`
(`integrable_indicator_lt_clock_iff`). -/
theorem integral_indicator_lt_clock :
    ∫ ω, {ω | L ω < ξ ω}.indicator Y ω ∂μ = ∫ ω, rexp (-L ω) * Y ω ∂μ := by
  rw [integral_indicator₀ (nullMeasurableSet_lt_clock hm hL hξ),
    integral_eq_of_agree hm (fun A hA ↦ restrict_lt_clock_apply hm hL hL0 hξ hi hA) hY,
    integral_withDensity_eq_integral_toReal_smul (f := fun ω ↦ ENNReal.ofReal (rexp (-L ω)))
      (hL.mono hm le_rfl).neg.exp.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul]

/-- For `L ≥ 0` and `Y` known in `m`, `Y 1{L < ξ}` is integrable exactly when `e^{−L} Y` is. -/
theorem integrable_indicator_lt_clock_iff :
    Integrable ({ω | L ω < ξ ω}.indicator Y) μ ↔ Integrable (fun ω ↦ rexp (-L ω) * Y ω) μ := by
  have ht : (μ.restrict {ω | L ω < ξ ω}).trim hm
      = (μ.withDensity fun ω ↦ ENNReal.ofReal (rexp (-L ω))).trim hm := by
    refine @Measure.ext _ m _ _ fun A hA ↦ ?_
    rw [trim_measurableSet_eq hm hA, trim_measurableSet_eq hm hA,
      restrict_lt_clock_apply hm hL hL0 hξ hi hA]
  have hiff (ν : Measure Ω) : Integrable Y ν ↔ Integrable Y (ν.trim hm) :=
    ⟨fun h ↦ h.trim hm hY.stronglyMeasurable, integrable_of_integrable_trim hm⟩
  rw [integrable_indicator_iff₀ (nullMeasurableSet_lt_clock hm hL hξ), IntegrableOn, hiff, ht,
    ← hiff, integrable_withDensity_iff_integrable_smul'
      (f := fun ω ↦ ENNReal.ofReal (rexp (-L ω)))
      (hL.mono hm le_rfl).neg.exp.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul]

/-- **The conditional form**: for `L ≥ 0` and `Y` known in `m` with `e^{−L} Y` integrable,
`𝔼[Y 1{L < ξ} | m] = e^{−L} Y` almost surely. -/
theorem condExp_indicator_lt_clock (hYi : Integrable (fun ω ↦ rexp (-L ω) * Y ω) μ) :
    μ[{ω | L ω < ξ ω}.indicator Y | m] =ᵐ[μ] fun ω ↦ rexp (-L ω) * Y ω := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm
    ((integrable_indicator_lt_clock_iff hm hL hL0 hξ hi hY).2 hYi)
    (fun _ _ _ ↦ hYi.integrableOn) (fun A hA _ ↦ ?_)
    (hL.neg.exp.mul hY).stronglyMeasurable.aestronglyMeasurable).symm
  rw [← integral_indicator (hm A hA), ← integral_indicator (hm A hA), indicator_indicator,
    inter_comm, ← indicator_indicator,
    integral_indicator_lt_clock hm hL hL0 hξ hi (hY.indicator hA)]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ indicator_mul_right A (fun ω ↦ rexp (-L ω)) Y)

end Clock

/-! ### The default time -/

section DefaultTime

variable {Ω : Type*} {Λ : ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ} {ω : Ω}

/-- The **Cox default time**: the infimum of the times at which the cumulative hazard `Λ` is at
least the level `ξ`, and `⊤`, no default, if there is no such time. On a right-continuous path the
infimum is attained, and it is the first time `Λ` reaches `ξ`. -/
noncomputable def defaultTime (Λ : ℝ≥0 → Ω → ℝ) (ξ : Ω → ℝ) : Ω → WithTop ℝ≥0 :=
  hittingAfter (fun t ω ↦ Λ t ω - ξ ω) (Ici 0) 0

/-- **Survival is the clock beating the hazard.** On a nondecreasing right-continuous path the name
has not defaulted by `t` exactly when `Λ_t < ξ`. -/
theorem lt_defaultTime_iff (hmono : Monotone fun t ↦ Λ t ω)
    (hcont : ∀ t, ContinuousWithinAt (fun s ↦ Λ s ω) (Ici t) t) (t : ℝ≥0) :
    (t : WithTop ℝ≥0) < defaultTime Λ ξ ω ↔ Λ t ω < ξ ω := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa using notMem_of_lt_hittingAfter h zero_le
  · obtain ⟨u, htu, hu⟩ : ∃ u, t < u ∧ Λ u ω < ξ ω := by
      have h1 : ∀ᶠ s in 𝓝[>] t, Λ s ω < ξ ω :=
        ((hcont t).mono Ioi_subset_Ici_self).eventually (gt_mem_nhds h)
      exact (h1.and self_mem_nhdsWithin).exists.imp fun _ h ↦ h.symm
    refine (WithTop.coe_lt_coe.2 htu).trans_le (not_lt.1 fun hlt ↦ ?_)
    obtain ⟨j, hj, hjs⟩ := hittingAfter_lt_iff.1 hlt
    exact absurd ((hmono hj.2.le).trans_lt hu) (by simpa using hjs)

/-- With measurable hazards on nondecreasing right-continuous paths and a measurable level, the
default time is measurable. -/
theorem measurable_defaultTime {mΩ : MeasurableSpace Ω} (hΛ : ∀ t, Measurable (Λ t))
    (hξ : Measurable ξ) (hmono : ∀ ω, Monotone fun t ↦ Λ t ω)
    (hcont : ∀ ω t, ContinuousWithinAt (fun s ↦ Λ s ω) (Ici t) t) :
    Measurable (defaultTime Λ ξ) := by
  refine measurable_of_Ioi fun a ↦ ?_
  induction a with
  | top => simp
  | coe t =>
    have : defaultTime Λ ξ ⁻¹' Ioi (t : WithTop ℝ≥0) = {ω | Λ t ω < ξ ω} :=
      ext fun ω ↦ lt_defaultTime_iff (hmono ω) (hcont ω) t
    rw [this]
    exact measurableSet_lt (hΛ t) hξ

/-- For a deterministic, continuous and positive intensity with divergent cumulative hazard, the
default time is the clock inverted through the cumulative hazard, `coxDefaultTime`. -/
theorem defaultTime_eq_coxDefaultTime {h : ℝ → ℝ} (hh : Continuous h) (hpos : ∀ s, 0 < h s)
    (hdiv : Tendsto (cumHazard h) atTop atTop) (hξ : 0 ≤ ξ ω) :
    defaultTime (fun t _ ↦ cumHazard h t) ξ ω
      = ((coxDefaultTime h ξ ω).toNNReal : WithTop ℝ≥0) := by
  have hinj := cumHazard_strictMono hh hpos
  obtain ⟨s, hs, hsξ⟩ := cumHazard_surjOn_Ici hh hpos hdiv _ hξ
  have hinv : coxDefaultTime h ξ ω = s := by
    rw [coxDefaultTime, ← hsξ]
    exact Function.leftInverse_invFun hinj.injective s
  have hc := cumHazard_continuous hh
  have hτ (t : ℝ≥0) := lt_defaultTime_iff (Λ := fun t _ ↦ cumHazard h t) (ξ := ξ) (ω := ω)
    (fun a b hab ↦ hinj.monotone (NNReal.coe_le_coe.2 hab))
    (fun t ↦ (hc.comp NNReal.continuous_coe).continuousWithinAt) t
  rw [hinv]
  refine eq_of_forall_lt_iff fun a ↦ ?_
  induction a with
  | top => exact iff_of_false not_top_lt not_top_lt
  | coe t =>
    rw [hτ, ← hsξ, hinj.lt_iff_lt, WithTop.coe_lt_coe, Real.lt_toNNReal_iff_coe_lt]

end DefaultTime

/-! ### Hazard processes and intensities -/

section Hazard

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {Λ h : ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ}

/-- `Λ` is a **hazard process**: adapted, and almost surely nonnegative, nondecreasing and
right-continuous. It may jump, stay bounded, or start above zero. -/
structure IsHazardProcess (μ : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (Λ : ℝ≥0 → Ω → ℝ) : Prop where
  /-- The hazard up to `t` is known at `t`. -/
  adapted : StronglyAdapted 𝓕 Λ
  /-- The hazard is nonnegative. -/
  nonneg : ∀ᵐ ω ∂μ, ∀ t, 0 ≤ Λ t ω
  /-- The hazard is nondecreasing. -/
  mono : ∀ᵐ ω ∂μ, Monotone fun t ↦ Λ t ω
  /-- The hazard is right-continuous. -/
  rightCont : ∀ᵐ ω ∂μ, ∀ t, ContinuousWithinAt (fun s ↦ Λ s ω) (Ici t) t

/-- `h` is a default **intensity**: progressive, and almost surely nonnegative with a finite
integral up to every date. -/
structure IsIntensity (μ : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (h : ℝ≥0 → Ω → ℝ) : Prop where
  /-- The intensity is progressive, so that its integral up to `t` is known at `t`. -/
  progressive : IsStronglyProgressive 𝓕 h
  /-- The intensity is nonnegative. -/
  nonneg : ∀ᵐ ω ∂μ, ∀ t, 0 ≤ h t ω
  /-- The cumulative hazard is finite at every date. -/
  integrableOn : ∀ᵐ ω ∂μ, ∀ t, IntegrableOn (fun s ↦ h s ω) (Ioc 0 t) timeMeasure

/-- An adapted process that is almost surely nonnegative, with every path continuous, is an
intensity. -/
theorem IsIntensity.of_continuous (hh : StronglyAdapted 𝓕 h)
    (hc : ∀ ω, Continuous fun t ↦ h t ω) (h0 : ∀ᵐ ω ∂μ, ∀ t, 0 ≤ h t ω) :
    IsIntensity μ 𝓕 h where
  progressive := hh.isStronglyProgressive_of_continuous hc
  nonneg := h0
  integrableOn := ae_of_all _ fun ω _ ↦
    ((hc ω).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

/-- The integral of an intensity is a hazard process, with continuous paths. -/
theorem IsIntensity.isHazardProcess (hh : IsIntensity μ 𝓕 h) :
    IsHazardProcess μ 𝓕 (driftPath h) where
  adapted := stronglyAdapted_driftPath_of_isStronglyProgressive hh.progressive
  nonneg := hh.nonneg.mono fun _ h0 ↦ driftPath_nonneg h0
  mono := by
    filter_upwards [hh.nonneg, hh.integrableOn] with ω h0 hi s t hst
    exact driftPath_le_driftPath (hi t) h0 hst
  rightCont := hh.integrableOn.mono fun _ hi t ↦
    (continuous_driftPath_of_integrableOn hi).continuousWithinAt

namespace IsHazardProcess

/-- Almost surely, at every date survival is the clock beating the hazard. -/
theorem ae_lt_defaultTime_iff (hΛ : IsHazardProcess μ 𝓕 Λ) (ξ : Ω → ℝ) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < defaultTime Λ ξ ω ↔ Λ t ω < ξ ω := by
  filter_upwards [hΛ.mono, hΛ.rightCont] with ω h1 h2
  exact lt_defaultTime_iff h1 h2

/-- At a fixed date, survival is almost surely the event that the clock is beyond the hazard. -/
theorem survival_ae_eq (hΛ : IsHazardProcess μ 𝓕 Λ) (ξ : Ω → ℝ) (t : ℝ≥0) :
    {ω | (t : WithTop ℝ≥0) < defaultTime Λ ξ ω} =ᵐ[μ] {ω | Λ t ω < ξ ω} :=
  (hΛ.ae_lt_defaultTime_iff ξ).mono fun _ h ↦ h t

/-- The default time of a hazard process is almost everywhere measurable. -/
theorem aemeasurable_defaultTime (hΛ : IsHazardProcess μ 𝓕 Λ) (hξ : AEMeasurable ξ μ) :
    AEMeasurable (defaultTime Λ ξ) μ := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null
    (ae_iff.1 (hΛ.mono.and hΛ.rightCont))
  have hgood {ω : Ω} (hω : ω ∉ N) := not_not.1 fun h ↦ hω (hN h)
  have hpath (ω : Ω) : (fun t ↦ Nᶜ.indicator (Λ t) ω) = (fun t ↦ Λ t ω) ∧ ω ∉ N ∨
      (fun t ↦ Nᶜ.indicator (Λ t) ω) = fun _ ↦ 0 := by
    by_cases hω : ω ∈ N
    · exact .inr (funext fun t ↦ indicator_of_notMem (not_not.2 hω) _)
    · exact .inl ⟨funext fun t ↦ indicator_of_mem hω _, hω⟩
  refine ⟨defaultTime (fun t ↦ Nᶜ.indicator (Λ t)) (hξ.mk ξ), measurable_defaultTime
    (fun t ↦ ((hΛ.adapted t).mono (𝓕.le t)).measurable.indicator hNm.compl) hξ.measurable_mk
    (fun ω ↦ ?_) (fun ω ↦ ?_), ?_⟩
  · rcases hpath ω with ⟨h, hω⟩ | h
    · exact h ▸ (hgood hω).1
    · exact h ▸ monotone_const
  · rcases hpath ω with ⟨h, hω⟩ | h
    · exact h ▸ (hgood hω).2
    · exact h ▸ fun _ ↦ continuousWithinAt_const
  · filter_upwards [hξ.ae_eq_mk, measure_eq_zero_iff_ae_notMem.1 hN0] with ω h1 h2
    change defaultTime (fun t (_ : Unit) ↦ Λ t ω) (fun _ ↦ ξ ω) ()
      = defaultTime (fun t (_ : Unit) ↦ Nᶜ.indicator (Λ t) ω) (fun _ ↦ hξ.mk ξ ω) ()
    simp only [h1, indicator_of_mem (show ω ∈ Nᶜ from h2)]

variable [IsFiniteMeasure μ] (hΛ : IsHazardProcess μ 𝓕 Λ) (hξ : HasLaw ξ (expMeasure 1) μ)

include hΛ hξ

/-- **Survival probability**: `P(τ > t) = 𝔼[e^{−Λ_t}]`. -/
theorem measure_lt_defaultTime {t : ℝ≥0}
    (hi : Indep (MeasurableSpace.comap ξ inferInstance) (𝓕 t) μ) :
    μ {ω | (t : WithTop ℝ≥0) < defaultTime Λ ξ ω}
      = ∫⁻ ω, ENNReal.ofReal (rexp (-Λ t ω)) ∂μ := by
  have h := restrict_lt_clock_apply (𝓕.le t) (hΛ.adapted t).measurable
    (hΛ.nonneg.mono fun _ h ↦ h t) hξ hi (@MeasurableSet.univ _ (𝓕 t))
  rwa [Measure.restrict_apply_univ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← measure_congr (hΛ.survival_ae_eq ξ t)] at h

/-- **A claim paid on survival, integrated**: for `Y` known at `T`,
`𝔼[Y · 1{τ > T}] = 𝔼[e^{−Λ_T} · Y]`. -/
theorem integral_survival {T : ℝ≥0}
    (hi : Indep (MeasurableSpace.comap ξ inferInstance) (𝓕 T) μ) {Y : Ω → ℝ}
    (hY : Measurable[𝓕 T] Y) :
    ∫ ω, {ω | (T : WithTop ℝ≥0) < defaultTime Λ ξ ω}.indicator Y ω ∂μ
      = ∫ ω, rexp (-Λ T ω) * Y ω ∂μ := by
  rw [integral_congr_ae (indicator_ae_eq_of_ae_eq_set (hΛ.survival_ae_eq ξ T)),
    integral_indicator_lt_clock (𝓕.le T) (hΛ.adapted T).measurable
      (hΛ.nonneg.mono fun _ h ↦ h T) hξ hi hY]

/-- A claim `Y` known at `T` and paid on survival is integrable exactly when `e^{−Λ_T} · Y` is. -/
theorem integrable_survival_iff {T : ℝ≥0}
    (hi : Indep (MeasurableSpace.comap ξ inferInstance) (𝓕 T) μ) {Y : Ω → ℝ}
    (hY : Measurable[𝓕 T] Y) :
    Integrable ({ω | (T : WithTop ℝ≥0) < defaultTime Λ ξ ω}.indicator Y) μ
      ↔ Integrable (fun ω ↦ rexp (-Λ T ω) * Y ω) μ := by
  rw [integrable_congr (indicator_ae_eq_of_ae_eq_set (hΛ.survival_ae_eq ξ T)),
    integrable_indicator_lt_clock_iff (𝓕.le T) (hΛ.adapted T).measurable
      (hΛ.nonneg.mono fun _ h ↦ h T) hξ hi hY]

/-- For `Y` known at `T` with `e^{−Λ_T} · Y` integrable,
`𝔼[Y · 1{τ > T} | 𝓕_T] = e^{−Λ_T} · Y`. -/
theorem condExp_survival {T : ℝ≥0}
    (hi : Indep (MeasurableSpace.comap ξ inferInstance) (𝓕 T) μ) {Y : Ω → ℝ}
    (hY : Measurable[𝓕 T] Y) (hYi : Integrable (fun ω ↦ rexp (-Λ T ω) * Y ω) μ) :
    μ[{ω | (T : WithTop ℝ≥0) < defaultTime Λ ξ ω}.indicator Y | 𝓕 T]
      =ᵐ[μ] fun ω ↦ rexp (-Λ T ω) * Y ω :=
  (condExp_congr_ae (indicator_ae_eq_of_ae_eq_set (hΛ.survival_ae_eq ξ T))).trans
    (condExp_indicator_lt_clock (𝓕.le T) (hΛ.adapted T).measurable
      (hΛ.nonneg.mono fun _ h ↦ h T) hξ hi hY hYi)

/-- **The conditional law of the default time**: `P(τ > t | 𝓕_t) = e^{−Λ_t}`. The clock need only
be independent of the information at `t`. -/
theorem condExp_lt_defaultTime {t : ℝ≥0}
    (hi : Indep (MeasurableSpace.comap ξ inferInstance) (𝓕 t) μ) :
    μ⟦{ω | (t : WithTop ℝ≥0) < defaultTime Λ ξ ω} | 𝓕 t⟧ =ᵐ[μ] fun ω ↦ rexp (-Λ t ω) := by
  have hb : Integrable (fun ω ↦ rexp (-Λ t ω) * 1) μ := by
    refine .of_bound (C := 1) (((hΛ.adapted t).mono (𝓕.le t)).measurable.neg.exp.mul_const
      1).aestronglyMeasurable (hΛ.nonneg.mono fun ω h ↦ ?_)
    rw [mul_one, Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_one_iff.2 (neg_nonpos.2 (h t))
  simpa only [mul_one] using hΛ.condExp_survival hξ hi measurable_const hb

end IsHazardProcess

end Hazard

/-! ### Conditioning on the default history -/

section Default

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {Λ : ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ} {τ : Ω → WithTop ℝ≥0}

/-- The default indicator `1{τ ≤ t}` of a default time that may be `⊤`, no default. -/
noncomputable def defaultProcess (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) : Ω → ℝ :=
  {ω | τ ω ≤ t}.indicator 1

theorem stronglyMeasurable_defaultProcess (hτ : Measurable τ) (t : ℝ≥0) :
    StronglyMeasurable (defaultProcess τ t) :=
  stronglyMeasurable_one.indicator (hτ measurableSet_Iic)

/-- After the default the indicator is `1`. -/
theorem defaultProcess_of_le {t : ℝ≥0} {ω : Ω} (h : τ ω ≤ t) : defaultProcess τ t ω = 1 :=
  indicator_of_mem (s := {ω | τ ω ≤ t}) h 1

/-- Before the default the indicator is `0`. -/
theorem defaultProcess_of_lt {t : ℝ≥0} {ω : Ω} (h : t < τ ω) : defaultProcess τ t ω = 0 :=
  indicator_of_notMem (s := {ω | τ ω ≤ t}) (not_le.2 h) 1

/-- **The default indicator is an increasing process from `0`** for every filtration for which the
default time `τ > 0` is a stopping time. -/
theorem isCadlagIncreasing_defaultProcess (hτ : IsStoppingTime 𝓕 τ) (h0 : ∀ ω, 0 < τ ω) :
    IsCadlagIncreasing 𝓕 (defaultProcess τ) where
  adapted t := stronglyMeasurable_one.indicator (hτ t)
  rightContinuous ω t := by
    rcases le_or_gt (τ ω) t with h | h
    · refine (continuousWithinAt_const (b := (1 : ℝ))).congr (fun s hs ↦ ?_)
        (defaultProcess_of_le h)
      exact defaultProcess_of_le (h.trans (WithTop.coe_le_coe.2 (le_of_lt hs)))
    · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_
        (defaultProcess_of_lt h)
      have h1 : ∀ᶠ s : ℝ≥0 in 𝓝 t, (s : WithTop ℝ≥0) < τ ω :=
        WithTop.continuous_coe.continuousAt.eventually (Iio_mem_nhds h)
      exact (h1.filter_mono nhdsWithin_le_nhds).mono fun s hs ↦ defaultProcess_of_lt hs
  zero ω := defaultProcess_of_lt (h0 ω)
  mono ω s t hst := by
    rcases le_or_gt (τ ω) s with h | h
    · exact (defaultProcess_of_le h).trans_le
        (defaultProcess_of_le (h.trans (WithTop.coe_le_coe.2 hst))).ge
    · exact (defaultProcess_of_lt h).trans_le (indicator_nonneg (fun _ _ ↦ zero_le_one) _)

/-- The **default history**: what observing the default indicator up to each date reveals. -/
noncomputable def defaultHistory (τ : Ω → WithTop ℝ≥0) (hτ : Measurable τ) : Filtration ℝ≥0 mΩ :=
  .natural (defaultProcess τ) (stronglyMeasurable_defaultProcess hτ)

/-- Survival to `s` is part of the default history at `s`. -/
theorem measurableSet_defaultHistory (hτ : Measurable τ) (s : ℝ≥0) :
    MeasurableSet[defaultHistory τ hτ s] {ω | (s : WithTop ℝ≥0) < τ ω} := by
  have h := (Filtration.stronglyAdapted_natural (stronglyMeasurable_defaultProcess hτ)
    s).measurable (measurableSet_singleton (0 : ℝ))
  have he : {ω | (s : WithTop ℝ≥0) < τ ω} = defaultProcess τ s ⁻¹' {0} := by
    ext ω
    simpa [defaultProcess] using (not_le (a := τ ω) (b := (s : WithTop ℝ≥0))).symm
  exact he ▸ h

/-- While the name survives, the default history reveals nothing more. -/
theorem defaultHistory_comap_survival (hτ : Measurable τ) (s : ℝ≥0) :
    (defaultHistory τ hτ s).comap
      (Subtype.val : {ω | (s : WithTop ℝ≥0) < τ ω} → Ω) = ⊥ := by
  simp only [defaultHistory, Filtration.natural, MeasurableSpace.comap_iSup,
    MeasurableSpace.comap_comp]
  refine le_bot_iff.1 (iSup₂_le fun u hu ↦ ?_)
  have : defaultProcess τ u ∘ (Subtype.val : {ω | (s : WithTop ℝ≥0) < τ ω} → Ω) = fun _ ↦ 0 :=
    funext fun ω ↦ indicator_of_notMem
      (not_le.2 ((WithTop.coe_le_coe.2 hu).trans_lt ω.2) : ¬τ ω ≤ u) _
  rw [this, MeasurableSpace.comap_const]

variable [IsFiniteMeasure μ] (hΛ : IsHazardProcess μ 𝓕 Λ) (hξ : HasLaw ξ (expMeasure 1) μ)
  (hτ : Measurable τ) (hτξ : τ =ᵐ[μ] defaultTime Λ ξ)

include hΛ hξ hτξ

/-- **The value of a claim paid on survival, given the market and the default history**: for
`s ≤ u ≤ T` and `Y` known at `T` with `e^{−Λ_T} Y` integrable, that is, with the payoff on survival
integrable, `𝔼[Y 1{τ > T} | 𝓕_u ∨ ℋ_s] = 1{τ > s} e^{Λ_s} 𝔼[e^{−Λ_T} Y | 𝓕_u]` almost surely, where
`ℋ` is the default history. `τ` is any measurable version of the default time, and the clock is
independent of `𝓕_T`. For `s = u` and `Y` a payoff discounted from `T` to `s`, this is the value at
`s` of the payoff on survival. -/
theorem IsHazardProcess.condExp_survival_sup_defaultHistory {s u T : ℝ≥0} (hsu : s ≤ u)
    (huT : u ≤ T) (hi : Indep (MeasurableSpace.comap ξ inferInstance) (𝓕 T) μ) {Y : Ω → ℝ}
    (hY : Measurable[𝓕 T] Y) (hYi : Integrable (fun ω ↦ rexp (-Λ T ω) * Y ω) μ) :
    μ[{ω | (T : WithTop ℝ≥0) < τ ω}.indicator Y | 𝓕 u ⊔ defaultHistory τ hτ s]
      =ᵐ[μ] {ω | (s : WithTop ℝ≥0) < τ ω}.indicator fun ω ↦
        rexp (Λ s ω) * (μ[fun ω ↦ rexp (-Λ T ω) * Y ω | 𝓕 u]) ω := by
  have hev (t : ℝ≥0) : {ω | (t : WithTop ℝ≥0) < τ ω} =ᵐ[μ] {ω | Λ t ω < ξ ω} := by
    filter_upwards [hτξ, hΛ.ae_lt_defaultTime_iff ξ] with ω h1 h2
    exact (iff_of_eq (congrArg (_ < ·) h1)).trans (h2 t)
  have hLs : Measurable[𝓕 u] (Λ s) := ((hΛ.adapted s).mono (𝓕.mono hsu)).measurable
  have hs0 : ∀ᵐ ω ∂μ, 0 ≤ Λ s ω := hΛ.nonneg.mono fun _ h ↦ h s
  have hT0 : ∀ᵐ ω ∂μ, 0 ≤ Λ T ω := hΛ.nonneg.mono fun _ h ↦ h T
  have hiu : Indep (MeasurableSpace.comap ξ inferInstance) (𝓕 u) μ :=
    indep_of_indep_of_le_right hi (𝓕.mono huT)
  have hcancel (g : Ω → ℝ) : (fun ω ↦ rexp (-Λ s ω) * (rexp (Λ s ω) * g ω)) = g :=
    funext fun ω ↦ by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hW : Measurable[𝓕 u] fun ω ↦
      rexp (Λ s ω) * (μ[fun ω ↦ rexp (-Λ T ω) * Y ω | 𝓕 u]) ω :=
    hLs.exp.mul stronglyMeasurable_condExp.measurable
  -- the claim is paid only if the name is alive at `s`
  have hZ : {ω | (T : WithTop ℝ≥0) < τ ω}.indicator Y = {ω | (s : WithTop ℝ≥0) < τ ω}.indicator
      ({ω | (T : WithTop ℝ≥0) < τ ω}.indicator Y) := by
    rw [indicator_indicator, inter_eq_right.2]
    exact fun ω h ↦ (WithTop.coe_le_coe.2 (hsu.trans huT)).trans_lt h
  have hZi : Integrable ({ω | (T : WithTop ℝ≥0) < τ ω}.indicator Y) μ :=
    (integrable_congr (indicator_ae_eq_of_ae_eq_set (hev T))).2
      ((integrable_indicator_lt_clock_iff (𝓕.le T) (hΛ.adapted T).measurable hT0 hξ hi hY).2 hYi)
  have hWi : Integrable ({ω | (s : WithTop ℝ≥0) < τ ω}.indicator fun ω ↦
      rexp (Λ s ω) * (μ[fun ω ↦ rexp (-Λ T ω) * Y ω | 𝓕 u]) ω) μ := by
    refine (integrable_congr (indicator_ae_eq_of_ae_eq_set (hev s))).2
      ((integrable_indicator_lt_clock_iff (𝓕.le u) hLs hs0 hξ hiu hW).2 ?_)
    rw [hcancel]
    exact integrable_condExp
  -- the numerator and the denominator of the key lemma
  have hnum : μ[{ω | (T : WithTop ℝ≥0) < τ ω}.indicator Y | 𝓕 u]
      =ᵐ[μ] μ[fun ω ↦ rexp (-Λ T ω) * Y ω | 𝓕 u] :=
    (condExp_condExp_of_le (𝓕.mono huT) (𝓕.le T)).symm.trans <| condExp_congr_ae <|
      (condExp_congr_ae (indicator_ae_eq_of_ae_eq_set (hev T))).trans
        (condExp_indicator_lt_clock (𝓕.le T) (hΛ.adapted T).measurable hT0 hξ hi hY hYi)
  have hden : μ⟦{ω | (s : WithTop ℝ≥0) < τ ω} | 𝓕 u⟧ =ᵐ[μ] fun ω ↦ rexp (-Λ s ω) := by
    have hone : Integrable (fun ω ↦ rexp (-Λ s ω) * 1) μ := by
      refine (integrable_const (1 : ℝ)).bdd_mul (c := 1)
        (hLs.neg.exp.mono (𝓕.le u) le_rfl).aestronglyMeasurable (hs0.mono fun ω h ↦ ?_)
      rw [Real.norm_of_nonneg (exp_pos _).le]
      exact exp_le_one_iff.2 (neg_nonpos.2 h)
    refine (condExp_congr_ae (indicator_ae_eq_of_ae_eq_set (hev s))).trans ?_
    simpa only [mul_one] using
      condExp_indicator_lt_clock (𝓕.le u) hLs hs0 hξ hiu measurable_const hone
  rw [hZ]
  refine condExp_indicator_sup_of_comap_eq_bot (𝓕.le u) ((defaultHistory τ hτ).le s)
    (defaultHistory_comap_survival hτ s)
    (le_sup_right (a := 𝓕 u) _ (measurableSet_defaultHistory hτ s)) (hZ ▸ hZi)
    hW.stronglyMeasurable hWi ?_
  rw [← hZ]
  filter_upwards [hnum, hden] with ω h1 h2
  rw [h1, h2, mul_comm]
  exact congrFun (hcancel _) ω

/-- The same with the factor `e^{Λ_s}` inside the conditional expectation:
`𝔼[Y 1{τ > T} | 𝓕_u ∨ ℋ_s] = 1{τ > s} 𝔼[e^{−(Λ_T − Λ_s)} Y | 𝓕_u]` almost surely, for
`s ≤ u ≤ T`. The right side needs `e^{−(Λ_T − Λ_s)} Y` integrable, which is more than the
integrability of the payoff on survival. -/
theorem IsHazardProcess.condExp_survival_sup_defaultHistory_eq_condExp_sub {s u T : ℝ≥0}
    (hsu : s ≤ u) (huT : u ≤ T) (hi : Indep (MeasurableSpace.comap ξ inferInstance) (𝓕 T) μ)
    {Y : Ω → ℝ} (hY : Measurable[𝓕 T] Y)
    (hYi : Integrable (fun ω ↦ rexp (-(Λ T ω - Λ s ω)) * Y ω) μ) :
    μ[{ω | (T : WithTop ℝ≥0) < τ ω}.indicator Y | 𝓕 u ⊔ defaultHistory τ hτ s]
      =ᵐ[μ] {ω | (s : WithTop ℝ≥0) < τ ω}.indicator
        (μ[fun ω ↦ rexp (-(Λ T ω - Λ s ω)) * Y ω | 𝓕 u]) := by
  have hLs : Measurable[𝓕 u] (Λ s) := ((hΛ.adapted s).mono (𝓕.mono hsu)).measurable
  have hout : (fun ω ↦ rexp (-(Λ T ω - Λ s ω)) * Y ω)
      = (fun ω ↦ rexp (Λ s ω)) * fun ω ↦ rexp (-Λ T ω) * Y ω := by
    ext ω
    rw [Pi.mul_apply, ← mul_assoc, ← Real.exp_add, neg_sub, sub_eq_add_neg]
  have hin : (fun ω ↦ rexp (-Λ T ω) * Y ω)
      = fun ω ↦ rexp (-Λ s ω) * (rexp (-(Λ T ω - Λ s ω)) * Y ω) := by
    ext ω
    rw [← mul_assoc, ← Real.exp_add]
    ring_nf
  have hYi' : Integrable (fun ω ↦ rexp (-Λ T ω) * Y ω) μ := by
    rw [hin]
    refine hYi.bdd_mul (c := 1) (hLs.neg.exp.mono (𝓕.le u) le_rfl).aestronglyMeasurable
      (hΛ.nonneg.mono fun ω h ↦ ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_one_iff.2 (neg_nonpos.2 (h s))
  refine (hΛ.condExp_survival_sup_defaultHistory hξ hτ hτξ hsu huT hi hY hYi').trans
    (EventuallyEq.indicator ?_)
  rw [hout] at hYi ⊢
  exact (condExp_mul_of_stronglyMeasurable_left hLs.exp.stronglyMeasurable hYi hYi').symm

/-- **Survival given the default history**: for `s ≤ t`, almost surely
`P(τ > t | 𝓕_t ∨ ℋ_s) = 1{τ > s} · e^{−(Λ_t − Λ_s)}`, where `ℋ_s = σ(1{τ ≤ u}, u ≤ s)`. `τ` is any
measurable version of the default time, and the clock is independent of `𝓕_t`. -/
theorem IsHazardProcess.condExp_lt_sup_defaultHistory {s t : ℝ≥0} (hst : s ≤ t)
    (hi : Indep (MeasurableSpace.comap ξ inferInstance) (𝓕 t) μ) :
    μ⟦{ω | (t : WithTop ℝ≥0) < τ ω} | 𝓕 t ⊔ defaultHistory τ hτ s⟧
      =ᵐ[μ] {ω | (s : WithTop ℝ≥0) < τ ω}.indicator fun ω ↦ rexp (-(Λ t ω - Λ s ω)) := by
  have hm : StronglyMeasurable[𝓕 t] fun ω ↦ rexp (-Λ t ω) :=
    (hΛ.adapted t).measurable.neg.exp.stronglyMeasurable
  have hint : Integrable (fun ω ↦ rexp (-Λ t ω)) μ := by
    refine .of_bound (C := 1) (hm.mono (𝓕.le t)).aestronglyMeasurable (hΛ.nonneg.mono fun ω h ↦ ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_one_iff.2 (neg_nonpos.2 (h t))
  have h := hΛ.condExp_survival_sup_defaultHistory hξ hτ hτξ hst le_rfl hi
    (measurable_const (a := (1 : ℝ))) (by simpa only [mul_one] using hint)
  simpa only [mul_one, condExp_of_stronglyMeasurable (𝓕.le t) hm hint, ← Real.exp_add,
    ← sub_eq_add_neg, neg_sub] using h

end Default

/-! ### The value of a claim subject to default -/

section Pricing

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {Λ h R r : ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ} {X : ι → ℝ≥0 → Ω → ℝ}

/-- The terminal claim `c` made **subject to default**: a claim on the assets, observed at `some i`,
and on the default indicator of the name, observed at `none`. It pays what `c` pays if the name has
not defaulted by the maturity of `c`, and nothing otherwise. -/
def defaultable (c : TerminalClaim ι) : TerminalClaim (Option ι) where
  maturity := c.maturity
  payoff x := (1 - x none) * c.payoff fun i ↦ x (some i)
  measurable := (measurable_const.sub (measurable_pi_apply none)).mul
    (c.measurable.comp (measurable_pi_iff.2 fun i ↦ measurable_pi_apply (some i)))

/-- The model `X` of the assets extended by the default indicator of the default time `τ`. -/
noncomputable def withDefault (τ : Ω → WithTop ℝ≥0) (X : ι → ℝ≥0 → Ω → ℝ) :
    Option ι → ℝ≥0 → Ω → ℝ
  | none => defaultProcess τ
  | some i => X i

/-- Along an outcome, a claim subject to default is worth its discounted payoff on survival. -/
theorem pathPV_defaultable (c : TerminalClaim ι) (D : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0)
    (X : ι → ℝ≥0 → Ω → ℝ) :
    (fun ω ↦ HasCashflows.pathPV (fun t ↦ D t ω) (scenarioAt (withDefault τ X) ω) (defaultable c))
      = {ω | (c.maturity : WithTop ℝ≥0) < τ ω}.indicator
        fun ω ↦ HasCashflows.pathPV (fun t ↦ D t ω) (scenarioAt X ω) c := by
  ext ω
  simp only [TerminalClaim.pathPV_eq, defaultable, scenarioAt, withDefault, defaultProcess]
  by_cases hω : τ ω ≤ c.maturity
  · rw [indicator_of_mem (show ω ∈ {ω | τ ω ≤ c.maturity} from hω),
      indicator_of_notMem (show ω ∉ {ω | (c.maturity : WithTop ℝ≥0) < τ ω} from not_lt.2 hω)]
    simp
  · rw [indicator_of_notMem (show ω ∉ {ω | τ ω ≤ c.maturity} from hω),
      indicator_of_mem (show ω ∈ {ω | (c.maturity : WithTop ℝ≥0) < τ ω} from not_le.1 hω)]
    simp

section Value

variable [IsFiniteMeasure μ] (hξ : HasLaw ξ (expMeasure 1) μ) (c : TerminalClaim ι)
  (hi : Indep (MeasurableSpace.comap ξ inferInstance) (𝓕 c.maturity) μ)
  (hR : Measurable[𝓕 c.maturity] (R c.maturity))
  (hX : ∀ i, Measurable[𝓕 c.maturity] (X i c.maturity))

include hξ hi hR hX

/-- **The pricing lemma, for a hazard process.** Discount at the integrated short rate `R`. The
claim `c` subject to default at `τ` is worth `c` without default risk, discounted at `R + Λ`. The
integrated rate and the assets are known at the maturity, and the clock is independent of what is
known then. The two discounted payoffs are integrable together (`integrable_defaultable_iff`), and
when they are not, neither side is a price. -/
theorem IsHazardProcess.value_defaultable (hΛ : IsHazardProcess μ 𝓕 Λ) :
    HasCashflows.value μ (shortRateDiscount R) (withDefault (defaultTime Λ ξ) X) (defaultable c)
      = HasCashflows.value μ (shortRateDiscount fun t ω ↦ R t ω + Λ t ω) X c := by
  simp only [HasCashflows.value, HasCashflows.valueOf, pathPV_shortRateDiscount_add]
  rw [← hΛ.integral_survival hξ hi (measurable_pathPV_shortRateDiscount c hR hX),
    ← pathPV_defaultable]

/-- The discounted payoff of the claim subject to default is integrable exactly when the payoff
without default risk, discounted at `R + Λ`, is. -/
theorem IsHazardProcess.integrable_defaultable_iff (hΛ : IsHazardProcess μ 𝓕 Λ) :
    Integrable (fun ω ↦ HasCashflows.pathPV (fun t ↦ shortRateDiscount R t ω)
        (scenarioAt (withDefault (defaultTime Λ ξ) X) ω) (defaultable c)) μ
      ↔ Integrable (fun ω ↦ HasCashflows.pathPV
        (fun t ↦ shortRateDiscount (fun t ω ↦ R t ω + Λ t ω) t ω) (scenarioAt X ω) c) μ := by
  simp only [pathPV_shortRateDiscount_add]
  rw [pathPV_defaultable,
    hΛ.integrable_survival_iff hξ hi (measurable_pathPV_shortRateDiscount c hR hX)]

end Value

/-- Discounting at the integral of `r + h` is discounting at the integral of `r` and at the hazard,
almost surely, when both have integrals up to the maturity. -/
private theorem pathPV_driftPath_add_ae (hh : IsIntensity μ 𝓕 h) (c : TerminalClaim ι)
    (hri : ∀ᵐ ω ∂μ, IntegrableOn (fun s ↦ r s ω) (Ioc 0 c.maturity) timeMeasure) :
    (fun ω ↦ HasCashflows.pathPV (fun t ↦ shortRateDiscount
        (fun t ω ↦ driftPath r t ω + driftPath h t ω) t ω) (scenarioAt X ω) c)
      =ᵐ[μ] fun ω ↦ HasCashflows.pathPV (fun t ↦ shortRateDiscount
        (driftPath fun t ω ↦ r t ω + h t ω) t ω) (scenarioAt X ω) c := by
  filter_upwards [hri, hh.integrableOn] with ω h1 h2
  simp only [TerminalClaim.pathPV_eq, shortRateDiscount, driftPath_add_of_integrableOn h1 (h2 _)]

/-- **The pricing lemma**: a claim paid at `T` if the name has not defaulted is worth the claim
discounted at the short rate plus the intensity,
`𝔼[e^{−∫₀ᵀ r} X 1{τ > T}] = 𝔼[e^{−∫₀ᵀ (r + h)} X]`. The short rate `r` is progressive and almost
surely integrable up to `T`, of any sign; the assets are known at `T`; the clock is independent of
`𝓕_T`. The two discounted payoffs are integrable together
(`IsIntensity.integrable_defaultable_iff`), and when they are not, neither side is a price. -/
theorem IsIntensity.value_defaultable [IsFiniteMeasure μ] (hh : IsIntensity μ 𝓕 h)
    (hξ : HasLaw ξ (expMeasure 1) μ) (c : TerminalClaim ι)
    (hi : Indep (MeasurableSpace.comap ξ inferInstance) (𝓕 c.maturity) μ)
    (hr : IsStronglyProgressive 𝓕 r)
    (hri : ∀ᵐ ω ∂μ, IntegrableOn (fun s ↦ r s ω) (Ioc 0 c.maturity) timeMeasure)
    (hX : ∀ i, Measurable[𝓕 c.maturity] (X i c.maturity)) :
    HasCashflows.value μ (shortRateDiscount (driftPath r))
        (withDefault (defaultTime (driftPath h) ξ) X) (defaultable c)
      = HasCashflows.value μ (shortRateDiscount (driftPath fun t ω ↦ r t ω + h t ω)) X c :=
  (hh.isHazardProcess.value_defaultable hξ c hi
    (stronglyAdapted_driftPath_of_isStronglyProgressive hr _).measurable hX).trans
    (integral_congr_ae (pathPV_driftPath_add_ae hh c hri))

/-- With an intensity, the discounted payoff of the claim subject to default is integrable exactly
when the payoff discounted at the short rate plus the intensity is. -/
theorem IsIntensity.integrable_defaultable_iff [IsFiniteMeasure μ] (hh : IsIntensity μ 𝓕 h)
    (hξ : HasLaw ξ (expMeasure 1) μ) (c : TerminalClaim ι)
    (hi : Indep (MeasurableSpace.comap ξ inferInstance) (𝓕 c.maturity) μ)
    (hr : IsStronglyProgressive 𝓕 r)
    (hri : ∀ᵐ ω ∂μ, IntegrableOn (fun s ↦ r s ω) (Ioc 0 c.maturity) timeMeasure)
    (hX : ∀ i, Measurable[𝓕 c.maturity] (X i c.maturity)) :
    Integrable (fun ω ↦ HasCashflows.pathPV (fun t ↦ shortRateDiscount (driftPath r) t ω)
        (scenarioAt (withDefault (defaultTime (driftPath h) ξ) X) ω) (defaultable c)) μ
      ↔ Integrable (fun ω ↦ HasCashflows.pathPV (fun t ↦ shortRateDiscount
        (driftPath fun t ω ↦ r t ω + h t ω) t ω) (scenarioAt X ω) c) μ :=
  (hh.isHazardProcess.integrable_defaultable_iff hξ c hi
    (stronglyAdapted_driftPath_of_isStronglyProgressive hr _).measurable hX).trans
    (integrable_congr (pathPV_driftPath_add_ae hh c hri))

end Pricing

/-! ### Attaching the clock to a market -/

section Product

variable {Ω₁ : Type*} {m₁ : MeasurableSpace Ω₁} {μ₁ : Measure Ω₁} {𝓕₁ : Filtration ℝ≥0 m₁}
  {Λ h : ℝ≥0 → Ω₁ → ℝ}

/-- The market information of `Ω₁`, read on `Ω₁ × ℝ`: it does not see the clock. -/
def marketHistory (𝓕₁ : Filtration ℝ≥0 m₁) : Filtration ℝ≥0 (m₁.prod (borel ℝ)) where
  seq t := (𝓕₁ t).comap Prod.fst
  mono' _ _ hst := MeasurableSpace.comap_mono (𝓕₁.mono hst)
  le' t := (MeasurableSpace.comap_mono (𝓕₁.le t)).trans le_sup_left

/-- A hazard process stays one when the clock is attached. -/
theorem IsHazardProcess.prod {ν : Measure ℝ} (hΛ : IsHazardProcess μ₁ 𝓕₁ Λ) :
    IsHazardProcess (μ₁.prod ν) (marketHistory 𝓕₁) fun t p ↦ Λ t p.1 where
  adapted t := (hΛ.adapted t).comp_measurable (comap_measurable Prod.fst)
  nonneg := Measure.quasiMeasurePreserving_fst.ae hΛ.nonneg
  mono := Measure.quasiMeasurePreserving_fst.ae hΛ.mono
  rightCont := Measure.quasiMeasurePreserving_fst.ae hΛ.rightCont

/-- The clock is independent of the market. -/
theorem indep_clock_marketHistory [IsProbabilityMeasure μ₁] {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (t : ℝ≥0) :
    Indep (MeasurableSpace.comap (Prod.snd : Ω₁ × ℝ → ℝ) inferInstance) (marketHistory 𝓕₁ t)
      (μ₁.prod ν) :=
  indep_of_indep_of_le_right (indepFun_prod measurable_id measurable_id).symm
    (MeasurableSpace.comap_mono (𝓕₁.le t))

variable [IsProbabilityMeasure μ₁]

/-- The second coordinate of `μ₁ ⊗ Exp(1)` is a unit exponential clock. -/
theorem hasLaw_clock : HasLaw (Prod.snd : Ω₁ × ℝ → ℝ) (expMeasure 1) (μ₁.prod (expMeasure 1)) :=
  ⟨measurable_snd.aemeasurable, by
    have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    rw [Measure.map_snd_prod, measure_univ, one_smul]⟩

/-- **Every hazard process has a default time.** Attach to the market a unit exponential clock, on
the product space: the first time the hazard reaches it satisfies `P(τ > t | 𝓕_t) = e^{−Λ_t}`, with
no assumption on a clock. -/
theorem condExp_lt_defaultTime_prod (hΛ : IsHazardProcess μ₁ 𝓕₁ Λ) (t : ℝ≥0) :
    (μ₁.prod (expMeasure 1))⟦{p | (t : WithTop ℝ≥0) < defaultTime (fun s p ↦ Λ s p.1) Prod.snd p} |
        marketHistory 𝓕₁ t⟧
      =ᵐ[μ₁.prod (expMeasure 1)] fun p ↦ rexp (-Λ t p.1) :=
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  hΛ.prod.condExp_lt_defaultTime hasLaw_clock (indep_clock_marketHistory t)

/-- **Mixed survival of the Cox default time**: on the product of the market with a unit exponential
clock, the first time the hazard reaches the clock exceeds `t` with probability `𝔼[e^{−Λ_t}]`. This
is `cox_mixed_survival` with the time constructed instead of assumed. -/
theorem measure_lt_defaultTime_prod (hΛ : IsHazardProcess μ₁ 𝓕₁ Λ) (t : ℝ≥0) :
    (μ₁.prod (expMeasure 1))
        {p | (t : WithTop ℝ≥0) < defaultTime (fun s p ↦ Λ s p.1) Prod.snd p}
      = ∫⁻ ω, ENNReal.ofReal (rexp (-Λ t ω)) ∂μ₁ := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  exact (hΛ.prod.measure_lt_defaultTime hasLaw_clock (indep_clock_marketHistory t)).trans
    (measurePreserving_fst.lintegral_comp
      ((hΛ.adapted t).mono (𝓕₁.le t)).measurable.neg.exp.ennreal_ofReal)

end Product

end MathFinLib.Cox
