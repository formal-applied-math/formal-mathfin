/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Ito.ItoFormulaAdaptedProcess
public import MathFinLib.Probability.Brownian.Ito.ItoIntegralLocalisedLocalMartingale
public import MathFinLib.Probability.Martingales.DriftUniqueness

/-! # The Itô process is a local martingale iff its drift vanishes

Let `B` be a Brownian motion with continuous paths, `σ`, `b` adapted to its natural filtration with
every path continuous (not bounded), and `X = x₀ + ∫ b ds + ∫ σ dB` the Itô process of the library
(`localItoProcess`), built on the horizon `[0, T]`. Its stochastic integral is a continuous local
martingale up to indistinguishability (`exists_continuous_localMartingale_localItoIntegral`), for
the null-augmented Brownian filtration `augFiltration`, and its drift path is adapted and
continuous (`driftPath_isStronglyPredictable_of_continuous`). So `X` has a version of the form
`x₀ + ∫₀^{t ∧ T} b ds + M` with `M` a continuous local martingale from `0`
(`exists_decomposed_version_localItoProcess`), and by the uniqueness of the semimartingale
decomposition (`DriftUniqueness.isLocalMartingale_iff_drift_eq_zero_of_horizon`) `X − X₀` is a local
martingale exactly when the drift rate vanishes on `(0, T]`
(`isLocalMartingale_localItoProcess_iff_drift_eq_zero`), a statement about every continuous version
of `X`. For the Itô process the rate `b` is jointly measurable, so the vanishing is equivalently
`ds ⊗ dP`-almost-everywhere (`isLocalMartingale_localItoProcess_iff_ae_prod`).

## Main results

* `exists_decomposed_version_localItoProcess`: a version `X` of `localItoProcess` on `[0, T]`,
  adapted to `augFiltration`, with every path continuous, frozen at `T`, equal to
  `x₀ + ∫₀^{t ∧ T} b ds + M` for an adapted continuous local martingale `M` starting at `0`.
* `isLocalMartingale_localItoProcess_iff_drift_eq_zero`: **for every such version `X`, `X − X₀` is a
  local martingale iff almost surely `b_s = 0` for every `s ∈ (0, T]`.**
* `isLocalMartingale_localItoProcess_iff_ae_prod`: the same, with the vanishing of the drift stated
  as `b = 0` for `ds ⊗ dP` on `(0, T] × Ω`.

## Scope

The theorem is for the library's Itô process on a finite horizon: a *version* of it, continuous on
every path, adapted to the null-augmented (not the natural) filtration and frozen at `T`, because
Degenne's `IsLocalMartingale` asks càdlàg paths on every path while `localItoProcess` is continuous
almost surely, and is built on `[0, T]` only. The filtration is `augFiltration`, complete for the
measurable null sets but not for every subset of a null set, so the completeness hypothesis of
`DriftUniqueness.isLocalMartingale_iff_drift_eq_zero` is avoided by choosing the version with the
decomposition holding on every path. The drift rate `b` must have continuous paths and be adapted;
no bound and no integrability is assumed.

## References

* [D. Revuz, M. Yor, *Continuous Martingales and Brownian Motion*][RevuzYor], Ch. IV, Prop. 1.2
* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Section 3.3
* [Heath–Jarrow–Morton, *Bond pricing and the term structure*][HeathJarrowMorton1992], §3

## Tags

Itô process, drift, local martingale, semimartingale decomposition, null-augmented filtration,
Heath–Jarrow–Morton, MSC 60G44, MSC 60H05, JEL E43
-/

@[expose] public section

namespace MathFinLib
namespace ItoFormulaAdapted

open MeasureTheory ProbabilityTheory Filter Topology Set
open ItoIntegralL2 ItoIntegralBrownian QuadraticVariationL2 AdaptedDrift ItoIntegralLocalised
  ItoIntegralProcessLocalMartingaleGeneral
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ) (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω) {σ : ℝ≥0 → Ω → ℝ}
  (hadap : ∀ t, StronglyMeasurable[(natFiltration hBmeas t : MeasurableSpace Ω)] (σ t))
  (hcont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ σ t ω)) {b : ℝ≥0 → Ω → ℝ}
  (hb_adap : ∀ t, StronglyMeasurable[(natFiltration hBmeas t : MeasurableSpace Ω)] (b t))
  (hb_cont : ∀ ω, Continuous fun s ↦ b s ω) (x₀ : ℝ)

include hB hBcont hb_adap hb_cont in
/-- **The Itô process has a version that is a drift plus a continuous local martingale.** There are
`X` and `M` such that, for every `ω` and `t`, `X_t = x₀ + ∫₀^{t ∧ T} b ds + M_t`; `M` is an adapted
continuous local martingale starting at `0` for the null-augmented Brownian filtration; `X` is
adapted to it, has every path continuous, is frozen at `T`, and is almost surely, at every
`t ≤ T` at once, the Itô process `localItoProcess`. The martingale is the repaired version of the
Itô integral (`exists_continuous_localMartingale_localItoIntegral`) and the drift path is adapted
and continuous because the rate is. -/
theorem exists_decomposed_version_localItoProcess :
    ∃ X M : ℝ≥0 → Ω → ℝ,
      (∀ ω t, X t ω = x₀ + driftPath b (min t T) ω + M t ω) ∧
      StronglyAdapted (augFiltration (μ := μ) hBmeas) X ∧ (∀ ω, Continuous fun t ↦ X t ω) ∧
      (∀ t ω, X t ω = X (min t T) ω) ∧
      (∀ᵐ ω ∂μ, ∀ t ∈ Icc 0 T,
        X t ω = localItoProcess (μ := μ) T hBmeas hadap hcont x₀ b t ω) ∧
      IsLocalMartingale M (augFiltration (μ := μ) hBmeas) μ ∧
      StronglyAdapted (augFiltration (μ := μ) hBmeas) M ∧ (∀ ω, Continuous fun t ↦ M t ω) ∧
      ∀ ω, M 0 ω = 0 := by
  obtain ⟨M, hMae, hMc, hMloc, -, hMad, hMfrz, hM0⟩ :=
    exists_continuous_localMartingale_localItoIntegral hB T hBmeas hBcont hadap hcont
  have hdrift : StronglyAdapted (augFiltration (μ := μ) hBmeas) fun t ↦ driftPath b (min t T) :=
    fun t ↦ ((driftPath_isStronglyPredictable_of_continuous hBmeas hb_adap hb_cont).stronglyAdapted
      (min t T)).mono (((natFiltration hBmeas).mono (min_le_left t T)).trans le_sup_left)
  have hDc (ω : Ω) : Continuous fun t ↦ driftPath b (min t T) ω :=
    (continuous_driftPath_of_continuous (hb_cont ω)).comp (continuous_id.min continuous_const)
  refine ⟨fun t ω ↦ x₀ + driftPath b (min t T) ω + M t ω, M, fun _ _ ↦ rfl,
    fun t ↦ (stronglyMeasurable_const.add (hdrift t)).add (hMad t),
    fun ω ↦ (continuous_const.add (hDc ω)).add (hMc ω), fun t ω ↦ ?_, ?_, hMloc, hMad, hMc, hM0⟩
  · show x₀ + driftPath b (min t T) ω + M t ω
      = x₀ + driftPath b (min (min t T) T) ω + M (min t T) ω
    rw [min_eq_left (min_le_right t T), ← hMfrz t ω]
  · filter_upwards [hMae] with ω h t ht
    show x₀ + driftPath b (min t T) ω + M t ω = _
    rw [localItoProcess, min_eq_left ht.2, h t ht]

include hB hBcont hb_adap hb_cont in
/-- **The Itô process is a local martingale (up to its initial value) iff its drift vanishes.**
Let `B` be a Brownian motion with continuous paths, `σ`, `b` adapted to its natural filtration with
every path continuous (neither bounded), `X` any process adapted to the null-augmented Brownian
filtration `augFiltration`, with every path continuous, frozen at `T`, and almost surely equal to
the Itô process `localItoProcess = x₀ + ∫ b ds + ∫ σ dB` at every `t ≤ T`. Then `X − X₀` is a local
martingale if and only if, almost surely, `b_s = 0` for every `s ∈ (0, T]`.

The process `localItoProcess` itself is continuous only almost surely, and Degenne's
`IsLocalMartingale` needs càdlàg paths on every path, so the statement is about its continuous
versions (`exists_decomposed_version_localItoProcess` shows there is one). Two versions agree almost
surely at all times, so whether the version is a local martingale does not depend on the choice
(`isLocalMartingale_congr_ae`); for the version `x₀ + ∫ b + M` the claim is
`DriftUniqueness.isLocalMartingale_iff_drift_eq_zero_of_horizon`, the uniqueness of the
semimartingale decomposition. -/
theorem isLocalMartingale_localItoProcess_iff_drift_eq_zero {X : ℝ≥0 → Ω → ℝ}
    (hXa : StronglyAdapted (augFiltration (μ := μ) hBmeas) X)
    (hXc : ∀ ω, Continuous fun t ↦ X t ω) (hXT : ∀ t ω, X t ω = X (min t T) ω)
    (hXae : ∀ᵐ ω ∂μ, ∀ t ∈ Icc 0 T,
      X t ω = localItoProcess (μ := μ) T hBmeas hadap hcont x₀ b t ω) :
    IsLocalMartingale (fun t ω ↦ X t ω - X 0 ω) (augFiltration (μ := μ) hBmeas) μ ↔
      ∀ᵐ ω ∂μ, ∀ s, 0 < s → s ≤ T → b s ω = 0 := by
  obtain ⟨X', M, hdec, hX'a, hX'c, hX'T, hX'ae, hMloc, hMa, hMc, hM0⟩ :=
    exists_decomposed_version_localItoProcess hB T hBmeas hBcont hadap hcont hb_adap hb_cont x₀
  have hX'0 (ω : Ω) : X' 0 ω = x₀ := by
    rw [hdec ω 0, min_eq_left zero_le, hM0 ω]
    simp [driftPath]
  have hcore := DriftUniqueness.isLocalMartingale_iff_drift_eq_zero_of_horizon T hX'a hX'c hMloc
    hMa hMc hM0 hb_cont fun ω t ↦ by rw [hX'0 ω, hdec ω t]
  have hae : ∀ᵐ ω ∂μ, ∀ t, X t ω - X 0 ω = X' t ω - X' 0 ω := by
    filter_upwards [hXae, hX'ae] with ω h h' t
    have e1 := h (min t T) ⟨zero_le, min_le_right t T⟩
    have e2 := h' (min t T) ⟨zero_le, min_le_right t T⟩
    have e3 := h 0 ⟨zero_le, zero_le⟩
    have e4 := h' 0 ⟨zero_le, zero_le⟩
    rw [hXT t ω, hX'T t ω]
    linarith
  have hYa : StronglyAdapted (augFiltration (μ := μ) hBmeas) fun t ω ↦ X t ω - X 0 ω := fun t ↦
    (hXa t).sub ((hXa 0).mono ((augFiltration (μ := μ) hBmeas).mono zero_le))
  have hY'a : StronglyAdapted (augFiltration (μ := μ) hBmeas) fun t ω ↦ X' t ω - X' 0 ω :=
    fun t ↦ (hX'a t).sub ((hX'a 0).mono ((augFiltration (μ := μ) hBmeas).mono zero_le))
  have hae' : ∀ᵐ ω ∂μ, ∀ t, X' t ω - X' 0 ω = X t ω - X 0 ω :=
    hae.mono fun ω h t ↦ (h t).symm
  have hver : IsLocalMartingale (fun t ω ↦ X t ω - X 0 ω) (augFiltration (μ := μ) hBmeas) μ ↔
      IsLocalMartingale (fun t ω ↦ X' t ω - X' 0 ω) (augFiltration (μ := μ) hBmeas) μ :=
    ⟨fun h ↦ isLocalMartingale_congr_ae h hY'a
        (fun ω ↦ ((hX'c ω).sub continuous_const).isCadlag) hae,
      fun h ↦ isLocalMartingale_congr_ae h hYa
        (fun ω ↦ ((hXc ω).sub continuous_const).isCadlag) hae'⟩
  exact hver.trans hcore

include hB hBcont hb_adap hb_cont in
/-- **The same, with the vanishing of the drift stated for `ds ⊗ dP`.** For the Itô process the rate
`b`, adapted with continuous paths, is jointly measurable, so almost sure vanishing on `(0, T]` is
`ds ⊗ dP`-almost-everywhere vanishing on `(0, T] × Ω`
(`DriftUniqueness.ae_forall_Ioc_eq_zero_iff_ae_prod`). -/
theorem isLocalMartingale_localItoProcess_iff_ae_prod {X : ℝ≥0 → Ω → ℝ}
    (hXa : StronglyAdapted (augFiltration (μ := μ) hBmeas) X)
    (hXc : ∀ ω, Continuous fun t ↦ X t ω) (hXT : ∀ t ω, X t ω = X (min t T) ω)
    (hXae : ∀ᵐ ω ∂μ, ∀ t ∈ Icc 0 T,
      X t ω = localItoProcess (μ := μ) T hBmeas hadap hcont x₀ b t ω) :
    IsLocalMartingale (fun t ω ↦ X t ω - X 0 ω) (augFiltration (μ := μ) hBmeas) μ ↔
      ∀ᵐ p ∂(timeMeasure.restrict (Ioc 0 T)).prod μ, b p.1 p.2 = 0 :=
  (isLocalMartingale_localItoProcess_iff_drift_eq_zero hB T hBmeas hBcont hadap hcont hb_adap
    hb_cont x₀ hXa hXc hXT hXae).trans
    (DriftUniqueness.ae_forall_Ioc_eq_zero_iff_ae_prod T
      (measurable_uncurry_of_continuous_of_measurable hb_cont fun t ↦
        (hb_adap t).measurable.mono ((natFiltration hBmeas).le t) le_rfl)
      (.of_forall hb_cont))

end ItoFormulaAdapted

end MathFinLib
