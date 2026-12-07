/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Probability.Brownian.Ito.DriftPath
public import MathFin.Probability.Brownian.Ito.ItoIntegralProcessGeneral
public import MathFin.Probability.Martingales.FiniteVariationLocalMartingale

/-!
# A continuous Itô process is a local martingale iff its drift vanishes

The drift integral `t ↦ ∫₀ᵗ a_s ds` of a rate `a` with continuous paths is continuous and of
locally bounded variation (the difference of the integrals of `a⁺` and `a⁻`, each monotone).
By the uniqueness of the semimartingale decomposition
(`FiniteVariationLocalMartingale`), a process `X = X₀ + ∫₀ᵗ a ds + M`, with `M` a continuous
local martingale, is a local martingale exactly when the drift vanishes. This is the
martingale-iff-zero-drift core of the Heath–Jarrow–Morton drift condition: there `X` is a
discounted bond price and `a` its drift.

## Main results

* `forall_driftPath_eq_zero_iff`: for a rate with continuous path, the drift path vanishes at all
  times iff the rate vanishes on `(0, ∞)` (the fundamental theorem of calculus).
* `locallyBoundedVariationOn_driftPath`: the drift path of a rate with continuous path has locally
  bounded variation.
* `isLocalMartingale_iff_drift_eq_zero`: **`X − X₀` is a local martingale iff the drift rate
  vanishes**, for `X = X₀ + ∫₀ ᵗa ds + M` almost surely at all times, `M` an adapted continuous
  local martingale starting at `0`, `a` almost surely continuous, on a `P`-complete filtration.

## Scope

The rate `a` is a function of `(s, ω)` with *continuous paths in `s`*, which is the setting of the
library's Itô processes (`localItoProcess`, `hb_cont`). The vanishing of the drift is stated
pathwise, `a s ω = 0` for every `s > 0`, almost surely; for a rate that is also jointly measurable
this is equivalent to `a = 0` `ds ⊗ dP`-almost everywhere (Fubini), which is not proved here. The
statement is *abstract* in the martingale `M` and in the filtration: it is not instantiated to
`localItoProcess` (that needs an everywhere-continuous local-martingale version of the Itô integral
on a complete filtration, and adaptedness of the drift path).

## References

* [D. Revuz, M. Yor, *Continuous Martingales and Brownian Motion*][RevuzYor], Ch. IV, Prop. 1.2
* [Heath–Jarrow–Morton, *Bond pricing and the term structure*][HeathJarrowMorton1992], §3

## Tags

drift, Itô process, local martingale, semimartingale decomposition, finite variation, Heath–Jarrow–
Morton, MSC 60G44, MSC 60H05, JEL E43
-/

@[expose] public section

namespace MathFin
namespace DriftUniqueness

open MeasureTheory ProbabilityTheory Filter Set Topology
open ItoIntegralL2 AdaptedDrift
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- A function continuous on `ℝ≥0` is integrable against `timeMeasure` over every `(0, t]`. -/
theorem integrableOn_Ioc_of_continuous {f : ℝ≥0 → ℝ} (hf : Continuous f) (t : ℝ≥0) :
    IntegrableOn f (Ioc 0 t) timeMeasure := by
  obtain ⟨N, hN⟩ := LocalisationInMeasure.exists_nat_abs_le_Icc (T := t) hf.continuousOn
  exact Measure.integrableOn_of_bounded (M := (N : ℝ))
    (by rw [timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top) hf.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
      (Real.norm_eq_abs _).trans_le (hN s ⟨zero_le, hs.2⟩))

/-- The integral over `(0, t]` of a continuous nonnegative function is monotone in `t`. -/
theorem monotone_setIntegral_Ioc {f : ℝ≥0 → ℝ} (hf : Continuous f) (h0 : ∀ s, 0 ≤ f s) :
    Monotone fun t : ℝ≥0 ↦ ∫ s in Ioc 0 t, f s ∂timeMeasure :=
  fun _ t hst ↦ setIntegral_mono_set (integrableOn_Ioc_of_continuous hf t) (ae_of_all _ h0)
    HasSubset.Subset.eventuallyLE (Ioc_subset_Ioc_right hst)

/-- **The drift path of a rate with continuous path has locally bounded variation**: it is the
difference of the integrals of the positive and the negative part of the rate, each monotone in
time. -/
theorem locallyBoundedVariationOn_driftPath {b : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hb : Continuous fun s ↦ b s ω) :
    LocallyBoundedVariationOn (fun t ↦ driftPath b t ω) univ := by
  have hp : Continuous fun s ↦ max (b s ω) 0 := hb.max continuous_const
  have hm : Continuous fun s ↦ max (-b s ω) 0 := hb.neg.max continuous_const
  have hdec (t : ℝ≥0) : driftPath b t ω = (∫ s in Ioc 0 t, max (b s ω) 0 ∂timeMeasure)
      - ∫ s in Ioc 0 t, max (-b s ω) 0 ∂timeMeasure := by
    rw [driftPath, ← integral_sub (integrableOn_Ioc_of_continuous hp t)
      (integrableOn_Ioc_of_continuous hm t)]
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦
      (max_zero_sub_max_neg_zero_eq_self _).symm
  rw [funext hdec]
  exact locallyBoundedVariationOn_sub
    ((monotone_setIntegral_Ioc hp fun s ↦ le_max_right _ _).monotoneOn _
      |>.locallyBoundedVariationOn)
    ((monotone_setIntegral_Ioc hm fun s ↦ le_max_right _ _).monotoneOn _
      |>.locallyBoundedVariationOn)

/-- **A rate with continuous path has vanishing drift path iff it vanishes on `(0, ∞)`.** The
drift path `t ↦ ∫₀ᵗ b` vanishes at every time iff the rate does at every positive time: one
direction is the fundamental theorem of calculus (the derivative of the zero function), the other
the vanishing of the integrand. -/
theorem forall_driftPath_eq_zero_iff {b : ℝ≥0 → Ω → ℝ} {ω : Ω} (hb : Continuous fun s ↦ b s ω) :
    (∀ t, driftPath b t ω = 0) ↔ ∀ s, 0 < s → b s ω = 0 := by
  refine ⟨fun h s hs ↦ ?_, fun h t ↦ ?_⟩
  · have hg : Continuous fun x : ℝ ↦ b x.toNNReal ω := hb.comp continuous_real_toNNReal
    have hF (y : ℝ) (hy : 0 < y) : ∫ x in (0 : ℝ)..y, b x.toNNReal ω = 0 := by
      have := h y.toNNReal
      rwa [driftPath, ItoIntegralProcessGeneral.timeMeasure_Ioc_eq_interval,
        Real.coe_toNNReal _ hy.le] at this
    have hx : HasDerivAt (fun y ↦ ∫ x in (0 : ℝ)..y, b x.toNNReal ω) (b (s : ℝ).toNNReal ω) s :=
      (hg.integral_hasStrictDerivAt 0 s).hasDerivAt
    have hev : (fun y ↦ ∫ x in (0 : ℝ)..y, b x.toNNReal ω) =ᶠ[𝓝 (s : ℝ)] fun _ ↦ 0 :=
      Filter.eventually_of_mem (Ioi_mem_nhds (show (0 : ℝ) < s from mod_cast hs))
        fun y hy ↦ hF y hy
    simpa using hx.unique ((hasDerivAt_const (s : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev)
  · exact (setIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ (0 : ℝ))
      fun s hs ↦ h s hs.1).trans (by simp)

variable {𝓕 : Filtration ℝ≥0 mΩ} {X M a : ℝ≥0 → Ω → ℝ}

/-- **A continuous process is a local martingale (up to its initial value) iff its drift
vanishes.** Let `M` be an adapted continuous local martingale starting at `0` and `a` a rate whose
paths are almost surely continuous. If `X_t = X₀ + ∫₀ᵗ a_s ds + M_t` almost surely for all `t`,
with `X` adapted and with continuous paths, then `X − X₀` is a local martingale if and only if,
almost surely, `a_s = 0` for every `s > 0`.

*If*: the drift path vanishes (`forall_driftPath_eq_zero_iff`), so `X − X₀` is indistinguishable
from `M`. *Only if*: `(X − X₀) − M` is a local martingale (`isLocalMartingale_sub`), continuous,
adapted, starting at `0`, and indistinguishable from the drift path, which has locally bounded
variation (`locallyBoundedVariationOn_driftPath`); it vanishes by
`ae_forall_eq_zero_of_isLocalMartingale_of_ae_locallyBoundedVariation`, so does the drift path, and
so does `a`. The filtration is `P`-complete; the rate is not assumed adapted or measurable beyond
continuity of its paths. -/
theorem isLocalMartingale_iff_drift_eq_zero [IsProbabilityMeasure P] [𝓕.IsComplete P]
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, Continuous fun t ↦ X t ω)
    (hM : IsLocalMartingale M 𝓕 P) (hMa : StronglyAdapted 𝓕 M)
    (hMc : ∀ ω, Continuous fun t ↦ M t ω) (hM0 : ∀ ω, M 0 ω = 0)
    (ha : ∀ᵐ ω ∂P, Continuous fun s ↦ a s ω)
    (hdec : ∀ᵐ ω ∂P, ∀ t, X t ω = X 0 ω + driftPath a t ω + M t ω) :
    IsLocalMartingale (fun t ω ↦ X t ω - X 0 ω) 𝓕 P ↔ ∀ᵐ ω ∂P, ∀ s, 0 < s → a s ω = 0 := by
  have hYa : StronglyAdapted 𝓕 fun t ω ↦ X t ω - X 0 ω := fun t ↦
    (hX t).sub ((hX 0).mono (𝓕.mono zero_le))
  have hYc (ω : Ω) : Continuous fun t ↦ X t ω - X 0 ω := (hXc ω).sub continuous_const
  constructor
  · intro hY
    have hD := ae_forall_eq_zero_of_isLocalMartingale_of_ae_locallyBoundedVariation
      (isLocalMartingale_sub hY hM) (fun t ↦ (hYa t).sub (hMa t))
      (fun ω ↦ (hYc ω).sub (hMc ω))
      (by
        filter_upwards [ha, hdec] with ω h1 h2
        have : (fun t ↦ X t ω - X 0 ω - M t ω) = fun t ↦ driftPath a t ω :=
          funext fun t ↦ by linarith [h2 t]
        rw [this]
        exact locallyBoundedVariationOn_driftPath h1)
      fun ω ↦ by simp [hM0 ω]
    filter_upwards [hD, ha, hdec] with ω h1 h2 h3
    exact (forall_driftPath_eq_zero_iff h2).1 fun t ↦ by linarith [h1 t, h3 t]
  · intro h
    refine isLocalMartingale_congr_ae hM hYa (fun ω ↦ (hYc ω).isCadlag) ?_
    change ∀ᵐ ω ∂P, ∀ t, M t ω = X t ω - X 0 ω
    filter_upwards [h, ha, hdec] with ω h1 h2 h3 t
    have h0 := (forall_driftPath_eq_zero_iff h2).2 h1 t
    linarith [h3 t]

end DriftUniqueness

end MathFin
