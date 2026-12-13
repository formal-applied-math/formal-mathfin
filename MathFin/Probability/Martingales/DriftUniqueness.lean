/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFin.Probability.Martingales.DriftPath
public import MathFin.Probability.Martingales.FiniteVariationLocalMartingale

/-!
# A drift plus a continuous local martingale is a local martingale iff the drift vanishes

The drift integral `t ↦ ∫₀ᵗ a_s ds` of a rate `a` with continuous paths is continuous and of
locally bounded variation (the difference of the integrals of `a⁺` and `a⁻`, each monotone).
By the uniqueness of the semimartingale decomposition
(`FiniteVariationLocalMartingale`), for a process `X = X₀ + ∫₀ᵗ a ds + M` on a `P`-complete
filtration, with `M` a continuous local martingale from `0`, `X − X₀` is a local martingale exactly
when the drift vanishes. The martingale `M` is abstract here (see Scope). This is the
martingale-iff-zero-drift core of the Heath–Jarrow–Morton drift condition: there `X` is a
discounted bond price and `a` its drift.

## Main results

* `forall_le_driftPath_eq_zero_iff`, `forall_driftPath_eq_zero_iff`: for a rate with continuous
  path, the drift path vanishes at all times up to a horizon `T` (all times) iff the rate vanishes
  on `(0, T]` (on `(0, ∞)`): the fundamental theorem of calculus.
* `locallyBoundedVariationOn_driftPath`, `locallyBoundedVariationOn_driftPath_comp`: the drift path
  of a rate with continuous path has locally bounded variation, also read through a monotone clock
  such as `t ↦ min t T`.
* `isLocalMartingale_iff_drift_eq_zero`: **`X − X₀` is a local martingale iff the drift rate
  vanishes**, for `X = X₀ + ∫₀ ᵗa ds + M` almost surely at all times, `M` an adapted continuous
  local martingale starting at `0`, `a` almost surely continuous, on a `P`-complete filtration.
* `isLocalMartingale_iff_drift_eq_zero_of_horizon`: the same for a drift frozen at a horizon `T`,
  `X = X₀ + ∫₀^{t ∧ T} a ds + M` on every path, `a` continuous on every path, with no completeness
  of the filtration: the form the Itô process of `localItoProcess` takes
  (`ItoFormulaAdapted.isLocalMartingale_localItoProcess_iff_drift_eq_zero`).
* `ae_forall_Ioc_eq_zero_iff_ae_prod`: for a jointly measurable rate, vanishing on `(0, T]` almost
  surely is `ds ⊗ dP`-almost-everywhere vanishing on `(0, T] × Ω` (Fubini).

## Scope

The rate `a` is a function of `(s, ω)` with *continuous paths in `s`*, which is the setting of the
library's Itô processes (`localItoProcess`, `hb_cont`). The vanishing of the drift is stated
pathwise, `a s ω = 0` for every `s > 0`, almost surely. Both iff theorems are *abstract* in the
martingale `M`; the first needs a `P`-complete filtration (the exceptional paths of an almost sure
decomposition must belong to `𝓕 0`), the second takes the decomposition on every path and needs no
completeness, which is what the null-augmented Brownian filtration allows (it is complete only for
the measurable null sets). Their instance at `localItoProcess` is
`ItoFormulaAdapted.isLocalMartingale_localItoProcess_iff_drift_eq_zero`.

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

/-- The integral over `(0, t]` of a continuous nonnegative function is monotone in `t`. -/
theorem monotone_setIntegral_Ioc {f : ℝ≥0 → ℝ} (hf : Continuous f) (h0 : ∀ s, 0 ≤ f s) :
    Monotone fun t : ℝ≥0 ↦ ∫ s in Ioc 0 t, f s ∂timeMeasure :=
  fun _ t hst ↦ setIntegral_mono_set hf.integrableOn_Ioc (ae_of_all _ h0)
    (ae_of_all _ fun _ hx ↦ Ioc_subset_Ioc_right hst hx)

/-- **The drift path of a rate with continuous path has locally bounded variation, also read
through a monotone clock `τ`**: it is the difference of the integrals of the positive and the
negative part of the rate, each monotone in `τ t` and `τ` is monotone. The clock `t ↦ min t T`
freezes the path at a horizon `T`. -/
theorem locallyBoundedVariationOn_driftPath_comp {b : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hb : Continuous fun s ↦ b s ω) {τ : ℝ≥0 → ℝ≥0} (hτ : Monotone τ) :
    LocallyBoundedVariationOn (fun t ↦ driftPath b (τ t) ω) univ := by
  have hp : Continuous fun s ↦ max (b s ω) 0 := hb.max continuous_const
  have hm : Continuous fun s ↦ max (-b s ω) 0 := hb.neg.max continuous_const
  have hdec (t : ℝ≥0) : driftPath b (τ t) ω
      = (∫ s in Ioc 0 (τ t), max (b s ω) 0 ∂timeMeasure)
        - ∫ s in Ioc 0 (τ t), max (-b s ω) 0 ∂timeMeasure := by
    rw [driftPath, ← integral_sub hp.integrableOn_Ioc hm.integrableOn_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦
      (max_zero_sub_max_neg_zero_eq_self _).symm
  rw [funext hdec]
  exact locallyBoundedVariationOn_sub
    (((monotone_setIntegral_Ioc hp fun s ↦ le_max_right _ _).comp hτ).monotoneOn _
      |>.locallyBoundedVariationOn)
    (((monotone_setIntegral_Ioc hm fun s ↦ le_max_right _ _).comp hτ).monotoneOn _
      |>.locallyBoundedVariationOn)

/-- **The drift path of a rate with continuous path has locally bounded variation.** -/
theorem locallyBoundedVariationOn_driftPath {b : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hb : Continuous fun s ↦ b s ω) :
    LocallyBoundedVariationOn (fun t ↦ driftPath b t ω) univ :=
    locallyBoundedVariationOn_driftPath_comp hb monotone_id

/-- **A rate with continuous path has a drift path vanishing up to a horizon iff it vanishes
there.** The drift path `t ↦ ∫₀ᵗ b` vanishes at every time `t ≤ T` iff the rate vanishes on
`(0, T]`: on `(0, T)` this is the fundamental theorem of calculus (the derivative of the zero
function), at `T` continuity of the rate, and the other direction is the vanishing of the
integrand. -/
theorem forall_le_driftPath_eq_zero_iff {b : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hb : Continuous fun s ↦ b s ω) (T : ℝ≥0) :
    (∀ t ≤ T, driftPath b t ω = 0) ↔ ∀ s, 0 < s → s ≤ T → b s ω = 0 := by
  refine ⟨fun h s hs hsT ↦ ?_, fun h t ht ↦ ?_⟩
  · have hIoc : ∀ (g : ℝ≥0 → ℝ) (T : ℝ≥0), ∫ s in Set.Ioc 0 T, g s ∂timeMeasure
        = ∫ x in (0)..(T : ℝ), g (Real.toNNReal x) := fun g T => by
      have himg : ((↑) : ℝ≥0 → ℝ) '' Set.Ioc 0 T = Set.Ioc 0 (T : ℝ) := by
        ext x
        simp only [Set.mem_image, Set.mem_Ioc]
        constructor
        · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
          exact ⟨mod_cast hy1, mod_cast hy2⟩
        · rintro ⟨hx1, hx2⟩
          have hy : (Real.toNNReal x : ℝ) = x := Real.coe_toNNReal x hx1.le
          exact ⟨Real.toNNReal x, ⟨Real.toNNReal_pos.2 hx1,
            NNReal.coe_le_coe.1 (hy.trans_le hx2)⟩, hy⟩
      have hmap : Measure.map ((↑) : ℝ≥0 → ℝ) (timeMeasure.restrict (Set.Ioc 0 T))
          = volume.restrict (((↑) : ℝ≥0 → ℝ) '' Set.Ioc 0 T) := by
        rw [timeMeasure, MeasurableEmbedding.restrict_comap measurableEmbedding_nnrealCoe,
          MeasurableEmbedding.map_comap measurableEmbedding_nnrealCoe,
          Measure.restrict_restrict measurableEmbedding_nnrealCoe.measurableSet_range,
          Set.inter_eq_right.2 (Set.image_subset_range _ _)]
      calc ∫ s in Set.Ioc 0 T, g s ∂timeMeasure
          = ∫ x, g (Real.toNNReal x) ∂(timeMeasure.restrict (Set.Ioc 0 T)) :=
            integral_congr_ae (.of_forall fun x ↦ by simp only [Real.toNNReal_coe])
        _ = ∫ y, g (Real.toNNReal y) ∂(Measure.map ((↑) : ℝ≥0 → ℝ)
              (timeMeasure.restrict (Set.Ioc 0 T))) :=
            (measurableEmbedding_nnrealCoe.integral_map fun y : ℝ ↦ g (Real.toNNReal y)).symm
        _ = ∫ x in Set.Ioc 0 (T : ℝ), g (Real.toNNReal x) := by rw [hmap, himg]
        _ = ∫ x in (0)..(T : ℝ), g (Real.toNNReal x) :=
            (intervalIntegral.integral_of_le (NNReal.coe_nonneg T)).symm
    have hopen (s : ℝ≥0) (hs : 0 < s) (hsT : s < T) : b s ω = 0 := by
      have hg : Continuous fun x : ℝ ↦ b x.toNNReal ω := hb.comp continuous_real_toNNReal
      have hF (y : ℝ) (hy : 0 < y) (hyT : y < T) : ∫ x in (0 : ℝ)..y, b x.toNNReal ω = 0 := by
        have := h y.toNNReal (Real.toNNReal_le_iff_le_coe.2 hyT.le)
        rwa [driftPath, hIoc, Real.coe_toNNReal _ hy.le] at this
      have hx : HasDerivAt (fun y ↦ ∫ x in (0 : ℝ)..y, b x.toNNReal ω) (b (s : ℝ).toNNReal ω) s :=
        (hg.integral_hasStrictDerivAt 0 s).hasDerivAt
      have hev : (fun y ↦ ∫ x in (0 : ℝ)..y, b x.toNNReal ω) =ᶠ[𝓝 (s : ℝ)] fun _ ↦ 0 :=
        Filter.eventually_of_mem
          (Ioo_mem_nhds (show (0 : ℝ) < s from mod_cast hs) (show (s : ℝ) < T from mod_cast hsT))
          fun y hy ↦ hF y hy.1 hy.2
      simpa using hx.unique ((hasDerivAt_const (s : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev)
    rcases hsT.lt_or_eq with hlt | heq
    · exact hopen s hs hlt
    · have hT : 0 < T := hs.trans_le hsT
      have hmem : T ∈ closure (Ioo (0 : ℝ≥0) T) := by
        rw [closure_Ioo hT.ne]
        exact ⟨hT.le, le_rfl⟩
      rw [heq]
      exact Set.EqOn.closure (s := Ioo (0 : ℝ≥0) T) (f := fun s ↦ b s ω) (g := fun _ ↦ 0)
        (fun x hx ↦ hopen x hx.1 hx.2) hb continuous_const hmem
  · exact (setIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ (0 : ℝ))
      fun s hs ↦ h s hs.1 (hs.2.trans ht)).trans (by simp)

/-- **A rate with continuous path has vanishing drift path iff it vanishes on `(0, ∞)`.** The
drift path `t ↦ ∫₀ᵗ b` vanishes at every time iff the rate does at every positive time. -/
theorem forall_driftPath_eq_zero_iff {b : ℝ≥0 → Ω → ℝ} {ω : Ω} (hb : Continuous fun s ↦ b s ω) :
    (∀ t, driftPath b t ω = 0) ↔ ∀ s, 0 < s → b s ω = 0 :=
  ⟨fun h s hs ↦ (forall_le_driftPath_eq_zero_iff hb s).1 (fun t _ ↦ h t) s hs le_rfl,
    fun h t ↦ (forall_le_driftPath_eq_zero_iff hb t).2 (fun s hs _ ↦ h s hs) t le_rfl⟩

/-- **Vanishing on `(0, T] × Ω` is a `ds ⊗ dP`-almost-everywhere statement, for a jointly
measurable rate.** For `a` jointly measurable with almost surely continuous paths, almost surely
`a_s = 0` for every `s ∈ (0, T]` iff `a = 0` almost everywhere for the product of Lebesgue measure
on `(0, T]` with `P`: one direction is Fubini, the other the vanishing of the drift path
(`forall_le_driftPath_eq_zero_iff`). -/
theorem ae_forall_Ioc_eq_zero_iff_ae_prod [IsFiniteMeasure P] (T : ℝ≥0) {a : ℝ≥0 → Ω → ℝ}
    (hmeas : Measurable fun p : ℝ≥0 × Ω ↦ a p.1 p.2) (ha : ∀ᵐ ω ∂P, Continuous fun s ↦ a s ω) :
    (∀ᵐ ω ∂P, ∀ s, 0 < s → s ≤ T → a s ω = 0) ↔
      ∀ᵐ p ∂(timeMeasure.restrict (Ioc 0 T)).prod P, a p.1 p.2 = 0 := by
  have hset : MeasurableSet {z : ℝ≥0 × Ω | a z.1 z.2 = 0} := hmeas (measurableSet_singleton 0)
  have hcomm : (∀ᵐ s ∂timeMeasure.restrict (Ioc 0 T), ∀ᵐ ω ∂P, a s ω = 0) ↔
      ∀ᵐ ω ∂P, ∀ᵐ s ∂timeMeasure.restrict (Ioc 0 T), a s ω = 0 := Measure.ae_ae_comm hset
  refine Iff.trans ?_ (Measure.ae_prod_iff_ae_ae hset).symm
  refine Iff.trans ?_ hcomm.symm
  constructor
  · intro h
    filter_upwards [h] with ω hω
    exact (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun s hs ↦ hω s hs.1 hs.2)
  · intro h
    filter_upwards [h, ha] with ω hω hc
    refine (forall_le_driftPath_eq_zero_iff hc T).1 fun t ht ↦ ?_
    exact setIntegral_eq_zero_of_ae_eq_zero
      (((ae_restrict_iff' measurableSet_Ioc).1 hω).mono fun s hs hsI ↦
        hs ⟨hsI.1, hsI.2.trans ht⟩)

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

/-- **A process frozen at a horizon is a local martingale (up to its initial value) iff its drift
vanishes up to the horizon, with no completeness of the filtration.** Let `M` be an adapted
continuous local martingale starting at `0` and `a` a rate with every path continuous. If, for
*every* `ω` and `t`, `X_t = X₀ + ∫₀^{t ∧ T} a_s ds + M_t`, with `X` adapted and continuous, then
`X - X₀` is a local martingale if and only if, almost surely, `a_s = 0` for every `s ∈ (0, T]`.

This is `isLocalMartingale_iff_drift_eq_zero` for a drift frozen at `T`, the form of the Itô process
of `localItoProcess`, which is built on `[0, T]` only, and with the decomposition holding
everywhere instead of almost surely: then no set of exceptional paths has to belong to `𝓕 0`, so
no completeness of `𝓕` is needed. The proof is the same. *Only if*: `(X - X₀) - M` is a continuous
local martingale starting at `0`, equal to the drift path stopped at `T`, whose variation is locally
bounded (`locallyBoundedVariationOn_driftPath_comp`); it vanishes
(`ae_forall_eq_zero_of_isLocalMartingale_of_locallyBoundedVariation`), so the drift path does on
`[0, T]`, and so does the rate (`forall_le_driftPath_eq_zero_iff`). *If*: the drift path vanishes
on `[0, T]` and `X - X₀` is indistinguishable from `M`. -/
theorem isLocalMartingale_iff_drift_eq_zero_of_horizon [IsProbabilityMeasure P] (T : ℝ≥0)
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, Continuous fun t ↦ X t ω)
    (hM : IsLocalMartingale M 𝓕 P) (hMa : StronglyAdapted 𝓕 M)
    (hMc : ∀ ω, Continuous fun t ↦ M t ω) (hM0 : ∀ ω, M 0 ω = 0)
    (ha : ∀ ω, Continuous fun s ↦ a s ω)
    (hdec : ∀ ω t, X t ω = X 0 ω + driftPath a (min t T) ω + M t ω) :
    IsLocalMartingale (fun t ω ↦ X t ω - X 0 ω) 𝓕 P ↔
      ∀ᵐ ω ∂P, ∀ s, 0 < s → s ≤ T → a s ω = 0 := by
  have hYa : StronglyAdapted 𝓕 fun t ω ↦ X t ω - X 0 ω := fun t ↦
    (hX t).sub ((hX 0).mono (𝓕.mono zero_le))
  have hYc (ω : Ω) : Continuous fun t ↦ X t ω - X 0 ω := (hXc ω).sub continuous_const
  constructor
  · intro hY
    have hD := ae_forall_eq_zero_of_isLocalMartingale_of_locallyBoundedVariation
      (isLocalMartingale_sub hY hM) (fun t ↦ (hYa t).sub (hMa t))
      (fun ω ↦ (hYc ω).sub (hMc ω))
      (fun ω ↦ by
        have : (fun t ↦ X t ω - X 0 ω - M t ω) = fun t ↦ driftPath a (min t T) ω :=
          funext fun t ↦ by linarith [hdec ω t]
        rw [this]
        exact locallyBoundedVariationOn_driftPath_comp (ha ω)
          (τ := fun t ↦ min t T) fun _ _ h ↦ min_le_min h le_rfl)
      fun ω ↦ by simp [hM0 ω]
    filter_upwards [hD] with ω h1 s hs hsT
    refine (forall_le_driftPath_eq_zero_iff (ha ω) T).1 (fun t ht ↦ ?_) s hs hsT
    have h2 := h1 t
    have h3 := hdec ω t
    rw [min_eq_left ht] at h3
    linarith
  · intro h
    refine isLocalMartingale_congr_ae hM hYa (fun ω ↦ (hYc ω).isCadlag) ?_
    change ∀ᵐ ω ∂P, ∀ t, M t ω = X t ω - X 0 ω
    filter_upwards [h] with ω h1 t
    have h0 := (forall_le_driftPath_eq_zero_iff (ha ω) T).2 h1 (min t T) (min_le_right t T)
    linarith [hdec ω t]

end DriftUniqueness

end MathFin
