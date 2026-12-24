/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Reflected.ReflectedProcess
public import MathFinLib.Probability.Brownian.Reflected.ReflectedSDEBounds

/-!
# The Picard map of a reflected Lipschitz SDE

For `dX = b(X) dt + σ(X) dB + dL`, reflected at zero, the Picard map sends a predictable `L²`
process `Z` to the Skorokhod reflection of the unreflected path
`x₀ + ∫₀ᵗ b(Z) ds + ∫₀ᵗ σ(Z) dB`. The two integrals are the continuous modifications of the
library's filtered Itô layer, so the path is adapted with almost surely continuous paths; the
reflection is read through the adapted countable running maximum of `ReflectedProcess`, which is
predictable without any completeness assumption on the filtration.

The reflection is Lipschitz only in the running supremum, so the map contracts in the band energy
`∫_{(0,s]×Ω} Z²` through the running-maximum bounds of `ReflectedSDEBounds` (Doob's inequality for
the stochastic integral, Cauchy–Schwarz for the drift): with `K = 8 (T L_b² + 4 L_σ²)`,
`band(ΦX − ΦY)(s) ≤ K ∫₀ˢ band(X − Y)(u) du`.
The Volterra iteration `MathFinLib.Volterra.existsUnique_fixedPoint_of_volterra` then gives a
unique fixed point on every horizon.

## Main definitions

* `MathFinLib.ReflectedSDE.unreflected`: the path `x₀ + ∫₀ᵗ b(Z) ds + ∫₀ᵗ σ(Z) dB`.
* `MathFinLib.ReflectedSDE.reflectedPath`: its predictable reflection at zero.
* `MathFinLib.ReflectedSDE.reflectedPicardMap`: the Picard map on the predictable `L²` space.

## Main results

* `MathFinLib.ReflectedSDE.memLp_reflectedPath`: the reflected path is square integrable.
* `MathFinLib.ReflectedSDE.bandEnergy_reflectedPicardMap_sub_le`: the Volterra estimate.
* `MathFinLib.ReflectedSDE.reflectedPicardMap_exists_unique_fixedPoint`: a unique fixed point on
  every
  horizon.

## References

* [I. Karatzas and S. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  §3.6 and §5.2
* [Skorokhod, *Diffusion processes in a bounded region*][Skorokhod1961]

## Tags

reflected SDE, Skorokhod map, Picard iteration, Doob maximal inequality, MSC 60H10
-/

@[expose] public section

open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT timeMeasureT)
noncomputable section
namespace MathFinLib.ReflectedSDE
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open MathFinLib.SDEExistence MathFinLib.Volterra MathFinLib.ItoIntegralL2 MathFinLib.ItoIntegralCLM
open MathFinLib.ItoIntegralProcessGeneral MathFinLib.ItoIntegralProcessContinuousModification
open MathFinLib.FilteredIto MathFinLib.ReflectedProcess
open MathFinLib.FilteredIto.CommonContinuous
  (itoContinuousMod itoContinuousMod_isStronglyPredictable itoContinuousMod_continuousOn)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}

section ENNReal

theorem enorm_rpow_two (x : ℝ) : ‖x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (x ^ 2) := by
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg x) (by norm_num),
    Real.rpow_two, sq_abs]

theorem add_rpow_two_le (a b : ℝ≥0∞) : (a + b) ^ (2 : ℝ) ≤ 2 * (a ^ (2 : ℝ) + b ^ (2 : ℝ)) := by
  have h := ENNReal.rpow_add_le_mul_rpow_add_rpow a b (p := 2) one_le_two
  rwa [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one] at h

theorem two_mul_rpow_two (a : ℝ≥0∞) : (2 * a) ^ (2 : ℝ) = 4 * a ^ (2 : ℝ) := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.rpow_two]
  norm_num

omit [IsProbabilityMeasure μ] in
/-- The `L²` triangle inequality for the squares of two functions, one of them measurable. -/
theorem lintegral_add_rpow_two_le {f g : Ω → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, (f ω + g ω) ^ (2 : ℝ) ∂μ
      ≤ 2 * (∫⁻ ω, f ω ^ (2 : ℝ) ∂μ + ∫⁻ ω, g ω ^ (2 : ℝ) ∂μ) :=
  (lintegral_mono fun ω ↦ add_rpow_two_le (f ω) (g ω)).trans_eq <| by
    rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left (hf.pow_const _)]

end ENNReal

/-- The predictable processes of the natural filtration are measurable at each time. -/
theorem measurable_of_isStronglyPredictable (hBmeas : ∀ t, Measurable (B t)) {Y : ℝ≥0 → Ω → ℝ}
    (h : IsStronglyPredictable (natFiltration hBmeas) Y) (s : ℝ≥0) : Measurable (Y s) :=
  ((h.stronglyAdapted s).mono ((natFiltration hBmeas).le s)).measurable

/-- The Volterra rate `8 (T L_b² + 4 L_σ²)` of the reflected Picard map: the factor 4 of the
Skorokhod map and Doob's inequality, and the factor 2 of `(a + b)² ≤ 2 (a² + b²)`, twice. -/
def reflectedRate (T Lb Lσ : ℝ≥0) : ℝ := 8 * ((T : ℝ) * (Lb : ℝ) ^ 2 + 4 * (Lσ : ℝ) ^ 2)

theorem reflectedRate_nonneg (T Lb Lσ : ℝ≥0) : 0 ≤ reflectedRate T Lb Lσ := by
  unfold reflectedRate; positivity

section Unreflected

variable (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t)) {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0}
  (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) (x₀ : ℝ)

/-- **The unreflected path of `Z`**: `x₀ + ∫₀ᵗ b(Z) ds + ∫₀ᵗ σ(Z) dB`, with both integrals taken as
the continuous modifications. -/
def unreflected (Z : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))) (t : ℝ≥0) (ω : Ω) :
    ℝ :=
  x₀ + driftContinuousMod T hBmeas (lipComp T hBmeas b Lb hb Z) t ω
    + itoContinuousMod T hBmeas (lipComp T hBmeas σ Lσ hσ Z) t ω

variable (hB : IsPreBrownianReal B μ) (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω)
  (Z : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)))

include hB hBcont

theorem isStronglyPredictable_unreflected :
    IsStronglyPredictable (natFiltration hBmeas) (unreflected T hBmeas hb hσ x₀ Z) :=
  (stronglyMeasurable_const.add (driftContinuousMod_isStronglyPredictable T hBmeas _)).add
    (itoContinuousMod_isStronglyPredictable (hB.isFilteredPreBrownian hBmeas) T hBmeas hBcont _)

theorem ae_continuousOn_unreflected :
    ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ unreflected T hBmeas hb hσ x₀ Z t ω) (Set.Icc 0 T) := by
  filter_upwards [driftContinuousMod_continuousOn T hBmeas (lipComp T hBmeas b Lb hb Z),
    itoContinuousMod_continuousOn (hB.isFilteredPreBrownian hBmeas) T hBmeas hBcont
      (lipComp T hBmeas σ Lσ hσ Z)] with ω hd hi
  exact (continuousOn_const.add hd).add hi

/-- **The predictable reflection of the unreflected path** of `Z` at zero: a predictable process
equal, for almost every `ω` and all `t ≤ T` at once, to `U_t + sup_{s ≤ t} (−U_s)⁺`. -/
def reflectedPath : ℝ≥0 → Ω → ℝ :=
  (exists_predictable_reflection
    (isStronglyPredictable_unreflected T hBmeas hb hσ x₀ hB hBcont Z).stronglyAdapted T
    (ae_continuousOn_unreflected T hBmeas hb hσ x₀ hB hBcont Z)).choose

theorem isStronglyPredictable_reflectedPath :
    IsStronglyPredictable (natFiltration hBmeas) (reflectedPath T hBmeas hb hσ x₀ hB hBcont Z) :=
  (exists_predictable_reflection
    (isStronglyPredictable_unreflected T hBmeas hb hσ x₀ hB hBcont Z).stronglyAdapted T
    (ae_continuousOn_unreflected T hBmeas hb hσ x₀ hB hBcont Z)).choose_spec.1

theorem ae_reflectedPath_eq :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, reflectedPath T hBmeas hb hσ x₀ hB hBcont Z t ω
      = unreflected T hBmeas hb hσ x₀ Z t ω
        + runMax (fun s ↦ unreflected T hBmeas hb hσ x₀ Z s ω) t :=
  (exists_predictable_reflection
    (isStronglyPredictable_unreflected T hBmeas hb hσ x₀ hB hBcont Z).stronglyAdapted T
    (ae_continuousOn_unreflected T hBmeas hb hσ x₀ hB hBcont Z)).choose_spec.2

end Unreflected

section Estimates

variable (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t)) {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0}
  (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) (x₀ : ℝ)
  (hB : IsPreBrownianReal B μ) (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω)

include hB hBcont

omit hB hBcont in
/-- The grid running maximum of the drift in `L²`. -/
theorem lintegral_gridSup_drift_sq_le
    (G : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))) {u : ℝ≥0} (hu : u ≤ T) :
    ∫⁻ ω, (gridSup (fun s ↦ driftContinuousMod T hBmeas G s ω) u) ^ (2 : ℝ) ∂μ
      ≤ ENNReal.ofReal ((u : ℝ) * bandEnergy T u hBmeas G) :=
  (lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow (gridSup_le_iSup _ _) (by norm_num)).trans
    (lintegral_iSup_drift_sq_le T hBmeas G hu)

/-- The grid running maximum of the Itô integral in `L²`. -/
theorem lintegral_gridSup_ito_sq_le
    (H : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))) {u : ℝ≥0} (hu : u ≤ T) :
    ∫⁻ ω, (gridSup (fun s ↦ itoContinuousMod T hBmeas H s ω) u) ^ (2 : ℝ) ∂μ
      ≤ 4 * ENNReal.ofReal (bandEnergy T u hBmeas H) :=
  (lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow (gridSup_le_iSup _ _) (by norm_num)).trans
    (lintegral_iSup_ito_sq_le T hBmeas hB hBcont H hu)

theorem lintegral_gridSup_unreflected_lt_top
    (Z : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))) :
    ∫⁻ ω, (gridSup (fun s ↦ unreflected T hBmeas hb hσ x₀ Z s ω) T) ^ (2 : ℝ) ∂μ < ⊤ := by
  set G := lipComp T hBmeas b Lb hb Z
  set H := lipComp T hBmeas σ Lσ hσ Z
  have hD : Measurable fun ω ↦ gridSup (fun s ↦ driftContinuousMod T hBmeas G s ω) T :=
    measurable_gridSup (measurable_of_isStronglyPredictable hBmeas
      (driftContinuousMod_isStronglyPredictable T hBmeas G)) T
  have hdrift := lintegral_gridSup_drift_sq_le T hBmeas G (le_refl T)
  have hito := lintegral_gridSup_ito_sq_le T hBmeas hB hBcont H (le_refl T)
  have hc : ∫⁻ _ : Ω, ‖x₀‖ₑ ^ (2 : ℝ) ∂μ < ⊤ := by
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) enorm_ne_top
  calc ∫⁻ ω, (gridSup (fun s ↦ unreflected T hBmeas hb hσ x₀ Z s ω) T) ^ (2 : ℝ) ∂μ
      ≤ ∫⁻ ω, ((‖x₀‖ₑ + gridSup (fun s ↦ driftContinuousMod T hBmeas G s ω) T)
          + gridSup (fun s ↦ itoContinuousMod T hBmeas H s ω) T) ^ (2 : ℝ) ∂μ := by
        refine lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow ?_ (by norm_num)
        exact (gridSup_add_le (fun s ↦ x₀ + driftContinuousMod T hBmeas G s ω)
            (fun s ↦ itoContinuousMod T hBmeas H s ω) T).trans
          (add_le_add ((gridSup_add_le (fun _ ↦ x₀)
            (fun s ↦ driftContinuousMod T hBmeas G s ω) T).trans
            (add_le_add (gridSup_const_le _ _) le_rfl)) le_rfl)
    _ ≤ _ := lintegral_add_rpow_two_le (measurable_const.add hD)
    _ < ⊤ := by
      refine ENNReal.mul_lt_top ENNReal.ofNat_lt_top (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
      · refine lt_of_le_of_lt (lintegral_add_rpow_two_le (measurable_const (a := ‖x₀‖ₑ))) ?_
        exact ENNReal.mul_lt_top ENNReal.ofNat_lt_top (ENNReal.add_lt_top.2
          ⟨hc, lt_of_le_of_lt hdrift ENNReal.ofReal_lt_top⟩)
      · exact lt_of_le_of_lt hito (ENNReal.mul_lt_top ENNReal.ofNat_lt_top ENNReal.ofReal_lt_top)

/-- **The reflected path is square integrable** for the predictable measure: it is dominated, for
almost every `ω` and all `t ≤ T`, by twice the running supremum of the unreflected path, which is in
`L²(μ)` by the drift and Doob bounds. -/
theorem memLp_reflectedPath (Z : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))) :
    MemLp (Function.uncurry (reflectedPath T hBmeas hb hσ x₀ hB hBcont Z)) 2
      (trimMeasureT (μ := μ) T (natFiltration hBmeas)) := by
  have hpred := isStronglyPredictable_reflectedPath T hBmeas hb hσ x₀ hB hBcont Z
  set U := unreflected T hBmeas hb hσ x₀ Z
  set M : Ω → ℝ≥0∞ := fun ω ↦ gridSup (fun s ↦ U s ω) T with hM
  have hMmeas : Measurable M := measurable_gridSup (measurable_of_isStronglyPredictable hBmeas
    (isStronglyPredictable_unreflected T hBmeas hb hσ x₀ hB hBcont Z)) T
  have hMfin : ∫⁻ ω, M ω ^ (2 : ℝ) ∂μ < ⊤ :=
    lintegral_gridSup_unreflected_lt_top T hBmeas hb hσ x₀ hB hBcont Z
  have hae : ∀ᵐ ω ∂μ, ∀ t ≤ T,
      ‖reflectedPath T hBmeas hb hσ x₀ hB hBcont Z t ω‖ₑ ≤ 2 * M ω := by
    filter_upwards [ae_reflectedPath_eq T hBmeas hb hσ x₀ hB hBcont Z,
      ae_continuousOn_unreflected T hBmeas hb hσ x₀ hB hBcont Z] with ω hW hc t ht
    rw [hW t ht]
    have h := reflectedProc_enorm_le hc (continuousOn_const (c := (0 : ℝ))) ht
    simp only [runMax_zero, add_zero, sub_zero] at h
    refine h.trans (mul_le_mul' le_rfl ?_)
    calc ⨆ s ≤ t, ‖U s ω‖ₑ ≤ ⨆ s ≤ T, ‖U s ω‖ₑ := biSup_mono fun s hs ↦ hs.trans ht
      _ = M ω := iSup_enorm_eq_gridSup hc le_rfl
  have hsub : ∀ᵐ t ∂(timeMeasureT T), t ≤ T := by
    rw [timeMeasureT]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using ht.2
  rw [memLp_iff, show trimMeasureT (μ := μ) T (natFiltration hBmeas)
        = ((timeMeasureT T).prod μ).trim (natFiltration hBmeas).predictable_le_prod from rfl,
      eLpNorm_trim _ hpred,
      eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
        (hpred.mono (natFiltration hBmeas).predictable_le_prod).aestronglyMeasurable]
  have hprod : ∀ᵐ z ∂((timeMeasureT T).prod μ),
      ‖Function.uncurry (reflectedPath T hBmeas hb hσ x₀ hB hBcont Z) z‖ₑ
          ^ (2 : ℝ≥0∞).toReal ≤ 4 * M z.2 ^ (2 : ℝ) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hae,
      Measure.quasiMeasurePreserving_fst.ae hsub] with z h1 h2
    rw [ENNReal.toReal_ofNat, ← two_mul_rpow_two]
    exact ENNReal.rpow_le_rpow (h1 z.1 h2) (by norm_num)
  refine lt_of_le_of_lt (lintegral_mono_ae hprod) ?_
  have hm : Measurable fun z : ℝ≥0 × Ω ↦ M z.2 ^ (2 : ℝ) :=
    (hMmeas.pow_const _).comp measurable_snd
  rw [lintegral_const_mul' 4 _ (by simp), lintegral_prod _ hm.aemeasurable]
  simp only [lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofNat_lt_top
    (ENNReal.mul_lt_top hMfin (measure_lt_top _ _))

/-- **The reflected Picard map** on the predictable `L²` space: the class of the predictable
reflection of the unreflected path of `Z`. -/
def reflectedPicardMap
    (Z : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))) :
    Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)) :=
  (memLp_reflectedPath T hBmeas hb hσ x₀ hB hBcont Z).toLp _

/-- The slice estimate: at a time `t ≤ T`, the `L²(μ)` distance of two reflected paths is at most
`K` times the band energy of the difference of the inputs, with `K = 8 (T L_b² + 4 L_σ²)`. -/
theorem lintegral_enorm_reflectedPath_sub_sq_le
    (Z Z' : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))) {t : ℝ≥0} (ht : t ≤ T) :
    ∫⁻ ω, ‖reflectedPath T hBmeas hb hσ x₀ hB hBcont Z t ω
        - reflectedPath T hBmeas hb hσ x₀ hB hBcont Z' t ω‖ₑ ^ (2 : ℝ) ∂μ
      ≤ ENNReal.ofReal (reflectedRate T Lb Lσ * bandEnergy T t hBmeas (Z - Z')) := by
  have hdsub := driftContinuousMod_sub_ae T hBmeas (lipComp T hBmeas b Lb hb Z)
    (lipComp T hBmeas b Lb hb Z')
  have hisub := itoContinuousMod_sub_ae T hBmeas hB hBcont (lipComp T hBmeas σ Lσ hσ Z)
    (lipComp T hBmeas σ Lσ hσ Z')
  have hbG := bandEnergy_lipComp_sub_le T t hBmeas hb Z Z'
  have hbH := bandEnergy_lipComp_sub_le T t hBmeas hσ Z Z'
  set Gd := lipComp T hBmeas b Lb hb Z - lipComp T hBmeas b Lb hb Z' with hGd
  set Hd := lipComp T hBmeas σ Lσ hσ Z - lipComp T hBmeas σ Lσ hσ Z' with hHd
  have hDm : ∀ s, Measurable (driftContinuousMod T hBmeas Gd s) :=
    measurable_of_isStronglyPredictable hBmeas
      (driftContinuousMod_isStronglyPredictable T hBmeas Gd)
  have hIm : ∀ s, Measurable (itoContinuousMod T hBmeas Hd s) :=
    measurable_of_isStronglyPredictable hBmeas (itoContinuousMod_isStronglyPredictable
      (hB.isFilteredPreBrownian hBmeas) T hBmeas hBcont Hd)
  have hpt : ∀ᵐ ω ∂μ, ‖reflectedPath T hBmeas hb hσ x₀ hB hBcont Z t ω
        - reflectedPath T hBmeas hb hσ x₀ hB hBcont Z' t ω‖ₑ
      ≤ 2 * (gridSup (fun s ↦ driftContinuousMod T hBmeas Gd s ω) t
        + gridSup (fun s ↦ itoContinuousMod T hBmeas Hd s ω) t) := by
    filter_upwards [ae_reflectedPath_eq T hBmeas hb hσ x₀ hB hBcont Z,
      ae_reflectedPath_eq T hBmeas hb hσ x₀ hB hBcont Z',
      ae_continuousOn_unreflected T hBmeas hb hσ x₀ hB hBcont Z,
      ae_continuousOn_unreflected T hBmeas hb hσ x₀ hB hBcont Z', hdsub, hisub,
      driftContinuousMod_continuousOn T hBmeas Gd,
      itoContinuousMod_continuousOn (hB.isFilteredPreBrownian hBmeas) T hBmeas hBcont Hd]
      with ω hW hW' hc hc' hd hi hdc hic
    rw [hW t ht, hW' t ht]
    refine (reflectedProc_enorm_le hc hc' ht).trans (mul_le_mul' le_rfl ?_)
    calc ⨆ s ≤ t, ‖unreflected T hBmeas hb hσ x₀ Z s ω - unreflected T hBmeas hb hσ x₀ Z' s ω‖ₑ
        ≤ ⨆ s ≤ t, (‖driftContinuousMod T hBmeas Gd s ω‖ₑ
            + ‖itoContinuousMod T hBmeas Hd s ω‖ₑ) := by
          refine iSup₂_mono fun s hs ↦ ?_
          have e : unreflected T hBmeas hb hσ x₀ Z s ω - unreflected T hBmeas hb hσ x₀ Z' s ω
              = driftContinuousMod T hBmeas Gd s ω + itoContinuousMod T hBmeas Hd s ω := by
            simp only [unreflected]
            rw [hd s (hs.trans ht), hi s (hs.trans ht)]
            ring
          rw [e]
          exact enorm_add_le _ _
      _ ≤ (⨆ s ≤ t, ‖driftContinuousMod T hBmeas Gd s ω‖ₑ)
            + ⨆ s ≤ t, ‖itoContinuousMod T hBmeas Hd s ω‖ₑ :=
          iSup₂_le fun s hs ↦ add_le_add
            (le_iSup₂ (f := fun s (_ : s ≤ t) ↦ ‖driftContinuousMod T hBmeas Gd s ω‖ₑ) s hs)
            (le_iSup₂ (f := fun s (_ : s ≤ t) ↦ ‖itoContinuousMod T hBmeas Hd s ω‖ₑ) s hs)
      _ = _ := congrArg₂ (· + ·) (iSup_enorm_eq_gridSup hdc ht) (iSup_enorm_eq_gridSup hic ht)
  have hband := bandEnergy_nonneg T t hBmeas (Z - Z')
  have hbG0 := bandEnergy_nonneg T t hBmeas Gd
  have hbH0 := bandEnergy_nonneg T t hBmeas Hd
  have htT : (t : ℝ) ≤ T := by exact_mod_cast ht
  calc ∫⁻ ω, ‖reflectedPath T hBmeas hb hσ x₀ hB hBcont Z t ω
        - reflectedPath T hBmeas hb hσ x₀ hB hBcont Z' t ω‖ₑ ^ (2 : ℝ) ∂μ
      ≤ ∫⁻ ω, (2 * (gridSup (fun s ↦ driftContinuousMod T hBmeas Gd s ω) t
          + gridSup (fun s ↦ itoContinuousMod T hBmeas Hd s ω) t)) ^ (2 : ℝ) ∂μ :=
        lintegral_mono_ae (hpt.mono fun ω h ↦ ENNReal.rpow_le_rpow h (by norm_num))
    _ = 4 * ∫⁻ ω, (gridSup (fun s ↦ driftContinuousMod T hBmeas Gd s ω) t
          + gridSup (fun s ↦ itoContinuousMod T hBmeas Hd s ω) t) ^ (2 : ℝ) ∂μ := by
        simp_rw [two_mul_rpow_two]
        exact lintegral_const_mul' _ _ (by simp)
    _ ≤ 4 * (2 * (∫⁻ ω, (gridSup (fun s ↦ driftContinuousMod T hBmeas Gd s ω) t) ^ (2 : ℝ) ∂μ
          + ∫⁻ ω, (gridSup (fun s ↦ itoContinuousMod T hBmeas Hd s ω) t) ^ (2 : ℝ) ∂μ)) :=
        mul_le_mul' le_rfl (lintegral_add_rpow_two_le (measurable_gridSup hDm t))
    _ ≤ 4 * (2 * (ENNReal.ofReal ((t : ℝ) * bandEnergy T t hBmeas Gd)
          + 4 * ENNReal.ofReal (bandEnergy T t hBmeas Hd))) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl (add_le_add
          (lintegral_gridSup_drift_sq_le T hBmeas Gd ht)
          (lintegral_gridSup_ito_sq_le T hBmeas hB hBcont Hd ht)))
    _ = ENNReal.ofReal
          (8 * ((t : ℝ) * bandEnergy T t hBmeas Gd) + 32 * bandEnergy T t hBmeas Hd) := by
        rw [show (8 : ℝ) * ((t : ℝ) * bandEnergy T t hBmeas Gd) + 32 * bandEnergy T t hBmeas Hd
            = 4 * (2 * ((t : ℝ) * bandEnergy T t hBmeas Gd + 4 * bandEnergy T t hBmeas Hd))
            by ring, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ENNReal.ofReal_add (mul_nonneg t.coe_nonneg hbG0) (by positivity),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
        norm_num
    _ ≤ ENNReal.ofReal (reflectedRate T Lb Lσ * bandEnergy T t hBmeas (Z - Z')) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : (t : ℝ) * bandEnergy T t hBmeas Gd
            ≤ T * ((Lb : ℝ) ^ 2 * bandEnergy T t hBmeas (Z - Z')) :=
          (mul_le_mul_of_nonneg_right htT hbG0).trans
            (mul_le_mul_of_nonneg_left hbG T.coe_nonneg)
        unfold reflectedRate
        nlinarith [h1, hbH]

/-- The slice estimate on the real line: `𝔼 (W_t − W'_t)² ≤ K · band(Z − Z')(t)`. -/
theorem integral_sq_reflectedPath_sub_le
    (Z Z' : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))) {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, (reflectedPath T hBmeas hb hσ x₀ hB hBcont Z t ω
        - reflectedPath T hBmeas hb hσ x₀ hB hBcont Z' t ω) ^ 2 ∂μ
      ≤ reflectedRate T Lb Lσ * bandEnergy T t hBmeas (Z - Z') := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ (reflectedPath T hBmeas hb hσ x₀ hB hBcont Z t ω
      - reflectedPath T hBmeas hb hσ x₀ hB hBcont Z' t ω) ^ 2) μ :=
    (((measurable_of_isStronglyPredictable hBmeas
        (isStronglyPredictable_reflectedPath T hBmeas hb hσ x₀ hB hBcont Z) t).sub
      (measurable_of_isStronglyPredictable hBmeas
        (isStronglyPredictable_reflectedPath T hBmeas hb hσ x₀ hB hBcont Z') t)).pow_const
      2).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hmeas]
  have h := lintegral_enorm_reflectedPath_sub_sq_le T hBmeas hb hσ x₀ hB hBcont Z Z' ht
  simp_rw [enorm_rpow_two] at h
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (reflectedRate_nonneg T Lb Lσ)
      (bandEnergy_nonneg T t hBmeas _)))

/-- **The reflected Picard map is a Volterra operator on band energies.** For `s ≤ T`,
`band(ΦX − ΦY)(s) ≤ K ∫₀ˢ band(X − Y)(u) du` with `K = 8 (T L_b² + 4 L_σ²)`. -/
theorem bandEnergy_reflectedPicardMap_sub_le
    (X Y : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))) {s : ℝ≥0} (hsT : s ≤ T) :
    bandEnergy T s hBmeas (reflectedPicardMap T hBmeas hb hσ x₀ hB hBcont X
        - reflectedPicardMap T hBmeas hb hσ x₀ hB hBcont Y)
      ≤ reflectedRate T Lb Lσ *
        ∫ u in Set.Ioc (0 : ℝ≥0) s, bandEnergy T u hBmeas (X - Y) ∂timeMeasure := by
  have hf : StronglyMeasurable[(natFiltration (mΩ := mΩ) hBmeas).predictable]
      (fun z : ℝ≥0 × Ω ↦ reflectedPath T hBmeas hb hσ x₀ hB hBcont X z.1 z.2
        - reflectedPath T hBmeas hb hσ x₀ hB hBcont Y z.1 z.2) :=
    (isStronglyPredictable_reflectedPath T hBmeas hb hσ x₀ hB hBcont X).sub
      (isStronglyPredictable_reflectedPath T hBmeas hb hσ x₀ hB hBcont Y)
  have hZf : ⇑(reflectedPicardMap T hBmeas hb hσ x₀ hB hBcont X
        - reflectedPicardMap T hBmeas hb hσ x₀ hB hBcont Y)
      =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)]
        fun z ↦ reflectedPath T hBmeas hb hσ x₀ hB hBcont X z.1 z.2
          - reflectedPath T hBmeas hb hσ x₀ hB hBcont Y z.1 z.2 := by
    filter_upwards [Lp.coeFn_sub (reflectedPicardMap T hBmeas hb hσ x₀ hB hBcont X)
        (reflectedPicardMap T hBmeas hb hσ x₀ hB hBcont Y),
      (memLp_reflectedPath T hBmeas hb hσ x₀ hB hBcont X).coeFn_toLp,
      (memLp_reflectedPath T hBmeas hb hσ x₀ hB hBcont Y).coeFn_toLp] with z h1 h2 h3
    rw [h1, Pi.sub_apply]
    exact congrArg₂ (· - ·) h2 h3
  rw [bandEnergy_eq_slices T hBmeas hf hZf hsT, ← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun t ↦ integral_nonneg fun ω ↦ sq_nonneg _)
    ((integrable_bandEnergy T hBmeas (X - Y) s).const_mul _)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
      integral_sq_reflectedPath_sub_le T hBmeas hb hσ x₀ hB hBcont X Y (ht.2.trans hsT))

/-- **A unique reflected Picard fixed point on every horizon.** For Lipschitz `b`, `σ`, any
horizon `T` and any initial value `x₀`, the reflected Picard map has exactly one fixed point in
the predictable `L²` space, by the Volterra iteration. -/
theorem reflectedPicardMap_exists_unique_fixedPoint :
    ∃! Z, reflectedPicardMap T hBmeas hb hσ x₀ hB hBcont Z = Z :=
  existsUnique_fixedPoint_of_volterra (reflectedPicardMap T hBmeas hb hσ x₀ hB hBcont)
    (bandEnergy T · hBmeas) T (reflectedRate T Lb Lσ) (reflectedRate_nonneg T Lb Lσ)
    (fun s z _ ↦ bandEnergy_le_norm_sq T s hBmeas z) (fun z ↦ (norm_sq_eq_bandEnergy T hBmeas z).le)
    (fun z s ↦ integrable_bandEnergy T hBmeas z s)
    (fun X Y s hsT ↦ bandEnergy_reflectedPicardMap_sub_le T hBmeas hb hσ x₀ hB hBcont X Y hsT)

end Estimates

end MathFinLib.ReflectedSDE
