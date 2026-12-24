/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonHorizon
public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonMixed
public import MathFinLib.Probability.Brownian.Ito.Filtered.FiniteMeanEnergy
public import MathFinLib.Probability.Analysis.FiniteMeasureCauchySchwarz

/-!
# Mean and second moment of Itô processes

**Square integrable integrands.** Let `w_t = c + ∫₀ᵗ α ds + Σ_j ∫₀ᵗ γ_j dB^j` with a constant `c`
and with `α` and `γ_j` square integrable in time and probability. Then
`E w_t² = c² + ∫₀ᵗ E[2 w_s α_s + Σ_j γ_j(s)²] ds`.

No Itô formula is used. Write `A` for the drift part and `N` for the stochastic part.

* `E N_t = 0` and `E N_t² = ∫₀ᵗ Σ_j E γ_j² ds` by the isometry; different `j` are orthogonal.
* `A_t² = 2 ∫₀ᵗ A_s α_s ds` on each path, by Fubini on the square `(0, t]²`.
* `E[A_t N_t] = ∫₀ᵗ E[α_s N_t] ds = ∫₀ᵗ E[α_s N_s] ds`, because `α_s` is known at time `s` and
  `N` is a martingale.

**Pathwise square integrable integrands.** Without a moment of the integrands the integral has no
moments in general. The file stops a finite family of such integrals, driven by the members of one
Brownian family, at a common time at which every energy is still bounded, and computes the second
moment of the sum there.

## Main results

* `memLp_itoProcess`: `w_t` is square integrable.
* `integral_itoProcess`: the mean, `E w_t = c + ∫₀ᵗ E α_s ds`.
* `integral_sq_itoProcess`: the second moment. Joint measurability of `w` is not needed.
* `exists_common_energyStop`: a stopping time below the energy stops of all members of a family.
* `lintegral_sq_add_sum_localItoMod`: for a deterministic `c` and a stopping time `ρ` below the
  energy stops, `E (c + Σ_j ∫₀^ρ γ_j dB^j)² = c² + Σ_j E ∫₀^ρ γ_j² ds`.
* `lintegral_energy_stop_lt_top`: the right side is finite.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  §3.2

## Tags

Itô process, second moment, Itô isometry, localisation, Brownian family, MSC 60H05
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open MathFinLib.ItoIntegralL2 (timeMeasure sq_setIntegral_eq)
open MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonNoise
open MathFinLib.FilteredIto.LocalIto MathFinLib.FilteredIto.CommonPredictable
open MathFinLib.FilteredIto.CommonContinuous MathFinLib.FilteredIto.CommonProcessGeneral
open MathFinLib.FilteredIto.CommonIntegral MathFinLib.FilteredIto.CommonHorizon
open MathFinLib.FilteredIto.CommonStopping
open scoped ENNReal NNReal

namespace MathFinLib

section Stochastic

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype J] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

/-! ### Square integrable kernels -/

/-- Integrating against a random variable known at time `s` does not see the martingale increment
after `s`. -/
private lemma integral_mul_itoProcessCLM {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownian W ℱ P)
    {T s t : ℝ≥0} (hst : s ≤ t) (φ : Lp ℝ 2 (trimMeasureT (μ := P) T ℱ)) {f : Ω → ℝ}
    (hf : Measurable[ℱ s] f) (hf2 : MemLp f 2 P) :
    ∫ ω, f ω * itoProcessCLM hW T t φ ω ∂P = ∫ ω, f ω * itoProcessCLM hW T s φ ω ∂P := by
  have hN := Lp.memLp (itoProcessCLM hW T t φ)
  rw [← integral_condExp (ℱ.le s) (f := fun ω ↦ f ω * itoProcessCLM hW T t φ ω)]
  refine integral_congr_ae ?_
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hf.stronglyMeasurable
    (hf2.integrable_mul hN) (hN.integrable one_le_two),
    itoIntegralProcessGen_isMartingale hW T φ hst] with ω h₁ h₂
  exact h₁.trans (by rw [Pi.mul_apply, h₂])

variable {T : ℝ≥0} {c : ℝ} {α w : ℝ≥0 → Ω → ℝ} {γ : J → ℝ≥0 → Ω → ℝ}

/-- The isometry for the sum of the stochastic integrals, as an iterated integral. -/
private lemma norm_sum_itoProcessCLM_sq (hB : IsBrownianFamily B ℱ P) {t : ℝ≥0} (ht : t ≤ T)
    (hγ : ∀ j, PathwiseSquareIntegrable ℱ T (γ j))
    (hγ2 : ∀ j, MemLp (Function.uncurry (γ j)) 2 ((timeMeasureT t).prod P))
    (φ : J → Lp ℝ 2 (trimMeasureT (μ := P) T ℱ))
    (hφ : ∀ j, ⇑(φ j) =ᵐ[trimMeasureT (μ := P) T ℱ] Function.uncurry (γ j)) :
    ‖∑ j, itoProcessCLM (hB.filtered j) T t (φ j)‖ ^ 2
      = ∫ s in Ioc 0 t, ∑ j, ∫ ω, γ j s ω ^ 2 ∂P ∂timeMeasure := by
  simp_rw [← fun j ↦ itoIntegralCLMT_restrictKernel (hB.filtered j) ht
    (hB.filtered j).measurable_eval (φ j)]
  rw [hB.norm_sum_itoIntegralCLMT_sq, integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hae : ⇑(restrictKernel ht (φ j)) =ᵐ[trimMeasureT (μ := P) t ℱ] Function.uncurry (γ j) :=
      (coeFn_restrictKernel ht (φ j)).trans (ae_mono (trimMeasureT_mono ht) (hφ j))
    have hsm : StronglyMeasurable[ℱ.predictable] fun p ↦ Function.uncurry (γ j) p ^ 2 :=
      (hγ j).predictable.pow 2
    rw [lp_two_norm_sq, integral_congr_ae (hae.mono fun p hp ↦ by rw [hp]), trimMeasureT,
      ← integral_trim ℱ.predictable_le_prod hsm, integral_prod _ (hγ2 j).integrable_sq]
    rfl
  · exact fun j _ ↦ (hγ2 j).integrable_sq.integral_prod_left

/-- The sum of the stochastic integrals has mean zero. -/
private lemma integral_sum_itoProcessCLM (hB : IsBrownianFamily B ℱ P) {t : ℝ≥0} (ht : t ≤ T)
    (φ : J → Lp ℝ 2 (trimMeasureT (μ := P) T ℱ)) :
    ∫ ω, ∑ j, itoProcessCLM (hB.filtered j) T t (φ j) ω ∂P = 0 := by
  rw [integral_finsetSum _ fun j _ ↦ (Lp.memLp _).integrable one_le_two]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [← itoIntegralCLMT_restrictKernel (hB.filtered j) ht (hB.filtered j).measurable_eval,
    integral_itoIntegralCLMT]

/-! ### Mean and second moment -/

/-- The parts of the process at a fixed time: the drift and an element of `L²`. -/
private lemma ae_eq_parts (hB : IsBrownianFamily B ℱ P) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hγ : ∀ j, PathwiseSquareIntegrable ℱ T (γ j))
    (φ : J → Lp ℝ 2 (trimMeasureT (μ := P) T ℱ))
    (hφ : ∀ j, ⇑(φ j) =ᵐ[trimMeasureT (μ := P) T ℱ] Function.uncurry (γ j))
    {t : ℝ≥0} (ht : t ≤ T)
    (hw : ∀ᵐ ω ∂P, w t ω = c + ∫ s in Ioc 0 t, α s ω ∂timeMeasure
      + ∑ j, localItoMod (hB.filtered j) (hγ j) t ω) :
    ∀ᵐ ω ∂P, w t ω = c + ∫ s in Ioc 0 t, α s ω ∂timeMeasure
      + ∑ j, itoProcessCLM (hB.filtered j) T t (φ j) ω := by
  filter_upwards [hw, ae_all_iff.mpr fun j ↦ localItoMod_eq_continuousMod (hB.filtered j) (hBc j)
    (hγ j) (φ j) (hφ j), ae_all_iff.mpr fun j ↦ itoContinuousMod_modification (hB.filtered j) T
    (hB.filtered j).measurable_eval (hBc j) (φ j) ht] with ω h₁ h₂ h₃
  rw [h₁]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ (h₂ j t ht).trans (h₃ j)

/-- The drift part is jointly measurable. -/
private lemma stronglyMeasurable_drift (hα : Measurable fun p : ℝ≥0 × Ω ↦ α p.1 p.2) :
    StronglyMeasurable fun p : ℝ≥0 × Ω ↦ ∫ r in Ioc 0 p.1, α r p.2 ∂timeMeasure := by
  have hS : MeasurableSet {q : (ℝ≥0 × Ω) × ℝ≥0 | q.2 ∈ Ioc 0 q.1.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
  have hf : StronglyMeasurable (Function.uncurry fun (p : ℝ≥0 × Ω) (r : ℝ≥0) ↦
      (Ioc 0 p.1).indicator (fun r ↦ α r p.2) r) :=
    ((hα.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).indicator
      hS).stronglyMeasurable
  simpa only [integral_indicator measurableSet_Ioc] using
    hf.integral_prod_right (ν := timeMeasure)

/-- One square integrable random variable dominates the drift part at all times. -/
private lemma exists_drift_bound {t : ℝ≥0} (hαm : Measurable fun p : ℝ≥0 × Ω ↦ α p.1 p.2)
    (hα : MemLp (Function.uncurry α) 2 ((timeMeasureT t).prod P)) :
    ∃ M : Ω → ℝ, MemLp M 2 P ∧
      ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ α s ω) (Ioc 0 t) timeMeasure ∧
        ∀ s ≤ t, |∫ r in Ioc 0 s, α r ω ∂timeMeasure| ≤ M ω := by
  have hslice : ∀ᵐ ω ∂P, MemLp (fun s ↦ α s ω) 2 (timeMeasureT t) := by
    filter_upwards [hα.integrable_sq.prod_left_ae] with ω hω
    exact (memLp_two_iff_integrable_sq
      (hαm.comp measurable_prodMk_right).aestronglyMeasurable).mpr hω
  have hMm : AEStronglyMeasurable (fun ω ↦ ∫ s, |α s ω| ∂timeMeasureT t) P :=
    (hαm.stronglyMeasurable.norm.integral_prod_left' (μ := timeMeasureT t)).aestronglyMeasurable
  refine ⟨fun ω ↦ ∫ s, |α s ω| ∂timeMeasureT t, (memLp_two_iff_integrable_sq hMm).mpr ?_, ?_⟩
  · refine (hα.integrable_sq.integral_prod_right.const_mul
      ((timeMeasureT t) univ).toReal).mono' (hMm.pow 2) ?_
    filter_upwards [hslice] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h := sq_integral_le_measureReal_mul (f := fun s ↦ |α s ω|) hω.abs
    simpa only [sq_abs, Function.uncurry] using h
  · filter_upwards [hslice] with ω hω
    have hi : IntegrableOn (fun s ↦ α s ω) (Ioc 0 t) timeMeasure := hω.integrable one_le_two
    refine ⟨hi, fun s hs ↦ abs_integral_le_integral_abs.trans ?_⟩
    exact setIntegral_mono_set hi.abs (ae_of_all _ fun _ ↦ abs_nonneg _)
      (ae_of_all _ fun _ h ↦ Ioc_subset_Ioc_right hs h)

/-- An Itô process with deterministic start and square integrable integrands is square integrable
at each time. -/
theorem memLp_itoProcess (hB : IsBrownianFamily B ℱ P) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hγ : ∀ j, PathwiseSquareIntegrable ℱ T (γ j))
    (hγ2 : ∀ j, ∫⁻ ω, ∫⁻ s in Ioc 0 T, ENNReal.ofReal (γ j s ω ^ 2) ∂timeMeasure ∂P < ∞)
    (hαm : Measurable fun p : ℝ≥0 × Ω ↦ α p.1 p.2)
    (hα2 : ∫⁻ ω, ∫⁻ s in Ioc 0 T, ENNReal.ofReal (α s ω ^ 2) ∂timeMeasure ∂P < ∞)
    {t : ℝ≥0} (ht : t ≤ T)
    (hw : ∀ᵐ ω ∂P, w t ω = c + ∫ s in Ioc 0 t, α s ω ∂timeMeasure
      + ∑ j, localItoMod (hB.filtered j) (hγ j) t ω) :
    MemLp (w t) 2 P := by
  let φ (j : J) : Lp ℝ 2 (trimMeasureT (μ := P) T ℱ) :=
    (memLp_trimMeasureT_of_energy_lt_top (hγ j).predictable (hγ2 j)).toLp _
  have hφ (j : J) : ⇑(φ j) =ᵐ[trimMeasureT (μ := P) T ℱ] Function.uncurry (γ j) :=
    MemLp.coeFn_toLp _
  obtain ⟨M, hM, hMle⟩ := exists_drift_bound (t := T) hαm
    (memLp_prod_of_energy_lt_top hαm.stronglyMeasurable hα2)
  have hA : MemLp (fun ω ↦ ∫ s in Ioc 0 t, α s ω ∂timeMeasure) 2 P :=
    hM.mono' ((stronglyMeasurable_drift hαm).comp_measurable
      measurable_prodMk_left).aestronglyMeasurable (hMle.mono fun ω hω ↦ hω.2 t ht)
  refine (((memLp_const c).add hA).add (memLp_finsetSum Finset.univ fun j _ ↦
    Lp.memLp (itoProcessCLM (hB.filtered j) T t (φ j)))).ae_eq ?_
  filter_upwards [ae_eq_parts hB hBc hγ φ hφ ht hw] with ω hω
  rw [hω]
  rfl

/-- **The mean of an Itô process with deterministic initial value** is the initial value plus the
integral of the mean drift. -/
theorem integral_itoProcess (hB : IsBrownianFamily B ℱ P) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hγ : ∀ j, PathwiseSquareIntegrable ℱ T (γ j))
    (hγ2 : ∀ j, ∫⁻ ω, ∫⁻ s in Ioc 0 T, ENNReal.ofReal (γ j s ω ^ 2) ∂timeMeasure ∂P < ∞)
    (hαm : Measurable fun p : ℝ≥0 × Ω ↦ α p.1 p.2)
    (hα2 : ∫⁻ ω, ∫⁻ s in Ioc 0 T, ENNReal.ofReal (α s ω ^ 2) ∂timeMeasure ∂P < ∞)
    {t : ℝ≥0} (ht : t ≤ T)
    (hw : ∀ᵐ ω ∂P, w t ω = c + ∫ s in Ioc 0 t, α s ω ∂timeMeasure
      + ∑ j, localItoMod (hB.filtered j) (hγ j) t ω) :
    ∫ ω, w t ω ∂P = c + ∫ s in Ioc 0 t, ∫ ω, α s ω ∂P ∂timeMeasure := by
  let φ (j : J) : Lp ℝ 2 (trimMeasureT (μ := P) T ℱ) :=
    (memLp_trimMeasureT_of_energy_lt_top (hγ j).predictable (hγ2 j)).toLp _
  have hφ (j : J) : ⇑(φ j) =ᵐ[trimMeasureT (μ := P) T ℱ] Function.uncurry (γ j) :=
    MemLp.coeFn_toLp _
  have hαL : MemLp (Function.uncurry α) 2 ((timeMeasureT t).prod P) :=
    (memLp_prod_of_energy_lt_top hαm.stronglyMeasurable hα2).mono_measure
      (Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht) le_rfl) le_rfl)
  have hα1 := hαL.integrable one_le_two
  have hA : Integrable (fun ω ↦ ∫ s in Ioc 0 t, α s ω ∂timeMeasure) P := hα1.integral_prod_right
  have hn : Integrable (fun ω ↦ ∑ j, itoProcessCLM (hB.filtered j) T t (φ j) ω) P :=
    integrable_finsetSum _ fun j _ ↦ (Lp.memLp _).integrable one_le_two
  have hcA : Integrable (fun ω ↦ c + ∫ s in Ioc 0 t, α s ω ∂timeMeasure) P :=
    (integrable_const c).add hA
  rw [integral_congr_ae (ae_eq_parts hB hBc hγ φ hφ ht hw), integral_add hcA hn,
    integral_add (integrable_const c) hA, integral_sum_itoProcessCLM hB ht φ, add_zero,
    integral_const, probReal_univ, one_smul]
  congr 1
  exact (integral_integral_swap hα1).symm

/-- **The second moment of an Itô process with deterministic initial value.** The process `w` is
only determined almost surely at each time, and it need not be jointly measurable. -/
theorem integral_sq_itoProcess (hB : IsBrownianFamily B ℱ P)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hγ : ∀ j, PathwiseSquareIntegrable ℱ T (γ j))
    (hγ2 : ∀ j, ∫⁻ ω, ∫⁻ s in Ioc 0 T, ENNReal.ofReal (γ j s ω ^ 2) ∂timeMeasure ∂P < ∞)
    (hαm : Measurable fun p : ℝ≥0 × Ω ↦ α p.1 p.2) (hαad : ∀ s, Measurable[ℱ s] (α s))
    (hα2 : ∫⁻ ω, ∫⁻ s in Ioc 0 T, ENNReal.ofReal (α s ω ^ 2) ∂timeMeasure ∂P < ∞)
    (hw : ∀ t ≤ T, ∀ᵐ ω ∂P, w t ω = c + ∫ s in Ioc 0 t, α s ω ∂timeMeasure
      + ∑ j, localItoMod (hB.filtered j) (hγ j) t ω) {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, w t ω ^ 2 ∂P = c ^ 2
      + ∫ s in Ioc 0 t, ∫ ω, (2 * w s ω * α s ω + ∑ j, γ j s ω ^ 2) ∂P ∂timeMeasure := by
  let φ (j : J) : Lp ℝ 2 (trimMeasureT (μ := P) T ℱ) :=
    (memLp_trimMeasureT_of_energy_lt_top (hγ j).predictable (hγ2 j)).toLp _
  have hφ (j : J) : ⇑(φ j) =ᵐ[trimMeasureT (μ := P) T ℱ] Function.uncurry (γ j) :=
    MemLp.coeFn_toLp _
  have hle : (timeMeasureT t).prod P ≤ (timeMeasureT T).prod P :=
    Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht) le_rfl) le_rfl
  have hαL : MemLp (Function.uncurry α) 2 ((timeMeasureT t).prod P) :=
    (memLp_prod_of_energy_lt_top hαm.stronglyMeasurable hα2).mono_measure hle
  have hγL (j : J) : MemLp (Function.uncurry (γ j)) 2 ((timeMeasureT t).prod P) :=
    (memLp_prod_of_energy_lt_top ((hγ j).predictable.mono ℱ.predictable_le_prod)
      (hγ2 j)).mono_measure hle
  set A : ℝ≥0 → Ω → ℝ := fun s ω ↦ ∫ r in Ioc 0 s, α r ω ∂timeMeasure with hAdef
  set n : ℝ≥0 → Ω → ℝ := fun s ω ↦ ∑ j, itoProcessCLM (hB.filtered j) T s (φ j) ω with hndef
  have hparts (s : ℝ≥0) (hs : s ≤ T) : ∀ᵐ ω ∂P, w s ω = c + A s ω + n s ω :=
    ae_eq_parts hB hBc hγ φ hφ hs (hw s hs)
  have hn (s : ℝ≥0) : MemLp (n s) 2 P :=
    memLp_finsetSum Finset.univ fun j _ ↦ Lp.memLp (itoProcessCLM (hB.filtered j) T s (φ j))
  have hAm : StronglyMeasurable fun p : ℝ≥0 × Ω ↦ A p.1 p.2 := stronglyMeasurable_drift hαm
  obtain ⟨M, hM, hMle⟩ := exists_drift_bound hαm hαL
  have hAt : MemLp (A t) 2 P := hM.mono'
    (hAm.comp_measurable measurable_prodMk_left).aestronglyMeasurable
    (hMle.mono fun ω hω ↦ hω.2 t le_rfl)
  -- Integrability in time and probability.
  have hAα : Integrable (fun p : ℝ≥0 × Ω ↦ A p.1 p.2 * α p.1 p.2) ((timeMeasureT t).prod P) := by
    refine ((hM.comp_snd (timeMeasureT t)).integrable_mul hαL.abs).mono'
      (hAm.mul hαm.stronglyMeasurable).aestronglyMeasurable ?_
    have h₁ : ∀ᵐ p ∂(timeMeasureT t).prod P, p.1 ∈ Ioc 0 t :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [h₁, Measure.quasiMeasurePreserving_snd.ae hMle] with p hp hp'
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hp'.2 p.1 hp.2) (norm_nonneg _)
  have hαn : Integrable (fun p : ℝ≥0 × Ω ↦ α p.1 p.2 * n t p.2) ((timeMeasureT t).prod P) :=
    hαL.integrable_mul ((hn t).comp_snd (timeMeasureT t))
  have hα1 : Integrable (Function.uncurry α) ((timeMeasureT t).prod P) :=
    hαL.integrable one_le_two
  -- The five terms on the left.
  have e₁ : ∫ ω, A t ω ∂P = ∫ s in Ioc 0 t, ∫ ω, α s ω ∂P ∂timeMeasure :=
    (integral_integral_swap hα1).symm
  have e₂ : ∫ ω, A t ω ^ 2 ∂P = 2 * ∫ s in Ioc 0 t, ∫ ω, A s ω * α s ω ∂P ∂timeMeasure := by
    rw [integral_congr_ae (hMle.mono fun ω hω ↦ sq_setIntegral_eq hω.1), integral_const_mul]
    congr 1
    exact (integral_integral_swap hAα).symm
  have e₃ : ∫ ω, A t ω * n t ω ∂P = ∫ s in Ioc 0 t, ∫ ω, α s ω * n t ω ∂P ∂timeMeasure := by
    simp_rw [hAdef, ← integral_mul_const]
    exact (integral_integral_swap hαn).symm
  have e₄ : ∫ ω, n t ω ^ 2 ∂P = ∫ s in Ioc 0 t, ∑ j, ∫ ω, γ j s ω ^ 2 ∂P ∂timeMeasure := by
    rw [← norm_sum_itoProcessCLM_sq hB ht hγ hγL φ hφ, lp_two_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_finsetSum Finset.univ
      fun j ↦ itoProcessCLM (hB.filtered j) T t (φ j)] with ω hω
    rw [hω]
    simp [hndef]
  have e₅ : ∫ ω, n t ω ∂P = 0 := integral_sum_itoProcessCLM hB ht φ
  -- The inner integral on the right, for almost every time.
  have hright : ∀ᵐ s ∂timeMeasure.restrict (Ioc 0 t), ∫ ω, (2 * w s ω * α s ω + ∑ j, γ j s ω ^ 2) ∂P
      = 2 * c * ∫ ω, α s ω ∂P + 2 * ∫ ω, A s ω * α s ω ∂P + 2 * ∫ ω, α s ω * n t ω ∂P
        + ∑ j, ∫ ω, γ j s ω ^ 2 ∂P := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hαL.integrable_sq.prod_right_ae,
      hAα.prod_right_ae, ae_all_iff.mpr fun j ↦ (hγL j).integrable_sq.prod_right_ae]
      with s hs h₁ h₂ h₃
    have hαs : MemLp (α s) 2 P := (memLp_two_iff_integrable_sq
      ((hαad s).mono (ℱ.le s) le_rfl).aestronglyMeasurable).mpr h₁
    have hmart : ∫ ω, α s ω * n t ω ∂P = ∫ ω, α s ω * n s ω ∂P := by
      simp_rw [hndef, Finset.mul_sum]
      have hi (r : ℝ≥0) (j : J) :
          Integrable (fun ω ↦ α s ω * itoProcessCLM (hB.filtered j) T r (φ j) ω) P :=
        hαs.integrable_mul (Lp.memLp _)
      rw [integral_finsetSum _ fun j _ ↦ hi t j, integral_finsetSum _ fun j _ ↦ hi s j]
      exact Finset.sum_congr rfl fun j _ ↦
        integral_mul_itoProcessCLM (hB.filtered j) hs.2 (φ j) (hαad s) hαs
    have hi₁ : Integrable (fun ω ↦ 2 * c * α s ω) P := (hαs.integrable one_le_two).const_mul _
    have hi₂ : Integrable (fun ω ↦ 2 * (A s ω * α s ω)) P := h₂.const_mul 2
    have hi₃ : Integrable (fun ω ↦ 2 * (α s ω * n s ω)) P :=
      (hαs.integrable_mul (hn s)).const_mul 2
    have hi₅ (j : J) : Integrable (fun ω ↦ γ j s ω ^ 2) P := h₃ j
    have hi₄ : Integrable (fun ω ↦ ∑ j, γ j s ω ^ 2) P := integrable_finsetSum _ fun j _ ↦ hi₅ j
    rw [hmart, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_finsetSum _ fun j _ ↦ hi₅ j, ← integral_add hi₁ hi₂,
      ← integral_add (hi₁.fun_add hi₂) hi₃, ← integral_add ((hi₁.fun_add hi₂).fun_add hi₃) hi₄]
    refine integral_congr_ae ?_
    filter_upwards [hparts s (hs.2.trans ht)] with ω hω
    rw [hω]
    ring
  have hleft : ∫ ω, w t ω ^ 2 ∂P = c ^ 2 + (2 * c * ∫ ω, A t ω ∂P + ∫ ω, A t ω ^ 2 ∂P
      + 2 * ∫ ω, A t ω * n t ω ∂P + ∫ ω, n t ω ^ 2 ∂P) := by
    have hi₁ : Integrable (fun ω ↦ 2 * c * A t ω) P := (hAt.integrable one_le_two).const_mul _
    have hi₂ : Integrable (fun ω ↦ A t ω ^ 2) P := hAt.integrable_sq
    have hi₃ : Integrable (fun ω ↦ 2 * (A t ω * n t ω)) P := (hAt.integrable_mul (hn t)).const_mul 2
    have hi₄ : Integrable (fun ω ↦ n t ω ^ 2) P := (hn t).integrable_sq
    have hi₅ : Integrable (fun ω ↦ 2 * c * n t ω) P := ((hn t).integrable one_le_two).const_mul _
    have hz : ∫ ω, 2 * c * n t ω ∂P = 0 := by rw [integral_const_mul, e₅, mul_zero]
    have hi : Integrable (fun ω ↦ 2 * c * A t ω + A t ω ^ 2 + 2 * (A t ω * n t ω) + n t ω ^ 2) P :=
      ((hi₁.fun_add hi₂).fun_add hi₃).fun_add hi₄
    have h := integral_add ((integrable_const (c ^ 2)).fun_add hi) hi₅
    rw [hz, integral_add (integrable_const _) hi, integral_add ((hi₁.fun_add hi₂).fun_add hi₃) hi₄,
      integral_add (hi₁.fun_add hi₂) hi₃, integral_add hi₁ hi₂, integral_const_mul,
      integral_const_mul] at h
    simp only [integral_const, probReal_univ, one_smul, add_zero] at h
    rw [← h]
    refine integral_congr_ae ?_
    filter_upwards [hparts t ht] with ω hω
    rw [hω]
    ring
  have hj₁ := hα1.integral_prod_left.const_mul (2 * c)
  have hj₂ := hAα.integral_prod_left.const_mul 2
  have hj₃ := hαn.integral_prod_left.const_mul 2
  have hj₄ : Integrable (fun s ↦ ∑ j, ∫ ω, γ j s ω ^ 2 ∂P) (timeMeasureT t) :=
    integrable_finsetSum _ fun j _ ↦ (hγL j).integrable_sq.integral_prod_left
  have hsum := integral_add ((hj₁.fun_add hj₂).fun_add hj₃) hj₄
  rw [integral_add (hj₁.fun_add hj₂) hj₃, integral_add hj₁ hj₂, integral_const_mul,
    integral_const_mul, integral_const_mul] at hsum
  rw [hleft, e₁, e₂, e₃, e₄, integral_congr_ae hright]
  exact congrArg (c ^ 2 + ·) hsum.symm

end Stochastic

/-! ### The second moment at a common stop -/

section Stopped

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}

/-- A stopping time below the `n`-th energy stops of finitely many processes. It is the largest one,
which the last clause expresses. -/
lemma exists_common_energyStop {J : Type*} {γ : J → ℝ≥0 → Ω → ℝ}
    (hγ : ∀ j, PathwiseSquareIntegrable ℱ T (γ j)) (n : ℕ) (S : Finset J) :
    ∃ τ : Ω → ℝ≥0, IsStop ℱ τ ∧ (∀ ω, τ ω ≤ T) ∧ (∀ j ∈ S, ∀ ω, τ ω ≤ energyStop T (γ j) n ω) ∧
      ∀ ω, ∀ t ≤ T, (∀ j ∈ S, t ≤ energyStop T (γ j) n ω) → t ≤ τ ω := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ T, fun _ ↦ MeasurableSet.const _, fun _ ↦ le_rfl, by simp,
      fun _ t ht _ ↦ ht⟩
  | insert i S _ ih =>
    obtain ⟨τ, h1, h2, h3, h4⟩ := ih
    refine ⟨fun ω ↦ min (energyStop T (γ i) n ω) (τ ω),
      (isStop_energyStop (hγ i) n).min_of_isStop h1, fun ω ↦ (min_le_right _ _).trans (h2 ω),
      fun j hj ω ↦ ?_, fun ω t ht h ↦ ?_⟩
    · rcases Finset.mem_insert.1 hj with rfl | hj
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (h3 j hj ω)
    · exact le_min (h i (Finset.mem_insert_self i S))
        (h4 ω t ht fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- The energy up to a stopping time, as a squared norm of a stopped kernel. -/
private lemma ofReal_norm_sq_stopKernel {γ : ℝ≥0 → Ω → ℝ} (hγ : PathwiseSquareIntegrable ℱ T γ)
    (n : ℕ) {ρ : Ω → ℝ≥0} (hρ : IsStop ℱ ρ) (hρT : ∀ ω, ρ ω ≤ T)
    (hρn : ∀ ω, ρ ω ≤ energyStop T γ n ω) :
    ENNReal.ofReal (‖stopKernel T hρ (energyKernel (μ := P) hγ n)‖ ^ 2)
      = ∫⁻ ω, ∫⁻ s in Ioc 0 (ρ ω), ENNReal.ofReal (γ s ω ^ 2) ∂timeMeasure ∂P := by
  set ψ := stopKernel T hρ (energyKernel (μ := P) hγ n)
  have hm : Measurable[ℱ.predictable] fun p : ℝ≥0 × Ω ↦
      ENNReal.ofReal
        ((stochIcc 0 fun ω ↦ (ρ ω : WithTop ℝ≥0)).indicator (Function.uncurry γ) p ^ 2) :=
    (((hγ.predictable.indicator (measurableSet_stochIcc_zero hρ.isStoppingTime)).pow
      2).measurable).ennreal_ofReal
  have hae : ∀ᵐ p ∂(trimMeasureT (μ := P) T ℱ), ENNReal.ofReal (ψ p ^ 2)
      = ENNReal.ofReal
        ((stochIcc 0 fun ω ↦ (ρ ω : WithTop ℝ≥0)).indicator (Function.uncurry γ) p ^ 2) := by
    filter_upwards [coeFn_stopKernel T hρ (energyKernel (μ := P) hγ n),
      coe_energyKernel (μ := P) hγ n] with p h1 h2
    rw [h1, h2, energyTrunc_apply, stopFactor_apply, indicator_stochIcc_zero_coe]
    by_cases hp : p.1 ≤ ρ p.2
    · simp [Function.uncurry, hp, hp.trans (hρn p.2)]
    · simp [hp]
  rw [lp_two_norm_sq, ofReal_integral_eq_lintegral_ofReal (Lp.memLp ψ).integrable_sq
    (ae_of_all _ fun _ ↦ sq_nonneg _), lintegral_congr_ae hae, trimMeasureT,
    lintegral_trim ℱ.predictable_le_prod hm,
    lintegral_prod_symm _ (hm.mono ℱ.predictable_le_prod le_rfl).aemeasurable]
  refine lintegral_congr fun ω ↦ ?_
  have h1 (s : ℝ≥0) : ENNReal.ofReal
      ((stochIcc 0 fun ω ↦ (ρ ω : WithTop ℝ≥0)).indicator (Function.uncurry γ) (s, ω) ^ 2)
      = (Iic (ρ ω)).indicator (fun s ↦ ENNReal.ofReal (γ s ω ^ 2)) s := by
    rw [indicator_stochIcc_zero_coe]
    by_cases hs : s ≤ ρ ω <;> simp [hs]
  have h2 : Iic (ρ ω) ∩ Ioc 0 T = Ioc 0 (ρ ω) := by
    ext s
    simp only [mem_inter_iff, mem_Iic, mem_Ioc]
    exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans (hρT ω)⟩⟩
  simp_rw [h1]
  rw [lintegral_indicator measurableSet_Iic, timeMeasureT,
    Measure.restrict_restrict measurableSet_Iic, h2]

/-- The energy up to a stopping time below an energy stop has a finite mean. -/
lemma lintegral_energy_stop_lt_top {γ : ℝ≥0 → Ω → ℝ} (hγ : PathwiseSquareIntegrable ℱ T γ) (n : ℕ)
    {ρ : Ω → ℝ≥0} (hρ : IsStop ℱ ρ) (hρT : ∀ ω, ρ ω ≤ T) (hρn : ∀ ω, ρ ω ≤ energyStop T γ n ω) :
    ∫⁻ ω, ∫⁻ s in Ioc 0 (ρ ω), ENNReal.ofReal (γ s ω ^ 2) ∂timeMeasure ∂P < ∞ := by
  rw [← ofReal_norm_sq_stopKernel hγ n hρ hρT hρn]
  exact ENNReal.ofReal_lt_top

/-- At a stopping time below an energy stop the local integral is a terminal `L²` integral. -/
private lemma localItoMod_stop_ae_eq {W γ : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownian W ℱ P)
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) (hγ : PathwiseSquareIntegrable ℱ T γ) (n : ℕ)
    {ρ : Ω → ℝ≥0} (hρ : IsStop ℱ ρ) (hρT : ∀ ω, ρ ω ≤ T) (hρn : ∀ ω, ρ ω ≤ energyStop T γ n ω) :
    (fun ω ↦ localItoMod hW hγ (ρ ω) ω)
      =ᵐ[P] itoIntegralCLMT hW T (stopKernel T hρ (energyKernel (μ := P) hγ n)) := by
  filter_upwards [localItoMod_eq_energyMod hW hWc hγ,
    itoIntegralCLMT_stopKernel hW T hW.measurable_eval hWc hρ (energyKernel (μ := P) hγ n)]
    with ω h1 h2
  rw [h2, h1 n (ρ ω) (hρT ω) (hρn ω), min_eq_right (hρT ω)]

/-- **The second moment at a common stop.** For a deterministic `c` and a stopping time `ρ` at which
all energies are bounded, `E (c + Σ_j ∫₀^ρ γ_j dB^j)² = c² + Σ_j E ∫₀^ρ γ_j² ds`. -/
theorem lintegral_sq_add_sum_localItoMod {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianFamily B ℱ P) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    {γ : J → ℝ≥0 → Ω → ℝ} (hγ : ∀ j, PathwiseSquareIntegrable ℱ T (γ j)) (n : ℕ)
    {ρ : Ω → ℝ≥0} (hρ : IsStop ℱ ρ) (hρT : ∀ ω, ρ ω ≤ T)
    (hρn : ∀ j ω, ρ ω ≤ energyStop T (γ j) n ω) (c : ℝ) :
    ∫⁻ ω, ENNReal.ofReal ((c + ∑ j, localItoMod (hB.filtered j) (hγ j) (ρ ω) ω) ^ 2) ∂P
      = ENNReal.ofReal (c ^ 2)
        + ∑ j, ∫⁻ ω, ∫⁻ s in Ioc 0 (ρ ω), ENNReal.ofReal (γ j s ω ^ 2) ∂timeMeasure ∂P := by
  set ψ := fun j ↦ stopKernel T hρ (energyKernel (μ := P) (hγ j) n) with hψ
  set N : Lp ℝ 2 P := ∑ j, itoIntegralCLMT (hB.filtered j) T (ψ j) with hN
  have hNae : (fun ω ↦ ∑ j, localItoMod (hB.filtered j) (hγ j) (ρ ω) ω) =ᵐ[P] N := by
    have h1 := ae_all_iff.2 fun j ↦
      localItoMod_stop_ae_eq (hB.filtered j) (hBc j) (hγ j) n hρ hρT (hρn j)
    filter_upwards [h1, Lp.coeFn_finsetSum Finset.univ
      fun j ↦ itoIntegralCLMT (hB.filtered j) T (ψ j)] with ω h1 h2
    rw [hN, h2, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ h1 j
  have hN1 : Integrable N P := (Lp.memLp N).integrable one_le_two
  have hN2 : Integrable (fun ω ↦ N ω ^ 2) P := (Lp.memLp N).integrable_sq
  have hmean : ∫ ω, N ω ∂P = 0 := by
    rw [integral_congr_ae (Lp.coeFn_finsetSum Finset.univ
      fun j ↦ itoIntegralCLMT (hB.filtered j) T (ψ j))]
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun j _ ↦ (Lp.memLp _).integrable one_le_two]
    exact Finset.sum_eq_zero fun j _ ↦ integral_itoIntegralCLMT (hB.filtered j) T (ψ j)
  have hsq : ∫ ω, N ω ^ 2 ∂P = ∑ j, ‖ψ j‖ ^ 2 := by
    rw [← lp_two_norm_sq, hN, hB.norm_sum_itoIntegralCLMT_sq T ψ]
  have hexp (ω : Ω) : (c + N ω) ^ 2 = c ^ 2 + 2 * c * N ω + N ω ^ 2 := by ring
  have hi1 : Integrable (fun ω ↦ c ^ 2 + 2 * c * N ω) P :=
    (integrable_const _).add (hN1.const_mul _)
  have hint : ∫ ω, (c + N ω) ^ 2 ∂P = c ^ 2 + ∑ j, ‖ψ j‖ ^ 2 := by
    simp_rw [hexp]
    rw [integral_add hi1 hN2, integral_add (integrable_const _) (hN1.const_mul _),
      integral_const_mul, hmean, hsq]
    simp
  have hi : Integrable (fun ω ↦ (c + N ω) ^ 2) P := by
    simp_rw [hexp]
    exact hi1.add hN2
  calc ∫⁻ ω, ENNReal.ofReal ((c + ∑ j, localItoMod (hB.filtered j) (hγ j) (ρ ω) ω) ^ 2) ∂P
      = ∫⁻ ω, ENNReal.ofReal ((c + N ω) ^ 2) ∂P :=
        lintegral_congr_ae (hNae.mono fun ω h ↦ by simp only at h ⊢; rw [h])
    _ = ENNReal.ofReal (c ^ 2) + ∑ j, ENNReal.ofReal (‖ψ j‖ ^ 2) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ sq_nonneg _), hint,
          ENNReal.ofReal_add (sq_nonneg _) (by positivity),
          ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
    _ = _ := by
        congr 1
        exact Finset.sum_congr rfl fun j _ ↦ ofReal_norm_sq_stopKernel (hγ j) n hρ hρT (hρn j)

end Stopped

end MathFinLib
