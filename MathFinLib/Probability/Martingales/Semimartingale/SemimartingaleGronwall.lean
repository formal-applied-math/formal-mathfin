/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Martingales.CompletedFiltration
public import MathFinLib.Probability.Martingales.DoobLp
public import MathFinLib.Probability.Martingales.LocalisationInMeasure
public import MathFinLib.Probability.Martingales.Semimartingale.BichtelerDellacherie
public import MathFinLib.Probability.Martingales.Semimartingale.CovariationOfIntegral
public import MathFinLib.Probability.Martingales.Semimartingale.LocalMartingaleIntegral
public import MathFinLib.Probability.Martingales.Semimartingale.Special
public import MathFinLib.Probability.Martingales.Semimartingale.VectorIntegralCriteria

/-!
# A Gronwall lemma for semimartingales

Let `Z k` be finitely many integrators, jumps allowed, and let the processes `U i` satisfy
`U i = N i + ∑ k, ∫ G i k dZ k` with integrands of linear growth, `|G i k t| ≤ κₜ sup_{s < t} |U s|`
for a locally bounded `κ`. If `N` is small uniformly on `[0, T]` in probability, then so is `U`, and
the size of `N` which is needed does not depend on `U`, `N` and `G`. This is what uniqueness and
stability of stochastic differential equations driven by `Z` rest on. If `U (n + 1)` is the integral
of `G n`, with `G n` below `κ sup |U n|`, then the sum of the `U n` converges. This gives existence
by iteration.

The proof neither changes the measure nor pastes solutions together. Every integrator is
`Z = Z₀ + M + A` with a local martingale `M` whose jumps are as small as we like, and `A` of finite
variation (`IsIntegrator.exists_decomposition_abs_jump_le`). Let `C` be the sum of `[M, M]` and of
the variation of `A`. The time axis is cut into slices on which `C` grows by little.
By Doob's inequality `E sup |∫ G dM|² ≤ 4 E ∫ G² d[M, M]`, and the `L²` norm of `sup |U|`, taken
strictly before the end of a slice, is at most a multiple of the norm before its beginning, plus a
small multiple of itself. After finitely many slices the time `T` is passed with probability close
to one. The value at the end of a slice is left out, because the jump of `Z` there may be large.

## Main definitions

* `supBefore V τ`: the supremum of `|V i t|` over the components `i` and the times `t < τ`.

## Main results

* `exists_slices_eLpNorm_supBefore_le`: the time axis cut into slices, with the `L²` estimate on
  each slice.
* `exists_forall_measure_supUpTo_le_of_eq_add`: the Gronwall lemma in probability.
* `exists_forall_measure_supUpTo_sum_Ico_le`: iterated integrals are summable.

## References

* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapter V, where
  the time axis is cut into slices on which a semimartingale is small in the space `H^∞`
* [M. Métivier, J. Pellaumail, *On a stopped Doob's inequality and general stochastic
  equations*][MetivierPellaumail1980], for estimates strictly before a stopping time

## Tags

Gronwall lemma, semimartingale, maximal inequality, quadratic variation, slices, localisation,
stochastic differential equation, MSC 60H10, MSC 60H05, MSC 60G44
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology MeasureTheory.Filtration

variable {Ω ι κ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-! ### The supremum before a stopping time -/

/-- The supremum of `|V i t|` over the components `i` and the times `t < τ`. The value at the time
`τ` itself is not included. -/
noncomputable def supBefore (V : ι → ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ⨆ i, ⨆ t : {t : ℝ≥0 // (t : WithTop ℝ≥0) < τ ω}, ‖V i t ω‖ₑ

theorem supBefore_le_iff {V : ι → ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {ω : Ω} {a : ℝ≥0∞} :
    supBefore V τ ω ≤ a ↔ ∀ i (t : ℝ≥0), (t : WithTop ℝ≥0) < τ ω → ‖V i t ω‖ₑ ≤ a := by
  simp only [supBefore, iSup_le_iff, Subtype.forall]

theorem enorm_le_supBefore (V : ι → ℝ≥0 → Ω → ℝ) {τ : Ω → WithTop ℝ≥0} {ω : Ω} (i : ι) {t : ℝ≥0}
    (h : (t : WithTop ℝ≥0) < τ ω) : ‖V i t ω‖ₑ ≤ supBefore V τ ω :=
  supBefore_le_iff.1 le_rfl i t h

theorem supBefore_mono (V : ι → ℝ≥0 → Ω → ℝ) {τ ρ : Ω → WithTop ℝ≥0} {ω : Ω} (h : τ ω ≤ ρ ω) :
    supBefore V τ ω ≤ supBefore V ρ ω :=
  supBefore_le_iff.2 fun i _ ht ↦ enorm_le_supBefore V i (ht.trans_le h)

/-- For right-continuous paths the supremum before a stopping time is measurable. -/
theorem measurable_supBefore [Countable ι] {V : ι → ℝ≥0 → Ω → ℝ} (hV : ∀ i t, Measurable (V i t))
    (hc : ∀ i ω, IsRightContinuous (V i · ω)) {τ : Ω → WithTop ℝ≥0}
    (hτ : ∀ t : ℝ≥0, MeasurableSet {ω | (t : WithTop ℝ≥0) < τ ω}) : Measurable (supBefore V τ) := by
  classical
  have e : supBefore V τ = fun ω ↦ ⨆ i, ⨆ n : ℕ,
      if (TopologicalSpace.denseSeq ℝ≥0 n : WithTop ℝ≥0) < τ ω
        then ‖V i (TopologicalSpace.denseSeq ℝ≥0 n) ω‖ₑ else 0 := by
    funext ω
    refine le_antisymm (supBefore_le_iff.2 fun i t ht ↦ ?_) (iSup_le fun i ↦ iSup_le fun n ↦ ?_)
    · refine le_of_forall_lt fun r hr ↦ ?_
      have h1 : ∀ᶠ s in 𝓝[≥] t, r < ‖V i s ω‖ₑ :=
        ((continuous_eNorm.tendsto _).comp (continuousWithinAt_Ioi_iff_Ici.1 (hc i ω t))).eventually
          (lt_mem_nhds hr)
      have h2 : ∀ᶠ s : ℝ≥0 in 𝓝[≥] t, (s : WithTop ℝ≥0) < τ ω :=
        nhdsWithin_le_nhds ((WithTop.continuous_coe.tendsto t).eventually (gt_mem_nhds ht))
      obtain ⟨u, hu, hu'⟩ := (mem_nhdsGE_iff_exists_Ico_subset' (lt_add_one t)).1 (h1.and h2)
      obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
        (nonempty_Ioo.2 hu)
      have h3 := hu' ⟨hn.1.le, hn.2⟩
      refine h3.1.trans_le (le_iSup_of_le i (le_iSup_of_le n ?_))
      rw [ite_eq_left h3.2]
    · split_ifs with h
      · exact enorm_le_supBefore V i h
      · exact zero_le
  rw [e]
  exact .iSup fun i ↦ .iSup fun n ↦ Measurable.ite (hτ _) (hV i _).eNorm measurable_const

/-- The integral of a function along an increasing path, for a function which is at most `v'` on
`(0, u']`, at most `v` on `(u', u]` and `0` on `(u, T]`. -/
private lemma lintegral_pathMeasure_le {B : ℝ≥0 → Ω → ℝ} (hB : IsCadlagIncreasing 𝓕 B)
    {T u' u : ℝ≥0} (hu : u' ≤ u) (huT : u ≤ T) {f : ℝ≥0 → ℝ≥0∞} {v' v : ℝ≥0∞} {ω : Ω}
    (h1 : ∀ s, 0 < s → s ≤ u' → f s ≤ v') (h2 : ∀ s, 0 < s → s ≤ u → f s ≤ v)
    (h3 : ∀ s, u < s → f s = 0) :
    ∫⁻ s, f s ∂hB.pathMeasure T ω
      ≤ v' * ENNReal.ofReal (B u' ω) + v * ENNReal.ofReal (B u ω - B u' ω) := by
  calc ∫⁻ s, f s ∂hB.pathMeasure T ω
      ≤ ∫⁻ s, (Ioc 0 u').indicator (fun _ ↦ v') s + (Ioc u' u).indicator (fun _ ↦ v) s
          ∂hB.pathMeasure T ω := by
        refine lintegral_mono_ae ?_
        filter_upwards [hB.ae_mem_Ioc_pathMeasure T ω] with s hs
        rcases le_or_gt s u' with h | h
        · rw [indicator_of_mem (show s ∈ Ioc 0 u' from ⟨hs.1, h⟩)]
          exact (h1 s hs.1 h).trans le_self_add
        rcases le_or_gt s u with h' | h'
        · rw [indicator_of_mem (show s ∈ Ioc u' u from ⟨h, h'⟩)]
          exact (h2 s hs.1 h').trans le_add_self
        · rw [h3 s h']
          exact zero_le
    _ = _ := by
        rw [lintegral_add_left (measurable_const.indicator measurableSet_Ioc),
          lintegral_indicator_const measurableSet_Ioc, lintegral_indicator_const measurableSet_Ioc,
          hB.pathMeasure_Ioc, hB.pathMeasure_Ioc, min_eq_left huT, min_eq_left (hu.trans huT),
          min_eq_left zero_le, hB.zero, sub_zero]

/-! ### One slice -/

/-- The integral against the local martingale part of an integrator. -/
private lemma eLpNorm_supUpTo_martingalePart_le [IsFiniteMeasure P] [𝓕.IsComplete P]
    {M B : ℝ≥0 → Ω → ℝ} {φ : ℝ≥0 × Ω → ℝ}
    (hM : IsLocalMartingale M 𝓕 P) (hMa : StronglyAdapted 𝓕 M) (hMc : ∀ ω, IsCadlag (M · ω))
    (hB : IsCadlagIncreasing 𝓕 B)
    (hBM : ∀ᵐ ω ∂P, ∀ t, covariation (stochInt 𝓕 P M) (stochInt 𝓕 P M) M M t ω = B t ω)
    (hφ : StronglyMeasurable[𝓕.predictable] φ) (hφb : IsLocallyBounded 𝓕 P φ) {S : ℝ≥0}
    {σ' σ : Ω → ℝ≥0} (hle : ∀ ω, σ' ω ≤ σ ω) (hS : ∀ ω, σ ω ≤ S)
    (hσ : IsStoppingTime 𝓕 fun ω ↦ (σ ω : WithTop ℝ≥0)) {v' v : Ω → ℝ≥0∞} (hv'm : Measurable v')
    (hvm : Measurable v) (hv' : ∀ᵐ ω ∂P, ∀ s, 0 < s → s ≤ σ' ω → ‖φ (s, ω)‖ₑ ≤ v' ω)
    (hv : ∀ᵐ ω ∂P, ∀ s, 0 < s → s ≤ σ ω → ‖φ (s, ω)‖ₑ ≤ v ω) {a e : ℝ≥0∞}
    (hBa : ∀ᵐ ω ∂P, ENNReal.ofReal (B (σ' ω) ω) ≤ a ^ 2)
    (hBe : ∀ᵐ ω ∂P, ENNReal.ofReal (B (σ ω) ω - B (σ' ω) ω) ≤ e ^ 2) :
    eLpNorm (supUpTo S (stochInt 𝓕 P M (cutIoc (fun ω ↦ (σ ω : WithTop ℝ≥0)) φ))) 2 P
      ≤ 2 * eLpNorm (fun ω ↦ a * v' ω + e * v ω) 2 P := by
  have hMi : IsIntegrator 𝓕 P M := isIntegrator_of_isLocalMartingale hM hMa hMc
  have hL := hMi.isIntegralOperator_stochInt
  set ψ := cutIoc (fun ω ↦ (σ ω : WithTop ℝ≥0)) φ with hψ
  have hψm : StronglyMeasurable[𝓕.predictable] ψ := stronglyMeasurable_cutIoc hσ hφ
  have hψb : IsLocallyBounded 𝓕 P ψ := hφb.of_abs_le (abs_cutIoc_le _ _)
  have hNa := hL.adapted ψ hψm hψb
  have hNc := hL.cadlag ψ hψm hψb
  have hNi : IsIntegrator 𝓕 P (stochInt 𝓕 P M ψ) := hL.isIntegrator hMi hψm hψb
  have hK := hNi.isIntegralOperator_stochInt
  have h1 := lintegral_sq_supUpTo_le_covariation (hL.isLocalMartingale hM hψm hψb) hNa hNc
    (hL.zero_ae_eq hψm hψb) hK S
  have h2 := (isVectorIntegral_stochInt hMi hψm hψb).lintegral_sq_ae_eq hB hL hBM hK
  have hsm : Measurable (supUpTo S (stochInt 𝓕 P M ψ)) :=
    (measurable_supUpTo hNa (fun ω ↦ (hNc ω).isRightContinuous) S).mono (𝓕.le S) le_rfl
  have hgm : Measurable fun ω ↦ a * v' ω + e * v ω := (hv'm.const_mul a).add (hvm.const_mul e)
  have h3 : ∀ᵐ ω ∂P, ENNReal.ofReal (covariation (stochInt 𝓕 P (stochInt 𝓕 P M ψ))
      (stochInt 𝓕 P (stochInt 𝓕 P M ψ)) (stochInt 𝓕 P M ψ) (stochInt 𝓕 P M ψ) S ω)
        ≤ (a * v' ω + e * v ω) ^ 2 := by
    filter_upwards [h2, hv', hv, hBa, hBe] with ω h2 hv' hv hBa hBe
    rw [← h2 S]
    have hψs (s : ℝ≥0) (h0 : 0 < s) (hs : s ≤ σ ω) : ψ (s, ω) = φ (s, ω) :=
      cutIoc_of_le h0 (WithTop.coe_le_coe.2 hs)
    refine (lintegral_pathMeasure_le hB (hle ω) (hS ω) (v' := v' ω ^ 2) (v := v ω ^ 2)
      (fun s h0 hs ↦ ?_) (fun s h0 hs ↦ ?_) (fun s hs ↦ ?_)).trans ?_
    · rw [hψs s h0 (hs.trans (hle ω))]
      exact pow_le_pow_left' (hv' s h0 hs) 2
    · rw [hψs s h0 hs]
      exact pow_le_pow_left' (hv s h0 hs) 2
    · have : ψ (s, ω) = 0 := cutIoc_of_lt (WithTop.coe_lt_coe.2 hs)
      rw [this, eNorm_zero, zero_pow two_ne_zero]
    · calc v' ω ^ 2 * ENNReal.ofReal (B (σ' ω) ω)
            + v ω ^ 2 * ENNReal.ofReal (B (σ ω) ω - B (σ' ω) ω)
          ≤ v' ω ^ 2 * a ^ 2 + v ω ^ 2 * e ^ 2 := by gcongr
        _ ≤ (a * v' ω + e * v ω) ^ 2 := by
          rw [add_sq, mul_pow, mul_pow, mul_comm (a ^ 2), mul_comm (e ^ 2)]
          exact add_le_add_left le_self_add _
  have h4 : eLpNorm (supUpTo S (stochInt 𝓕 P M ψ)) 2 P ^ 2
      ≤ (2 * eLpNorm (fun ω ↦ a * v' ω + e * v ω) 2 P) ^ 2 := by
    have hsq {f : Ω → ℝ≥0∞} (hf : Measurable f) : eLpNorm f 2 P ^ 2 = ∫⁻ ω, f ω ^ 2 ∂P := by
      simpa using eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hf.aestronglyMeasurable
    rw [mul_pow, hsq hsm, hsq hgm]
    refine h1.trans ?_
    norm_num
    exact mul_le_mul_right (lintegral_mono_ae h3) _
  exact (ENNReal.pow_right_strictMono two_ne_zero).le_iff_le.1 h4

/-- **One step.** Let `Z = Z₀ + M + A` with `[M, M] = B`, and let `σ' ≤ σ ≤ S`. If `B` and the
variation of `A` are small between `σ'` and `σ`, then `sup_{t < σ} |∫₀ᵗ φ dZ|` is small in `L²` in
terms of a bound `v` for `φ` on `(0, σ]`, up to a multiple of a bound `v'` on `(0, σ']`. -/
private lemma eLpNorm_supBefore_stochInt_le [IsFiniteMeasure P] [𝓕.IsComplete P]
    {Z M A B : ℝ≥0 → Ω → ℝ} {φ : ℝ≥0 × Ω → ℝ} (hZ : IsIntegrator 𝓕 P Z)
    (hM : IsLocalMartingale M 𝓕 P) (hMa : StronglyAdapted 𝓕 M) (hMc : ∀ ω, IsCadlag (M · ω))
    (hA : IsCadlagFiniteVariation 𝓕 A) (hZe : ∀ t ω, Z t ω = Z 0 ω + M t ω + A t ω)
    (hB : IsCadlagIncreasing 𝓕 B)
    (hBM : ∀ᵐ ω ∂P, ∀ t, covariation (stochInt 𝓕 P M) (stochInt 𝓕 P M) M M t ω = B t ω)
    (hφ : StronglyMeasurable[𝓕.predictable] φ) (hφb : IsLocallyBounded 𝓕 P φ) {S : ℝ≥0}
    {σ' σ : Ω → ℝ≥0} (hle : ∀ ω, σ' ω ≤ σ ω) (hS : ∀ ω, σ ω ≤ S)
    (hσ : IsStoppingTime 𝓕 fun ω ↦ (σ ω : WithTop ℝ≥0)) {v' v : Ω → ℝ≥0∞} (hv'm : Measurable v')
    (hvm : Measurable v) (hv' : ∀ᵐ ω ∂P, ∀ s, 0 < s → s ≤ σ' ω → ‖φ (s, ω)‖ₑ ≤ v' ω)
    (hv : ∀ᵐ ω ∂P, ∀ s, 0 < s → s ≤ σ ω → ‖φ (s, ω)‖ₑ ≤ v ω) {a e : ℝ≥0∞}
    (hBa : ∀ᵐ ω ∂P, ENNReal.ofReal (B (σ' ω) ω) ≤ a ^ 2)
    (hBe : ∀ᵐ ω ∂P, ENNReal.ofReal (B (σ ω) ω - B (σ' ω) ω) ≤ e ^ 2)
    (hAa : ∀ ω t, t < σ ω → ENNReal.ofReal (variationProcess A 0 (min (σ' ω) t) ω) ≤ a)
    (hAe : ∀ ω t, t < σ ω →
      ENNReal.ofReal (variationProcess A 0 t ω - variationProcess A 0 (min (σ' ω) t) ω) ≤ e) :
    eLpNorm (supBefore (fun _ : Unit ↦ stochInt 𝓕 P Z φ) fun ω ↦ (σ ω : WithTop ℝ≥0)) 2 P
      ≤ 3 * a * eLpNorm v' 2 P + 3 * e * eLpNorm v 2 P := by
  have hMi : IsIntegrator 𝓕 P M := isIntegrator_of_isLocalMartingale hM hMa hMc
  have hL := hMi.isIntegralOperator_stochInt
  have hI := hZ.isIntegralOperator_stochInt
  have hWa := hI.adapted φ hφ hφb
  have hWc := hI.cadlag φ hφ hφb
  set g : Ω → ℝ≥0∞ := fun ω ↦ a * v' ω + e * v ω with hg
  have hgm : Measurable g := (hv'm.const_mul a).add (hvm.const_mul e)
  set ψ := cutIoc (fun ω ↦ (σ ω : WithTop ℝ≥0)) φ with hψ
  set N := stochInt 𝓕 P M ψ with hN
  have h1 := eLpNorm_supUpTo_martingalePart_le hM hMa hMc hB hBM hφ hφb hle hS hσ hv'm hvm hv' hv
    hBa hBe
  have hgn : eLpNorm g 2 P ≤ a * eLpNorm v' 2 P + e * eLpNorm v 2 P :=
    (eLpNorm_add_le (f := fun ω ↦ a * v' ω) (g := fun ω ↦ e * v ω) one_le_two).trans
      (add_le_add
        (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2 (hv'm.const_mul a).aestronglyMeasurable
          (.of_forall fun ω ↦ le_rfl))
        (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2 (hvm.const_mul e).aestronglyMeasurable
          (.of_forall fun ω ↦ le_rfl)))
  have hWm : Measurable (supBefore (fun _ : Unit ↦ stochInt 𝓕 P Z φ)
      fun ω ↦ (σ ω : WithTop ℝ≥0)) :=
    measurable_supBefore (fun _ t ↦ ((hWa t).mono (𝓕.le t)).measurable)
      (fun _ ω ↦ (hWc ω).isRightContinuous) fun t ↦ 𝓕.le t _ (hσ.measurableSet_gt t)
  have hle' : ∀ᵐ ω ∂P, supBefore (fun _ : Unit ↦ stochInt 𝓕 P Z φ) (fun ω ↦ (σ ω : WithTop ℝ≥0)) ω
      ≤ supUpTo S N ω + g ω := by
    filter_upwards [hI.ae_eq_add_integral hL hA hZe hφ hφb, hL.stoppedProcess_ae_eq hσ hφ hφb,
      hv', hv] with ω h2 h3 h4 h5
    refine supBefore_le_iff.2 fun _ t ht ↦ ?_
    have ht' : t < σ ω := WithTop.coe_lt_coe.1 ht
    have e1 : stochInt 𝓕 P M φ t ω = N t ω := by
      have e : stoppedProcess (stochInt 𝓕 P M φ) (fun ω ↦ (σ ω : WithTop ℝ≥0)) t ω
          = stochInt 𝓕 P M φ t ω := stoppedProcess_eq_of_le ht.le
      rw [hN, hψ, h3 t, e]
    rw [h2 t, e1]
    refine (eNorm_add_le _ _).trans (add_le_add (enorm_le_supUpTo N (ht'.le.trans (hS ω)) ω) ?_)
    refine (hA.eNorm_integral_le hφ t ω).trans ?_
    calc ∫⁻ s, ‖φ (s, ω)‖ₑ ∂hA.variation.pathMeasure t ω
        = ∫⁻ s, (Iic t).indicator (fun s ↦ ‖φ (s, ω)‖ₑ) s ∂hA.variation.pathMeasure t ω := by
          refine lintegral_congr_ae ?_
          filter_upwards [hA.variation.ae_mem_Ioc_pathMeasure t ω] with s hs
          rw [indicator_of_mem (show s ∈ Iic t from hs.2)]
      _ ≤ v' ω * ENNReal.ofReal (variationProcess A 0 (min (σ' ω) t) ω) + v ω * ENNReal.ofReal
            (variationProcess A 0 t ω - variationProcess A 0 (min (σ' ω) t) ω) := by
          refine lintegral_pathMeasure_le hA.variation (min_le_right _ _) le_rfl
            (fun s h0 hs ↦ ?_) (fun s h0 hs ↦ ?_) fun s hs ↦ indicator_of_notMem (not_le.2 hs) _
          · exact (indicator_le_self _ _ s).trans (h4 s h0 (hs.trans (min_le_left _ _)))
          · exact (indicator_le_self _ _ s).trans (h5 s h0 (hs.trans ht'.le))
      _ ≤ v' ω * a + v ω * e := by gcongr <;> [exact hAa ω t ht'; exact hAe ω t ht']
      _ = g ω := by simp only [hg, mul_comm]
  calc eLpNorm (supBefore (fun _ : Unit ↦ stochInt 𝓕 P Z φ) fun ω ↦ (σ ω : WithTop ℝ≥0)) 2 P
      ≤ eLpNorm (supUpTo S N + g) 2 P :=
        eLpNorm_mono_eNorm_ae hWm.aestronglyMeasurable hle'
    _ ≤ eLpNorm (supUpTo S N) 2 P + eLpNorm g 2 P := eLpNorm_add_le one_le_two
    _ ≤ 2 * eLpNorm g 2 P + eLpNorm g 2 P := by gcongr
    _ = 3 * eLpNorm g 2 P := by ring
    _ ≤ 3 * (a * eLpNorm v' 2 P + e * eLpNorm v 2 P) := by gcongr
    _ = _ := by ring

/-! ### The slices -/

/-- The time at which an increasing process reaches the level `x`. -/
private lemma supReachTime_le_iff_of_increasing {C : ℝ≥0 → Ω → ℝ} (hC : IsCadlagIncreasing 𝓕 C)
    {x : ℝ} {t : ℝ≥0} {ω : Ω} : supReachTime C (ENNReal.ofReal x) ω ≤ t ↔ x ≤ C t ω := by
  rw [supReachTime_le_iff (hC.rightContinuous ω)]
  have e : supUpTo t C ω = ENNReal.ofReal (C t ω) := by
    refine le_antisymm (supUpTo_le_iff.2 fun s hs ↦ ?_) ?_
    · rw [Real.eNorm_of_nonneg (hC.nonneg s ω)]
      exact ENNReal.ofReal_le_ofReal (hC.mono ω hs)
    · rw [← Real.eNorm_of_nonneg (hC.nonneg t ω)]
      exact enorm_le_supUpTo C le_rfl ω
  rw [e, ENNReal.ofReal_le_ofReal_iff (hC.nonneg t ω)]

/-- The bracket of a local martingale as an increasing process, for a complete filtration. -/
private lemma exists_isCadlagIncreasing_covariation [IsFiniteMeasure P] [𝓕.IsComplete P]
    {M : ℝ≥0 → Ω → ℝ} {L : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ} (hL : IsIntegralOperator 𝓕 P M L)
    (hMa : StronglyAdapted 𝓕 M) (hMc : ∀ ω, IsCadlag (M · ω)) :
    ∃ B, IsCadlagIncreasing 𝓕 B ∧ ∀ᵐ ω ∂P, ∀ t, covariation L L M M t ω = B t ω := by
  obtain ⟨B, hBa, hB, hBe⟩ := exists_stronglyAdapted_forall_of_ae
    (stronglyAdapted_covariation hL hL hMa hMc hMa hMc)
    (p := fun f ↦ f 0 = 0 ∧ Monotone f ∧ IsRightContinuous f) (c := fun _ ↦ 0)
    ⟨rfl, monotone_const, fun _ ↦ continuousWithinAt_const⟩ (by
      filter_upwards [ae_covariation_zero hL hL hMa hMc hMa hMc,
        ae_monotone_covariation_self hL hMa hMc] with ω h0 h1
      exact ⟨h0, h1, (isCadlag_covariation hL hL hMa hMc hMa hMc ω).isRightContinuous⟩)
  exact ⟨B, ⟨hBa, fun ω ↦ (hB ω).2.2, fun ω ↦ (hB ω).1, fun ω ↦ (hB ω).2.1⟩, hBe⟩

/-- An increasing path which is at most `x` before `u` is at most `x` plus its jump at `u`. -/
private lemma le_add_of_forall_lt {B : ℝ≥0 → Ω → ℝ} (hB : IsCadlagIncreasing 𝓕 B) {ω : Ω}
    {b x : ℝ} {w u : ℝ≥0} (hwu : w < u) (hj : B u ω - leftProcess B (u, ω) ≤ b)
    (h : ∀ t, w ≤ t → t < u → B t ω ≤ x) : B u ω ≤ x + b := by
  have : (𝓝[<] u).NeBot := neBot_nhdsLT_of_pos (pos_of_gt hwu)
  have h1 : leftProcess B (u, ω) ≤ x :=
    le_of_tendsto (tendsto_leftProcess ((hB.cadlag ω).2 u))
      (eventually_of_mem (Ico_mem_nhdsLT hwu) fun t ht ↦ h t ht.1 ht.2)
  linarith

/-- **Slices.** Let `Z k`, `k ∈ κ`, be finitely many integrators for a finite measure and a complete
filtration. Let `ρ` be a stopping time of `𝓕₊` and `c` a constant. For each `T`, `η > 0` and `θ > 0`
there are finitely many stopping times `σ 0, …, σ m ≤ ρ` of `𝓕₊` with `σ 0 = 0`, where `σ m ≤ T` has
probability at most `P(ρ ≤ T) + η`, and a finite constant `a` such that the following holds. If the
predictable integrands `G k` satisfy `|G k t| ≤ c sup_{s < t} |V s|` on `(0, ρ]`, then the `L²` norm
of `sup_{t < σ (j + 1)} |∑ k, ∫₀ᵗ G k dZ k|` is at most `a` times that of `sup_{t < σ j} |V t|` plus
`θ` times that of `sup_{t < σ (j + 1)} |V t|`, and the same is true with all times cut off at any
stopping time `ζ` of `𝓕₊`. -/
theorem exists_slices_eLpNorm_supBefore_le [Fintype κ] [Countable ι] [IsFiniteMeasure P]
    [𝓕.IsComplete P] {Z : κ → ℝ≥0 → Ω → ℝ} (hZ : ∀ k, IsIntegrator 𝓕 P (Z k)) {ρ : Ω → WithTop ℝ≥0}
    (hρ : IsStoppingTime 𝓕₊ ρ) (c : ℝ≥0) (T : ℝ≥0) {η : ℝ≥0∞} (hη : 0 < η) {θ : ℝ≥0}
    (hθ : 0 < θ) :
    ∃ (m : ℕ) (σ : ℕ → Ω → WithTop ℝ≥0) (a : ℝ≥0), (∀ j, IsStoppingTime 𝓕₊ (σ j)) ∧
      (∀ ω, σ 0 ω = ((0 : ℝ≥0) : WithTop ℝ≥0)) ∧
      P {ω | σ m ω ≤ T} ≤ P {ω | ρ ω ≤ T} + η ∧
      ∀ (V : ι → ℝ≥0 → Ω → ℝ) (G : κ → ℝ≥0 × Ω → ℝ) (ζ : Ω → WithTop ℝ≥0),
        (∀ i t, Measurable (V i t)) → (∀ i ω, IsRightContinuous (V i · ω)) →
        (∀ k, StronglyMeasurable[𝓕.predictable] (G k)) → (∀ k, IsLocallyBounded 𝓕 P (G k)) →
        (∀ k, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → (t : WithTop ℝ≥0) ≤ ρ ω →
          ‖G k (t, ω)‖ₑ ≤ c * supBefore V (fun _ ↦ (t : WithTop ℝ≥0)) ω) →
        IsStoppingTime 𝓕₊ ζ → ∀ j < m,
        eLpNorm (supBefore (fun _ : Unit ↦ sumInt 𝓕 P Z G) fun ω ↦ min (ζ ω) (σ (j + 1) ω)) 2 P
          ≤ a * eLpNorm (supBefore V fun ω ↦ min (ζ ω) (σ j ω)) 2 P
            + θ * eLpNorm (supBefore V fun ω ↦ min (ζ ω) (σ (j + 1) ω)) 2 P := by
  classical
  have hcomp : 𝓕₊.IsComplete P := isComplete_rightCont
  have hZ' (k : κ) : IsIntegrator 𝓕₊ P (Z k) :=
    (isIntegrator_iff_isSemimartingale_rightCont.1 (hZ k)).2.isIntegrator
  -- the size of one slice
  set n : ℝ := (Fintype.card κ : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ c := c.2
  obtain ⟨e, he0, he1, heθ⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ n * (3 * e * c) ≤ θ := by
    have hD : 0 < 3 * n * c + 1 := by positivity
    refine ⟨min 1 (θ / (3 * n * c + 1)), lt_min one_pos (div_pos hθ hD), min_le_left _ _, ?_⟩
    have h1 : min 1 ((θ : ℝ) / (3 * n * c + 1)) * (3 * n * c + 1) ≤ θ :=
      (le_div_iff₀ hD).1 (min_le_right _ _)
    have h2 : 0 ≤ min 1 ((θ : ℝ) / (3 * n * c + 1)) :=
      le_min zero_le_one (div_nonneg θ.2 hD.le)
    linarith
  set d : ℝ := e ^ 2 / 2 with hd
  have hd0 : 0 < d := by positivity
  have hde : d ≤ e := by nlinarith
  -- the decompositions with jumps at most `e / 2`, and the brackets
  choose M A hM hMa hMc hM0 hA hZe hMj using fun k ↦
    (hZ' k).exists_decomposition_abs_jump_le (half_pos he0)
  have hMi (k : κ) := (isIntegrator_of_isLocalMartingale (hM k) (hMa k)
    (hMc k)).isIntegralOperator_stochInt
  choose B hB hBM using fun k ↦ exists_isCadlagIncreasing_covariation (hMi k) (hMa k) (hMc k)
  have hBj : ∀ᵐ ω ∂P, ∀ k t, B k t ω - leftProcess (B k) (t, ω) ≤ d := by
    refine ae_all_iff.2 fun k ↦ ?_
    filter_upwards [jump_covariation_ae_eq (hMi k) (hMi k) (hMa k) (hMc k) (hMa k) (hMc k),
      hBM k, hMj k] with ω h1 h2 h3 t
    have h4 := h1 t
    rw [h2 t, show (fun t ↦ covariation (stochInt 𝓕₊ P (M k)) (stochInt 𝓕₊ P (M k)) (M k) (M k) t ω)
      = (B k · ω) from funext h2] at h4
    refine h4.trans_le ?_
    have h5 := abs_le.1 (h3 t)
    change (M k t ω - leftProcess (M k) (t, ω)) * (M k t ω - leftProcess (M k) (t, ω)) ≤ d
    nlinarith [h5.1, h5.2]
  set C : ℝ≥0 → Ω → ℝ := ∑ k, (B k + variationProcess (A k) 0) with hC
  have hCi : IsCadlagIncreasing 𝓕₊ C :=
    .sum _ fun k ↦ (hB k).add (hA k).variation
  have hCs (k : κ) {s t : ℝ≥0} (h : s ≤ t) (ω : Ω) : B k t ω - B k s ω +
      (variationProcess (A k) 0 t ω - variationProcess (A k) 0 s ω) ≤ C t ω - C s ω := by
    have h1 : C t ω - C s ω = ∑ k, (B k t ω - B k s ω +
        (variationProcess (A k) 0 t ω - variationProcess (A k) 0 s ω)) := by
      simp only [hC, Finset.sum_apply, Pi.add_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1]
    exact Finset.single_le_sum (f := fun k ↦ B k t ω - B k s ω +
        (variationProcess (A k) 0 t ω - variationProcess (A k) 0 s ω)) (fun i _ ↦ add_nonneg
      (sub_nonneg.2 ((hB i).mono ω h)) (sub_nonneg.2 ((hA i).variation.mono ω h)))
      (Finset.mem_univ k)
  have hCB (k : κ) {s t : ℝ≥0} (h : s ≤ t) (ω : Ω) : B k t ω - B k s ω ≤ C t ω - C s ω := by
    linarith [hCs k h ω, sub_nonneg.2 ((hA k).variation.mono ω h)]
  have hCV (k : κ) {s t : ℝ≥0} (h : s ≤ t) (ω : Ω) :
      variationProcess (A k) 0 t ω - variationProcess (A k) 0 s ω ≤ C t ω - C s ω := by
    linarith [hCs k h ω, sub_nonneg.2 ((hB k).mono ω h)]
  -- the slices: `C` grows by `d` from one time to the next
  obtain ⟨N, hN⟩ := exists_nat_forall_measure_le (P := P) (f := fun ω ↦ ENNReal.ofReal (C T ω))
    (hCi.measurable T).ennreal_ofReal (fun _ ↦ ENNReal.ofReal_ne_top) hη
  obtain ⟨m, hm⟩ := exists_nat_ge ((N : ℝ) / d)
  rw [div_le_iff₀ hd0] at hm
  set r : ℕ → Ω → WithTop ℝ≥0 := fun j ↦ supReachTime C (ENNReal.ofReal (j * d)) with hr
  have hrle {j : ℕ} {t : ℝ≥0} {ω : Ω} : r j ω ≤ t ↔ j * d ≤ C t ω :=
    supReachTime_le_iff_of_increasing hCi
  have hrs (j : ℕ) : IsStoppingTime 𝓕₊ (r j) :=
    isStoppingTime_supReachTime hCi.adapted hCi.rightContinuous _
  set σ : ℕ → Ω → WithTop ℝ≥0 := fun j ω ↦
    min (min (ρ ω) ((T + 1 : ℝ≥0) : WithTop ℝ≥0)) (r j ω) with hσ
  have hσs (j : ℕ) : IsStoppingTime 𝓕₊ (σ j) :=
    (hρ.min (isStoppingTime_const 𝓕₊ (T + 1))).min (hrs j)
  have hσS (j : ℕ) (ω : Ω) : σ j ω ≤ ((T + 1 : ℝ≥0) : WithTop ℝ≥0) :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hσm (j : ℕ) (ω : Ω) : σ j ω ≤ σ (j + 1) ω := by
    refine min_le_min_left _ (le_of_not_gt fun h ↦ ?_)
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 h.ne_top
    rw [← ht] at h
    refine h.not_ge (hrle.2 (le_trans ?_ (hrle.1 ht.ge)))
    push_cast
    linarith
  have hm1 : (0 : ℝ) ≤ m * d := by positivity
  refine ⟨m, σ, (n * (3 * (m * d + 1) * c)).toNNReal, hσs, fun ω ↦ ?_, ?_, ?_⟩
  · refine le_antisymm ((min_le_right _ _).trans (hrle.2 ?_)) zero_le
    rw [Nat.cast_zero, zero_mul, hCi.zero]
  · have hsub : {ω | σ m ω ≤ T} ⊆
        {ω | ρ ω ≤ T} ∪ {ω | ENNReal.ofReal (m * d) ≤ ENNReal.ofReal (C T ω)} := by
      intro ω (h : min (min (ρ ω) ((T + 1 : ℝ≥0) : WithTop ℝ≥0)) (r m ω) ≤ T)
      rcases min_le_iff.1 h with h | h
      · rcases min_le_iff.1 h with h | h
        · exact .inl h
        · exact absurd (WithTop.coe_le_coe.1 h) (not_le.2 (lt_add_one T))
      · exact .inr (ENNReal.ofReal_le_ofReal (hrle.1 h))
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans
      (add_le_add le_rfl (hN _ ?_)))
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hm
  intro V G ζ hVm hVc hGm hGb hG hζ j hj
  have hne (i : ℕ) (ω : Ω) : min (ζ ω) (σ i ω) ≠ ⊤ :=
    (((min_le_right _ _).trans (hσS i ω)).trans_lt (WithTop.coe_lt_top _)).ne
  set s : ℕ → Ω → ℝ≥0 := fun i ω ↦ (min (ζ ω) (σ i ω)).untopA with hs
  have hsc (i : ℕ) (ω : Ω) : (s i ω : WithTop ℝ≥0) = min (ζ ω) (σ i ω) :=
    WithTop.coe_untopA (hne i ω)
  have hsle (ω : Ω) : s j ω ≤ s (j + 1) ω := WithTop.coe_le_coe.1 (by
    rw [hsc, hsc]
    exact min_le_min_left _ (hσm j ω))
  have hsS (ω : Ω) : s (j + 1) ω ≤ T + 1 := WithTop.coe_le_coe.1 (by
    rw [hsc]
    exact (min_le_right _ _).trans (hσS _ ω))
  have hsst (i : ℕ) : IsStoppingTime 𝓕₊ fun ω ↦ (s i ω : WithTop ℝ≥0) := by
    simp only [hsc]
    exact hζ.min (hσs i)
  -- the growth of `C` before `s (j + 1)`
  have hC1 {ω : Ω} {t : ℝ≥0} (ht : t < s (j + 1) ω) : C t ω ≤ (j + 1) * d := by
    have h1 := (WithTop.coe_lt_coe.2 ht).trans_eq (hsc _ ω)
    have h2 := mt hrle.2 (not_le.2 (h1.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
    push_cast at h2
    exact (not_le.1 h2).le
  have hC2 {ω : Ω} {t : ℝ≥0} (h : s j ω ≤ t) (ht : t < s (j + 1) ω) :
      C t ω - C (s j ω) ω ≤ d := by
    have h1 := (WithTop.coe_lt_coe.2 ht).trans_eq (hsc _ ω)
    have h2 : r j ω ≤ s j ω := by
      by_contra h3
      have h4 : (s j ω : WithTop ℝ≥0) < min (ζ ω) (σ j ω) := by
        have h5 := (WithTop.coe_le_coe.2 h).trans_lt h1
        exact lt_min (h5.trans_le (min_le_left _ _)) (lt_min
          (h5.trans_le ((min_le_right _ _).trans (min_le_left _ _))) (not_le.1 h3))
      exact h4.ne (hsc j ω)
    linarith [hrle.1 h2, hC1 ht]
  have hj1 : ((j : ℝ) + 1) * d ≤ m * d :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hd0.le
  -- the brackets and the variations before `s (j + 1)`
  have hB1 (k : κ) : ∀ᵐ ω ∂P, B k (s (j + 1) ω) ω ≤ m * d + d := by
    filter_upwards [hBj] with ω h
    rcases eq_or_ne (s (j + 1) ω) 0 with h0 | h0
    · rw [h0, (hB k).zero]
      positivity
    · refine le_add_of_forall_lt (hB k) (pos_iff_ne_zero.2 h0) (h k _) fun t _ ht ↦ ?_
      have h1 := hCB k (zero_le : 0 ≤ t) ω
      rw [(hB k).zero, hCi.zero, sub_zero, sub_zero] at h1
      exact h1.trans ((hC1 ht).trans hj1)
  have hB2 (k : κ) : ∀ᵐ ω ∂P, B k (s (j + 1) ω) ω - B k (s j ω) ω ≤ e ^ 2 := by
    filter_upwards [hBj] with ω h
    rcases (hsle ω).eq_or_lt with h0 | h0
    · rw [h0, sub_self]
      positivity
    · have h1 := le_add_of_forall_lt (hB k) (x := B k (s j ω) ω + d) h0 (h k _) fun t h1 ht ↦ by
        linarith [hCB k h1 ω, hC2 h1 ht]
      rw [hd] at h1
      linarith
  set x : ℕ → Ω → ℝ≥0∞ := fun i ↦ supBefore V fun ω ↦ min (ζ ω) (σ i ω) with hx
  have hxm (i : ℕ) : Measurable (x i) := measurable_supBefore hVm hVc fun t ↦
    𝓕₊.le t _ ((hζ.min (hσs i)).measurableSet_gt t)
  have hxG (i : ℕ) (k : κ) : ∀ᵐ ω ∂P, ∀ u, 0 < u → u ≤ s i ω → ‖G k (u, ω)‖ₑ ≤ c * x i ω := by
    filter_upwards [hG k] with ω h u h0 hu
    have h1 := (WithTop.coe_le_coe.2 hu).trans_eq (hsc i ω)
    exact (h u h0 (h1.trans ((min_le_right _ _).trans ((min_le_left _ _).trans
      (min_le_left _ _))))).trans (mul_le_mul_right (supBefore_mono V h1) _)
  have hxn (i : ℕ) : eLpNorm (fun ω ↦ (c : ℝ≥0∞) * x i ω) 2 P ≤ c * eLpNorm (x i) 2 P :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2 ((hxm i).const_mul _).aestronglyMeasurable
      (.of_forall fun ω ↦ le_rfl)
  have hGm' (k : κ) : StronglyMeasurable[𝓕₊.predictable] (G k) :=
    (hGm k).mono (FilteredIto.CommonLift.predictable_le 𝓕.le_rightCont)
  have hGb' (k : κ) : IsLocallyBounded 𝓕₊ P (G k) := (hGb k).of_filtration_le 𝓕.le_rightCont
  have hk (k : κ) : eLpNorm (supBefore (fun _ : Unit ↦ stochInt 𝓕₊ P (Z k) (G k))
      fun ω ↦ (s (j + 1) ω : WithTop ℝ≥0)) 2 P
        ≤ ENNReal.ofReal (3 * (m * d + 1) * c) * eLpNorm (x j) 2 P
          + ENNReal.ofReal (3 * e * c) * eLpNorm (x (j + 1)) 2 P := by
    refine (eLpNorm_supBefore_stochInt_le (hZ' k) (hM k) (hMa k) (hMc k) (hA k) (hZe k) (hB k)
      (hBM k) (hGm' k) (hGb' k) hsle hsS (hsst _) ((hxm j).const_mul _) ((hxm (j + 1)).const_mul _)
      (hxG j k) (hxG (j + 1) k) (a := ENNReal.ofReal (m * d + 1)) (e := ENNReal.ofReal e)
      ?_ ?_ ?_ ?_).trans ?_
    · filter_upwards [hB1 k] with ω h
      rw [← ENNReal.ofReal_pow (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [(hB k).mono ω (hsle ω)])
    · filter_upwards [hB2 k] with ω h
      rw [← ENNReal.ofReal_pow he0.le]
      exact ENNReal.ofReal_le_ofReal h
    · intro ω t ht
      refine ENNReal.ofReal_le_ofReal (((hA k).variation.mono ω (min_le_right _ _)).trans ?_)
      have h1 := hCV k (zero_le : 0 ≤ t) ω
      rw [(hA k).variation.zero, hCi.zero, sub_zero, sub_zero] at h1
      linarith [hC1 ht]
    · intro ω t ht
      refine ENNReal.ofReal_le_ofReal ?_
      rcases le_total (s j ω) t with h | h
      · rw [min_eq_left h]
        exact (hCV k h ω).trans ((hC2 h ht).trans hde)
      · rw [min_eq_right h, sub_self]
        exact he0.le
    · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_coe_nnreal, show ENNReal.ofReal 3 = 3 by norm_num, mul_assoc _ (c : ℝ≥0∞),
        mul_assoc _ (c : ℝ≥0∞)]
      gcongr
      · exact hxn j
      · exact hxn (j + 1)
  have hae : ∀ᵐ ω ∂P, ∀ k t, stochInt 𝓕 P (Z k) (G k) t ω = stochInt 𝓕₊ P (Z k) (G k) t ω :=
    ae_all_iff.2 fun k ↦ (hZ' k).isIntegralOperator_stochInt.ae_eq_of_le
      (hZ k).isIntegralOperator_stochInt 𝓕.le_rightCont (hGm k) (hGb k)
  have hWm : Measurable (supBefore (fun _ : Unit ↦ sumInt 𝓕 P Z G)
      fun ω ↦ min (ζ ω) (σ (j + 1) ω)) :=
    measurable_supBefore (fun _ t ↦ (((isIntegrator_sumInt hZ hGm hGb).adapted t).mono
      (𝓕.le t)).measurable)
      (fun _ ω ↦ ((isIntegrator_sumInt hZ hGm hGb).cadlag ω).isRightContinuous)
      fun t ↦ 𝓕₊.le t _ ((hζ.min (hσs (j + 1))).measurableSet_gt t)
  calc eLpNorm (supBefore (fun _ : Unit ↦ sumInt 𝓕 P Z G) fun ω ↦ min (ζ ω) (σ (j + 1) ω)) 2 P
      ≤ eLpNorm (∑ k, supBefore (fun _ : Unit ↦ stochInt 𝓕₊ P (Z k) (G k))
          fun ω ↦ (s (j + 1) ω : WithTop ℝ≥0)) 2 P := by
        refine eLpNorm_mono_eNorm_ae hWm.aestronglyMeasurable ?_
        filter_upwards [hae] with ω h
        refine supBefore_le_iff.2 fun _ t ht ↦ ?_
        rw [sumInt, Finset.sum_apply, Finset.sum_apply]
        refine (eNorm_sum_le _ _).trans ?_
        rw [Finset.sum_apply]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [h k t]
        exact enorm_le_supBefore (fun _ : Unit ↦ stochInt 𝓕₊ P (Z k) (G k)) () (by rwa [hsc])
    _ ≤ ∑ k, eLpNorm (supBefore (fun _ : Unit ↦ stochInt 𝓕₊ P (Z k) (G k))
          fun ω ↦ (s (j + 1) ω : WithTop ℝ≥0)) 2 P := eLpNorm_sum_le one_le_two
    _ ≤ ∑ _k : κ, (ENNReal.ofReal (3 * (m * d + 1) * c) * eLpNorm (x j) 2 P
          + ENNReal.ofReal (3 * e * c) * eLpNorm (x (j + 1)) 2 P) :=
        Finset.sum_le_sum fun k _ ↦ hk k
    _ = ENNReal.ofReal (n * (3 * (m * d + 1) * c)) * eLpNorm (x j) 2 P
          + ENNReal.ofReal (n * (3 * e * c)) * eLpNorm (x (j + 1)) 2 P := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add, ← mul_assoc, ← mul_assoc,
          ENNReal.ofReal_mul hn0, ENNReal.ofReal_mul hn0, hn, ENNReal.ofReal_natCast]
    _ ≤ _ := by
        gcongr
        · exact le_rfl
        · rw [← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal heθ

/-! ### The Gronwall lemma -/

/-- If the supremum before `τ` has a bound which is small in `L²`, then the process is small up to
`T` with probability close to one, except where `τ ≤ T`. -/
private lemma measure_supUpTo_le_of_eLpNorm_le {V : ι → ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0}
    {x : Ω → ℝ≥0∞} (hx : ∀ ω, supBefore V τ ω ≤ x ω) {ε : ℝ≥0∞} (h0 : 0 < ε) (h1 : ε ≤ 1)
    (h : eLpNorm x 2 P ≤ ε * (ε / 8)) (T : ℝ≥0) (i : ι) :
    P {ω | ε ≤ supUpTo T (V i) ω} ≤ P {ω | τ ω ≤ T} + ε / 8 := by
  have hε : ε ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top h1
  have h2 : P {ω | ε ≤ x ω} ≤ ε / 8 := by
    have h2 := meas_ge_le_mul_pow_eLpNorm_eNorm P two_ne_zero ENNReal.ofNat_ne_top h0.ne'
      (f := x) fun h ↦ absurd h hε
    simp only [eNorm_eq_self, ENNReal.toReal_ofNat, ENNReal.rpow_two] at h2
    refine h2.trans ?_
    calc ε⁻¹ ^ 2 * eLpNorm x 2 P ^ 2 ≤ ε⁻¹ ^ 2 * (ε * (ε / 8)) ^ 2 := by gcongr
      _ = (ε / 8) ^ 2 := by
          rw [← mul_pow, ← mul_assoc, ENNReal.inv_mul_cancel h0.ne' hε, one_mul]
      _ ≤ ε / 8 := by
          rw [pow_two]
          exact mul_le_of_le_one_left' (ENNReal.div_le_of_le_mul (h1.trans (by norm_num)))
  refine (measure_mono ?_).trans
    ((measure_union_le {ω | τ ω ≤ T} {ω | ε ≤ x ω}).trans (add_le_add le_rfl h2))
  intro ω (h3 : ε ≤ supUpTo T (V i) ω)
  rcases le_or_gt (τ ω) T with h4 | h4
  · exact .inl h4
  · exact .inr ((h3.trans (supUpTo_le_iff.2 fun t ht ↦
      enorm_le_supBefore V i ((WithTop.coe_le_coe.2 ht).trans_lt h4))).trans (hx ω))

/-- The first time at which one of finitely many processes reaches the level `r`. -/
private lemma measure_iInf_supReachTime_le [Fintype ι] {V : ι → ℝ≥0 → Ω → ℝ}
    (hc : ∀ i ω, IsRightContinuous (V i · ω)) (r : ℝ≥0∞) (T : ℝ≥0) :
    P {ω | ⨅ i, supReachTime (V i) r ω ≤ T} ≤ ∑ i, P {ω | r ≤ supUpTo T (V i) ω} := by
  refine (measure_mono ?_).trans (measure_iUnion_fintype_le _ _)
  intro ω (h : ⨅ i, supReachTime (V i) r ω ≤ T)
  rcases isEmpty_or_nonempty ι with h0 | h0
  · rw [iInf_of_empty] at h
    exact absurd h (not_le.2 (WithTop.coe_lt_top T))
  · obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := fun i ↦ supReachTime (V i) r ω)
    exact mem_iUnion.2 ⟨i, (supReachTime_le_iff (hc i ω)).1 (hi.trans_le h)⟩

/-- Before one of the processes reaches the level `r` all are at most `r`. -/
private lemma supBefore_le_of_le_iInf {V : ι → ℝ≥0 → Ω → ℝ}
    (hc : ∀ i ω, IsRightContinuous (V i · ω)) {r : ℝ≥0∞} {τ : Ω → WithTop ℝ≥0} {ω : Ω}
    (h : τ ω ≤ ⨅ i, supReachTime (V i) r ω) : supBefore V τ ω ≤ r :=
  supBefore_le_iff.2 fun i _ ht ↦ (enorm_le_supUpTo (V i) le_rfl ω).trans (le_of_lt (not_le.1
    (mt (supReachTime_le_iff (hc i ω)).2 (not_le.2 (ht.trans_le (h.trans (iInf_le _ i)))))))

private lemma isStoppingTime_iInf_supReachTime [Countable ι] {V : ι → ℝ≥0 → Ω → ℝ}
    (ha : ∀ i, StronglyAdapted 𝓕 (V i)) (hc : ∀ i ω, IsRightContinuous (V i · ω)) (r : ℝ≥0∞) :
    IsStoppingTime 𝓕₊ fun ω ↦ ⨅ i, supReachTime (V i) r ω :=
  .iInf fun i ↦ isStoppingTime_supReachTime
    (fun t ↦ (ha i t).mono (𝓕.le_rightCont t)) (hc i) r

/-- A level which finitely many càdlàg processes do not reach up to `T`, with probability close to
one. -/
private lemma exists_nat_forall_measure_supUpTo_le [Fintype ι] [IsFiniteMeasure P]
    {V : ι → ℝ≥0 → Ω → ℝ} (ha : ∀ i, StronglyAdapted 𝓕 (V i)) (hc : ∀ i ω, IsCadlag (V i · ω))
    (T : ℝ≥0) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ L : ℕ, ∑ i, P {ω | (L : ℝ≥0∞) ≤ supUpTo T (V i) ω} ≤ ε := by
  choose L hL using fun i ↦ exists_nat_forall_measure_le (P := P) (f := supUpTo T (V i))
    ((measurable_supUpTo (ha i) (fun ω ↦ (hc i ω).isRightContinuous) T).mono (𝓕.le T) le_rfl)
    (fun ω ↦ (supUpTo_lt_top (hc i ω) T).ne) (ε := ε / (Fintype.card ι + 1))
    (ENNReal.div_pos hε.ne' (by finiteness))
  refine ⟨∑ i, L i, (Finset.sum_le_sum fun i _ ↦ hL i _
    (Nat.cast_le.2 (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)))).trans ?_⟩
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc (Fintype.card ι : ℝ≥0∞) * (ε / (Fintype.card ι + 1))
      ≤ (Fintype.card ι + 1) * (ε / (Fintype.card ι + 1)) := by
        gcongr
        exact le_self_add
    _ = ε := ENNReal.mul_div_cancel (by simp) (by finiteness)

/-- **A Gronwall lemma in probability.** Let `Z k`, `k ∈ κ`, be finitely many integrators for a
finite measure and a complete filtration. Let the stopping times `ρ n` of `𝓕₊` tend to infinity
almost surely, and let `c n` be constants. For each `T` and `ε > 0` there is a `δ > 0` such that the
following holds for all finite families of adapted càdlàg processes `U i` and `N i` with
`U i = N i + ∑ k, ∫ G i k dZ k`, where the integrands are predictable and locally bounded with
`|G i k t| ≤ c n sup_{s < t} |U s|` on `(0, ρ n]` for all `n`. If each `sup_{t ≤ T} |N i t|` reaches
`δ` with probability at most `δ`, then each `sup_{t ≤ T} |U i t|` reaches `ε` with probability at
most `ε`. The number `δ` depends on `Z`, `ρ`, `c`, `T`, `ε` and the number of components, not on
`U`, `N` and `G`. -/
theorem exists_forall_measure_supUpTo_le_of_eq_add [Fintype κ] [Finite ι] [IsFiniteMeasure P]
    [𝓕.IsComplete P] {Z : κ → ℝ≥0 → Ω → ℝ} (hZ : ∀ k, IsIntegrator 𝓕 P (Z k))
    {ρ : ℕ → Ω → WithTop ℝ≥0} (hρ : IsPreLocalizingSequence 𝓕₊ ρ P) (c : ℕ → ℝ≥0) (T : ℝ≥0)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ (U N : ι → ℝ≥0 → Ω → ℝ) (G : ι → κ → ℝ≥0 × Ω → ℝ),
      (∀ i, StronglyAdapted 𝓕 (U i)) → (∀ i ω, IsCadlag (U i · ω)) →
      (∀ i, StronglyAdapted 𝓕 (N i)) → (∀ i ω, IsCadlag (N i · ω)) →
      (∀ i k, StronglyMeasurable[𝓕.predictable] (G i k)) →
      (∀ i k, IsLocallyBounded 𝓕 P (G i k)) →
      (∀ i k, ∀ᵐ ω ∂P, ∀ n (t : ℝ≥0), 0 < t → (t : WithTop ℝ≥0) ≤ ρ n ω →
        ‖G i k (t, ω)‖ₑ ≤ c n * supBefore U (fun _ ↦ (t : WithTop ℝ≥0)) ω) →
      (∀ i, ∀ᵐ ω ∂P, ∀ t, U i t ω = N i t ω + sumInt 𝓕 P Z (G i) t ω) →
      (∀ i, P {ω | δ ≤ supUpTo T (N i) ω} ≤ δ) → ∀ i, P {ω | ε ≤ supUpTo T (U i) ω} ≤ ε := by
  wlog hε1 : ε ≤ 1 generalizing ε
  · obtain ⟨δ, hδ, h⟩ := this one_pos le_rfl
    refine ⟨δ, hδ, fun U N G h1 h2 h3 h4 h5 h6 h7 h8 h9 i ↦ ?_⟩
    have h10 := (not_le.1 hε1).le
    exact (measure_mono fun ω h ↦ h10.trans h).trans
      ((h U N G h1 h2 h3 h4 h5 h6 h7 h8 h9 i).trans h10)
  classical
  have := Fintype.ofFinite ι
  have hεt : ε ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hε1
  have hε8 : 0 < ε / 8 := ENNReal.div_pos hε.ne' (by norm_num)
  set q : ℝ≥0 := (Fintype.card ι : ℝ≥0) with hq
  -- the slices
  obtain ⟨n, hn⟩ := (hρ.tendsto_measure_le T |>.eventually (ge_mem_nhds hε8)).exists
  obtain ⟨θ, hθ0, hθ⟩ : ∃ θ : ℝ≥0, 0 < θ ∧ (Fintype.card ι : ℝ≥0∞) * θ ≤ 2⁻¹ :=
    let ⟨θ, h0, h⟩ := ENNReal.exists_nnreal_pos_mul_lt (ENNReal.natCast_ne_top (Fintype.card ι))
      (b := 2⁻¹) (by simp)
    ⟨θ, h0, (mul_comm _ _).trans_le h.le⟩
  obtain ⟨m, σ, a, hσ, hσ0, hσm, hs⟩ :=
    exists_slices_eLpNorm_supBefore_le (ι := ι) hZ (hρ.isStoppingTime n) (c n) T hε8 hθ0
  -- the `L²` norm of a bounded function
  set p : ℝ≥0∞ := P univ ^ (2 : ℝ≥0∞).toReal⁻¹ with hp
  have hpt : p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top P univ)
  have hpb {f : Ω → ℝ≥0∞} (hf : Measurable f) {r : ℝ≥0∞} (h : ∀ ω, f ω ≤ r) :
      eLpNorm f 2 P ≤ r * p :=
    eLpNorm_le_of_ae_eNorm_bound hf.aestronglyMeasurable (.of_forall h)
  have hmin (τ τ' : Ω → WithTop ℝ≥0) :
      P {ω | min (τ ω) (τ' ω) ≤ T} ≤ P {ω | τ ω ≤ T} + P {ω | τ' ω ≤ T} := by
    simp only [min_le_iff]
    exact measure_union_le {ω | τ ω ≤ T} {ω | τ' ω ≤ T}
  -- the constant of the estimate over `m` slices
  let D : ℕ → ℝ≥0∞ := fun j ↦ Nat.rec 0 (fun _ y ↦ 2 * (p + q * a * y)) j
  have hD (j : ℕ) : D j ≠ ∞ := by
    induction j with
    | zero => exact ENNReal.zero_ne_top
    | succ j ih => exact ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.2 ⟨hpt,
        ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top) ih⟩)
  set R : ℝ≥0∞ := D m + q + 1 with hR
  have hRt : R ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hD m, ENNReal.coe_ne_top⟩,
    ENNReal.one_ne_top⟩
  have hR0 : R ≠ 0 := by simp [hR]
  set δ : ℝ≥0∞ := ε * (ε / 8) / R with hδ
  have hδR : δ * R ≤ ε * (ε / 8) := (ENNReal.div_mul_cancel hR0 hRt).le
  have hδD : δ * D m ≤ ε * (ε / 8) := le_trans (by
    gcongr
    exact le_self_add.trans le_self_add) hδR
  have hδq : q * δ ≤ ε / 8 := by
    rw [mul_comm]
    refine le_trans ?_ (hδR.trans (mul_le_of_le_one_left' hε1))
    gcongr
    exact le_add_self.trans le_self_add
  refine ⟨δ, ENNReal.div_pos (ENNReal.mul_pos hε.ne' hε8.ne').ne' hRt, ?_⟩
  intro U N G hUa hUc hNa hNc hGm hGb hG hU hN i₀
  have hUr (i : ι) (ω : Ω) : IsRightContinuous (U i · ω) := (hUc i ω).isRightContinuous
  have hNr (i : ι) (ω : Ω) : IsRightContinuous (N i · ω) := (hNc i ω).isRightContinuous
  have hUm (i : ι) (t : ℝ≥0) : Measurable (U i t) := ((hUa i t).mono (𝓕.le t)).measurable
  -- a level which `U` does not reach up to `T`, with probability close to one
  obtain ⟨L, hL⟩ := exists_nat_forall_measure_supUpTo_le (P := P) hUa hUc T hε8
  set ζ : Ω → WithTop ℝ≥0 := fun ω ↦
    min (⨅ i, supReachTime (U i) L ω) (⨅ i, supReachTime (N i) δ ω) with hζ
  have hζs : IsStoppingTime 𝓕₊ ζ :=
    (isStoppingTime_iInf_supReachTime hUa hUr _).min (isStoppingTime_iInf_supReachTime hNa hNr _)
  set x : ℕ → Ω → ℝ≥0∞ := fun j ↦ supBefore U fun ω ↦ min (ζ ω) (σ j ω) with hx
  have hxm (j : ℕ) : Measurable (x j) := measurable_supBefore hUm hUr fun t ↦
    𝓕₊.le t _ ((hζs.min (hσ j)).measurableSet_gt t)
  have hxt (j : ℕ) : eLpNorm (x j) 2 P ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top L) hpt)
      (hpb (hxm j) fun ω ↦ ?_)
    exact supBefore_le_of_le_iInf hUr ((min_le_left _ _).trans (min_le_left _ _))
  -- the estimate, slice by slice
  have hstep (j : ℕ) (hj : j < m) :
      eLpNorm (x (j + 1)) 2 P ≤ 2 * (δ * p + q * a * eLpNorm (x j) 2 P) := by
    -- half of the norm goes to the left side
    suffices h : eLpNorm (x (j + 1)) 2 P
        ≤ δ * p + q * a * eLpNorm (x j) 2 P + eLpNorm (x (j + 1)) 2 P / 2 from
      (ENNReal.div_le_iff' two_ne_zero ENNReal.ofNat_ne_top).1
        ((ENNReal.sub_half (hxt _)).symm.trans_le (tsub_le_iff_right.2 h))
    set W : ι → Ω → ℝ≥0∞ := fun i ↦ supBefore (fun _ : Unit ↦ sumInt 𝓕 P Z (G i))
      fun ω ↦ min (ζ ω) (σ (j + 1) ω) with hW
    have h1 : ∀ᵐ ω ∂P, x (j + 1) ω ≤ ((fun _ ↦ δ) + ∑ i, W i : Ω → ℝ≥0∞) ω := by
      filter_upwards [ae_all_iff.2 hU] with ω h
      refine supBefore_le_iff.2 fun i t ht ↦ ?_
      rw [h i t, Pi.add_apply, Finset.sum_apply]
      refine (eNorm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact supBefore_le_iff.1 (supBefore_le_of_le_iInf
          (τ := fun ω ↦ min (ζ ω) (σ (j + 1) ω)) hNr ((min_le_left _ _).trans (min_le_right _ _)))
          i t ht
      · exact (enorm_le_supBefore (fun _ : Unit ↦ sumInt 𝓕 P Z (G i)) () ht).trans
          (Finset.single_le_sum (f := fun i ↦ W i ω) (fun _ _ ↦ zero_le) (Finset.mem_univ i))
    calc eLpNorm (x (j + 1)) 2 P
        ≤ eLpNorm ((fun _ ↦ δ) + ∑ i, W i : Ω → ℝ≥0∞) 2 P :=
          eLpNorm_mono_eNorm_ae (hxm _).aestronglyMeasurable h1
      _ ≤ eLpNorm (fun _ : Ω ↦ δ) 2 P + ∑ i, eLpNorm (W i) 2 P :=
          (eLpNorm_add_le one_le_two).trans (add_le_add le_rfl (eLpNorm_sum_le one_le_two))
      _ ≤ δ * p + ∑ _i : ι, (a * eLpNorm (x j) 2 P + θ * eLpNorm (x (j + 1)) 2 P) := by
          refine add_le_add (hpb measurable_const fun _ ↦ le_rfl)
            (Finset.sum_le_sum fun i _ ↦ ?_)
          exact hs U (G i) ζ hUm hUr (hGm i) (hGb i) (fun k ↦ (hG i k).mono fun ω h ↦ h n) hζs j hj
      _ = δ * p + q * a * eLpNorm (x j) 2 P
            + Fintype.card ι * θ * eLpNorm (x (j + 1)) 2 P := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add, hq, ENNReal.coe_natCast,
            add_assoc, mul_assoc, mul_assoc]
      _ ≤ δ * p + q * a * eLpNorm (x j) 2 P + eLpNorm (x (j + 1)) 2 P / 2 := by
          rw [ENNReal.div_eq_inv_mul]
          gcongr
  have hxD (j : ℕ) (hj : j ≤ m) : eLpNorm (x j) 2 P ≤ δ * D j := by
    induction j with
    | zero =>
      refine (hpb (r := 0) (hxm 0) fun ω ↦ ?_).trans_eq ?_
      · refine supBefore_le_iff.2 fun i t ht ↦ ?_
        exact absurd (ht.trans_le ((min_le_right _ _).trans_eq (hσ0 ω)))
          (not_lt.2 (WithTop.coe_le_coe.2 zero_le))
      · rw [zero_mul]
        exact (mul_zero δ).symm
    | succ j ih =>
      refine (hstep j hj).trans ((mul_le_mul_right (add_le_add le_rfl
        (mul_le_mul_right (ih (Nat.le_of_succ_le hj)) _)) _).trans_eq ?_)
      change _ = δ * (2 * (p + q * a * D j))
      ring
  -- the estimate of the probabilities
  have hζT : P {ω | min (ζ ω) (σ m ω) ≤ T} ≤ ε / 8 + ε / 8 + (ε / 8 + ε / 8) := by
    have h1 : P {ω | ζ ω ≤ T} ≤ ε / 8 + ε / 8 := by
      refine (hmin _ _).trans (add_le_add
        ((measure_iInf_supReachTime_le hUr _ T).trans hL)
        ((measure_iInf_supReachTime_le hNr _ T).trans
          ((Finset.sum_le_sum fun i _ ↦ hN i).trans ?_)))
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact hδq
    exact (hmin _ _).trans (add_le_add h1 (hσm.trans (add_le_add hn le_rfl)))
  refine (measure_supUpTo_le_of_eLpNorm_le (fun _ ↦ le_rfl) hε hε1 ((hxD m le_rfl).trans hδD) T
    i₀).trans ((add_le_add hζT le_rfl).trans ?_)
  calc ε / 8 + ε / 8 + (ε / 8 + ε / 8) + ε / 8
      ≤ ε / 8 + ε / 8 + (ε / 8 + ε / 8) + (ε / 8 + ε / 8 + (ε / 8 + ε / 8)) := by
        gcongr
        exact le_self_add.trans le_self_add
    _ = 8 * (ε / 8) := by ring
    _ = ε := ENNReal.mul_div_cancel (by norm_num) (by norm_num)

/-! ### Iterated integrals -/

/-- **Iterated integrals are summable.** Let `Z k`, `k ∈ κ`, be finitely many integrators for a
finite measure and a complete filtration. Let the stopping times `ρ l` of `𝓕₊` tend to infinity
almost surely, and let `c l` be constants. Let the finite families `U n`, `n = 0, 1, 2, …`, of
adapted càdlàg processes satisfy `U (n + 1) i = ∑ k, ∫ G n i k dZ k`, where the integrands are
predictable and locally bounded with `|G n i k t| ≤ c l sup_{s < t} |U n s|` on `(0, ρ l]` for all
`l`. Then the partial sums of `∑ n, U n i` form a Cauchy sequence uniformly on bounded intervals in
probability. -/
theorem exists_forall_measure_supUpTo_sum_Ico_le [Fintype κ] [Finite ι] [IsFiniteMeasure P]
    [𝓕.IsComplete P] {Z : κ → ℝ≥0 → Ω → ℝ} (hZ : ∀ k, IsIntegrator 𝓕 P (Z k))
    {ρ : ℕ → Ω → WithTop ℝ≥0} (hρ : IsPreLocalizingSequence 𝓕₊ ρ P) {c : ℕ → ℝ≥0}
    {U : ℕ → ι → ℝ≥0 → Ω → ℝ} {G : ℕ → ι → κ → ℝ≥0 × Ω → ℝ}
    (hUa : ∀ n i, StronglyAdapted 𝓕 (U n i)) (hUc : ∀ n i ω, IsCadlag (U n i · ω))
    (hGm : ∀ n i k, StronglyMeasurable[𝓕.predictable] (G n i k))
    (hGb : ∀ n i k, IsLocallyBounded 𝓕 P (G n i k))
    (hG : ∀ n i k, ∀ᵐ ω ∂P, ∀ l (t : ℝ≥0), 0 < t → (t : WithTop ℝ≥0) ≤ ρ l ω →
      ‖G n i k (t, ω)‖ₑ ≤ c l * supBefore (U n) (fun _ ↦ (t : WithTop ℝ≥0)) ω)
    (hU : ∀ n i, ∀ᵐ ω ∂P, ∀ t, U (n + 1) i t ω = sumInt 𝓕 P Z (G n i) t ω) (T : ℝ≥0) {ε : ℝ≥0∞}
    (hε : 0 < ε) : ∃ M : ℕ, ∀ p q, M ≤ q →
      ∀ i, P {ω | ε ≤ supUpTo T (∑ n ∈ Finset.Ico q p, U n i) ω} ≤ ε := by
  wlog hε1 : ε ≤ 1 generalizing ε
  · obtain ⟨M, h⟩ := this one_pos le_rfl
    have h10 := (not_le.1 hε1).le
    exact ⟨M, fun p q hq i ↦ (measure_mono fun ω h ↦ h10.trans h).trans ((h p q hq i).trans h10)⟩
  classical
  have := Fintype.ofFinite ι
  have hε8 : 0 < ε / 8 := ENNReal.div_pos hε.ne' (by norm_num)
  set r : ℝ≥0 := (Fintype.card ι : ℝ≥0) with hr
  obtain ⟨l, hl⟩ := (hρ.tendsto_measure_le T |>.eventually (ge_mem_nhds hε8)).exists
  obtain ⟨θ, hθ0, hθ⟩ : ∃ θ : ℝ≥0, 0 < θ ∧ (Fintype.card ι : ℝ≥0∞) * θ ≤ 2⁻¹ :=
    let ⟨θ, h0, h⟩ := ENNReal.exists_nnreal_pos_mul_lt (ENNReal.natCast_ne_top (Fintype.card ι))
      (b := 2⁻¹) (by simp)
    ⟨θ, h0, (mul_comm _ _).trans_le h.le⟩
  obtain ⟨m, σ, a, hσ, hσ0, hσm, hs⟩ :=
    exists_slices_eLpNorm_supBefore_le (ι := ι) hZ (hρ.isStoppingTime l) (c l) T hε8 hθ0
  -- the `L²` norm of a bounded function
  set e : ℝ≥0∞ := P univ ^ (2 : ℝ≥0∞).toReal⁻¹ with he
  have het : e ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top P univ)
  have heb {f : Ω → ℝ≥0∞} (hf : Measurable f) {r : ℝ≥0∞} (h : ∀ ω, f ω ≤ r) :
      eLpNorm f 2 P ≤ r * e :=
    eLpNorm_le_of_ae_eNorm_bound hf.aestronglyMeasurable (.of_forall h)
  have hUr (n : ℕ) (i : ι) (ω : Ω) : IsRightContinuous (U n i · ω) := (hUc n i ω).isRightContinuous
  have hUm (n : ℕ) (i : ι) (t : ℝ≥0) : Measurable (U n i t) :=
    ((hUa n i t).mono (𝓕.le t)).measurable
  obtain ⟨L, hL⟩ := exists_nat_forall_measure_supUpTo_le (P := P) (hUa 0) (hUc 0) T hε8
  set ζ : Ω → WithTop ℝ≥0 := fun ω ↦ ⨅ i, supReachTime (U 0 i) L ω with hζ
  have hζs : IsStoppingTime 𝓕₊ ζ := isStoppingTime_iInf_supReachTime (hUa 0) (hUr 0) _
  set x : ℕ → ℕ → Ω → ℝ≥0∞ := fun n j ↦ supBefore (U n) fun ω ↦ min (ζ ω) (σ j ω) with hx
  have hxm (n j : ℕ) : Measurable (x n j) := measurable_supBefore (hUm n) (hUr n) fun t ↦
    𝓕₊.le t _ ((hζs.min (hσ j)).measurableSet_gt t)
  have hx0 (j : ℕ) : eLpNorm (x 0 j) 2 P ≤ L * e :=
    heb (hxm 0 j) fun ω ↦ supBefore_le_of_le_iInf (hUr 0) (min_le_left _ _)
  have hstep (n j : ℕ) (hj : j < m) : eLpNorm (x (n + 1) (j + 1)) 2 P
      ≤ r * a * eLpNorm (x n j) 2 P + 2⁻¹ * eLpNorm (x n (j + 1)) 2 P := by
    set W : ι → Ω → ℝ≥0∞ := fun i ↦ supBefore (fun _ : Unit ↦ sumInt 𝓕 P Z (G n i))
      fun ω ↦ min (ζ ω) (σ (j + 1) ω) with hW
    have h1 : ∀ᵐ ω ∂P, x (n + 1) (j + 1) ω ≤ (∑ i, W i) ω := by
      filter_upwards [ae_all_iff.2 (hU n)] with ω h
      refine supBefore_le_iff.2 fun i t ht ↦ ?_
      rw [h i t, Finset.sum_apply]
      exact (enorm_le_supBefore (fun _ : Unit ↦ sumInt 𝓕 P Z (G n i)) () ht).trans
        (Finset.single_le_sum (f := fun i ↦ W i ω) (fun _ _ ↦ zero_le) (Finset.mem_univ i))
    calc eLpNorm (x (n + 1) (j + 1)) 2 P ≤ eLpNorm (∑ i, W i) 2 P :=
          eLpNorm_mono_eNorm_ae (hxm _ _).aestronglyMeasurable h1
      _ ≤ ∑ i, eLpNorm (W i) 2 P := eLpNorm_sum_le one_le_two
      _ ≤ ∑ _i : ι, (a * eLpNorm (x n j) 2 P + θ * eLpNorm (x n (j + 1)) 2 P) :=
          Finset.sum_le_sum fun i _ ↦ hs (U n) (G n i) ζ (hUm n) (hUr n) (hGm n i) (hGb n i)
            (fun k ↦ (hG n i k).mono fun ω h ↦ h l) hζs j hj
      _ = r * a * eLpNorm (x n j) 2 P + Fintype.card ι * θ * eLpNorm (x n (j + 1)) 2 P := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add, hr, ENNReal.coe_natCast,
            mul_assoc, mul_assoc]
      _ ≤ _ := by gcongr
  -- the sums over `n`, slice by slice
  have hsum (j : ℕ) (hj : j ≤ m) :
      ∃ D ≠ ∞, ∀ N, ∑ n ∈ Finset.range N, eLpNorm (x n j) 2 P ≤ D := by
    induction j with
    | zero =>
      refine ⟨0, ENNReal.zero_ne_top, fun N ↦ (Finset.sum_eq_zero fun n _ ↦ ?_).le⟩
      refine nonpos_iff_eq_zero.1 ((heb (r := 0) (hxm n 0) fun ω ↦ ?_).trans_eq (zero_mul _))
      exact supBefore_le_iff.2 fun i t ht ↦ absurd (ht.trans_le ((min_le_right _ _).trans_eq
        (hσ0 ω))) (not_lt.2 (WithTop.coe_le_coe.2 zero_le))
    | succ j ih =>
      obtain ⟨D, hD, h⟩ := ih (Nat.le_of_succ_le hj)
      set A : ℝ≥0∞ := L * e + r * a * D with hA
      refine ⟨2 * A, ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.add_ne_top.2
        ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top L) het, ENNReal.mul_ne_top
          (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top) hD⟩), fun N ↦ ?_⟩
      induction N with
      | zero => exact (Finset.sum_range_zero _).trans_le zero_le
      | succ N ihN =>
        rw [Finset.sum_range_succ']
        calc ∑ n ∈ Finset.range N, eLpNorm (x (n + 1) (j + 1)) 2 P + eLpNorm (x 0 (j + 1)) 2 P
            ≤ ∑ n ∈ Finset.range N, (r * a * eLpNorm (x n j) 2 P
                + 2⁻¹ * eLpNorm (x n (j + 1)) 2 P) + L * e :=
              add_le_add (Finset.sum_le_sum fun n _ ↦ hstep n j hj) (hx0 _)
          _ = r * a * ∑ n ∈ Finset.range N, eLpNorm (x n j) 2 P
                + 2⁻¹ * ∑ n ∈ Finset.range N, eLpNorm (x n (j + 1)) 2 P + L * e := by
              rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          _ ≤ r * a * D + 2⁻¹ * (2 * A) + L * e := by
              gcongr
              exact h N
          _ = 2 * A := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul,
                two_mul, hA]
              ring
  obtain ⟨D, hD, hDs⟩ := hsum m le_rfl
  have htail := ENNReal.tendsto_sum_nat_add (fun n ↦ eLpNorm (x n m) 2 P)
    (ne_top_of_le_ne_top hD (ENNReal.tsum_le_of_sum_range_le hDs))
  obtain ⟨M, hM⟩ := eventually_atTop.1 (htail.eventually
    (ge_mem_nhds (ENNReal.mul_pos hε.ne' hε8.ne')))
  refine ⟨M, fun p q hq i ↦ ?_⟩
  have h1 : P {ω | min (ζ ω) (σ m ω) ≤ T} ≤ ε / 8 + (ε / 8 + ε / 8) := by
    simp only [min_le_iff]
    exact (measure_union_le {ω | ζ ω ≤ T} {ω | σ m ω ≤ T}).trans (add_le_add
      ((measure_iInf_supReachTime_le (hUr 0) _ T).trans hL)
      (hσm.trans (add_le_add hl le_rfl)))
  have h2 : eLpNorm (∑ n ∈ Finset.Ico q p, x n m) 2 P ≤ ε * (ε / 8) := by
    refine (eLpNorm_sum_le one_le_two).trans (le_trans ?_ (hM q hq))
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [add_comm q]
    exact sum_le_tsum _
  have h3 (ω : Ω) : supBefore (fun i ↦ ∑ n ∈ Finset.Ico q p, U n i)
      (fun ω ↦ min (ζ ω) (σ m ω)) ω ≤ (∑ n ∈ Finset.Ico q p, x n m) ω := by
    refine supBefore_le_iff.2 fun i t ht ↦ ?_
    simp only [Finset.sum_apply]
    exact (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ enorm_le_supBefore (U n) i ht)
  refine (measure_supUpTo_le_of_eLpNorm_le h3 hε hε1 h2 T i).trans ((add_le_add h1 le_rfl).trans ?_)
  calc ε / 8 + (ε / 8 + ε / 8) + ε / 8
      ≤ ε / 8 + (ε / 8 + ε / 8) + ε / 8 + (ε / 8 + ε / 8 + (ε / 8 + ε / 8)) := le_self_add
    _ = 8 * (ε / 8) := by ring
    _ = ε := ENNReal.mul_div_cancel (by norm_num) (by norm_num)

end MathFinLib
