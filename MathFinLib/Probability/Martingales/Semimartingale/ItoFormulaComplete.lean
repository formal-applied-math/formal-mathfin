/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Martingales.Semimartingale.ItoFormula
public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoFormulaTime
public import MathFinLib.Probability.Martingales.Semimartingale.LocalMartingaleIntegral
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Itô's formula for a complete filtration, and its consequences

If the filtration is complete, null sets do not matter. In Itô's formula on an open set `D` it is
enough that almost all paths stay in `D` with their left limits. The operators in the formula exist:
the continuous part `[X, Y]ᶜ` of the covariation is, up to indistinguishability, a continuous
process of finite variation, and the integral against it is the Stieltjes integral along the paths.
The integrands `∂ᵢf (X₋)` are predictable and locally bounded: this is proved in
`stronglyMeasurable_comp_leftVector` and `isLocallyBounded_comp_leftVector`. Completeness is used
for the null set of paths which leave `D`. Right-continuity of the filtration is not used.

* For continuous semimartingales, given by a continuous local martingale and a continuous process of
  finite variation, there are no jumps, and the formula holds with the library's integral
  `IsSemimartingaleIntegral`.
* The image `f (X)` of finitely many semimartingales with jumps is a semimartingale, if all paths
  stay in `D` with their left limits.

The formula here has no time variable. The time can be one of the processes `X i`, if `f` is twice
continuously differentiable in the time too. For `f` once differentiable in time there is
`ito_formula_cadlag_continuousPart`, which asks for all paths in `D`.

## Main results

* `ito_formula_cadlag_continuousPart_of_ae_mem`: Itô's formula on an open set for almost all paths.
* `ito_formula_cadlag_real`: the formula for one real process.
* `exists_isIntegralOperator_covariationContinuousPart`: the continuous part of the covariation has
  an integral operator.
* `exists_isFiniteVariationProcess_covariationContinuousPart`: it is a continuous process of finite
  variation.
* `ito_formula_isSemimartingaleDecomposition`: Itô's formula for continuous semimartingales.
* `IsIntegralOperator.localItoMod_ae_eq`: the local Itô integral of a continuous adapted process is
  its integral by an integral operator of the Brownian motion.
* `exists_isLocalMartingale_localItoMod_ae_eq`: one local martingale on the half-line is the local
  Itô integral on every horizon.
* `IsIntegralOperator.isSemimartingale`: the integral against a semimartingale is a semimartingale.
* `isSemimartingale_comp`: `f (X)` is a semimartingale, if the `X i` are.

## References

* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapter II,
  section 7
* [J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*][JacodShiryaev2003],
  chapter I, §4e
* [D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*][RevuzYor], IV.3

## Tags

Itô formula, semimartingale, jumps, càdlàg process, continuous semimartingale, finite variation,
complete filtration, MSC 60H05, MSC 60G48
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set Function
open MathFinLib.FilteredIto.CommonIto MathFinLib.ItoIntegralL2
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-! ### Almost all paths in the open set -/

section Vector

variable {ι : Type*} {X : ι → ℝ≥0 → Ω → ℝ} {D : Set (ι → ℝ)}

/-- The left limits at the state `ω` depend only on the paths for `ω`. -/
theorem leftVector_congr {X' : ι → ℝ≥0 → Ω → ℝ} {ω : Ω} (h : ∀ i t, X i t ω = X' i t ω)
    (t : ℝ≥0) : leftVector X (t, ω) = leftVector X' (t, ω) :=
  funext fun i ↦ by simp only [leftVector, leftProcess, h]

/-- If almost all paths of finitely many adapted càdlàg processes stay in `D` with their left limits
and the filtration is complete, then there are indistinguishable adapted càdlàg processes for which
all paths do. If `P` is the zero measure, `D` can be empty. -/
theorem exists_forall_mem_of_ae_mem [Finite ι] [𝓕.IsComplete P] [NeZero P]
    (hX : ∀ i, StronglyAdapted 𝓕 (X i)) (hXc : ∀ i ω, IsCadlag (X i · ω))
    (hXD : ∀ᵐ ω ∂P, ∀ t, (X · t ω) ∈ D ∧ leftVector X (t, ω) ∈ D) :
    ∃ X' : ι → ℝ≥0 → Ω → ℝ, (∀ i, StronglyAdapted 𝓕 (X' i)) ∧ (∀ i ω, IsCadlag (X' i · ω)) ∧
      (∀ t ω, (X' · t ω) ∈ D ∧ leftVector X' (t, ω) ∈ D) ∧
      ∀ᵐ ω ∂P, ∀ i t, X i t ω = X' i t ω := by
  have := Fintype.ofFinite ι
  obtain ⟨ω₀, h0⟩ := hXD.exists
  obtain ⟨A, hA, hp, h⟩ := exists_stronglyAdapted_forall_of_ae (P := P) (𝓕 := 𝓕)
    (A := fun t ω ↦ (X · t ω))
    (fun t ↦ (@measurable_pi_iff _ _ _ (𝓕 t) _ _).2 (fun i ↦ (hX i t).measurable)
      |>.stronglyMeasurable)
    (p := fun y ↦ (∀ i, IsCadlag (y · i)) ∧ ∀ t, y t ∈ D ∧ (fun i ↦ leftLim (y · i) t) ∈ D)
    (c := fun _ ↦ (X · 0 ω₀)) ⟨fun i ↦ .const, fun t ↦ ⟨(h0 0).1, by
      simpa only [continuous_const.continuousWithinAt.leftLim_eq] using (h0 0).1⟩⟩
    (hXD.mono fun ω hω ↦ ⟨fun i ↦ hXc i ω, hω⟩)
  exact ⟨fun i t ω ↦ A t ω i, fun i t ↦ (continuous_apply i).comp_stronglyMeasurable (hA t),
    fun i ω ↦ (hp ω).1 i, fun t ω ↦ (hp ω).2 t, h.mono fun ω hω i t ↦ congrFun (hω t) i⟩

/-- A Borel function of the left limits of adapted càdlàg processes is predictable. -/
theorem stronglyMeasurable_comp_leftVector (hX : ∀ i, StronglyAdapted 𝓕 (X i))
    (hXc : ∀ i ω, IsCadlag (X i · ω)) {u : (ι → ℝ) → ℝ} (hu : Measurable u) :
    StronglyMeasurable[𝓕.predictable] fun z ↦ u (leftVector X z) :=
  let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  (hu.comp (measurable_pi_iff.2 fun i ↦
    (stronglyMeasurable_leftProcess (hX i) (hXc i)).measurable)).stronglyMeasurable

/-- A function which is continuous on `D`, taken at the left limits of finitely many adapted càdlàg
processes, is locally bounded, if almost all paths stay in `D` with their left limits and the
filtration is complete. -/
theorem isLocallyBounded_comp_leftVector [Finite ι] [𝓕.IsComplete P]
    (hX : ∀ i, StronglyAdapted 𝓕 (X i)) (hXc : ∀ i ω, IsCadlag (X i · ω))
    (hXD : ∀ᵐ ω ∂P, ∀ t, (X · t ω) ∈ D ∧ leftVector X (t, ω) ∈ D) {u : (ι → ℝ) → ℝ}
    (hu : ContinuousOn u D) : IsLocallyBounded 𝓕 P fun z ↦ u (leftVector X z) := by
  rcases eq_zero_or_neZero P with rfl | hP
  · exact IsLocallyBounded.congr_ae (H := 0) (isLocallyBounded_of_bounded (c := 0) (by simp))
      (by simp)
  obtain ⟨X', hX', hXc', hXD', h⟩ := exists_forall_mem_of_ae_mem hX hXc hXD
  exact (isPredictable_isLocallyBounded_comp_leftVector hX' hXc' hXD' (φ := fun p ↦ u p.2)
    (hu.comp continuousOn_snd fun _ hp ↦ hp.2)).2.congr_ae
      (h.mono fun ω hω t ↦ by rw [leftVector_congr hω])

section Formula

variable {I : ι → (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ}
  {L : ι → ι → (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ} {f : (ι → ℝ) → ℝ}

/-- Two functions of the left limits of indistinguishable processes have indistinguishable
integrals. -/
private lemma ae_integral_comp_leftVector_eq [Finite ι] [𝓕.IsComplete P]
    {X' : ι → ℝ≥0 → Ω → ℝ} (hX : ∀ i, StronglyAdapted 𝓕 (X i))
    (hXc : ∀ i ω, IsCadlag (X i · ω)) (hX' : ∀ i, StronglyAdapted 𝓕 (X' i))
    (hXc' : ∀ i ω, IsCadlag (X' i · ω)) (hXD : ∀ t ω, (X' · t ω) ∈ D ∧ leftVector X' (t, ω) ∈ D)
    (h : ∀ᵐ ω ∂P, ∀ i t, X i t ω = X' i t ω) {W : ℝ≥0 → Ω → ℝ}
    {J : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ} (hJ : IsIntegralOperator 𝓕 P W J) {u : (ι → ℝ) → ℝ}
    (hu : Measurable u) (huD : ContinuousOn u D) :
    ∀ᵐ ω ∂P, ∀ t, J (fun z ↦ u (leftVector X' z)) t ω = J (fun z ↦ u (leftVector X z)) t ω := by
  have h1 : ∀ᵐ ω ∂P, ∀ t, leftVector X (t, ω) = leftVector X' (t, ω) :=
    h.mono fun ω hω ↦ leftVector_congr hω
  have hb := isLocallyBounded_comp_leftVector (P := P) hX' hXc' (.of_forall fun ω t ↦ hXD t ω) huD
  filter_upwards [hJ.ae_eq_of_ae_eqOn ((isLocalizingSequence_const_top 𝓕 P).isStoppingTime 0)
    (stronglyMeasurable_comp_leftVector hX' hXc' hu) hb
    (stronglyMeasurable_comp_leftVector hX hXc hu)
    (hb.congr_ae (h1.mono fun ω hω t ↦ by rw [hω])) (h1.mono fun ω hω t _ _ ↦ by rw [hω])]
    with ω h2 t using h2 t le_top

private lemma measurable_pd [Finite ι] [DecidableEq ι] (f : (ι → ℝ) → ℝ) (i : ι) :
    Measurable (pd f i) :=
  have := Fintype.ofFinite ι
  measurable_fderiv_apply_const ℝ f _

private lemma measurable_pd2 [Finite ι] [DecidableEq ι] (f : (ι → ℝ) → ℝ) (i j : ι) :
    Measurable (pd2 f i j) :=
  have := Fintype.ofFinite ι
  (ContinuousLinearMap.measurable_apply _).comp
    ((ContinuousLinearMap.measurable_apply _).comp (measurable_fderiv ℝ (fderiv ℝ f)))

/-- **Itô's formula for processes with jumps, with the continuous part of the covariation, on an
open set, for almost all paths.** The hypotheses are those of `ito_formula_cadlag_continuousPart`,
except that `f` depends on the space variable only, that only almost all paths have to stay in the
open set `D` with their left limits, and that the filtration is complete. The formula holds for all
times at once. The values of `f` and of its derivatives outside `D` play no role. -/
theorem ito_formula_cadlag_continuousPart_of_ae_mem [Fintype ι] [DecidableEq ι]
    [IsFiniteMeasure P] [𝓕.IsComplete P]
    (hI : ∀ i, IsIntegralOperator 𝓕 P (X i) (I i)) (hX : ∀ i, StronglyAdapted 𝓕 (X i))
    (hXc : ∀ i ω, IsCadlag (X i · ω))
    (hL : ∀ i j, IsIntegralOperator 𝓕 P (covariationContinuousPart (I i) (I j) (X i) (X j)) (L i j))
    (hD : IsOpen D) (hf : ContDiffOn ℝ 2 f D)
    (hXD : ∀ᵐ ω ∂P, ∀ t, (X · t ω) ∈ D ∧ leftVector X (t, ω) ∈ D) : ∀ᵐ ω ∂P, ∀ t,
      Summable (fun s : Ioc 0 t ↦ f (X · s ω) - f (leftVector X (s, ω))
        - ∑ i, pd f i (leftVector X (s, ω)) * (X i s ω - leftProcess (X i) (s, ω))) ∧
      f (X · t ω) = f (X · 0 ω) + ∑ i, I i (fun z ↦ pd f i (leftVector X z)) t ω
        + (1 / 2) * ∑ i, ∑ j, L i j (fun z ↦ pd2 f i j (leftVector X z)) t ω
        + ∑' s : Ioc 0 t, (f (X · s ω) - f (leftVector X (s, ω))
          - ∑ i, pd f i (leftVector X (s, ω)) * (X i s ω - leftProcess (X i) (s, ω))) := by
  rcases eq_zero_or_neZero P with rfl | hP
  · simp
  obtain ⟨X', hX', hXc', hXD', h⟩ := exists_forall_mem_of_ae_mem hX hXc hXD
  have h' (i : ι) : ∀ᵐ ω ∂P, ∀ t, X i t ω = X' i t ω := h.mono fun ω hω ↦ hω i
  have hI' (i : ι) : IsIntegralOperator 𝓕 P (X' i) (I i) :=
    (hI i).iff_of_sub_zero.2 ((h' i).mono fun ω hω t ↦ by rw [hω, hω])
  have hL' (i j : ι) :
      IsIntegralOperator 𝓕 P (covariationContinuousPart (I i) (I j) (X' i) (X' j)) (L i j) := by
    refine (hL i j).iff_of_sub_zero.2 ?_
    filter_upwards [covariation_ae_eq (hI i) (hI' i) (hI j) (hI' j) (hX i) (hXc i)
      (hX' i) (hXc' i) (hX j) (hXc j) (hX' j) (hXc' j) (h' i) (h' j), h' i, h' j] with ω h1 h2 h3 t
    simp only [covariationContinuousPart, leftProcess, h1, h2, h3]
  filter_upwards [ae_all_iff.2 fun N : ℕ ↦ ito_formula_cadlag_continuousPart hI' hX' hXc' hL' hD
      (isC12On_of_contDiffOn hD hf N) hXD', h,
    ae_all_iff.2 fun i ↦ ae_integral_comp_leftVector_eq hX hXc hX' hXc' hXD' h (hI i)
      (measurable_pd f i) (continuousOn_pd hD hf i),
    ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ ae_integral_comp_leftVector_eq hX hXc hX' hXc' hXD' h
      (hL i j) (measurable_pd2 f i j) (continuousOn_pd2 hD hf i j)] with ω h1 h2 h3 h4 t
  have h5 := h1 ⌈t⌉₊ t (Nat.le_ceil t)
  simp only [Pi.zero_apply, integral_zero, add_zero] at h5
  simpa only [h3, h4, leftProcess, ← leftVector_congr h2, ← h2] using h5

end Formula

end Vector

/-! ### The continuous part of the covariation as a process -/

section ContinuousPart

variable {X Y : ℝ≥0 → Ω → ℝ} {I J : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ}

private theorem abs_fst_mul_snd_le_norm_sq (w : ℝ × ℝ) : |w.1 * w.2| ≤ ‖w‖ ^ 2 := by
  rw [abs_mul, pow_two]
  exact mul_le_mul (norm_fst_le w) (norm_snd_le w) (abs_nonneg _) (norm_nonneg _)

/-- The product of the coordinates of `w`, made small of third order near `w = 0`. -/
private noncomputable def truncMul (N : ℕ) (w : ℝ × ℝ) : ℝ := w.1 * w.2 * min 1 (N * ‖w‖)

private lemma abs_truncMul_le (N : ℕ) (w : ℝ × ℝ) : |truncMul N w| ≤ |w.1 * w.2| := by
  have h0 : 0 ≤ min 1 (N * ‖w‖) := le_min zero_le_one (by positivity)
  rw [truncMul, abs_mul, abs_of_nonneg h0]
  exact mul_le_of_le_one_right (abs_nonneg _) (min_le_left _ _)

private lemma tendsto_truncMul (w : ℝ × ℝ) :
    Tendsto (fun N ↦ truncMul N w) atTop (𝓝 (w.1 * w.2)) := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [truncMul]
  refine tendsto_const_nhds.congr' ?_
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (norm_pos_iff.2 hw)
  filter_upwards [h.eventually_ge_atTop 1] with N hN
  rw [truncMul, min_eq_left hN, mul_one]

/-- An almost sure limit of functions which are measurable for `m` up to null sets is measurable for
`m` up to a null set. -/
theorem aestronglyMeasurable_of_ae_tendsto {m : MeasurableSpace Ω} {u : ℕ → Ω → ℝ}
    {v : Ω → ℝ} (hu : ∀ k, AEStronglyMeasurable[m] (u k) P)
    (h : ∀ᵐ ω ∂P, Tendsto (u · ω) atTop (𝓝 (v ω))) : AEStronglyMeasurable[m] v P := by
  refine ⟨fun ω ↦ limUnder atTop fun k ↦ (hu k).mk _ ω,
    StronglyMeasurable.limUnder fun k ↦ (hu k).stronglyMeasurable_mk, ?_⟩
  filter_upwards [h, ae_all_iff.2 fun k ↦ (hu k).ae_eq_mk] with ω h1 h2
  simp only [h2] at h1
  exact h1.limUnder_eq.symm

/-- The sum of the products of the jumps of two processes up to the time `t` is known at the time
`t`, up to a null set. -/
theorem aestronglyMeasurable_tsum_jump_mul [IsFiniteMeasure P] (hI : IsIntegralOperator 𝓕 P X I)
    (hJ : IsIntegralOperator 𝓕 P Y J) (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω))
    (hY : StronglyAdapted 𝓕 Y) (hYc : ∀ ω, IsCadlag (Y · ω)) (t : ℝ≥0) :
    AEStronglyMeasurable[𝓕 t] (fun ω ↦ ∑' s : Ioc 0 t,
      (X s ω - leftProcess X (s, ω)) * (Y s ω - leftProcess Y (s, ω))) P := by
  have hg := isGridSequence_dyadic
  set g : ℕ → ℕ → ℝ≥0 := fun m i ↦ i / 2 ^ m
  set n : ℕ → ℕ := fun m ↦ m * 2 ^ m
  obtain ⟨φ, hφ, hA⟩ := (tendstoUcp_productSum hI hI hX hXc hX hXc hg).exists_subseq_ae_tendsto
  obtain ⟨ψ, hψ, hB⟩ := ((tendstoUcp_productSum hJ hJ hY hYc hY hYc hg).comp
    hφ).exists_subseq_ae_tendsto
  have hg' := hg.comp (hφ.comp hψ)
  set x : Ω → ℝ≥0 → ℝ × ℝ := fun ω s ↦ (X s ω, Y s ω) with hxdef
  have hx (ω : Ω) : IsCadlag (x ω) := ⟨fun s ↦ ((hXc ω).isRightContinuous s).prodMk
    ((hYc ω).isRightContinuous s), fun s ↦ ⟨_, ((hXc ω).tendsto_nhdsLT_leftLim s).prodMk_nhds
      ((hYc ω).tendsto_nhdsLT_leftLim s)⟩⟩
  have hxl (ω : Ω) (s : ℝ≥0) : leftLim (x ω) s = (leftProcess X (s, ω), leftProcess Y (s, ω)) := by
    rcases eq_or_neBot (𝓝[<] s) with h | h
    · simp only [leftProcess, leftLim_eq_of_eq_bot _ h, hxdef]
    · exact leftLim_eq_of_tendsto (((hXc ω).tendsto_nhdsLT_leftLim s).prodMk_nhds
        ((hYc ω).tendsto_nhdsLT_leftLim s))
  -- the jumps with the small ones damped, as limits along the grids
  have h1 (N : ℕ) : AEStronglyMeasurable[𝓕 t] (fun ω ↦ ∑' s : Ioc 0 t,
      truncMul N (x ω s - leftLim (x ω) s)) P := by
    have hc : Continuous (truncMul N) := by
      unfold truncMul
      fun_prop
    refine aestronglyMeasurable_of_ae_tendsto (u := fun m ω ↦
      ∑ k ∈ Finset.range (n (φ (ψ m))), truncMul N (x ω (min (g (φ (ψ m)) (k + 1)) t)
        - x ω (min (g (φ (ψ m)) k) t))) (fun m ↦ ?_) ?_
    · have h2 (r : ℝ≥0) : StronglyMeasurable[𝓕 t] fun ω ↦ x ω (min r t) :=
        ((hX _).mono (𝓕.mono (min_le_right _ _))).prodMk
          ((hY _).mono (𝓕.mono (min_le_right _ _)))
      exact (Finset.stronglyMeasurable_fun_sum _ fun k _ ↦
        hc.comp_stronglyMeasurable ((h2 _).sub (h2 _))).aestronglyMeasurable
    · filter_upwards [hA, hB] with ω hA hB
      refine (hg'.summable_and_tendsto_sum_remainder (hx ω) (t := t)
        (ρ := fun _ u v ↦ truncMul N (v - u)) (by fun_prop) (fun R ε hε ↦
          ⟨ε / (N + 1), by positivity, fun s _ u v _ _ huv ↦ ?_⟩)
        (C := covariation I I X X t ω + covariation J J Y Y t ω + 1) ?_).2
      · have h3 : N * ‖v - u‖ ≤ ε := by
          rw [le_div_iff₀ (by positivity)] at huv
          nlinarith [norm_nonneg (v - u)]
        have h4 : 0 ≤ min 1 (N * ‖v - u‖) := le_min zero_le_one (by positivity)
        rw [truncMul, abs_mul, abs_of_nonneg h4, mul_comm]
        exact mul_le_mul ((min_le_right _ _).trans h3) (abs_fst_mul_snd_le_norm_sq _)
          (abs_nonneg _) hε.le
      · filter_upwards [(((hA t).comp hψ).add (hB t)).eventually_le_const (lt_add_one _)] with m hm
        refine le_trans ?_ hm
        simp only [comp_apply, productSum, pathProductSum, cellProduct, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [Prod.norm_def, ← pow_two, ← pow_two]
        rcases max_choice ‖(x ω (min (g (φ (ψ m)) (k + 1)) t) - x ω (min (g (φ (ψ m)) k) t)).1‖
          ‖(x ω (min (g (φ (ψ m)) (k + 1)) t) - x ω (min (g (φ (ψ m)) k) t)).2‖ with h | h
        all_goals
          rw [h, Real.norm_eq_abs, sq_abs]
          simp only [hxdef, Prod.fst_sub, Prod.snd_sub]
        · exact le_add_of_nonneg_right (sq_nonneg _)
        · exact le_add_of_nonneg_left (sq_nonneg _)
  -- remove the damping
  refine aestronglyMeasurable_of_ae_tendsto h1 ?_
  filter_upwards [ae_tsum_sq_jump_le_covariation_self hI hX hXc,
    ae_tsum_sq_jump_le_covariation_self hJ hY hYc] with ω h2 h3
  have h4 : Summable fun s : Ioc 0 t ↦
      |(X s ω - leftProcess X (s, ω)) * (Y s ω - leftProcess Y (s, ω))| := by
    refine ((h2 t).1.add (h3 t).1).of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun s ↦ ?_
    change |(X s ω - leftLim (X · ω) s) * (Y s ω - leftLim (Y · ω) s)| ≤ _
    rw [abs_mul, ← sq_abs, ← sq_abs (Y s ω - _)]
    nlinarith [sq_nonneg (|X s ω - leftLim (X · ω) s| - |Y s ω - leftLim (Y · ω) s|),
      sq_nonneg |X s ω - leftLim (X · ω) s|, sq_nonneg |Y s ω - leftLim (Y · ω) s|]
  have h5 (s : ℝ≥0) : x ω s - leftLim (x ω) s
      = (X s ω - leftProcess X (s, ω), Y s ω - leftProcess Y (s, ω)) := by
    rw [hxl]
    rfl
  refine tendsto_tsum_of_dominated_convergence h4 (fun s ↦ ?_) (.of_forall fun N s ↦ ?_)
  · rw [h5]
    exact tendsto_truncMul (X s ω - leftProcess X (s, ω), Y s ω - leftProcess Y (s, ω))
  · rw [h5]
    exact abs_truncMul_le N (X s ω - leftProcess X (s, ω), Y s ω - leftProcess Y (s, ω))

/-- The continuous part of the covariation starts at `0`, is continuous and has locally bounded
variation, along almost every path. -/
private lemma ae_continuous_covariationContinuousPart {ι : Type*} [Finite ι] [IsFiniteMeasure P]
    {X : ι → ℝ≥0 → Ω → ℝ} {I : ι → (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hI : ∀ i, IsIntegralOperator 𝓕 P (X i) (I i)) (hX : ∀ i, StronglyAdapted 𝓕 (X i))
    (hXc : ∀ i ω, IsCadlag (X i · ω)) (i j : ι) : ∀ᵐ ω ∂P,
      covariationContinuousPart (I i) (I j) (X i) (X j) 0 ω = 0 ∧
      Continuous (covariationContinuousPart (I i) (I j) (X i) (X j) · ω) ∧
      LocallyBoundedVariationOn (covariationContinuousPart (I i) (I j) (X i) (X j) · ω) univ := by
  have := Fintype.ofFinite ι
  have hg := isGridSequence_dyadic
  set g : ℕ → ℕ → ℝ≥0 := fun m i ↦ i / 2 ^ m
  set n : ℕ → ℕ := fun m ↦ m * 2 ^ m
  obtain ⟨φ, hφ, h1⟩ := exists_subseq_ae_tendsto_of_tendstoUcp fun p : ι × ι ↦
    tendstoUcp_productSum (hI p.1) (hI p.2) (hX _) (hXc _) (hX _) (hXc _) hg
  replace hg := hg.comp hφ.tendsto_atTop
  filter_upwards [h1, ae_covariation_zero (hI i) (hI j) (hX i) (hXc i) (hX j) (hXc j),
    ae_all_iff.2 fun i ↦ jump_covariation_ae_eq (hI i) (hI i) (hX i) (hXc i) (hX i) (hXc i)]
    with ω h1 h2 h3
  obtain ⟨hx, hxl⟩ := isCadlag_vector fun i ↦ hXc i ω
  have h4 (T : ℝ≥0) : HasCovariationAlong (fun m ↦ g (φ m)) (fun m ↦ n (φ m)) T (fun s ↦ (X · s ω))
      (fun i j s ↦ covariation (I i) (I j) (X i) (X j) s ω) :=
    ⟨fun i j s _ ↦ h1 (i, j) s, fun i ↦ (isCadlag_covariation (hI i) (hI i) (hX i) (hXc i)
      (hX i) (hXc i) ω).isRightContinuous.isRightContinuousOn⟩
  have h5 (T : ℝ≥0) (i : ι) (s : ℝ≥0) (_ : s ∈ Ioc 0 T) :
      covariation (I i) (I i) (X i) (X i) s ω
        - leftLim (covariation (I i) (I i) (X i) (X i) · ω) s
      = (X i s ω - leftLim (fun s ↦ (X · s ω)) s i) ^ 2 := by
    rw [pow_two, ← leftLim_coord hx i s]
    exact h3 i s
  have h6 (s : ℝ≥0) : continuousCovariation (fun s ↦ (X · s ω))
      (fun i j s ↦ covariation (I i) (I j) (X i) (X j) s ω) i j s
        = covariationContinuousPart (I i) (I j) (X i) (X j) s ω := by
    simp only [continuousCovariation, hxl]
    rfl
  have h7 (T : ℝ≥0) := (h4 T).continuous_continuousCovariation hg hx (h5 T) i j
  have h8 (T : ℝ≥0) := (h4 T).boundedVariationOn_continuousCovariation hg hx (h5 T) i j
  simp only [h6] at h7 h8
  refine ⟨?_, continuous_iff_continuousAt.2 fun t ↦ ?_, fun a b _ _ ↦ ?_⟩
  · simp [covariationContinuousPart, h2]
  · refine (h7 (t + 1)).continuousAt.congr ?_
    filter_upwards [Iio_mem_nhds (lt_add_one t)] with s hs
    have h9 : s < t + 1 := hs
    rw [min_eq_left h9.le]
  · have h9 := (h8 b).mono (subset_univ (univ ∩ Icc a b))
    rwa [BoundedVariationOn, eVariationOn.eq_of_eqOn fun s hs ↦ by rw [min_eq_left hs.2.2]] at h9

/-- The continuous part of the covariation is adapted, if the filtration is complete. -/
theorem stronglyAdapted_covariationContinuousPart [IsFiniteMeasure P] [𝓕.IsComplete P]
    (hI : IsIntegralOperator 𝓕 P X I) (hJ : IsIntegralOperator 𝓕 P Y J)
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω)) (hY : StronglyAdapted 𝓕 Y)
    (hYc : ∀ ω, IsCadlag (Y · ω)) : StronglyAdapted 𝓕 (covariationContinuousPart I J X Y) := by
  refine fun t ↦ (stronglyAdapted_covariation hI hJ hX hXc hY hYc t).sub ?_
  obtain ⟨v, hv, h⟩ := aestronglyMeasurable_tsum_jump_mul hI hJ hX hXc hY hYc t
  let : MeasurableSpace Ω := 𝓕 t
  refine Measurable.stronglyMeasurable fun S hS ↦ ?_
  exact Filtration.IsComplete.measurableSet_of_ae_eq (hv.measurable hS) (h.preimage S)

/-- **The continuous part of the covariation is a continuous process of finite variation**, up to
indistinguishability, if the filtration is complete. -/
theorem exists_isFiniteVariationProcess_covariationContinuousPart [IsFiniteMeasure P]
    [𝓕.IsComplete P] (hI : IsIntegralOperator 𝓕 P X I) (hJ : IsIntegralOperator 𝓕 P Y J)
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω)) (hY : StronglyAdapted 𝓕 Y)
    (hYc : ∀ ω, IsCadlag (Y · ω)) : ∃ A, IsFiniteVariationProcess 𝓕 A ∧
      ∀ᵐ ω ∂P, ∀ t, covariationContinuousPart I J X Y t ω = A t ω := by
  have h := ae_continuous_covariationContinuousPart (P := P) (𝓕 := 𝓕)
    (X := fun b ↦ cond b X Y) (I := fun b ↦ cond b I J) (by rintro (_ | _) <;> assumption)
    (by rintro (_ | _) <;> assumption) (by rintro (_ | _) <;> assumption) true false
  simp only [Bool.cond_true, Bool.cond_false] at h
  obtain ⟨A, hA, hp, h⟩ := exists_stronglyAdapted_forall_of_ae
    (stronglyAdapted_covariationContinuousPart hI hJ hX hXc hY hYc)
    (p := fun a ↦ a 0 = 0 ∧ Continuous a ∧ LocallyBoundedVariationOn a univ) (c := fun _ ↦ 0)
    ⟨rfl, continuous_const, (monotone_const.monotoneOn _).locallyBoundedVariationOn⟩ h
  exact ⟨A, ⟨⟨hA, fun ω ↦ (hp ω).2.1.isCadlag, fun ω ↦ (hp ω).1, fun ω ↦ (hp ω).2.2⟩,
    fun ω ↦ (hp ω).2.1⟩, h⟩

/-- **The continuous part of the covariation has an integral operator** if the filtration is
complete: the Stieltjes integral along the paths. -/
theorem exists_isIntegralOperator_covariationContinuousPart [IsFiniteMeasure P] [𝓕.IsComplete P]
    (hI : IsIntegralOperator 𝓕 P X I) (hJ : IsIntegralOperator 𝓕 P Y J)
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω)) (hY : StronglyAdapted 𝓕 Y)
    (hYc : ∀ ω, IsCadlag (Y · ω)) :
    ∃ L, IsIntegralOperator 𝓕 P (covariationContinuousPart I J X Y) L := by
  obtain ⟨A, hA, h⟩ :=
    exists_isFiniteVariationProcess_covariationContinuousPart hI hJ hX hXc hY hYc
  exact ⟨_, hA.toIsCadlagFiniteVariation.isIntegralOperator.iff_of_sub_zero.2
    (h.mono fun ω hω t ↦ by rw [hω, hω])⟩

end ContinuousPart

/-! ### One real process -/

section Real

variable {X : ℝ≥0 → Ω → ℝ} {I L : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ} {D : Set ℝ} {f : ℝ → ℝ}

/-- **Itô's formula for one real process with jumps.** Let `P` be a finite measure and `X` an
adapted càdlàg process with the integral operator `I`, and let `L` be an integral operator of the
continuous part `[X, X]ᶜ` of the quadratic variation. Let almost all paths stay in the open set `D`
with their left limits, let `f` be twice continuously differentiable on `D`, and let the filtration
be complete. Then almost surely, for all `t` at once,
`f (X_t) = f (X_0) + ∫ f' (X₋) dX + ½ ∫ f'' (X₋) d[X, X]ᶜ`
`+ ∑_{0 < s ≤ t} [f (X_s) - f (X_{s-}) - f' (X_{s-}) ΔX_s]`.
The sum over the jumps converges absolutely. -/
theorem ito_formula_cadlag_real [IsFiniteMeasure P] [𝓕.IsComplete P]
    (hI : IsIntegralOperator 𝓕 P X I) (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω))
    (hL : IsIntegralOperator 𝓕 P (covariationContinuousPart I I X X) L)
    (hD : IsOpen D) (hf : ContDiffOn ℝ 2 f D)
    (hXD : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ D ∧ leftProcess X (t, ω) ∈ D) : ∀ᵐ ω ∂P, ∀ t,
      Summable (fun s : Ioc 0 t ↦ f (X s ω) - f (leftProcess X (s, ω))
        - deriv f (leftProcess X (s, ω)) * (X s ω - leftProcess X (s, ω))) ∧
      f (X t ω) = f (X 0 ω) + I (fun z ↦ deriv f (leftProcess X z)) t ω
        + (1 / 2) * L (fun z ↦ deriv (deriv f) (leftProcess X z)) t ω
        + ∑' s : Ioc 0 t, (f (X s ω) - f (leftProcess X (s, ω))
          - deriv f (leftProcess X (s, ω)) * (X s ω - leftProcess X (s, ω))) := by
  have h := ito_formula_cadlag_continuousPart_of_ae_mem (X := fun _ : Unit ↦ X) (I := fun _ ↦ I)
    (L := fun _ _ ↦ L) (D := (fun y ↦ y ()) ⁻¹' D) (f := fun y ↦ f (y ())) (fun _ ↦ hI) (fun _ ↦ hX)
    (fun _ ↦ hXc) (fun _ _ ↦ hL) (hD.preimage (continuous_apply ()))
    (hf.comp (by fun_prop) fun _ hy ↦ hy) hXD
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, pd_unit,
    pd2_unit] at h
  exact h

end Real

/-! ### Continuous semimartingales -/

section Continuous

variable [IsProbabilityMeasure P] [𝓕.IsComplete P] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X M F Y : ι → ℝ≥0 → Ω → ℝ} {Q : ι → ι → ℝ≥0 → Ω → ℝ} {D : Set (ι → ℝ)} {f : (ι → ℝ) → ℝ}

/-- **Itô's formula for continuous semimartingales, on an open set.** Let `P` be a probability
measure and `𝓕` complete. Let `Xᵢ = Xᵢ(0) + Mᵢ + Fᵢ` be finitely many continuous semimartingales
with `Xᵢ(0)` known at time `0`, and let `Qᵢⱼ` be continuous processes of finite variation for which
`Mᵢ Mⱼ - Qᵢⱼ` is a local martingale. Let almost all paths of `X` stay in the open set `D`, let `f`
be twice continuously differentiable on `D`, and let `Yᵢ` be the integral `∫ ∂ᵢf (X) dXᵢ`. Then
almost surely, for all `t` at once,
`f (X_t) = f (X_0) + ∑ᵢ Yᵢ(t) + ½ ∑ᵢⱼ ∫₀ᵗ ∂ᵢⱼf (X_s) dQᵢⱼ(s)`. -/
theorem ito_formula_isSemimartingaleDecomposition
    (hX : ∀ i, IsSemimartingaleDecomposition 𝓕 P (X i) (M i) (F i))
    (hX0 : ∀ i, StronglyMeasurable[𝓕 0] (X i 0))
    (hQ : ∀ i j, IsFiniteVariationProcess 𝓕 (Q i j))
    (hMQ : ∀ i j, IsLocalMartingale (fun t ω ↦ M i t ω * M j t ω - Q i j t ω) 𝓕 P)
    (hD : IsOpen D) (hf : ContDiffOn ℝ 2 f D) (hXD : ∀ᵐ ω ∂P, ∀ t, (X · t ω) ∈ D)
    (hY : ∀ i, IsSemimartingaleIntegral 𝓕 P (X i) (fun z ↦ pd f i (X · z.1 z.2)) (Y i)) :
    ∀ᵐ ω ∂P, ∀ t, f (X · t ω) = f (X · 0 ω) + ∑ i, Y i t ω
      + (1 / 2) * ∑ i, ∑ j, (hQ i j).integral (fun z ↦ pd2 f i j (X · z.1 z.2)) t ω := by
  have hXi (i : ι) := ((hX i).isSemimartingale (hX0 i)).isIntegrator
  have hXa (i : ι) := (hXi i).adapted
  have hXc (i : ι) (ω : Ω) : Continuous (X i · ω) := by
    rw [show (X i · ω) = fun t ↦ X i 0 ω + M i t ω + F i t ω from
      funext fun t ↦ (hX i).eq_add t ω]
    exact (continuous_const.add ((hX i).continuous ω)).add ((hX i).finiteVariation.continuous ω)
  have hl : leftVector X = fun z ↦ (X · z.1 z.2) := funext fun z ↦ funext fun i ↦
    (hXc i z.2).continuousAt.continuousWithinAt.leftLim_eq
  have hl' (i : ι) (t : ℝ≥0) (ω : Ω) : leftProcess (X i) (t, ω) = X i t ω :=
    (hXc i ω).continuousAt.continuousWithinAt.leftLim_eq
  choose I hI hIs using fun i ↦ (hX i).exists_isIntegralOperator
  choose K hK using fun i ↦ (isIntegrator_of_isLocalMartingale (hX i).localMartingale (hX i).adapted
    fun ω ↦ ((hX i).continuous ω).isCadlag).exists_isIntegralOperator
  have hL (i j : ι) : IsIntegralOperator 𝓕 P (covariationContinuousPart (I i) (I j) (X i) (X j))
      (hQ i j).toIsCadlagFiniteVariation.stieltjesOperator := by
    refine (hQ i j).toIsCadlagFiniteVariation.isIntegralOperator.iff_of_sub_zero.2 ?_
    filter_upwards [(hX i).covariation_ae_eq (hX j) (hX0 i) (hX0 j) (hI i) (hI j) (hK i) (hK j),
      covariation_ae_eq_of_isLocalMartingale_mul_sub (hX i).localMartingale (hX i).adapted
        (hX i).continuous (hX i).zero (hX j).localMartingale (hX j).adapted (hX j).continuous
        (hX j).zero (hQ i j) (hMQ i j) (hK i) (hK j)] with ω h h' t
    simp [covariationContinuousPart, hl', h, h']
  have hXD' : ∀ᵐ ω ∂P, ∀ t, (X · t ω) ∈ D ∧ leftVector X (t, ω) ∈ D :=
    hXD.mono fun ω h t ↦ ⟨h t, by simpa only [hl] using h t⟩
  have hb (i j : ι) := (hQ i j).toIsCadlagFiniteVariation.stieltjesOperator_ae_eq
    (isLocallyBounded_comp_leftVector hXa (fun i ω ↦ (hXc i ω).isCadlag) hXD'
      (continuousOn_pd2 hD hf i j))
  filter_upwards [ito_formula_cadlag_continuousPart_of_ae_mem hI hXa (fun i ω ↦ (hXc i ω).isCadlag)
      hL hD hf hXD',
    ae_all_iff.2 fun i ↦ (hY i).ae_eq (hIs i _ (hY i).predictable (hY i).locallyBounded),
    ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ hb i j] with ω h1 h2 h3 t
  simp only [hl, hl'] at h1 h3
  rw [(h1 t).2]
  simp [h2, h3]

end Continuous

/-! ### The local Itô integral -/

section LocalIto

open MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonContinuous
  MathFinLib.FilteredIto.CommonCovariation MathFinLib.FilteredIto.CommonNoise
  MathFinLib.FilteredIto.CommonPredictable MathFinLib.FilteredIto.LocalIto

variable [IsProbabilityMeasure P] {B σ : ℝ≥0 → Ω → ℝ} {I : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

/-- **The local Itô integral is the integral of the operator.** Let `I` be an integral operator of
the Brownian motion `B`, whose paths are continuous. For an adapted `σ` with continuous paths,
`localItoMod` is `∫ σ dB` in the sense of `I`, almost surely at all times of `[0, T]` at once. Both
are limits of the same sums with left end points. The filtration need not be complete. -/
theorem IsIntegralOperator.localItoMod_ae_eq (hI : IsIntegralOperator 𝓕 P B I)
    (hB : IsFilteredPreBrownian B 𝓕 P) (hBc : ∀ ω, Continuous (B · ω)) (hσ : StronglyAdapted 𝓕 σ)
    (hσc : ∀ ω, Continuous (σ · ω)) (h : PathwiseSquareIntegrable 𝓕 T σ) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, localItoMod hB h t ω = I (leftProcess σ) t ω := by
  have hm := stronglyMeasurable_leftProcess hσ fun ω ↦ (hσc ω).isCadlag
  have hb := isLocallyBounded_leftProcess (P := P) hσ fun ω ↦ (hσc ω).isCadlag
  rcases eq_zero_or_pos T with rfl | hT
  · filter_upwards [localItoMod_zero_ae hB hBc h, hI.zero_ae_eq hm hb] with ω h1 h2 t ht
    rw [nonpos_iff_eq_zero.1 ht, h1, h2, Pi.zero_apply]
  -- the Brownian motion itself as a local integral
  have h1 : PathwiseSquareIntegrable 𝓕 T fun _ (_ : Ω) ↦ (1 : ℝ) :=
    .ofContinuous (fun _ ↦ stronglyMeasurable_const) fun _ ↦ continuous_const
  have h2 : ∀ᵐ ω ∂P, ∀ t ≤ T, localItoMod hB h1 t ω = B t ω - B 0 ω := by
    refine ae_forall_eq_of_continuousOn T (localItoMod_continuousOn hB hBc h1)
      (.of_forall fun ω ↦ ((hBc ω).sub continuous_const).continuousOn) fun t ht ↦ ?_
    filter_upwards [localItoMod_eq_continuousMod hB hBc h1 _ (coeFn_oneKernel T),
      itoContinuousMod_modification hB T hB.measurable_eval hBc (oneKernel T) ht,
      itoProcessCLM_oneKernel hB T t ht] with ω a b c
    rw [a t ht, b, c]
  have h3 : PathwiseSquareIntegrable 𝓕 T fun s ω ↦ σ s ω * 1 := by simpa using h
  refine ae_forall_eq_of_continuousOn T (localItoMod_continuousOn hB hBc h)
    ((hI.ae_continuous (.of_forall hBc) hm hb).mono fun _ h ↦ h.continuousOn) fun t ht ↦ ?_
  have h4 := tendstoInMeasure_pathLeftSum_localItoMod hB hBc hσ hσc
    (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ continuous_const) h1 h3 hT ht
  have h5 : TendstoInMeasure P (fun m ↦ leftSum σ B (fun i ↦ T * ((i : ℝ≥0) / 2 ^ m))
      (m * 2 ^ m) t) atTop (I (leftProcess σ) t) := by
    refine tendstoInMeasure_iff_eNorm.2 fun ε hε _ ↦ ?_
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hI.tendstoUcp_leftSum hσ (fun ω ↦ (hσc ω).isCadlag) (isGridSequence_dyadic.const_mul hT)
        t ε hε) (fun _ ↦ zero_le) fun m ↦ measure_mono fun ω hω ↦
          le_trans hω (enorm_le_supUpTo _ le_rfl ω)
  have h6 := tendstoInMeasure_ae_unique (h4.congr_left fun m ↦ by
    filter_upwards [h2] with ω h2
    simp only [leftSum, pathLeftSum, h2 _ ((min_le_right _ t).trans ht), sub_sub_sub_cancel_right])
    h5
  convert h6
  simp

/-- **The local Itô integral on every horizon at once.** Let `B` be a Brownian motion with
continuous paths for a complete filtration, and let `σ` be adapted with continuous paths. There is
one local martingale `Y` on the half-line, with almost surely continuous paths, which is
`localItoMod` on `[0, T]` for every horizon `T`. -/
theorem exists_isLocalMartingale_localItoMod_ae_eq [𝓕.IsComplete P]
    (hB : IsFilteredPreBrownian B 𝓕 P) (hBc : ∀ ω, Continuous (B · ω)) (hσ : StronglyAdapted 𝓕 σ)
    (hσc : ∀ ω, Continuous (σ · ω)) :
    ∃ Y, IsLocalMartingale Y 𝓕 P ∧ StronglyAdapted 𝓕 Y ∧ (∀ᵐ ω ∂P, Continuous (Y · ω)) ∧
      ∀ (T : ℝ≥0) (h : PathwiseSquareIntegrable 𝓕 T σ),
        ∀ᵐ ω ∂P, ∀ t ≤ T, localItoMod hB h t ω = Y t ω := by
  have hm := stronglyMeasurable_leftProcess hσ fun ω ↦ (hσc ω).isCadlag
  have hb := isLocallyBounded_leftProcess (P := P) hσ fun ω ↦ (hσc ω).isCadlag
  have hBl : IsLocalMartingale B 𝓕 P :=
    .of_prop ⟨hB.isMarkovMartingale.martingale, fun ω ↦ (hBc ω).isCadlag⟩
  obtain ⟨I, hI⟩ := (isIntegrator_of_isLocalMartingale hBl hB.stronglyAdapted fun ω ↦
    (hBc ω).isCadlag).exists_isIntegralOperator
  exact ⟨_, hI.isLocalMartingale hBl hm hb, hI.adapted _ hm hb,
    hI.ae_continuous (.of_forall hBc) hm hb, fun T h ↦ hI.localItoMod_ae_eq hB hBc hσ hσc h⟩

end LocalIto

/-! ### The image of a semimartingale -/

section Image

variable {ι : Type*} [Fintype ι] {X : ι → ℝ≥0 → Ω → ℝ} {I : ι → (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ}
  {D : Set (ι → ℝ)} {f : (ι → ℝ) → ℝ}

/-- **Itô's formula without the second derivatives.** Let finitely many adapted càdlàg processes
`X i` have the integral operators `I i`, let their paths and left limits stay in the open set `D`,
let `f` be twice continuously differentiable on `D`, and let the measure be finite and the
filtration complete. Then `f (X)` is `f (X_0)` plus the integrals `∫ ∂ᵢf (X₋) dXᵢ` plus an adapted
càdlàg process of finite variation, almost surely for all times at once. -/
theorem exists_isCadlagFiniteVariation_comp [DecidableEq ι] [IsFiniteMeasure P] [𝓕.IsComplete P]
    (hI : ∀ i, IsIntegralOperator 𝓕 P (X i) (I i)) (hX : ∀ i, StronglyAdapted 𝓕 (X i))
    (hXc : ∀ i ω, IsCadlag (X i · ω)) (hD : IsOpen D) (hf : ContDiffOn ℝ 2 f D)
    (hXD : ∀ t ω, (X · t ω) ∈ D ∧ leftVector X (t, ω) ∈ D) :
    ∃ A, IsCadlagFiniteVariation 𝓕 A ∧ ∀ᵐ ω ∂P, ∀ t,
      f (X · t ω) = f (X · 0 ω) + ∑ i, I i (fun z ↦ pd f i (leftVector X z)) t ω + A t ω := by
  have hXD' : ∀ᵐ ω ∂P, ∀ t, (X · t ω) ∈ D ∧ leftVector X (t, ω) ∈ D := .of_forall fun ω t ↦ hXD t ω
  choose V hV hWV using fun i j ↦
    exists_isFiniteVariationProcess_covariationContinuousPart (hI i) (hI j) (hX i) (hXc i) (hX j)
      (hXc j)
  have hL (i j : ι) :
      IsIntegralOperator 𝓕 P (covariationContinuousPart (I i) (I j) (X i) (X j)) _ :=
    (hV i j).toIsCadlagFiniteVariation.isIntegralOperator.iff_of_sub_zero.2
      ((hWV i j).mono fun ω hω t ↦ by rw [hω, hω])
  have hm (i : ι) := stronglyMeasurable_comp_leftVector hX hXc (measurable_pd f i)
  have hb (i : ι) := isLocallyBounded_comp_leftVector hX hXc hXD' (continuousOn_pd hD hf i)
  have h1 := stronglyAdapted_isCadlag_comp hX hXc hXD
    (φ := fun p ↦ f p.2) (hf.continuousOn.comp continuousOn_snd fun _ hp ↦ hp.2)
  set A : ℝ≥0 → Ω → ℝ := fun t ω ↦ f (X · t ω) - f (X · 0 ω)
    - ∑ i, I i (fun z ↦ pd f i (leftVector X z)) t ω with hA
  have ha : StronglyAdapted 𝓕 A := fun t ↦
    ((h1.1 t).sub ((h1.1 0).mono (𝓕.mono zero_le))).sub
      (Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ (hI i).adapted _ (hm i) (hb i) t)
  have hc (ω : Ω) : IsCadlag (A · ω) := ((h1.2.1 ω).sub .const).sub
    ((isCadlag_vector (X := fun i ↦ I i fun z ↦ pd f i (leftVector X z)) fun i ↦
      (hI i).cadlag _ (hm i) (hb i) ω).1.continuous_comp
        (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i))
  obtain ⟨A', hA', hp, h⟩ := exists_stronglyAdapted_forall_of_ae (P := P) ha
    (p := fun a ↦ IsCadlag a ∧ a 0 = 0 ∧ LocallyBoundedVariationOn a univ) (c := fun _ ↦ 0)
    ⟨.const, rfl, (monotone_const.monotoneOn _).locallyBoundedVariationOn⟩ (by
      filter_upwards [ito_formula_cadlag_continuousPart_of_ae_mem hI hX hXc hL hD hf hXD',
        ae_all_iff.2 fun i ↦ (hI i).zero_ae_eq (hm i) (hb i)] with ω h3 h4
      refine ⟨hc ω, by simp [hA, h4], ?_⟩
      have h5 := locallyBoundedVariationOn_add ((lipschitzWith_smul (1 / 2 : ℝ)
        ).comp_locallyBoundedVariationOn (locallyBoundedVariationOn_finset_sum Finset.univ fun i _ ↦
          locallyBoundedVariationOn_finset_sum Finset.univ fun j _ ↦
            ((hV i j).toIsCadlagFiniteVariation.isCadlagFiniteVariation_stieltjesOperator
              (stronglyMeasurable_comp_leftVector hX hXc (measurable_pd2 f i j))
              (isLocallyBounded_comp_leftVector hX hXc hXD'
                (continuousOn_pd2 hD hf i j))).boundedVariation ω))
        (locallyBoundedVariationOn_tsum_Ioc (w := fun s ↦ f (X · s ω) - f (leftVector X (s, ω))
          - ∑ i, pd f i (leftVector X (s, ω)) * (X i s ω - leftProcess (X i) (s, ω)))
          fun t ↦ (h3 t).1)
      convert h5 using 1
      ext t
      simp only [hA, (h3 t).2, comp_apply, smul_eq_mul]
      ring)
  refine ⟨A', ⟨hA', fun ω ↦ (hp ω).1, fun ω ↦ (hp ω).2.1, fun ω ↦ (hp ω).2.2⟩, ?_⟩
  filter_upwards [h] with ω h2 t
  rw [← h2, hA]
  ring

/-- **The integral against a semimartingale is a semimartingale**, for a predictable locally bounded
integrand, a finite measure and a complete filtration. -/
theorem IsIntegralOperator.isSemimartingale [IsFiniteMeasure P] [𝓕.IsComplete P]
    {X : ℝ≥0 → Ω → ℝ} {I : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ} {H : ℝ≥0 × Ω → ℝ}
    (hI : IsIntegralOperator 𝓕 P X I)
    (hX : IsSemimartingale 𝓕 P X) (hH : StronglyMeasurable[𝓕.predictable] H)
    (hb : IsLocallyBounded 𝓕 P H) : IsSemimartingale 𝓕 P (I H) := by
  obtain ⟨-, M, A, hM, hMa, hMc, -, hA, h⟩ := hX
  obtain ⟨J, hJ⟩ := (isIntegrator_of_isLocalMartingale hM hMa hMc).exists_isIntegralOperator
  have hA' := hA.isCadlagFiniteVariation_stieltjesOperator (P := P) hH hb
  have hJa := hJ.adapted H hH hb
  have hJc := hJ.cadlag H hH hb
  have h1 : IsSemimartingale 𝓕 P (J H + hA.stieltjesOperator H) :=
    ⟨(hJa 0).add (hA'.adapted 0), fun t ω ↦ J H t ω - J H 0 ω, _,
      isLocalMartingale_congr_ae (hJ.isLocalMartingale hM hH hb)
        (fun t ↦ (hJa t).sub ((hJa 0).mono (𝓕.mono zero_le))) (fun ω ↦ (hJc ω).sub .const)
        ((hJ.zero_ae_eq hH hb).mono fun ω h0 t ↦ by simp [h0]),
      fun t ↦ (hJa t).sub ((hJa 0).mono (𝓕.mono zero_le)), fun ω ↦ (hJc ω).sub .const,
      fun ω ↦ sub_self _, hA', fun t ω ↦ by simp [hA'.zero]⟩
  refine h1.congr_ae (hI.adapted H hH hb) (hI.cadlag H hH hb) ?_
  filter_upwards [hI.ae_eq_add_integral hJ hA h hH hb, hA.stieltjesOperator_ae_eq hb]
    with ω h2 h3 t
  rw [h2 t, Pi.add_apply, Pi.add_apply, h3 t]

/-- **The image of semimartingales with jumps is a semimartingale.** Let `X i` be finitely many
semimartingales whose paths and left limits stay in the open set `D`, let `f` be twice continuously
differentiable on `D`, and let the measure be finite and the filtration complete. Then `f (X)` is a
semimartingale. -/
theorem isSemimartingale_comp [IsFiniteMeasure P] [𝓕.IsComplete P]
    (hX : ∀ i, IsSemimartingale 𝓕 P (X i)) (hD : IsOpen D) (hf : ContDiffOn ℝ 2 f D)
    (hXD : ∀ t ω, (X · t ω) ∈ D ∧ leftVector X (t, ω) ∈ D) :
    IsSemimartingale 𝓕 P fun t ω ↦ f (X · t ω) := by
  classical
  have hXD' : ∀ᵐ ω ∂P, ∀ t, (X · t ω) ∈ D ∧ leftVector X (t, ω) ∈ D := .of_forall fun ω t ↦ hXD t ω
  have hXa (i : ι) := (hX i).isIntegrator.adapted
  have hXc (i : ι) := (hX i).isIntegrator.cadlag
  choose I hI _ using fun i ↦ (hX i).exists_isIntegralOperator
  obtain ⟨A, hA, h⟩ := exists_isCadlagFiniteVariation_comp hI hXa hXc hD hf hXD
  have h1 := stronglyAdapted_isCadlag_comp hXa hXc hXD
    (φ := fun p ↦ f p.2) (hf.continuousOn.comp continuousOn_snd fun _ hp ↦ hp.2)
  have key (S : Finset ι) : IsSemimartingale 𝓕 P fun t ω ↦
      f (X · 0 ω) + A t ω + ∑ i ∈ S, I i (fun z ↦ pd f i (leftVector X z)) t ω := by
    induction S using Finset.cons_induction with
    | empty =>
      exact ⟨by simpa [hA.zero] using h1.1 0, 0, A,
        .of_prop ⟨martingale_zero ℝ 𝓕 P, fun _ ↦ .const⟩, fun _ ↦ stronglyMeasurable_const,
        fun _ ↦ .const, fun _ ↦ rfl, hA, fun t ω ↦ by simp [hA.zero]⟩
    | cons k S hk ih =>
      convert ih.add ((hI k).isSemimartingale (hX k)
        (stronglyMeasurable_comp_leftVector hXa hXc (measurable_pd f k))
        (isLocallyBounded_comp_leftVector hXa hXc hXD' (continuousOn_pd hD hf k))) using 1
      ext t ω
      simp only [Finset.sum_cons, Pi.add_apply]
      ring
  refine (key Finset.univ).congr_ae h1.1 h1.2.1 ?_
  filter_upwards [h] with ω h2 t
  rw [h2 t]
  ring

end Image

end MathFinLib
