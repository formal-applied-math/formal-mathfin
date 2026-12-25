/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla, Yang Ye
-/
module

public import MathFinLib.Models.StochVol.SABR.Model
public import MathFinLib.Probability.Brownian.SDE.AbsorbedPath
public import MathFinLib.Probability.Brownian.Ito.Filtered.BrownianFamilySpace
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoUntilExit
public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoGradient
public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoLinear

/-!
# The absorbed SABR process exists and is unique

For `β ∈ [0, 1)`, `|ρ| ≤ 1`, any `ν` and `α`, and `f₀ > 0`, a process with `IsAbsorbedSABR` exists
when `ℱ 0` contains the null sets, and two such processes for the same Brownian motions with
continuous paths agree almost surely at all times in `[0, T]`. The transform
`X = F ^ (1 - β) / (1 - β)` turns the equation into

`dX = σ dW - b σ² / X dt`, `b = β / (2 (1 - β))`,

whose noise `M = ∫ σ dW` does not depend on `X`. Path by path this is an ordinary equation, solved
by `absorbedPath`; Itô's formula on each interval where `X` is above a level gives back the
equation of `F = ((1 - β) X) ^ (1 / (1 - β))`.

Uniqueness goes the same way: the ordinary equation has one solution up to the first zero, and both
processes stay at zero afterwards. For `0 < β < 1` the coefficient `F ^ β` is not Lipschitz at zero,
and for `0 < β < 1 / 2` not even Hölder of order `1 / 2`. Away from zero it is locally Lipschitz,
and uniqueness up to the first zero is standard by localization (Cao and Huang, Appendix A). The
proof here is the one for the ordinary equation.

`IsAbsorbedSABR` asks for a process that is adapted and continuous on *every* path. The Itô
integral `M` is only almost surely continuous. The proof changes `M` on a null set, and uses the
null sets in `ℱ 0` to keep it adapted. `exists_isAbsorbedSABR_of_version` assumes instead that
`M` has a version that is adapted and continuous on every path. A filtration without the null sets
can be enlarged by them, and the two Brownian motions stay a Brownian family.

## Main results

* `exists_absorbed_of_version`: existence for `dF = v F ^ β dW` with any continuous adapted `v`,
  from a version of `∫ v dW`.
* `exists_isAbsorbedSABR_of_version`: existence from a version of the noise integral.
* `exists_isAbsorbedSABR`: existence when `ℱ 0` contains the null sets.
* `exists_isAbsorbedSABR_nullAugmentation`: existence for the filtration enlarged by the null sets.
* `exists_space_isAbsorbedSABR`: some filtered probability space carries the process.
* `IsAbsorbedSABR.stateEquation`: the equation of `X` while `F` is above a level.
* `IsAbsorbedSABR.ae_eq`: pathwise uniqueness.

## References

* [Hagan et al., *Managing smile risk*][HaganKumarLesniewskiWoodward2002]
* [Z. Cao and S. Huang, *The Right Wing of the SABR Smile with an Absorbing
  Boundary*][CaoHuang2026], Appendix A, for existence and uniqueness up to the first zero by
  localization

## Tags

SABR model, absorption, strong solution, pathwise uniqueness, Lamperti transform, MSC 60H10,
MSC 91G20
-/

@[expose] public section

noncomputable section
namespace MathFinLib.SABR

open MeasureTheory ProbabilityTheory Filter Topology
open MathFinLib.AbsorbedPath MathFinLib.Volterra
open MathFinLib.FilteredIto.CommonIto MathFinLib.FilteredIto.CommonNoise
  MathFinLib.FilteredIto.LocalIto
open MathFinLib.AdaptedDrift (driftPath stronglyAdapted_driftPath_of_continuous)
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {Z Z' M : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {β ν ρ α f₀ : ℝ}

/-! ### The forward as a function of the coordinate -/

private lemma continuous_fwdOfState (hβ1 : β < 1) : Continuous (fwdOfState β) :=
  (Real.continuous_rpow_const (one_div_nonneg.2 (sub_nonneg.2 hβ1.le))).comp
    (continuous_const.mul continuous_id)

private lemma fwdOfState_nonneg (hβ1 : β < 1) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ fwdOfState β x :=
  Real.rpow_nonneg (mul_nonneg (sub_nonneg.2 hβ1.le) hx) _

private lemma fwdOfState_pos (hβ1 : β < 1) {x : ℝ} (hx : 0 < x) : 0 < fwdOfState β x :=
  Real.rpow_pos_of_pos (mul_pos (sub_pos.2 hβ1) hx) _

private lemma fwdOfState_zero (hβ1 : β < 1) : fwdOfState β 0 = 0 := by
  rw [fwdOfState, mul_zero, Real.zero_rpow (one_div_pos.2 (sub_pos.2 hβ1)).ne']

/-- `F ^ β` as a function of the state. -/
private lemma fwdOfState_rpow (hβ1 : β < 1) {x : ℝ} (hx : 0 < x) :
    fwdOfState β x ^ β = ((1 - β) * x) ^ (1 / (1 - β) - 1) := by
  have h : 1 - β ≠ 0 := (sub_pos.2 hβ1).ne'
  rw [fwdOfState, ← Real.rpow_mul (mul_pos (sub_pos.2 hβ1) hx).le]
  congr 1
  field_simp
  ring

private lemma hasDerivAt_fwdOfState (hβ1 : β < 1) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fwdOfState β) (((1 - β) * x) ^ (1 / (1 - β) - 1)) x := by
  have h : 1 - β ≠ 0 := (sub_pos.2 hβ1).ne'
  have hy : (1 - β) * x ≠ 0 := (mul_pos (sub_pos.2 hβ1) hx).ne'
  have h1 := ((hasDerivAt_id x).const_mul (1 - β)).rpow_const (p := 1 / (1 - β)) (Or.inl hy)
  refine h1.congr_deriv ?_
  simp only [id]
  field_simp

private lemma contDiffAt_fwdOfState (hβ1 : β < 1) {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ 2 (fwdOfState β) x :=
  (contDiffAt_const.mul contDiffAt_id).rpow_const_of_ne (mul_pos (sub_pos.2 hβ1) hx).ne'

/-! ### Existence -/

/-- **Existence of an absorbed power diffusion, from a version of its noise.** Let `v` be adapted
with continuous paths and let `∫ v dW` have an adapted version `M` that is continuous on every path.
Then some continuous adapted `F ≥ 0` starts at `f₀`, stays at zero once it is there, and before that
solves `F_t = f₀ + ∫₀ᵗ v_s F_s ^ β dW_s`. For the SABR model `v` is the volatility
(`exists_isAbsorbedSABR_of_version`); a deterministic `v` gives the CEV model. -/
theorem exists_absorbed_of_version {W v : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownian W ℱ μ)
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) (hv : StronglyAdapted ℱ v)
    (hvc : ∀ ω, Continuous fun t ↦ v t ω) (hβ : 0 ≤ β) (hβ1 : β < 1) (hf₀ : 0 < f₀) (T : ℝ≥0)
    (hM : StronglyAdapted ℱ M) (hMc : ∀ ω, Continuous fun t ↦ M t ω)
    (hMI : ∀ᵐ ω ∂μ, ∀ t ≤ T, M t ω
      = localItoMod hW (PathwiseSquareIntegrable.ofContinuous (T := T) hv hvc) t ω) :
    ∃ F : ℝ≥0 → Ω → ℝ, StronglyAdapted ℱ F ∧ (∀ ω, Continuous fun t ↦ F t ω) ∧
      (∀ t ω, 0 ≤ F t ω) ∧ (∀ ω, F 0 ω = f₀) ∧ (∀ ω s t, s ≤ t → F s ω = 0 → F t ω = 0) ∧
      ∃ hS : PathwiseSquareIntegrable ℱ T fun t ω ↦ v t ω * F t ω ^ β,
        ∀ᵐ ω ∂μ, ∀ t ≤ T, (∀ s < t, 0 < F s ω) → F t ω = f₀ + localItoMod hW hS t ω := by
  have hβ' : 0 < 1 - β := sub_pos.2 hβ1
  -- the data of the pathwise equation
  set x₀ : ℝ := stateOfFwd β f₀ with hx₀
  have hx₀0 : 0 < x₀ := stateOfFwd_pos hβ1 hf₀
  let p : ℝ≥0 → Ω → ℝ := fun t ω ↦ x₀ + (M t ω - M 0 ω)
  let q : ℝ≥0 → Ω → ℝ := fun t ω ↦ singularDrift β * v t ω ^ 2
  have hp : StronglyAdapted ℱ p := fun t ↦
    stronglyMeasurable_const.add ((hM t).sub ((hM 0).mono (ℱ.mono zero_le)))
  have hpc (ω : Ω) : Continuous (p · ω) :=
    continuous_const.add ((hMc ω).sub continuous_const)
  have hq : StronglyAdapted ℱ q := fun t ↦ ((hv t).pow 2).const_mul _
  have hqc (ω : Ω) : Continuous (q · ω) := continuous_const.mul ((hvc ω).pow 2)
  have hq0 (ω : Ω) (s : ℝ≥0) : 0 ≤ q s ω := mul_nonneg (singularDrift_nonneg hβ hβ1) (sq_nonneg _)
  have hp0 (ω : Ω) : p 0 ω = x₀ := by simp [p]
  choose x hx hlim using fun ω ↦ exists_isCutoffFamily (hpc ω) (hqc ω)
  obtain ⟨hXn, hX⟩ := stronglyAdapted_absorbedPath hp hpc hq hqc hx hlim
  have hXc (ω : Ω) : Continuous (absorbedPath (x ω)) :=
    (hx ω).continuous_absorbedPath (hpc ω) (hqc ω) (hq0 ω) (by rw [hp0]; exact hx₀0)
  have hX0 (ω : Ω) : absorbedPath (x ω) 0 = x₀ := by
    rw [(hx ω).absorbedPath_zero (hqc ω) (by rw [hp0]; exact hx₀0), hp0]
  let F : ℝ≥0 → Ω → ℝ := fun t ω ↦ fwdOfState β (absorbedPath (x ω) t)
  have hF : StronglyAdapted ℱ F := fun t ↦
    (continuous_fwdOfState hβ1).comp_stronglyMeasurable (hX t)
  have hFc (ω : Ω) : Continuous fun t ↦ F t ω := (continuous_fwdOfState hβ1).comp (hXc ω)
  have hFpos {ω : Ω} {t : ℝ≥0} (ht : 0 < F t ω) : ∃ n, Alive (x ω) n t := by
    by_contra hd
    refine ht.ne' ?_
    simp only [F, absorbedPath_of_dead hd, fwdOfState_zero hβ1]
  refine ⟨F, hF, hFc, fun t ω ↦ fwdOfState_nonneg hβ1 ((hx ω).absorbedPath_nonneg (hqc ω) t),
    fun ω ↦ ?_, fun ω s t hst hs ↦ ?_, ?_⟩
  · simp only [F, hX0, hx₀, fwdOfState_stateOfFwd hβ1 hf₀.le]
  · have h0 : absorbedPath (x ω) s = 0 := by
      by_contra hne
      exact (fwdOfState_pos hβ1 (((hx ω).absorbedPath_nonneg (hqc ω) s).lt_of_ne' hne)).ne' hs
    simp only [F, (hx ω).absorbedPath_absorbed (hqc ω) hst h0, fwdOfState_zero hβ1]
  -- the second derivative of the forward in the coordinate, and the drift, which vanishes
  have hne : 1 - β ≠ 0 := hβ'.ne'
  have hd2 {x : ℝ} (hx : 0 < x) : HasDerivAt (fun x ↦ ((1 - β) * x) ^ (1 / (1 - β) - 1))
      (β * ((1 - β) * x) ^ (1 / (1 - β) - 2)) x := by
    refine (((hasDerivAt_id x).const_mul (1 - β)).rpow_const (p := 1 / (1 - β) - 1)
      (Or.inl (mul_pos hβ' hx).ne')).congr_deriv ?_
    simp only [id]
    rw [show 1 / (1 - β) - 1 - 1 = 1 / (1 - β) - 2 by ring]
    field_simp
    ring
  have hdrift {x : ℝ} (hx : 0 < x) (v : ℝ) :
      ((1 - β) * x) ^ (1 / (1 - β) - 1) * -(singularDrift β * v ^ 2 / x)
        + 1 / 2 * (β * ((1 - β) * x) ^ (1 / (1 - β) - 2)) * v ^ 2 = 0 := by
    rw [show 1 / (1 - β) - 1 = (1 / (1 - β) - 2) + 1 by ring,
      Real.rpow_add_one (mul_pos hβ' hx).ne', singularDrift]
    field_simp
    ring
  -- the equation, up to each time at which the path is alive
  have hS : PathwiseSquareIntegrable ℱ T fun t ω ↦ v t ω * F t ω ^ β := .ofContinuous
    (fun t ↦ (hv t).mul ((Real.continuous_rpow_const hβ).comp_stronglyMeasurable (hF t)))
    fun ω ↦ (hvc ω).mul ((hFc ω).rpow_const fun _ ↦ Or.inr hβ)
  have hI (n : ℕ) : ∀ᵐ ω ∂μ, ∀ t ≤ T, (∀ s ≤ t, cutLevel n < x ω (n + 1) s) →
      fwdOfState β (x ω (n + 1) t) = f₀ + localItoMod hW hS t ω := by
    have hn := cutLevel_succ_lt n
    have hal {ω : Ω} {t : ℝ≥0} (ht : ∀ s ≤ t, cutLevel n ≤ x ω (n + 1) s) :
        Alive (x ω) (n + 1) t := fun s hs ↦ hn.trans_le (ht s hs)
    have hito := ito_until (T := T) (H := fun t ω ↦ v t ω * F t ω ^ β) hW hWc
      (hXn (n + 1)) (fun ω ↦ (hx ω).continuous (n + 1))
      (a := fun s ω ↦ cutDrift (q · ω) (cutLevel (n + 1)) s (x ω (n + 1) s))
      (fun s ↦ ((show Measurable fun z : ℝ × ℝ ↦ -(z.1 / max z.2 (cutLevel (n + 1))) by
        fun_prop).comp ((hq s).measurable.prodMk (hXn (n + 1) s).measurable)).stronglyMeasurable)
      (fun ω ↦ (continuous_cutDrift (hqc ω) (cutLevel_pos (n + 1))).comp
        (continuous_id.prodMk ((hx ω).continuous (n + 1))))
      hv hvc hS (c := x₀) (cutLevel_pos n) (fun _ ↦ contDiffAt_fwdOfState hβ1)
      (fun _ ↦ hasDerivAt_fwdOfState hβ1) (fun _ ↦ hd2) ?_ ?_
    · filter_upwards [hito] with ω hω t ht hs
      have h1 := hω t ht hs
      rw [h1, hx₀, fwdOfState_stateOfFwd hβ1 hf₀.le, setIntegral_eq_zero_of_forall_eq_zero,
        add_zero]
      intro s hs'
      have h2 : cutLevel n < x ω (n + 1) s := hs s hs'.2
      have h3 : 0 < x ω (n + 1) s := (cutLevel_pos n).trans h2
      simp only [cutDrift, max_eq_left (hn.trans h2).le]
      exact hdrift h3 _
    · filter_upwards [hMI, localItoMod_zero_ae hW hWc
        (PathwiseSquareIntegrable.ofContinuous (T := T) hv hvc)]
        with ω h1 h2 t ht _
      have h3 : M 0 ω = 0 := (h1 0 zero_le).trans h2
      rw [(hx ω).equation (n + 1) t]
      simp only [p, h3, h1 t ht, sub_zero]
      rw [add_right_comm]
      rfl
    · intro ω t ht
      have h3 : 0 < x ω (n + 1) t := (cutLevel_pos n).trans_le (ht t le_rfl)
      simp only [F, (hx ω).absorbedPath_eq (hqc ω) (hal ht) t le_rfl, fwdOfState_rpow hβ1 h3]
      ring
  have hcont := localItoMod_continuousOn hW hWc hS
  refine ⟨hS, ?_⟩
  filter_upwards [ae_all_iff.2 hI, hcont] with ω hω hc t ht hpos
  have halive {s : ℝ≥0} (hs : s ≤ T) (ha : ∃ n, Alive (x ω) n s) :
      F s ω = f₀ + localItoMod hW hS s ω := by
    obtain ⟨n, hn⟩ := ha
    have h1 := (hx ω).agree (hqc ω) hn n.le_succ
    rw [← hω n s hs fun r hr ↦ (hn r hr).trans_eq (h1 r hr)]
    simp only [F, (hx ω).absorbedPath_eq (hqc ω) hn s le_rfl, h1 s le_rfl]
  by_cases ha : ∃ n, Alive (x ω) n t
  · exact halive ht ha
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact ha (((hx ω).absorbedPath_pos_iff (hqc ω)).1 (by rw [hX0]; exact hx₀0))
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 ht0⟩
  have hl1 : Tendsto (fun s ↦ F s ω) (𝓝[<] t) (𝓝 (F t ω)) :=
    (hFc ω).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hl2 : Tendsto (fun s ↦ f₀ + localItoMod hW hS s ω) (𝓝[<] t)
      (𝓝 (f₀ + localItoMod hW hS t ω)) :=
    ((hc t ⟨zero_le, ht⟩).mono_left (nhdsWithin_mono t (show Set.Iio t ⊆ Set.Icc 0 T from
      fun s hs ↦ ⟨zero_le, (le_of_lt hs).trans ht⟩))).const_add f₀
  exact tendsto_nhds_unique_of_eventuallyEq hl1 hl2 (eventually_nhdsWithin_of_forall
    fun s (hs : s < t) ↦ halive (hs.le.trans ht) (hFpos (hpos s hs)))

/-- **Existence of the absorbed SABR process, from a version of its noise.** Let the Itô integral
`∫ σ dW` of the volatility have an adapted version `M` that is continuous on every path. Then some
process has the property `IsAbsorbedSABR`. -/
theorem exists_isAbsorbedSABR_of_version (h : IsBrownianFamily ![Z, Z'] ℱ μ)
    (hZc : ∀ ω, Continuous fun t ↦ Z t ω) (hZc' : ∀ ω, Continuous fun t ↦ Z' t ω)
    (hβ : 0 ≤ β) (hβ1 : β < 1) (hρ : |ρ| ≤ 1) (ν α : ℝ) (hf₀ : 0 < f₀) (T : ℝ≥0)
    (hM : StronglyAdapted ℱ M) (hMc : ∀ ω, Continuous fun t ↦ M t ω)
    (hMI : ∀ᵐ ω ∂μ, ∀ t ≤ T, M t ω = localItoMod (h.correlated_brownian hρ)
      (pathwiseSquareIntegrable_sabrVol (T := T) (α := α) (ν := ν) h.left_adapted hZc) t ω) :
    ∃ F, IsAbsorbedSABR h hZc hβ hρ ν α f₀ T F := by
  obtain ⟨F, h1, h2, h3, h4, h5, _, h6⟩ := exists_absorbed_of_version (h.correlated_brownian hρ)
    (continuous_correlatedNoise hZc hZc') (stronglyAdapted_sabrVol h.left_adapted)
    (continuous_sabrVol hZc) hβ hβ1 hf₀ T hM hMc hMI
  exact ⟨F, h1, h2, h3, h4, h5, h6⟩

/-- **Existence of the absorbed SABR process.** On a filtered probability space with two
independent Brownian motions with continuous paths, whose `σ`-algebra at time zero contains the
null sets, some process has the property `IsAbsorbedSABR`. -/
theorem exists_isAbsorbedSABR (h : IsBrownianFamily ![Z, Z'] ℱ μ)
    (hZc : ∀ ω, Continuous fun t ↦ Z t ω) (hZc' : ∀ ω, Continuous fun t ↦ Z' t ω)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hβ : 0 ≤ β) (hβ1 : β < 1) (hρ : |ρ| ≤ 1) (ν α : ℝ) (hf₀ : 0 < f₀) (T : ℝ≥0) :
    ∃ F, IsAbsorbedSABR h hZc hβ hρ ν α f₀ T F := by
  have hW := h.correlated_brownian hρ
  have hWc := continuous_correlatedNoise (ρ := ρ) hZc hZc'
  have hS := pathwiseSquareIntegrable_sabrVol (T := T) (α := α) (ν := ν) h.left_adapted hZc
  obtain ⟨M, hM, hMc, hMI⟩ := exists_continuous_version h0
    (localItoMod_isStronglyPredictable hW hWc hS).stronglyAdapted
    (localItoMod_continuousOn hW hWc hS)
  exact exists_isAbsorbedSABR_of_version h hZc hZc' hβ hβ1 hρ ν α hf₀ T hM hMc hMI

/-- **Existence for the null-augmented filtration.** On every filtered probability space with two
independent Brownian motions with continuous paths, some process has the property
`IsAbsorbedSABR` for the filtration enlarged by the null sets. -/
theorem exists_isAbsorbedSABR_nullAugmentation (h : IsBrownianFamily ![Z, Z'] ℱ μ)
    (hZc : ∀ ω, Continuous fun t ↦ Z t ω) (hZc' : ∀ ω, Continuous fun t ↦ Z' t ω)
    (hβ : 0 ≤ β) (hβ1 : β < 1) (hρ : |ρ| ≤ 1) (ν α : ℝ) (hf₀ : 0 < f₀) (T : ℝ≥0) :
    ∃ F, IsAbsorbedSABR (IsBrownianFamily.nullAugmentation h) hZc hβ hρ ν α f₀ T F :=
  exists_isAbsorbedSABR (IsBrownianFamily.nullAugmentation h) hZc hZc'
    le_sup_right hβ hβ1 hρ ν α hf₀ T

/-- **The model is not empty.** For all parameters `β ∈ [0, 1)`, `|ρ| ≤ 1`, `ν`, `α`, `f₀ > 0` and
every horizon, some filtered probability space with two independent Brownian motions with continuous
paths carries an absorbed SABR process. -/
theorem exists_space_isAbsorbedSABR (hβ : 0 ≤ β) (hβ1 : β < 1) (hρ : |ρ| ≤ 1) (ν α : ℝ)
    (hf₀ : 0 < f₀) (T : ℝ≥0) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℝ≥0 mΩ) (Z Z' F : ℝ≥0 → Ω → ℝ) (h : IsBrownianFamily ![Z, Z'] ℱ μ)
      (hZc : ∀ ω, Continuous fun t ↦ Z t ω), (∀ ω, Continuous fun t ↦ Z' t ω) ∧
        IsAbsorbedSABR h hZc hβ hρ ν α f₀ T F := by
  obtain ⟨Ω, mΩ, P, hP, 𝓖, W, hW, hc, -⟩ := exists_isBrownianFamily (Fin 2)
  have e : ![W 0, W 1] = W := by funext i; fin_cases i <;> rfl
  have h : IsBrownianFamily ![W 0, W 1] 𝓖 P := e ▸ hW
  obtain ⟨F, hF⟩ := exists_isAbsorbedSABR_nullAugmentation h (hc 0) (hc 1) hβ hβ1 hρ ν α hf₀ T
  exact ⟨Ω, mΩ, P, hP, _, W 0, W 1, F, _, hc 0, hc 1, hF⟩

/-! ### Uniqueness -/

variable {F G : ℝ≥0 → Ω → ℝ}

/-- **The equation of the state.** While `F` is above the level `δ`, `X = F ^ (1 - β) / (1 - β)`
solves the equation with noise `∫ σ dW` and drift `-b σ² / X`, almost surely at all times. -/
theorem IsAbsorbedSABR.stateEquation {h : IsBrownianFamily ![Z, Z'] ℱ μ}
    {hZc : ∀ ω, Continuous fun t ↦ Z t ω} {hβ : 0 ≤ β} {hρ : |ρ| ≤ 1}
    (hF : IsAbsorbedSABR h hZc hβ hρ ν α f₀ T F) (hZc' : ∀ ω, Continuous fun t ↦ Z' t ω)
    (hβ1 : β < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, (∀ s ≤ t, δ < F s ω) → stateOfFwd β (F t ω)
      = (stateOfFwd β f₀ + localItoMod (h.correlated_brownian hρ) (pathwiseSquareIntegrable_sabrVol
          (T := T) (α := α) (ν := ν) h.left_adapted hZc) t ω)
        + ∫ s in Set.Ioc 0 t, cutDrift (fun s ↦ singularDrift β * sabrVol α ν Z s ω ^ 2)
          (stateOfFwd β δ) s (stateOfFwd β (F s ω)) ∂timeMeasure := by
  have hσ := stronglyAdapted_sabrVol (α := α) (ν := ν) h.left_adapted
  have hσc := continuous_sabrVol (α := α) (ν := ν) hZc
  have hW := h.correlated_brownian hρ
  have hWc := continuous_correlatedNoise (ρ := ρ) hZc hZc'
  have hito := ito_until (T := T) (H := sabrVol α ν Z) hW hWc hF.adapted hF.continuous
    (a := fun _ _ ↦ 0) (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ continuous_const)
    (b := fun t ω ↦ sabrVol α ν Z t ω * F t ω ^ β)
    (fun t ↦ (hσ t).mul ((Real.continuous_rpow_const hβ).comp_stronglyMeasurable (hF.adapted t)))
    (fun ω ↦ (hσc ω).mul ((hF.continuous ω).rpow_const fun _ ↦ Or.inr hβ))
    (pathwiseSquareIntegrable_sabrVol h.left_adapted hZc) (c := f₀) hδ
    (f := stateOfFwd β) (f' := fun f ↦ f ^ (-β)) (f'' := fun f ↦ -β * f ^ (-β - 1))
    (fun _ ↦ contDiffAt_stateOfFwd) (fun _ ↦ hasDerivAt_stateOfFwd hβ1)
    (fun _ hf ↦ Real.hasDerivAt_rpow_const (Or.inl hf.ne')) ?_ ?_
  · filter_upwards [hito] with ω hω t ht hs
    rw [hω t ht hs, add_right_comm]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs' ↦ ?_
    have h1 := hs s hs'.2
    simp only [cutDrift, max_eq_left (stateOfFwd_le hβ1 hδ.le h1.le)]
    exact stateOfFwd_drift hβ1 (hδ.trans h1) _
  · filter_upwards [hF.equation] with ω hω t ht hs
    rw [hω t ht fun s hst ↦ hδ.trans_le (hs s hst.le)]
    simp [driftPath]
  · intro ω t ht
    have h1 : 0 < F t ω := hδ.trans_le (ht t le_rfl)
    rw [mul_comm, mul_assoc, ← Real.rpow_add h1, add_neg_cancel, Real.rpow_zero, mul_one]

/-- **Pathwise uniqueness.** For `0 ≤ β < 1` and `f₀ > 0`, two absorbed SABR processes with the same
data, for the same two Brownian motions with continuous paths, agree almost surely at all times in
`[0, T]`. -/
theorem IsAbsorbedSABR.ae_eq {h : IsBrownianFamily ![Z, Z'] ℱ μ}
    {hZc : ∀ ω, Continuous fun t ↦ Z t ω} {hβ : 0 ≤ β} {hρ : |ρ| ≤ 1}
    (hF : IsAbsorbedSABR h hZc hβ hρ ν α f₀ T F) (hG : IsAbsorbedSABR h hZc hβ hρ ν α f₀ T G)
    (hZc' : ∀ ω, Continuous fun t ↦ Z' t ω) (hβ1 : β < 1) (hf₀ : 0 < f₀) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, F t ω = G t ω := by
  have hσc := continuous_sabrVol (α := α) (ν := ν) hZc
  filter_upwards [ae_all_iff.2 fun n ↦ hF.stateEquation hZc' hβ1 (cutLevel_pos n),
    ae_all_iff.2 fun n ↦ hG.stateEquation hZc' hβ1 (cutLevel_pos n)] with ω h1 h2
  have hq : Continuous fun s ↦ singularDrift β * sabrVol α ν Z s ω ^ 2 :=
    continuous_const.mul ((hσc ω).pow 2)
  -- the two agree while both are positive
  have hA (t : ℝ≥0) (ht : t ≤ T) (hf : ∀ s ≤ t, 0 < F s ω) (hg : ∀ s ≤ t, 0 < G s ω) :
      F t ω = G t ω := by
    obtain ⟨u, hu, hmin⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_isMinOn
      ⟨0, le_rfl, zero_le⟩ ((hF.continuous ω).min (hG.continuous ω)).continuousOn
    obtain ⟨n, hn⟩ := exists_cutLevel_lt (lt_min (hf u hu.2) (hg u hu.2))
    have hlev (s : ℝ≥0) (hs : s ≤ t) : cutLevel n < min (F s ω) (G s ω) :=
      hn.trans_le (hmin (show s ∈ Set.Icc 0 t from ⟨zero_le, hs⟩))
    have hF' (s : ℝ≥0) (hs : s ≤ t) := (hlev s hs).trans_le (min_le_left _ _)
    have hG' (s : ℝ≥0) (hs : s ≤ t) := (hlev s hs).trans_le (min_le_right _ _)
    have hle (s : ℝ≥0) (hs : s ≤ t) :=
      stateOfFwd_le hβ1 (cutLevel_pos n).le (hF' s hs).le
    have key := eq_of_cutDrift hq (stateOfFwd_pos hβ1 (cutLevel_pos n))
      ((continuous_stateOfFwd hβ1).comp (hF.continuous ω))
      ((continuous_stateOfFwd hβ1).comp (hG.continuous ω))
      (fun s hs ↦ h1 n s (hs.trans ht) fun r hr ↦ hF' r (hr.trans hs))
      (fun s hs ↦ h2 n s (hs.trans ht) fun r hr ↦ hG' r (hr.trans hs)) hle hle t le_rfl
    have h3 := congrArg (fwdOfState β) key
    simpa only [Function.comp_apply, fwdOfState_stateOfFwd hβ1 (hF.nonneg t ω),
      fwdOfState_stateOfFwd hβ1 (hG.nonneg t ω)] using h3
  intro t ht
  rcases (hF.nonneg t ω).eq_or_lt with h0 | h0
  · rcases (hG.nonneg t ω).eq_or_lt with h0' | h0'
    · rw [← h0, ← h0']
    · exact (eq_of_pos_of_agree (T := T) (hG.continuous ω) (hF.continuous ω)
        (fun s ↦ hF.nonneg s ω) (by rw [hF.initial]; exact hf₀) (hG.absorbed ω)
        (fun s ↦ hG.nonneg s ω) (fun s hs a b ↦ (hA s hs b a).symm) t ht h0').symm
  · exact eq_of_pos_of_agree (T := T) (hF.continuous ω) (hG.continuous ω)
      (fun s ↦ hG.nonneg s ω) (by rw [hG.initial]; exact hf₀) (hF.absorbed ω)
      (fun s ↦ hF.nonneg s ω) hA t ht h0

end MathFinLib.SABR
