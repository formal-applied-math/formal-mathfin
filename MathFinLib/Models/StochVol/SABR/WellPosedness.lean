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

open MathFinLib.PowerDiffusion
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
