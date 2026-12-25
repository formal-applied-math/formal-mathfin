/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.DominatedConvergence
public import MathFinLib.Probability.Analysis.MomentBounds
public import MathFinLib.Probability.Analysis.RunningSup
public import MathFinLib.Probability.Martingales.DoobLp
public import MathFinLib.Probability.Martingales.LocalBracket

/-!
# The Burkholder-Davis-Gundy inequalities for continuous local martingales

Let `M` be an adapted continuous local martingale started at `0` and `A` its bracket. For every
`p > 0` and every time `T`

`E sup_{t ≤ T} |M_t|^p ≤ C_p E A_T^{p/2}` and `E A_T^{p/2} ≤ C_p E sup_{t ≤ T} |M_t|^p`,

with one constant `C_p` that depends on `p` only. Both sides are integrals in `ℝ≥0∞`, so nothing is
assumed about their finiteness. The same holds with the suprema over all times in place of the
values at `T`.

The proof compares the two sides level by level, by an inequality between distribution functions
as in Burkholder's paper of 1973. A **good-`λ` inequality** for two random variables `f` and `g`
says that `f` is rarely above `β t` while `g` is below `δ t`, compared with the probability that `f`
reaches `t`. Integrated against `t^{p-1} dt` it bounds the `p`-th moment of `f` by that of `g`. For
`sup |M|` and `√A` it holds in both directions with `β = 2`: stop `M` when the other quantity
reaches `δ t`, subtract the martingale stopped when the first one reaches `t`, and use
`E (U_T - V_T)² = E (A_{κ ∧ T} - A_{κ ∧ τ ∧ T})` for what is left. Itô's formula is not needed, and
the filtration need not be complete.

## Main definitions

* `bdgConst p`: the constant `C_p`.

## Main results

* `IsLocalBracket.lintegral_runningSup_rpow_le`: the bracket bounds the maximum.
* `IsLocalBracket.lintegral_rpow_le`: the maximum bounds the bracket.
* `IsLocalBracket.lintegral_runningSup_rpow_ne_top_iff`: one side is finite when the other is.
* `IsLocalBracket.lintegral_iSup_rpow_le_and`: both inequalities over all times.

## References

* [D. L. Burkholder, B. J. Davis and R. F. Gundy, *Integral inequalities for convex functions of
  operators on martingales*][BurkholderDavisGundy1972]
* [D. L. Burkholder, *Distribution function inequalities for martingales*][Burkholder1973]
* [B. Davis, *On the integrability of the martingale square function*][Davis1970], for `p = 1`
* [I. Karatzas and S. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Theorem 3.3.28
* [D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*][RevuzYor], §IV.4

## Tags

Burkholder-Davis-Gundy inequality, good-lambda inequality, continuous local martingale, quadratic
variation, maximal inequality, moments, MSC 60G44, MSC 60E15, MSC 60H05
-/

@[expose] public section

noncomputable section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-! ### Bounded martingales -/

/-- A continuous path whose maximal norm up to `T` is below a level does not reach it before `T`. -/
private theorem le_hittingAfter_norm_of_runningSup_lt {M : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hc : Continuous fun t ↦ M t ω) {c T : ℝ≥0} (h : runningSup (fun s ↦ M s ω) T < c) :
    (T : WithTop ℝ≥0) ≤ hittingAfter M {x | (c : ℝ) ≤ ‖x‖} ⊥ ω :=
  le_hittingAfter_norm_of_forall_lt hc fun s hs ↦ by
    have h1 := (enorm_le_runningSup (fun s ↦ M s ω) hs).trans_lt h
    rwa [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)] at h1

/-- An increasing process whose value at `T` is below a level does not reach it before `T`. -/
private theorem IsIncreasingProcess.le_hittingAfter_norm {𝓕 : Filtration ℝ≥0 mΩ} {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) {ω : Ω} {c T : ℝ≥0}
    (h : ENNReal.ofReal (A T ω) ^ (2 : ℝ)⁻¹ < c) :
    (T : WithTop ℝ≥0) ≤ hittingAfter A {x | ((c ^ 2 : ℝ≥0) : ℝ) ≤ ‖x‖} ⊥ ω :=
  le_hittingAfter_norm_of_forall_lt (hA.continuous ω) fun s hs ↦ by
    rw [Real.norm_of_nonneg (hA.nonneg _ ω)]
    refine (hA.mono ω hs).trans_lt ?_
    rwa [ENNReal.rpow_inv_lt_iff two_pos, ENNReal.rpow_ofNat, ← ENNReal.coe_pow,
      ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (hA.nonneg _ ω)] at h

section Bounded

variable {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {M A : ℝ≥0 → Ω → ℝ}
  {κ τ : Ω → WithTop ℝ≥0} {C : ℝ}

/-- The part of a bounded martingale between two stopping times, up to `T`: by Doob's inequality
its maximum is controlled by its last value, and the mean square of that is the mean increase of the
bracket. -/
private theorem lintegral_sq_stopped_sub (hA : IsBracket 𝓕 P M A) (hM : Martingale M 𝓕 P)
    (hc : ∀ ω, Continuous fun t ↦ M t ω) (h0 : ∀ ω, M 0 ω = 0) (hC : ∀ t ω, ‖M t ω‖ ≤ C)
    (hκ : IsStoppingTime 𝓕 κ) (hτ : IsStoppingTime 𝓕 τ) (T : ℝ≥0) :
    ∫⁻ ω, runningSup (fun t ↦
        stoppedProcess M κ t ω - stoppedProcess (stoppedProcess M κ) τ t ω) T ^ 2 ∂P
      ≤ 4 * ∫⁻ ω, ‖stoppedProcess M κ T ω - stoppedProcess (stoppedProcess M κ) τ T ω‖ₑ ^ 2 ∂P ∧
    ∫⁻ ω, ‖stoppedProcess M κ T ω - stoppedProcess (stoppedProcess M κ) τ T ω‖ₑ ^ 2 ∂P
      = ∫⁻ ω, ENNReal.ofReal
        (stoppedProcess A κ T ω - stoppedProcess (stoppedProcess A κ) τ T ω) ∂P := by
  have hU := martingale_stoppedProcess_of_zero hM hc h0 hκ
  have hUc (ω : Ω) := (hc ω).stoppedProcess κ
  have hU0 (ω : Ω) : stoppedProcess M κ 0 ω = 0 :=
    (stoppedProcess_eq_of_le (show ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ κ ω from bot_le)).trans (h0 ω)
  have hV := martingale_stoppedProcess_of_zero hU hUc hU0 hτ
  have hVc (ω : Ω) := (hUc ω).stoppedProcess τ
  have hV0 (ω : Ω) : stoppedProcess (stoppedProcess M κ) τ 0 ω = 0 :=
    (stoppedProcess_eq_of_le (show ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω from bot_le)).trans (hU0 ω)
  have hBU := hA.stoppedProcess hc h0 hκ
  have hBV := hBU.stoppedProcess hUc hU0 hτ
  have hUb (t : ℝ≥0) (ω : Ω) : ‖stoppedProcess M κ t ω‖ ≤ C := hC _ _
  have hVb (t : ℝ≥0) (ω : Ω) : ‖stoppedProcess (stoppedProcess M κ) τ t ω‖ ≤ C := hUb _ _
  set U := stoppedProcess M κ
  set V := stoppedProcess U τ
  set a := stoppedProcess A κ
  constructor
  · have h1 := (hU.sub hV).lintegral_iSup_le_enorm_rpow_le T
      (fun ω ↦ ((hUc ω).sub (hVc ω)).isCadlag.isRightContinuous) one_lt_two
    have h2 : ENNReal.ofReal ((2 / (2 - 1) : ℝ) ^ (2 : ℝ)) = 4 := by norm_num
    rw [h2] at h1
    simp only [ENNReal.rpow_ofNat, Pi.sub_apply] at h1
    exact h1
  · have hsq {Z : Ω → ℝ} {c : ℝ} (hZ : Integrable Z P) (hZc : ∀ ω, ‖Z ω‖ ≤ c) :
        Integrable (fun ω ↦ Z ω ^ 2) P :=
      ((MemLp.of_bound hZ.aestronglyMeasurable c (ae_of_all _ hZc)) : MemLp _ 2 P).integrable_sq
    have hU2 := hsq (hU.integrable T) (hUb T)
    have hV2 := hsq (hV.integrable T) (hVb T)
    have hD2 : Integrable (fun ω ↦ (U T ω - V T ω) ^ 2) P :=
      hsq ((hU.integrable T).sub (hV.integrable T)) fun ω ↦
        (norm_sub_le _ _).trans (add_le_add (hUb T ω) (hVb T ω))
    have hX := martingale_stopped_mul_sub_stopped hU.stronglyAdapted hUc hU hUc hτ hVb
    have hX0 := hX.setIntegral_eq (zero_le (a := T)) MeasurableSet.univ
    simp only [setIntegral_univ] at hX0
    have hXi : Integrable (fun ω ↦ 2 * (V T ω * (U T ω - V T ω))) P :=
      (hX.integrable T).const_mul 2
    have hUV : Integrable (fun ω ↦ U T ω ^ 2 - V T ω ^ 2) P := hU2.sub hV2
    have hAi : Integrable (fun ω ↦ a T ω - stoppedProcess a τ T ω) P :=
      (hBU.integrable hU2).sub (hBV.integrable hV2)
    have hint : ∫ ω, (U T ω - V T ω) ^ 2 ∂P = ∫ ω, (a T ω - stoppedProcess a τ T ω) ∂P := by
      calc ∫ ω, (U T ω - V T ω) ^ 2 ∂P
        _ = ∫ ω, ((U T ω ^ 2 - V T ω ^ 2) - 2 * (V T ω * (U T ω - V T ω))) ∂P :=
          integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
        _ = ∫ ω, U T ω ^ 2 ∂P - ∫ ω, V T ω ^ 2 ∂P := by
          rw [integral_sub hUV hXi, integral_const_mul, ← hX0, integral_sub hU2 hV2]
          simp [hV0, V]
        _ = _ := by
          rw [integral_sub (hBU.integrable hU2) (hBV.integrable hV2), hBU.integral_eq hU0 hU2,
            hBV.integral_eq hV0 hV2]
    rw [← ofReal_integral_eq_lintegral_ofReal hAi (ae_of_all _ fun ω ↦ sub_nonneg.2
      (hBU.mono ω ((le_untopA_min_iff).1 le_rfl).1)), ← hint,
      ofReal_integral_eq_lintegral_ofReal hD2 (ae_of_all _ fun ω ↦ sq_nonneg _)]
    exact lintegral_congr fun ω ↦ by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]

/-- The bracket controls the maximum, at one level. -/
private theorem measure_lt_runningSup_le (hA : IsBracket 𝓕 P M A) (hM : Martingale M 𝓕 P)
    (hc : ∀ ω, Continuous fun t ↦ M t ω) (h0 : ∀ ω, M 0 ω = 0) (hC : ∀ t ω, ‖M t ω‖ ≤ C)
    (T δ : ℝ≥0) {t : ℝ≥0} (ht : 0 < t) :
    P {ω | (2 : ℝ≥0) * t < runningSup (fun s ↦ M s ω) T ∧
        ENNReal.ofReal (A T ω) ^ (2 : ℝ)⁻¹ < δ * t}
      ≤ (4 * δ ^ 2 : ℝ≥0) * P {ω | t ≤ runningSup (fun s ↦ M s ω) T} := by
  set c : ℝ := (((δ * t) ^ 2 : ℝ≥0) : ℝ) with hcdef
  set κ : Ω → WithTop ℝ≥0 := hittingAfter A {x | c ≤ ‖x‖} ⊥
  set τ : Ω → WithTop ℝ≥0 := hittingAfter M {x | (t : ℝ) ≤ ‖x‖} ⊥
  have hκ : IsStoppingTime 𝓕 κ := hA.adapted.isStoppingTime_hittingAfter_norm hA.continuous _ _
  have hτ : IsStoppingTime 𝓕 τ := hM.stronglyAdapted.isStoppingTime_hittingAfter_norm hc _ _
  obtain ⟨h1, h2⟩ := lintegral_sq_stopped_sub hA hM hc h0 hC hκ hτ T
  have hAc (s : ℝ≥0) (ω : Ω) : ‖stoppedProcess A κ s ω‖ ≤ c :=
    norm_stoppedProcess_hittingAfter_le hA.continuous
      (by rw [show A ⊥ ω = 0 from hA.zero ω, norm_zero]; exact NNReal.coe_nonneg _) s
  have hMt (s : ℝ≥0) (ω : Ω) : ‖stoppedProcess M τ s ω‖ₑ ≤ t := by
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (norm_stoppedProcess_hittingAfter_le hc
      (by rw [show M ⊥ ω = 0 from h0 ω, norm_zero]; exact t.coe_nonneg) s)
  -- the bracket grows by at most `(δ t)²`, and not at all if `M` does not reach the level `t`
  have h3 : ∫⁻ ω, ENNReal.ofReal
      (stoppedProcess A κ T ω - stoppedProcess (stoppedProcess A κ) τ T ω) ∂P
      ≤ ((δ * t) ^ 2 : ℝ≥0) * P {ω | t ≤ runningSup (fun s ↦ M s ω) T} := by
    refine le_trans (lintegral_mono fun ω ↦ ?_) (lintegral_indicator_const_le _ _)
    by_cases hω : (t : ℝ≥0∞) ≤ runningSup (fun s ↦ M s ω) T
    · rw [indicator_of_mem (show ω ∈ {ω | (t : ℝ≥0∞) ≤ runningSup (fun s ↦ M s ω) T} from hω),
        ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal ((sub_le_self _ (hA.nonneg _ ω)).trans
        ((le_abs_self _).trans (hAc T ω)))
    · have h5 : (T : WithTop ℝ≥0) ≤ τ ω :=
        le_hittingAfter_norm_of_runningSup_lt (hc ω) (not_le.1 hω)
      rw [stoppedProcess_eq_of_le h5, sub_self, ENNReal.ofReal_zero]
      exact zero_le
  have h4 : {ω | (2 : ℝ≥0) * t < runningSup (fun s ↦ M s ω) T ∧
      ENNReal.ofReal (A T ω) ^ (2 : ℝ)⁻¹ < δ * t}
      ⊆ {ω | (t : ℝ≥0∞) ^ 2 ≤ runningSup (fun s ↦
        stoppedProcess M κ s ω - stoppedProcess (stoppedProcess M κ) τ s ω) T ^ 2} := by
    rintro ω ⟨h5, h6⟩
    have h7 : (T : WithTop ℝ≥0) ≤ κ ω :=
      hA.le_hittingAfter_norm (by exact_mod_cast h6)
    obtain ⟨s, hs⟩ := lt_iSup_iff.1 h5
    obtain ⟨hsT, hs⟩ := lt_iSup_iff.1 hs
    have hsκ : (s : WithTop ℝ≥0) ≤ κ ω := (WithTop.coe_le_coe.2 hsT).trans h7
    have h8 : stoppedProcess (stoppedProcess M κ) τ s ω = stoppedProcess M τ s ω := by
      rw [stoppedProcess_stoppedProcess, inf_comm, ← stoppedProcess_stoppedProcess,
        stoppedProcess_eq_of_le hsκ]
    have h9 : (t : ℝ≥0∞) + t ≤ ‖M s ω - stoppedProcess M τ s ω‖ₑ + t := by
      calc (t : ℝ≥0∞) + t = (2 : ℝ≥0) * t := by rw [← two_mul]; norm_num
        _ ≤ ‖(M s ω - stoppedProcess M τ s ω) + stoppedProcess M τ s ω‖ₑ := by
          rw [sub_add_cancel]; exact hs.le
        _ ≤ _ := (eNorm_add_le _ _).trans (add_le_add_right (hMt s ω) _)
    refine pow_le_pow_left₀ zero_le (((ENNReal.add_le_add_iff_right ENNReal.coe_ne_top).1 h9).trans
      (le_trans (le_of_eq ?_) (enorm_le_runningSup _ hsT))) 2
    rw [h8, stoppedProcess_eq_of_le hsκ]
  have hU := stronglyAdapted_stoppedProcess hM.stronglyAdapted
    (fun ω ↦ (hc ω).isCadlag.isRightContinuous) hκ
  have hUc (ω : Ω) := (hc ω).stoppedProcess κ
  have hV := stronglyAdapted_stoppedProcess hU (fun ω ↦ (hUc ω).isCadlag.isRightContinuous) hτ
  have hVc (ω : Ω) := (hUc ω).stoppedProcess τ
  have h5 : (t : ℝ≥0∞) ^ 2 * P {ω | (2 : ℝ≥0) * t < runningSup (fun s ↦ M s ω) T ∧
        ENNReal.ofReal (A T ω) ^ (2 : ℝ)⁻¹ < δ * t}
      ≤ (t : ℝ≥0∞) ^ 2 * ((4 * δ ^ 2 : ℝ≥0) * P {ω | t ≤ runningSup (fun s ↦ M s ω) T}) :=
    calc _ ≤ _ := mul_le_mul_right (measure_mono h4) _
      _ ≤ _ := mul_meas_ge_le_lintegral₀ ((measurable_runningSup
          (fun s ↦ ((hU s).mono (𝓕.le s)).sub ((hV s).mono (𝓕.le s)))
          (fun ω ↦ (hUc ω).sub (hVc ω)) measurable_const measurable_id).pow_const 2).aemeasurable _
      _ ≤ _ := h1.trans (mul_le_mul_right (h2.trans_le h3) _)
      _ = _ := by push_cast; ring
  exact (ENNReal.mul_le_mul_iff_right (by simpa using ht.ne') (by simp)).1 h5

/-- The maximum controls the bracket, at one level. -/
private theorem measure_lt_bracket_le (hA : IsBracket 𝓕 P M A) (hM : Martingale M 𝓕 P)
    (hc : ∀ ω, Continuous fun t ↦ M t ω) (h0 : ∀ ω, M 0 ω = 0) (hC : ∀ t ω, ‖M t ω‖ ≤ C)
    (T δ : ℝ≥0) {t : ℝ≥0} (ht : 0 < t) :
    P {ω | (2 : ℝ≥0) * t < ENNReal.ofReal (A T ω) ^ (2 : ℝ)⁻¹ ∧
        runningSup (fun s ↦ M s ω) T < δ * t}
      ≤ (4 * δ ^ 2 : ℝ≥0) * P {ω | t ≤ ENNReal.ofReal (A T ω) ^ (2 : ℝ)⁻¹} := by
  set c : ℝ := ((t ^ 2 : ℝ≥0) : ℝ) with hcdef
  set κ : Ω → WithTop ℝ≥0 := hittingAfter M {x | ((δ * t : ℝ≥0) : ℝ) ≤ ‖x‖} ⊥
  set τ : Ω → WithTop ℝ≥0 := hittingAfter A {x | c ≤ ‖x‖} ⊥
  have hκ : IsStoppingTime 𝓕 κ := hM.stronglyAdapted.isStoppingTime_hittingAfter_norm hc _ _
  have hτ : IsStoppingTime 𝓕 τ := hA.adapted.isStoppingTime_hittingAfter_norm hA.continuous _ _
  obtain ⟨-, h2⟩ := lintegral_sq_stopped_sub hA hM hc h0 hC hκ hτ T
  have hAc (s : ℝ≥0) (ω : Ω) : ‖stoppedProcess A τ s ω‖ ≤ c :=
    norm_stoppedProcess_hittingAfter_le hA.continuous
      (by rw [show A ⊥ ω = 0 from hA.zero ω, norm_zero]; exact NNReal.coe_nonneg _) s
  have hMt (s : ℝ≥0) (ω : Ω) : ‖stoppedProcess M κ s ω‖ₑ ≤ (δ * t : ℝ≥0) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (norm_stoppedProcess_hittingAfter_le hc
      (by rw [show M ⊥ ω = 0 from h0 ω, norm_zero]; exact NNReal.coe_nonneg _) s)
  -- the martingale moves by at most `2 δ t`, and not at all if `A` does not reach the level `t²`
  have h3 : ∫⁻ ω, ‖stoppedProcess M κ T ω - stoppedProcess (stoppedProcess M κ) τ T ω‖ₑ ^ 2 ∂P
      ≤ ((2 * (δ * t)) ^ 2 : ℝ≥0) * P {ω | t ≤ ENNReal.ofReal (A T ω) ^ (2 : ℝ)⁻¹} := by
    refine le_trans (lintegral_mono fun ω ↦ ?_) (lintegral_indicator_const_le _ _)
    by_cases hω : (t : ℝ≥0∞) ≤ ENNReal.ofReal (A T ω) ^ (2 : ℝ)⁻¹
    · rw [indicator_of_mem (show ω ∈ {ω | (t : ℝ≥0∞) ≤ ENNReal.ofReal (A T ω) ^ (2 : ℝ)⁻¹}
        from hω), ENNReal.coe_pow]
      refine pow_le_pow_left₀ zero_le (eNorm_sub_le.trans ((add_le_add (hMt T ω)
        (show ‖stoppedProcess (stoppedProcess M κ) τ T ω‖ₑ ≤ _ from hMt _ ω)).trans_eq ?_)) 2
      rw [← ENNReal.coe_add, two_mul]
    · have h5 : (T : WithTop ℝ≥0) ≤ τ ω := hA.le_hittingAfter_norm (not_le.1 hω)
      rw [stoppedProcess_eq_of_le h5, sub_self, eNorm_zero, zero_pow two_ne_zero]
      exact zero_le
  have h4 : {ω | (2 : ℝ≥0) * t < ENNReal.ofReal (A T ω) ^ (2 : ℝ)⁻¹ ∧
      runningSup (fun s ↦ M s ω) T < δ * t}
      ⊆ {ω | (t : ℝ≥0∞) ^ 2 ≤ ENNReal.ofReal
        (stoppedProcess A κ T ω - stoppedProcess (stoppedProcess A κ) τ T ω)} := by
    rintro ω ⟨h5, h6⟩
    have h7 : (T : WithTop ℝ≥0) ≤ κ ω :=
      le_hittingAfter_norm_of_runningSup_lt (hc ω) (by exact_mod_cast h6)
    have h8 : stoppedProcess (stoppedProcess A κ) τ T ω = stoppedProcess A τ T ω := by
      rw [stoppedProcess_stoppedProcess, inf_comm, ← stoppedProcess_stoppedProcess,
        stoppedProcess_eq_of_le h7]
    rw [ENNReal.lt_rpow_inv_iff two_pos, ENNReal.rpow_ofNat, ← ENNReal.coe_mul, ← ENNReal.coe_pow,
      ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (NNReal.coe_nonneg _)]
      at h5
    change (t : ℝ≥0∞) ^ 2 ≤ _
    rw [h8, stoppedProcess_eq_of_le h7, ← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    have h9 := (le_abs_self _).trans (hAc T ω)
    simp only [hcdef, NNReal.coe_pow, NNReal.coe_mul, NNReal.coe_ofNat] at h5 h9 ⊢
    nlinarith [sq_nonneg (t : ℝ)]
  have ha := (hA.toIsIncreasingProcess.stoppedProcess hκ)
  have h5 : (t : ℝ≥0∞) ^ 2 * P {ω | (2 : ℝ≥0) * t < ENNReal.ofReal (A T ω) ^ (2 : ℝ)⁻¹ ∧
        runningSup (fun s ↦ M s ω) T < δ * t}
      ≤ (t : ℝ≥0∞) ^ 2 * ((4 * δ ^ 2 : ℝ≥0) *
        P {ω | t ≤ ENNReal.ofReal (A T ω) ^ (2 : ℝ)⁻¹}) :=
    calc _ ≤ _ := mul_le_mul_right (measure_mono h4) _
      _ ≤ _ := mul_meas_ge_le_lintegral₀ (((ha.adapted T).mono (𝓕.le T)).measurable.sub
          (((ha.stoppedProcess hτ).adapted T).mono (𝓕.le T)).measurable).ennreal_ofReal.aemeasurable
            _
      _ ≤ _ := h2.symm.trans_le h3
      _ = _ := by push_cast; ring
  exact (ENNReal.mul_le_mul_iff_right (by simpa using ht.ne') (by simp)).1 h5

end Bounded

/-! ### Local martingales -/

/-- **The constant in the Burkholder-Davis-Gundy inequalities**: `C_p = 2^{p (p + 5) / 2 + 1}`, the
same in both directions. It is not the best one. -/
def bdgConst (p : ℝ) : ℝ≥0 := 2 ^ (p * (p + 5) / 2 + 1)

/-- At the first moment the constant is `16`. -/
theorem bdgConst_one : bdgConst 1 = 16 := by
  rw [bdgConst, show (1 : ℝ) * (1 + 5) / 2 + 1 = (4 : ℕ) by norm_num, NNReal.rpow_natCast]
  norm_num

/-- The good-`λ` inequality with `β = 2` and `ε = 4 δ²` for all `δ`. The choice `4 δ² = 2^{-p-1}`
gives the constant `bdgConst p`. -/
private theorem lintegral_rpow_le_bdgConst_mul {P : Measure Ω} [IsFiniteMeasure P]
    {f g : Ω → ℝ≥0∞} (hf : AEMeasurable f P) (hg : AEMeasurable g P) {p : ℝ} (hp : 0 < p)
    (h : ∀ δ t : ℝ≥0, 0 < t → P {ω | (2 : ℝ≥0) * t < f ω ∧ g ω < δ * t}
      ≤ (4 * δ ^ 2 : ℝ≥0) * P {ω | t ≤ f ω}) :
    ∫⁻ ω, f ω ^ p ∂P ≤ bdgConst p * ∫⁻ ω, g ω ^ p ∂P := by
  have hε : (2 : ℝ≥0) ^ p * (4 * (2 ^ (-(p + 3) / 2)) ^ 2) ≤ 2⁻¹ := by
    refine le_of_eq ?_
    rw [← NNReal.rpow_natCast, ← NNReal.rpow_mul, show (4 : ℝ≥0) = 2 ^ (2 : ℝ) by norm_num,
      ← NNReal.rpow_add two_ne_zero, ← NNReal.rpow_add two_ne_zero, ← NNReal.rpow_neg_one]
    congr 1
    push_cast
    ring
  have hC : bdgConst p = 2 * (2 / 2 ^ (-(p + 3) / 2)) ^ p := by
    have h1 : (2 : ℝ≥0) / 2 ^ (-(p + 3) / 2) = 2 ^ ((p + 5) / 2) := by
      rw [show (p + 5) / 2 = 1 - (-(p + 3) / 2) by ring, NNReal.rpow_sub two_ne_zero,
        NNReal.rpow_one]
    rw [bdgConst, h1, ← NNReal.rpow_mul, show p * (p + 5) / 2 + 1 = 1 + (p + 5) / 2 * p by ring,
      NNReal.rpow_add two_ne_zero, NNReal.rpow_one]
  rw [hC, ENNReal.coe_mul, ENNReal.coe_ofNat]
  exact lintegral_rpow_le_of_good_lambda hf hg hp one_le_two (NNReal.rpow_pos two_pos) hε
    fun t ht ↦ h _ t ht

variable {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {M A : ℝ≥0 → Ω → ℝ}

/-- The running maximum of an adapted continuous process is measurable. -/
private theorem measurable_runningSup_of_adapted (hM : StronglyAdapted 𝓕 M)
    (hc : ∀ ω, Continuous fun t ↦ M t ω) (T : ℝ≥0) :
    Measurable fun ω ↦ runningSup (fun t ↦ M t ω) T :=
  measurable_runningSup (fun s ↦ (hM s).mono (𝓕.le s)) hc measurable_const measurable_id

/-- **The upper Burkholder-Davis-Gundy inequality**: for an adapted continuous local martingale `M`
started at `0` with bracket `A` and every `p > 0`,
`E sup_{t ≤ T} |M_t|^p ≤ C_p E A_T^{p/2}`. Neither side is assumed to be finite, and the filtration
need not be complete. -/
theorem IsLocalBracket.lintegral_runningSup_rpow_le (hA : IsLocalBracket 𝓕 P M A)
    (hM : IsLocalMartingale M 𝓕 P) (had : StronglyAdapted 𝓕 M)
    (hc : ∀ ω, Continuous fun t ↦ M t ω) (h0 : ∀ ω, M 0 ω = 0) {p : ℝ} (hp : 0 < p) (T : ℝ≥0) :
    ∫⁻ ω, runningSup (fun t ↦ M t ω) T ^ p ∂P
      ≤ bdgConst p * ∫⁻ ω, ENNReal.ofReal (A T ω) ^ (p / 2) ∂P := by
  obtain ⟨ρ, hρ, hMρ, hAρ, hC, hT⟩ := hA.exists_isBracket_stoppedProcess hM had hc h0
  have hm (n : ℕ) := measurable_runningSup_of_adapted (hMρ n).stronglyAdapted
    (fun ω ↦ (hc ω).stoppedProcess _) T
  refine lintegral_le_of_ae_eventually_le (fun n ↦ ((hm n).pow_const p).aemeasurable)
    (ae_of_all _ fun ω ↦ (hT T ω).mono fun n hn ↦ ENNReal.rpow_le_rpow
      (runningSup_le fun s hs ↦ ?_) hp.le) fun n ↦ ?_
  · rw [← stoppedProcess_eq_of_le (u := M) ((WithTop.coe_le_coe.2 hs).trans hn)]
    exact enorm_le_runningSup (fun t ↦ stoppedProcess M (ρ n) t ω) hs
  · obtain ⟨C, hC⟩ := hC n
    have hAm : Measurable fun ω ↦ ENNReal.ofReal (stoppedProcess A (ρ n) T ω) ^ (2 : ℝ)⁻¹ :=
      ((((hAρ n).adapted T).mono (𝓕.le T)).measurable.ennreal_ofReal).pow_const _
    refine (lintegral_rpow_le_bdgConst_mul (hm n).aemeasurable hAm.aemeasurable hp fun δ t ht ↦
      measure_lt_runningSup_le (hAρ n) (hMρ n) (fun ω ↦ (hc ω).stoppedProcess _)
        (fun ω ↦ (stoppedProcess_eq_of_le (show ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ ρ n ω from
          bot_le)).trans (h0 ω)) hC T δ ht).trans ?_
    refine mul_le_mul_right (lintegral_mono fun ω ↦ ?_) _
    rw [← ENNReal.rpow_mul, inv_mul_eq_div]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
      (hA.mono ω ((le_untopA_min_iff).1 le_rfl).1)) (by positivity)

/-- **The lower Burkholder-Davis-Gundy inequality**: for an adapted continuous local martingale `M`
started at `0` with bracket `A` and every `p > 0`,
`E A_T^{p/2} ≤ C_p E sup_{t ≤ T} |M_t|^p`. Neither side is assumed to be finite, and the filtration
need not be complete. -/
theorem IsLocalBracket.lintegral_rpow_le (hA : IsLocalBracket 𝓕 P M A)
    (hM : IsLocalMartingale M 𝓕 P) (had : StronglyAdapted 𝓕 M)
    (hc : ∀ ω, Continuous fun t ↦ M t ω) (h0 : ∀ ω, M 0 ω = 0) {p : ℝ} (hp : 0 < p) (T : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (A T ω) ^ (p / 2) ∂P
      ≤ bdgConst p * ∫⁻ ω, runningSup (fun t ↦ M t ω) T ^ p ∂P := by
  obtain ⟨ρ, hρ, hMρ, hAρ, hC, hT⟩ := hA.exists_isBracket_stoppedProcess hM had hc h0
  have hm (n : ℕ) := measurable_runningSup_of_adapted (hMρ n).stronglyAdapted
    (fun ω ↦ (hc ω).stoppedProcess _) T
  have hAm (n : ℕ) : Measurable fun ω ↦ ENNReal.ofReal (stoppedProcess A (ρ n) T ω) :=
    (((hAρ n).adapted T).mono (𝓕.le T)).measurable.ennreal_ofReal
  refine lintegral_le_of_ae_eventually_le (fun n ↦ ((hAm n).pow_const (p / 2)).aemeasurable)
    (ae_of_all _ fun ω ↦ (hT T ω).mono fun n hn ↦ by rw [stoppedProcess_eq_of_le hn]) fun n ↦ ?_
  obtain ⟨C, hC⟩ := hC n
  have h1 := lintegral_rpow_le_bdgConst_mul ((hAm n).pow_const _).aemeasurable
    (hm n).aemeasurable hp fun δ t ht ↦
    measure_lt_bracket_le (hAρ n) (hMρ n) (fun ω ↦ (hc ω).stoppedProcess _)
      (fun ω ↦ (stoppedProcess_eq_of_le (show ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ ρ n ω from
        bot_le)).trans (h0 ω)) hC T δ ht
  simp only [← ENNReal.rpow_mul, inv_mul_eq_div] at h1
  refine h1.trans ?_
  refine mul_le_mul_right (lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow
    (runningSup_le fun s hs ↦ ?_) hp.le) _
  exact enorm_le_runningSup (fun t ↦ M t ω) (((le_untopA_min_iff).1 le_rfl).1.trans hs)

/-- **When the maximum has a moment**: for an adapted continuous local martingale `M` started at `0`
with bracket `A` and every `p > 0`, `E sup_{t ≤ T} |M_t|^p` is finite if and only if `E A_T^{p/2}`
is. -/
theorem IsLocalBracket.lintegral_runningSup_rpow_ne_top_iff (hA : IsLocalBracket 𝓕 P M A)
    (hM : IsLocalMartingale M 𝓕 P) (had : StronglyAdapted 𝓕 M)
    (hc : ∀ ω, Continuous fun t ↦ M t ω) (h0 : ∀ ω, M 0 ω = 0) {p : ℝ} (hp : 0 < p) (T : ℝ≥0) :
    ∫⁻ ω, runningSup (fun t ↦ M t ω) T ^ p ∂P ≠ ∞ ↔
      ∫⁻ ω, ENNReal.ofReal (A T ω) ^ (p / 2) ∂P ≠ ∞ :=
  ⟨fun h ↦ ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top h)
      (hA.lintegral_rpow_le hM had hc h0 hp T),
    fun h ↦ ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top h)
      (hA.lintegral_runningSup_rpow_le hM had hc h0 hp T)⟩

/-- **The Burkholder-Davis-Gundy inequalities over all times**: for an adapted continuous local
martingale `M` started at `0` with bracket `A` and every `p > 0`, the moments
`E (sup_t |M_t|)^p` and `E (sup_t A_t)^{p/2}` are at most `C_p` times each other. Neither is assumed
to be finite. -/
theorem IsLocalBracket.lintegral_iSup_rpow_le_and (hA : IsLocalBracket 𝓕 P M A)
    (hM : IsLocalMartingale M 𝓕 P) (had : StronglyAdapted 𝓕 M)
    (hc : ∀ ω, Continuous fun t ↦ M t ω) (h0 : ∀ ω, M 0 ω = 0) {p : ℝ} (hp : 0 < p) :
    ∫⁻ ω, (⨆ t, ‖M t ω‖ₑ) ^ p ∂P
        ≤ bdgConst p * ∫⁻ ω, (⨆ t, ENNReal.ofReal (A t ω)) ^ (p / 2) ∂P ∧
      ∫⁻ ω, (⨆ t, ENNReal.ofReal (A t ω)) ^ (p / 2) ∂P
        ≤ bdgConst p * ∫⁻ ω, (⨆ t, ‖M t ω‖ₑ) ^ p ∂P := by
  have hAm (t : ℝ≥0) : Measurable fun ω ↦ ENNReal.ofReal (A t ω) :=
    ((hA.adapted t).mono (𝓕.le t)).measurable.ennreal_ofReal
  simp only [fun ω ↦ (iSup_runningSup fun t ↦ M t ω).symm]
  rw [lintegral_iSup_rpow (measurable_runningSup_of_adapted had hc) (fun ω ↦ runningSup_mono _) hp,
    lintegral_iSup_rpow hAm (fun ω s t hst ↦ ENNReal.ofReal_le_ofReal (hA.mono ω hst))
      (half_pos hp)]
  exact ⟨iSup_le fun n ↦ (hA.lintegral_runningSup_rpow_le hM had hc h0 hp n).trans
      (mul_le_mul_right (le_iSup (fun n : ℕ ↦ ∫⁻ ω, ENNReal.ofReal (A n ω) ^ (p / 2) ∂P) n) _),
    iSup_le fun n ↦ (hA.lintegral_rpow_le hM had hc h0 hp n).trans
      (mul_le_mul_right (le_iSup (fun n : ℕ ↦ ∫⁻ ω, runningSup (fun s ↦ M s ω) n ^ p ∂P) n) _)⟩

end MathFinLib
