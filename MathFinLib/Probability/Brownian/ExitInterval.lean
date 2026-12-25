/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Probability.Brownian.FirstPassage
import MathFinLib.Probability.Brownian.BrownianMartingale
public import MathFinLib.Probability.Martingales.OptionalStopping

/-!
# The exit of a Brownian motion from an interval

Let `X` be a Brownian motion and `lo < 0 < hi`. The exit time from `(lo, hi)` is the hitting time
`τ = hittingAfter X (Set.Ioo lo hi)ᶜ 0`. It is finite almost surely, since `X` reaches `hi`, but no
constant bounds it. The path stays in `[lo, hi]` up to `τ`, so optional stopping for a bounded
stopped process applies (`Martingale.integral_stoppedValue_of_bounded`). At `τ` the path is at `lo`
or at `hi`, and `E[X_τ] = 0` fixes the two probabilities:

  `P(X_τ = lo) = hi / (hi − lo)`,  `P(X_τ = hi) = −lo / (hi − lo)`.

The path is at `lo` at the exit exactly when it falls to `lo` before it first reaches `hi`. For
`lo = −a` and `hi = 1` this is the chance `1/(1 + a)` that a position in `X`, held until it has
won `1`, is down by `a` at some time before.

The martingale `X_t² − t` gives `E[t ∧ τ] = E[X_{t ∧ τ}²]`, and in the limit the mean exit time
`E[τ] = −lo · hi`.

## Main results

* `IsBrownianReal.ae_hittingAfter_compl_Ioo_ne_top`: the exit time is finite almost surely.
* `IsBrownianReal.ae_stoppedValue_eq_or_eq`: at the exit the path is at `lo` or at `hi`.
* `IsBrownianReal.measureReal_stoppedValue_eq_lower`,
  `IsBrownianReal.measureReal_stoppedValue_eq_upper`: the two exit probabilities.
* `IsBrownianReal.measureReal_exists_le_before_hittingAfter_Ici`: the probability `hi / (hi − lo)`
  that the path falls to `lo` before it reaches `hi`.
* `IsBrownianReal.integral_exitTime_Ioo`: the exit time is integrable with mean `−lo · hi`.

## Scope

As in `FirstPassage.lean`, the paths are continuous everywhere and the sections measurable, and
`X 0 = 0` holds almost surely. The law of the exit time is not derived.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], Calculation 4.15,
  equation (4.5), for the probability at `lo = −a` and `hi = 1`

## Tags

exit time, gambler's ruin, optional stopping, first passage, Brownian motion, MSC 60J65, MSC 60G40
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {lo hi : ℝ}

/-! ### One path -/

/-- Up to its exit time from `(lo, hi)` a continuous path that starts inside is in `[lo, hi]`. -/
lemma mem_Icc_of_le_hittingAfter_compl_Ioo {ω : Ω} (hc : Continuous fun t ↦ X t ω)
    (h0 : X 0 ω ∈ Ioo lo hi)
    {t : ℝ≥0} (ht : t ≤ hittingAfter X (Ioo lo hi)ᶜ 0 ω) : X t ω ∈ Icc lo hi := by
  rcases eq_or_ne t 0 with rfl | h
  · exact Ioo_subset_Icc_self h0
  · exact mem_of_le_hittingAfter isClosed_Icc (by simpa using Ioo_subset_Icc_self) hc
      (pos_iff_ne_zero.2 h) ht

/-- A continuous path that starts in `(lo, hi)` and leaves it is at an end point at the exit. -/
lemma eq_or_eq_of_hittingAfter_compl_Ioo_eq {ω : Ω} (hc : Continuous fun t ↦ X t ω)
    (h0 : X 0 ω ∈ Ioo lo hi)
    {s : ℝ≥0} (hs : hittingAfter X (Ioo lo hi)ᶜ 0 ω = s) : X s ω = lo ∨ X s ω = hi := by
  have h1 := mem_Icc_of_le_hittingAfter_compl_Ioo hc h0 hs.ge
  have h2 := hittingAfter_mem_of_isClosed isOpen_Ioo.isClosed_compl hc hs
  by_contra! h
  exact h2 ⟨h1.1.lt_of_ne' h.1, h1.2.lt_of_ne h.2⟩

/-- A continuous path that starts in `(lo, hi)` and leaves it is at `lo` at the exit exactly when
it falls to `lo` before it reaches `hi`. -/
lemma exists_lt_hittingAfter_Ici_le_iff {ω : Ω} (hc : Continuous fun t ↦ X t ω)
    (h0 : X 0 ω ∈ Ioo lo hi)
    {s : ℝ≥0} (hs : hittingAfter X (Ioo lo hi)ᶜ 0 ω = s) :
    (∃ t : ℝ≥0, t < hittingAfter X (Ici hi) 0 ω ∧ X t ω ≤ lo) ↔ X s ω = lo := by
  constructor
  · rintro ⟨t, ht, hlo⟩
    refine (eq_or_eq_of_hittingAfter_compl_Ioo_eq hc h0 hs).resolve_right fun hhi ↦ ht.not_ge ?_
    have hst : (s : WithTop ℝ≥0) ≤ t :=
      hs ▸ hittingAfter_le_of_mem zero_le fun h : X t ω ∈ Ioo lo hi ↦ h.1.not_ge hlo
    exact (hittingAfter_le_of_mem zero_le hhi.ge).trans hst
  · refine fun h ↦ ⟨s, lt_of_not_ge fun hle ↦ ?_, h.le⟩
    obtain ⟨u, hu, hhi⟩ := (hittingAfter_Ici_le_iff hc hi s).1 hle
    rcases hu.eq_or_lt with rfl | hu
    · exact (h0.1.trans h0.2).not_ge (h ▸ hhi)
    · exact notMem_of_lt_hittingAfter (hs ▸ WithTop.coe_lt_coe.2 hu) zero_le
        fun h : X u ω ∈ Ioo lo hi ↦ h.2.not_ge hhi

end MathFinLib

namespace ProbabilityTheory.IsBrownianReal

open MathFinLib MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {lo hi : ℝ}

/-- **A Brownian motion leaves every interval `(lo, hi)` with `0 < hi`**, almost surely. -/
theorem ae_hittingAfter_compl_Ioo_ne_top (hB : IsBrownianReal X P) (hX : ∀ t, Measurable (X t))
    (lo : ℝ) (hhi : 0 < hi) : ∀ᵐ ω ∂P, hittingAfter X (Ioo lo hi)ᶜ 0 ω ≠ ⊤ := by
  filter_upwards [hB.ae_hittingAfter_Ici_ne_top hX hhi] with ω hω
  exact ne_top_of_le_ne_top hω
    (hittingAfter_apply_anti X 0 ω fun x (hx : hi ≤ x) h ↦ h.2.not_ge hx)

/-- A Brownian motion starts in `(lo, hi)`, almost surely, when `lo < 0 < hi`. -/
lemma ae_zero_mem_Ioo (hB : IsBrownianReal X P) (hlo : lo < 0) (hhi : 0 < hi) :
    ∀ᵐ ω ∂P, X 0 ω ∈ Ioo lo hi := by
  filter_upwards [hB.eval_zero_ae_eq_zero] with ω hω
  rw [hω]
  exact ⟨hlo, hhi⟩

/-- At its exit time from `(lo, hi)` a Brownian motion is at `lo` or at `hi`, almost surely. -/
theorem ae_stoppedValue_eq_or_eq (hB : IsBrownianReal X P) (hX : ∀ t, Measurable (X t))
    (hlo : lo < 0) (hhi : 0 < hi) :
    ∀ᵐ ω ∂P, stoppedValue X (hittingAfter X (Ioo lo hi)ᶜ 0) ω = lo ∨
      stoppedValue X (hittingAfter X (Ioo lo hi)ᶜ 0) ω = hi := by
  filter_upwards [hB.cont, hB.ae_zero_mem_Ioo hlo hhi,
    hB.ae_hittingAfter_compl_Ioo_ne_top hX lo hhi] with ω hc h0 hfin
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hfin
  rw [stoppedValue, ← hs]
  exact eq_or_eq_of_hittingAfter_compl_Ioo_eq hc h0 hs.symm

/-- The process stopped at its exit time from `(lo, hi)` is in `[lo, hi]`, almost surely. -/
lemma ae_stoppedProcess_mem_Icc (hB : IsBrownianReal X P) (hlo : lo < 0) (hhi : 0 < hi)
    (t : ℝ≥0) : ∀ᵐ ω ∂P, stoppedProcess X (hittingAfter X (Ioo lo hi)ᶜ 0) t ω ∈ Icc lo hi := by
  filter_upwards [hB.cont, hB.ae_zero_mem_Ioo hlo hhi] with ω hc h0
  exact mem_Icc_of_le_hittingAfter_compl_Ioo hc h0
    ((coe_untopA_min t _).le.trans (min_le_right _ _))

/-- Optional stopping at the exit time: `X_τ` is integrable with mean zero. -/
lemma integral_stoppedValue_exit (hB : IsBrownianReal X P) (hX : ∀ t, Measurable (X t))
    (hcont : ∀ ω, Continuous fun t ↦ X t ω) (hlo : lo < 0) (hhi : 0 < hi) :
    Integrable (stoppedValue X (hittingAfter X (Ioo lo hi)ᶜ 0)) P ∧
      ∫ ω, stoppedValue X (hittingAfter X (Ioo lo hi)ᶜ 0) ω ∂P = 0 := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hF := hB.toIsPreBrownianReal.isFilteredPreBrownian hX
  have h := (IsPreBrownianReal.isMartingale X _ P).integral_stoppedValue_of_bounded
    (fun ω ↦ (hcont ω).isCadlag.isRightContinuous)
    (isStoppingTime_hittingAfter_of_isClosed (fun t ↦ (hF.stronglyAdapted t).measurable) hcont
      isOpen_Ioo.isClosed_compl)
    (hB.ae_hittingAfter_compl_Ioo_ne_top hX lo hhi) (C := max |lo| |hi|) fun t ↦ by
      filter_upwards [hB.ae_stoppedProcess_mem_Icc hlo hhi t] with ω hω
      exact abs_le_max_abs_abs hω.1 hω.2
  refine ⟨h.1, h.2.trans ?_⟩
  rw [integral_congr_ae hB.eval_zero_ae_eq_zero]
  simp

/-- The event of an exit at `lo` is null-measurable. -/
lemma nullMeasurableSet_stoppedValue_eq_lower (hB : IsBrownianReal X P) (hX : ∀ t, Measurable (X t))
    (hcont : ∀ ω, Continuous fun t ↦ X t ω) (hlo : lo < 0) (hhi : 0 < hi) :
    NullMeasurableSet {ω | stoppedValue X (hittingAfter X (Ioo lo hi)ᶜ 0) ω = lo} P :=
  (hB.integral_stoppedValue_exit hX hcont hlo hhi).1.aemeasurable.nullMeasurableSet_preimage
    (measurableSet_singleton lo)

/-- The mean of a function of the exit point, in terms of the probability of an exit at `lo`. -/
lemma integral_comp_stoppedValue_exit (hB : IsBrownianReal X P)
    (hX : ∀ t, Measurable (X t)) (hcont : ∀ ω, Continuous fun t ↦ X t ω) (hlo : lo < 0)
    (hhi : 0 < hi) (f : ℝ → ℝ) :
    ∫ ω, f (stoppedValue X (hittingAfter X (Ioo lo hi)ᶜ 0) ω) ∂P
      = f hi + (f lo - f hi)
        * P.real {ω | stoppedValue X (hittingAfter X (Ioo lo hi)ᶜ 0) ω = lo} := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  set Y := stoppedValue X (hittingAfter X (Ioo lo hi)ᶜ 0)
  have hA := hB.nullMeasurableSet_stoppedValue_eq_lower hX hcont hlo hhi
  have h : (fun ω ↦ f (Y ω)) =ᵐ[P]
      fun ω ↦ f hi + {ω | Y ω = lo}.indicator (fun _ ↦ f lo - f hi) ω := by
    filter_upwards [hB.ae_stoppedValue_eq_or_eq hX hlo hhi] with ω hω
    by_cases hω' : Y ω = lo
    · simp [hω']
    · rw [indicator_of_notMem (s := {ω | Y ω = lo}) hω', add_zero]
      exact congrArg f (hω.resolve_left hω')
  rw [integral_congr_ae h, integral_add (integrable_const _) ((integrable_const _).indicator₀ hA),
    integral_const, integral_indicator₀ hA, setIntegral_const, probReal_univ, one_smul,
    smul_eq_mul, mul_comm]

/-- **The probability that a Brownian motion leaves `(lo, hi)` at `lo`** is `hi / (hi − lo)`. -/
theorem measureReal_stoppedValue_eq_lower (hB : IsBrownianReal X P) (hX : ∀ t, Measurable (X t))
    (hcont : ∀ ω, Continuous fun t ↦ X t ω) (hlo : lo < 0) (hhi : 0 < hi) :
    P.real {ω | stoppedValue X (hittingAfter X (Ioo lo hi)ᶜ 0) ω = lo} = hi / (hi - lo) := by
  have h := hB.integral_comp_stoppedValue_exit hX hcont hlo hhi id
  simp only [id_eq, (hB.integral_stoppedValue_exit hX hcont hlo hhi).2] at h
  rw [eq_div_iff (by linarith)]
  linarith

/-- **The probability that a Brownian motion leaves `(lo, hi)` at `hi`** is `−lo / (hi − lo)`. -/
theorem measureReal_stoppedValue_eq_upper (hB : IsBrownianReal X P) (hX : ∀ t, Measurable (X t))
    (hcont : ∀ ω, Continuous fun t ↦ X t ω) (hlo : lo < 0) (hhi : 0 < hi) :
    P.real {ω | stoppedValue X (hittingAfter X (Ioo lo hi)ᶜ 0) ω = hi} = -lo / (hi - lo) := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hne : lo ≠ hi := (hlo.trans hhi).ne
  set Y := stoppedValue X (hittingAfter X (Ioo lo hi)ᶜ 0) with hY
  have hA := hB.nullMeasurableSet_stoppedValue_eq_lower hX hcont hlo hhi
  have h : {ω | Y ω = hi} =ᵐ[P] {ω | Y ω = lo}ᶜ := by
    rw [eventuallyEqSet_iff]
    filter_upwards [hB.ae_stoppedValue_eq_or_eq hX hlo hhi] with ω hω
    exact ⟨fun h1 h2 ↦ hne (h2.symm.trans h1), hω.resolve_left⟩
  rw [measureReal_congr h, probReal_compl_eq_one_sub₀ hA,
    hB.measureReal_stoppedValue_eq_lower hX hcont hlo hhi]
  field_simp [sub_ne_zero.2 hne.symm]
  ring

/-- **The gambler's ruin law of Brownian motion.** The probability that the path falls to `lo < 0`
at a time before it first reaches `hi > 0` is `hi / (hi − lo)`. -/
theorem measureReal_exists_le_before_hittingAfter_Ici (hB : IsBrownianReal X P)
    (hX : ∀ t, Measurable (X t)) (hcont : ∀ ω, Continuous fun t ↦ X t ω) (hlo : lo < 0)
    (hhi : 0 < hi) :
    P.real {ω | ∃ t : ℝ≥0, t < hittingAfter X (Ici hi) 0 ω ∧ X t ω ≤ lo} = hi / (hi - lo) := by
  rw [← hB.measureReal_stoppedValue_eq_lower hX hcont hlo hhi]
  refine measureReal_congr (eventuallyEqSet_iff.2 ?_)
  filter_upwards [hB.ae_zero_mem_Ioo hlo hhi, hB.ae_hittingAfter_compl_Ioo_ne_top hX lo hhi]
    with ω h0 hfin
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hfin
  rw [exists_lt_hittingAfter_Ici_le_iff (hcont ω) h0 hs.symm, stoppedValue, ← hs]
  rfl

/-- **The mean exit time of a Brownian motion from `(lo, hi)`** is `−lo · hi`, for `lo < 0 < hi`. -/
theorem integral_exitTime_Ioo (hB : IsBrownianReal X P) (hX : ∀ t, Measurable (X t))
    (hcont : ∀ ω, Continuous fun t ↦ X t ω) (hlo : lo < 0) (hhi : 0 < hi) :
    Integrable (fun ω ↦ ((hittingAfter X (Ioo lo hi)ᶜ 0 ω).untopA : ℝ)) P ∧
      ∫ ω, ((hittingAfter X (Ioo lo hi)ᶜ 0 ω).untopA : ℝ) ∂P = -lo * hi := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hF := hB.toIsPreBrownianReal.isFilteredPreBrownian hX
  set τ := hittingAfter X (Ioo lo hi)ᶜ 0
  have hτ : IsStoppingTime _ τ := isStoppingTime_hittingAfter_of_isClosed
    (fun t ↦ (hF.stronglyAdapted t).measurable) hcont isOpen_Ioo.isClosed_compl
  have hrc (ω : Ω) : IsRightContinuous (X · ω) := (hcont ω).isCadlag.isRightContinuous
  have hbd (n : ℕ) : ∀ᵐ ω ∂P, ‖stoppedProcess X τ n ω ^ 2‖ ≤ max |lo| |hi| ^ 2 := by
    filter_upwards [hB.ae_stoppedProcess_mem_Icc hlo hhi n] with ω hω
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (abs_le_max_abs_abs hω.1 hω.2) 2
  have hstop (n : ℕ) : Integrable (fun ω ↦ stoppedProcess X τ n ω ^ 2) P :=
    Integrable.of_bound ((((IsPreBrownianReal.isMartingale X _ P).stoppedProcess hrc
      hτ).integrable n).aestronglyMeasurable.pow 2) (max |lo| |hi| ^ 2) (hbd n)
  have hM := hF.squareSubTime_isMartingale
  have hMc (ω : Ω) : IsRightContinuous fun t ↦ X t ω ^ 2 - (t : ℝ) :=
    (((hcont ω).pow 2).sub NNReal.continuous_coe).isCadlag.isRightContinuous
  have hci (n : ℕ) : Integrable (fun ω ↦ (exitCap n X (Ioo lo hi) ω : ℝ)) P := by
    refine ((hstop n).sub ((hM.stoppedProcess hMc hτ).integrable n)).congr (.of_forall fun ω ↦ ?_)
    simp [exitCap, stoppedProcess, τ]
  have hmean (n : ℕ) : ∫ ω, (exitCap n X (Ioo lo hi) ω : ℝ) ∂P
      = ∫ ω, stoppedProcess X τ n ω ^ 2 ∂P := by
    have h := hM.integral_stoppedProcess hMc hτ n
    have h0 : ∫ ω, (X 0 ω ^ 2 - ((0 : ℝ≥0) : ℝ)) ∂P = 0 := by
      rw [integral_congr_ae (g := 0) (hB.eval_zero_ae_eq_zero.mono fun ω hω ↦ by simp [hω])]
      simp
    rw [h0] at h
    have h1 := integral_sub (hstop n) (hci n)
    linarith [h1.symm.trans h]
  have hfin := hB.ae_hittingAfter_compl_Ioo_ne_top hX lo hhi
  have hev : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, min ((n : ℝ≥0) : WithTop ℝ≥0) (τ ω) = τ ω := by
    filter_upwards [hfin] with ω hω
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hω
    filter_upwards [eventually_ge_atTop ⌈s⌉₊] with n hn
    rw [show τ ω = s from hs.symm]
    exact min_eq_right (WithTop.coe_le_coe.2 (Nat.ceil_le.1 hn))
  have hsq : ∫ ω, stoppedValue X τ ω ^ 2 ∂P = -lo * hi := by
    rw [hB.integral_comp_stoppedValue_exit hX hcont hlo hhi (· ^ 2),
      hB.measureReal_stoppedValue_eq_lower hX hcont hlo hhi]
    have : hi - lo ≠ 0 := by linarith
    field_simp
    ring
  have hlim : Tendsto (fun n : ℕ ↦ ∫ ω, (exitCap n X (Ioo lo hi) ω : ℝ) ∂P) atTop
      (𝓝 (-lo * hi)) := by
    simp only [hmean, ← hsq]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ max |lo| |hi| ^ 2)
      (fun n ↦ (hstop n).aestronglyMeasurable) (integrable_const _) hbd ?_
    filter_upwards [hev] with ω hω
    refine tendsto_const_nhds.congr' (hω.mono fun n hn ↦ ?_)
    simp only [stoppedProcess, stoppedValue, hn]
  have hmono : ∀ᵐ ω ∂P, Monotone fun n : ℕ ↦ ENNReal.ofReal (exitCap n X (Ioo lo hi) ω) :=
    .of_forall fun ω m n h ↦ ENNReal.ofReal_le_ofReal (NNReal.coe_le_coe.2 (WithTop.coe_le_coe.1 (by
      rw [coe_exitCap, coe_exitCap]
      exact min_le_min_right _ (WithTop.coe_le_coe.2 (Nat.cast_le.2 h)))))
  have hclim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (exitCap n X (Ioo lo hi) ω : ℝ)) atTop
      (𝓝 ((τ ω).untopA : ℝ)) := by
    filter_upwards [hev] with ω hω
    exact tendsto_const_nhds.congr' (hω.mono fun n hn ↦
      congrArg (fun x : WithTop ℝ≥0 ↦ (x.untopA : ℝ)) hn.symm)
  have hl := lintegral_tendsto_of_tendsto_of_monotone
    (fun n ↦ (hci n).aemeasurable.ennreal_ofReal) hmono
    (hclim.mono fun ω h ↦ ENNReal.tendsto_ofReal h)
  have hl' : ∫⁻ ω, ENNReal.ofReal ((τ ω).untopA : ℝ) ∂P = ENNReal.ofReal (-lo * hi) :=
    tendsto_nhds_unique hl ((ENNReal.tendsto_ofReal hlim).congr fun n ↦
      ofReal_integral_eq_lintegral_ofReal (hci n) (.of_forall fun ω ↦ NNReal.coe_nonneg _))
  have hmeas : AEStronglyMeasurable (fun ω ↦ ((τ ω).untopA : ℝ)) P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hci n).aestronglyMeasurable) hclim
  have h0 : 0 ≤ᵐ[P] fun ω ↦ ((τ ω).untopA : ℝ) := .of_forall fun ω ↦ NNReal.coe_nonneg _
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hmeas h0).1 (hl' ▸ ENNReal.ofReal_ne_top), ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae h0 hmeas, hl', ENNReal.toReal_ofReal (by nlinarith)]

end ProbabilityTheory.IsBrownianReal
