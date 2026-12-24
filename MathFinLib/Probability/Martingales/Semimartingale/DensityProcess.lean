/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Martingales.ChangeOfMeasure
public import MathFinLib.Probability.Martingales.MartingaleSetIntegral
public import MathFinLib.Probability.Martingales.SupermartingaleMaximal
public import MathFinLib.Probability.Martingales.LocalBracket
public import MathFinLib.Probability.Martingales.Semimartingale.Compensator

/-!
# The density process of a change of measure

Let `P` and `Q` be finite measures on a space with a filtration `𝓕`. The **density process** of `Q`
with respect to `P` is the adapted càdlàg process `Z` for which `Z t` is a density of `Q` on the
information `𝓕 t` (`IsDensityProcess`). In finance `Q` is a pricing measure and `Z` its state-price
density in units of the numéraire.

* **Existence.** For `Q ≪ P` and a complete and right-continuous filtration the density process
  exists (`exists_isDensityProcess`). It is unique up to indistinguishability
  (`IsDensityProcess.ae_eq`) and a martingale for `P` (`IsDensityProcess.martingale`). If `Z` is a
  nonnegative càdlàg martingale, the measure with the density `Z T` has the density process
  `Z (min t T)` (`isDensityProcess_min`).
* **Martingales.** `Y` is a martingale for `Q` if and only if `Y Z` is one for `P`
  (`IsDensityProcess.martingale_iff`), also up to a stopping time
  (`IsDensityProcess.martingale_stoppedProcess_iff`). For `Q ≪ P`, a local martingale `X Z` for `P`
  gives a local martingale `X` for `Q` (`IsDensityProcess.isLocalMartingale_of_mul`), and for
  equivalent measures the converse holds (`IsDensityProcess.isLocalMartingale_iff`). The converse
  can fail for `Q ≪ P` alone (not proved here).
* **Zeros.** For `Q` the density process stays away from zero on almost every path
  (`IsDensityProcess.ae_exists_pos_forall_le`). For `P` it can reach zero and then stays there
  (`IsDensityProcess.ae_forall_eq_zero`).

The filtration need not be complete or right-continuous except for the existence and where a theorem
says so.

## Main definitions

* `IsDensityProcess`: `Z` is the density process of `Q` with respect to `P`.

## Main results

* `exists_isDensityProcess`, `IsDensityProcess.ae_eq`, `isDensityProcess_min`: existence,
  uniqueness, and the density given at a horizon.
* `IsDensityProcess.martingale_iff`, `IsDensityProcess.isLocalMartingale_iff`: martingales and local
  martingales under the two measures.
* `IsDensityProcess.trim_min_eq`, `IsDensityProcess.martingale_stoppedProcess_iff`: the density at
  a stopping time, and martingales up to it.
* `IsDensityProcess.supermartingale_inv`: `1 / Z` is a supermartingale for `Q`.
* `IsDensityProcess.ae_forall_pos`, `IsDensityProcess.ae_forall_eq_zero`: the zeros of `Z`.
* `IsDensityProcess.exists_isLocalizingSequence_inv_le`: stopping times up to which `Z` stays away
  from zero.

## References

* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapter III
* [Jacod and Shiryaev, *Limit Theorems for Stochastic Processes*][JacodShiryaev2003], section III.3

## Tags

density process, change of measure, Radon-Nikodym derivative, local martingale, martingale,
state-price density, MSC 60G44, MSC 60G48, MSC 60G07
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P Q : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {X Y Z Z' : ℝ≥0 → Ω → ℝ} {σ : Ω → WithTop ℝ≥0} {t : ℝ≥0}

/-! ### A density on a smaller σ-algebra -/

section Trim

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P Q : Measure Ω} {ζ f : Ω → ℝ}

/-- Let `ζ ≥ 0` be a density of `Q` with respect to `P` on the σ-algebra `m`. Then an `m`-measurable
function `f` is integrable for `Q` if and only if `f ζ` is integrable for `P`. -/
theorem integrable_iff_of_trim_eq_withDensity (hm : m ≤ mΩ) (hζ : Measurable ζ)
    (h0 : ∀ᵐ ω ∂P, 0 ≤ ζ ω)
    (h : Q.trim hm = (P.withDensity fun ω ↦ ENNReal.ofReal (ζ ω)).trim hm)
    (hf : StronglyMeasurable[m] f) : Integrable f Q ↔ Integrable (fun ω ↦ f ω * ζ ω) P := by
  have h1 (μ : Measure Ω) : Integrable f μ ↔ Integrable f (μ.trim hm) :=
    ⟨fun h ↦ h.trim hm hf, integrable_of_integrable_trim hm⟩
  rw [h1 Q, h, ← h1, integrable_withDensity_iff hζ.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integrable_congr (h0.mono fun ω hω ↦ by simp only [ENNReal.toReal_ofReal hω])

/-- Let `ζ ≥ 0` be a density of `Q` with respect to `P` on the σ-algebra `m`. Then the integral of
an `m`-measurable function `f` over an event of `m` is, for `Q`, the integral of `f ζ` for `P`. -/
theorem setIntegral_eq_of_trim_eq_withDensity (hm : m ≤ mΩ) (hζ : Measurable ζ)
    (h0 : ∀ᵐ ω ∂P, 0 ≤ ζ ω)
    (h : Q.trim hm = (P.withDensity fun ω ↦ ENNReal.ofReal (ζ ω)).trim hm)
    (hf : StronglyMeasurable[m] f) {A : Set Ω} (hA : MeasurableSet[m] A) :
    ∫ ω in A, f ω ∂Q = ∫ ω in A, f ω * ζ ω ∂P := by
  rw [← integral_indicator (hm A hA), integral_trim hm (hf.indicator hA), h,
    ← integral_trim hm (hf.indicator hA), integral_indicator (hm A hA),
    setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hζ.ennreal_ofReal.aemeasurable.restrict
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top) f (hm A hA)]
  refine setIntegral_congr_ae (hm A hA) (h0.mono fun ω hω _ ↦ ?_)
  rw [ENNReal.toReal_ofReal hω, smul_eq_mul, mul_comm]

end Trim

/-! ### Density processes -/

/-- `Z` is the **density process** of `Q` with respect to `P`: it is adapted, càdlàg and almost
surely nonnegative, and `Z t` is a density of `Q` with respect to `P` on the information `𝓕 t`.

`Q` need not be absolutely continuous on the whole σ-algebra (Jacod and Shiryaev call this locally
absolutely continuous). If the filtration contains the null events of `P`, it is
(`IsDensityProcess.absolutelyContinuous`). So with a complete filtration a change of measure on an
infinite horizon which is singular at infinity, such as a Brownian motion with a constant drift, has
no density process. Protter defines `Z` for `Q ≪ P` as the càdlàg version of `E[dQ/dP | 𝓕 t]`; this
is `exists_isDensityProcess`. -/
structure IsDensityProcess (𝓕 : Filtration ℝ≥0 mΩ) (P Q : Measure Ω) (Z : ℝ≥0 → Ω → ℝ) :
    Prop where
  adapted : StronglyAdapted 𝓕 Z
  cadlag : ∀ ω, IsCadlag (Z · ω)
  nonneg : ∀ t, ∀ᵐ ω ∂P, 0 ≤ Z t ω
  trim_eq : ∀ t, Q.trim (𝓕.le t)
    = (P.withDensity fun ω ↦ ENNReal.ofReal (Z t ω)).trim (𝓕.le t)

namespace IsDensityProcess

variable (hZ : IsDensityProcess 𝓕 P Q Z)

include hZ

/-- A density process is measurable at each time. -/
theorem measurable (t : ℝ≥0) : Measurable (Z t) := ((hZ.adapted t).mono (𝓕.le t)).measurable

/-- The mass which `Q` gives to an event of `𝓕 t`. -/
theorem measure_eq {A : Set Ω} (hA : MeasurableSet[𝓕 t] A) :
    Q A = ∫⁻ ω in A, ENNReal.ofReal (Z t ω) ∂P := by
  rw [← trim_measurableSet_eq (𝓕.le t) hA, hZ.trim_eq, trim_measurableSet_eq _ hA,
    withDensity_apply _ (𝓕.le t A hA)]

/-- Integrability for `Q` of a random variable known at the time `t`. -/
theorem integrable_iff {f : Ω → ℝ} (hf : StronglyMeasurable[𝓕 t] f) :
    Integrable f Q ↔ Integrable (fun ω ↦ f ω * Z t ω) P :=
  integrable_iff_of_trim_eq_withDensity (𝓕.le t) (hZ.measurable t) (hZ.nonneg t) (hZ.trim_eq t) hf

/-- Integrals for `Q` of a random variable known at the time `t`. -/
theorem setIntegral_eq {f : Ω → ℝ} (hf : StronglyMeasurable[𝓕 t] f) {A : Set Ω}
    (hA : MeasurableSet[𝓕 t] A) : ∫ ω in A, f ω ∂Q = ∫ ω in A, f ω * Z t ω ∂P :=
  setIntegral_eq_of_trim_eq_withDensity (𝓕.le t) (hZ.measurable t) (hZ.nonneg t) (hZ.trim_eq t)
    hf hA

/-- If the filtration contains the null events of `P`, then `Q` is absolutely continuous with
respect to `P` on the whole σ-algebra. -/
theorem absolutelyContinuous [𝓕.IsComplete P] : Q ≪ P := fun A hA ↦ by
  rw [hZ.measure_eq (Filtration.IsComplete.measurableSet_of_null hA 0),
    Measure.restrict_eq_zero.2 hA, lintegral_zero_measure]

variable [IsFiniteMeasure P] [IsFiniteMeasure Q]

/-- **An adapted process `Y` is a martingale for `Q` if and only if `Y Z` is one for `P`.** -/
theorem martingale_iff (hY : StronglyAdapted 𝓕 Y) :
    Martingale Y 𝓕 Q ↔ Martingale (Y * Z) 𝓕 P := by
  rw [martingale_iff_setIntegral_eq, martingale_iff_setIntegral_eq]
  refine and_congr ⟨fun _ ↦ hY.mul hZ.adapted, fun _ ↦ hY⟩
    (and_congr (forall_congr' fun t ↦ hZ.integrable_iff (hY t)) ?_)
  refine forall₂_congr fun s t ↦ forall_congr' fun hst ↦ forall₂_congr fun A hA ↦ ?_
  rw [hZ.setIntegral_eq (hY s) hA, hZ.setIntegral_eq (hY t) (𝓕.mono hst A hA)]
  rfl

/-- A density process is a martingale for `P`. -/
theorem martingale : Martingale Z 𝓕 P := by
  have h := (hZ.martingale_iff (Y := fun _ _ ↦ 1) fun _ ↦ stronglyMeasurable_const).1
    (martingale_const 𝓕 Q 1)
  exact (funext₂ fun t ω ↦ one_mul (Z t ω) : (fun _ _ ↦ (1 : ℝ)) * Z = Z) ▸ h

/-- A density process is a local martingale for `P`. -/
theorem isLocalMartingale : IsLocalMartingale Z 𝓕 P :=
  Martingale.IsLocalMartingale hZ.martingale hZ.cadlag

omit [IsFiniteMeasure P] [IsFiniteMeasure Q] in
/-- Almost surely, a density process is nonnegative at all times. -/
theorem ae_nonneg : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω := by
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  filter_upwards [(ae_ball_iff hDc).2 fun t _ ↦ hZ.nonneg t] with ω h
  exact nonneg_of_isRightContinuous_of_dense (hZ.cadlag ω).isRightContinuous hD h

/-- **Two density processes of the same measure are indistinguishable.** -/
theorem ae_eq (hZ' : IsDensityProcess 𝓕 P Q Z') : ∀ᵐ ω ∂P, ∀ t, Z t ω = Z' t ω := by
  have h1 (t : ℝ≥0) : Z t =ᵐ[P] Z' t := by
    refine ae_eq_of_ae_eq_trim (hm := 𝓕.le t) (Integrable.ae_eq_of_forall_setIntegral_eq _ _
      ((hZ.martingale.integrable t).trim (𝓕.le t) (hZ.adapted t))
      ((hZ'.martingale.integrable t).trim (𝓕.le t) (hZ'.adapted t)) fun A hA _ ↦ ?_)
    rw [← setIntegral_trim (𝓕.le t) (hZ.adapted t) hA,
      ← setIntegral_trim (𝓕.le t) (hZ'.adapted t) hA]
    have h2 := hZ.setIntegral_eq (t := t) (f := fun _ ↦ 1) stronglyMeasurable_const hA
    have h3 := hZ'.setIntegral_eq (t := t) (f := fun _ ↦ 1) stronglyMeasurable_const hA
    simpa only [one_mul] using h2.symm.trans h3
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  filter_upwards [(ae_ball_iff hDc).2 fun t _ ↦ h1 t] with ω h t
  have h4 := ((hZ.cadlag ω).sub (hZ'.cadlag ω)).isRightContinuous
  have h5 := ((hZ'.cadlag ω).sub (hZ.cadlag ω)).isRightContinuous
  exact le_antisymm (sub_nonneg.1 (nonneg_of_isRightContinuous_of_dense h5 hD
      (fun s hs ↦ sub_nonneg.2 (h s hs).le) t))
    (sub_nonneg.1 (nonneg_of_isRightContinuous_of_dense h4 hD
      (fun s hs ↦ sub_nonneg.2 (h s hs).ge) t))

/-- **The density at a stopping time.** For a stopping time `σ`, the value `Z_{σ ∧ t}` is a density
of `Q` with respect to `P` on the information at the time `σ ∧ t`. -/
theorem trim_min_eq (hσ : IsStoppingTime 𝓕 σ) (t : ℝ≥0) :
    Q.trim (hσ.min_const t).measurableSpace_le
      = (P.withDensity fun ω ↦ ENNReal.ofReal (stoppedProcess Z σ t ω)).trim
        (hσ.min_const t).measurableSpace_le := by
  have h1 : stoppedProcess Z σ t =ᵐ[P] P[Z t | (hσ.min_const t).measurableSpace] := by
    have := hZ.martingale.stoppedValue_ae_eq_condExp_of_le_const'
      (fun ω ↦ (hZ.cadlag ω).isRightContinuous) (hσ.min_const t) fun ω ↦ min_le_right _ _
    refine (funext fun ω ↦ ?_ : stoppedValue Z _ = stoppedProcess Z σ t) ▸ this
    simp only [stoppedProcess, stoppedValue, min_comm]
  have h2 : ∀ᵐ ω ∂P, 0 ≤ stoppedProcess Z σ t ω := hZ.ae_nonneg.mono fun ω h ↦ h _
  have h3 : Integrable (stoppedProcess Z σ t) P := integrable_condExp.congr h1.symm
  refine @Measure.ext _ (hσ.min_const t).measurableSpace _ _ fun A hA ↦ ?_
  have hA' := ((hσ.measurableSet_min_const_iff A).1 hA).2
  have hA'' := 𝓕.le t A hA'
  rw [trim_measurableSet_eq _ hA, trim_measurableSet_eq _ hA, hZ.measure_eq hA',
    withDensity_apply _ hA'', ← ofReal_integral_eq_lintegral_ofReal
      (hZ.martingale.integrable t).integrableOn (ae_restrict_of_ae (hZ.nonneg t)),
    ← ofReal_integral_eq_lintegral_ofReal h3.integrableOn (ae_restrict_of_ae h2),
    setIntegral_congr_ae hA'' (h1.mono fun _ h _ ↦ h),
    setIntegral_condExp (hσ.min_const t).measurableSpace_le (hZ.martingale.integrable t) hA]

/-- Let `X` be adapted with right-continuous paths and `σ` a stopping time. The stopped process
`X^σ` is a martingale for `Q` if and only if the stopped product `(X Z)^σ` is one for `P`. -/
theorem martingale_stoppedProcess_iff (hX : StronglyAdapted 𝓕 X)
    (hXc : ∀ ω, IsRightContinuous (X · ω)) (hσ : IsStoppingTime 𝓕 σ) :
    Martingale (stoppedProcess X σ) 𝓕 Q ↔ Martingale (stoppedProcess (X * Z) σ) 𝓕 P := by
  have hm (t : ℝ≥0) := (hσ.min_const t).measurableSpace_le
  have hZc ω := (hZ.cadlag ω).isRightContinuous
  have hXs := stronglyAdapted_stoppedProcess hX hXc hσ
  have hZs := stronglyAdapted_stoppedProcess hZ.adapted hZc hσ
  have hXm (t : ℝ≥0) :
      StronglyMeasurable[(hσ.min_const t).measurableSpace] (stoppedProcess X σ t) := by
    have := stronglyMeasurable_stoppedValue (hX.isStronglyProgressive_of_rightContinuous hXc) hXc
      (hσ.min_const t)
    refine (funext fun ω ↦ ?_ : stoppedValue X _ = stoppedProcess X σ t) ▸ this
    simp only [stoppedProcess, stoppedValue, min_comm]
  have h0 (t : ℝ≥0) : ∀ᵐ ω ∂P, 0 ≤ stoppedProcess Z σ t ω := hZ.ae_nonneg.mono fun ω h ↦ h _
  have hZm (t : ℝ≥0) : Measurable (stoppedProcess Z σ t) := ((hZs t).mono (𝓕.le t)).measurable
  have e (t : ℝ≥0) : (fun ω ↦ stoppedProcess X σ t ω * stoppedProcess Z σ t ω)
      = stoppedProcess (X * Z) σ t := rfl
  have hi (t : ℝ≥0) :
      Integrable (stoppedProcess X σ t) Q ↔ Integrable (stoppedProcess (X * Z) σ t) P :=
    integrable_iff_of_trim_eq_withDensity (hm t) (hZm t) (h0 t) (hZ.trim_min_eq hσ t) (hXm t)
  rw [martingale_iff_setIntegral_eq, martingale_iff_setIntegral_eq]
  refine and_congr ⟨fun _ ↦ hXs.mul hZs, fun _ ↦ hXs⟩ ((and_congr_right fun h1 ↦ ?_).trans
    (and_congr_left' (forall_congr' hi)))
  refine forall₂_congr fun s t ↦ forall_congr' fun hst ↦ forall₂_congr fun A hA ↦ ?_
  have hA' := 𝓕.le s A hA
  have hB : MeasurableSet[𝓕 s] {ω | (s : WithTop ℝ≥0) < σ ω} := hσ.measurableSet_gt s
  have key (R : Measure Ω) {Y : ℝ≥0 → Ω → ℝ} (hY : ∀ t, Integrable (stoppedProcess Y σ t) R) :
      ∫ ω in A, stoppedProcess Y σ s ω ∂R = ∫ ω in A, stoppedProcess Y σ t ω ∂R ↔
        ∫ ω in A ∩ {ω | (s : WithTop ℝ≥0) < σ ω}, stoppedProcess Y σ s ω ∂R
          = ∫ ω in A ∩ {ω | (s : WithTop ℝ≥0) < σ ω}, stoppedProcess Y σ t ω ∂R := by
    have h2 : ∫ ω in A \ {ω | (s : WithTop ℝ≥0) < σ ω}, stoppedProcess Y σ s ω ∂R
        = ∫ ω in A \ {ω | (s : WithTop ℝ≥0) < σ ω}, stoppedProcess Y σ t ω ∂R := by
      refine setIntegral_congr_fun (hA'.diff (𝓕.le s _ hB)) fun ω hω ↦ ?_
      have h3 : σ ω ≤ s := not_lt.1 hω.2
      simp only [stoppedProcess, min_eq_right h3,
        min_eq_right (h3.trans (WithTop.coe_le_coe.2 hst))]
    rw [← integral_inter_add_sdiff (𝓕.le s _ hB) (hY s).integrableOn,
      ← integral_inter_add_sdiff (𝓕.le s _ hB) (hY t).integrableOn, h2, add_left_inj]
  rw [key Q h1, key P fun t ↦ (hi t).1 (h1 t),
    setIntegral_eq_of_trim_eq_withDensity (hm s) (hZm s) (h0 s) (hZ.trim_min_eq hσ s) (hXm s)
      (measurableSet_inter_lt_min hσ le_rfl hA),
    setIntegral_eq_of_trim_eq_withDensity (hm t) (hZm t) (h0 t) (hZ.trim_min_eq hσ t) (hXm t)
      (measurableSet_inter_lt_min hσ hst hA)]
  rfl

/-- **Local martingales under a change of measure.** Let `Q ≪ P`, and let `X` be adapted and càdlàg.
If `X Z` is a local martingale for `P`, then `X` is one for `Q`. -/
theorem isLocalMartingale_of_mul (hQP : Q ≪ P) (hX : StronglyAdapted 𝓕 X)
    (hXc : ∀ ω, IsCadlag (X · ω)) (h : IsLocalMartingale (X * Z) 𝓕 P) :
    IsLocalMartingale X 𝓕 Q := by
  obtain ⟨τ, hτ, h1⟩ := h
  refine ⟨τ, ⟨⟨hτ.isStoppingTime, hQP.ae_le hτ.tendsto_top⟩, hQP.ae_le hτ.mono⟩, fun n ↦
    ⟨?_, isStable_isCadlag X hXc _ (hτ.isStoppingTime n)⟩⟩
  have h0 := (hτ.isStoppingTime n).measurableSet_gt 0
  refine (hZ.martingale_stoppedProcess_iff (fun t ↦ ((hX t).indicator (𝓕.mono zero_le _ h0)))
    (rightContinuous_indicator (fun ω ↦ (hXc ω).isRightContinuous) _)
    (hτ.isStoppingTime n)).2 ?_
  convert (h1 n).1 using 2
  ext t ω
  exact (indicator_mul_left _ (X t) (Z t)).symm

/-- **Local martingales under an equivalent measure.** Let `P` and `Q` have the same null sets, and
let `X` be adapted and càdlàg. Then `X` is a local martingale for `Q` if and only if `X Z` is one
for `P`. -/
theorem isLocalMartingale_iff (hQP : Q ≪ P) (hPQ : P ≪ Q) (hX : StronglyAdapted 𝓕 X)
    (hXc : ∀ ω, IsCadlag (X · ω)) :
    IsLocalMartingale X 𝓕 Q ↔ IsLocalMartingale (X * Z) 𝓕 P := by
  refine ⟨fun ⟨τ, hτ, h1⟩ ↦ ?_, hZ.isLocalMartingale_of_mul hQP hX hXc⟩
  refine ⟨τ, ⟨⟨hτ.isStoppingTime, hPQ.ae_le hτ.tendsto_top⟩, hPQ.ae_le hτ.mono⟩, fun n ↦
    ⟨?_, isStable_isCadlag _ (fun ω ↦ (hXc ω).mul (hZ.cadlag ω)) _ (hτ.isStoppingTime n)⟩⟩
  have h0 := (hτ.isStoppingTime n).measurableSet_gt 0
  have h2 := (hZ.martingale_stoppedProcess_iff (fun t ↦ ((hX t).indicator (𝓕.mono zero_le _ h0)))
    (rightContinuous_indicator (fun ω ↦ (hXc ω).isRightContinuous) _)
    (hτ.isStoppingTime n)).1 (h1 n).1
  convert h2 using 2
  ext t ω
  exact indicator_mul_left _ (X t) (Z t)

/-- Let `Q ≪ P`, let `X` be adapted and càdlàg and `σ` a stopping time. If the stopped product
`(X Z)^σ` is a local martingale for `P`, then `X^σ` is one for `Q`. -/
theorem isLocalMartingale_stoppedProcess_of_mul (hQP : Q ≪ P) (hX : StronglyAdapted 𝓕 X)
    (hXc : ∀ ω, IsCadlag (X · ω)) (hσ : IsStoppingTime 𝓕 σ)
    (h : IsLocalMartingale (stoppedProcess (X * Z) σ) 𝓕 P) :
    IsLocalMartingale (stoppedProcess X σ) 𝓕 Q := by
  obtain ⟨τ, hτ, h1⟩ := h
  refine ⟨τ, ⟨⟨hτ.isStoppingTime, hQP.ae_le hτ.tendsto_top⟩, hQP.ae_le hτ.mono⟩, fun n ↦
    ⟨?_, isStable_isCadlag _ (fun ω ↦ (hXc ω).stoppedProcess σ) _ (hτ.isStoppingTime n)⟩⟩
  have h0 := (hτ.isStoppingTime n).measurableSet_gt 0
  have e (Y : ℝ≥0 → Ω → ℝ) :
      stoppedProcess (fun i ↦ {ω | ⊥ < τ n ω}.indicator (stoppedProcess Y σ i)) (τ n)
        = stoppedProcess (fun i ↦ {ω | ⊥ < τ n ω}.indicator (Y i)) fun ω ↦ min (τ n ω) (σ ω) := by
    ext t ω
    by_cases h : ω ∈ {ω | ⊥ < τ n ω}
    · simp only [stoppedProcess, indicator_of_mem h, coe_untopA_min, min_assoc]
    · simp only [stoppedProcess, indicator_of_notMem h]
  rw [e]
  refine (hZ.martingale_stoppedProcess_iff (fun t ↦ ((hX t).indicator (𝓕.mono zero_le _ h0)))
    (rightContinuous_indicator (fun ω ↦ (hXc ω).isRightContinuous) _)
    ((hτ.isStoppingTime n).min hσ)).2 ?_
  have h2 := (h1 n).1
  rw [e] at h2
  convert h2 using 2
  ext t ω
  exact (indicator_mul_left _ (X t) (Z t)).symm

/-- Zero is absorbing at two given times; see `ae_forall_eq_zero` for all times at once. -/
private lemma ae_eq_zero_of_eq_zero {s t : ℝ≥0} (hst : s ≤ t) : ∀ᵐ ω ∂P, Z s ω = 0 → Z t ω = 0 := by
  have hA : MeasurableSet[𝓕 s] {ω | Z s ω = 0} :=
    (hZ.adapted s).measurable (measurableSet_singleton 0)
  have h1 : ∫ ω in {ω | Z s ω = 0}, Z t ω ∂P = 0 :=
    (hZ.martingale.setIntegral_eq hst hA).symm.trans
      ((setIntegral_congr_fun (𝓕.le s _ hA) fun _ h ↦ h).trans (integral_zero _ _))
  have h2 := (setIntegral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae (hZ.nonneg t))
    (hZ.martingale.integrable t).integrableOn).1 h1
  exact (ae_restrict_iff' (𝓕.le s _ hA)).1 h2

/-- The reciprocal of the density process is a supermartingale for `Q`. -/
theorem supermartingale_inv : Supermartingale (fun t ω ↦ (Z t ω)⁻¹) 𝓕 Q := by
  have ha : StronglyAdapted 𝓕 fun t ω ↦ (Z t ω)⁻¹ := fun t ↦
    (hZ.adapted t).measurable.inv.stronglyMeasurable
  have hle (t : ℝ≥0) (ω : Ω) : (Z t ω)⁻¹ * Z t ω ≤ 1 := by
    rcases eq_or_ne (Z t ω) 0 with h | h
    · simp [h]
    · exact (inv_mul_cancel₀ h).le
  have hi (t : ℝ≥0) : Integrable (fun ω ↦ (Z t ω)⁻¹ * Z t ω) P := by
    refine (integrable_const (1 : ℝ)).mono'
      ((hZ.measurable t).inv.mul (hZ.measurable t)).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rcases eq_or_ne (Z t ω) 0 with h | h
    · simp [h]
    · simp [h]
  have h1 : Submartingale (-fun t ω ↦ (Z t ω)⁻¹) 𝓕 Q := by
    refine submartingale_of_setIntegral_le ha.neg
      (fun t ↦ ((hZ.integrable_iff (ha t)).2 (hi t)).neg) fun s t hst A hA ↦ ?_
    simp only [Pi.neg_apply, integral_neg, neg_le_neg_iff]
    rw [hZ.setIntegral_eq (ha s) hA, hZ.setIntegral_eq (ha t) (𝓕.mono hst A hA)]
    refine setIntegral_mono_ae (hi t).integrableOn (hi s).integrableOn ?_
    filter_upwards [hZ.ae_eq_zero_of_eq_zero hst] with ω hω
    rcases eq_or_ne (Z s ω) 0 with h | h
    · simp [h, hω h]
    · exact (hle t ω).trans (inv_mul_cancel₀ h).ge
  simpa using h1.neg

/-- **The density process stays away from zero**, almost surely for `Q`: on almost every path there
is a constant `c > 0` with `c ≤ Z t` at all times. -/
theorem ae_exists_pos_forall_le : ∀ᵐ ω ∂Q, ∃ c > 0, ∀ t, c ≤ Z t ω := by
  have h0 (t : ℝ≥0) : ∀ᵐ ω ∂Q, 0 < Z t ω := by
    have hA : MeasurableSet[𝓕 t] {ω | Z t ω ≤ 0} := (hZ.adapted t).measurable measurableSet_Iic
    refine ae_iff.2 ?_
    simp only [not_lt]
    rw [hZ.measure_eq hA, setLIntegral_congr_fun (𝓕.le t _ hA)
      fun ω (h : Z t ω ≤ 0) ↦ ENNReal.ofReal_of_nonpos h, lintegral_zero]
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have h1 : ∀ᵐ ω ∂Q, ¬∀ n : ℕ, ∃ t ∈ D, (n : ℝ≥0∞) ≤ ENNReal.ofReal (Z t ω)⁻¹ := by
    refine ae_iff.2 ?_
    simp only [not_not]
    by_contra h2
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt h2
      (ENNReal.ofReal_ne_top (r := ∫ ω, (Z ⊥ ω)⁻¹ ∂Q))
    refine absurd (hZ.supermartingale_inv.mul_measure_exists_mem_le_of_countable
      (fun t ↦ (h0 t).mono fun ω h ↦ inv_nonneg.2 h.le) n hDc) (not_le.2 (hn.trans_le ?_))
    exact mul_le_mul' le_rfl (measure_mono (ofPred_subset_ofPred.2 fun ω h ↦ h n))
  filter_upwards [h1, (ae_ball_iff hDc).2 fun t _ ↦ h0 t] with ω h2 h3
  obtain ⟨n, hn⟩ := not_forall.1 h2
  have h4 (t) (ht : t ∈ D) : ENNReal.ofReal (Z t ω)⁻¹ < n := not_le.1 fun h ↦ hn ⟨t, ht, h⟩
  obtain ⟨d, hd⟩ := hD.nonempty
  have hn0 : (0 : ℝ) < n := by
    have := pos_of_gt (h4 d hd)
    exact_mod_cast this
  refine ⟨(n : ℝ)⁻¹, inv_pos.2 hn0, fun t ↦ ?_⟩
  have hc : IsRightContinuous fun t ↦ Z t ω - (n : ℝ)⁻¹ :=
    ((hZ.cadlag ω).sub IsCadlag.const).isRightContinuous
  refine sub_nonneg.1 (nonneg_of_isRightContinuous_of_dense hc hD (fun s hs ↦ sub_nonneg.2 ?_) t)
  refine inv_le_of_inv_le₀ (h3 s hs) ?_
  have := h4 s hs
  rw [← ENNReal.ofReal_natCast] at this
  exact ((ENNReal.ofReal_lt_ofReal_iff hn0).1 this).le

/-- **The density process and its left limits are positive**, almost surely for `Q`, at all
times. -/
theorem ae_forall_pos : ∀ᵐ ω ∂Q, ∀ t, 0 < Z t ω ∧ 0 < leftProcess Z (t, ω) := by
  filter_upwards [hZ.ae_exists_pos_forall_le] with ω ⟨c, hc, h⟩ t
  refine ⟨hc.trans_le (h t), hc.trans_le ?_⟩
  rcases eq_or_ne t 0 with rfl | ht
  · exact (h 0).trans_eq (leftProcess_zero Z ω).symm
  · have := neBot_nhdsLT_of_pos (pos_iff_ne_zero.2 ht)
    exact ge_of_tendsto (tendsto_leftProcess ((hZ.cadlag ω).tendsto_nhdsLT t)) (.of_forall h)

/-- If `P` and `Q` are equivalent, neither the density process nor its left limits are ever zero,
almost surely for `P`. -/
theorem ae_forall_ne_zero (hPQ : P ≪ Q) :
    ∀ᵐ ω ∂P, ∀ t, Z t ω ≠ 0 ∧ leftProcess Z (t, ω) ≠ 0 := by
  filter_upwards [hPQ.ae_le hZ.ae_forall_pos] with ω h t using ⟨(h t).1.ne', (h t).2.ne'⟩

/-- **Zero is absorbing for a density process**, almost surely for `P`: from the first time at which
`Z` or its left limit is zero, `Z` stays zero. -/
theorem ae_forall_eq_zero : ∀ᵐ ω ∂P, ∀ s, Z s ω = 0 ∨ leftProcess Z (s, ω) = 0 →
    ∀ t, s ≤ t → Z t ω = 0 := by
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  set A : ℝ≥0 → Set Ω := fun q ↦ ⋂ k : ℕ, ⋃ d ∈ D ∩ Iio q, {ω | Z d ω < ((k : ℝ) + 1)⁻¹} with hA
  have hAm (q : ℝ≥0) : MeasurableSet[𝓕 q] (A q) :=
    .iInter fun k ↦ .biUnion (hDc.mono inter_subset_left) fun d hd ↦
      𝓕.mono (le_of_lt hd.2) _ ((hZ.adapted d).measurable measurableSet_Iio)
  have hQ (q : ℝ≥0) : Q (A q) = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hZ.ae_exists_pos_forall_le)
    rintro ⟨c, hc, h⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hc
    obtain ⟨d, -, h1⟩ := mem_iUnion₂.1 (mem_iInter.1 hω k)
    exact absurd ((h d).trans_lt h1) (not_lt.2 ((one_div _).symm.trans_le hk.le))
  have h0 (q : ℝ≥0) : ∀ᵐ ω ∂P, ω ∈ A q → Z q ω = 0 := by
    have h1 := hQ q
    rw [hZ.measure_eq (hAm q), lintegral_eq_zero_iff (hZ.measurable q).ennreal_ofReal] at h1
    filter_upwards [(ae_restrict_iff' (𝓕.le q _ (hAm q))).1 h1, hZ.nonneg q] with ω h2 h3 h4
    exact le_antisymm (ENNReal.ofReal_eq_zero.1 (h2 h4)) h3
  filter_upwards [(ae_ball_iff hDc).2 fun q _ ↦ h0 q, hZ.ae_nonneg] with ω h1 h2 s hs t hst
  have hc := (hZ.cadlag ω).isRightContinuous
  have h3 (q) (hq : q ∈ D) (hsq : s < q) : Z q ω = 0 := by
    refine h1 q hq (mem_iInter.2 fun k ↦ ?_)
    have hk : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    have key : Z s ω = 0 → ω ∈ ⋃ d ∈ D ∩ Iio q, {ω | Z d ω < ((k : ℝ) + 1)⁻¹} := fun h ↦ by
      obtain ⟨u, hu, h4⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
        ((hc s).eventually (gt_mem_nhds (h.trans_lt hk)))
      obtain ⟨d, hd, h5⟩ := hD.exists_between (lt_min hu hsq)
      exact mem_iUnion₂.2 ⟨d, ⟨hd, h5.2.trans_le (min_le_right _ _)⟩,
        h4 ⟨h5.1, h5.2.trans_le (min_le_left _ _)⟩⟩
    rcases hs with h | h
    · exact key h
    rcases eq_or_ne s 0 with rfl | hs0
    · exact key ((leftProcess_zero Z ω).symm.trans h)
    have h4 := (tendsto_leftProcess ((hZ.cadlag ω).tendsto_nhdsLT s)).eventually
      (gt_mem_nhds (h.trans_lt hk))
    obtain ⟨l, hl, h5⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (pos_iff_ne_zero.2 hs0)).1 h4
    obtain ⟨d, hd, h6⟩ := hD.exists_between hl
    exact mem_iUnion₂.2 ⟨d, ⟨hd, h6.2.trans hsq⟩, h5 h6⟩
  by_contra h4
  obtain ⟨u, hu, h5⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    ((hc t).eventually (lt_mem_nhds ((h2 t).lt_of_ne' h4)))
  obtain ⟨d, hd, h6⟩ := hD.exists_between hu
  exact (h5 h6).ne' (h3 d hd (hst.trans_lt h6.1))

/-- **Times up to which the density process stays away from zero**: there are stopping times which
localise for `Q` such that `Z ≥ 1 / (n + 1)` strictly before the `n`-th one, on every path. The left
limits satisfy the bound up to and including that time, while `Z` itself can jump to zero there. -/
theorem exists_isLocalizingSequence_inv_le : ∃ τ : ℕ → Ω → WithTop ℝ≥0,
    IsLocalizingSequence 𝓕 τ Q ∧ ∀ n ω (t : ℝ≥0),
      ((t : WithTop ℝ≥0) < τ n ω → ((n : ℝ) + 1)⁻¹ ≤ Z t ω) ∧
      (0 < t → (t : WithTop ℝ≥0) ≤ τ n ω → ((n : ℝ) + 1)⁻¹ ≤ leftProcess Z (t, ω)) := by
  suffices h : ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence 𝓕 τ Q ∧
      ∀ n ω (t : ℝ≥0), (t : WithTop ℝ≥0) < τ n ω → ((n : ℝ) + 1)⁻¹ ≤ Z t ω by
    obtain ⟨τ, hτ, h⟩ := h
    refine ⟨τ, hτ, fun n ω t ↦ ⟨h n ω t, fun h0 ht ↦ ?_⟩⟩
    have := neBot_nhdsLT_of_pos h0
    refine ge_of_tendsto (tendsto_leftProcess ((hZ.cadlag ω).tendsto_nhdsLT t)) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact h n ω s (lt_of_lt_of_le (WithTop.coe_lt_coe.2 hs) ht)
  set Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ 1 - min (Z t ω) 1 with hY
  set r : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (1 - ((n : ℝ) + 1)⁻¹) with hr
  have hY0 (t : ℝ≥0) (ω : Ω) : ‖Y t ω‖ₑ = ENNReal.ofReal (Y t ω) :=
    Real.eNorm_of_nonneg (sub_nonneg.2 (min_le_right _ _))
  have hYa : StronglyAdapted 𝓕 Y := fun t ↦
    (measurable_const.sub ((hZ.adapted t).measurable.min measurable_const)).stronglyMeasurable
  have hYc (ω : Ω) : IsRightContinuous (Y · ω) := fun t ↦
    ((hZ.cadlag ω).isRightContinuous t).min continuousWithinAt_const |>.const_sub 1
  have hrm : Monotone r := fun m n h ↦ by
    refine ENNReal.ofReal_le_ofReal (sub_le_sub_left (inv_anti₀ (by positivity) ?_) 1)
    gcongr
  refine ⟨fun n ↦ supReachTime Y (r n), ⟨⟨fun n ↦ isStoppingTime_supReachTime hYa hYc _, ?_⟩,
    .of_forall fun ω m n hmn ↦ hittingAfter_anti (fun t ω ↦ supUpTo t Y ω) 0
      (Ici_subset_Ici.2 (hrm hmn)) ω⟩, fun n ω t ht ↦ ?_⟩
  · filter_upwards [hZ.ae_exists_pos_forall_le] with ω ⟨c, hc, h⟩
    refine nhds_top_basis.tendsto_right_iff.2 fun a ha ↦ ?_
    lift a to ℝ≥0 using ha.ne
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_min hc one_pos)
    filter_upwards [eventually_ge_atTop N] with n hn
    refine not_le.1 fun h1 ↦ absurd ((supReachTime_le_iff (hYc ω)).1 h1) (not_le.2 ?_)
    have h2 : 1 - min c 1 < 1 - ((n : ℝ) + 1)⁻¹ := by
      refine sub_lt_sub_left (lt_of_le_of_lt ?_ hN) 1
      rw [one_div]
      gcongr
    refine (iSup_le fun s ↦ ?_ : supUpTo a Y ω ≤ ENNReal.ofReal (1 - min c 1)).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (sub_nonneg.2 (min_le_right _ _))).2 h2)
    rw [hY0]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (min_le_min_right 1 (h s)) 1)
  · have h1 := mt (supReachTime_le_iff (hYc ω)).2 (not_le.2 ht)
    have h2 := (enorm_le_supUpTo Y le_rfl ω).trans_lt (not_le.1 h1)
    rw [hY0] at h2
    have h3 := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (sub_nonneg.2 (min_le_right _ _))).1 h2
    exact (sub_lt_sub_iff_left 1).1 h3 |>.le.trans (min_le_left _ _)

end IsDensityProcess

/-- An adapted càdlàg process `Z` with `∫_A Z t ∂P = Q A` for the events `A` of `𝓕 t` is, if each
`Z t` is almost surely nonnegative and integrable for `P`, the density process of `Q`. -/
theorem isDensityProcess_of_setIntegral_eq [IsFiniteMeasure Q] (hZ : StronglyAdapted 𝓕 Z)
    (hZc : ∀ ω, IsCadlag (Z · ω)) (h0 : ∀ t, ∀ᵐ ω ∂P, 0 ≤ Z t ω) (hi : ∀ t, Integrable (Z t) P)
    (h : ∀ t, ∀ A, MeasurableSet[𝓕 t] A → ∫ ω in A, Z t ω ∂P = Q.real A) :
    IsDensityProcess 𝓕 P Q Z where
  adapted := hZ
  cadlag := hZc
  nonneg := h0
  trim_eq t := by
    refine @Measure.ext _ (𝓕 t) _ _ fun A hA ↦ ?_
    rw [trim_measurableSet_eq _ hA, trim_measurableSet_eq _ hA, withDensity_apply _ (𝓕.le t A hA),
      ← ofReal_integral_eq_lintegral_ofReal (hi t).integrableOn (ae_restrict_of_ae (h0 t)),
      h t A hA, ofReal_measureReal]

/-- **The density process exists**: let `P` and `Q` be finite measures with `Q ≪ P`, and let the
filtration be right-continuous and complete for `P`. -/
theorem exists_isDensityProcess [IsFiniteMeasure P] [IsFiniteMeasure Q] [𝓕.IsComplete P]
    [𝓕.IsRightContinuous] (hQP : Q ≪ P) : ∃ Z, IsDensityProcess 𝓕 P Q Z := by
  have hN : Martingale (fun t ↦ P[fun ω ↦ (Q.rnDeriv P ω).toReal | 𝓕 t]) 𝓕 P :=
    martingale_condExp _ 𝓕 P
  have he (t : ℝ≥0) := hN.cadlagModifReal_ae_eq t
  refine ⟨_, isDensityProcess_of_setIntegral_eq
    (stronglyAdapted_cadlagModifReal hN.isRealQuasimartingale) isCadlag_cadlagModifReal
    (fun t ↦ ?_) (fun t ↦ integrable_condExp.congr (he t).symm) fun t A hA ↦ ?_⟩
  · filter_upwards [he t, condExp_nonneg (m := 𝓕 t) (μ := P)
      (.of_forall fun ω ↦ (ENNReal.toReal_nonneg : 0 ≤ (Q.rnDeriv P ω).toReal))] with ω h1 h2
    exact h2.trans_eq h1.symm
  · rw [setIntegral_congr_ae (𝓕.le t A hA) ((he t).mono fun _ h _ ↦ h),
      setIntegral_condExp (𝓕.le t) (integrable_toReal_of_lintegral_ne_top
        (Q.measurable_rnDeriv P).aemeasurable (Q.lintegral_rnDeriv_lt_top P).ne) hA,
      Measure.setIntegral_toReal_rnDeriv hQP]

/-- **The density process of a law given by a density at the time `T`.** Let `Z` be a nonnegative
càdlàg martingale for `P`. The density process of the measure with the density `Z T` is `Z` stopped
at `T`. -/
theorem isDensityProcess_min [IsFiniteMeasure P] (hZ : Martingale Z 𝓕 P)
    (hZc : ∀ ω, IsCadlag (Z · ω)) (h0 : ∀ t ω, 0 ≤ Z t ω) (T : ℝ≥0) :
    IsDensityProcess 𝓕 P (P.withDensity fun ω ↦ ENNReal.ofReal (Z T ω)) fun t ↦ Z (min t T) where
  adapted t := (hZ.stronglyAdapted _).mono (𝓕.mono (min_le_left _ _))
  cadlag ω := (hZc ω).comp_of_monotone_of_continuous (fun _ _ h ↦ min_le_min_right T h)
    (continuous_id.min continuous_const)
  nonneg t := .of_forall fun ω ↦ h0 _ ω
  trim_eq t := by
    rcases le_total t T with h | h
    · rw [min_eq_left h]
      exact trim_withDensity_ofReal_of_martingale hZ h (h0 t) (h0 T)
    · rw [min_eq_right h]

end MathFinLib
