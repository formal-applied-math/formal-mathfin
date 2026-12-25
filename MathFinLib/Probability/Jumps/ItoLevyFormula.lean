/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Martingales.Semimartingale.CovariationOfIntegral
public import MathFinLib.Probability.Martingales.Semimartingale.ItoFormulaComplete
public import MathFinLib.Probability.Martingales.Semimartingale.JumpSeries
public import MathFinLib.Probability.Martingales.Semimartingale.PredictableProcess

/-!
# The Itô–Lévy formula: the change of variables for a continuous process plus jumps

A process `V` moves only by jumps (`IsPureJumpProcess`) if `V_t - V_0 = ∑_{0 < s ≤ t} ΔV_s` with an
absolutely convergent sum. Let `X = Y + V` with a continuous integrator `Y`. Then
`[X, X]ᶜ = [Y, Y]`, and the integral `∫ f' (X₋) dV = ∑ f' (X_{s-}) ΔV_s` cancels the first-order
term which Itô's formula with jumps subtracts in the sum over the jumps. What is left is
`f (X_t) = f (X_0) + ∫ f' (X₋) dY + ½ ∫ f'' (X₋) d[Y, Y] + ∑_{0 < s ≤ t} [f (X_s) - f (X_{s-})]`.

For an Itô process `Y_t = Y_0 + ∫₀ᵗ b ds + ∫₀ᵗ σ dW` with predictable locally bounded coefficients
the integrals are written out. Nothing is asked about the law of the jumps: they may come from a
compound Poisson process, from a Poisson random measure with jumps of finite variation, or from a
clock with a random intensity. The jumps have to be summable: a process whose small jumps are not,
such as a Lévy process with jumps of infinite variation, is not covered.

## Main results

* `IsPureJumpProcess.covariationContinuousPart_ae_eq`: `[X, X]ᶜ = [Y, Y]`.
* `ito_levy_formula`, `ito_levy_formula_time`: the formula for finitely many processes, for `f` of
  class `C²` on an open set, and for `f (t, x)` of class `C^{1,2}` up to a time `T`.
* `ito_levy_formula_real`, `ito_levy_formula_time_real`: the formula for one Itô process with jumps.

## References

* [D. Applebaum, *Lévy Processes and Stochastic Calculus*][Applebaum2009]
* [R. Cont and P. Tankov, *Financial Modelling with Jump Processes*][ContTankov2004]
* [N. Ikeda and S. Watanabe, *Stochastic Differential Equations and Diffusion
  Processes*][IkedaWatanabe1989]
* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005]

## Tags

Itô formula, Itô–Lévy formula, jumps, compound Poisson process, jump-diffusion, semimartingale,
MSC 60H05, MSC 60G51
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set Function
open MathFinLib.FilteredIto.CommonIto MathFinLib.ItoIntegralL2
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-! ### The continuous part of the covariation -/

section Jump

variable {V Y V' Y' : ℝ≥0 → Ω → ℝ} {I K I' K' : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ}

namespace IsPureJumpProcess

/-- The continuous part of the covariation of `Y + V` and `Y' + V'` is `[Y, Y']`, for adapted
continuous `Y`, `Y'` and processes `V`, `V'` which move only by jumps. -/
theorem covariationContinuousPart_add_ae_eq [IsFiniteMeasure P] (hV : IsPureJumpProcess 𝓕 P V)
    (hV' : IsPureJumpProcess 𝓕 P V') (hI : IsIntegralOperator 𝓕 P Y I)
    (hK : IsIntegralOperator 𝓕 P V K) (hI' : IsIntegralOperator 𝓕 P Y' I')
    (hK' : IsIntegralOperator 𝓕 P V' K') (hY : StronglyAdapted 𝓕 Y)
    (hYc : ∀ ω, Continuous (Y · ω)) (hY' : StronglyAdapted 𝓕 Y')
    (hYc' : ∀ ω, Continuous (Y' · ω)) : ∀ᵐ ω ∂P, ∀ t,
      covariationContinuousPart (fun H ↦ I H + K H) (fun H ↦ I' H + K' H) (Y + V) (Y' + V') t ω
        = covariation I I' Y Y' t ω := by
  have hc (ω : Ω) : IsCadlag (Y · ω) := (hYc ω).isCadlag
  have hc' (ω : Ω) : IsCadlag (Y' · ω) := (hYc' ω).isCadlag
  have hX' : StronglyAdapted 𝓕 (Y' + V') := hY'.add hV'.adapted
  have hXc' (ω : Ω) : IsCadlag ((Y' + V') · ω) := (hc' ω).add (hV'.cadlag ω)
  have hS : IsIntegralOperator 𝓕 P (Y + (1 : ℝ) • V) fun H ↦ I H + K H := by
    simpa only [one_smul] using hI.add hK
  have hS' : IsIntegralOperator 𝓕 P (Y' + (1 : ℝ) • V') fun H ↦ I' H + K' H := by
    simpa only [one_smul] using hI'.add hK'
  filter_upwards [covariation_add_smul_ae_eq hS hI hK (hI'.add hK') hY hc hV.adapted hV.cadlag
      hX' hXc',
    covariation_add_smul_ae_eq hS' hI' hK' hI hY' hc' hV'.adapted hV'.cadlag hY hc,
    covariation_ae_eq_zero hK' hI hV'.adapted hV'.cadlag hV'.ae_locallyBoundedVariationOn hY hc
      (.of_forall fun ω t ↦ .inr (hYc ω).continuousAt),
    ae_hasSum_covariation hK (hI'.add hK') hV.adapted hV.cadlag hV.ae_locallyBoundedVariationOn
      hX' hXc'] with ω h1 h2 h3 h4 t
  simp only [one_smul, one_mul] at h1 h2
  have h5 : ∑' s : Ioc 0 t, ((Y + V) s ω - leftProcess (Y + V) (s, ω))
      * ((Y' + V') s ω - leftProcess (Y' + V') (s, ω))
        = covariation K (fun H ↦ I' H + K' H) V (Y' + V') t ω := by
    rw [← (h4 t).tsum_eq]
    refine tsum_congr fun s ↦ congrArg (· * _) ?_
    rw [leftProcess_add_of_continuous (hYc ω) (hV.cadlag ω), Pi.add_apply, Pi.add_apply,
      add_sub_add_left_eq_sub, leftProcess]
  rw [covariationContinuousPart, h5, h1 t, add_sub_cancel_right, covariation_comm, h2 t, h3 t,
    add_zero, covariation_comm]

/-- **The continuous part of the covariation does not see jumps.** Let `X` and `X'` be adapted
càdlàg processes with `X = Y + V` and `X' = Y' + V'` almost surely, for adapted continuous `Y`, `Y'`
and processes `V`, `V'` which move only by jumps. Then `[X, X']ᶜ = [Y, Y']`. -/
theorem covariationContinuousPart_ae_eq [IsFiniteMeasure P] {X X' : ℝ≥0 → Ω → ℝ}
    (hV : IsPureJumpProcess 𝓕 P V) (hV' : IsPureJumpProcess 𝓕 P V')
    (hI : IsIntegralOperator 𝓕 P Y I) (hK : IsIntegralOperator 𝓕 P V K)
    (hI' : IsIntegralOperator 𝓕 P Y' I') (hK' : IsIntegralOperator 𝓕 P V' K')
    (hY : StronglyAdapted 𝓕 Y) (hYc : ∀ ω, Continuous (Y · ω)) (hY' : StronglyAdapted 𝓕 Y')
    (hYc' : ∀ ω, Continuous (Y' · ω)) (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω))
    (hX' : StronglyAdapted 𝓕 X') (hXc' : ∀ ω, IsCadlag (X' · ω))
    (h : ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω + V t ω) (h' : ∀ᵐ ω ∂P, ∀ t, X' t ω = Y' t ω + V' t ω) :
    ∀ᵐ ω ∂P, ∀ t, covariationContinuousPart (fun H ↦ I H + K H) (fun H ↦ I' H + K' H) X X' t ω
      = covariation I I' Y Y' t ω := by
  have hS : IsIntegralOperator 𝓕 P X fun H ↦ I H + K H :=
    (hI.add hK).iff_of_sub_zero.2 (h.mono fun ω hω t ↦ by simp only [hω, Pi.add_apply])
  have hS' : IsIntegralOperator 𝓕 P X' fun H ↦ I' H + K' H :=
    (hI'.add hK').iff_of_sub_zero.2 (h'.mono fun ω hω t ↦ by simp only [hω, Pi.add_apply])
  filter_upwards [hV.covariationContinuousPart_add_ae_eq hV' hI hK hI' hK' hY hYc hY' hYc',
    covariation_ae_eq hS (hI.add hK) hS' (hI'.add hK') hX hXc (hY.add hV.adapted)
      (fun ω ↦ (hYc ω).isCadlag.add (hV.cadlag ω)) hX' hXc' (hY'.add hV'.adapted)
      (fun ω ↦ (hYc' ω).isCadlag.add (hV'.cadlag ω)) h h', h, h'] with ω h1 h2 h3 h4 t
  rw [← h1 t]
  simp only [covariationContinuousPart, h2 t, leftProcess, h3, h4, Pi.add_apply]

end IsPureJumpProcess

end Jump

/-! ### The formula -/

section Formula

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X Y V : ι → ℝ≥0 → Ω → ℝ}
  {I : ι → (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ} {L : ι → ι → (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ}
  {D : Set (ι → ℝ)}

omit [Fintype ι] [DecidableEq ι] in
/-- The operators of `Xᵢ = Yᵢ + Vᵢ` and of the continuous parts of the covariations. -/
private theorem isIntegralOperator_add_and_covariation [IsFiniteMeasure P]
    {K : ι → (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ} (hK : ∀ i, IsIntegralOperator 𝓕 P (V i) (K i))
    (hI : ∀ i, IsIntegralOperator 𝓕 P (Y i) (I i)) (hY : ∀ i, StronglyAdapted 𝓕 (Y i))
    (hYc : ∀ i ω, Continuous (Y i · ω)) (hV : ∀ i, IsPureJumpProcess 𝓕 P (V i))
    (hL : ∀ i j, IsIntegralOperator 𝓕 P (covariation (I i) (I j) (Y i) (Y j)) (L i j))
    (hX : ∀ i, StronglyAdapted 𝓕 (X i)) (hXc : ∀ i ω, IsCadlag (X i · ω))
    (hXe : ∀ i, ∀ᵐ ω ∂P, ∀ t, X i t ω = Y i t ω + V i t ω) :
    (∀ i, IsIntegralOperator 𝓕 P (X i) fun H ↦ I i H + K i H) ∧
      ∀ i j, IsIntegralOperator 𝓕 P (covariationContinuousPart (fun H ↦ I i H + K i H)
        (fun H ↦ I j H + K j H) (X i) (X j)) (L i j) := by
  refine ⟨fun i ↦ ((hI i).add (hK i)).iff_of_sub_zero.2 ((hXe i).mono fun ω hω t ↦ by
    simp only [hω, Pi.add_apply]), fun i j ↦ (hL i j).iff_of_sub_zero.2 ?_⟩
  filter_upwards [(hV i).covariationContinuousPart_ae_eq (hV j) (hI i) (hK i) (hI j) (hK j)
    (hY i) (hYc i) (hY j) (hYc j) (hX i) (hXc i) (hX j) (hXc j) (hXe i) (hXe j)] with ω h t
  rw [h, h]

omit [DecidableEq ι] in
/-- Integrals `∑ᵢ ∫ Hᵢ dVᵢ` against jumps cancel the first-order terms in a sum over jumps. -/
private theorem ae_summable_and_tsum_eq {K : ι → (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hK : ∀ i, IsIntegralOperator 𝓕 P (V i) (K i)) (hYc : ∀ i ω, Continuous (Y i · ω))
    (hV : ∀ i, IsPureJumpProcess 𝓕 P (V i))
    (hXe : ∀ i, ∀ᵐ ω ∂P, ∀ t, X i t ω = Y i t ω + V i t ω) {H : ι → ℝ≥0 × Ω → ℝ}
    (hm : ∀ i, StronglyMeasurable[𝓕.predictable] (H i)) (hb : ∀ i, IsLocallyBounded 𝓕 P (H i)) :
    ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (F : ℝ≥0 → ℝ),
      Summable (fun s : Ioc 0 t ↦ F s
        - ∑ i, H i (s, ω) * (X i s ω - leftProcess (X i) (s, ω))) →
      Summable (fun s : Ioc 0 t ↦ F s) ∧ ∑' s : Ioc 0 t, F s = ∑' s : Ioc 0 t, (F s
        - ∑ i, H i (s, ω) * (X i s ω - leftProcess (X i) (s, ω))) + ∑ i, K i (H i) t ω := by
  have hj (i : ι) := (hK i).ae_hasSum_of_hasSum
    (a := fun s ω ↦ V i s ω - leftProcess (V i) (s, ω)) (hV i).hasSum_jump (hm i) (hb i)
  filter_upwards [ae_all_iff.2 hj, ae_all_iff.2 hXe] with ω h2 h3 t F h4
  have h6 (i : ι) (s : ℝ≥0) :
      X i s ω - leftProcess (X i) (s, ω) = V i s ω - leftProcess (V i) (s, ω) := by
    have h7 : leftProcess (X i) (s, ω) = leftProcess (Y i + V i) (s, ω) := by
      simp only [leftProcess, h3, Pi.add_apply]
    rw [h7, leftProcess_add_of_continuous (hYc i ω) ((hV i).cadlag ω), h3, add_sub_add_left_eq_sub]
  simp only [h6] at h4 ⊢
  have h7 := h4.hasSum.add (hasSum_sum fun i (_ : i ∈ Finset.univ) ↦ h2 i t)
  simp only [sub_add_cancel] at h7
  exact ⟨h7.summable, h7.tsum_eq⟩

/-- **The Itô–Lévy formula, general form.** Let the measure be finite and the filtration complete.
Let `Xᵢ = Yᵢ + Vᵢ` almost surely, for finitely many adapted continuous processes `Yᵢ` with integral
operators and processes `Vᵢ` which move only by jumps, and let `L i j` be an integral operator of
`[Yᵢ, Yⱼ]`. Let almost all paths of `X` stay in the open set `D` with their left limits, and let `f`
be twice continuously differentiable on `D`. Then almost surely, for all `t` at once,
`f (X_t) = f (X_0) + ∑ᵢ ∫ ∂ᵢf (X₋) dYᵢ + ½ ∑ᵢⱼ ∫ ∂ᵢⱼf (X₋) d[Yᵢ, Yⱼ]`
`+ ∑_{0 < s ≤ t} [f (X_s) - f (X_{s-})]`.
The integrals are against the continuous parts only, and the sum over the jumps converges
absolutely. -/
theorem ito_levy_formula [IsFiniteMeasure P] [𝓕.IsComplete P]
    (hI : ∀ i, IsIntegralOperator 𝓕 P (Y i) (I i)) (hY : ∀ i, StronglyAdapted 𝓕 (Y i))
    (hYc : ∀ i ω, Continuous (Y i · ω)) (hV : ∀ i, IsPureJumpProcess 𝓕 P (V i))
    (hL : ∀ i j, IsIntegralOperator 𝓕 P (covariation (I i) (I j) (Y i) (Y j)) (L i j))
    (hX : ∀ i, StronglyAdapted 𝓕 (X i)) (hXc : ∀ i ω, IsCadlag (X i · ω))
    (hXe : ∀ i, ∀ᵐ ω ∂P, ∀ t, X i t ω = Y i t ω + V i t ω)
    (hD : IsOpen D) {f : (ι → ℝ) → ℝ} (hf : ContDiffOn ℝ 2 f D)
    (hXD : ∀ᵐ ω ∂P, ∀ t, (X · t ω) ∈ D ∧ leftVector X (t, ω) ∈ D) : ∀ᵐ ω ∂P, ∀ t,
      Summable (fun s : Ioc 0 t ↦ f (X · s ω) - f (leftVector X (s, ω))) ∧
      f (X · t ω) = f (X · 0 ω)
        + ∑ i, I i (fun z ↦ pd f i (leftVector X z)) t ω
        + (1 / 2) * ∑ i, ∑ j, L i j (fun z ↦ pd2 f i j (leftVector X z)) t ω
        + ∑' s : Ioc 0 t, (f (X · s ω) - f (leftVector X (s, ω))) := by
  choose K hK using fun i ↦ (hV i).exists_isIntegralOperator
  obtain ⟨hS, hL'⟩ := isIntegralOperator_add_and_covariation hK hI hY hYc hV hL hX hXc hXe
  filter_upwards [ito_formula_cadlag_continuousPart_of_ae_mem hS hX hXc hL' hD hf hXD,
    ae_summable_and_tsum_eq hK hYc hV hXe
      (fun i ↦ stronglyMeasurable_comp_leftVector hX hXc (measurable_fderiv_apply_const ℝ f _))
      fun i ↦ isLocallyBounded_comp_leftVector hX hXc hXD (continuousOn_pd hD hf i)] with ω h1 h2 t
  obtain ⟨h4, h5⟩ := h1 t
  obtain ⟨h6, h7⟩ := h2 t (fun s ↦ f (X · s ω) - f (leftVector X (s, ω))) h4
  refine ⟨h6, ?_⟩
  rw [h7, h5]
  simp only [Pi.add_apply, Finset.sum_add_distrib, pd]
  ring

/-- **The Itô–Lévy formula in time and space, general form.** The hypotheses are those of
`ito_levy_formula`, except that `f (s, y)` is once continuously differentiable in the time
`s ∈ [0, T]` and twice in `y ∈ D`, and that all paths of `X` stay in `D` with their left limits.
Then almost surely, for all `t ≤ T` at once,
`f (t, X_t) = f (0, X_0) + ∫₀ᵗ ∂ₛf (s, X_s) ds + ∑ᵢ ∫ ∂ᵢf (s, X_{s-}) dYᵢ`
`+ ½ ∑ᵢⱼ ∫ ∂ᵢⱼf (s, X_{s-}) d[Yᵢ, Yⱼ] + ∑_{0 < s ≤ t} [f (s, X_s) - f (s, X_{s-})]`.
In the integrands the time is `min s T`, which is `s` on `[0, T]`. -/
theorem ito_levy_formula_time [IsFiniteMeasure P] [𝓕.IsComplete P]
    (hI : ∀ i, IsIntegralOperator 𝓕 P (Y i) (I i)) (hY : ∀ i, StronglyAdapted 𝓕 (Y i))
    (hYc : ∀ i ω, Continuous (Y i · ω)) (hV : ∀ i, IsPureJumpProcess 𝓕 P (V i))
    (hL : ∀ i j, IsIntegralOperator 𝓕 P (covariation (I i) (I j) (Y i) (Y j)) (L i j))
    (hX : ∀ i, StronglyAdapted 𝓕 (X i)) (hXc : ∀ i ω, IsCadlag (X i · ω))
    (hXe : ∀ i, ∀ᵐ ω ∂P, ∀ t, X i t ω = Y i t ω + V i t ω)
    (hD : IsOpen D) {T : ℝ≥0} {f f_t : ℝ × (ι → ℝ) → ℝ} (hf : IsC12On f f_t D T)
    (hXD : ∀ t ω, (X · t ω) ∈ D ∧ leftVector X (t, ω) ∈ D) : ∀ᵐ ω ∂P, ∀ t ≤ T,
      Summable (fun s : Ioc 0 t ↦
        f ((s : ℝ≥0), (X · s ω)) - f ((s : ℝ≥0), leftVector X (s, ω))) ∧
      f (t, (X · t ω)) = f (0, (X · 0 ω)) + ∫ s in Ioc 0 t, f_t (s, (X · s ω)) ∂timeMeasure
        + ∑ i, I i (fun z ↦ pd (fun y ↦ f ((min z.1 T : ℝ≥0), y)) i (leftVector X z)) t ω
        + (1 / 2) * ∑ i, ∑ j,
          L i j (fun z ↦ pd2 (fun y ↦ f ((min z.1 T : ℝ≥0), y)) i j (leftVector X z)) t ω
        + ∑' s : Ioc 0 t,
          (f ((s : ℝ≥0), (X · s ω)) - f ((s : ℝ≥0), leftVector X (s, ω))) := by
  choose K hK using fun i ↦ (hV i).exists_isIntegralOperator
  obtain ⟨hS, hL'⟩ := isIntegralOperator_add_and_covariation hK hI hY hYc hV hL hX hXc hXe
  have hφ (i : ι) := isPredictable_isLocallyBounded_comp_leftVector (P := P) hX hXc hXD
    (φ := fun p ↦ pd (fun y ↦ f ((min p.1 T : ℝ≥0), y)) i p.2)
    ((hf.continuousOn_pd i).comp (f := fun p : ℝ≥0 × (ι → ℝ) ↦ (((min p.1 T : ℝ≥0) : ℝ), p.2))
      (by fun_prop) fun p hp ↦
        ⟨⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 (min_le_right _ _)⟩, hp.2⟩)
  filter_upwards [ito_formula_cadlag_continuousPart hS hX hXc hL' hD hf hXD,
    ae_summable_and_tsum_eq hK hYc hV hXe (fun i ↦ (hφ i).1) fun i ↦ (hφ i).2] with ω h1 h2 t ht
  obtain ⟨h4, h5⟩ := h1 t ht
  have h8 (s : Ioc 0 t) : min (s : ℝ≥0) T = s := min_eq_left (s.2.2.trans ht)
  obtain ⟨h6, h7⟩ := h2 t (fun s ↦ f ((s : ℝ≥0), (X · s ω)) - f ((s : ℝ≥0), leftVector X (s, ω)))
    (by simpa only [h8] using h4)
  refine ⟨h6, ?_⟩
  simp only [h8] at h7
  rw [h7, h5]
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  ring

end Formula

/-! ### Itô processes with jumps -/

section ItoProcess

variable {W X V : ℝ≥0 → Ω → ℝ} {J : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ} {b σ : ℝ≥0 × Ω → ℝ}

/-- The time integrals of Itô's formula as one integral, which exists, with the process in place of
its left limits. -/
private theorem setIntegral_generator_congr {ω : Ω} (hX : IsCadlag (X · ω)) {t : ℝ≥0}
    {u v w : ℝ≥0 → ℝ → ℝ} {b σ : ℝ≥0 → ℝ}
    (hw : IntegrableOn (fun s ↦ w s (leftProcess X (s, ω))) (Ioc 0 t) timeMeasure)
    (hu : IntegrableOn (fun s ↦ u s (leftProcess X (s, ω)) * b s) (Ioc 0 t) timeMeasure)
    (hv : IntegrableOn (fun s ↦ v s (leftProcess X (s, ω)) * σ s ^ 2) (Ioc 0 t) timeMeasure) :
    IntegrableOn (fun s ↦ w s (X s ω) + b s * u s (X s ω) + 1 / 2 * σ s ^ 2 * v s (X s ω))
        (Ioc 0 t) timeMeasure ∧
      ∫ s in Ioc 0 t, (w s (X s ω) + b s * u s (X s ω) + 1 / 2 * σ s ^ 2 * v s (X s ω)) ∂timeMeasure
        = ∫ s in Ioc 0 t, w s (X s ω) ∂timeMeasure
          + ∫ s in Ioc 0 t, u s (leftProcess X (s, ω)) * b s ∂timeMeasure
          + 1 / 2 * ∫ s in Ioc 0 t, v s (leftProcess X (s, ω)) * σ s ^ 2 ∂timeMeasure := by
  have h := ae_restrict_of_ae (s := Ioc 0 t) (ae_leftProcess_eq hX)
  have hw' : ∫ s in Ioc 0 t, w s (X s ω) ∂timeMeasure
      = ∫ s in Ioc 0 t, w s (leftProcess X (s, ω)) ∂timeMeasure :=
    integral_congr_ae (h.mono fun s hs ↦ by simp only [hs])
  have h' : ∀ᵐ s ∂timeMeasure.restrict (Ioc 0 t),
      w s (leftProcess X (s, ω)) + u s (leftProcess X (s, ω)) * b s
        + 1 / 2 * (v s (leftProcess X (s, ω)) * σ s ^ 2)
      = w s (X s ω) + b s * u s (X s ω) + 1 / 2 * σ s ^ 2 * v s (X s ω) := h.mono fun s hs ↦ by
    simp only [hs]
    ring
  refine ⟨((hw.add hu).add (hv.const_mul (1 / 2))).congr h', ?_⟩
  rw [← integral_const_mul, hw', ← integral_add hw hu, ← integral_congr_ae h']
  exact integral_add (hw.add hu) (hv.const_mul (1 / 2))

/-- **The Itô–Lévy formula.** Let `P` be a probability measure, `𝓕` complete, `W` a Brownian motion
of `𝓕` with continuous paths, and `J` an integral operator of `W`. Let the adapted càdlàg process
`X` be almost surely `X_t = X_0 + ∫₀ᵗ b ds + ∫₀ᵗ σ dW + V_t` for all `t`, with predictable locally
bounded `b` and `σ` and a process `V` which moves only by jumps. Let almost all paths of `X` stay in
the open set `D` with their left limits, and let `f` be twice continuously differentiable on `D`.
Then almost surely, for all `t` at once,
`f (X_t) = f (X_0) + ∫₀ᵗ (b f' (X_s) + ½ σ² f'' (X_s)) ds + ∫₀ᵗ f' (X_{s-}) σ dW`
`+ ∑_{0 < s ≤ t} [f (X_s) - f (X_{s-})]`,
where the time integral exists and the sum over the jumps converges absolutely. No law of the jumps
is asked for. -/
theorem ito_levy_formula_real [IsProbabilityMeasure P] [𝓕.IsComplete P]
    (hW : IsFilteredPreBrownian W 𝓕 P) (hWc : ∀ ω, Continuous (W · ω))
    (hJ : IsIntegralOperator 𝓕 P W J) (hb : StronglyMeasurable[𝓕.predictable] b)
    (hbb : IsLocallyBounded 𝓕 P b) (hσ : StronglyMeasurable[𝓕.predictable] σ)
    (hσb : IsLocallyBounded 𝓕 P σ) (hV : IsPureJumpProcess 𝓕 P V) (hX : StronglyAdapted 𝓕 X)
    (hXc : ∀ ω, IsCadlag (X · ω))
    (hXe : ∀ᵐ ω ∂P, ∀ t,
      X t ω = X 0 ω + ∫ s in Ioc 0 t, b (s, ω) ∂timeMeasure + J σ t ω + V t ω)
    {D : Set ℝ} (hD : IsOpen D) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f D)
    (hXD : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ D ∧ leftProcess X (t, ω) ∈ D) : ∀ᵐ ω ∂P, ∀ t,
      IntegrableOn (fun s ↦ b (s, ω) * deriv f (X s ω)
        + 1 / 2 * σ (s, ω) ^ 2 * deriv (deriv f) (X s ω)) (Ioc 0 t) timeMeasure ∧
      Summable (fun s : Ioc 0 t ↦ f (X s ω) - f (leftProcess X (s, ω))) ∧
      f (X t ω) = f (X 0 ω)
        + ∫ s in Ioc 0 t, (b (s, ω) * deriv f (X s ω)
          + 1 / 2 * σ (s, ω) ^ 2 * deriv (deriv f) (X s ω)) ∂timeMeasure
        + J (fun z ↦ deriv f (leftProcess X z) * σ z) t ω
        + ∑' s : Ioc 0 t, (f (X s ω) - f (leftProcess X (s, ω))) := by
  obtain ⟨Y, I, L, hY, hYc, hYe, hI, hL, hIL⟩ :=
    exists_isIntegralOperator_itoProcess hW hWc hJ hb hbb hσ hσb (hX 0)
  have hD' : IsOpen ((fun y : Unit → ℝ ↦ y ()) ⁻¹' D) := hD.preimage (continuous_apply ())
  have hf' : ContDiffOn ℝ 2 (fun y : Unit → ℝ ↦ f (y ())) ((fun y ↦ y ()) ⁻¹' D) :=
    hf.comp (by fun_prop) fun _ hy ↦ hy
  have h := ito_levy_formula (X := fun _ : Unit ↦ X) (I := fun _ ↦ I) (L := fun _ _ ↦ L)
    (fun _ ↦ hI) (fun _ ↦ hY) (fun _ ↦ hYc) (fun _ ↦ hV) (fun _ _ ↦ hL) (fun _ ↦ hX)
    (fun _ ↦ hXc) (fun _ ↦ by filter_upwards [hXe, hYe] with ω h1 h2 t; rw [h1 t, h2 t])
    hD' hf' hXD
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, pd_unit,
    pd2_unit] at h
  have hXu : ∀ _ : Unit, StronglyAdapted 𝓕 X := fun _ ↦ hX
  have hXcu : ∀ (_ : Unit) ω, IsCadlag (X · ω) := fun _ ↦ hXc
  have hu {u : ℝ → ℝ} (hu : Measurable u) :
      StronglyMeasurable[𝓕.predictable] fun z ↦ u (leftProcess X z) :=
    stronglyMeasurable_comp_leftVector hXu hXcu (u := fun y ↦ u (y ()))
      (hu.comp (measurable_pi_apply ()))
  have hub {u : ℝ → ℝ} (hu : ContinuousOn u D) :
      IsLocallyBounded 𝓕 P fun z ↦ u (leftProcess X z) :=
    isLocallyBounded_comp_leftVector (D := (fun y ↦ y ()) ⁻¹' D) hXu hXcu hXD
      (u := fun y ↦ u (y ())) (hu.comp (continuous_apply ()).continuousOn fun _ hy ↦ hy)
  have hc1 : ContinuousOn (deriv f) D := hf.continuousOn_deriv_of_isOpen hD (by norm_num)
  have hc2 : ContinuousOn (deriv (deriv f)) D :=
    ((contDiffOn_succ_iff_deriv_of_isOpen (n := 1) hD).1 hf).2.2.continuousOn_deriv_of_isOpen hD
      le_rfl
  have h1 := hu (measurable_deriv f)
  have h2 := hu (measurable_deriv (deriv f))
  filter_upwards [h, hIL _ h1 (hub hc1), hIL _ h2 (hub hc2),
    (hub hc1).mul hbb |>.ae_integrableOn_timeMeasure (h1.mul hb),
    (hub hc2).mul (hσb.mul hσb) |>.ae_integrableOn_timeMeasure (h2.mul (hσ.mul hσ))]
    with ω h3 h4 h5 h6 h7 t
  have h8 := setIntegral_generator_congr (w := 0) (u := fun _ ↦ deriv f)
    (v := fun _ ↦ deriv (deriv f)) (hXc ω) integrableOn_zero (h6 t)
    (by simpa only [pow_two, Pi.mul_apply] using h7 t)
  simp only [Pi.zero_apply, zero_add, integral_zero] at h8
  refine ⟨h8.1, (h3 t).1, ?_⟩
  rw [(h3 t).2]
  change _ + I (fun z ↦ deriv f (leftProcess X z)) t ω
    + _ * L (fun z ↦ deriv (deriv f) (leftProcess X z)) t ω + _ = _
  rw [(h4 t).1, (h5 t).2, h8.2]
  simp only [leftVector]
  ring!

/-- **The Itô–Lévy formula in time and space.** The hypotheses are those of
`ito_levy_formula_real`, except that all paths of `X` stay in the open set `D` with their left
limits, and that for `s` in `[0, T]` and `x` in `D` the function `f (s, x)` has the derivatives
`f_t` in time, `f_x` in space and `f_xx` twice in space, all continuous in both variables. Then
almost surely, for all `t ≤ T` at once,
`f (t, X_t) = f (0, X_0) + ∫₀ᵗ (f_t + b f_x + ½ σ² f_xx) (s, X_s) ds + ∫₀ᵗ f_x (s, X_{s-}) σ dW`
`+ ∑_{0 < s ≤ t} [f (s, X_s) - f (s, X_{s-})]`,
where the time integral exists and the sum over the jumps converges absolutely. The integrand of
`dW` is written with the time
`min s T`, because nothing is known about `f` after the time `T`. -/
theorem ito_levy_formula_time_real [IsProbabilityMeasure P] [𝓕.IsComplete P]
    (hW : IsFilteredPreBrownian W 𝓕 P) (hWc : ∀ ω, Continuous (W · ω))
    (hJ : IsIntegralOperator 𝓕 P W J) (hb : StronglyMeasurable[𝓕.predictable] b)
    (hbb : IsLocallyBounded 𝓕 P b) (hσ : StronglyMeasurable[𝓕.predictable] σ)
    (hσb : IsLocallyBounded 𝓕 P σ) (hV : IsPureJumpProcess 𝓕 P V) (hX : StronglyAdapted 𝓕 X)
    (hXc : ∀ ω, IsCadlag (X · ω))
    (hXe : ∀ᵐ ω ∂P, ∀ t,
      X t ω = X 0 ω + ∫ s in Ioc 0 t, b (s, ω) ∂timeMeasure + J σ t ω + V t ω)
    {D : Set ℝ} (hD : IsOpen D) {T : ℝ≥0} {f f_t f_x f_xx : ℝ → ℝ → ℝ}
    (hf_t : ∀ s ∈ Ioo 0 (T : ℝ), ∀ x ∈ D, HasDerivAt (f · x) (f_t s x) s)
    (hf_x : ∀ s ∈ Icc 0 (T : ℝ), ∀ x ∈ D, HasDerivAt (f s) (f_x s x) x)
    (hf_xx : ∀ s ∈ Icc 0 (T : ℝ), ∀ x ∈ D, HasDerivAt (f_x s) (f_xx s x) x)
    (hfc : ContinuousOn (uncurry f) (Icc 0 (T : ℝ) ×ˢ D))
    (hf_tc : ContinuousOn (uncurry f_t) (Icc 0 (T : ℝ) ×ˢ D))
    (hf_xc : ContinuousOn (uncurry f_x) (Icc 0 (T : ℝ) ×ˢ D))
    (hf_xxc : ContinuousOn (uncurry f_xx) (Icc 0 (T : ℝ) ×ˢ D))
    (hXD : ∀ t ω, X t ω ∈ D ∧ leftProcess X (t, ω) ∈ D) : ∀ᵐ ω ∂P, ∀ t ≤ T,
      IntegrableOn (fun s : ℝ≥0 ↦ f_t s (X s ω) + b (s, ω) * f_x s (X s ω)
        + 1 / 2 * σ (s, ω) ^ 2 * f_xx s (X s ω)) (Ioc 0 t) timeMeasure ∧
      Summable (fun s : Ioc 0 t ↦ f (s : ℝ≥0) (X s ω) - f (s : ℝ≥0) (leftProcess X (s, ω))) ∧
      f t (X t ω) = f 0 (X 0 ω)
        + ∫ s in Ioc 0 t, (f_t s (X s ω) + b (s, ω) * f_x s (X s ω)
          + 1 / 2 * σ (s, ω) ^ 2 * f_xx s (X s ω)) ∂timeMeasure
        + J (fun z ↦ f_x (min z.1 T : ℝ≥0) (leftProcess X z) * σ z) t ω
        + ∑' s : Ioc 0 t, (f (s : ℝ≥0) (X s ω) - f (s : ℝ≥0) (leftProcess X (s, ω))) := by
  obtain ⟨Y, I, L, hY, hYc, hYe, hI, hL, hIL⟩ :=
    exists_isIntegralOperator_itoProcess hW hWc hJ hb hbb hσ hσb (hX 0)
  -- the same function on `Unit → ℝ`, and its partial derivatives
  obtain ⟨hf, hd⟩ := HasC12On.isC12On (t := T) (D := (fun y : Unit → ℝ ↦ y ()) ⁻¹' D)
    (hD.preimage (continuous_apply ())) (HasC12On.of_scalar (U := Icc 0 (T : ℝ) ×ˢ D)
      (fun p hp ↦ by
        rw [interior_prod_eq, interior_Icc, hD.interior_eq] at hp
        exact hf_t p.1 hp.1 p.2 hp.2)
      (fun p hp ↦ hf_x p.1 hp.1 p.2 hp.2) (fun p hp ↦ hf_xx p.1 hp.1 p.2 hp.2) hfc hf_tc hf_xc
      hf_xxc)
  have hT (s : ℝ≥0) : ((min s T : ℝ≥0) : ℝ) ∈ Icc 0 (T : ℝ) :=
    ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 (min_le_right s T)⟩
  have h1 (z : ℝ≥0 × Ω) : pd (fun y : Unit → ℝ ↦ f (min z.1 T : ℝ≥0) (y ())) ()
      (leftVector (fun _ : Unit ↦ X) z) = f_x (min z.1 T : ℝ≥0) (leftProcess X z) :=
    (hd _ (hT z.1) _ (hXD z.1 z.2).2).1 ()
  have h2 (z : ℝ≥0 × Ω) : pd2 (fun y : Unit → ℝ ↦ f (min z.1 T : ℝ≥0) (y ())) () ()
      (leftVector (fun _ : Unit ↦ X) z) = f_xx (min z.1 T : ℝ≥0) (leftProcess X z) :=
    (hd _ (hT z.1) _ (hXD z.1 z.2).2).2 () ()
  have h3 := ito_levy_formula_time (X := fun _ : Unit ↦ X) (I := fun _ ↦ I) (L := fun _ _ ↦ L)
    (fun _ ↦ hI) (fun _ ↦ hY) (fun _ ↦ hYc) (fun _ ↦ hV) (fun _ _ ↦ hL) (fun _ ↦ hX)
    (fun _ ↦ hXc) (fun _ ↦ by filter_upwards [hXe, hYe] with ω h1 h2 t; rw [h1 t, h2 t])
    (hD.preimage (continuous_apply ())) hf hXD
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, h1, h2] at h3
  -- the integrands are predictable and locally bounded
  have hu {u : ℝ → ℝ → ℝ} (hu : ContinuousOn (uncurry u) (Icc 0 (T : ℝ) ×ˢ D)) :
      StronglyMeasurable[𝓕.predictable] (fun z ↦ u (min z.1 T : ℝ≥0) (leftProcess X z)) ∧
        IsLocallyBounded 𝓕 P fun z ↦ u (min z.1 T : ℝ≥0) (leftProcess X z) :=
    isPredictable_isLocallyBounded_comp_leftVector (D := (fun y : Unit → ℝ ↦ y ()) ⁻¹' D)
      (fun _ ↦ hX) (fun _ ↦ hXc) hXD (φ := fun p ↦ u (min p.1 T : ℝ≥0) (p.2 ()))
      (hu.comp (f := fun p : ℝ≥0 × (Unit → ℝ) ↦ (((min p.1 T : ℝ≥0) : ℝ), p.2 ()))
        (by fun_prop) fun p hp ↦ ⟨hT p.1, hp.2⟩)
  filter_upwards [h3, hIL _ (hu hf_xc).1 (hu hf_xc).2, hIL _ (hu hf_xxc).1 (hu hf_xxc).2,
    (hu hf_tc).2.ae_integrableOn_timeMeasure (hu hf_tc).1,
    (hu hf_xc).2.mul hbb |>.ae_integrableOn_timeMeasure ((hu hf_xc).1.mul hb),
    (hu hf_xxc).2.mul (hσb.mul hσb) |>.ae_integrableOn_timeMeasure
      ((hu hf_xxc).1.mul (hσ.mul hσ))] with ω h3 h4 h5 h6 h7 h8 t ht
  have h9 := setIntegral_generator_congr (w := fun s ↦ f_t (min s T : ℝ≥0))
    (u := fun s ↦ f_x (min s T : ℝ≥0)) (v := fun s ↦ f_xx (min s T : ℝ≥0)) (hXc ω) (h6 t) (h7 t)
    (by simpa only [pow_two, Pi.mul_apply] using h8 t)
  have h10 {s : ℝ≥0} (hs : s ∈ Ioc 0 t) : min s T = s := min_eq_left (hs.2.trans ht)
  have h11 : EqOn (fun s : ℝ≥0 ↦ f_t (min s T : ℝ≥0) (X s ω)
      + b (s, ω) * f_x (min s T : ℝ≥0) (X s ω)
      + 1 / 2 * σ (s, ω) ^ 2 * f_xx (min s T : ℝ≥0) (X s ω)) (fun s : ℝ≥0 ↦ f_t s (X s ω)
      + b (s, ω) * f_x s (X s ω) + 1 / 2 * σ (s, ω) ^ 2 * f_xx s (X s ω)) (Ioc 0 t) :=
    fun s hs ↦ by simp only [h10 hs]
  have h12 : ∫ s in Ioc 0 t, f_t (min s T : ℝ≥0) (X s ω) ∂timeMeasure
      = ∫ s in Ioc 0 t, f_t s (X s ω) ∂timeMeasure :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by simp only [h10 hs]
  refine ⟨h9.1.congr_fun h11 measurableSet_Ioc, (h3 t ht).1, (h3 t ht).2.trans ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioc h11, h9.2, h12, (h4 t).1, (h5 t).2]
  simp only [leftVector]
  ring!

end ItoProcess

end MathFinLib
