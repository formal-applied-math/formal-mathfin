/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Pricing.ForwardMeasure
public import MathFin.Pricing.Numeraire
public import MathFin.Probability.Brownian.Girsanov.GirsanovAdaptedTheta
public import MathFin.Probability.Brownian.Wiener.WienerIntegralExpMoment
public import MathFin.Probability.Brownian.Wiener.WienerIntegralIto
public import MathFin.Probability.Brownian.Ito.ItoIntegralProcessGeneral

/-!
# The change-of-numeraire drift rule, one Wiener direction

For two numeraires whose logarithms are Wiener integrals (the Gaussian short-rate world), the
change-of-numeraire drift rule: under the numeraire measure the compensated driver is a Brownian
motion, and the drift of a Wiener-represented rate shifts by its covariance rate with the
log-ratio of the numeraires. This is Bagaria ch. 6, Theorem 6.8 / eq. 6.13, in the one-Wiener-
direction deterministic-kernel form. Read at the bank account against the unit-paying bond, the
rule is a statement about the library's `T`-forward measure
(`hasLaw_forwardMeasure_wienerIntegralLp_stopped`).

## Main definitions

* `truncKernel`: the rate kernel `f` stopped at `u`, its `L²` class on `(0, T]`.

## Main results

* `numeraireMeasure_wienerExp_eq_withDensity` — the numeraire measure of two Wiener-represented
  numeraires is the Doléans/Girsanov measure of their log-ratio kernel.
* `numeraireMeasure_wiener_isBrownianOn` — under that numeraire measure, the compensated driver
  is Brownian on `[0, T]`.
* `hasLaw_numeraireMeasure_wienerIntegralLp` — the drift rule in law form at every horizon.
* `integral_numeraireMeasure_wienerIntegralLp` — the mean form (integrated eq. 6.13).
* `exists_numeraireMeasure_wienerIntegralLp_hnorm` — the normalization hypothesis is
  satisfiable, as a theorem.
* `hasLaw_forwardMeasure_wienerIntegralLp_stopped` — the drift rule under the library's
  `T`-forward measure of a Wiener-represented bank account; the normalization is discharged.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 6, Theorem 6.8
  and eq. 6.13: the printed form of the statement.
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], §28.8: the change of numeraire.

## Tags

change of numéraire, drift shift, numeraire measure, Girsanov theorem, Wiener integral,
forward measure, covariance rate, MSC 91G20, MSC 60H05, JEL G13
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory Real WienerIntegralL2 WienerIntegralIto ItoIntegralCLM
open scoped NNReal ENNReal InnerProductSpace

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : ℝ≥0 → Ω → ℝ}

/-- **The numeraire measure of two Wiener-represented numeraires is the Doléans measure of
the log-ratio kernel.** With reference numeraire `exp(m_A + c_A·∫g_A dB)` and second numeraire
`exp(m_B + c_B·∫g_B dB)` (kernels in `L²((0, T])`), under the numeraire normalization
`E[B_T/A_T] = B₀/A₀` (equivalently `exp(m_B − m_A + ‖hLp‖²/2) = B₀/A₀` with the log-ratio
kernel `hLp = c_B•g_B − c_A•g_A`), the numeraire measure equals the with-density measure of
the exponential Doléans form `exp(∫hLp dB − ‖hLp‖²/2)`: the Girsanov density the compensated
driver is read against. Needs only `A₀ ≠ 0` (the ratio `B₀/A₀` is forced positive by the
normalization). -/
theorem numeraireMeasure_wienerExp_eq_withDensity
    (hW : IsPreBrownianReal W μ) (T : ℝ≥0)
    (m_A m_B c_A c_B : ℝ) (g_A g_B : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))))
    (A₀ : ℝ) (hA₀ : A₀ ≠ 0) (B₀ : ℝ)
    (hnorm : ∫ ω, Real.exp (m_B + c_B * wienerIntegralLp W hW T g_B ω)
          / Real.exp (m_A + c_A * wienerIntegralLp W hW T g_A ω) ∂μ = B₀ / A₀) :
    numeraireMeasure μ (fun ω ↦ Real.exp (m_A + c_A * wienerIntegralLp W hW T g_A ω))
        (fun ω ↦ Real.exp (m_B + c_B * wienerIntegralLp W hW T g_B ω)) A₀ B₀
      = μ.withDensity (fun ω ↦ ENNReal.ofReal
          (Real.exp (wienerIntegralLp W hW T (c_B • g_B - c_A • g_A) ω
            - ‖c_B • g_B - c_A • g_A‖ ^ 2 / 2))) := by
  have hks : c_B • g_B - c_A • g_A = c_B • g_B + (-c_A) • g_A := by
    rw [sub_eq_add_neg, neg_smul]
  set hLp : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))) := c_B • g_B - c_A • g_A with hhLp
  -- the a.e. linearity of the Wiener integral across the kernel combination
  have hlin : ∀ᵐ ω ∂μ, c_B * wienerIntegralLp W hW T g_B ω - c_A * wienerIntegralLp W hW T g_A ω
      = wienerIntegralLp W hW T hLp ω := by
    filter_upwards [wienerIntegralLp_smul_add_smul_ae hW T c_B (-c_A) g_B g_A] with ω h
    rw [hks, h]
    ring
  -- the normalization fixes the constant: `exp (m_B - m_A) * (A₀ / B₀) = exp (-(‖hLp‖²/2))`
  have hnorm' : Real.exp (m_B - m_A) * Real.exp (‖hLp‖ ^ 2 / 2) = B₀ / A₀ := by
    have hdiv : ∀ ω : Ω, Real.exp (m_B + c_B * wienerIntegralLp W hW T g_B ω)
          / Real.exp (m_A + c_A * wienerIntegralLp W hW T g_A ω)
        = Real.exp (m_B - m_A + (c_B * wienerIntegralLp W hW T g_B ω
            - c_A * wienerIntegralLp W hW T g_A ω)) := by
      intro ω
      rw [← Real.exp_sub]
      congr 1
      ring
    have hE : ∫ ω, Real.exp (wienerIntegralLp W hW T hLp ω) ∂μ
        = Real.exp (‖hLp‖ ^ 2 / 2) := by
      simpa using integral_exp_mul_wienerIntegralLp hW T hLp (1 : ℝ)
    have hexp : ∀ᵐ ω ∂μ, Real.exp (m_B - m_A + (c_B * wienerIntegralLp W hW T g_B ω
          - c_A * wienerIntegralLp W hW T g_A ω))
        = Real.exp (m_B - m_A) * Real.exp (wienerIntegralLp W hW T hLp ω) :=
      hlin.mono fun ω hω ↦ by rw [← Real.exp_add, hω]
    rw [← hnorm, integral_congr_ae (ae_of_all _ hdiv), integral_congr_ae hexp,
      integral_const_mul, hE]
  have hB₀ : B₀ ≠ 0 := by
    have h2 : B₀ = A₀ * (Real.exp (m_B - m_A) * Real.exp (‖hLp‖ ^ 2 / 2)) := by
      rw [hnorm']
      field_simp [hA₀]
    rw [h2]
    exact mul_ne_zero hA₀ (mul_ne_zero (Real.exp_pos _).ne' (Real.exp_pos _).ne')
  have hconst : Real.exp (m_B - m_A) * (A₀ / B₀) = Real.exp (-(‖hLp‖ ^ 2 / 2)) := by
    have h2 : B₀ = A₀ * (Real.exp (m_B - m_A) * Real.exp (‖hLp‖ ^ 2 / 2)) := by
      rw [hnorm']
      field_simp [hA₀]
    rw [h2, Real.exp_neg]
    field_simp [hA₀]
  -- the numeraire measure's density is a.e. the Doléans exponential of the log-ratio kernel
  have hdens : (fun ω ↦ ENNReal.ofReal (Real.exp (m_B + c_B * wienerIntegralLp W hW T g_B ω)
          * A₀ / (B₀ * Real.exp (m_A + c_A * wienerIntegralLp W hW T g_A ω))))
      =ᵐ[μ] (fun ω ↦ ENNReal.ofReal
        (Real.exp (wienerIntegralLp W hW T hLp ω - ‖hLp‖ ^ 2 / 2))) := by
    filter_upwards [hlin] with ω hω
    have hsub : (m_B + c_B * wienerIntegralLp W hW T g_B ω)
          - (m_A + c_A * wienerIntegralLp W hW T g_A ω)
        = m_B - m_A + wienerIntegralLp W hW T hLp ω := by
      linear_combination hω
    have hratio : Real.exp (m_B + c_B * wienerIntegralLp W hW T g_B ω)
          / Real.exp (m_A + c_A * wienerIntegralLp W hW T g_A ω)
        = Real.exp (m_B - m_A + wienerIntegralLp W hW T hLp ω) := by
      rw [← Real.exp_sub, hsub]
    have hfull : Real.exp (m_B + c_B * wienerIntegralLp W hW T g_B ω) * A₀
          / (B₀ * Real.exp (m_A + c_A * wienerIntegralLp W hW T g_A ω))
        = Real.exp (m_B - m_A + wienerIntegralLp W hW T hLp ω) * (A₀ / B₀) := by
      have h1 : Real.exp (m_B + c_B * wienerIntegralLp W hW T g_B ω) * A₀
            / (B₀ * Real.exp (m_A + c_A * wienerIntegralLp W hW T g_A ω))
          = (Real.exp (m_B + c_B * wienerIntegralLp W hW T g_B ω)
              / Real.exp (m_A + c_A * wienerIntegralLp W hW T g_A ω)) * (A₀ / B₀) := by
        field_simp [hB₀]
      rw [h1, hratio]
    rw [hfull, Real.exp_add, mul_assoc, mul_left_comm, hconst, ← Real.exp_add,
      sub_eq_add_neg]
  have hmeas : numeraireMeasure μ (fun ω ↦ Real.exp (m_A + c_A * wienerIntegralLp W hW T g_A ω))
      (fun ω ↦ Real.exp (m_B + c_B * wienerIntegralLp W hW T g_B ω)) A₀ B₀
      = μ.withDensity (fun ω ↦ ENNReal.ofReal
        (Real.exp (m_B + c_B * wienerIntegralLp W hW T g_B ω) * A₀
          / (B₀ * Real.exp (m_A + c_A * wienerIntegralLp W hW T g_A ω)))) := rfl
  rw [hmeas]
  exact withDensity_congr_ae hdens


/-- `timeMeasure` and Lebesgue measure agree under the coercion `ℝ≥0 → ℝ`: the time integral of
`(h (s : ℝ))²` over `(0, T]` is the `L²` norm-square of the kernel `h`. -/
private lemma integral_timeMeasure_sq_eq_norm {T : ℝ≥0} {h : ℝ → ℝ}
    (hmem : MemLp h 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)))) :
    ∫ s in Set.Ioc (0 : ℝ≥0) T, (h (s : ℝ)) ^ 2 ∂ItoIntegralL2.timeMeasure
      = ‖MemLp.toLp h hmem‖ ^ 2 := by
  rw [ItoIntegralProcessGeneral.timeMeasure_Ioc_eq_interval,
    intervalIntegral.integral_of_le (show (0 : ℝ) ≤ (T : ℝ) from by exact_mod_cast T.2),
    lp_two_norm_sq]
  have hcongr : ∀ᵐ x ∂(volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))),
      (h (Real.toNNReal x)) ^ 2 = (⇑(MemLp.toLp h hmem) x) ^ 2 := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc,
      hmem.coeFn_toLp] with x hx0 hx
    rw [hx, Real.coe_toNNReal', max_eq_left hx0.1.le]
  exact integral_congr_ae hcongr

/-- A predicate that holds off a `volume.restrict`-null set of kernels holds at the time
coordinate of `trimMeasure`-almost every point: the disagreement set pulled back through
`coe ∘ fst` is predictable-measurable and product-null. -/
private lemma ae_slice_of_null {T : ℝ≥0} (hWmeas : ∀ t, Measurable (W t)) {Q : ℝ → Prop}
    (hDm : MeasurableSet {x : ℝ | ¬ Q x})
    (hD0 : volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)) {x : ℝ | ¬ Q x} = 0) :
    ∀ᵐ p ∂(trimMeasure (μ := μ) T hWmeas), Q (p.1 : ℝ) := by
  have hpre : timeMeasureHorizon T (((↑) : ℝ≥0 → ℝ) ⁻¹' {x : ℝ | ¬ Q x}) = 0 := by
    rw [(measurePreserving_coe_timeMeasureHorizon T).measure_preimage hDm.nullMeasurableSet]
    exact hD0
  set S : Set (ℝ≥0 × Ω) :=
    (((↑) : ℝ≥0 → ℝ) ∘ (Prod.fst : ℝ≥0 × Ω → ℝ≥0)) ⁻¹' {x : ℝ | ¬ Q x} with hSdef
  have hSm : MeasurableSet[(ItoIntegralL2.natFiltration hWmeas).predictable] S :=
    hDm.preimage ((measurable_coe_nnreal_real).comp
      (measurable_fst_predictable (ItoIntegralL2.natFiltration hWmeas)))
  have hSmProd : MeasurableSet S :=
    hDm.preimage ((measurable_coe_nnreal_real).comp measurable_fst)
  have hA0 : trimMeasure (μ := μ) T hWmeas S = 0 := by
    rw [trimMeasure, trim_measurableSet_eq
      (ItoIntegralL2.natFiltration hWmeas).predictable_le_prod hSm,
      Measure.prod_apply hSmProd]
    have hslicemeas : ∀ x : ℝ≥0, μ ((Prod.mk x) ⁻¹' S)
        = (((↑) : ℝ≥0 → ℝ) ⁻¹' {x : ℝ | ¬ Q x}).indicator (fun _ => (1 : ℝ≥0∞)) x := by
      intro x
      by_cases h : x ∈ ((↑) : ℝ≥0 → ℝ) ⁻¹' {y : ℝ | ¬ Q y}
      · have hfull : (Prod.mk x) ⁻¹' S = (Set.univ : Set Ω) := by
          ext ω
          simpa [hSdef, Set.mem_preimage, Function.comp_apply] using h
        rw [hfull, measure_univ]
        exact (Set.indicator_of_mem (f := fun _ : ℝ≥0 => (1 : ℝ≥0∞)) h).symm
      · have hempty : (Prod.mk x) ⁻¹' S = (∅ : Set Ω) := by
          ext ω
          simpa [hSdef, Set.mem_preimage, Function.comp_apply] using h
        rw [hempty, measure_empty]
        exact (Set.indicator_of_notMem (f := fun _ : ℝ≥0 => (1 : ℝ≥0∞)) h).symm
    have hinner : MeasurableSet (((↑) : ℝ≥0 → ℝ) ⁻¹' {x : ℝ | ¬ Q x}) :=
      hDm.preimage measurable_coe_nnreal_real
    simp_rw [hslicemeas]
    rw [lintegral_indicator hinner, lintegral_one, Measure.restrict_apply_univ, hpre]
  refine (ae_iff).mpr ?_
  have hseq : {p : ℝ≥0 × Ω | ¬ Q (p.1 : ℝ)} = S := by
    ext p
    simp only [hSdef, Set.mem_preimage, Function.comp_apply]
    rfl
  rw [hseq]
  exact hA0

/-- The `Lp` realization of the deterministic bounded continuous process `(s, ω) ↦ -h (s : ℝ)` is
the embedded kernel `-h`: the Itô side of the Girsanov density reads the Wiener kernel. -/
private lemma processToLp_eq_detEmbed_neg {T : ℝ≥0} (hWmeas : ∀ t, Measurable (W t))
    {h : ℝ → ℝ} (hcont : Continuous h) {C : ℝ} (hbdd : ∀ x : ℝ, |h x| ≤ C)
    (hmem : MemLp h 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)))) :
    processToLp (μ := μ) T hWmeas (fun t ↦ stronglyMeasurable_const)
        (fun _ ↦ (hcont.comp NNReal.continuous_coe).neg)
        (fun t _ ↦ by simpa using hbdd (t : ℝ))
      = detEmbed (μ := μ) T hWmeas (-(MemLp.toLp h hmem)) := by
  refine Lp.ext ?_
  set D' : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))) :=
    -(MemLp.toLp h hmem) with hD'def
  have hp : ⇑(processToLp (μ := μ) T hWmeas (fun t ↦ stronglyMeasurable_const)
        (fun _ ↦ (hcont.comp NNReal.continuous_coe).neg)
        (fun t _ ↦ by simpa using hbdd (t : ℝ)))
      =ᵐ[trimMeasure (μ := μ) T hWmeas] (fun p ↦ -h (p.1 : ℝ)) :=
    processToLp_coeFn T hWmeas (fun t ↦ stronglyMeasurable_const)
      (fun _ ↦ (hcont.comp NNReal.continuous_coe).neg) (fun t _ ↦ by simpa using hbdd (t : ℝ))
  -- the embedded kernel's coeFn reads back the kernel: `⇑(detEmbed D') p = ⇑D' (p.1 : ℝ)`
  -- up to the trimMeasure-null disagreement of the composed representative
  have hdet : ⇑(detEmbed (μ := μ) T hWmeas D')
      =ᵐ[trimMeasure (μ := μ) T hWmeas] (fun p ↦ ⇑D' (p.1 : ℝ)) := by
    have h1 : ⇑(detEmbed (μ := μ) T hWmeas D')
        =ᵐ[trimMeasure (μ := μ) T hWmeas] (fun p ↦
          ⇑(Lp.compMeasurePreservingₗᵢ ℝ ((↑) : ℝ≥0 → ℝ)
            (measurePreserving_coe_timeMeasureHorizon T) D') (p.1 : ℝ≥0)) :=
      Lp.coeFn_compMeasurePreserving _ (measurePreserving_fst_trimMeasure (μ := μ) T hWmeas)
    -- the composed representative reads `⇑D'` off the kernel a.e. on the time axis
    have hBm : MeasurableSet {s : ℝ≥0 |
        ¬(⇑(Lp.compMeasurePreservingₗᵢ ℝ ((↑) : ℝ≥0 → ℝ)
              (measurePreserving_coe_timeMeasureHorizon T) D') (s : ℝ≥0)
            = ⇑D' ((s : ℝ≥0) : ℝ))} :=
      measurableSet_eq_fun
        (Lp.stronglyMeasurable (Lp.compMeasurePreservingₗᵢ ℝ ((↑) : ℝ≥0 → ℝ)
          (measurePreserving_coe_timeMeasureHorizon T) D')).measurable
        ((Lp.stronglyMeasurable D').measurable.comp
          measurable_coe_nnreal_real) |>.compl
    have hB0 : timeMeasureHorizon T {s : ℝ≥0 |
        ¬(⇑(Lp.compMeasurePreservingₗᵢ ℝ ((↑) : ℝ≥0 → ℝ)
              (measurePreserving_coe_timeMeasureHorizon T) D') (s : ℝ≥0)
            = ⇑D' ((s : ℝ≥0) : ℝ))} = 0 :=
      (ae_iff).mp (Lp.coeFn_compMeasurePreserving D'
        (measurePreserving_coe_timeMeasureHorizon T))
    have hDpm : MeasurableSet {x : ℝ | ¬(⇑(Lp.compMeasurePreservingₗᵢ ℝ ((↑) : ℝ≥0 → ℝ)
              (measurePreserving_coe_timeMeasureHorizon T) D') (Real.toNNReal x)
            = ⇑D' ((Real.toNNReal x : ℝ)))} := hBm.preimage (Measurable.real_toNNReal measurable_id)
    have hd0 : volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))
        {x : ℝ | ¬(⇑(Lp.compMeasurePreservingₗᵢ ℝ ((↑) : ℝ≥0 → ℝ)
              (measurePreserving_coe_timeMeasureHorizon T) D') (Real.toNNReal x)
            = ⇑D' ((Real.toNNReal x : ℝ)))} = 0 := by
      have hsub : {x : ℝ | ¬(⇑(Lp.compMeasurePreservingₗᵢ ℝ ((↑) : ℝ≥0 → ℝ)
              (measurePreserving_coe_timeMeasureHorizon T) D') (Real.toNNReal x)
            = ⇑D' ((Real.toNNReal x : ℝ)))} ∩ Set.Ioc (0 : ℝ) (T : ℝ)
          ⊆ ((Real.toNNReal) ⁻¹' {s : ℝ≥0 |
              ¬(⇑(Lp.compMeasurePreservingₗᵢ ℝ ((↑) : ℝ≥0 → ℝ)
                    (measurePreserving_coe_timeMeasureHorizon T) D') (s : ℝ≥0)
                  = ⇑D' ((s : ℝ≥0) : ℝ))}) := by
        intro x hx
        obtain ⟨hx1, hx2⟩ := hx
        simp only [Set.mem_ofPred_eq, Set.mem_preimage] at hx1 ⊢
        have hx0 : (0 : ℝ) ≤ x := hx2.1.le
        rw [Real.toNNReal_of_nonneg hx0] at hx1 ⊢
        exact hx1
      rw [Measure.restrict_apply hDpm]
      refine measure_mono_null (fun x hx => Set.mem_inter (hsub hx) hx.2) ?_
      have h2 : volume ((Real.toNNReal ⁻¹' {s : ℝ≥0 |
              ¬(⇑(Lp.compMeasurePreservingₗᵢ ℝ ((↑) : ℝ≥0 → ℝ)
                    (measurePreserving_coe_timeMeasureHorizon T) D') (s : ℝ≥0)
                  = ⇑D' ((s : ℝ≥0) : ℝ))}) ∩ Set.Ioc (0 : ℝ) (T : ℝ)) = 0 := by
        have htp : MeasurableSet (Real.toNNReal ⁻¹' {s : ℝ≥0 |
              ¬(⇑(Lp.compMeasurePreservingₗᵢ ℝ ((↑) : ℝ≥0 → ℝ)
                    (measurePreserving_coe_timeMeasureHorizon T) D') (s : ℝ≥0)
                  = ⇑D' ((s : ℝ≥0) : ℝ))}) := by
          exact hBm.preimage (Measurable.real_toNNReal measurable_id)
        rw [← Measure.restrict_apply htp,
          ← (measurePreserving_coe_timeMeasureHorizon T).measure_preimage
            htp.nullMeasurableSet]
        simpa [Real.toNNReal_coe] using hB0
      exact h2
    have h4 := ae_slice_of_null (μ := μ) hWmeas hDpm hd0
    filter_upwards [h1, h4] with p h1' h4'
    rw [h1']
    rw [Real.toNNReal_coe] at h4'
    exact h4'
  -- the kernel and its negation read off the coeFn a.e., transported to the time coordinate
  have hs : ∀ᵐ p ∂(trimMeasure (μ := μ) T hWmeas),
      ⇑(MemLp.toLp h hmem) (p.1 : ℝ) = h (p.1 : ℝ) := by
    refine ae_slice_of_null hWmeas
      (measurableSet_eq_fun (Lp.stronglyMeasurable (MemLp.toLp h hmem)).measurable
        hcont.measurable |>.compl) ?_
    exact (ae_iff).mp hmem.coeFn_toLp
  have hsneg : ∀ᵐ p ∂(trimMeasure (μ := μ) T hWmeas),
      ⇑D' (p.1 : ℝ) = -h (p.1 : ℝ) := by
    refine ae_slice_of_null hWmeas
      (measurableSet_eq_fun (Lp.stronglyMeasurable D').measurable
        hcont.measurable.neg |>.compl) ?_
    have hneg : ⇑(MemLp.toLp (fun x : ℝ ↦ -h x) hmem.neg)
        =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))] (fun x : ℝ ↦ -h x) := hmem.neg.coeFn_toLp
    rw [hD'def, ← MemLp.toLp_neg]
    exact (ae_iff).mp hneg
  filter_upwards [hp, hdet, hsneg] with p h1 h2 h3
  rw [h1, h2, h3]

/-- **The change-of-numeraire drift rule: the compensated driver is Brownian.** Under the
numeraire measure of two Wiener-represented numeraires (the log-ratio kernel
`h = c_B g_B - c_A g_A` under the numeraire normalization), the compensated driver
`B_u - ∫_0^u h` (the library's `BthetaCont W θ` at the deterministic `θ = -h`, i.e.
`W_u + ∫_0^u θ`) is Brownian on `[0, T]`: zero start, `N(0, t - s)` increments, independent
increments. This is the Girsanov step of Bagaria ch. 6, Theorem 6.8: `W^B = W^A - ∫ν` is a
Brownian motion under `Q^B`, with `ν = h` the Wiener coefficient of `ln (B/A)`. The Girsanov
horizon is `[0, T]`; the density lives at `T`, and past `T` the statement is not made. -/
theorem numeraireMeasure_wiener_isBrownianOn
    (hW : IsPreBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t)) (T : ℝ≥0)
    (m_A m_B c_A c_B : ℝ) (g_A g_B : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))))
    (A₀ : ℝ) (hA₀ : A₀ ≠ 0) (B₀ : ℝ)
    (hnorm : ∫ ω, Real.exp (m_B + c_B * wienerIntegralLp W hW T g_B ω)
          / Real.exp (m_A + c_A * wienerIntegralLp W hW T g_A ω) ∂μ = B₀ / A₀)
    (h : ℝ → ℝ) (hcont : Continuous h) {C : ℝ} (hbdd : ∀ x : ℝ, |h x| ≤ C)
    (hmem : MemLp h 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))))
    (hkernel : c_B • g_B - c_A • g_A = MemLp.toLp h hmem) :
    IsBrownianOn
      (numeraireMeasure μ (fun ω ↦ Real.exp (m_A + c_A * wienerIntegralLp W hW T g_A ω))
        (fun ω ↦ Real.exp (m_B + c_B * wienerIntegralLp W hW T g_B ω)) A₀ B₀) T
      (BthetaCont W (fun (s : ℝ≥0) (_ : Ω) ↦ -h (s : ℝ))) := by
  rw [numeraireMeasure_wienerExp_eq_withDensity hW T m_A m_B c_A c_B g_A g_B A₀ hA₀ B₀ hnorm,
    hkernel]
  set θ : ℝ≥0 → Ω → ℝ := fun (s : ℝ≥0) (_ : Ω) ↦ -h (s : ℝ) with hθdef
  have hBrown := Btheta_isBrownianOn_adapted (μ := μ) (θ := θ) hW hWmeas
    (fun t ↦ stronglyMeasurable_const)
    (fun _ ↦ (hcont.comp NNReal.continuous_coe).neg)
    (fun t _ ↦ by simp only [hθdef, abs_neg]; exact hbdd (t : ℝ)) T
  -- the Girsanov density is a.e. the Wiener-form Doléans exponential of the kernel
  have hP := processToLp_eq_detEmbed_neg (μ := μ) hWmeas hcont hbdd hmem
  have hbridge := wienerIntegralLp_eq_itoIntegralCLM hW T hWmeas
  have hsmul := wienerIntegralLp_smul_ae hW T (-1) (MemLp.toLp h hmem)
  have hint : ∀ ω : Ω, ∫ s in Set.Ioc (0 : ℝ≥0) T, (θ s ω) ^ 2
        ∂ItoIntegralL2.timeMeasure
      = ‖MemLp.toLp h hmem‖ ^ 2 := by
    intro ω
    have hEq : ∀ s : ℝ≥0, (θ s ω) ^ 2 = (h (s : ℝ)) ^ 2 := by
      intro s
      simp only [hθdef]
      ring
    rw [integral_congr_ae (ae_of_all _ hEq)]
    exact integral_timeMeasure_sq_eq_norm hmem
  have hito : (itoIntCont hW hWmeas (θ := θ) (fun t ↦ stronglyMeasurable_const)
        (fun _ ↦ (hcont.comp NNReal.continuous_coe).neg)
        (fun t _ ↦ by simp only [hθdef, abs_neg]; exact hbdd (t : ℝ)) T)
      =ᵐ[μ] (fun ω ↦ -wienerIntegralLp W hW T (MemLp.toLp h hmem) ω) := by
    have h1 : ⇑(itoIntegralCLM hW T hWmeas (processToLp (μ := μ) (σ := θ) T hWmeas
          (fun t ↦ stronglyMeasurable_const) (fun _ ↦ (hcont.comp NNReal.continuous_coe).neg)
          (fun t _ ↦ by simp only [hθdef, abs_neg]; exact hbdd (t : ℝ))))
        = ⇑((itoIntegralCLM hW T hWmeas).comp
            (detEmbed (μ := μ) T hWmeas).toContinuousLinearMap)
          (-(MemLp.toLp h hmem)) := by
      rw [hP]
      rfl
    have h2f : wienerIntegralLp W hW T (-(MemLp.toLp h hmem))
        = ⇑((itoIntegralCLM hW T hWmeas).comp
            (detEmbed (μ := μ) T hWmeas).toContinuousLinearMap)
          (-(MemLp.toLp h hmem)) :=
      DFunLike.congr_fun hbridge (-(MemLp.toLp h hmem))
    filter_upwards [hsmul] with ω h2'
    have h2ω : wienerIntegralLp W hW T (-(MemLp.toLp h hmem)) ω
        = ⇑((itoIntegralCLM hW T hWmeas).comp
            (detEmbed (μ := μ) T hWmeas).toContinuousLinearMap)
          (-(MemLp.toLp h hmem)) ω := by
      rw [h2f]
    simp only [itoIntCont]
    rw [congrFun h1 ω, ← h2ω, ← neg_one_smul ℝ (MemLp.toLp h hmem), h2', neg_one_mul]
  have hZ : (fun ω ↦ ENNReal.ofReal (contDoleansExp
        (itoIntCont hW hWmeas (θ := θ) (fun t ↦ stronglyMeasurable_const)
          (fun _ ↦ (hcont.comp NNReal.continuous_coe).neg)
          (fun t _ ↦ by simp only [hθdef, abs_neg]; exact hbdd (t : ℝ)) T) θ T ω))
      =ᵐ[μ] (fun ω ↦ ENNReal.ofReal (Real.exp
        (wienerIntegralLp W hW T (MemLp.toLp h hmem) ω - ‖MemLp.toLp h hmem‖ ^ 2 / 2))) := by
    filter_upwards [hito] with ω hω
    simp only [contDoleansExp]
    rw [hω, neg_neg, hint ω]
    congr 2
    ring
  rw [withDensity_congr_ae hZ] at hBrown
  exact hBrown

/-- The rate kernel `f` stopped at `u`: the `L²` class on `(0, T]` of `f · 𝟙_{(0, u]}`. Its
Wiener integral is the rate's position at time `u`. -/
noncomputable def truncKernel (u : ℝ≥0) (T : ℝ≥0)
    (f : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)))) :
    Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))) :=
  MemLp.toLp (Set.indicator (Set.Ioc (0 : ℝ) (u : ℝ)) ⇑f)
    ((eLpNorm_indicator_le (⇑f) (MeasurableSet.nullMeasurableSet measurableSet_Ioc)).trans_lt
      (Lp.eLpNorm_lt_top f))

/-- **The normalization hypothesis of the drift rule is satisfiable, as a theorem.** For any
base measure with pre-Brownian driver, horizon, kernels and positive `A₀`, there is a `B₀ > 0`
(the Gaussian moment of the log-ratio kernel) for which the numeraire normalization
`∫ B_T/A_T = B₀/A₀` of `hasLaw_numeraireMeasure_wienerIntegralLp` holds — the drift rule's
joint hypotheses are witnessed by construction, not by prose. -/
theorem exists_numeraireMeasure_wienerIntegralLp_hnorm
    (hW : IsPreBrownianReal W μ) (T : ℝ≥0)
    (m_A m_B c_A c_B : ℝ) (g_A g_B : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))))
    (A₀ : ℝ) (hA₀ : 0 < A₀) :
    ∃ B₀ : ℝ, 0 < B₀ ∧ (∫ ω, Real.exp (m_B + c_B * wienerIntegralLp W hW T g_B ω)
          / Real.exp (m_A + c_A * wienerIntegralLp W hW T g_A ω) ∂μ = B₀ / A₀) := by
  refine ⟨A₀ * Real.exp (m_B - m_A + ‖c_B • g_B - c_A • g_A‖ ^ 2 / 2), by positivity, ?_⟩
  have hlin : ∀ᵐ ω ∂μ, wienerIntegralLp W hW T (c_B • g_B - c_A • g_A) ω
      = c_B * wienerIntegralLp W hW T g_B ω - c_A * wienerIntegralLp W hW T g_A ω := by
    filter_upwards [wienerIntegralLp_smul_add_smul_ae hW T c_B (-c_A) g_B g_A] with ω hω
    rw [show (c_B • g_B - c_A • g_A) = c_B • g_B + (-c_A) • g_A from by
      rw [sub_eq_add_neg, neg_smul], hω]
    ring
  have hcongr : ∫ ω, Real.exp (m_B + c_B * wienerIntegralLp W hW T g_B ω)
        / Real.exp (m_A + c_A * wienerIntegralLp W hW T g_A ω) ∂μ
      = Real.exp (m_B - m_A)
          * ∫ ω, Real.exp (wienerIntegralLp W hW T (c_B • g_B - c_A • g_A) ω) ∂μ := by
    have hpt : ∀ᵐ ω ∂μ, Real.exp (m_B + c_B * wienerIntegralLp W hW T g_B ω)
          / Real.exp (m_A + c_A * wienerIntegralLp W hW T g_A ω)
        = Real.exp (m_B - m_A)
            * Real.exp (wienerIntegralLp W hW T (c_B • g_B - c_A • g_A) ω) := by
      filter_upwards [hlin] with ω hω
      rw [hω, ← Real.exp_sub, ← Real.exp_add]
      congr 1
      ring
    rw [integral_congr_ae hpt, integral_const_mul]
  have hE : ∫ ω, Real.exp (wienerIntegralLp W hW T (c_B • g_B - c_A • g_A) ω) ∂μ
      = Real.exp (‖c_B • g_B - c_A • g_A‖ ^ 2 / 2) := by
    simpa using integral_exp_mul_wienerIntegralLp hW T (c_B • g_B - c_A • g_A) (1 : ℝ)
  rw [hcongr, hE]
  field_simp
  rw [← Real.exp_add]
  congr 1
  ring

/-- **The change-of-numeraire drift rule in law form, one Wiener direction.** Under the numeraire
measure of two Wiener-represented numeraires (the log-ratio kernel `h = c_B g_B - c_A g_A`, the
numeraire normalization as in `numeraireMeasure_wienerExp_eq_withDensity`), a Wiener-represented
rate `x₀ + d·∫_0^u f dB` (its kernel stopped at `u`) is Gaussian under `Q^B` with its mean shifted
by the accumulated covariance rate with the log-ratio, `d·⟪f stopped at u, h⟫ = d·∫_0^u f h`, and
its variance unchanged, `d²·∫_0^u f²`:

  `drift_B(X)(u) = drift_A(X)(u) + ∫_0^u d⟨X, ln (B/A)⟩`,

the integrated form of Bagaria ch. 6, Theorem 6.8 / eq. 6.13. At `u = T` with the bond as the
second numeraire the setting overlaps `hasLaw_forwardMeasure_wienerIntegralLp`
(`Pricing/WienerIntegralForwardMeasure`), whose shift `-c₁ c₂ ⟪f, g⟫` is the corresponding
one-time quantity; the two statements hold simultaneously in that overlap (the prior law there
is hypothesized, so neither statement subsumes the other). The bond-numeraire case, written on
the library's `forwardMeasure` and with the normalization discharged, is
`hasLaw_forwardMeasure_wienerIntegralLp_stopped`. The constant-kernel case corresponds to the
constant-`λ` Girsanov law `wienerIntegralLp_hasLaw_girsanov`
(`Probability/Brownian/Girsanov/WienerIntegralGirsanov`); that law is not derived from this
statement here. The normalization hypothesis is satisfiable
(`exists_numeraireMeasure_wienerIntegralLp_hnorm`). The kernels are deterministic and the
driver is a single pre-Brownian motion; the general Itô-process form with adapted coefficients
is not derived. -/
theorem hasLaw_numeraireMeasure_wienerIntegralLp
    (hW : IsPreBrownianReal W μ) (T : ℝ≥0)
    (m_A m_B c_A c_B : ℝ) (g_A g_B : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))))
    (A₀ : ℝ) (hA₀ : 0 < A₀) (B₀ : ℝ) (hB₀ : 0 < B₀)
    (hnorm : ∫ ω, Real.exp (m_B + c_B * wienerIntegralLp W hW T g_B ω)
          / Real.exp (m_A + c_A * wienerIntegralLp W hW T g_A ω) ∂μ = B₀ / A₀)
    (x₀ d : ℝ) (f : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)))) (u : ℝ≥0) :
    HasLaw (fun ω ↦ x₀ + d * wienerIntegralLp W hW T (truncKernel u T f) ω)
      (gaussianReal (x₀
          + d * ⟪truncKernel u T f, c_B • g_B - c_A • g_A⟫_ℝ)
        ((d ^ 2 * ‖truncKernel u T f‖ ^ 2).toNNReal))
      (numeraireMeasure μ (fun ω ↦ Real.exp (m_A + c_A * wienerIntegralLp W hW T g_A ω))
        (fun ω ↦ Real.exp (m_B + c_B * wienerIntegralLp W hW T g_B ω)) A₀ B₀) := by
  rw [numeraireMeasure_wienerExp_eq_withDensity hW T m_A m_B c_A c_B g_A g_B A₀ hA₀.ne'
    B₀ hnorm]
  set hLp : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))) := c_B • g_B - c_A • g_A with hhLp
  set fU : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))) := truncKernel u T f with hfU
  have hlin : ∀ᵐ ω ∂μ, wienerIntegralLp W hW T hLp ω
      = c_B * wienerIntegralLp W hW T g_B ω - c_A * wienerIntegralLp W hW T g_A ω :=
    (wienerIntegralLp_smul_add_smul_ae hW T c_B (-c_A) g_B g_A).mono fun ω hω ↦ by
      rw [hhLp, show (c_B • g_B - c_A • g_A) = c_B • g_B + (-c_A) • g_A from by
        rw [sub_eq_add_neg, neg_smul], hω, sub_eq_add_neg, neg_mul]
  have hZm : AEMeasurable (fun ω ↦ Real.exp
      (wienerIntegralLp W hW T hLp ω - ‖hLp‖ ^ 2 / 2)) μ := by
    have := (Lp.aestronglyMeasurable (wienerIntegralLp W hW T hLp)).aemeasurable
    fun_prop
  have hQprob : IsProbabilityMeasure (μ.withDensity (fun ω ↦ ENNReal.ofReal
      (Real.exp (wienerIntegralLp W hW T hLp ω - ‖hLp‖ ^ 2 / 2)))) := by
    rw [← numeraireMeasure_wienerExp_eq_withDensity hW T m_A m_B c_A c_B g_A g_B A₀ hA₀.ne'
      B₀ hnorm]
    have hinteg : Integrable (fun ω ↦ Real.exp (m_B + c_B * wienerIntegralLp W hW T g_B ω)
          / Real.exp (m_A + c_A * wienerIntegralLp W hW T g_A ω)) μ := by
      have hstep1 : (fun ω ↦ Real.exp (m_B + c_B * wienerIntegralLp W hW T g_B ω)
            / Real.exp (m_A + c_A * wienerIntegralLp W hW T g_A ω))
          =ᵐ[μ] (fun x ↦ Real.exp (m_B - m_A)
            * Real.exp (1 * wienerIntegralLp W hW T hLp x)) :=
        hlin.mono fun ω hω ↦ by
          change Real.exp (m_B + c_B * wienerIntegralLp W hW T g_B ω)
              / Real.exp (m_A + c_A * wienerIntegralLp W hW T g_A ω)
            = Real.exp (m_B - m_A) * Real.exp (1 * wienerIntegralLp W hW T hLp ω)
          rw [hω, ← Real.exp_add, ← Real.exp_sub]
          congr 1
          ring
      refine (((wienerIntegralLp_hasLaw_gaussian hW T hLp).integrable_fun_comp
        (integrable_exp_mul_gaussianReal (1 : ℝ))).const_mul
          (Real.exp (m_B - m_A))).congr hstep1.symm
    have hmart : ∫ ω, Real.exp (m_B + c_B * wienerIntegralLp W hW T g_B ω)
          / Real.exp (m_A + c_A * wienerIntegralLp W hW T g_A ω) ∂μ = B₀ / A₀ := hnorm
    exact numeraireMeasure_isProbabilityMeasure (fun ω ↦ Real.exp_pos _)
      (fun ω ↦ Real.exp_pos _) hA₀ hB₀ hinteg hmart
  have hae : AEMeasurable (fun ω ↦ x₀ + d * wienerIntegralLp W hW T fU ω)
      (μ.withDensity (fun ω ↦ ENNReal.ofReal (Real.exp
        (wienerIntegralLp W hW T hLp ω - ‖hLp‖ ^ 2 / 2)))) :=
    (((Lp.aestronglyMeasurable (wienerIntegralLp W hW T fU)).aemeasurable.const_mul d).const_add
      x₀).mono_ac (withDensity_absolutelyContinuous μ _)
  refine ⟨hae, (measure_eq_of_mgf_id_eq integrable_exp_mul_gaussianReal ?_).symm⟩
  have hcoe : ((d ^ 2 * ‖fU‖ ^ 2).toNNReal : ℝ) = d ^ 2 * ‖fU‖ ^ 2 := by
    rw [Real.coe_toNNReal', max_eq_left (by positivity)]
  rw [mgf_id_gaussianReal, mgf_id_map hae, hcoe]
  funext t
  simp only [mgf]
  rw [integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
    rw [show t * (x₀ + d * wienerIntegralLp W hW T fU ω)
        = t * x₀ + t * d * wienerIntegralLp W hW T fU ω from by ring])]
  rw [integral_withDensity_eq_integral_toReal_smul₀ hZm.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hpt : (fun ω ↦ (ENNReal.ofReal (Real.exp (wienerIntegralLp W hW T hLp ω
          - ‖hLp‖ ^ 2 / 2))).toReal • Real.exp (t * x₀ + t * d * wienerIntegralLp W hW T fU ω))
      =ᵐ[μ] fun ω ↦ Real.exp (t * x₀ - ‖hLp‖ ^ 2 / 2)
          * Real.exp (t * d * wienerIntegralLp W hW T fU ω + wienerIntegralLp W hW T hLp ω) := by
    have hpt0 : ∀ ω : Ω,
        (ENNReal.ofReal (Real.exp (wienerIntegralLp W hW T hLp ω
          - ‖hLp‖ ^ 2 / 2))).toReal • Real.exp (t * x₀ + t * d * wienerIntegralLp W hW T fU ω)
          = Real.exp (t * x₀ - ‖hLp‖ ^ 2 / 2)
            * Real.exp (t * d * wienerIntegralLp W hW T fU ω + wienerIntegralLp W hW T hLp ω) := by
      intro ω
      rw [ENNReal.toReal_ofReal (show 0 ≤ Real.exp (wienerIntegralLp W hW T hLp ω
          - ‖hLp‖ ^ 2 / 2) from by positivity), smul_eq_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    exact Filter.Eventually.of_forall hpt0
  rw [integral_congr_ae hpt, integral_const_mul,
    integral_congr_ae ((wienerIntegralLp_smul_add_smul_ae hW T (t * d) 1 fU hLp).mono
      fun ω hω ↦ by
        rw [← one_mul (wienerIntegralLp W hW T hLp ω), hω.symm]),
    one_smul ℝ hLp]
  have hEmul : ∫ ω, Real.exp (wienerIntegralLp W hW T ((t * d) • fU + hLp) ω) ∂μ
      = Real.exp (‖(t * d) • fU + hLp‖ ^ 2 / 2) := by
    simpa using integral_exp_mul_wienerIntegralLp hW T ((t * d) • fU + hLp) (1 : ℝ)
  have hnorm2 : ‖(t * d) • fU + hLp‖ ^ 2
      = (t * d) ^ 2 * ‖fU‖ ^ 2 + 2 * (t * d) * ⟪fU, hLp⟫_ℝ + ‖hLp‖ ^ 2 := by
    have h0 := norm_smul_add_smul_sq_real (t * d) (1 : ℝ) fU hLp
    rw [one_smul ℝ hLp, mul_one, one_pow, one_mul] at h0
    exact h0
  rw [hEmul, hnorm2, ← Real.exp_add]
  congr 1
  ring

/-- **The drift rule in mean form.** The mean of the stopped Wiener integral under the numeraire
measure is its accumulated covariance rate with the log-ratio kernel:
`E^{Q^B}[∫_0^u f dB] = ⟪f stopped at u, h⟫`: the integrated drift shift `d⟨X, ln (B/A)⟩/dt` of
Bagaria ch. 6, eq. 6.13. The same shift under the library's `T`-forward measure, with the
normalization discharged, is `hasLaw_forwardMeasure_wienerIntegralLp_stopped`. -/
theorem integral_numeraireMeasure_wienerIntegralLp
    (hW : IsPreBrownianReal W μ) (T : ℝ≥0)
    (m_A m_B c_A c_B : ℝ) (g_A g_B : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))))
    (A₀ : ℝ) (hA₀ : 0 < A₀) (B₀ : ℝ) (hB₀ : 0 < B₀)
    (hnorm : ∫ ω, Real.exp (m_B + c_B * wienerIntegralLp W hW T g_B ω)
          / Real.exp (m_A + c_A * wienerIntegralLp W hW T g_A ω) ∂μ = B₀ / A₀)
    (f : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)))) (u : ℝ≥0) :
    ∫ ω, wienerIntegralLp W hW T (truncKernel u T f) ω
        ∂(numeraireMeasure μ (fun ω ↦ Real.exp (m_A + c_A * wienerIntegralLp W hW T g_A ω))
          (fun ω ↦ Real.exp (m_B + c_B * wienerIntegralLp W hW T g_B ω)) A₀ B₀)
      = ⟪truncKernel u T f, c_B • g_B - c_A • g_A⟫_ℝ := by
  have hcongr4 : ∀ᵐ ω ∂(numeraireMeasure μ (fun ω ↦ Real.exp (m_A + c_A * wienerIntegralLp W
        hW T g_A ω)) (fun ω ↦ Real.exp (m_B + c_B * wienerIntegralLp W hW T g_B ω)) A₀ B₀),
      wienerIntegralLp W hW T (truncKernel u T f) ω
        = 0 + 1 * wienerIntegralLp W hW T (truncKernel u T f) ω :=
    Filter.Eventually.of_forall fun ω ↦ by rw [zero_add, one_mul]
  rw [integral_congr_ae hcongr4, (hasLaw_numeraireMeasure_wienerIntegralLp hW T m_A m_B c_A c_B
    g_A g_B A₀ hA₀ B₀ hB₀ hnorm 0 1 f u).integral_eq, integral_id_gaussianReal,
    zero_add, one_mul]

/-- **The drift rule under the library's forward measure.** For the bank account
`exp(m_A + c_A·∫₀ᵀ g_A dB)` of a Wiener-represented cumulative rate, the `T`-forward measure
`forwardMeasure μ B` is the numeraire measure of the unit-paying bond against the account, so
here the drift rule carries no normalization hypothesis: the discount factor `1/B_T` is
integrable, and the normalization is the bond price `E[1/B_T]`. Under `Q^T`, a
Wiener-represented rate `x₀ + d·∫₀^u f dB` stopped at `u` is Gaussian with mean
`x₀ − d·c_A·⟪f stopped at u, g_A⟫` and variance `d²·∫₀^u f²`: the mean shifts by minus `d`
times the covariance rate of the rate with the account's exponent
`∫₀ᵀ r = m_A + c_A·∫g_A dB`. For a rate whose law under `μ` is hypothesized instead, the
one-time shift `-c₁c₂⟪f, g⟫` is `hasLaw_forwardMeasure_wienerIntegralLp`
(`Pricing/WienerIntegralForwardMeasure`). -/
theorem hasLaw_forwardMeasure_wienerIntegralLp_stopped
    (hW : IsPreBrownianReal W μ) (T : ℝ≥0) (m_A c_A : ℝ)
    (g_A f : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)))) (x₀ d : ℝ) (u : ℝ≥0) :
    HasLaw (fun ω ↦ x₀ + d * wienerIntegralLp W hW T (truncKernel u T f) ω)
      (gaussianReal (x₀ - d * c_A * ⟪truncKernel u T f, g_A⟫_ℝ)
        ((d ^ 2 * ‖truncKernel u T f‖ ^ 2).toNNReal))
      (forwardMeasure μ fun ω ↦ Real.exp (m_A + c_A * wienerIntegralLp W hW T g_A ω)) := by
  obtain ⟨B₀, hB₀, hB₀eq⟩ :=
    exists_numeraireMeasure_wienerIntegralLp_hnorm hW T m_A 0 c_A 0 g_A g_A 1 one_pos
  have hP0 : (∫ ω, 1 / Real.exp (m_A + c_A * wienerIntegralLp W hW T g_A ω) ∂μ) = B₀ := by
    simpa only [zero_mul, add_zero, Real.exp_zero, one_div, div_one] using hB₀eq
  have hlaw := hasLaw_numeraireMeasure_wienerIntegralLp hW T m_A 0 c_A 0 g_A g_A 1 one_pos B₀ hB₀
    hB₀eq x₀ d f u
  have hNT : (fun ω ↦ Real.exp (0 + 0 * wienerIntegralLp W hW T g_A ω)) = fun _ ↦ (1 : ℝ) :=
    funext fun _ ↦ by simp
  rw [hNT] at hlaw
  have hfm : (forwardMeasure μ fun ω ↦ Real.exp (m_A + c_A * wienerIntegralLp W hW T g_A ω))
      = numeraireMeasure μ (fun ω ↦ Real.exp (m_A + c_A * wienerIntegralLp W hW T g_A ω))
          (fun _ ↦ (1 : ℝ)) 1 B₀ :=
    congrArg (numeraireMeasure μ (fun ω ↦ Real.exp (m_A + c_A * wienerIntegralLp W hW T g_A ω))
      (fun _ ↦ (1 : ℝ)) 1) hP0
  have hmean : x₀ + d * ⟪truncKernel u T f, (0 : ℝ) • g_A - c_A • g_A⟫_ℝ
      = x₀ - d * c_A * ⟪truncKernel u T f, g_A⟫_ℝ := by
    rw [zero_smul, zero_sub, inner_neg_right, real_inner_smul_right]
    ring
  rw [hfm, ← hmean]
  exact hlaw

end MathFin
