/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFin.Pricing.ForwardMeasure
public import MathFin.Pricing.Numeraire
public import MathFin.Probability.Brownian.Girsanov.GirsanovAdaptedTheta
public import MathFin.Probability.Brownian.Wiener.WienerIntegralExpMoment
public import MathFin.Probability.Brownian.Wiener.WienerIntegralFiltration
public import MathFin.Probability.Brownian.Wiener.WienerIntegralIto
public import MathFin.Probability.Brownian.Wiener.WienerMeasurablePath
public import MathFin.Probability.Brownian.Ito.ItoIntegralProcessGeneral

/-!
# The change-of-numeraire drift rule, one Wiener direction

For two numeraires whose logarithms are Wiener integrals (the Gaussian short-rate world), the
change-of-numeraire drift rule: under the numeraire measure the compensated driver is Brownian
on the horizon for a bounded continuous log-ratio kernel, and the mean of a Wiener-represented
rate picks up its accumulated covariance with the log-ratio of the numeraires. This is Bagaria
ch. 6, Theorem 6.8 / eq. 6.13, integrated over time and taken in the one-Wiener-direction
deterministic-kernel form. Read at the bank account against the unit-paying bond, the rule is
a statement about the library's `T`-forward measure
(`hasLaw_forwardMeasure_wienerIntegralLp_stopped`).

## Main definitions

* `wienerNumeraireB0`: the second numéraire's initial value, fixed by the numéraire
  normalization (`integral_wienerNumeraireB0` states the normalization it satisfies), so the
  drift-rule theorems carry no normalization hypothesis and no free `B₀`.
* `stoppedKernel`: the rate kernel `f` stopped at `u`, as a continuous linear endomorphism of
  the `L²` class on `(0, T]` (`stoppedKernel_self`: stopping at the horizon changes nothing;
  `inner_stoppedKernel_eq_inner_kernelRestrict`: stopping and pairing on `(0, T]` is
  restricting to `(0, u]` and pairing there).

## Main results

* `numeraireMeasure_wienerExp_eq_withDensity` — the numeraire measure of two Wiener-represented
  numeraires is the Doléans/Girsanov measure of their log-ratio kernel.
* `numeraireMeasure_wiener_isBrownianOn` — under that numeraire measure, the compensated driver
  is Brownian on `[0, T]` for a bounded continuous log-ratio kernel; the driver enters through
  the measurable-path bundle `IsMeasurablePathPreBrownian`; path continuity is not stated.
* `hasLaw_numeraireMeasure_wienerIntegralLp` — the drift rule in law form at every horizon.
* `integral_numeraireMeasure_wienerIntegralLp` — the mean form (integrated eq. 6.13).
* `hasLaw_forwardMeasure_wienerIntegralLp_stopped` — the drift rule under the library's
  `T`-forward measure of a Wiener-represented bank account; the normalization is discharged.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 6, Theorem 6.8
  and eq. 6.13: the printed form of the statement.
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], §28.8: the change of numeraire.
* [van Winden, *BrownianMotion*][BrownianMotionLean]: the pre-Brownian driver classes the
  Wiener integral constructions consume.

## Tags

change of numéraire, drift shift, numeraire measure, Girsanov theorem, Wiener integral,
forward measure, covariance rate, MSC 91G20, MSC 60H05, JEL G13
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory Real WienerIntegralL2 WienerIntegralIto ItoIntegralCLM
open scoped NNReal ENNReal InnerProductSpace
open FilteredIto.CommonPredictable

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
/-- The Wiener integral of the log-ratio kernel `c_B•g_B − c_A•g_A` is the difference of the
two numeraires' Wiener integrals, almost surely. -/
private lemma wienerIntegralLp_logRatio (hW : IsPreBrownianReal W μ) (T : ℝ≥0) (c_A c_B : ℝ)
    (g_A g_B : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)))) :
    ∀ᵐ ω ∂μ, wienerIntegralLp W hW T (c_B • g_B - c_A • g_A) ω
      = c_B * wienerIntegralLp W hW T g_B ω - c_A * wienerIntegralLp W hW T g_A ω := by
  have hks : c_B • g_B - c_A • g_A = c_B • g_B + (-c_A) • g_A := by
    rw [sub_eq_add_neg, neg_smul]
  filter_upwards [wienerIntegralLp_smul_add_smul_ae hW T c_B (-c_A) g_B g_A] with ω h
  rw [hks, h]
  ring

/-- The second numéraire's initial value, fixed by the data: with the log-ratio kernel
`h = c_B•g_B − c_A•g_A`, the numéraire normalization `E[B_T/A_T] = B₀/A₀` forces
`B₀ = A₀·exp(m_B − m_A)·exp(‖h‖²/2)`. The drift-rule API reads the numéraire measure at
this defined value, so it carries no normalization hypothesis and no free `B₀`. -/
noncomputable def wienerNumeraireB0 (T : ℝ≥0) (m_A m_B c_A c_B : ℝ)
    (g_A g_B : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)))) (A₀ : ℝ) : ℝ :=
  A₀ * Real.exp (m_B - m_A + ‖c_B • g_B - c_A • g_A‖ ^ 2 / 2)

/-- The defined initial value is positive whenever the reference one is. -/
lemma wienerNumeraireB0_pos {T : ℝ≥0} {m_A m_B c_A c_B : ℝ}
    {g_A g_B : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)))} {A₀ : ℝ} (hA₀ : 0 < A₀) :
    0 < wienerNumeraireB0 T m_A m_B c_A c_B g_A g_B A₀ := by
  simp only [wienerNumeraireB0]
  positivity

/-- **The numéraire normalization at the defined initial value.** The integral of the
terminal ratio `B_T/A_T` equals `wienerNumeraireB0 … / A₀`: the value the normalization
forces, stated as the equation the drift rule is read on. -/
theorem integral_wienerNumeraireB0
    (hW : IsPreBrownianReal W μ) (T : ℝ≥0)
    (m_A m_B c_A c_B : ℝ) (g_A g_B : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))))
    (A₀ : ℝ) (hA₀ : A₀ ≠ 0) :
    ∫ ω, Real.exp (m_B + c_B * wienerIntegralLp W hW T g_B ω)
          / Real.exp (m_A + c_A * wienerIntegralLp W hW T g_A ω) ∂μ
      = wienerNumeraireB0 T m_A m_B c_A c_B g_A g_B A₀ / A₀ := by
  have hlin := wienerIntegralLp_logRatio hW T c_A c_B g_A g_B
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
  simp only [wienerNumeraireB0]
  field_simp [hA₀]
  rw [← Real.exp_add]
  congr 1
  ring

/-- **The numeraire measure of two Wiener-represented numeraires is the Doléans measure of
the log-ratio kernel.** With reference numeraire `exp(m_A + c_A·∫g_A dB)` and second numeraire
`exp(m_B + c_B·∫g_B dB)` (kernels in `L²((0, T])`), the numeraire measure read at the
initial value the normalization fixes (`wienerNumeraireB0`) equals the with-density measure of
the exponential Doléans form `exp(∫hLp dB − ‖hLp‖²/2)` with the log-ratio
kernel `hLp = c_B•g_B − c_A•g_A`: the Girsanov density the compensated
driver is read against. Needs only `A₀ ≠ 0`. -/
theorem numeraireMeasure_wienerExp_eq_withDensity
    (hW : IsPreBrownianReal W μ) (T : ℝ≥0)
    (m_A m_B c_A c_B : ℝ) (g_A g_B : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))))
    (A₀ : ℝ) (hA₀ : A₀ ≠ 0) :
    numeraireMeasure μ (fun ω ↦ Real.exp (m_A + c_A * wienerIntegralLp W hW T g_A ω))
        (fun ω ↦ Real.exp (m_B + c_B * wienerIntegralLp W hW T g_B ω)) A₀
        (wienerNumeraireB0 T m_A m_B c_A c_B g_A g_B A₀)
      = μ.withDensity (fun ω ↦ ENNReal.ofReal
          (Real.exp (wienerIntegralLp W hW T (c_B • g_B - c_A • g_A) ω
            - ‖c_B • g_B - c_A • g_A‖ ^ 2 / 2))) := by
  set B₀ := wienerNumeraireB0 T m_A m_B c_A c_B g_A g_B A₀ with hB₀def
  have hnorm := integral_wienerNumeraireB0 hW T m_A m_B c_A c_B g_A g_B A₀ hA₀
  rw [← hB₀def] at hnorm
  set hLp : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))) := c_B • g_B - c_A • g_A with hhLp
  have hdiv : ∀ ω : Ω, Real.exp (m_B + c_B * wienerIntegralLp W hW T g_B ω)
        / Real.exp (m_A + c_A * wienerIntegralLp W hW T g_A ω)
      = Real.exp (m_B - m_A + (c_B * wienerIntegralLp W hW T g_B ω
          - c_A * wienerIntegralLp W hW T g_A ω)) := by
    intro ω
    rw [← Real.exp_sub]
    congr 1
    ring
  have hlin : ∀ᵐ ω ∂μ, c_B * wienerIntegralLp W hW T g_B ω - c_A * wienerIntegralLp W hW T g_A ω
      = wienerIntegralLp W hW T hLp ω :=
    (wienerIntegralLp_logRatio hW T c_A c_B g_A g_B).mono fun ω hω ↦ by
      rw [hhLp]
      exact hω.symm
  have hnorm' : Real.exp (m_B - m_A) * Real.exp (‖hLp‖ ^ 2 / 2) = B₀ / A₀ := by
    have hE : ∫ ω, Real.exp (wienerIntegralLp W hW T hLp ω) ∂μ
        = Real.exp (‖hLp‖ ^ 2 / 2) := by
      simpa using integral_exp_mul_wienerIntegralLp hW T hLp (1 : ℝ)
    have hexp : ∀ᵐ ω ∂μ, Real.exp (m_B - m_A + (c_B * wienerIntegralLp W hW T g_B ω
          - c_A * wienerIntegralLp W hW T g_A ω))
        = Real.exp (m_B - m_A) * Real.exp (wienerIntegralLp W hW T hLp ω) :=
      hlin.mono fun ω hω ↦ by rw [← Real.exp_add, hω]
    rw [← hnorm, integral_congr_ae (ae_of_all _ hdiv), integral_congr_ae hexp,
      integral_const_mul, hE]
  have hBval : B₀ = A₀ * (Real.exp (m_B - m_A) * Real.exp (‖hLp‖ ^ 2 / 2)) := by
    rw [hnorm']
    field_simp [hA₀]
  have hB₀ : B₀ ≠ 0 := by
    rw [hBval]
    exact mul_ne_zero hA₀ (mul_ne_zero (Real.exp_pos _).ne' (Real.exp_pos _).ne')
  have hconst : Real.exp (m_B - m_A) * (A₀ / B₀) = Real.exp (-(‖hLp‖ ^ 2 / 2)) := by
    rw [hBval, Real.exp_neg]
    field_simp [hA₀]
  have hdens : (fun ω ↦ ENNReal.ofReal (Real.exp (m_B + c_B * wienerIntegralLp W hW T g_B ω)
          * A₀ / (B₀ * Real.exp (m_A + c_A * wienerIntegralLp W hW T g_A ω))))
      =ᵐ[μ] (fun ω ↦ ENNReal.ofReal
        (Real.exp (wienerIntegralLp W hW T hLp ω - ‖hLp‖ ^ 2 / 2))) := by
    filter_upwards [hlin] with ω hω
    have hratio : Real.exp (m_B + c_B * wienerIntegralLp W hW T g_B ω)
          / Real.exp (m_A + c_A * wienerIntegralLp W hW T g_A ω)
        = Real.exp (m_B - m_A + wienerIntegralLp W hW T hLp ω) := by
      rw [hdiv ω, hω]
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
    intervalIntegral.integral_of_le T.coe_nonneg,
    lp_two_norm_sq]
  have hcongr : ∀ᵐ x ∂(volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))),
      (h (Real.toNNReal x)) ^ 2 = (⇑(MemLp.toLp h hmem) x) ^ 2 := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc,
      hmem.coeFn_toLp] with x hx0 hx
    rw [hx, Real.coe_toNNReal', max_eq_left hx0.1.le]
  exact integral_congr_ae hcongr

/-- The `Lp` realization of the deterministic bounded continuous process `(s, ω) ↦ -h (s : ℝ)` is
the embedded kernel `-h`: the Itô side of the Girsanov density reads the Wiener kernel. -/
private lemma processToLp_eq_detEmbed_neg {T : ℝ≥0} (hWmeas : ∀ t, Measurable (W t))
    {h : ℝ → ℝ} (hcont : Continuous h) {C : ℝ} (hbdd : ∀ x : ℝ, |h x| ≤ C)
    (hmem : MemLp h 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)))) :
    processToLp (μ := μ) T hWmeas (fun t ↦ stronglyMeasurable_const)
        (fun _ ↦ (hcont.comp NNReal.continuous_coe).neg)
        (fun t _ ↦ by simpa using hbdd (t : ℝ))
      = detEmbed (μ := μ) T hWmeas (-(MemLp.toLp h hmem)) :=
  Lp.ext <| (processToLp_coeFn (μ := μ) T hWmeas (fun t ↦ stronglyMeasurable_const)
    (fun _ ↦ (hcont.comp NNReal.continuous_coe).neg)
    (fun t _ ↦ by simpa using hbdd (t : ℝ))).trans
      (coeFn_detEmbed (μ := μ) T hWmeas hmem.neg.coeFn_toLp).symm

/-- **The change-of-numeraire drift rule: the compensated driver is Brownian.** Under the
numeraire measure of two Wiener-represented numeraires (the log-ratio kernel
`h = c_B g_B - c_A g_A` at the initial value `wienerNumeraireB0`), the compensated driver
`W_u - ∫_0^u h` (the library's `BthetaCont W θ` at the deterministic `θ = -h`, i.e.
`W_u + ∫_0^u θ`) is Brownian on `[0, T]`: zero start, `N(0, t - s)` increments, independent
increments; path continuity is not stated. The driver enters through the measurable-path
bundle `IsMeasurablePathPreBrownian` — the finite-dimensional laws and the path
measurability the Girsanov step consumes, as one hypothesis. This is the Girsanov step of
Bagaria ch. 6, Theorem 6.8: `W^B = W^A - ∫ν` is a Brownian motion under `Q^B`, with `ν = h`
the Wiener coefficient of `ln (B/A)`. The Girsanov
horizon is `[0, T]`; the density lives at `T`, and past `T` the statement is not made. -/
theorem numeraireMeasure_wiener_isBrownianOn
    (hW : IsMeasurablePathPreBrownian W μ) (T : ℝ≥0)
    (m_A m_B c_A c_B : ℝ) (g_A g_B : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))))
    (A₀ : ℝ) (hA₀ : A₀ ≠ 0)
    (h : ℝ → ℝ) (hcont : Continuous h) {C : ℝ} (hbdd : ∀ x : ℝ, |h x| ≤ C)
    (hmem : MemLp h 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))))
    (hkernel : c_B • g_B - c_A • g_A = MemLp.toLp h hmem) :
    IsBrownianOn
      (numeraireMeasure μ (fun ω ↦ Real.exp (m_A + c_A * wienerIntegralLp W
          hW.toIsPreBrownianReal T g_A ω))
        (fun ω ↦ Real.exp (m_B + c_B * wienerIntegralLp W hW.toIsPreBrownianReal T g_B ω)) A₀
        (wienerNumeraireB0 T m_A m_B c_A c_B g_A g_B A₀)) T
      (BthetaCont W (fun (s : ℝ≥0) (_ : Ω) ↦ -h (s : ℝ))) := by
  have hWmeas : ∀ t, Measurable (W t) := hW.measurable
  replace hW : IsPreBrownianReal W μ := hW.toIsPreBrownianReal
  rw [numeraireMeasure_wienerExp_eq_withDensity hW T m_A m_B c_A c_B g_A g_B A₀ hA₀,
    hkernel]
  set θ : ℝ≥0 → Ω → ℝ := fun (s : ℝ≥0) (_ : Ω) ↦ -h (s : ℝ) with hθdef
  have hBrown := Btheta_isBrownianOn_adapted (μ := μ) (θ := θ) hW hWmeas
    (fun t ↦ stronglyMeasurable_const)
    (fun _ ↦ (hcont.comp NNReal.continuous_coe).neg)
    (fun t _ ↦ by simp only [hθdef, abs_neg]; exact hbdd (t : ℝ)) T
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

/-- The indicator of `(0, u]` times a horizon kernel stays in the horizon `L²` class. -/
lemma memLp_stopped (u : ℝ≥0) {T : ℝ≥0}
    (f : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)))) :
    MemLp (Set.indicator (Set.Ioc (0 : ℝ) (u : ℝ)) ⇑f) 2
      (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))) :=
  (eLpNorm_indicator_le (⇑f) (MeasurableSet.nullMeasurableSet measurableSet_Ioc)).trans_lt
    (Lp.eLpNorm_lt_top f)

/-- The rate kernel `f` stopped at `u`: the continuous linear endomorphism of the `L²` class on
`(0, T]` that multiplies by the indicator of `(0, u]` (the indicator saturates at `T`). Its
Wiener integral is the rate's position at time `u ⊓ T`. -/
noncomputable def stoppedKernel (u : ℝ≥0) (T : ℝ≥0) :
    Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ MemLp.toLp (Set.indicator (Set.Ioc (0 : ℝ) (u : ℝ)) ⇑f)
        (memLp_stopped u f)
      map_add' := fun f g ↦ by
        have hpt : Set.indicator (Set.Ioc (0 : ℝ) (u : ℝ)) ⇑f
            + Set.indicator (Set.Ioc (0 : ℝ) (u : ℝ)) ⇑g
            =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))]
          Set.indicator (Set.Ioc (0 : ℝ) (u : ℝ)) ⇑(f + g) := by
          filter_upwards [Lp.coeFn_add f g] with x h4
          simp only [Pi.add_apply]
          by_cases hx : x ∈ Set.Ioc (0 : ℝ) (u : ℝ)
          · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx, h4,
              Pi.add_apply]
          · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx,
              Set.indicator_of_notMem hx]
            ring
        rw [← MemLp.toLp_add (memLp_stopped u f) (memLp_stopped u g)]
        exact MemLp.toLp_congr (memLp_stopped u (f + g)) _ hpt.symm
      map_smul' := fun c f ↦ by
        have hpt : (c • Set.indicator (Set.Ioc (0 : ℝ) (u : ℝ)) ⇑f)
            =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))]
            (Set.indicator (Set.Ioc (0 : ℝ) (u : ℝ)) ⇑(c • f)) := by
          filter_upwards [MemLp.coeFn_toLp (memLp_stopped u f), Lp.coeFn_smul c f] with x h3 h4
          by_cases hx : x ∈ Set.Ioc (0 : ℝ) (u : ℝ)
          · simp only [Set.indicator_of_mem hx, h4, Pi.smul_apply]
          · rw [Pi.smul_apply, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, smul_zero]
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul c (memLp_stopped u f)]
        exact MemLp.toLp_congr (memLp_stopped u (c • f)) _ hpt.symm }
    1 fun f ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
        (eLpNorm_indicator_le (⇑f) (MeasurableSet.nullMeasurableSet measurableSet_Ioc))

/-- The stopped kernel applies as multiplication by the indicator of `(0, u]`. -/
lemma stoppedKernel_coeFn (u : ℝ≥0) (T : ℝ≥0)
    (f : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)))) :
    stoppedKernel u T f =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))]
      Set.indicator (Set.Ioc (0 : ℝ) (u : ℝ)) ⇑f :=
  MemLp.coeFn_toLp (memLp_stopped u f)

/-- Stopping the kernel at the horizon `T` changes nothing. -/
lemma stoppedKernel_self (T : ℝ≥0) (f : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)))) :
    stoppedKernel T T f = f := by
  refine Lp.ext ((stoppedKernel_coeFn T T f).trans ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact Set.indicator_of_mem hx _

/-- **Stopping and restricting pair the same way.** Stopping the kernel at `u` and pairing on
`(0, T]` is restricting both kernels to `(0, u]` and pairing there: the stopped kernel's
covariance with a horizon kernel is carried entirely by the restricted pieces. -/
lemma inner_stoppedKernel_eq_inner_kernelRestrict {u T : ℝ≥0} (htu : u ≤ T)
    (f g : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)))) :
    ⟪stoppedKernel u T f, g⟫_ℝ = ⟪kernelRestrict htu f, kernelRestrict htu g⟫_ℝ := by
  have hL : ∀ᵐ a ∂(volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))),
      ⇑((stoppedKernel u T) f) a * ⇑g a
        = (Set.Ioc (0 : ℝ) (u : ℝ)).indicator ⇑f a * ⇑g a := by
    filter_upwards [stoppedKernel_coeFn u T f] with a h1
    rw [h1]
  have hR : ∀ᵐ a ∂(volume.restrict (Set.Ioc (0 : ℝ) (u : ℝ))),
      ⇑((kernelRestrict htu) f) a * ⇑((kernelRestrict htu) g) a
        = ⇑f a * ⇑g a := by
    filter_upwards [kernelRestrict_coeFn htu f, kernelRestrict_coeFn htu g] with a h1 h2
    rw [h1, h2]
  have hpt : ∀ a : ℝ, (Set.Ioc (0 : ℝ) (u : ℝ)).indicator ⇑f a * ⇑g a
      = (Set.Ioc (0 : ℝ) (u : ℝ)).indicator (fun y : ℝ ↦ ⇑f y * ⇑g y) a := by
    intro a
    simp only [Set.indicator_apply]
    split
    · rfl
    · simp
  rw [inner_eq_integral_mul, inner_eq_integral_mul, integral_congr_ae hL, integral_congr_ae hR,
    integral_congr_ae (ae_of_all _ hpt),
    MeasureTheory.integral_indicator (measurableSet_Ioc (a := (0 : ℝ)) (b := (u : ℝ))),
    Measure.restrict_restrict (measurableSet_Ioc (a := (0 : ℝ)) (b := (u : ℝ))),
    Set.inter_eq_left.2 (Set.Ioc_subset_Ioc le_rfl (NNReal.coe_le_coe.2 htu))]

/-- **The change-of-numeraire drift rule in law form, one Wiener direction.** Under the numeraire
measure of two Wiener-represented numeraires (the log-ratio kernel `h = c_B g_B - c_A g_A`, the
numeraire normalization as in `numeraireMeasure_wienerExp_eq_withDensity`), a Wiener-represented
rate `x₀ + d·∫_0^u f dB` (its kernel stopped at `u`) is Gaussian under `Q^B` with its mean shifted
by the accumulated covariance rate with the log-ratio, `d·⟪f stopped at u, h⟫ = d·∫₀^{u ⊓ T} f h`,
and its variance unchanged, `d²·∫₀^{u ⊓ T} f²`:

  `drift_B(X)(u) = drift_A(X)(u) + ∫_0^u d⟨X, ln (B/A)⟩`,

the integrated form of Bagaria ch. 6, Theorem 6.8 / eq. 6.13, for the measure `μ` the
`A`-numeraire measure (so that `drift_A` of the Wiener integral `∫ f dB` vanishes). At `u = T`
with the bond as the
second numeraire the setting overlaps `hasLaw_forwardMeasure_wienerIntegralLp`
(`Pricing/WienerIntegralForwardMeasure`), whose shift `-c₁ c₂ ⟪f, g⟫` is the corresponding
one-time quantity; the two statements hold simultaneously in that overlap (the prior law there
is hypothesized; the one-time statement is not derived from this theorem here). The
bond-numeraire case, written on
the library's `forwardMeasure` and with the normalization discharged, is
`hasLaw_forwardMeasure_wienerIntegralLp_stopped`; the real-rate law
`realRate_hasLaw_realMeasure` (`Models/Rates/JarrowYildirimDynamics`) is proved from that
theorem at `m_A = ⟪g, g⟫ / 2`, `c_A = -1`, `u = T` (the account exponent is
`jyRealMeasureAccount`; `stoppedKernel_self` removes the stopping). The constant-kernel case
corresponds to the
constant-`λ` Girsanov law `wienerIntegralLp_hasLaw_girsanov`
(`Probability/Brownian/Girsanov/WienerIntegralGirsanov`); that law is not derived from this
statement here. The second numéraire's initial value is the normalization's own value
(`wienerNumeraireB0`; the normalization equation is `integral_wienerNumeraireB0`), so no
normalization hypothesis is carried. The kernels are deterministic and the
driver is a single pre-Brownian motion; the general Itô-process form with adapted coefficients
is not derived. -/
theorem hasLaw_numeraireMeasure_wienerIntegralLp
    (hW : IsPreBrownianReal W μ) (T : ℝ≥0)
    (m_A m_B c_A c_B : ℝ) (g_A g_B : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))))
    (A₀ : ℝ) (hA₀ : 0 < A₀)
    (x₀ d : ℝ) (f : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)))) (u : ℝ≥0) :
    HasLaw (fun ω ↦ x₀ + d * wienerIntegralLp W hW T (stoppedKernel u T f) ω)
      (gaussianReal (x₀
          + d * ⟪stoppedKernel u T f, c_B • g_B - c_A • g_A⟫_ℝ)
        ((d ^ 2 * ‖stoppedKernel u T f‖ ^ 2).toNNReal))
      (numeraireMeasure μ (fun ω ↦ Real.exp (m_A + c_A * wienerIntegralLp W hW T g_A ω))
        (fun ω ↦ Real.exp (m_B + c_B * wienerIntegralLp W hW T g_B ω)) A₀
        (wienerNumeraireB0 T m_A m_B c_A c_B g_A g_B A₀)) := by
  have hB₀ : 0 < wienerNumeraireB0 T m_A m_B c_A c_B g_A g_B A₀ := wienerNumeraireB0_pos hA₀
  have hnorm := integral_wienerNumeraireB0 hW T m_A m_B c_A c_B g_A g_B A₀ hA₀.ne'
  rw [numeraireMeasure_wienerExp_eq_withDensity hW T m_A m_B c_A c_B g_A g_B A₀ hA₀.ne']
  set hLp : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))) := c_B • g_B - c_A • g_A with hhLp
  set fU : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))) := stoppedKernel u T f
  have hlin : ∀ᵐ ω ∂μ, wienerIntegralLp W hW T hLp ω
      = c_B * wienerIntegralLp W hW T g_B ω - c_A * wienerIntegralLp W hW T g_A ω := by
    rw [hhLp]
    exact wienerIntegralLp_logRatio hW T c_A c_B g_A g_B
  have hZm : AEMeasurable (fun ω ↦ Real.exp
      (wienerIntegralLp W hW T hLp ω - ‖hLp‖ ^ 2 / 2)) μ := by
    have := (Lp.aestronglyMeasurable (wienerIntegralLp W hW T hLp)).aemeasurable
    fun_prop
  -- Consumed by typeclass synthesis, not by name: IsProbabilityMeasure extends
  -- IsFiniteMeasure, which measure_eq_of_mgf_id_eq needs on the image measure below.
  have hQprob : IsProbabilityMeasure (μ.withDensity (fun ω ↦ ENNReal.ofReal
      (Real.exp (wienerIntegralLp W hW T hLp ω - ‖hLp‖ ^ 2 / 2)))) := by
    rw [← numeraireMeasure_wienerExp_eq_withDensity hW T m_A m_B c_A c_B g_A g_B A₀ hA₀.ne']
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
    exact numeraireMeasure_isProbabilityMeasure (fun ω ↦ Real.exp_pos _)
      (fun ω ↦ Real.exp_pos _) hA₀ hB₀ hinteg hnorm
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
`E^{Q^B}[∫₀^{u ⊓ T} f dB] = ⟪f stopped at u, h⟫`: the integrated drift shift `d⟨X, ln (B/A)⟩/dt` of
Bagaria ch. 6, eq. 6.13. The same shift under the library's `T`-forward measure, with the
normalization discharged, is `hasLaw_forwardMeasure_wienerIntegralLp_stopped`. -/
theorem integral_numeraireMeasure_wienerIntegralLp
    (hW : IsPreBrownianReal W μ) (T : ℝ≥0)
    (m_A m_B c_A c_B : ℝ) (g_A g_B : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))))
    (A₀ : ℝ) (hA₀ : 0 < A₀)
    (f : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)))) (u : ℝ≥0) :
    ∫ ω, wienerIntegralLp W hW T (stoppedKernel u T f) ω
        ∂(numeraireMeasure μ (fun ω ↦ Real.exp (m_A + c_A * wienerIntegralLp W hW T g_A ω))
          (fun ω ↦ Real.exp (m_B + c_B * wienerIntegralLp W hW T g_B ω)) A₀
          (wienerNumeraireB0 T m_A m_B c_A c_B g_A g_B A₀))
      = ⟪stoppedKernel u T f, c_B • g_B - c_A • g_A⟫_ℝ := by
  have hcongr4 : ∀ᵐ ω ∂(numeraireMeasure μ (fun ω ↦ Real.exp (m_A + c_A * wienerIntegralLp W
        hW T g_A ω)) (fun ω ↦ Real.exp (m_B + c_B * wienerIntegralLp W hW T g_B ω)) A₀
        (wienerNumeraireB0 T m_A m_B c_A c_B g_A g_B A₀)),
      wienerIntegralLp W hW T (stoppedKernel u T f) ω
        = 0 + 1 * wienerIntegralLp W hW T (stoppedKernel u T f) ω :=
    Filter.Eventually.of_forall fun ω ↦ by rw [zero_add, one_mul]
  rw [integral_congr_ae hcongr4, (hasLaw_numeraireMeasure_wienerIntegralLp hW T m_A m_B c_A c_B
    g_A g_B A₀ hA₀ 0 1 f u).integral_eq, integral_id_gaussianReal,
    zero_add, one_mul]

/-- **The drift rule under the library's forward measure.** For the bank account
`exp(m_A + c_A·∫₀ᵀ g_A dB)` of a Wiener-represented cumulative rate, the `T`-forward measure
`forwardMeasure μ B` is the numeraire measure of the unit-paying bond against the account, so
here the drift rule carries no normalization hypothesis: the discount factor `1/B_T` is
integrable, and the normalization is the bond price `E[1/B_T]`. Under `Q^T`, a
Wiener-represented rate `x₀ + d·∫₀^u f dB` stopped at `u` is Gaussian with mean
`x₀ − d·c_A·⟪f stopped at u, g_A⟫` and variance `d²·∫₀^{u ⊓ T} f²`: the mean shifts by minus the
covariance of the rate with the account's exponent
`∫₀ᵀ r = m_A + c_A·∫g_A dB`. For a rate whose law under `μ` is hypothesized instead, the
one-time shift `-c₁c₂⟪f, g⟫` is `hasLaw_forwardMeasure_wienerIntegralLp`
(`Pricing/WienerIntegralForwardMeasure`). -/
theorem hasLaw_forwardMeasure_wienerIntegralLp_stopped
    (hW : IsPreBrownianReal W μ) (T : ℝ≥0) (m_A c_A : ℝ)
    (g_A f : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)))) (x₀ d : ℝ) (u : ℝ≥0) :
    HasLaw (fun ω ↦ x₀ + d * wienerIntegralLp W hW T (stoppedKernel u T f) ω)
      (gaussianReal (x₀ - d * c_A * ⟪stoppedKernel u T f, g_A⟫_ℝ)
        ((d ^ 2 * ‖stoppedKernel u T f‖ ^ 2).toNNReal))
      (forwardMeasure μ fun ω ↦ Real.exp (m_A + c_A * wienerIntegralLp W hW T g_A ω)) := by
  have hnorm := integral_wienerNumeraireB0 hW T m_A 0 c_A 0 g_A g_A 1 one_ne_zero
  have hP0 : (∫ ω, 1 / Real.exp (m_A + c_A * wienerIntegralLp W hW T g_A ω) ∂μ)
      = wienerNumeraireB0 T m_A 0 c_A 0 g_A g_A 1 := by
    simpa only [zero_mul, add_zero, Real.exp_zero, one_div, div_one] using hnorm
  have hlaw := hasLaw_numeraireMeasure_wienerIntegralLp hW T m_A 0 c_A 0 g_A g_A 1 one_pos
    x₀ d f u
  have hNT : (fun ω ↦ Real.exp (0 + 0 * wienerIntegralLp W hW T g_A ω)) = fun _ ↦ (1 : ℝ) :=
    funext fun _ ↦ by simp
  rw [hNT] at hlaw
  have hfm : (forwardMeasure μ fun ω ↦ Real.exp (m_A + c_A * wienerIntegralLp W hW T g_A ω))
      = numeraireMeasure μ (fun ω ↦ Real.exp (m_A + c_A * wienerIntegralLp W hW T g_A ω))
          (fun _ ↦ (1 : ℝ)) 1 (wienerNumeraireB0 T m_A 0 c_A 0 g_A g_A 1) :=
    congrArg (numeraireMeasure μ (fun ω ↦ Real.exp (m_A + c_A * wienerIntegralLp W hW T g_A ω))
      (fun _ ↦ (1 : ℝ)) 1) hP0
  have hmean : x₀ + d * ⟪stoppedKernel u T f, (0 : ℝ) • g_A - c_A • g_A⟫_ℝ
      = x₀ - d * c_A * ⟪stoppedKernel u T f, g_A⟫_ℝ := by
    rw [zero_smul, zero_sub, inner_neg_right, real_inner_smul_right]
    ring
  rw [hfm, ← hmean]
  exact hlaw

end MathFin
