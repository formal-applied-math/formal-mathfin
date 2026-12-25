/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla, Raphael Coelho
-/
module

public import MathFinLib.Probability.Laws.ExponentialMGF
public import MathFinLib.Probability.Laws.ExpPartialSums
public import Mathlib.MeasureTheory.Measure.Stieltjes

/-!
# Discounting as an exponential clock

Discounting at rate `c` is the same as stopping at an independent `Exp(c)` time. This file has the
identities that make this usable for payments along a path.

* For a measure `μ` without mass before time `0`, `∫ e^{-cs} dμ(s) = 𝔼[μ (-∞, T]]` with
  `T ∼ Exp(c)` (`lintegral_exp_eq_lintegral_measure_Iic`). So the discounted sum of the payments of
  a nondecreasing right-continuous path `D`, zero before time `0`, is the mean of `D` at an `Exp(c)`
  time: `∫ e^{-cs} dD_s = 𝔼[D(T)]` (`lintegral_exp_stieltjes`), and the payments up to time `t` give
  `𝔼[D(T ∧ t)]` (`setLIntegral_exp_stieltjes`).
* The exponential clock has no memory: beyond `s` it is a fresh clock, with total mass
  `e^{-cs}` (`expMeasure_restrict_Ici`), so an integral splits at any time
  (`lintegral_expMeasure_split`).
* A clock of rate `c` that is stopped by an independent clock of rate `r` is a clock of rate `c + r`
  (`lintegral_expMeasure_stopped`).

## Main results

* `lintegral_exp_eq_lintegral_measure_Iic`: discounting as stopping at an exponential time.
* `setLIntegral_exp_stieltjes`, `lintegral_exp_stieltjes`: discounted payments as a mean at an
  exponential time.
* `expMeasure_restrict_Ici`: the lack of memory, as an identity of measures.
* `integral_expMeasure`: integration against the exponential law over `(0, ∞)`.
* `lintegral_expMeasure_split`, `integral_expMeasure_delay`: its two forms for integrals.
* `lintegral_expMeasure_stopped`: two independent clocks.

## References

* [Y. F. Saporito, *Stochastic Processes*][Saporito], B.2

## Tags

exponential distribution, lack of memory, discounting, Laplace–Stieltjes transform, MSC 60E05,
MSC 91G05
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Function
open scoped ENNReal

namespace MathFinLib

/-! ### Paths that start at time zero -/

/-- The measure of a path that is zero before time `0` has no mass there. -/
lemma _root_.StieltjesFunction.measure_Iio_eq_zero (D : StieltjesFunction ℝ)
    (hD : ∀ t < 0, D t = 0) : D.measure (Iio 0) = 0 := by
  have hl : leftLim D 0 = 0 := leftLim_eq_of_tendsto
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ (hD t ht).symm))
  rw [D.measure_Iio (tendsto_const_nhds.congr' ((eventually_lt_atBot 0).mono
    fun t ht ↦ (hD t ht).symm)), hl, sub_zero, ENNReal.ofReal_zero]

/-- A path that is zero before time `0` is the distribution function of its measure. -/
lemma _root_.StieltjesFunction.measure_Iic_eq_ofReal (D : StieltjesFunction ℝ)
    (hD : ∀ t < 0, D t = 0) (t : ℝ) : D.measure (Iic t) = ENNReal.ofReal (D t) := by
  rw [D.measure_Iic (tendsto_const_nhds.congr' ((eventually_lt_atBot 0).mono
    fun t ht ↦ (hD t ht).symm)), sub_zero]

/-! ### The exponential clock -/

/-- Integration against the exponential law, for any integrand. -/
lemma lintegral_expMeasure (r : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ u, f u ∂expMeasure r
      = ∫⁻ u in Ici 0, ENNReal.ofReal (r * Real.exp (-(r * u))) * f u := by
  have hm : Measurable (exponentialPDF r) := (measurable_exponentialPDFReal r).ennreal_ofReal
  rw [show expMeasure r = volume.withDensity (exponentialPDF r) from rfl,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ hm
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← lintegral_indicator measurableSet_Ici]
  refine lintegral_congr fun u ↦ ?_
  by_cases hu : 0 ≤ u
  · rw [indicator_of_mem (show u ∈ Ici 0 from hu), Pi.mul_apply, exponentialPDF_of_nonneg hu]
  · rw [indicator_of_notMem (show u ∉ Ici 0 from hu), Pi.mul_apply,
      exponentialPDF_of_neg (not_le.1 hu), zero_mul]

/-- Integration against the exponential law, as a Bochner integral over `(0, ∞)`. -/
lemma integral_expMeasure {r : ℝ} (hr : 0 ≤ r) (f : ℝ → ℝ) :
    ∫ u, f u ∂expMeasure r = ∫ u in Ioi 0, r * Real.exp (-(r * u)) * f u := by
  have hm : Measurable (exponentialPDF r) := (measurable_exponentialPDFReal r).ennreal_ofReal
  rw [show expMeasure r = volume.withDensity (exponentialPDF r) from rfl,
    integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← integral_Ici_eq_integral_Ioi,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ici 0)]
  · refine setIntegral_congr_fun measurableSet_Ici fun u hu ↦ ?_
    rw [exponentialPDF_of_nonneg hu, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  · intro u hu
    rw [exponentialPDF_of_neg (not_le.1 hu), ENNReal.toReal_zero, zero_smul]

/-- An exponential clock rings at a positive time. -/
lemma ae_expMeasure_pos {r : ℝ} (hr : 0 < r) : ∀ᵐ u ∂expMeasure r, 0 < u := by
  have h := expMeasure_Iic r hr le_rfl
  rw [mul_zero, neg_zero, Real.exp_zero, sub_self, ENNReal.ofReal_zero] at h
  filter_upwards [compl_mem_ae_iff.2 h] with u hu using not_le.1 hu

/-- An exponential clock has no atom. -/
instance (r : ℝ) : NullSingletonClass (expMeasure r) :=
  inferInstanceAs (NullSingletonClass (volume.withDensity (exponentialPDF r)))

/-- **The exponential clock has no memory**: beyond the time `s ≥ 0`, the law `Exp(r)` is `e^{-rs}`
times the law of `s` plus a fresh clock. -/
lemma expMeasure_restrict_Ici {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    (expMeasure r).restrict (Ici s)
      = ENNReal.ofReal (Real.exp (-(r * s))) • (expMeasure r).map (s + ·) := by
  have := isProbabilityMeasure_expMeasure hr
  refine Measure.ext_of_Ici _ _ fun a ↦ ?_
  have hpre : (s + ·) ⁻¹' Ici a = Ici (a - s) := by ext u; simp
  have hIci {t : ℝ} (ht : 0 ≤ t) :
      expMeasure r (Ici t) = ENNReal.ofReal (Real.exp (-(r * t))) := by
    rw [measure_congr Ioi_ae_eq_Ici.symm, expMeasure_Ioi r hr ht]
  rw [Measure.restrict_apply measurableSet_Ici, smul_apply,
    Measure.map_apply (measurable_const_add s) measurableSet_Ici, hpre, smul_eq_mul, Ici_inter_Ici]
  rcases le_total s a with h | h
  · rw [sup_eq_left.2 h, hIci (hs.trans h), hIci (sub_nonneg.2 h),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  · have h1 : expMeasure r (Ici (a - s)) = 1 := by
      refine (prob_compl_eq_zero_iff measurableSet_Ici).1 ?_
      refine measure_mono_null (fun u hu ↦ ?_) (ae_iff.1 (ae_expMeasure_pos hr))
      have : u < a - s := not_le.1 hu
      exact not_lt.2 (by linarith)
    rw [sup_eq_right.2 h, hIci hs, h1, mul_one]

/-- An integral over an exponential clock, split at the time `s`. -/
lemma lintegral_expMeasure_split {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (f : ℝ → ℝ≥0∞) :
    ∫⁻ u, f u ∂expMeasure r = ∫⁻ u in Iio s, f u ∂expMeasure r
      + ENNReal.ofReal (Real.exp (-(r * s))) * ∫⁻ u, f (s + u) ∂expMeasure r := by
  rw [← lintegral_add_compl _ measurableSet_Iio, compl_Iio, expMeasure_restrict_Ici hr hs,
    lintegral_smul_measure, (measurableEmbedding_addLeft s).lintegral_map, smul_eq_mul]

/-- What starts at time `s ≥ 0` is discounted by `e^{-rs}`. -/
lemma integral_expMeasure_delay {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) {f : ℝ → ℝ}
    (hf : Integrable f (expMeasure r)) :
    Integrable (fun u ↦ if s ≤ u then f (u - s) else 0) (expMeasure r) ∧
      ∫ u, (if s ≤ u then f (u - s) else 0) ∂expMeasure r
        = Real.exp (-(r * s)) * ∫ u, f u ∂expMeasure r := by
  have he : (fun u ↦ if s ≤ u then f (u - s) else 0) = (Ici s).indicator fun u ↦ f (u - s) := by
    ext u; simp [indicator_apply]
  have hemb := measurableEmbedding_addLeft s
  constructor
  · rw [he, integrable_indicator_iff measurableSet_Ici, IntegrableOn, expMeasure_restrict_Ici hr hs]
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    rw [hemb.integrable_map_iff]
    simpa [comp_def] using hf
  · rw [he, integral_indicator measurableSet_Ici, expMeasure_restrict_Ici hr hs,
      integral_smul_measure, hemb.integral_map, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    simp

/-- The mean of an affine function at an exponential time. -/
lemma integral_affine_expMeasure {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    Integrable (fun u ↦ a + b * u) (expMeasure r) ∧
      ∫ u, (a + b * u) ∂expMeasure r = a + b / r := by
  have := isProbabilityMeasure_expMeasure hr
  have h1 : Integrable (fun u : ℝ ↦ u) (expMeasure r) :=
    memLp_one_iff_integrable.1 (memLp_id_expMeasure hr 1)
  have h2 : ∫ u, u ∂expMeasure r = 1 / r := integral_id_expMeasure hr
  refine ⟨(integrable_const a).add (h1.const_mul b), ?_⟩
  rw [integral_add (integrable_const a) (h1.const_mul b), integral_const_mul, h2]
  simp [div_eq_mul_inv]

/-- The mean of the affine function `a (y - ξ) + b` over the exponential times `ξ ≤ y`. -/
lemma setIntegral_affine_expMeasure {r y : ℝ} (hr : 0 < r) (hy : 0 ≤ y) (a b : ℝ) :
    ∫ ξ in Iic y, (a * (y - ξ) + b) ∂expMeasure r
      = (b - a / r) * (1 - Real.exp (-(r * y))) + a * y := by
  have := isProbabilityMeasure_expMeasure hr
  obtain ⟨i1, e1⟩ := integral_affine_expMeasure hr (b + a * y) (-a)
  obtain ⟨i2, e2⟩ := integral_affine_expMeasure hr b (-a)
  obtain ⟨i3, e3⟩ := integral_expMeasure_delay hr hy i2
  have h : (Iic y).indicator (fun ξ ↦ a * (y - ξ) + b) =ᵐ[expMeasure r]
      fun ξ ↦ (b + a * y + -a * ξ) - if y ≤ ξ then b + -a * (ξ - y) else 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := expMeasure r) y)]
      with ξ hξ
    rcases lt_or_gt_of_ne (show ξ ≠ y from hξ) with h | h
    · rw [indicator_of_mem (mem_Iic.2 h.le), ite_eq_right (not_le.2 h)]
      ring
    · rw [indicator_of_notMem (not_le.2 h), ite_eq_left h.le]
      ring
  rw [← integral_indicator measurableSet_Iic, integral_congr_ae h, integral_sub i1 i3, e1, e3, e2]
  ring

/-- `integral_affine_expMeasure` for a nonnegative function, in `[0, ∞]`. -/
lemma lintegral_affine_expMeasure {r : ℝ} (hr : 0 < r) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫⁻ u, ENNReal.ofReal (a + b * u) ∂expMeasure r = ENNReal.ofReal (a + b / r) := by
  obtain ⟨hi, he⟩ := integral_affine_expMeasure hr a b
  rw [← he, ofReal_integral_eq_lintegral_ofReal hi]
  filter_upwards [ae_expMeasure_pos hr] with u hu
  have := hu.le
  positivity

/-- **Discounting is stopping at an exponential time.** For a measure `μ` on the line without mass
before time `0`, `∫ e^{-cs} dμ(s) = 𝔼[μ (-∞, T]]` for `T ∼ Exp(c)`. -/
theorem lintegral_exp_eq_lintegral_measure_Iic {c : ℝ} (hc : 0 < c) (μ : Measure ℝ) [SFinite μ]
    (hμ : μ (Iio 0) = 0) :
    ∫⁻ s, ENNReal.ofReal (Real.exp (-(c * s))) ∂μ = ∫⁻ u, μ (Iic u) ∂expMeasure c := by
  have := isProbabilityMeasure_expMeasure hc
  have hset : MeasurableSet {q : ℝ × ℝ | q.1 ≤ q.2} :=
    measurableSet_le measurable_fst measurable_snd
  calc ∫⁻ s, ENNReal.ofReal (Real.exp (-(c * s))) ∂μ
      = ∫⁻ s, ∫⁻ u, {q : ℝ × ℝ | q.1 ≤ q.2}.indicator 1 (s, u) ∂expMeasure c ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [compl_mem_ae_iff.2 hμ] with s hs
        rw [← expMeasure_Ioi c hc (not_lt.1 hs), measure_congr Ioi_ae_eq_Ici,
          ← lintegral_indicator_one measurableSet_Ici]
        exact lintegral_congr fun u ↦ by simp [indicator_apply]
    _ = ∫⁻ u, ∫⁻ s, {q : ℝ × ℝ | q.1 ≤ q.2}.indicator 1 (s, u) ∂μ ∂expMeasure c :=
        lintegral_lintegral_swap (measurable_one.indicator hset).aemeasurable
    _ = ∫⁻ u, μ (Iic u) ∂expMeasure c := by
        refine lintegral_congr fun u ↦ ?_
        rw [← lintegral_indicator_one measurableSet_Iic]
        exact lintegral_congr fun s ↦ by simp [indicator_apply]

/-- **Discounted payments are the payments up to an exponential time.** If the nondecreasing
right-continuous path `D` is zero before time `0`, then the payments up to time `t` have the
discounted sum `∫_{s ≤ t} e^{-cs} dD_s = 𝔼[D(T ∧ t)]` for `T ∼ Exp(c)`. A jump at time `0` is
included on both sides. -/
theorem setLIntegral_exp_stieltjes {c : ℝ} (hc : 0 < c) (D : StieltjesFunction ℝ)
    (hD : ∀ t < 0, D t = 0) (t : ℝ) :
    ∫⁻ s in Iic t, ENNReal.ofReal (Real.exp (-(c * s))) ∂D.measure
      = ∫⁻ u, ENNReal.ofReal (D (min u t)) ∂expMeasure c := by
  rw [lintegral_exp_eq_lintegral_measure_Iic hc _
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self (D.measure_Iio_eq_zero hD))]
  refine lintegral_congr fun u ↦ ?_
  rw [Measure.restrict_apply measurableSet_Iic, Iic_inter_Iic, D.measure_Iic_eq_ofReal hD]

/-- `setLIntegral_exp_stieltjes` for all payments: `∫ e^{-cs} dD_s = 𝔼[D(T)]` for `T ∼ Exp(c)`. -/
theorem lintegral_exp_stieltjes {c : ℝ} (hc : 0 < c) (D : StieltjesFunction ℝ)
    (hD : ∀ t < 0, D t = 0) :
    ∫⁻ s, ENNReal.ofReal (Real.exp (-(c * s))) ∂D.measure
      = ∫⁻ u, ENNReal.ofReal (D u) ∂expMeasure c := by
  rw [lintegral_exp_eq_lintegral_measure_Iic hc _ (D.measure_Iio_eq_zero hD)]
  exact lintegral_congr fun u ↦ D.measure_Iic_eq_ofReal hD u

/-- Discounting at rate `c` up to a clock of rate `r`, by the density. -/
lemma lintegral_exp_mul_expMeasure {c r : ℝ} (hc : 0 < c) (hr : 0 < r) (f : ℝ → ℝ≥0∞) :
    ∫⁻ s, ENNReal.ofReal (Real.exp (-(c * s))) * f s ∂expMeasure r
      = ENNReal.ofReal (r / (c + r)) * ∫⁻ s, f s ∂expMeasure (c + r) := by
  have hk : 0 < c + r := add_pos hc hr
  rw [lintegral_expMeasure, lintegral_expMeasure, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun s ↦ ?_
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), mul_assoc r, ← Real.exp_add]
  congr 2
  rw [← mul_assoc, div_mul_cancel₀ _ hk.ne']
  congr 2
  ring

/-- **A clock stopped by another clock.** Let `T ∼ Exp(c)` and `S ∼ Exp(r)` be independent. Collect
`g(T)` if `T < S`, and `g(S) + K(S)` otherwise. The mean is `𝔼[g(R)] + r/(c+r) 𝔼[K(R)]` with
`R ∼ Exp(c + r)`, the law of `T ∧ S`. -/
theorem lintegral_expMeasure_stopped {c r : ℝ} (hc : 0 < c) (hr : 0 < r) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) (K : ℝ → ℝ≥0∞) :
    ∫⁻ s, (∫⁻ u in Iio s, g u ∂expMeasure c + ENNReal.ofReal (Real.exp (-(c * s))) * g s
        + ENNReal.ofReal (Real.exp (-(c * s))) * K s) ∂expMeasure r
      = ∫⁻ u, g u ∂expMeasure (c + r)
        + ENNReal.ofReal (r / (c + r)) * ∫⁻ u, K u ∂expMeasure (c + r) := by
  have hk : 0 < c + r := add_pos hc hr
  have := isProbabilityMeasure_expMeasure hc
  have := isProbabilityMeasure_expMeasure hr
  have hset : MeasurableSet {q : ℝ × ℝ | q.2 < q.1} :=
    measurableSet_lt measurable_snd measurable_fst
  have hF : Measurable fun q : ℝ × ℝ ↦ {q : ℝ × ℝ | q.2 < q.1}.indicator (fun q ↦ g q.2) q :=
    (hg.comp measurable_snd).indicator hset
  have hI (s : ℝ) : ∫⁻ u in Iio s, g u ∂expMeasure c
      = ∫⁻ u, {q : ℝ × ℝ | q.2 < q.1}.indicator (fun q ↦ g q.2) (s, u) ∂expMeasure c := by
    rw [← lintegral_indicator measurableSet_Iio]
    exact lintegral_congr fun u ↦ by simp [indicator_apply]
  have h1 : ∫⁻ s, ∫⁻ u in Iio s, g u ∂expMeasure c ∂expMeasure r
      = ENNReal.ofReal (c / (c + r)) * ∫⁻ u, g u ∂expMeasure (c + r) := by
    simp_rw [hI]
    rw [lintegral_lintegral_swap hF.aemeasurable, add_comm c r,
      ← lintegral_exp_mul_expMeasure hr hc]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_expMeasure_pos hc] with u hu
    rw [← expMeasure_Ioi r hr hu.le, mul_comm, ← lintegral_indicator_const measurableSet_Ioi]
    exact lintegral_congr fun s ↦ by simp [indicator_apply]
  have hmI : Measurable fun s ↦ ∫⁻ u in Iio s, g u ∂expMeasure c := by
    simp_rw [hI]
    exact hF.lintegral_prod_right'
  have hme : Measurable fun s ↦ ENNReal.ofReal (Real.exp (-(c * s))) * g s :=
    (by fun_prop : Measurable _).mul hg
  rw [lintegral_add_left (show Measurable fun s ↦ ∫⁻ u in Iio s, g u ∂expMeasure c
      + ENNReal.ofReal (Real.exp (-(c * s))) * g s from hmI.add hme), lintegral_add_left hmI, h1,
    lintegral_exp_mul_expMeasure hc hr, lintegral_exp_mul_expMeasure hc hr, ← add_mul,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div, div_self hk.ne',
    ENNReal.ofReal_one, one_mul]

/-- An affine path that is stopped by an independent clock has the mean of the affine path at the
clock of the added rates. -/
lemma lintegral_affine_min_expMeasure {c r : ℝ} (hc : 0 < c) (hr : 0 < r) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    ∫⁻ s, ∫⁻ u, ENNReal.ofReal (a + b * min u s) ∂expMeasure c ∂expMeasure r
      = ENNReal.ofReal (a + b / (c + r)) := by
  have := isProbabilityMeasure_expMeasure hc
  have h := lintegral_expMeasure_stopped hc hr
    (by fun_prop : Measurable fun u ↦ ENNReal.ofReal (a + b * u)) fun _ ↦ 0
  rw [lintegral_affine_expMeasure (add_pos hc hr) ha hb, lintegral_zero, mul_zero, add_zero] at h
  rw [← h]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_expMeasure_pos hr] with s hs
  rw [lintegral_expMeasure_split hc hs.le, mul_zero, add_zero]
  congr 1
  · exact setLIntegral_congr_fun measurableSet_Iio fun u hu ↦ by simp only [min_eq_left hu.out.le]
  · congr 1
    refine (lintegral_congr_ae (g := fun _ ↦ ENNReal.ofReal (a + b * s)) ?_).trans (by simp)
    filter_upwards [ae_expMeasure_pos hc] with u hu
    rw [min_eq_right (by linarith)]

end MathFinLib
