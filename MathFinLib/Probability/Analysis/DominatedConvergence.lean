/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Dominated convergence in `Lᵖ`, and a form of Fatou's lemma

The domination assumption makes the `p`th powers of the errors uniformly
bounded by a single integrable function. This argument works for arbitrary
measures and all finite exponents, including `0 < p < 1`.

Fatou's lemma is stated for a function that a sequence eventually dominates, the form in which a
localisation removes its stopping times.

Two special cases are stated separately: functions with a common bound for a finite measure, and
one integrable function over a family of sets that converges pointwise.

## Main results

* `MathFinLib.tendsto_eLpNorm_sub_of_dominated_convergence` gives convergence of
  the `Lᵖ` seminorm of the error to zero.
* `MathFinLib.tendsto_eLpNorm_smul_sub`: products converge in `Lᵖ` if one factor does and the other
  is bounded and converges almost everywhere.
* `MathFinLib.lintegral_le_of_ae_eventually_le`: a bound for the integrals of a sequence is one for
  the integral of a function below almost all of its terms.
* `MathFinLib.ofReal_integral_le_lintegral_ofReal`, `MathFinLib.lintegral_ofReal_le_of_sub_le`: the
  integral of a real function against that of its positive part, and a bound up to a term of mean
  zero.
* `MathFinLib.ae_tendsto_zero_of_tsum_lintegral_ne_top`: functions with a finite sum of integrals
  tend to zero almost everywhere.
* `MathFinLib.tendsto_lintegral_enorm_of_bounded`: bounded convergence in the mean.
* `MathFinLib.tendsto_setIntegral_of_eventually_mem_iff`: integrals over sets that converge
  pointwise converge.

## Tags

dominated convergence, Fatou lemma, Lp spaces, MSC 28A25, MSC 46E30
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MathFinLib

variable {α E : Type*} {m : MeasurableSpace α} {ν : Measure α} [NormedAddCommGroup E]

/-- **Dominated convergence in `L^p`**, for `p < ∞`: a sequence that converges almost everywhere
and is dominated by a single `L^p` function converges to its limit in `L^p`. The measure is
arbitrary and `p < 1` is allowed. -/
theorem tendsto_eLpNorm_sub_of_dominated_convergence {p : ℝ≥0∞} (hp : p ≠ ∞)
    {F : ℕ → α → E} {f : α → E} (bound : α → ℝ)
    (F_measurable : ∀ n, AEStronglyMeasurable (F n) ν) (bound_memLp : MemLp bound p ν)
    (h_bound : ∀ n, ∀ᵐ x ∂ν, ‖F n x‖ ≤ bound x)
    (h_lim : ∀ᵐ x ∂ν, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n ↦ eLpNorm (F n - f) p ν) atTop (𝓝 0) := by
  have hfm : AEStronglyMeasurable f ν := aestronglyMeasurable_of_tendsto_ae _ F_measurable h_lim
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [fun n ↦ eLpNorm_exponent_zero ((F_measurable n).sub hfm)]
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  -- the `p`-th powers of `‖F n − f‖ₑ` are dominated by `(2‖bound‖ₑ)^p` and tend to `0`
  have hdom (n : ℕ) : (fun x ↦ ‖(F n - f) x‖ₑ ^ p.toReal) ≤ᵐ[ν]
      fun x ↦ (2 * ‖bound x‖ₑ) ^ p.toReal := by
    filter_upwards [h_lim, ae_all_iff.2 h_bound] with x hx hall
    have hle (y : E) (hy : ‖y‖ ≤ bound x) : ‖y‖ₑ ≤ ‖bound x‖ₑ :=
      eNorm_le_iff_norm_le.2 (hy.trans (Real.le_norm_self _))
    gcongr
    calc ‖(F n - f) x‖ₑ ≤ ‖F n x‖ₑ + ‖f x‖ₑ := eNorm_sub_le
      _ ≤ ‖bound x‖ₑ + ‖bound x‖ₑ :=
        add_le_add (hle _ (hall n)) (hle _ (le_of_tendsto' hx.norm hall))
      _ = 2 * ‖bound x‖ₑ := (two_mul _).symm
  have hfin : ∫⁻ x, (2 * ‖bound x‖ₑ) ^ p.toReal ∂ν ≠ ∞ := by
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
    rw [lintegral_const_mul' _ _ (by simp)]
    exact ENNReal.mul_ne_top (by simp)
      (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hp bound_memLp.eLpNorm_lt_top).ne
  have hzero : ∀ᵐ x ∂ν, Tendsto (fun n ↦ ‖(F n - f) x‖ₑ ^ p.toReal) atTop (𝓝 0) := by
    filter_upwards [h_lim] with x hx
    simpa [ENNReal.zero_rpow_of_pos hp_pos] using
      (tendsto_sub_nhds_zero_iff.2 hx).eNorm.ennrpow_const p.toReal
  have hlin := tendsto_lintegral_of_dominated_convergence' _
    (fun n ↦ ((F_measurable n).sub hfm).eNorm.pow_const _) hdom hfin hzero
  refine Tendsto.congr
    (fun n ↦ (eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp ((F_measurable n).sub hfm)).symm) ?_
  simpa [ENNReal.zero_rpow_of_pos (inv_pos.2 hp_pos)] using hlin.ennrpow_const (1 / p.toReal)

/-- A limit in the `Lᵖ` seminorm of functions in `Lᵖ` is in `Lᵖ`. -/
theorem memLp_of_tendsto_eLpNorm {p : ℝ≥0∞} {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → α → E}
    {g : α → E} (hf : ∀ n, MemLp (f n) p ν)
    (h : Tendsto (fun n ↦ eLpNorm (f n - g) p ν) l (𝓝 0)) : MemLp g p ν := by
  obtain ⟨n, hn⟩ := (h.eventually_lt_const ENNReal.zero_lt_top).exists
  simpa using (hf n).sub (show MemLp (f n - g) p ν from hn)

/-- Products `cₙ Hₙ` converge in `Lᵖ` if `Hₙ` does and the scalars `cₙ` are bounded and converge
almost everywhere. -/
theorem tendsto_eLpNorm_smul_sub [NormedSpace ℝ E] {p : ℝ≥0∞} (hp : p ≠ ∞) (hp1 : 1 ≤ p)
    {c : ℕ → α → ℝ} {c' : α → ℝ} {H : ℕ → α → E} {H' : α → E} {K : ℝ}
    (hcm : ∀ n, AEStronglyMeasurable (c n) ν)
    (hK : ∀ n, ∀ᵐ x ∂ν, ‖c n x‖ ≤ K)
    (hc : ∀ᵐ x ∂ν, Tendsto (fun n ↦ c n x) atTop (𝓝 (c' x))) (hHm : ∀ n, MemLp (H n) p ν)
    (hH : Tendsto (fun n ↦ eLpNorm (H n - H') p ν) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm ((fun x ↦ c n x • H n x) - fun x ↦ c' x • H' x) p ν) atTop
      (𝓝 0) := by
  have hH' : MemLp H' p ν := memLp_of_tendsto_eLpNorm hHm hH
  have h1 : Tendsto (fun n ↦ eLpNorm ((fun x ↦ c n x • H' x) - fun x ↦ c' x • H' x) p ν) atTop
      (𝓝 0) :=
    tendsto_eLpNorm_sub_of_dominated_convergence hp (fun x ↦ K * ‖H' x‖)
      (fun n ↦ (hcm n).smul hH'.aestronglyMeasurable) (hH'.norm.const_mul K)
      (fun n ↦ (hK n).mono fun x h ↦ by rw [norm_smul]; gcongr)
      (hc.mono fun x h ↦ h.smul_const _)
  have h2 : Tendsto (fun n ↦ ENNReal.ofReal K * eLpNorm (H n - H') p ν) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hH (.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using h2.add h1)
    (fun _ ↦ bot_le) fun n ↦ ?_
  have h3 : ((fun x ↦ c n x • H n x) - fun x ↦ c' x • H' x) = (fun x ↦ c n x • (H n - H') x) +
      ((fun x ↦ c n x • H' x) - fun x ↦ c' x • H' x) := by
    ext x
    simp [smul_sub]
  rw [h3]
  refine (eLpNorm_add_le hp1).trans (add_le_add_left ?_ _)
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    ((hcm n).smul ((hHm n).sub hH').aestronglyMeasurable)
    ((hK n).mono fun x h ↦ (norm_smul _ _).trans_le (by gcongr)) p

/-- **Fatou's lemma** for a function that lies almost everywhere below all but finitely many terms
of a sequence: a bound for the integrals of the sequence is a bound for its integral. -/
theorem lintegral_le_of_ae_eventually_le {f : α → ℝ≥0∞} {F : ℕ → α → ℝ≥0∞}
    (hF : ∀ n, AEMeasurable (F n) ν) (h : ∀ᵐ x ∂ν, ∀ᶠ n in atTop, f x ≤ F n x) {c : ℝ≥0∞}
    (hc : ∀ n, ∫⁻ x, F n x ∂ν ≤ c) : ∫⁻ x, f x ∂ν ≤ c := by
  refine ((lintegral_mono_ae (h.mono fun x hx ↦ le_liminf_of_le (by isBoundedDefault) hx)).trans
    (lintegral_liminf_le' hF)).trans (liminf_le_of_le (by isBoundedDefault) fun d hd ↦ ?_)
  obtain ⟨n, hn⟩ := hd.exists
  exact hn.trans (hc n)

/-- The integral of a real function is at most the integral of its positive part. -/
theorem ofReal_integral_le_lintegral_ofReal (f : α → ℝ) :
    ENNReal.ofReal (∫ x, f x ∂ν) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂ν := by
  by_cases hf : Integrable f ν
  · rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]
    exact ENNReal.ofReal_le_of_le_toReal (sub_le_self _ ENNReal.toReal_nonneg)
  · rw [integral_undef hf, ENNReal.ofReal_zero]
    exact zero_le

/-- **A term of mean zero may be dropped from a bound**: if `f - M ≤ r` almost everywhere, where
`f` is nonnegative and `M` is integrable with integral zero, then `∫ f ≤ ∫ r`. The integrability of
`f` is not assumed. -/
theorem lintegral_ofReal_le_of_sub_le {f M : α → ℝ} {r : α → ℝ≥0∞} (hf : AEStronglyMeasurable f ν)
    (hf0 : ∀ x, 0 ≤ f x) (hM : Integrable M ν) (hM0 : ∫ x, M x ∂ν = 0) (hr : AEMeasurable r ν)
    (h : ∀ᵐ x ∂ν, ENNReal.ofReal (f x - M x) ≤ r x) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂ν ≤ ∫⁻ x, r x ∂ν := by
  rcases eq_or_ne (∫⁻ x, r x ∂ν) ∞ with h1 | h1
  · exact h1 ▸ le_top
  have hri := integrable_toReal_of_lintegral_ne_top hr h1
  have hfin := ae_lt_top' hr h1
  have hle : ∀ᵐ x ∂ν, f x ≤ (r x).toReal + M x := by
    filter_upwards [h, hfin] with x h2 h3
    exact sub_le_iff_le_add.1 ((ENNReal.ofReal_le_iff_le_toReal h3.ne).1 h2)
  have hfi : Integrable f ν := (hri.add hM).mono' hf (hle.mono fun x hx ↦ by
    rwa [Real.norm_of_nonneg (hf0 x)])
  rw [← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ hf0)]
  refine ENNReal.ofReal_le_of_le_toReal ((integral_mono_ae hfi (hri.add hM) hle).trans_eq ?_)
  exact (integral_add hri hM).trans (by rw [hM0, add_zero, integral_toReal hr hfin])

/-- **Almost sure convergence from a finite sum of integrals**: nonnegative functions whose
integrals have a finite sum tend to zero almost everywhere. -/
theorem ae_tendsto_zero_of_tsum_lintegral_ne_top {F : ℕ → α → ℝ≥0∞}
    (hF : ∀ n, AEMeasurable (F n) ν) (h : ∑' n, ∫⁻ x, F n x ∂ν ≠ ∞) :
    ∀ᵐ x ∂ν, Tendsto (fun n ↦ F n x) atTop (𝓝 0) := by
  rw [← lintegral_tsum hF] at h
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hF) h] with x hx
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne

/-- **Bounded convergence in the mean** of a finite measure: functions with a common bound that tend
to `0` everywhere tend to `0` in the mean. -/
theorem tendsto_lintegral_enorm_of_bounded (ν : Measure α) [IsFiniteMeasure ν] {D : ℕ → α → E}
    {c : ℝ} (hD : ∀ n, AEStronglyMeasurable (D n) ν) (hc : ∀ n z, ‖D n z‖ ≤ c)
    (hlim : ∀ z, Tendsto (fun n ↦ D n z) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫⁻ z, ‖D n z‖ₑ ∂ν) atTop (𝓝 0) := by
  have h := tendsto_lintegral_of_dominated_convergence' (μ := ν) (F := fun n z ↦ ‖D n z‖ₑ)
    (f := fun _ ↦ 0) (fun _ ↦ ENNReal.ofReal c) (fun n ↦ (hD n).eNorm)
    (fun n ↦ .of_forall fun z ↦ by
      beta_reduce
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hc n z))
    (by rw [lintegral_const]; finiteness)
    (.of_forall fun z ↦ by simpa using (hlim z).eNorm)
  rwa [lintegral_zero] at h

/-- The integrals of an integrable function over measurable sets that converge pointwise converge to
the integral over the limit set. -/
theorem tendsto_setIntegral_of_eventually_mem_iff {ι : Type*} {g : α → ℝ}
    (hg : Integrable g ν) {l : Filter ι} [l.IsCountablyGenerated]
    {s : ι → Set α} {S : Set α} (hs : ∀ i, MeasurableSet (s i)) (hS : MeasurableSet S)
    (h : ∀ x, ∀ᶠ i in l, x ∈ s i ↔ x ∈ S) :
    Tendsto (fun i ↦ ∫ x in s i, g x ∂ν) l (𝓝 (∫ x in S, g x ∂ν)) := by
  simp only [← integral_indicator (hs _), ← integral_indicator hS]
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖g x‖)
    (.of_forall fun i ↦ hg.aestronglyMeasurable.indicator (hs i))
    (.of_forall fun i ↦ .of_forall fun x ↦ norm_indicator_le_norm_self g x) hg.norm
    (.of_forall fun x ↦ tendsto_const_nhds.congr' ?_)
  filter_upwards [h x] with i hi
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hi.2 hx)]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hi.1 hx)]

end MathFinLib
