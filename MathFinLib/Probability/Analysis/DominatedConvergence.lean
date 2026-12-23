/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Dominated convergence in `Lᵖ`, and a form of Fatou's lemma

The domination assumption makes the `p`th powers of the errors uniformly
bounded by a single integrable function. This argument works for arbitrary
measures and all finite exponents, including `0 < p < 1`.

Fatou's lemma is stated for a function that a sequence eventually dominates, the form in which a
localisation removes its stopping times.

## Main results

* `MathFinLib.tendsto_eLpNorm_sub_of_dominated_convergence` gives convergence of
  the `Lᵖ` seminorm of the error to zero.
* `MathFinLib.lintegral_le_of_ae_eventually_le`: a bound for the integrals of a sequence is one for
  the integral of a function below almost all of its terms.
* `MathFinLib.ae_tendsto_zero_of_tsum_lintegral_ne_top`: functions with a finite sum of integrals
  tend to zero almost everywhere.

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

/-- **Fatou's lemma** for a function that lies almost everywhere below all but finitely many terms
of a sequence: a bound for the integrals of the sequence is a bound for its integral. -/
theorem lintegral_le_of_ae_eventually_le {f : α → ℝ≥0∞} {F : ℕ → α → ℝ≥0∞}
    (hF : ∀ n, AEMeasurable (F n) ν) (h : ∀ᵐ x ∂ν, ∀ᶠ n in atTop, f x ≤ F n x) {c : ℝ≥0∞}
    (hc : ∀ n, ∫⁻ x, F n x ∂ν ≤ c) : ∫⁻ x, f x ∂ν ≤ c := by
  refine ((lintegral_mono_ae (h.mono fun x hx ↦ le_liminf_of_le (by isBoundedDefault) hx)).trans
    (lintegral_liminf_le' hF)).trans (liminf_le_of_le (by isBoundedDefault) fun d hd ↦ ?_)
  obtain ⟨n, hn⟩ := hd.exists
  exact hn.trans (hc n)

/-- **Almost sure convergence from a finite sum of integrals**: nonnegative functions whose
integrals have a finite sum tend to zero almost everywhere. -/
theorem ae_tendsto_zero_of_tsum_lintegral_ne_top {F : ℕ → α → ℝ≥0∞}
    (hF : ∀ n, AEMeasurable (F n) ν) (h : ∑' n, ∫⁻ x, F n x ∂ν ≠ ∞) :
    ∀ᵐ x ∂ν, Tendsto (fun n ↦ F n x) atTop (𝓝 0) := by
  rw [← lintegral_tsum hF] at h
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hF) h] with x hx
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne

end MathFinLib
