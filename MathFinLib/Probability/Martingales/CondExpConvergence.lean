/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Martingale.Basic

/-!
# Sequences of conditional expectations

Two facts about conditional expectations along a sequence. If nonnegative integrable random
variables have conditional expectations, given one fixed σ-algebra, that tend to zero almost
surely, then the variables tend to zero in measure. For a real supermartingale, the conditional
expectations of its later values given the information at a fixed date are almost surely
nonincreasing in the later date.

## Main results

* `tendstoInMeasure_of_condExp_zero`: almost sure vanishing of conditional expectations of
  nonnegative variables implies convergence to zero in measure.
* `condExp_antitone_of_supermartingale`: `n ↦ μ[Y (t + n) | ℱ t]` is almost surely antitone.

## References

* [P. Billingsley, *Probability and Measure*][Billingsley1995], §16 and §34.

## Tags

conditional expectation, convergence in measure, supermartingale, MSC 60G42
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory Filter
open scoped Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Nonnegative integrable variables whose conditional expectations given a fixed σ-algebra
tend to zero almost surely tend to zero in measure. -/
theorem tendstoInMeasure_of_condExp_zero [IsFiniteMeasure μ] {m₀ : MeasurableSpace Ω}
    (hm₀ : m₀ ≤ mΩ) {X : ℕ → Ω → ℝ} (hX : ∀ n, Integrable (X n) μ)
    (hnn : ∀ n, 0 ≤ᵐ[μ] X n)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ μ[X n | m₀] ω) atTop (𝓝 0)) :
    TendstoInMeasure μ X atTop (0 : Ω → ℝ) := by
  let Z (n : ℕ) (ω : Ω) := min (X n ω) 1
  let G (n : ℕ) (ω : Ω) := min (μ[X n | m₀] ω) 1
  have hZi (n : ℕ) : Integrable (Z n) μ := (hX n).inf (integrable_const 1)
  have hZnn (n : ℕ) : 0 ≤ᵐ[μ] Z n :=
    (hnn n).mono fun _ hx ↦ le_min hx zero_le_one
  have hGnn (n : ℕ) : 0 ≤ᵐ[μ] G n :=
    (condExp_nonneg (m := m₀) (hnn n)).mono fun _ hx ↦ le_min hx zero_le_one
  have hGi (n : ℕ) : Integrable (G n) μ := integrable_condExp.inf (integrable_const 1)
  have hGiLim : Tendsto (fun n ↦ ∫ ω, G n ω ∂μ) atTop (𝓝 0) := by
    simpa only [Pi.zero_apply, integral_zero] using tendsto_integral_of_dominated_convergence
      (μ := μ) (F := G) (f := (0 : Ω → ℝ)) (fun _ ↦ 1)
      (fun n ↦ (hGi n).aestronglyMeasurable) (integrable_const 1)
      (fun n ↦ (hGnn n).mono fun ω hω ↦ by rw [Real.norm_of_nonneg hω]; exact min_le_right _ _)
      (hlim.mono fun ω hω ↦ by
        change Tendsto (fun n ↦ min (μ[X n | m₀] ω) 1) atTop (𝓝 0)
        simpa only [min_eq_left (zero_le_one : (0 : ℝ) ≤ 1)] using
          hω.min (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1)))
  have hZiLim : Tendsto (fun n ↦ ∫ ω, Z n ω ∂μ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hGiLim
    · exact fun n ↦ integral_nonneg_of_ae (hZnn n)
    · intro n
      change (∫ ω, Z n ω ∂μ) ≤ ∫ ω, G n ω ∂μ
      rw [← integral_condExp (m := m₀) hm₀]
      refine integral_mono_ae integrable_condExp (hGi n) ?_
      have ha := condExp_mono (m := m₀) (hZi n) (hX n) (ae_of_all _ fun _ ↦ min_le_left _ _)
      have hb := condExp_mono (m := m₀) (hZi n) (integrable_const 1)
        (ae_of_all _ fun _ ↦ min_le_right _ _)
      rw [condExp_const hm₀] at hb
      filter_upwards [ha, hb] with ω haω hbω
      exact le_min haω hbω
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have hd : 0 < min ε (1 : ℝ) := lt_min hε zero_lt_one
  have hU : Tendsto (fun n ↦ (∫ ω, Z n ω ∂μ) / min ε 1) atTop (𝓝 0) := by
    simpa only [zero_div] using hZiLim.div_const (min ε 1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU (fun _ ↦ by positivity)
  intro n
  calc
    _ ≤ μ.real {ω | min ε 1 ≤ Z n ω} := by
      apply ENNReal.toReal_mono (measure_ne_top _ _)
      apply measure_mono_ae
      filter_upwards [hnn n] with ω hω
      intro h
      change ε ≤ ‖X n ω - 0‖ at h
      rw [sub_zero, Real.norm_of_nonneg hω] at h
      exact min_le_min h le_rfl
    _ ≤ _ := (le_div_iff₀ hd).2 (by
      rw [mul_comm]
      exact mul_meas_ge_le_integral_of_nonneg (hZnn n) (hZi n) _)

/-- The conditional expectations of the later values of a real supermartingale, given the
information at date `t`, are almost surely antitone in the later date. -/
theorem condExp_antitone_of_supermartingale {ℱ : Filtration ℕ mΩ} [SigmaFiniteFiltration μ ℱ]
    {Y : ℕ → Ω → ℝ} (hY : Supermartingale Y ℱ μ) (t : ℕ) :
    ∀ᵐ ω ∂μ, Antitone (fun n ↦ μ[Y (t + n) | ℱ t] ω) := by
  have h (n : ℕ) :
      μ[Y (t + (n + 1)) | ℱ t] ≤ᵐ[μ] μ[Y (t + n) | ℱ t] := by
    have hs := hY.condExp_ae_le (Nat.add_le_add_left (Nat.le_succ n) t)
    have htower : μ[μ[Y (t + (n + 1)) | ℱ (t + n)] | ℱ t] =ᵐ[μ]
        μ[Y (t + (n + 1)) | ℱ t] :=
      condExp_condExp_of_le (ℱ.mono (Nat.le_add_right t n)) (ℱ.le (t + n))
    exact htower.symm.le.trans (condExp_mono integrable_condExp (hY.integrable _) hs)
  filter_upwards [ae_all_iff.2 h] with ω hω
  exact antitone_nat_of_succ_le hω

end MathFinLib
