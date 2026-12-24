/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# A benchmark which no fund beats by much

A pension scheme compares its funds with a benchmark. All funds start with the wealth `x`, trade the
same finitely many assets, whose prices may jump, and must not end below zero. Which benchmark is
hard to beat, whatever a fund does and without knowing its strategy?

* **The benchmark.** Take the strategy with the largest expected logarithm of the final wealth. It
  exists, its final wealth is positive, and the mean of `fund / benchmark` is at most one for every
  fund (`exists_benchmark`). The market may be incomplete, so claims can fail to have a hedge.
* **Luck.** So a fund ends with `c` times the benchmark or more with probability at most `1 / c`
  (`prob_beat_le`). A fund which doubles the benchmark has done something with a chance of at most
  one half. For a factor of twenty the chance is at most five per cent, and the scheme may take this
  as evidence that the fund does not keep to the rules above.

For each initial wealth this strategy is the best one for an investor with logarithmic utility. The
theorem of Kramkov and Schachermayer gives its final wealth as `x / Y`, where `Y` is the
dual optimiser.

## Limits

Prices are discounted and there are no costs of trading. The largest expected logarithm has to be
finite for some initial wealth, and the prices need an equivalent local martingale law and have to
be locally bounded. The theorem shows that the benchmark exists. It does not compute it.

## Main results

* `exists_benchmark`: the wealth with the largest expected logarithm is a benchmark.
* `prob_beat_le`: the probability of ending with `c` times the benchmark.

## References

* [D. Kramkov and W. Schachermayer, *The asymptotic elasticity of utility functions and optimal
  investment in incomplete markets*][KramkovSchachermayer1999]
* [J. B. Long, *The numeraire portfolio*][Long1990]

## Tags

benchmark, growth-optimal portfolio, numéraire portfolio, logarithmic utility, incomplete market,
JEL G11, MSC 91G10
-/

@[expose] public section

namespace MathFinLib.Examples.GrowthBenchmark

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

variable {Ω ι : Type*} [Fintype ι] {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsComplete P] {S : ι → ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {x c : ℝ}

/-- **The benchmark.** Let the prices of finitely many assets be locally bounded integrators with an
equivalent local martingale law, for a complete filtration, and let the largest expected logarithm
of the final wealth be finite for some initial wealth. From each initial wealth `x > 0` some
admissible gain `k` attains the largest expected logarithm, the wealth `x + k` is positive, and the
mean of the wealth of any fund divided by `x + k` is at most one. -/
theorem exists_benchmark (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hb : ∀ i, IsLocallyBounded 𝓕 P (Function.uncurry fun t ω ↦ S i t ω - S i 0 ω))
    (hne : (localMartingaleLaws 𝓕 P fun i t ω ↦ S i (min t T) ω - S i 0 ω).Nonempty)
    (hfin : ∃ x, 0 < x ∧ gainUtilityValue P Real.log (admissibleGains 𝓕 P S T) x < ⊤)
    (hx : 0 < x) :
    ∃ k ∈ admissibleGains 𝓕 P S T, (∀ᵐ ω ∂P, 0 < x + k ω) ∧
      erealIntegral P (fun ω ↦ extendedUtility Real.log (x + k ω)) =
        gainUtilityValue P Real.log (admissibleGains 𝓕 P S T) x ∧
      ∀ k' ∈ admissibleGains 𝓕 P S T, (∀ᵐ ω ∂P, 0 ≤ x + k' ω) →
        ∫⁻ ω, ENNReal.ofReal ((x + k' ω) / (x + k ω)) ∂P ≤ 1 := by
  have h := isSuperhedgingPair_admissibleGains hS hb hne
  have hAE : asymptoticElasticity Real.log < 1 := asymptoticElasticity_log.trans_lt zero_lt_one
  have hv := fun z (hz : 0 < z) ↦ h.dualUtilityValue_lt_top isInadaUtility_log hAE hfin hz
  have hy := (h.isInadaUtility_gainUtilityValue isInadaUtility_log hv).deriv_pos hx
  obtain ⟨Y, hY, hpos, -, -, k, hk, hkY, hku, -, hkm, -⟩ :=
    h.exists_optimal_gain isInadaUtility_log hx hv rfl
  set y := deriv (fun x ↦ (gainUtilityValue P Real.log (admissibleGains 𝓕 P S T) x).toReal) x
  have hkY' : ∀ᵐ ω ∂P, x + k ω = (y * Y ω)⁻¹ := by
    filter_upwards [hkY, hpos] with ω h1 h2
    rw [h1, inverseMarginal_log (mul_pos hy h2)]
  have hxy : 1 = x * y := by
    rw [← hkm, ← integral_congr_ae (f := fun _ ↦ (1 : ℝ))]
    · simp
    · filter_upwards [hkY', hpos] with ω h1 h2
      rw [h1, inv_mul_cancel₀ (mul_pos hy h2).ne']
  refine ⟨k, hk, ?_, hku, fun k' hk' h0 ↦ ?_⟩
  · filter_upwards [hkY', hpos] with ω h1 h2
    rw [h1]
    exact inv_pos.2 (mul_pos hy h2)
  · refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (hY.2 _ (h.add_div_mem_polarL0 hx hk' h0))
    filter_upwards [hkY'] with ω h1
    rw [h1, div_inv_eq_mul, eq_div_of_mul_eq hx.ne' ((mul_comm y x).trans hxy.symm)]
    congr 1
    ring

omit [IsProbabilityMeasure P] in
/-- **A fund ends with `c` times the benchmark or more with probability at most `1 / c`.** Here `B`
is the final wealth of the benchmark and `W` that of the fund. -/
theorem prob_beat_le {B W : Ω → ℝ} (hW : AEMeasurable W P) (hB : AEMeasurable B P)
    (hpos : ∀ᵐ ω ∂P, 0 < B ω) (h : ∫⁻ ω, ENNReal.ofReal (W ω / B ω) ∂P ≤ 1) (hc : 0 < c) :
    P {ω | c * B ω ≤ W ω} ≤ ENNReal.ofReal (1 / c) := by
  have h1 : P {ω | c * B ω ≤ W ω} ≤ P {ω | ENNReal.ofReal c ≤ ENNReal.ofReal (W ω / B ω)} := by
    refine measure_mono_ae ?_
    filter_upwards [hpos] with ω h1 h2
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ h1).2 h2)
  refine h1.trans ((meas_ge_le_lintegral_div (hW.div hB).ennreal_ofReal
    (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top).trans ?_)
  rw [ENNReal.ofReal_div_of_pos hc, ENNReal.ofReal_one]
  exact ENNReal.div_le_div_right h _

end MathFinLib.Examples.GrowthBenchmark
