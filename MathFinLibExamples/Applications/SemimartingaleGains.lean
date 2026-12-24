/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Gains from trading a stock whose random part stops at a random time

The stock is `X_t = x₀ + σ B_{t∧τ} + μ t`: a driver `B`, any martingale with continuous paths
started at `0`, stopped at a stopping time `τ`, plus a drift which goes on. A position `φ(X_t)`,
`φ` bounded and continuous, is held continuously. The trading gains `∫ φ(X) dX` exist as a
continuous adapted process, and rebalancing on the dyadic dates converges to them uniformly on
`[0, T]` in probability.

A holding which is `1` on rational dates and `0` otherwise shows why left-point sums are only
claimed for left-continuous holdings: along the grid `i/n` it earns `X₁ − X₀`, while its integral
is `0`.

## Main results

* `rebalancing_converges`: existence of the gains and convergence of the discrete strategy.
* `rational_dates_sum`, `rational_dates_integral`: the boundary example.

## References

* [I. Karatzas and S. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991], §3.3

## Tags

stochastic integral, discrete rebalancing, semimartingale, trading gains, JEL G13, MSC 60H05
-/

@[expose] public section

namespace MathFinLib.Examples.SemimartingaleGains

open MeasureTheory ProbabilityTheory Filter Set MathFinLib
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsComplete P] {B : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0}

/-- The stock: driver `B` stopped at `τ`, volatility `σ`, drift `μ`. -/
noncomputable def stock (B : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (x₀ σ μ : ℝ) (t : ℝ≥0)
    (ω : Ω) : ℝ :=
  x₀ + σ * stoppedProcess B τ t ω + μ * t

omit [𝓕.IsComplete P] in
/-- The stock is a continuous semimartingale. -/
theorem stock_decomposition (hBm : Martingale B 𝓕 P) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (hB0 : ∀ ω, B 0 ω = 0) (hτ : IsStoppingTime 𝓕 τ) (x₀ σ μ : ℝ) :
    IsSemimartingaleDecomposition 𝓕 P (stock B τ x₀ σ μ) (σ • stoppedProcess B τ)
      (fun t _ ↦ μ * t) := by
  have hm := martingale_stoppedProcess_of_zero hBm hBc hB0 hτ
  have hc (ω : Ω) : Continuous fun t ↦ (σ • stoppedProcess B τ) t ω :=
    (continuous_stoppedProcess hBc τ ω).const_smul σ
  have h0 (ω : Ω) : (σ • stoppedProcess B τ) 0 ω = 0 := by
    simp only [Pi.smul_apply, stoppedProcess, untopA_min_zero, hB0, smul_zero]
  have hinc (a : ℝ) (ha : 0 ≤ a) : IsIncreasingProcess 𝓕 fun t (_ : Ω) ↦ a * (t : ℝ) :=
    { adapted := fun _ ↦ stronglyMeasurable_const
      continuous := fun _ ↦ continuous_const.mul NNReal.continuous_coe
      zero := fun _ ↦ by simp
      mono := fun _ _ _ h ↦ mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 h) ha }
  have hF : IsFiniteVariationProcess 𝓕 fun t (_ : Ω) ↦ μ * (t : ℝ) := by
    have e : (fun (t : ℝ≥0) (_ : Ω) ↦ μ * (t : ℝ))
        = (fun (t : ℝ≥0) (_ : Ω) ↦ max μ 0 * (t : ℝ))
          - fun (t : ℝ≥0) (_ : Ω) ↦ max (-μ) 0 * (t : ℝ) := by
      funext t ω
      simp only [Pi.sub_apply, ← sub_mul, max_zero_sub_max_neg_zero_eq_self]
    rw [e]
    exact (hinc _ (le_max_right _ _)).isFiniteVariationProcess_sub (hinc _ (le_max_right _ _))
  refine ⟨Locally.of_prop ⟨hm.smul σ, fun ω ↦ (hc ω).isCadlag⟩, (hm.smul σ).stronglyAdapted,
    hc, h0, hF, fun t ω ↦ ?_⟩
  have h : stoppedProcess B τ 0 ω = 0 := by simp only [stoppedProcess, untopA_min_zero, hB0]
  simp only [stock, h, Pi.smul_apply, smul_eq_mul, mul_zero, add_zero, NNReal.coe_zero]

/-- **Discrete rebalancing converges to the continuous gains.** For a bounded continuous position
rule `φ` there is a continuous process `Y`, the gains `∫ φ(X) dX`, and the gains of holding
`φ(X_{tᵢ})` between the dyadic dates `tᵢ = i 2⁻ᵏ` converge to `Y` uniformly on `[0, T]` in
probability. -/
theorem rebalancing_converges (hBm : Martingale B 𝓕 P) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (hB0 : ∀ ω, B 0 ω = 0) (hτ : IsStoppingTime 𝓕 τ) (x₀ σ μ : ℝ) {φ : ℝ → ℝ}
    (hφ : Continuous φ) {K : ℝ} (hK : ∀ x, |φ x| ≤ K) :
    ∃ Y : ℝ≥0 → Ω → ℝ,
      IsSemimartingaleIntegral 𝓕 P (stock B τ x₀ σ μ)
        (fun z ↦ φ (stock B τ x₀ σ μ z.1 z.2)) Y ∧
      ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → Tendsto (fun k : ℕ ↦ P {ω | ∃ u ≤ T,
        ε ≤ |∑ i ∈ Finset.range (k * 2 ^ k), φ (stock B τ x₀ σ μ (i / 2 ^ k) ω)
            * (stock B τ x₀ σ μ (min ((i + 1 : ℕ) / 2 ^ k) u) ω
              - stock B τ x₀ σ μ (min (i / 2 ^ k) u) ω) - Y u ω|}) atTop (𝓝 0) := by
  have hX := stock_decomposition (P := P) hBm hBc hB0 hτ x₀ σ μ
  set X := stock B τ x₀ σ μ with hXdef
  have had : StronglyAdapted 𝓕 fun t ω ↦ φ (X t ω) := fun t ↦ by
    have e : X t = fun ω ↦ x₀ + σ * stoppedProcess B τ t ω + μ * t := rfl
    have h : StronglyMeasurable[𝓕 t] (X t) := by
      rw [e]
      exact (stronglyMeasurable_const.add (((stronglyAdapted_stoppedProcess
        hBm.stronglyAdapted (fun ω ↦ (hBc ω).isRightContinuous) hτ) t).const_mul σ)).add
          stronglyMeasurable_const
    exact hφ.comp_stronglyMeasurable h
  have hXc (ω : Ω) : Continuous fun t ↦ X t ω :=
    (continuous_const.add ((continuous_stoppedProcess hBc τ ω).const_mul σ)).add
      (NNReal.continuous_coe.const_mul μ)
  have hlc (ω : Ω) (a : ℝ≥0) : ContinuousWithinAt (fun t ↦ φ (X t ω)) (Iio a) a :=
    (hφ.comp (hXc ω)).continuousWithinAt
  have hHm : StronglyMeasurable[𝓕.predictable] fun z : ℝ≥0 × Ω ↦ φ (X z.1 z.2) :=
    had.isStronglyPredictable_of_leftContinuous hlc
  obtain ⟨Y, -, -, hY, -⟩ :=
    hX.exists_integral hHm (isLocallyBounded_of_bounded (c := K) fun z ↦ hK _)
  exact ⟨Y, hY, fun T ε hε ↦
    IsSemimartingaleIntegral.tendsto_measure_leftPointSum hX had hlc hY T hε⟩

/-- Along the grid `i/n` a holding equal to `1` on rational dates earns the whole increment. -/
theorem rational_dates_sum (X : ℝ≥0 → ℝ) (n : ℕ) (hn : n ≠ 0) :
    ∑ i ∈ Finset.range n, (range ((↑) : ℚ≥0 → ℝ≥0)).indicator (fun _ ↦ (1 : ℝ)) (i / n)
      * (X ((i + 1 : ℕ) / n) - X (i / n)) = X 1 - X 0 := by
  have h (i : ℕ) : (range ((↑) : ℚ≥0 → ℝ≥0)).indicator (fun _ ↦ (1 : ℝ)) (i / n) = 1 :=
    indicator_of_mem (show (i / n : ℝ≥0) ∈ range ((↑) : ℚ≥0 → ℝ≥0) from
      ⟨i / n, by push_cast; rfl⟩) _
  simp only [h, one_mul]
  rw [Finset.sum_range_sub fun i : ℕ ↦ X (i / n), Nat.cast_zero, zero_div,
    div_self (Nat.cast_ne_zero.2 hn)]

/-- The integral of the same holding against the stock is `0`. -/
theorem rational_dates_integral (hBm : Martingale B 𝓕 P) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (hB0 : ∀ ω, B 0 ω = 0) (hτ : IsStoppingTime 𝓕 τ) (x₀ σ μ : ℝ) :
    IsSemimartingaleIntegral 𝓕 P (stock B τ x₀ σ μ)
      (fun z ↦ (range ((↑) : ℚ≥0 → ℝ≥0)).indicator (fun _ ↦ 1) z.1) 0 :=
  have : Countable ℚ≥0 := Subtype.countable
  (stock_decomposition hBm hBc hB0 hτ x₀ σ μ).isSemimartingaleIntegral_indicator_countable
    (countable_range _)

end MathFinLib.Examples.SemimartingaleGains
