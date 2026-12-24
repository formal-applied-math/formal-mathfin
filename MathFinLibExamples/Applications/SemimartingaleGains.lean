/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Gains from trading a stock with continuous paths

A position `φ(X_t)`, `φ` bounded and continuous, is held continuously in a stock `X`. If `X` is a
continuous semimartingale, the trading gains `∫ φ(X) dX` exist as a continuous adapted process, and
rebalancing on the dyadic dates converges to them uniformly on `[0, T]` in probability. Three
stocks:

* `X_t = x₀ + σ B_{t∧τ} + μ t`: a driver `B`, any martingale with continuous paths started at `0`,
  stopped at a stopping time `τ`, plus a drift which goes on.
* `dX = a dt + ∑ⱼ σⱼ dBʲ` on `[0, T]`, with coefficients that are only integrable along the paths.
* A Brownian motion. Here the gains are the Itô integral `∫ φ(B) dB`.

A holding which is `1` on rational dates and `0` otherwise shows why left-point sums are only
claimed for left-continuous holdings: along the grid `i/n` it earns `X₁ − X₀`, while its integral
is `0`.

## Main results

* `exists_gains`: existence of the gains and convergence of the discrete strategy for a continuous
  semimartingale; `rebalancing_converges` and `rebalancing_converges_of_hasItoDifferential` for the
  first two stocks.
* `rebalancing_converges_localItoMod`: for a Brownian motion the limit is the Itô integral.
* `rational_dates_sum`, `rational_dates_integral`: the boundary example.

## References

* [I. Karatzas and S. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991], §3.3

## Tags

stochastic integral, discrete rebalancing, semimartingale, trading gains, JEL G13, MSC 60H05
-/

@[expose] public section

namespace MathFinLib.Examples.SemimartingaleGains

open MeasureTheory ProbabilityTheory Filter Set MathFinLib
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.LocalIto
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

/-- **Discrete rebalancing converges to the continuous gains.** Let the price `X` be a continuous
semimartingale. For a bounded continuous position rule `φ` there is a continuous process `Y`, the
gains `∫ φ(X) dX`, and the gains of holding `φ(X_{tᵢ})` between the dyadic dates `tᵢ = i 2⁻ᵏ`
converge to `Y` uniformly on `[0, T]` in probability. -/
theorem exists_gains {X M F : ℝ≥0 → Ω → ℝ} (hX : IsSemimartingaleDecomposition 𝓕 P X M F)
    (h0 : StronglyMeasurable[𝓕 0] (X 0)) {φ : ℝ → ℝ} (hφ : Continuous φ) {K : ℝ}
    (hK : ∀ x, |φ x| ≤ K) :
    ∃ Y : ℝ≥0 → Ω → ℝ, IsSemimartingaleIntegral 𝓕 P X (fun z ↦ φ (X z.1 z.2)) Y ∧
      ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → Tendsto (fun k : ℕ ↦ P {ω | ∃ u ≤ T,
        ε ≤ |∑ i ∈ Finset.range (k * 2 ^ k), φ (X (i / 2 ^ k) ω)
            * (X (min ((i + 1 : ℕ) / 2 ^ k) u) ω - X (min (i / 2 ^ k) u) ω) - Y u ω|})
          atTop (𝓝 0) := by
  have had : StronglyAdapted 𝓕 fun t ω ↦ φ (X t ω) := fun t ↦ by
    have h : StronglyMeasurable[𝓕 t] (X t) := by
      rw [show X t = X 0 + M t + F t from funext (hX.eq_add t)]
      exact ((h0.mono (𝓕.mono zero_le)).add (hX.adapted t)).add (hX.finiteVariation.adapted t)
    exact hφ.comp_stronglyMeasurable h
  have hXc (ω : Ω) : Continuous fun t ↦ X t ω :=
    ((continuous_const.add (hX.continuous ω)).add (hX.finiteVariation.continuous ω)).congr
      fun t ↦ (hX.eq_add t ω).symm
  have hlc (ω : Ω) (a : ℝ≥0) : ContinuousWithinAt (fun t ↦ φ (X t ω)) (Iio a) a :=
    (hφ.comp (hXc ω)).continuousWithinAt
  have hHm : StronglyMeasurable[𝓕.predictable] fun z : ℝ≥0 × Ω ↦ φ (X z.1 z.2) :=
    had.isStronglyPredictable_of_leftContinuous hlc
  obtain ⟨Y, -, -, hY, -⟩ :=
    hX.exists_integral hHm (isLocallyBounded_of_bounded (c := K) fun z ↦ hK _)
  exact ⟨Y, hY, fun T ε hε ↦
    IsSemimartingaleIntegral.tendsto_measure_leftPointSum hX had hlc hY T hε⟩

/-- **The stock with a random part that stops.** The gains exist and discrete rebalancing converges
to them. -/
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
  refine exists_gains (stock_decomposition hBm hBc hB0 hτ x₀ σ μ) ?_ hφ hK
  have e : stock B τ x₀ σ μ 0 = fun _ ↦ x₀ := by
    funext ω
    simp [stock, stoppedProcess, untopA_min_zero, hB0]
  exact e ▸ stronglyMeasurable_const

/-- **A stock given by its Itô differential.** Let `dX = a dt + ∑ⱼ σⱼ dBʲ` on `[0, T]`. On `[0, T]`
the price is a continuous semimartingale `Z`, the gains `∫ φ(Z) dZ` exist, and discrete rebalancing
converges to them. No moment of the price or of its coefficients is assumed. -/
theorem rebalancing_converges_of_hasItoDifferential {J : Type*} [Fintype J]
    {W : J → ℝ≥0 → Ω → ℝ} {hW : IsBrownianFamily W 𝓕 P} (hWc : ∀ j ω, Continuous fun t ↦ W j t ω)
    {T : ℝ≥0} {X a : ℝ≥0 → Ω → ℝ} {σ : J → ℝ≥0 → Ω → ℝ} (hX : HasItoDifferential hW T X a σ)
    {φ : ℝ → ℝ} (hφ : Continuous φ) {K : ℝ} (hK : ∀ x, |φ x| ≤ K) :
    ∃ Z Y : ℝ≥0 → Ω → ℝ, (∀ᵐ ω ∂P, ∀ t ≤ T, Z t ω = X t ω) ∧
      IsSemimartingaleIntegral 𝓕 P Z (fun z ↦ φ (Z z.1 z.2)) Y ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun k : ℕ ↦ P {ω | ∃ u ≤ T,
        ε ≤ |∑ i ∈ Finset.range (k * 2 ^ k), φ (Z (i / 2 ^ k) ω)
            * (Z (min ((i + 1 : ℕ) / 2 ^ k) u) ω - Z (min (i / 2 ^ k) u) ω) - Y u ω|})
          atTop (𝓝 0) := by
  obtain ⟨Z, M, F, hZ, hZ0, hZX, -, -⟩ := hX.exists_isSemimartingaleDecomposition
    (ItoLocalMartingale.nullsAlg_le_of_isComplete 0) hWc
  obtain ⟨Y, hY, h⟩ := exists_gains hZ hZ0 hφ hK
  exact ⟨Z, Y, hZX, hY, fun ε hε ↦ h T ε hε⟩

/-- **For a Brownian motion the gains are the Itô integral.** Holding `φ(B_{tᵢ})` between the dyadic
dates earns, in the limit, `∫ φ(B) dB`, the integral built from the isometry. -/
theorem rebalancing_converges_localItoMod (hB : IsFilteredPreBrownian B 𝓕 P)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hB0 : ∀ ω, B 0 ω = 0) {φ : ℝ → ℝ} (hφ : Continuous φ)
    {K : ℝ} (hK : ∀ x, |φ x| ≤ K) {T : ℝ≥0}
    (h : PathwiseSquareIntegrable 𝓕 T fun t ω ↦ φ (B t ω)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k : ℕ ↦ P {ω | ∃ u ≤ T,
      ε ≤ |∑ i ∈ Finset.range (k * 2 ^ k), φ (B (i / 2 ^ k) ω)
          * (B (min ((i + 1 : ℕ) / 2 ^ k) u) ω - B (min (i / 2 ^ k) u) ω)
            - localItoMod hB h u ω|}) atTop (𝓝 0) := by
  have hF : IsFiniteVariationProcess 𝓕 (0 : ℝ≥0 → Ω → ℝ) :=
    { adapted := fun _ ↦ stronglyMeasurable_const
      continuous := fun _ ↦ continuous_const
      zero := fun _ ↦ rfl
      boundedVariation := fun _ ↦ (monotone_const.monotoneOn _).locallyBoundedVariationOn }
  have hX : IsSemimartingaleDecomposition 𝓕 P B B 0 :=
    ⟨.of_prop ⟨hB.isMarkovMartingale.martingale, fun ω ↦ (hBc ω).isCadlag⟩, hB.stronglyAdapted,
      hBc, hB0, hF, fun t ω ↦ by simp [hB0]⟩
  obtain ⟨Y, hY, hlim⟩ := exists_gains hX (hB.stronglyAdapted 0) hφ hK
  obtain ⟨I, hI, -⟩ := hX.exists_isIntegralOperator
  have hb : IsLocallyBounded 𝓕 P fun z : ℝ≥0 × Ω ↦ φ (B z.1 z.2) :=
    isLocallyBounded_of_bounded (c := K) fun z ↦ hK _
  have h1 := ((hX.isSemimartingaleIntegral_iff hI h.predictable hb).1 hY).2.2
  have h2 : ∀ᵐ ω ∂P, ∀ t ≤ T, localItoMod hB h t ω = I (fun z ↦ φ (B z.1 z.2)) t ω :=
    hI.localItoMod_ae_eq hB hBc hb h
  refine (hlim T ε hε).congr fun k ↦ measure_congr (eventuallyEqSet_iff.2 ?_)
  filter_upwards [h1, h2] with ω h1 h2
  refine exists_congr fun u ↦ and_congr_right fun hu ↦ ?_
  rw [h1 u, h2 u hu]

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
