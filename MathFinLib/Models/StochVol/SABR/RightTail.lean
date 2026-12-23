/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Models.StochVol.SABR.WellPosedness
public import MathFinLib.Models.StochVol.SABR.LowerBound

/-!
# The right tail of absorbed SABR with nonpositive correlation

For the SABR model absorbed at zero with `β ∈ (0, 1)`, `ρ ∈ (-1, 0]` and `ν, α, f₀, T > 0`, driven
by Brownian motions with continuous paths,

`-log P(F_T ≥ f₀ eᵏ) = c₋ k² + c_{3/2} k ^ (3 / 2) + O(k ^ (4 / 3))`, `k → ∞`,

with `c₋ = (1 - β)² / (2 ν² T (1 - ρ²))` and
`c_{3/2} = √(2 β) (1 - β) |ρ| / (ν (1 - ρ²) √T)`. The upper bound for the probability comes from a
supersolution, a power of the radius times `e ^ (-c t)`, and the lower bound from a subsolution in a
moving tube, used up to the exit from a set with compact closure. The theorems hold for every
absorbed solution, on any filtered space, and a solution exists (`exists_sabr_right_tail`).

For `ρ < 0` the expansion with its constant is Conjecture 8.1 of Cao and Huang. For `ρ = 0` the
constant `c_{3/2}` is zero, and the theorem says that the next term is `O(k ^ (4 / 3))`. The
reduction is also theirs. In their Section 8.1 the reduction of the generator to the ratio of the
Lamperti coordinate to the volatility is exact, and so is the Gaussian law of the logarithmic radius
given the path of the ratio; the localization in a tube of width `λ ^ (-5 / 8)` and the inversion to
a tail are formal. The first public written account of a proof is Liu's (December 2026), with the
error `O(k ^ (5 / 4))` for `ρ < 0`. The proof here, by axknxla, is later, independent
and different: it uses two comparison functions.

Not proved here: an error smaller than `O(k ^ (4 / 3))`, any term after `k ^ (3 / 2)`, the case
`ρ > 0`, an expansion of the implied volatility, and the martingale property of the forward.

## Main results

* `sabr_right_tail_isBigO`: the expansion with the error `O(k ^ (4 / 3))`.
* `sabr_right_tail_isLittleO`: the expansion with the error `o(k ^ (3 / 2))`.
* `sabr_right_tail_ge`: the case `P(F_T ≥ f₀ eᵏ)`, as in the conjecture.
* `sabr_right_tail`: the same for `P(F_T > f₀ eᵏ)`.
* `exists_sabr_right_tail`: a space with an absorbed SABR process whose tail has the expansion.
* `price_digitalCall_isBigO`: the expansion of the price of a digital call for far strikes, in a
  market with numéraire `1`. The price is a tail probability (`price_digitalCall_eq`).

## References

* [Hagan et al., *Managing smile risk*][HaganKumarLesniewskiWoodward2002], for the model
* [Z. Cao and S. Huang, *The Right Wing of the SABR Smile with an Absorbing
  Boundary*][CaoHuang2026], Conjecture 8.1
* [Z. Liu, *The second term in the right tail of absorbed SABR*][Liu2026SABR], Theorem 1.1

## Tags

SABR model, tail asymptotics, digital call, absorption at zero, MSC 60J60, MSC 91G20
-/

@[expose] public section

noncomputable section
namespace MathFinLib.SABR

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open MathFinLib.Contracts MathFinLib.FilteredIto.CommonNoise
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {Z Z' F : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {β ν ρ α f₀ : ℝ}
  {hβ' : 0 ≤ β} {hρ : |ρ| ≤ 1}

/-- **The right tail of absorbed SABR**, with the error `O(k ^ (4 / 3))`, for the probabilities of
any events between `F_T > f₀ eᵏ` and `F_T ≥ f₀ eᵏ`. The parameters satisfy `β ∈ (0, 1)`,
`ρ ∈ (-1, 0]` and `ν, α, f₀, T > 0`, and all paths of the two Brownian motions are continuous. -/
theorem sabr_right_tail_isBigO (h : IsBrownianFamily ![Z, Z'] ℱ μ)
    (hZc : ∀ ω, Continuous fun t ↦ Z t ω) (hZc' : ∀ ω, Continuous fun t ↦ Z' t ω)
    (hβ : 0 < β) (hβ1 : β < 1) (hρ1 : -1 < ρ) (hρ0 : ρ ≤ 0) (hν : 0 < ν) (hα : 0 < α)
    (hf₀ : 0 < f₀) (hT : 0 < T)
    (hF : IsAbsorbedSABR h hZc hβ' hρ ν α f₀ T F)
    {E : ℝ → Set Ω} (hE : ∀ k, {ω | f₀ * Real.exp k < F T ω} ⊆ E k)
    (hE' : ∀ k, E k ⊆ {ω | f₀ * Real.exp k ≤ F T ω}) :
    (fun k : ℝ ↦ -Real.log (μ.real (E k))
        - (leadingCoeff β ν ρ T * k ^ 2 + singularCoeff β ν ρ T * k ^ (3 / 2 : ℝ)))
      =O[atTop] fun k ↦ k ^ (4 / 3 : ℝ) := by
  obtain ⟨C, K, hC⟩ := hF.tail_upper_bound hZc' hβ hβ1 hρ1 hρ0 hν hα hf₀ hT
  obtain ⟨C', K', hC'⟩ := hF.tail_lower_bound hZc' hβ hβ1 hρ1 hρ0 hν hα hf₀ hT
  refine IsBigO.of_bound (|C| + |C'|) ?_
  filter_upwards [eventually_ge_atTop K, eventually_ge_atTop K', eventually_ge_atTop 1]
    with k h1 h2 h3
  have hlow := (hC' k h2).trans (measureReal_mono (hE k))
  have hP := (Real.exp_pos _).trans_le hlow
  have a1 := (Real.log_le_iff_le_exp hP).2 ((measureReal_mono (hE' k)).trans (hC k h1))
  have a2 := (Real.le_log_iff_exp_le hP).2 hlow
  have hk : k ≤ k ^ (4 / 3 : ℝ) := Real.self_le_rpow_of_one_le h3 (by norm_num)
  have hk0 : 0 ≤ k ^ (4 / 3 : ℝ) := by positivity
  have b1 : C * k ≤ |C| * k ^ (4 / 3 : ℝ) :=
    mul_le_mul (le_abs_self C) hk (by linarith) (abs_nonneg C)
  have b2 := mul_le_mul_of_nonneg_right (le_abs_self C') hk0
  have b3 := mul_nonneg (abs_nonneg C) hk0
  have b4 := mul_nonneg (abs_nonneg C') hk0
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hk0, abs_le]
  constructor <;> linarith

/-- The expansion with the error `o(k ^ (3 / 2))`, for the probabilities of any events between
`F_T > f₀ eᵏ` and `F_T ≥ f₀ eᵏ`, under the hypotheses of `sabr_right_tail_isBigO`. -/
theorem sabr_right_tail_isLittleO (h : IsBrownianFamily ![Z, Z'] ℱ μ)
    (hZc : ∀ ω, Continuous fun t ↦ Z t ω) (hZc' : ∀ ω, Continuous fun t ↦ Z' t ω)
    (hβ : 0 < β) (hβ1 : β < 1) (hρ1 : -1 < ρ) (hρ0 : ρ ≤ 0) (hν : 0 < ν) (hα : 0 < α)
    (hf₀ : 0 < f₀) (hT : 0 < T)
    (hF : IsAbsorbedSABR h hZc hβ' hρ ν α f₀ T F)
    {E : ℝ → Set Ω} (hE : ∀ k, {ω | f₀ * Real.exp k < F T ω} ⊆ E k)
    (hE' : ∀ k, E k ⊆ {ω | f₀ * Real.exp k ≤ F T ω}) :
    (fun k : ℝ ↦ -Real.log (μ.real (E k))
        - (leadingCoeff β ν ρ T * k ^ 2 + singularCoeff β ν ρ T * k ^ (3 / 2 : ℝ)))
      =o[atTop] fun k ↦ k ^ (3 / 2 : ℝ) := by
  refine (sabr_right_tail_isBigO h hZc hZc' hβ hβ1 hρ1 hρ0 hν hα hf₀ hT hF hE
    hE').trans_isLittleO ?_
  refine isLittleO_of_tendsto' ((eventually_gt_atTop 0).mono fun k hk h0 ↦
    absurd h0 (Real.rpow_pos_of_pos hk _).ne') ?_
  refine (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [← Real.rpow_sub hk]
  norm_num

/-- **The right tail of absorbed SABR** (for `ρ < 0` Conjecture 8.1 of Cao and Huang). For
`β ∈ (0, 1)`, `ρ ∈ (-1, 0]` and `ν, α, f₀, T > 0`, for every solution of the model absorbed at zero,
on any filtered probability space with two independent Brownian motions with continuous paths,
`-log P(F_T ≥ f₀ eᵏ) = c₋ k² + c_{3/2} k ^ (3 / 2) + o(k ^ (3 / 2))` as `k → ∞`. -/
theorem sabr_right_tail_ge (h : IsBrownianFamily ![Z, Z'] ℱ μ)
    (hZc : ∀ ω, Continuous fun t ↦ Z t ω) (hZc' : ∀ ω, Continuous fun t ↦ Z' t ω)
    (hβ : 0 < β) (hβ1 : β < 1) (hρ1 : -1 < ρ) (hρ0 : ρ ≤ 0) (hν : 0 < ν) (hα : 0 < α)
    (hf₀ : 0 < f₀) (hT : 0 < T)
    (hF : IsAbsorbedSABR h hZc hβ' hρ ν α f₀ T F) :
    (fun k : ℝ ↦ -Real.log (μ.real {ω | f₀ * Real.exp k ≤ F T ω})
        - (leadingCoeff β ν ρ T * k ^ 2 + singularCoeff β ν ρ T * k ^ (3 / 2 : ℝ)))
      =o[atTop] fun k ↦ k ^ (3 / 2 : ℝ) :=
  sabr_right_tail_isLittleO h hZc hZc' hβ hβ1 hρ1 hρ0 hν hα hf₀ hT hF
    (fun _ ↦ Set.ofPred_subset_ofPred.2 fun _ ↦ le_of_lt) fun _ ↦ subset_rfl

/-- The same expansion for `P(F_T > f₀ eᵏ)`, under the same hypotheses. -/
theorem sabr_right_tail (h : IsBrownianFamily ![Z, Z'] ℱ μ)
    (hZc : ∀ ω, Continuous fun t ↦ Z t ω) (hZc' : ∀ ω, Continuous fun t ↦ Z' t ω)
    (hβ : 0 < β) (hβ1 : β < 1) (hρ1 : -1 < ρ) (hρ0 : ρ ≤ 0) (hν : 0 < ν) (hα : 0 < α)
    (hf₀ : 0 < f₀) (hT : 0 < T)
    (hF : IsAbsorbedSABR h hZc hβ' hρ ν α f₀ T F) :
    (fun k : ℝ ↦ -Real.log (μ.real {ω | f₀ * Real.exp k < F T ω})
        - (leadingCoeff β ν ρ T * k ^ 2 + singularCoeff β ν ρ T * k ^ (3 / 2 : ℝ)))
      =o[atTop] fun k ↦ k ^ (3 / 2 : ℝ) :=
  sabr_right_tail_isLittleO h hZc hZc' hβ hβ1 hρ1 hρ0 hν hα hf₀ hT hF (fun _ ↦ subset_rfl)
    fun _ ↦ Set.ofPred_subset_ofPred.2 fun _ ↦ le_of_lt

/-- **A SABR process exists, and its right tail has the expansion.** For all parameters of the
theorem some filtered probability space carries an absorbed SABR process, and
`-log P(F_T ≥ f₀ eᵏ) = c₋ k² + c_{3/2} k ^ (3 / 2) + o(k ^ (3 / 2))` holds for it. -/
theorem exists_sabr_right_tail (hβ : 0 < β) (hβ1 : β < 1) (hρ1 : -1 < ρ) (hρ0 : ρ ≤ 0)
    (hν : 0 < ν) (hα : 0 < α) (hf₀ : 0 < f₀) (hT : 0 < T) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℝ≥0 mΩ) (Z Z' F : ℝ≥0 → Ω → ℝ) (h : IsBrownianFamily ![Z, Z'] ℱ μ)
      (hZc : ∀ ω, Continuous fun t ↦ Z t ω),
      IsAbsorbedSABR h hZc hβ.le (abs_le.2 ⟨hρ1.le, by linarith⟩ : |ρ| ≤ 1) ν α f₀ T F ∧
      (fun k : ℝ ↦ -Real.log (μ.real {ω | f₀ * Real.exp k ≤ F T ω})
        - (leadingCoeff β ν ρ T * k ^ 2 + singularCoeff β ν ρ T * k ^ (3 / 2 : ℝ)))
      =o[atTop] fun k ↦ k ^ (3 / 2 : ℝ) := by
  obtain ⟨Ω, mΩ, μ, hμ, ℱ, Z, Z', F, h, hZc, hZc', hF⟩ :=
    exists_space_isAbsorbedSABR hβ.le hβ1 (abs_le.2 ⟨hρ1.le, by linarith⟩ : |ρ| ≤ 1) ν α hf₀ T
  exact ⟨Ω, mΩ, μ, hμ, ℱ, Z, Z', F, h, hZc, hF,
    sabr_right_tail_ge h hZc hZc' hβ hβ1 hρ1 hρ0 hν hα hf₀ hT hF⟩

/-- **The far digital call.** In a market with numéraire `1` whose asset at `T` is the absorbed SABR
forward, minus the logarithm of the price of the digital call with strike `f₀ eᵏ` is
`c₋ k² + c_{3/2} k ^ (3 / 2) + O(k ^ (4 / 3))`, under the hypotheses of `sabr_right_tail_isBigO`. As
in `price_digitalCall_eq`, that `μ` is a pricing measure of the market is not proved. -/
theorem price_digitalCall_isBigO (h : IsBrownianFamily ![Z, Z'] ℱ μ)
    (hZc : ∀ ω, Continuous fun t ↦ Z t ω) (hZc' : ∀ ω, Continuous fun t ↦ Z' t ω)
    (hβ : 0 < β) (hβ1 : β < 1) (hρ1 : -1 < ρ) (hρ0 : ρ ≤ 0) (hν : 0 < ν) (hα : 0 < α)
    (hf₀ : 0 < f₀) (hT : 0 < T)
    (hF : IsAbsorbedSABR h hZc hβ' hρ ν α f₀ T F)
    {M : Market Unit Ω} (hN : ∀ t ω, M.numeraire t ω = 1) (hM : M.asset () T = F T) :
    (fun k : ℝ ↦ -Real.log (M.price μ (digitalCall (f₀ * Real.exp k) T))
        - (leadingCoeff β ν ρ T * k ^ 2 + singularCoeff β ν ρ T * k ^ (3 / 2 : ℝ)))
      =O[atTop] fun k ↦ k ^ (4 / 3 : ℝ) := by
  simp only [price_digitalCall_eq hF hN hM]
  exact sabr_right_tail_isBigO h hZc hZc' hβ hβ1 hρ1 hρ0 hν hα hf₀ hT hF (fun _ ↦ subset_rfl)
    fun _ ↦ Set.ofPred_subset_ofPred.2 fun _ ↦ le_of_lt

end MathFinLib.SABR
