/-
Copyright (c) 2026 Huishu Xue. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huishu Xue
-/
module

public import MathFinLib.Models.Rates.LiborMarketModel
public import MathFinLib.Probability.Brownian.Girsanov.GirsanovFiltered
public import MathFinLib.Probability.Brownian.Girsanov.GirsanovAdaptedTheta

/-!
# The LIBOR market model: payment measures

For rate `k` of a LIBOR market model (`LiborMarketData`), the payment measure is the terminal
measure `Q` reweighted by the bond ratio `Mₖ₊₁(Tₖ₊₁)/Mₖ₊₁(0)`. By Itô's formula for the bond ratio
(`LiborMarketData.log_bondRatio_eq`) this weight is the Doléans exponential of `∫θₖ₊₁ dB` at
`Tₖ₊₁`, so Girsanov's theorem makes `Wₖ = B - ∫₀^{·∧Tₖ₊₁} θₖ₊₁ ds` a Brownian motion of the same
filtration under it.

## Main definitions

* `LiborMarketData.paymentDensity`, `LiborMarketData.paymentMeasure`: the weight and the measure.
* `LiborMarketData.paymentBrownian`: the drift-corrected Brownian motion `Wₖ`.

## Main results

* `LiborMarketData.paymentDensity_ae_eq`: the weight is the Doléans exponential of `∫θₖ₊₁ dB`.
* `LiborMarketData.isFilteredPreBrownian_paymentBrownian`: `Wₖ` is a Brownian motion of the
  filtration under the payment measure (Girsanov).

## References

* [D. Brigo and F. Mercurio, *Interest Rate Models*][BrigoMercurio2006], ch. 6

## Tags

LIBOR market model, forward measure, Girsanov theorem, Doléans exponential, MSC 91G30, JEL E43
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace MathFinLib.Contracts

open FilteredIto.LocalIto FilteredIto.CommonIto FilteredIto.CommonNoise AdaptedDrift
open FilteredIto.CommonContinuous FilteredIto.CommonProcessGeneral FilteredIto.CommonIntegral
open ItoLocalMartingale (nullsAlg)
open ItoIntegralL2 (timeMeasure)

namespace LiborMarketData

variable {n : ℕ} (d : LiborMarketData n)
  {Ω : Type*} {m : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q]
  {𝓕 : Filtration ℝ≥0 m} {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredPreBrownian B 𝓕 Q)

/-- The weight `Mₖ₊₁(Tₖ₊₁)/Mₖ₊₁(0)` of the payment measure of rate `k`. -/
noncomputable def paymentDensity (k : Fin n) (ω : Ω) : ℝ :=
  d.bondRatio hB ((k : ℕ) + 1) (d.payment k) ω / d.bondRatio hB ((k : ℕ) + 1) 0 ω

/-- The payment measure of rate `k`: the terminal measure reweighted by `paymentDensity`. -/
noncomputable def paymentMeasure (k : Fin n) : Measure Ω :=
  Q.withDensity fun ω ↦ ENNReal.ofReal (d.paymentDensity hB k ω)

/-- `Wₖ = B - ∫₀^{·∧Tₖ₊₁} θₖ₊₁ ds`, the Brownian motion of the payment measure of rate `k`. -/
noncomputable def paymentBrownian (k : Fin n) : ℝ≥0 → Ω → ℝ :=
  BthetaPred B (fun s ω ↦ -d.laterVol hB ((k : ℕ) + 1) s ω) (d.payment k)

theorem paymentDensity_pos (k : Fin n) (ω : Ω) : 0 < d.paymentDensity hB k ω :=
  div_pos (d.bondRatio_pos hB _ _ ω) (d.bondRatio_pos hB _ _ ω)

variable (h0 : nullsAlg m Q ≤ 𝓕 0) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
include h0 hBc

/-- The continuous `L²` Itô integral of a bounded continuous adapted integrand at `T` is the
local integral computed on any longer horizon. -/
private theorem itoIntCont_ae_eq {ψ : ℝ≥0 → Ω → ℝ}
    (hadap : ∀ t, StronglyMeasurable[𝓕 t] (ψ t)) (hcont : ∀ ω, Continuous fun t ↦ ψ t ω)
    {C : ℝ} (hbdd : ∀ t ω, |ψ t ω| ≤ C) {T H : ℝ≥0} (hTH : T ≤ H)
    (hψ : PathwiseSquareIntegrable 𝓕 H ψ) :
    itoIntCont hB hadap hcont hbdd T =ᵐ[Q] localItoMod hB hψ T := by
  have hψT : PathwiseSquareIntegrable 𝓕 T ψ := hψ.mono_horizon hTH
  filter_upwards [localItoMod_eq_of_le_horizon hB hBc hψT hψ hTH,
    localItoMod_eq_continuousMod hB hBc hψT _ (processToLp_coeFn T hadap hcont hbdd),
    itoContinuousMod_modification hB T hBc (processToLp (μ := Q) T hadap hcont hbdd) le_rfl]
    with ω h₁ h₂ h₃
  rw [← h₁ T le_rfl, h₂ T le_rfl, h₃, itoProcessCLM_terminal_eq]
  rfl

/-- **The payment weight is a Doléans exponential.** Almost surely
`Mₖ₊₁(Tₖ₊₁)/Mₖ₊₁(0) = exp(∫₀^{Tₖ₊₁} θₖ₊₁ dB - ½∫₀^{Tₖ₊₁} θₖ₊₁² ds)`, in the form Girsanov's theorem
takes it: the Doléans density `contDoleansExp` of `-θₖ₊₁`. -/
theorem paymentDensity_ae_eq (k : Fin n) {C : ℝ}
    (hbdd : ∀ t ω, |-d.laterVol hB ((k : ℕ) + 1) t ω| ≤ C) :
    d.paymentDensity hB k =ᵐ[Q] contDoleansExp
      (itoIntCont hB (fun t ↦ (d.stronglyAdapted_laterVol hB h0 hBc _ t).neg)
        (fun ω ↦ (d.continuous_laterVol hB _ ω).neg) hbdd (d.payment k))
      (fun s ω ↦ -d.laterVol hB ((k : ℕ) + 1) s ω) (d.payment k) := by
  have hθ := d.pathwise_laterVol hB h0 hBc ((k : ℕ) + 1)
  have hneg : PathwiseSquareIntegrable 𝓕 d.horizon
      fun s ω ↦ -1 * d.laterVol hB ((k : ℕ) + 1) s ω := hθ.const_mul (-1)
  have hneg' : PathwiseSquareIntegrable 𝓕 d.horizon
      fun s ω ↦ -d.laterVol hB ((k : ℕ) + 1) s ω := by simpa using hneg
  filter_upwards [itoIntCont_ae_eq hB h0 hBc (fun t ↦ (d.stronglyAdapted_laterVol hB h0 hBc _ t).neg)
      (fun ω ↦ (d.continuous_laterVol hB _ ω).neg) hbdd (d.payment_le_horizon k) hneg',
    localItoMod_congr hB hBc hneg hneg' (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ by ring),
    localItoMod_const_mul hB hBc (-1) hθ hneg, d.log_bondRatio_eq hB h0 hBc ((k : ℕ) + 1)]
    with ω h₁ h₂ h₃ h₄
  have hT := d.payment_le_horizon k
  rw [contDoleansExp, h₁, h₂ _ hT, h₃ _ hT, paymentDensity, ← Real.exp_log
    (div_pos (d.bondRatio_pos hB _ _ ω) (d.bondRatio_pos hB _ _ ω)), Real.log_div
    (d.bondRatio_pos hB _ _ ω).ne' (d.bondRatio_pos hB _ _ ω).ne', h₄ _ hT]
  congr 1
  simp only [neg_sq]
  ring

/-- **Girsanov for the payment measure.** Under the payment measure of rate `k`,
`Wₖ = B - ∫₀^{·∧Tₖ₊₁} θₖ₊₁ ds` is a Brownian motion of the same filtration. -/
theorem isFilteredPreBrownian_paymentBrownian (k : Fin n) :
    IsFilteredPreBrownian (d.paymentBrownian hB k) 𝓕 (d.paymentMeasure hB k) := by
  obtain ⟨C, hC0, hC⟩ := d.exists_abs_volClip_le
  have hbdd (t : ℝ≥0) (ω : Ω) : |-d.laterVol hB ((k : ℕ) + 1) t ω| ≤ n * C := by
    rw [abs_neg]
    exact d.abs_laterVol_le hB hC0 hC _ t ω
  have hadap (t : ℝ≥0) := (d.stronglyAdapted_laterVol hB h0 hBc ((k : ℕ) + 1) t).neg
  have hcont (ω : Ω) := (d.continuous_laterVol hB ((k : ℕ) + 1) ω).neg
  have hG := Btheta_isFilteredPreBrownian_predictable_of_bdd hB
    (isStronglyPredictable_of_bdd_adapted_cont hadap hcont) hbdd (d.payment k)
  convert hG using 1
  · rfl
  refine withDensity_congr_ae ?_
  filter_upwards [ZTpred_ae_eq_contDoleansExp hB hadap hcont hbdd (d.payment k),
    d.paymentDensity_ae_eq hB h0 hBc k hbdd] with ω h₁ h₂
  rw [h₁, h₂]
  rfl

theorem isProbabilityMeasure_paymentMeasure (k : Fin n) :
    IsProbabilityMeasure (d.paymentMeasure hB k) :=
  (d.isFilteredPreBrownian_paymentBrownian hB h0 hBc k).isGaussianProcess.isProbabilityMeasure

end LiborMarketData

end MathFinLib.Contracts
