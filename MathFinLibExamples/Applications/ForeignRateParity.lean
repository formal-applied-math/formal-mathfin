/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# The foreign rate that a pair of currency options implies

A euro costs `1.10` dollars, the one-year dollar rate is `5%` and the euro deposit rate is `3%`,
both continuously compounded. A one-year call less a put on the euro, both struck at `1.10`, is
quoted at `0.015` dollars. Is the quote consistent with the two deposit rates, and if not, which
euro rate does it imply?

The traded dollar asset is the euro money-market account valued in dollars, `e^{r_f t} S_t`. In the
lognormal model of Garman and Kohlhagen it is `S₀ exp((r_d − σ²/2)t + σW_t)`, so its discounted
value is a martingale, and put–call parity applies to it. This gives, for every volatility,
`C − P = S₀ e^{−r_f T} − K e^{−r_d T}` on the euro itself (`call_sub_put_spot`). At the data
the right side exceeds `0.02`, so no volatility prices the quote (`quote_inconsistent`), and the
euro rate that would make parity hold lies above `3.5%` (`impliedForeignRate_gt`).

## Scope

The quotes and rates are illustrative. The conclusion is about this family of models: bid–ask
spreads, funding costs and counterparty risk, which make a cross-currency basis in practice, are
not modelled. Nothing is proved about replication.

## What the library supplies

* `MathFinLib.Contracts.value_europeanCall_sub_put_of_martingale`: put–call parity in every model
  whose discounted price is a martingale.
* `MathFinLib.JumpDiffusionProcess.martingale_iff`: the martingale drift, here without jumps.

## References

* [M. Garman and S. Kohlhagen, *Foreign currency option values*][GarmanKohlhagen1983]

## Tags

currency options, put-call parity, implied foreign rate, cross-currency basis,
Garman-Kohlhagen model, MSC 91G20, JEL F31, JEL G13
-/

@[expose] public section

namespace MathFinLib.Examples.ForeignRateParity

open MeasureTheory ProbabilityTheory Real MathFinLib MathFinLib.Contracts
open scoped NNReal

variable {Ω : Type*}

/-- The euro money-market account in dollars, with spot `S₀` and log-return `Y`. -/
noncomputable def account (S₀ : ℝ) (Y : ℝ≥0 → Ω → ℝ) (_ : Unit) (t : ℝ≥0) (ω : Ω) : ℝ :=
  S₀ * rexp (Y t ω)

/-- The dollar price of one euro: the account without its euro interest. -/
noncomputable def spot (S₀ rf : ℝ) (Y : ℝ≥0 → Ω → ℝ) (_ : Unit) (t : ℝ≥0) (ω : Ω) : ℝ :=
  rexp (-rf * t) * account S₀ Y () t ω

variable {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {Y : ℝ≥0 → Ω → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- **Parity on the currency.** Let the dollar value of the euro account be lognormal with drift
`r_d − σ²/2` and volatility `σ`. Then a call less a put on the euro itself is worth
`S₀ e^{−r_f T} − K e^{−r_d T}`, whatever `σ`. -/
theorem call_sub_put_spot [IsProbabilityMeasure P] {S₀ rd σ : ℝ}
    (h : JumpDiffusionProcess P 𝓕 Y (rd - σ ^ 2 / 2) σ 0 ν) (h0 : ∀ ω, Y 0 ω = 0)
    (hν : Integrable rexp ν) (hS₀ : S₀ ≠ 0) (rf K : ℝ) (T : ℝ≥0) :
    (europeanCall K T).value P (fun t _ ↦ rexp (-rd * t)) (spot S₀ rf Y)
        - (europeanPut K T).value P (fun t _ ↦ rexp (-rd * t)) (spot S₀ rf Y)
      = S₀ * rexp (-rf * T) - K * rexp (-rd * T) := by
  have hM : Martingale (fun (t : ℝ≥0) ω ↦ rexp (-rd * t) * account S₀ Y () t ω) 𝓕 P :=
    (h.martingale_iff hν hS₀ rd).2 (by simp)
  have hpar := value_europeanCall_sub_put_of_martingale (D := fun t ↦ rexp (-rd * t))
    (K := K * rexp (rf * T)) (T := T) (S₀ := S₀) hM (by simp)
    fun ω ↦ by simp [account, h0]
  have hfx : rexp (-rf * T) * rexp (rf * T) = 1 := by rw [← exp_add]; simp
  have hspot (ω : Ω) :
      spot S₀ rf Y () T ω - K = rexp (-rf * T) * (account S₀ Y () T ω - K * rexp (rf * T)) := by
    rw [spot, mul_sub, mul_left_comm (rexp (-rf * T)) K, hfx, mul_one]
  have hspot' (ω : Ω) :
      K - spot S₀ rf Y () T ω = rexp (-rf * T) * (K * rexp (rf * T) - account S₀ Y () T ω) := by
    rw [spot, mul_sub, mul_left_comm (rexp (-rf * T)) K, hfx, mul_one]
  have hmax (x : ℝ) : max (rexp (-rf * T) * x) 0 = rexp (-rf * T) * max x 0 := by
    rw [mul_max_of_nonneg _ _ (exp_pos _).le, mul_zero]
  have hcall : (europeanCall K T).value P (fun t _ ↦ rexp (-rd * t)) (spot S₀ rf Y)
      = rexp (-rf * T) * (europeanCall (K * rexp (rf * T)) T).value P
          (fun t _ ↦ rexp (-rd * t)) (account S₀ Y) := by
    simp only [europeanCall, europeanCallPayoff, Contract.value_pay, Payoff.eval, scenarioAt]
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by
      beta_reduce; rw [hspot, hmax, mul_left_comm])
  have hput : (europeanPut K T).value P (fun t _ ↦ rexp (-rd * t)) (spot S₀ rf Y)
      = rexp (-rf * T) * (europeanPut (K * rexp (rf * T)) T).value P
          (fun t _ ↦ rexp (-rd * t)) (account S₀ Y) := by
    simp only [europeanPut, europeanPutPayoff, Contract.value_pay, Payoff.eval, scenarioAt]
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by
      beta_reduce; rw [hspot', hmax, mul_left_comm])
  rw [hcall, hput, ← mul_sub, hpar]
  linear_combination (-(K * rexp (-rd * T))) * hfx

/-- At spot and strike `1.10`, dollar rate `5%` and euro rate `3%`, parity puts `C − P` above
`0.02`. -/
theorem parity_value_gt : 0.02 < 1.1 * rexp (-0.03) - 1.1 * rexp (-0.05) := by
  have h₁ : rexp (-0.03) = rexp (-0.05) * rexp 0.02 := by rw [← exp_add]; norm_num
  have h₂ : rexp (-0.05) * rexp 0.05 = 1 := by rw [← exp_add]; norm_num
  have h₃ : rexp 0.05 ≤ 1.0525 := by
    have h := abs_le.1 (abs_exp_sub_one_sub_id_le (x := 0.05) (by norm_num [abs_of_pos]))
    norm_num at h ⊢
    linarith [h.2]
  have h₄ := add_one_le_exp (0.02 : ℝ)
  have h₅ := exp_pos (-0.05 : ℝ)
  have h₆ : (0.95 : ℝ) ≤ rexp (-0.05) := by nlinarith
  nlinarith

/-- **The quote is inconsistent with the deposit rates**: there is a model of the family for every
volatility `σ`, and none prices the call less the put at `0.015`. -/
theorem quote_inconsistent (σ : ℝ) :
    (∃ (P : Measure (ℝ≥0 → ℝ)) (Y : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ) (𝓕 : Filtration ℝ≥0 inferInstance),
        IsProbabilityMeasure P ∧
          JumpDiffusionProcess P 𝓕 Y (0.05 - σ ^ 2 / 2) σ 0 (Measure.dirac 0) ∧
          ∀ ω, Y 0 ω = 0) ∧
      ∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (𝓕 : Filtration ℝ≥0 mΩ) (Y : ℝ≥0 → Ω → ℝ),
        JumpDiffusionProcess P 𝓕 Y (0.05 - σ ^ 2 / 2) σ 0 (Measure.dirac 0) →
        (∀ ω, Y 0 ω = 0) →
        (europeanCall 1.1 1).value P (fun t _ ↦ rexp (-0.05 * t)) (spot 1.1 0.03 Y)
            - (europeanPut 1.1 1).value P (fun t _ ↦ rexp (-0.05 * t)) (spot 1.1 0.03 Y)
          ≠ 0.015 := by
  refine ⟨exists_jumpDiffusionProcess _ _ _ _, fun P _ 𝓕 Y h h0 ↦ ?_⟩
  rw [call_sub_put_spot h h0 (integrable_dirac (by finiteness)) (by norm_num)]
  simp only [NNReal.coe_one, mul_one]
  have := parity_value_gt
  intro heq
  linarith

/-- The euro rate at which parity holds for a quoted `C − P = q`. -/
noncomputable def impliedForeignRate (q S₀ K rd T : ℝ) : ℝ :=
  -log ((q + K * rexp (-rd * T)) / S₀) / T

/-- **The implied euro rate is above `3.5%`**, so the quote carries a basis of more than `50`
basis points over the `3%` deposit rate, and at that rate parity reproduces the quote. -/
theorem impliedForeignRate_gt :
    0.035 < impliedForeignRate 0.015 1.1 1.1 0.05 1 ∧
      1.1 * rexp (-impliedForeignRate 0.015 1.1 1.1 0.05 1) - 1.1 * rexp (-0.05) = 0.015 := by
  have h₅ := exp_pos (-0.05 : ℝ)
  have hpos : (0 : ℝ) < (0.015 + 1.1 * rexp (-0.05)) / 1.1 := by positivity
  have hrate : impliedForeignRate 0.015 1.1 1.1 0.05 1
      = -log ((0.015 + 1.1 * rexp (-0.05)) / 1.1) := by
    simp [impliedForeignRate]
  rw [hrate, neg_neg, exp_log hpos]
  refine ⟨?_, by ring⟩
  rw [lt_neg, log_lt_iff_lt_exp hpos, div_lt_iff₀ (by norm_num)]
  have h₁ : rexp (-0.035) = rexp (-0.05) * rexp 0.015 := by rw [← exp_add]; norm_num
  have h₂ : rexp (-0.05) * rexp 0.05 = 1 := by rw [← exp_add]; norm_num
  have h₃ : (1.05 : ℝ) ≤ rexp 0.05 := by linarith [add_one_le_exp (0.05 : ℝ)]
  have h₄ := add_one_le_exp (0.015 : ℝ)
  have h₆ : rexp (-0.05) ≤ 0.953 := by nlinarith
  have h₇ : (0.95 : ℝ) ≤ rexp (-0.05) := by
    have h := add_one_le_exp (-0.05 : ℝ)
    linarith
  nlinarith

end MathFinLib.Examples.ForeignRateParity
