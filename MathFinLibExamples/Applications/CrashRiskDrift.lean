/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# The drift a crash risk forces, and the cost of ignoring it

A stock at `100` pays no dividends, the rate is `5%`, the diffusive volatility is `20%`, and on
average once every two years the price drops by `20%` at a single jump (a Poisson number of jumps
with rate `1/2`, each of log-size `log 0.8`). Which drift makes the discounted price a
martingale, and what goes wrong for a desk that keeps the Black–Scholes drift `r − σ²/2 = 3%`?

1. The model is built, not assumed: the library puts a jump-diffusion with the given jumps on
   path space, with log-price `0` at time `0` on every path.
2. The martingale drift is `13%`, the Black–Scholes `3%` plus `Λ(1 − 0.8) = 10%`
   (`discounted_martingale_iff`).
3. At that drift a one-year call less a put at strike `100` is worth `100 − 100 e^{−0.05}`
   (`crashAwarePricing`).
4. At `3%` the discounted price is not a martingale, and the same call less put comes out
   `100 (1 − e^{−0.1}) > 9` too low (`ignoredCrashPricing`).

## Scope

The numbers are illustrative. The measure carrying the process is read as the pricing measure;
no uniqueness of that measure and no hedge is claimed, nor any path regularity of the constructed
process.

## What the library supplies

* `MathFinLib.JumpDiffusionProcess.martingale_iff`: the discounted price is a martingale exactly
  at the compensated drift.
* `MathFinLib.Contracts.value_europeanCall_sub_put_of_martingale`: put–call parity in every model
  whose discounted price is a martingale.
* `MathFinLib.exists_jumpDiffusionProcess`: the path-space construction.

## References

* [R. Merton, *Option pricing when underlying stock returns are discontinuous*][Merton1976]

## Tags

jump-diffusion, crash risk, drift compensator, put-call parity, mispricing, MSC 91G20,
MSC 60G51, JEL G13
-/

@[expose] public section

namespace MathFinLib.Examples.CrashRiskDrift

open MeasureTheory ProbabilityTheory Real MathFinLib MathFinLib.Contracts
open scoped NNReal

/-- Each crash takes `20%` off the price. -/
noncomputable def crash : Measure ℝ := Measure.dirac (log 0.8)

instance : IsProbabilityMeasure crash := Measure.dirac.isProbabilityMeasure

theorem integrable_exp_crash : Integrable rexp crash := integrable_dirac (by finiteness)

theorem integral_exp_crash : ∫ x, rexp x ∂crash = 0.8 := by
  rw [crash, integral_dirac, exp_log (by norm_num)]

/-- The discount factor at `5%`. -/
noncomputable def discount (t : ℝ≥0) : ℝ := rexp (-0.05 * t)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {X : ℝ≥0 → Ω → ℝ} {b : ℝ}

/-- The stock with log-price `X` and spot `100`. -/
noncomputable def stock (X : ℝ≥0 → Ω → ℝ) (_ : Unit) (t : ℝ≥0) (ω : Ω) : ℝ := 100 * rexp (X t ω)

/-- **The forced drift.** With these crashes the discounted stock is a martingale exactly at the
drift `13%`, not at the Black–Scholes `3%`. -/
theorem discounted_martingale_iff (h : JumpDiffusionProcess P 𝓕 X b 0.2 (1 / 2) crash) :
    Martingale (fun t ω ↦ discount t * stock X () t ω) 𝓕 P ↔ b = 0.13 := by
  refine (h.martingale_iff integrable_exp_crash (S_0 := 100) (by norm_num) 0.05).trans ?_
  rw [integral_exp_crash, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  norm_num

/-- **Pricing with the crash drift.** A model with the crashes exists in which the discounted
stock is a martingale, and there the one-year call less the put at strike `100` is worth the
forward `100 − 100 e^{−0.05}`. -/
theorem crashAwarePricing :
    ∃ (P : Measure (ℝ≥0 → ℝ)) (X : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ) (𝓕 : Filtration ℝ≥0 inferInstance),
      JumpDiffusionProcess P 𝓕 X 0.13 0.2 (1 / 2) crash ∧
      Martingale (fun t ω ↦ discount t * stock X () t ω) 𝓕 P ∧
      (europeanCall 100 1).value P (fun t _ ↦ discount t) (stock X)
          - (europeanPut 100 1).value P (fun t _ ↦ discount t) (stock X)
        = 100 - 100 * rexp (-0.05) := by
  obtain ⟨P, X, 𝓕, hP, h, h0⟩ := exists_jumpDiffusionProcess 0.13 0.2 (1 / 2) crash
  have hM := (discounted_martingale_iff h).2 rfl
  refine ⟨P, X, 𝓕, h, hM, ?_⟩
  have hpar := value_europeanCall_sub_put_of_martingale (K := 100) (T := 1) (S₀ := 100) hM
    (by simp [discount]) fun ω ↦ by simp [stock, h0]
  rw [hpar]
  simp [discount]

/-- **The cost of ignoring the crashes.** At the drift `3%`, with the same jumps, the discounted
stock is not a martingale. The call less the put then comes out as `100 e^{−0.1} − 100 e^{−0.05}`,
which is more than `9` below the parity value `100 − 100 e^{−0.05}` of the martingale model. -/
theorem ignoredCrashPricing [IsProbabilityMeasure P]
    (h : JumpDiffusionProcess P 𝓕 X 0.03 0.2 (1 / 2) crash) :
    ¬ Martingale (fun t ω ↦ discount t * stock X () t ω) 𝓕 P ∧
      (europeanCall 100 1).value P (fun t _ ↦ discount t) (stock X)
          - (europeanPut 100 1).value P (fun t _ ↦ discount t) (stock X)
        = 100 * rexp (-0.1) - 100 * rexp (-0.05) ∧
      9 < (100 - 100 * rexp (-0.05)) - (100 * rexp (-0.1) - 100 * rexp (-0.05)) := by
  refine ⟨fun hM ↦ ?_, ?_, ?_⟩
  · have := (discounted_martingale_iff h).1 hM
    norm_num at this
  · have hint : Integrable (fun ω ↦ discount 1 * stock X () 1 ω) P :=
      ((h.integrable_exp integrable_exp_crash 1).const_mul 100).const_mul _
    have hmean : ∫ ω, discount 1 * stock X () 1 ω ∂P = 100 * rexp (-0.1) := by
      simp only [stock]
      rw [integral_const_mul, integral_const_mul, h.integral_exp integrable_exp_crash,
        integral_exp_crash, discount, mul_left_comm, ← exp_add]
      norm_num
    rw [value_europeanCall_sub_put_of_integral hint hmean]
    simp [discount]
  · have h1 : rexp (-0.1) * rexp 0.1 = 1 := by rw [← exp_add]; norm_num
    have h2 := add_one_le_exp (0.1 : ℝ)
    have h3 := exp_pos (-0.1 : ℝ)
    nlinarith

end MathFinLib.Examples.CrashRiskDrift
