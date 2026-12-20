/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.BarrierParity
public import MathFinLib.Models.BlackScholes.HeynenKatTwoAssetBarrier
public import MathFinLib.Models.BlackScholes.PathAssets
public import MathFinLib.Models.BlackScholes.Put
public import MathFinLib.Models.BlackScholes.RunningMinimumDrift
public import MathFinLib.Probability.Dependence.IndependentHitting

/-!
# Heynen–Kat valuation with independent assets

The first asset determines the payoff at maturity. The second knocks out the payment
if it reaches the barrier at any time up to maturity. Independence of the terminal
normal driver from the entire second driver gives a product of a vanilla value and
the probability that the barrier survives. A sign change converts both monitoring
directions to the same first-passage problem. This evaluates the barrier factor in
Yang Ye's transcription of the Heynen–Kat formula.

## Main results

* `prob_avoid_gbm_eq_heynenKatFactor` identifies the barrier factor by reflection.
* `knockOutValue_eq_heynenKatA` gives the expected discounted payoff for independent
  drivers, both calls and puts, with constant carries on the two assets.

## References

* [R. Heynen and H. Kat, *Crossing barriers*][HeynenKat1994a].
* [E. G. Haug, *The Complete Guide to Option Pricing Formulas*][Haug2007], ch. 4.

## Tags

two-asset barrier, reflection principle, independent assets, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.Contracts.BlackScholes

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {W : ℝ≥0 → Ω → ℝ} {φ S H b σ : ℝ} {T : ℝ≥0}

/-- The second asset survives an upper (`φ = 1`) or lower (`φ = -1`) barrier.
The signed log distance is strictly positive at inception. -/
theorem prob_avoid_gbm_eq_heynenKatFactor (hB : IsBrownianReal W Q)
    (hm : ∀ t, Measurable (W t)) (hφ : φ = 1 ∨ φ = -1) (hS : 0 < S) (hH : 0 < H)
    (ha : 0 < φ * Real.log (H / S)) (hσ : 0 < σ) (hT : 0 < T) (σ₁ : ℝ) :
    1 - Q.real {ω | ∃ t ≤ T, φ * H ≤ φ * gbmValue S b σ t (W t ω)} =
      Phi (φ * hkE1 H S b σ₁ σ 0 T) -
        barrierReflection S H (hkMu b σ / σ ^ 2) * Phi (φ * hkE3 H S b σ₁ σ 0 T) := by
  let V (t : ℝ≥0) (ω : Ω) := -φ * W t ω
  have hV : IsBrownianReal V Q := by
    rcases hφ with rfl | rfl
    · simpa [V, Pi.neg_def] using hB.neg
    · simpa [V] using hB
  have hv (t : ℝ≥0) : Measurable (V t) := (hm t).const_mul _
  have hlog (x : ℝ) : φ * H ≤ φ * (S * Real.exp x) ↔ φ * Real.log (H / S) ≤ φ * x := by
    rcases hφ with rfl | rfl
    · simp only [one_mul, Real.log_le_iff_le_exp (div_pos hH hS), div_le_iff₀ hS, mul_comm S]
    · simp only [neg_one_mul, neg_le_neg_iff, Real.le_log_iff_exp_le (div_pos hH hS),
        le_div_iff₀ hS, mul_comm S]
  let m := -φ * hkMu b σ
  let a := φ * Real.log (H / S)
  have he : {ω | ∃ t ≤ T, φ * H ≤ φ * gbmValue S b σ t (W t ω)} =
      {ω | ∃ t ≤ T, m * t + σ * V t ω ≤ -a} := by
    ext ω
    simp only [mem_ofPred_eq, gbmValue, hlog]
    refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
    dsimp [m, V, a, hkMu]
    rw [← neg_le_neg_iff]
    ring_nf
  have h₁ : (-a - m * T) / (σ * Real.sqrt T) = -(φ * hkE1 H S b σ₁ σ 0 T) := by
    unfold m a hkE1
    ring
  have h₂ : (-a + m * T) / (σ * Real.sqrt T) = φ * hkE3 H S b σ₁ σ 0 T := by
    unfold m a hkE3 hkE1
    ring
  have h₃ : Real.exp (-2 * m * a / σ ^ 2) = barrierReflection S H (hkMu b σ / σ ^ 2) := by
    unfold m a barrierReflection
    congr 1
    rcases hφ with rfl | rfl <;> ring
  rw [he, measureReal_def, measure_exists_drift_le hV hv hσ ha hT.ne', ENNReal.toReal_ofReal
    (add_nonneg (Phi_nonneg _) (mul_nonneg (Real.exp_pos _).le (Phi_nonneg _))),
    h₁, h₂, h₃, Phi_neg]
  ring

/-- Discounting a one-date vanilla payoff at `r` when the stock has carry `b₁`. -/
private theorem signed_payoff {Z : Ω → ℝ} {S₁ K b₁ σ₁ η : ℝ} (r : ℝ)
    (h : BSCallHyp Q S₁ K b₁ σ₁ T Z) (hη : η = 1 ∨ η = -1) :
    Real.exp (-r * T) * (∫ ω, max (η * (bsTerminal S₁ b₁ σ₁ T (Z ω) - K)) 0 ∂Q) =
      η * S₁ * Real.exp ((b₁ - r) * T) * Phi (η * hkD1 S₁ K b₁ σ₁ T) -
        η * K * Real.exp (-(r * T)) * Phi (η * hkD2 S₁ K b₁ σ₁ T) := by
  have he : Real.exp (-r * T) = Real.exp ((b₁ - r) * T) * Real.exp (-b₁ * T) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hkD1_eq_bsd1, hkD2_eq_bsd2, ← neg_mul, he, mul_assoc, ← integral_const_mul]
  rcases hη with rfl | rfl
  · simp only [one_mul, bs_call_formula h]
    ring
  · simp only [neg_one_mul, neg_sub, bs_put_formula h]
    ring

/-- The Heynen–Kat knock-out value under independence of the terminal driver of
asset one and the path of asset two. The signs specify call or put (`η = 1` or
`-1`) and upper or lower barrier (`φ = 1` or `-1`). Touching the barrier knocks out. -/
theorem knockOutValue_eq_heynenKatA {Z : Ω → ℝ} {S₁ K b₁ σ₁ η : ℝ} (r : ℝ)
    (h : BSCallHyp Q S₁ K b₁ σ₁ T Z) (hB : IsBrownianReal W Q)
    (hm : ∀ t, Measurable (W t)) (hi : IndepFun Z (fun ω t ↦ W t ω) Q)
    (hη : η = 1 ∨ η = -1) (hφ : φ = 1 ∨ φ = -1) (hS : 0 < S) (hH : 0 < H)
    (ha : 0 < φ * Real.log (H / S)) (hσ : 0 < σ) :
    knockOutValue (Real.exp (-r * T)) Q {ω | ∃ t ≤ T, φ * H ≤ φ * gbmValue S b σ t (W t ω)}
        (fun ω ↦ max (η * (bsTerminal S₁ b₁ σ₁ T (Z ω) - K)) 0) =
      heynenKatA η φ S₁ S K H T r b₁ b σ₁ σ 0 := by
  let X (t : ℝ≥0) (ω : Ω) := φ * gbmValue S b σ t (W t ω)
  let f (z : ℝ) := max (η * (bsTerminal S₁ b₁ σ₁ T z - K)) 0
  have hX (t : ℝ≥0) : Measurable (X t) := by dsimp [X, gbmValue]; fun_prop
  have hc : ∀ᵐ ω ∂Q, Continuous fun t ↦ X t ω := by
    filter_upwards [hB.cont] with ω hω
    dsimp [X, gbmValue] at *
    fun_prop
  have hf : Integrable (fun ω ↦ f (Z ω)) Q :=
    (((integrable_bsTerminal h.Z_law S₁ b₁ σ₁ T).sub' (integrable_const K)).const_mul η).pos_part
  have hin : IndepFun (fun ω ↦ f (Z ω)) (fun ω t ↦ X t ω) Q := by
    refine hi.comp (φ := f) (ψ := fun w (t : ℝ≥0) ↦ φ * gbmValue S b σ t (w t)) ?_ ?_
    · dsimp [f, bsTerminal]; fun_prop
    · apply Measurable.of_eval
      intro t
      dsimp [gbmValue]
      fun_prop
  have hv := integral_indicator_avoid_of_indepFun hX hc (s := Ici (φ * H)) isClosed_Ici
    nonempty_Ici T hf hin
  simp only [mem_Ici, X, f] at hv
  rw [knockOutValue, discountedValue_eq_integral, hv, ← mul_assoc, signed_payoff r h hη,
    prob_avoid_gbm_eq_heynenKatFactor hB hm hφ hS hH ha hσ (NNReal.coe_pos.mp h.T_pos) σ₁,
    heynenKatA_rho_zero]

end MathFinLib.Contracts.BlackScholes
