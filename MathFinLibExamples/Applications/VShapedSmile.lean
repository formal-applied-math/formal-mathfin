/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# How steep may the wings of a V-shaped smile be?

A desk quotes one maturity with total variance `w(k) = a + b |k|` in log-moneyness `k`: raw SVI
at zero scale, centre and skew, with a kink at the money. Which wing slopes `b` leave no butterfly
spread with a negative price? For `0 < a ≤ 2` and `b ≥ 0` the answer is `b² ≤ a (4 − a)`
(`convex_iff`). The library's Durrleman criterion `SVI.bsSmile_convex_iff` needs `σ > 0` and does
not cover the kink; the zero-scale branch of its polynomial-sign certificate decides the
question.

**Illustrative.** At-the-money total variance `a = 1/25`, that is 20% volatility over one year,
for which the range is `b² ≤ 99/625`. The slope `3/10` is accepted and `1/2` is rejected
(`quoted_slopes`).

**Assumed.** Prices are the library's normalised smile prices `SVI.bsSmile`: the zero-rate
Black–Scholes call with forward and discount factor one at total variance `w(log K)`. The results
are properties of that price as a function of the strike. No risk-neutral law is built, and
calendar arbitrage between maturities is a separate question.

## Main results

* `convex_iff`: the call is convex in the strike exactly when `b² ≤ a (4 − a)`.
* `butterfly_nonneg`: inside the range every symmetric butterfly has a nonnegative price.
* `exists_negative_butterfly`: outside the range some butterfly has a negative price.
* `quoted_slopes`: the two illustrative quotes.

The library supplies `SVI.extendedCertificateFormula_iff_bsSmile_convex`, the evaluation of the
zero-scale sign formula, and `SVI.isNormalizedCallPrice_bsSmile_iff`.

## References

* [R. Martin, *A polynomial-sign certificate for butterfly-free raw SVI*][MartinButterflyFreeSVI]
* [Gatheral and Jacquier, *Arbitrage-free SVI volatility surfaces*][GatheralJacquier2014]

## Tags

raw SVI, butterfly spread, wing slope, static arbitrage, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.Examples.VShapedSmile

open SVI Set

/-- The slice `w(k) = a + b |k|`, as raw SVI parameters with `ρ = m = σ = 0`. -/
def slice (a b : ℝ) : Params := ⟨a, b, 0, 0, 0⟩

/-- The total variance of the slice is `a + b |k|`. -/
theorem variance_slice (a b k : ℝ) : variance (slice a b) k = a + b * |k| := by
  simp [variance, slice, Real.sqrt_sq_eq_abs]

theorem variance_pos {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (k : ℝ) :
    0 < variance (slice a b) k := by
  rw [variance_slice]
  positivity

/-- **The certificate of the slice, decided.** For `0 < a ≤ 2` and `b ≥ 0` the sign formula holds
exactly when `b² ≤ a (4 − a)`. -/
theorem certificate_iff {a b : ℝ} (ha : 0 < a) (ha2 : a ≤ 2) (hb : 0 ≤ b) :
    extendedCertificateFormula.eval (slice a b) = true ↔ b ^ 2 ≤ a * (4 - a) := by
  have hfull : fullCertificateFormula.eval (slice a b) ≠ true := fun h ↦
    (lt_irrefl (0 : ℝ)) ((fullCertificateFormula_iff _).1 h).1
  have hcert : sigmaZeroCertificate (slice a b) ↔ b ^ 2 ≤ a * (4 - a) := by
    have hs : sigmaZeroBranchCondition (slice a b) (leftSlope (slice a b)) ↔
        sigmaZeroBranchCondition (slice a b) (rightSlope (slice a b)) := by
      simp [sigmaZeroBranchCondition, leftSlope, rightSlope, slice]
    have hr : sigmaZeroBranchCondition (slice a b) (rightSlope (slice a b)) ↔
        0 ≤ 1 - b ^ 2 / 4 ∧
          0 ≤ (1 - b ^ 2 / 4) * a ^ 2 + (2 * a - b ^ 2) * a + a ^ 2 ∧
          ((1 - b ^ 2 / 4 = 0 ∧ 0 ≤ 2 * a - b ^ 2) ∨ (0 < 1 - b ^ 2 / 4 ∧
            (0 ≤ 2 * a - b ^ 2 + 2 * (1 - b ^ 2 / 4) * a ∨
              0 ≤ 4 * (1 - b ^ 2 / 4) * a ^ 2 - (2 * a - b ^ 2) ^ 2))) := by
      simp [sigmaZeroBranchCondition, rightSlope, slice]
    rw [sigmaZeroCertificate, hs, and_self, hr]
    have hdisc : 4 * (1 - b ^ 2 / 4) * a ^ 2 - (2 * a - b ^ 2) ^ 2
        = b ^ 2 * (a * (4 - a) - b ^ 2) := by ring
    constructor
    · rintro ⟨-, -, ⟨hu, hv⟩ | ⟨-, hv | hd⟩⟩
      · have : a = 2 := le_antisymm ha2 (by linarith)
        subst this
        linarith
      · have h1 : b ^ 2 * (2 + a) ≤ 8 * a := by linarith
        have h2 : 8 * a ≤ a * (4 - a) * (2 + a) := by
          nlinarith [mul_nonneg (mul_nonneg ha.le ha.le) (sub_nonneg.2 ha2)]
        exact le_of_mul_le_mul_right (h1.trans h2) (by linarith)
      · rw [hdisc] at hd
        rcases eq_or_lt_of_le (sq_nonneg b) with h0 | h0
        · rw [← h0]
          exact mul_nonneg ha.le (by linarith)
        · linarith [nonneg_of_mul_nonneg_right hd h0]
    · intro h
      have h4 : a * (4 - a) ≤ 4 := by nlinarith [sq_nonneg (a - 2)]
      have hu : 0 ≤ 1 - b ^ 2 / 4 := by linarith
      refine ⟨hu, ?_, ?_⟩
      · have h1 : b ^ 2 * (1 + a / 4) ≤ 4 * a := by
          refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
          nlinarith [pow_pos ha 3]
        nlinarith [mul_le_mul_of_nonneg_left h1 ha.le]
      · rcases eq_or_lt_of_le hu with h0 | h0
        · have : a = 2 := by
            have : (a - 2) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
            linarith [pow_eq_zero_iff two_ne_zero |>.1 this]
          exact Or.inl ⟨h0.symm, by subst this; linarith⟩
        · refine Or.inr ⟨h0, Or.inr ?_⟩
          rw [hdisc]
          exact mul_nonneg (sq_nonneg b) (sub_nonneg.2 h)
  rw [extendedCertificateFormula]
  simp only [SignFormula.eval, Bool.or_eq_true, sigmaZeroFormula_eval, hfull, hcert]
  simp [slice, ha, hb]

/-- **The butterfly-free range of the V-shaped smile.** For `0 < a ≤ 2` and `b ≥ 0`, the smiled
call is convex in the strike exactly when `b² ≤ a (4 − a)`. -/
theorem convex_iff {a b : ℝ} (ha : 0 < a) (ha2 : a ≤ 2) (hb : 0 ≤ b) :
    ConvexOn ℝ (Ioi 0) (bsSmile (slice a b)) ↔ b ^ 2 ≤ a * (4 - a) := by
  rw [← certificate_iff ha ha2 hb, extendedCertificateFormula_iff_bsSmile_convex]
  exact ⟨fun h ↦ ⟨le_rfl, hb, by norm_num [slice], variance_pos ha hb, h⟩, fun h ↦ h.2.2.2.2⟩

/-- Inside the range, the butterfly long one call at `K − h` and at `K + h` and short two at `K`
has a nonnegative price. -/
theorem butterfly_nonneg {a b K h : ℝ} (ha : 0 < a) (ha2 : a ≤ 2) (hb : 0 ≤ b)
    (hab : b ^ 2 ≤ a * (4 - a)) (hh : 0 ≤ h) (hK : h < K) :
    0 ≤ bsSmile (slice a b) (K - h) - 2 * bsSmile (slice a b) K
      + bsSmile (slice a b) (K + h) := by
  have hmid := ((convex_iff ha ha2 hb).2 hab).2
    (show K - h ∈ Ioi (0 : ℝ) from mem_Ioi.2 (by linarith))
    (show K + h ∈ Ioi (0 : ℝ) from mem_Ioi.2 (by linarith))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  rw [show (1 / 2 : ℝ) • (K - h) + (1 / 2 : ℝ) • (K + h) = K by
    simp only [smul_eq_mul]; ring] at hmid
  simp only [smul_eq_mul] at hmid
  linarith

/-- Outside the range some butterfly has a negative price: a call at an intermediate strike costs
more than the matching mix of the calls on either side. -/
theorem exists_negative_butterfly {a b : ℝ} (ha : 0 < a) (ha2 : a ≤ 2) (hb : 0 ≤ b)
    (hab : a * (4 - a) < b ^ 2) :
    ∃ K₁ K₂ θ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧ 0 < θ ∧ θ < 1 ∧
      θ * bsSmile (slice a b) K₁ + (1 - θ) * bsSmile (slice a b) K₂
        < bsSmile (slice a b) (θ * K₁ + (1 - θ) * K₂) := by
  by_contra hcon
  push Not at hcon
  refine hab.not_ge ((convex_iff ha ha2 hb).1
    (convexOn_iff_forall_pos.2 ⟨convex_Ioi 0, fun x hx y hy s t hs ht hst ↦ ?_⟩))
  obtain rfl : t = 1 - s := by linarith
  exact hcon x y s hx hy hs (by linarith)

/-- **The two quotes.** At 20% one-year at-the-money volatility the wing slope `3/10` gives a
normalised call price function (convex, nonincreasing, within the price bounds, with the right
limits), and the slope `1/2` gives a call price that is not convex. -/
theorem quoted_slopes :
    IsNormalizedCallPrice (bsSmile (slice (1 / 25) (3 / 10))) ∧
      ¬ ConvexOn ℝ (Ioi 0) (bsSmile (slice (1 / 25) (1 / 2))) := by
  refine ⟨(isNormalizedCallPrice_bsSmile_iff _ (by norm_num [slice])
    (variance_pos (by norm_num) (by norm_num))).2 ⟨?_, by norm_num [slice]⟩, ?_⟩
  · exact (convex_iff (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)
  · rw [convex_iff (by norm_num) (by norm_num) (by norm_num)]
    norm_num

end MathFinLib.Examples.VShapedSmile
