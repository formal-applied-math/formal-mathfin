/-
Copyright (c) 2026 Alfredo Garcia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alfredo Garcia
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Sign.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The informed trader's best response to a price-impact curve

An informed trader who knows the value `v` and expects to pay `F(x)` per share for the order `x`
earns `x (v − F x)`. This file studies a strategy `φ` that is optimal at every `v`, for a
differentiable curve `F`. Nothing is assumed about `φ` itself: that it increases, and is continuous
off a countable set, follows from optimality.

The optimal profit `W(v) = φ(v)(v − F(φ v))` is the supremum over `x` of the affine functions
`v ↦ x (v − F x)`, with subgradient `φ(v)`, so `W' = φ` wherever `φ` is continuous. The
first-order condition `v − F(φ v) = φ(v) F'(φ v)` gives `W = φ² F'(φ)`. Hence the signed root
`sign(φ) √(2W)` has derivative `1 / √(2 F'(φ))` almost everywhere.

## Main definitions

* `IsBestResponse F φ`: the order `φ v` maximises `x (v − F x)` over `x`, at every value `v`.
* `signedRootProfit F φ`: the signed root `sign(φ v) √(2 W(v))` of twice the optimal profit.

## Main results

* `IsBestResponse.sub_eq_mul`: the first-order condition `v − F(φ v) = φ(v) F'(φ v)`.
* `IsBestResponse.monotone`: a best response is monotone, for any curve.
* `IsBestResponse.strictMono`: it is strictly increasing when the curve is differentiable.
* `IsBestResponse.hasDerivAt_profit`: the envelope formula `W' = φ` at continuity points of `φ`.
* `IsBestResponse.monotone_signedRootProfit`: the signed root is monotone.
* `IsBestResponse.ae_hasDerivAt_signedRootProfit`: almost everywhere `0 < F'(φ v)` and the signed
  root has derivative `1 / √(2 F'(φ v))`.

## References

* [P. K. Monteiro and R. Tourky, *The One-Period Gaussian Kyle Model Has Exactly One
  Equilibrium*][MonteiroTourky2026], §§2.6 and 4.2

## Tags

informed trading, price impact, best response, envelope theorem, Kyle model, MSC 91B26, JEL D82
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory Set Filter
open scoped Topology

/-- The order `φ v` maximises the profit `x (v − F x)` over every order `x`, at every value `v`. -/
def IsBestResponse (F φ : ℝ → ℝ) : Prop :=
  ∀ v x, x * (v - F x) ≤ φ v * (v - F (φ v))

/-- The signed root `sign(φ v) √(2 W(v))` of twice the optimal profit `W(v) = φ(v)(v − F(φ v))`. -/
noncomputable def signedRootProfit (F φ : ℝ → ℝ) (v : ℝ) : ℝ :=
  SignType.sign (φ v) * √(2 * (φ v * (v - F (φ v))))

namespace IsBestResponse

variable {F F' φ : ℝ → ℝ}

/-- **The first-order condition** `v − F(φ v) = φ(v) F'(φ v)`. -/
lemma sub_eq_mul (hF : ∀ x, HasDerivAt F (F' x) x)
    (hopt : IsBestResponse F φ) (v : ℝ) :
    v - F (φ v) = φ v * F' (φ v) := by
  have hd : HasDerivAt (fun x ↦ x * (v - F x)) (1 * (v - F (φ v)) + φ v * (0 - F' (φ v))) (φ v) :=
    (hasDerivAt_id' (φ v)).mul ((hasDerivAt_const _ v).sub (hF _))
  have hm : IsLocalMax (fun x ↦ x * (v - F x)) (φ v) := Eventually.of_forall (hopt v)
  linarith [hm.hasDerivAt_eq_zero hd]

/-- The order `φ v` is a subgradient of the optimal profit at `v`. -/
lemma profit_add_le (hopt : IsBestResponse F φ) (v w : ℝ) :
    φ v * (v - F (φ v)) + φ v * (w - v) ≤ φ w * (w - F (φ w)) := by
  linarith [hopt w (φ v)]

/-- A best response is monotone, for any curve `F`. -/
theorem monotone (hopt : IsBestResponse F φ) : Monotone φ := by
  intro v w hvw
  rcases hvw.eq_or_lt with rfl | hvw
  · exact le_rfl
  by_contra! h
  nlinarith [hopt.profit_add_le v w, hopt.profit_add_le w v]

/-- A best response to a differentiable curve is strictly increasing. -/
theorem strictMono (hF : ∀ x, HasDerivAt F (F' x) x)
    (hopt : IsBestResponse F φ) : StrictMono φ := by
  intro v w hvw
  refine lt_of_le_of_ne (hopt.monotone hvw.le) fun he ↦ ?_
  have h3 := hopt.sub_eq_mul hF v
  have h4 := hopt.sub_eq_mul hF w
  rw [he] at h3; linarith

/-- The optimal profit is nonnegative: the order `0` earns `0`. -/
lemma profit_nonneg (hopt : IsBestResponse F φ) (v : ℝ) :
    0 ≤ φ v * (v - F (φ v)) := by simpa using hopt v 0

/-- The square of the signed root is twice the optimal profit. -/
lemma signedRootProfit_sq (hopt : IsBestResponse F φ) (v : ℝ) :
    signedRootProfit F φ v ^ 2 = 2 * (φ v * (v - F (φ v))) := by
  have h := hopt.profit_nonneg v
  rw [signedRootProfit, mul_pow, Real.sq_sqrt (by positivity)]
  rcases lt_trichotomy (φ v) 0 with h | h | h <;> simp [h]

/-- The signed root of the optimal profit is monotone. -/
lemma monotone_signedRootProfit (hopt : IsBestResponse F φ) :
    Monotone (signedRootProfit F φ) := by
  intro v w hvw
  rcases hvw.eq_or_lt with rfl | hvw
  · exact le_rfl
  have hle := hopt.monotone hvw.le
  have h1 := hopt.profit_add_le v w
  have h2 := hopt.profit_add_le w v
  rcases lt_trichotomy (φ v) 0 with hv | hv | hv <;> rcases lt_trichotomy (φ w) 0 with hw | hw | hw
  all_goals try (exfalso; linarith)
  · simp only [signedRootProfit, sign_neg hv, sign_neg hw, SignType.coe_neg_one]
    have : √(2 * (φ w * (w - F (φ w)))) ≤ √(2 * (φ v * (v - F (φ v)))) :=
      Real.sqrt_le_sqrt (by nlinarith)
    linarith
  · simp [signedRootProfit, sign_neg hv, hw]
  · simp only [signedRootProfit, sign_neg hv, sign_pos hw, SignType.coe_neg_one, SignType.coe_one]
    nlinarith [Real.sqrt_nonneg (2 * (φ w * (w - F (φ w)))),
      Real.sqrt_nonneg (2 * (φ v * (v - F (φ v))))]
  · simp [signedRootProfit, hv, hw]
  · simp [signedRootProfit, sign_pos hw, hv]
  · simp only [signedRootProfit, sign_pos hv, sign_pos hw, SignType.coe_one, one_mul]
    exact Real.sqrt_le_sqrt (by nlinarith)

/-- **The envelope formula**: the optimal profit has derivative `φ v` where `φ` is continuous. -/
lemma hasDerivAt_profit (hopt : IsBestResponse F φ) {v : ℝ}
    (hc : ContinuousAt φ v) : HasDerivAt (fun v ↦ φ v * (v - F (φ v))) (φ v) v := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc0
  filter_upwards [Metric.continuousAt_iff'.1 hc c hc0] with w hw
  rw [Real.dist_eq] at hw
  have h1 := hopt.profit_add_le v w
  have h2 := hopt.profit_add_le w v
  simp only [smul_eq_mul, Real.norm_eq_abs]
  have h3 : |φ w * (w - F (φ w)) - φ v * (v - F (φ v)) - (w - v) * φ v| ≤
      |(φ w - φ v) * (w - v)| := by
    rw [abs_of_nonneg (by linarith)]
    exact le_trans (by linarith) (le_abs_self _)
  refine h3.trans ?_
  rw [abs_mul]; gcongr

/-- The optimal profit is positive at a continuity point of `φ` with a nonzero order. -/
lemma profit_pos (hopt : IsBestResponse F φ) {v : ℝ}
    (hc : ContinuousAt φ v) (h0 : φ v ≠ 0) : 0 < φ v * (v - F (φ v)) := by
  rcases h0.lt_or_gt with h | h
  · obtain ⟨w, hw, hvw⟩ : ∃ w, φ w < 0 ∧ v < w :=
      (((hc.eventually_lt_const h).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : Ioi v ∈ 𝓝[>] v)).exists
    nlinarith [hopt.profit_add_le w v, hopt.profit_nonneg w]
  · obtain ⟨w, hw, hvw⟩ : ∃ w, 0 < φ w ∧ w < v :=
      (((hc.eventually_const_lt h).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : Iio v ∈ 𝓝[<] v)).exists
    nlinarith [hopt.profit_add_le w v, hopt.profit_nonneg w]

/-- At a continuity point of `φ` with a nonzero order, the slope `F'(φ v)` is positive and the
signed root has derivative `1 / √(2 F'(φ v))`. -/
lemma deriv_pos_and_hasDerivAt_signedRootProfit (hF : ∀ x, HasDerivAt F (F' x) x)
    (hopt : IsBestResponse F φ) {v : ℝ}
    (hc : ContinuousAt φ v) (h0 : φ v ≠ 0) :
    0 < F' (φ v) ∧ HasDerivAt (signedRootProfit F φ) (√(2 * F' (φ v)))⁻¹ v := by
  have hW := hopt.profit_pos hc h0
  have hW' : φ v * (v - F (φ v)) = φ v ^ 2 * F' (φ v) := by rw [hopt.sub_eq_mul hF]; ring
  have hpos : 0 < F' (φ v) := by
    rw [hW'] at hW; exact (pos_iff_pos_of_mul_pos hW).1 (by positivity)
  refine ⟨hpos, ?_⟩
  have hs : √(2 * (φ v * (v - F (φ v)))) = |φ v| * √(2 * F' (φ v)) := by
    rw [hW', show 2 * (φ v ^ 2 * F' (φ v)) = φ v ^ 2 * (2 * F' (φ v)) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  have hd := (((hopt.hasDerivAt_profit hc).const_mul 2).sqrt (by positivity)).const_mul
    ((SignType.sign (φ v) : SignType) : ℝ)
  have hev : signedRootProfit F φ =ᶠ[𝓝 v] fun w ↦ (SignType.sign (φ v) : ℝ) *
      √(2 * (φ w * (w - F (φ w)))) := by
    rcases h0.lt_or_gt with h | h
    · filter_upwards [hc.eventually_lt_const h] with w hw
      simp [signedRootProfit, sign_neg h, sign_neg hw]
    · filter_upwards [hc.eventually_const_lt h] with w hw
      simp [signedRootProfit, sign_pos h, sign_pos hw]
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hs]
  have : 0 < √(2 * F' (φ v)) := by positivity
  rcases h0.lt_or_gt with h | h
  · rw [abs_of_neg h, sign_neg h]; simp; field_simp
  · rw [abs_of_pos h, sign_pos h]; simp; field_simp

/-- **Almost everywhere** the slope `F'(φ v)` is positive and the signed root has derivative
`1 / √(2 F'(φ v))`. -/
theorem ae_hasDerivAt_signedRootProfit (hF : ∀ x, HasDerivAt F (F' x) x)
    (hopt : IsBestResponse F φ) :
    ∀ᵐ v, 0 < F' (φ v) ∧ HasDerivAt (signedRootProfit F φ) (√(2 * F' (φ v)))⁻¹ v := by
  have hφ := hopt.strictMono hF
  have h1 : ∀ᵐ v, ContinuousAt φ v := hφ.monotone.countable_not_continuousAt.ae_notMem _ |>.mono
    fun v hv ↦ by simpa using hv
  have h2 : ∀ᵐ v, φ v ≠ 0 := by
    have : {v | φ v = 0}.Subsingleton := fun a ha b hb ↦ hφ.injective (ha.trans hb.symm)
    exact this.countable.ae_notMem _
  filter_upwards [h1, h2] with v a b using hopt.deriv_pos_and_hasDerivAt_signedRootProfit hF a b

end IsBestResponse

end MathFinLib
