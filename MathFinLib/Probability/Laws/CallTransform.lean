/-
Copyright (c) 2026 Pavel Gusev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pavel Gusev, Raphael Coelho, Yang Ye, axknxla
-/
module

public import MathFinLib.Init
public import MathFinLib.Probability.Analysis.CallPayoff
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.MeasureTheory.Integral.Prod

/-!
# The call transform of a law

For a law `ρ` on `ℝ` with a finite mean, the function `K ↦ ∫ (x − K)⁺ dρ` is the undiscounted call
price in the strike (the stop-loss transform in insurance). It is named `callTransform ρ`, and for
the law `μ.map X` of a random variable it is `K ↦ ∫ (X − K)⁺ dμ` (`callTransform_map`). This file
collects the facts about it that use nothing but the law: when it is positive, monotone, convex,
Lipschitz and continuous in the strike, its limit at large strikes, and its expression as an
integral of the tail, `∫ (x − a)⁺ dρ = ∫_a^∞ ρ (u, ∞) du`. The payoff facts it integrates
(convexity, monotonicity and the Lipschitz bound of `K ↦ (x − K)⁺`) are in
`Probability/Analysis/CallPayoff.lean`.

The library's other facts about the call transform are stated where they are used: strict
convexity in the strike (`strictConvexOn_integral_call`,
`Models/BlackScholes/StrikeConvexity.lean`),
put–call parity (`Contracts.integral_call_sub_put`, `Pricing/Parity.lean`), differentiability in
the strike (`hasDerivAt_integral_call`, `Models/ModelFree/CallSpreadDigital.lean`), and the call
transform of a positive mean-one variable as a normalised call price function
(`isNormalizedCallPrice_integral_call`, `Models/ModelFree/MarketCallPrice.lean`).

The law-level statements are primary: each property of `callTransform ρ` is proved once, and the
statement about a random variable `X` under a measure `μ` is derived from it through
`callTransform_map`, at the law `μ.map X` of `X`.

## Main definitions

* `callTransform ρ K`: `∫ (x − K)⁺ dρ(x)`, the call price at strike `K` of the law `ρ`.
* `overshoot c x y`: the distance by which a move from `x` to `y` ends beyond the level `c`.

## Main results

* `callTransform_map`: the call transform of the law of `X` is `K ↦ ∫ (X − K)⁺ dμ`.
* `callTransform_pos_iff`: the call is worth something exactly when the law charges the half-line
  above the strike; `integral_call_pos_iff` and `integral_max_zero_pos_iff` are the statements for
  a random variable, and `integral_put_pos_iff` the put.
* `antitone_callTransform`, `lipschitzWith_callTransform`, `continuous_callTransform`,
  `convexOn_callTransform`: the call transform is nonincreasing, convex and Lipschitz in the
  strike, with the total mass as constant. `antitone_integral_call`, `lipschitzWith_integral_call`,
  `continuous_integral_call` and `convexOn_integral_call` derive for a random variable through
  `callTransform_map`.
* `tendsto_callTransform_atTop`, `tendsto_integral_call_atTop`: the call transform vanishes at
  large strikes.
* `lintegral_lintegral_Ioo_eq_lintegral_mul_measure_Ioi`: Tonelli for a tail integral,
  `∫ (∫_a^x f(y) dy) dρ(x) = ∫_a^∞ f(y) · ρ (y, ∞) dy`.
* `lintegral_Ioi_measure_Ioi`, `ofReal_callTransform`: the call payoff as an integral of the tail.
* `lintegral_rpow_neg_callTransform_mul_tail_lt_top`: `∫_{K₀}^∞ C(u)^{−θ} ρ(u, ∞) du < ∞` for
  `0 ≤ θ < 1`, where `C` is the call transform of a law with a finite mean and full support on the
  right (`C' = −ρ(u, ∞)`, so the integral is that of `−C^{−θ} C'`).
* `integral_max_sub_max_eq`: the change of the payoff of a book of calls between two prices of the
  underlying is the integral of the distribution function of the strikes.
* `integral_overshoot`: for two dates of a martingale, the mean distance by which the pair crosses a
  level is a difference of two call prices, so it depends only on the two laws.

## Tags

call price in strike, stop-loss transform, layer cake, tail integral, MSC 60E05, MSC 91G20
-/

@[expose] public section

namespace MathFinLib

open Filter MeasureTheory Set Real
open scoped ENNReal NNReal Topology

/-- **The call transform of a law**: `callTransform ρ K = ∫ (x − K)⁺ dρ(x)`, the undiscounted
price at strike `K` of the call on a variable with law `ρ` (the stop-loss transform of a loss).
The Bochner integral is `0` when the call payoff is nonintegrable. A finite law with integrable
identity has an integrable call payoff at every strike. -/
noncomputable def callTransform (ρ : Measure ℝ) (K : ℝ) : ℝ :=
  ∫ x, max (x - K) 0 ∂ρ

section Bridge

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ}

/-- **The call transform of the law of `X` is the call price of `X`**:
`callTransform (μ.map X) K = ∫ (X − K)⁺ dμ`. -/
theorem callTransform_map (hX : AEMeasurable X μ) (K : ℝ) :
    callTransform (μ.map X) K = ∫ ω, max (X ω - K) 0 ∂μ :=
  integral_map hX ((continuous_id.sub continuous_const).max continuous_const).aestronglyMeasurable

end Bridge

section Payoff

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ}

/-- **The call payoff of an integrable variable is integrable**, at every strike. -/
theorem integrable_call [IsFiniteMeasure μ] (hX : Integrable X μ) (K : ℝ) :
    Integrable (fun ω ↦ max (X ω - K) 0) μ :=
  (hX.sub (integrable_const K)).pos_part

end Payoff

section Law

variable {ρ : Measure ℝ}

/-- **The call transform is nonnegative.** -/
theorem callTransform_nonneg (K : ℝ) : 0 ≤ callTransform ρ K :=
  integral_nonneg fun _ ↦ le_max_right _ _

private theorem callTransform_pos_iff_of_payoff_integrable (K : ℝ)
    (h : Integrable (fun x ↦ max (x - K) 0) ρ) :
    0 < callTransform ρ K ↔ ρ (Ioi K) ≠ 0 := by
  simp only [callTransform]
  rw [integral_pos_iff_support_of_nonneg (f := fun x ↦ max (x - K) 0)
    (fun x ↦ le_max_right _ _) h, pos_iff_ne_zero]
  have hs : Function.support (fun x : ℝ ↦ max (x - K) 0) = Ioi K := by
    ext x
    simp [Function.mem_support]
  rw [hs]

/-- A call under a finite law with integrable identity has positive value exactly when the
law gives positive mass to prices above the strike. -/
theorem callTransform_pos_iff [IsFiniteMeasure ρ] (hρ : Integrable id ρ) (K : ℝ) :
    0 < callTransform ρ K ↔ ρ (Ioi K) ≠ 0 :=
  callTransform_pos_iff_of_payoff_integrable K ((hρ.sub (integrable_const K)).pos_part)

/-- **The call transform is nonincreasing in the strike**: higher strikes are worth less. -/
theorem antitone_callTransform [IsFiniteMeasure ρ] (hρ : Integrable id ρ) :
    Antitone (callTransform ρ) :=
  fun K K' h ↦ integral_mono ((hρ.sub (integrable_const K')).pos_part)
    ((hρ.sub (integrable_const K)).pos_part) fun x ↦ antitone_call_payoff x h

/-- **The call transform is Lipschitz in the strike**, with the total mass as constant:
`|(x − K)⁺ − (x − K')⁺| ≤ |K − K'|`. -/
theorem lipschitzWith_callTransform [IsFiniteMeasure ρ] (hρ : Integrable id ρ) :
    LipschitzWith (ρ univ).toNNReal (callTransform ρ) := by
  refine LipschitzWith.of_dist_le_mul fun K K' ↦ ?_
  have hpay : ∀ L : ℝ, Integrable (fun x ↦ max (x - L) 0) ρ := fun L ↦ by
    simpa only [Pi.sub_apply, id_eq] using (hρ.sub (integrable_const L)).pos_part
  simp only [callTransform]
  rw [Real.dist_eq, Real.dist_eq, ← integral_sub (hpay K) (hpay K')]
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ x, |max (x - K) 0 - max (x - K') 0| ∂ρ ≤ ∫ _, |K - K'| ∂ρ :=
        integral_mono ((hpay K).sub (hpay K')).abs (integrable_const _)
          fun x ↦ abs_call_payoff_sub_le x K K'
    _ = ((ρ univ).toNNReal : ℝ) * |K - K'| := by
        rw [integral_const, smul_eq_mul]
        rfl

/-- **The call transform is continuous in the strike.** -/
theorem continuous_callTransform [IsFiniteMeasure ρ] (hρ : Integrable id ρ) :
    Continuous (callTransform ρ) :=
  (lipschitzWith_callTransform hρ).continuous

/-- **The call transform is convex in the strike, under any law.** For a law `ρ` with a finite
mean, `k ↦ ∫ (x − k)⁺ dρ(x)` is convex: integration against a positive measure preserves the
convexity of the payoff (`convexOn_call_payoff`), which is Mathlib's
`integral_convexOn_of_integrand_ae`. -/
theorem convexOn_callTransform [IsFiniteMeasure ρ] (hρ : Integrable id ρ) :
    ConvexOn ℝ univ (callTransform ρ) := by
  have heq : callTransform ρ = fun K ↦ ∫ x, max (x - K) 0 ∂ρ := funext fun K ↦ rfl
  rw [heq]
  exact integral_convexOn_of_integrand_ae convex_univ (ae_of_all _ fun x ↦ convexOn_call_payoff x)
    fun K _ ↦ (hρ.sub (integrable_const K)).pos_part

/-- **The call transform vanishes at large strikes**: `∫ (x − K)⁺ dρ → 0` as `K → ∞`, by
dominated convergence. -/
theorem tendsto_callTransform_atTop (hρ : Integrable id ρ) :
    Tendsto (callTransform ρ) atTop (𝓝 0) := by
  have heq : callTransform ρ = fun K ↦ ∫ x, max (x - K) 0 ∂ρ := funext fun K ↦ rfl
  rw [heq]
  simpa using tendsto_integral_filter_of_dominated_convergence (μ := ρ) (l := atTop)
    (F := fun K x ↦ max (x - K) 0) (f := fun _ ↦ 0) (fun x ↦ |x|)
    (.of_forall fun K ↦ ((hρ.aemeasurable.sub_const K).max aemeasurable_const).aestronglyMeasurable)
    (by
      filter_upwards [eventually_ge_atTop 0] with K hK
      exact .of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith [le_abs_self x]) (abs_nonneg _))
    hρ.abs
    (.of_forall fun x ↦ tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop x] with K hK
      exact (max_eq_right (by linarith)).symm))

/-- **Tonelli for a tail integral**: `∫ (∫_a^x f(y) dy) dρ(x) = ∫_a^∞ f(y) · ρ (y, ∞) dy`. It is
the `ℝ≥0∞` form of Mathlib's layer cake `lintegral_comp_eq_lintegral_meas_lt_mul`, for an integrand
that need not be locally integrable. -/
theorem lintegral_lintegral_Ioo_eq_lintegral_mul_measure_Ioi (ρ : Measure ℝ) [SFinite ρ]
    {f : ℝ → ℝ≥0∞} {a : ℝ} (hf : AEMeasurable f (volume.restrict (Ioi a))) :
    ∫⁻ x, (∫⁻ y in Ioo a x, f y) ∂ρ = ∫⁻ y in Ioi a, f y * ρ (Ioi y) := by
  have h1 (x : ℝ) : ∫⁻ y in Ioo a x, f y = ∫⁻ y in Ioi a, (Iio x).indicator f y := by
    rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Iio_inter_Ioi]
  simp_rw [h1]
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun y ↦ ?_
    have h2 : (fun x ↦ (Iio x).indicator f y) = (Ioi y).indicator fun _ ↦ f y := by
      funext x
      by_cases h : y < x <;> simp [h]
    rw [h2, lintegral_indicator measurableSet_Ioi, setLIntegral_const]
  · have h3 : (Function.uncurry fun x y ↦ (Iio x).indicator f y)
        = {z : ℝ × ℝ | z.2 < z.1}.indicator fun z ↦ f z.2 := by
      funext z
      by_cases h : z.2 < z.1 <;> simp [Function.uncurry, h]
    rw [h3]
    exact hf.comp_snd.indicator (measurableSet_lt measurable_snd measurable_fst)

/-- **A tail integral shifts to the half-line `(0, ∞)`**:
`∫_{(0,∞)} f (a + t) dt = ∫_{(a,∞)} f(u) du`, the integrand composed with the left addend. -/
theorem lintegral_Ioi_comp_add_left (f : ℝ → ℝ≥0∞) (a : ℝ) :
    ∫⁻ t in Ioi 0, f (a + t) = ∫⁻ u in Ioi a, f u := by
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_add_left_eq_self (μ := (volume : Measure ℝ)) ((Ioi a).indicator f) a]
  exact lintegral_congr fun t ↦ by
    simp only [indicator_apply, mem_Ioi, lt_add_iff_pos_right]

/-- **The call payoff as an integral of the tail**: `∫_a^∞ ρ (u, ∞) du = ∫ (x − a)⁺ dρ`. It is
Mathlib's layer cake `lintegral_eq_lintegral_meas_lt` for the payoff `(x − a)⁺`, whose level sets
`{t < (x − a)⁺}` are the tails `(a + t, ∞)`, followed by the shift `u = a + t`. -/
theorem lintegral_Ioi_measure_Ioi (ρ : Measure ℝ) (a : ℝ) :
    ∫⁻ u in Ioi a, ρ (Ioi u) = ∫⁻ x, ENNReal.ofReal (max (x - a) 0) ∂ρ := by
  rw [lintegral_eq_lintegral_meas_lt ρ (f := fun x : ℝ ↦ max (x - a) 0)
    (ae_of_all _ fun x ↦ le_max_right _ _)
    (by fun_prop : Measurable fun x : ℝ ↦ max (x - a) 0).aemeasurable]
  have hset (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      ρ {x | t < max (x - a) 0} = ρ (Ioi (a + t)) := by
    have ht' : 0 < t := ht
    congr 1
    ext x
    simp only [mem_ofPred_eq, mem_Ioi, lt_max_iff]
    constructor
    · rintro (h | h) <;> linarith
    · exact fun h ↦ .inl (by linarith)
  rw [setLIntegral_congr_fun measurableSet_Ioi hset,
    lintegral_Ioi_comp_add_left (fun u ↦ ρ (Ioi u)) a]

/-- **The call transform is the tail integral**: `∫ (x − a)⁺ dρ = ∫_a^∞ ρ (u, ∞) du`, in `ℝ≥0∞`
(`lintegral_Ioi_measure_Ioi`). -/
theorem ofReal_callTransform [IsFiniteMeasure ρ] (hρ : Integrable id ρ) (a : ℝ) :
    ENNReal.ofReal (callTransform ρ a) = ∫⁻ u in Ioi a, ρ (Ioi u) := by
  have h : Integrable (fun x : ℝ ↦ max (x - a) 0) ρ := integrable_call hρ a
  rw [lintegral_Ioi_measure_Ioi, callTransform,
    ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun _ ↦ le_max_right _ _)]

/-- **`∫_{K₀}^∞ C(u)^{−θ} ρ(u, ∞) du < ∞` for `0 ≤ θ < 1`**, where `C` is the call transform of a
finite law with a finite mean that charges every half-line `(K, ∞)`. Formally `C' = −ρ(u, ∞)`, so
the integral is that of `−C^{−θ} C'`, which is `C(K₀)^{1−θ}/(1 − θ)`; the proof makes this
rigorous without differentiating `C`. The strikes above `K₀` are cut into the levels
`A_i = {u ≥ b_i : C(u) > C(K₀) e^{−(i+1)}}`, where `b_i` is the first strike at which the call is
worth at most `C(K₀) e^{−i}`. On `A_i` the weight `C^{−θ}` is at most `C(K₀)^{−θ} e^{θ(i+1)}` and
the tail integral of `ρ` is at most `C(b_i) ≤ C(K₀) e^{−i}` (`ofReal_callTransform`), so level `i`
contributes `O(e^{−(1−θ) i})`, a convergent geometric series. -/
theorem lintegral_rpow_neg_callTransform_mul_tail_lt_top [IsFiniteMeasure ρ]
    (hρ : Integrable id ρ) (hsupp : ∀ K, ρ (Ioi K) ≠ 0) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (K₀ : ℝ) :
    ∫⁻ u in Ioi K₀, ENNReal.ofReal (callTransform ρ u ^ (-θ)) * ρ (Ioi u) < ∞ := by
  set C := callTransform ρ
  have hCpos (K : ℝ) : 0 < C K := (callTransform_pos_iff hρ K).2 (hsupp K)
  have hCanti : Antitone C := antitone_callTransform hρ
  have hCcont : Continuous C := continuous_callTransform hρ
  have hClim : Tendsto C atTop (𝓝 0) := tendsto_callTransform_atTop hρ
  set C₀ := C K₀
  have hC₀pos : 0 < C₀ := hCpos K₀
  have hδ0 : 0 < 1 - θ := sub_pos.2 hθ1
  -- the first strike at which the call is worth at most `C₀ e^{-i}`
  have hBne (i : ℕ) : {u | K₀ ≤ u ∧ C u ≤ C₀ * rexp (-(i : ℝ))}.Nonempty := by
    have h1 := hClim.eventually (ge_mem_nhds (mul_pos hC₀pos (exp_pos (-(i : ℝ)))))
    obtain ⟨u, hu1, hu2⟩ := (h1.and (eventually_ge_atTop K₀)).exists
    exact ⟨u, hu2, hu1⟩
  have hBcl (i : ℕ) : IsClosed {u | K₀ ≤ u ∧ C u ≤ C₀ * rexp (-(i : ℝ))} :=
    (isClosed_le continuous_const continuous_id).inter (isClosed_le hCcont continuous_const)
  have hBbdd (i : ℕ) : BddBelow {u | K₀ ≤ u ∧ C u ≤ C₀ * rexp (-(i : ℝ))} := ⟨K₀, fun u hu ↦ hu.1⟩
  set b : ℕ → ℝ := fun i ↦ sInf {u | K₀ ≤ u ∧ C u ≤ C₀ * rexp (-(i : ℝ))}
  have hbmem (i : ℕ) : K₀ ≤ b i ∧ C (b i) ≤ C₀ * rexp (-(i : ℝ)) :=
    (hBcl i).csInf_mem (hBne i) (hBbdd i)
  set A : ℕ → Set ℝ := fun i ↦ {u | b i ≤ u ∧ C₀ * rexp (-((i : ℝ) + 1)) < C u}
  have hAmeas (i : ℕ) : MeasurableSet (A i) :=
    measurableSet_Ici.inter (hCcont.measurable measurableSet_Ioi)
  -- the levels cover the strikes above `K₀`
  have hcover : Ioi K₀ ⊆ ⋃ i, A i := by
    intro u hu
    have hex : ∃ n : ℕ, C₀ * rexp (-((n : ℝ) + 1)) < C u := by
      obtain ⟨n, hn⟩ := exists_nat_gt (Real.log (C₀ / C u))
      refine ⟨n, ?_⟩
      have h1 : C₀ / C u < rexp ((n : ℝ) + 1) :=
        (Real.log_lt_iff_lt_exp (div_pos hC₀pos (hCpos u))).1 (by linarith)
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (exp_pos _)]
      rwa [div_lt_iff₀ (hCpos u), mul_comm] at h1
    refine mem_iUnion.2 ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
    refine csInf_le (hBbdd _) ⟨hu.le, ?_⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
    · rw [h0]
      simpa using hCanti hu.le
    · have h1 := Nat.find_min hex (Nat.sub_one_lt h0.ne')
      rw [not_lt] at h1
      have h2 : ((Nat.find hex - 1 : ℕ) : ℝ) + 1 = (Nat.find hex : ℝ) := by
        rw [Nat.cast_sub h0, Nat.cast_one]
        ring
      rwa [h2] at h1
  -- on each level the integral is at most a geometric term
  set c₁ := C₀ ^ (-θ) * C₀ * rexp 1
  have hc₁ : 0 < c₁ := mul_pos (mul_pos (Real.rpow_pos_of_pos hC₀pos _) hC₀pos) (exp_pos _)
  have hterm (i : ℕ) : ∫⁻ u in A i, ENNReal.ofReal (C u ^ (-θ)) * ρ (Ioi u)
      ≤ ENNReal.ofReal (c₁ * rexp (-(1 - θ) * ((i : ℝ) + 1))) := by
    have hD (u : ℝ) (hu : u ∈ A i) : ENNReal.ofReal (C u ^ (-θ)) * ρ (Ioi u)
        ≤ ENNReal.ofReal (C₀ ^ (-θ) * rexp (θ * ((i : ℝ) + 1))) * ρ (Ioi u) := by
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      calc C u ^ (-θ) ≤ (C₀ * rexp (-((i : ℝ) + 1))) ^ (-θ) :=
            Real.rpow_le_rpow_of_nonpos (mul_pos hC₀pos (exp_pos _)) hu.2.le (by linarith)
        _ = C₀ ^ (-θ) * rexp (θ * ((i : ℝ) + 1)) := by
            rw [Real.mul_rpow hC₀pos.le (exp_pos _).le, ← Real.exp_mul,
              show -((i : ℝ) + 1) * -θ = θ * ((i : ℝ) + 1) by ring]
    calc ∫⁻ u in A i, ENNReal.ofReal (C u ^ (-θ)) * ρ (Ioi u)
        ≤ ∫⁻ u in A i, ENNReal.ofReal (C₀ ^ (-θ) * rexp (θ * ((i : ℝ) + 1))) * ρ (Ioi u) :=
          setLIntegral_mono' (hAmeas i) hD
      _ = ENNReal.ofReal (C₀ ^ (-θ) * rexp (θ * ((i : ℝ) + 1))) * ∫⁻ u in A i, ρ (Ioi u) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (C₀ ^ (-θ) * rexp (θ * ((i : ℝ) + 1))) *
            ENNReal.ofReal (C₀ * rexp (-(i : ℝ))) := by
          refine mul_le_mul' le_rfl ?_
          calc ∫⁻ u in A i, ρ (Ioi u) ≤ ∫⁻ u in Ici (b i), ρ (Ioi u) :=
                lintegral_mono_set fun u hu ↦ hu.1
            _ = ∫⁻ u in Ioi (b i), ρ (Ioi u) := setLIntegral_congr Ioi_ae_eq_Ici.symm
            _ = ENNReal.ofReal (C (b i)) := (ofReal_callTransform hρ _).symm
            _ ≤ _ := ENNReal.ofReal_le_ofReal (hbmem i).2
      _ = ENNReal.ofReal (c₁ * rexp (-(1 - θ) * ((i : ℝ) + 1))) := by
          rw [← ENNReal.ofReal_mul (mul_pos (Real.rpow_pos_of_pos hC₀pos _) (exp_pos _)).le]
          congr 1
          have e1 : rexp (θ * ((i : ℝ) + 1)) * rexp (-(i : ℝ))
              = rexp 1 * rexp (-(1 - θ) * ((i : ℝ) + 1)) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1
            ring
          simp only [c₁]
          linear_combination (C₀ ^ (-θ) * C₀) * e1
  calc ∫⁻ u in Ioi K₀, ENNReal.ofReal (C u ^ (-θ)) * ρ (Ioi u)
      ≤ ∫⁻ u in ⋃ i, A i, ENNReal.ofReal (C u ^ (-θ)) * ρ (Ioi u) := lintegral_mono_set hcover
    _ ≤ ∑' i, ∫⁻ u in A i, ENNReal.ofReal (C u ^ (-θ)) * ρ (Ioi u) := lintegral_iUnion_le _ _
    _ ≤ ∑' i : ℕ, ENNReal.ofReal (c₁ * rexp (-(1 - θ) * ((i : ℝ) + 1))) :=
        tsum_le_tsum hterm
    _ < ∞ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ (mul_pos hc₁ (exp_pos _)).le)
          ((Real.summable_exp_nat_mul_of_ge (neg_neg_of_pos hδ0)
            fun i ↦ (lt_add_one (i : ℝ)).le).mul_left c₁)]
        exact ENNReal.ofReal_lt_top

end Law

section Variable

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ} {K : ℝ}

/-- The call price of a variable, as the call transform of its law (`callTransform_map`). -/
private theorem integral_call_eq_callTransform_map (hXm : AEMeasurable X μ) :
    (fun K ↦ ∫ ω, max (X ω - K) 0 ∂μ) = callTransform (μ.map X) :=
  funext fun K ↦ (callTransform_map hXm K).symm

variable [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
/-- An integrable call payoff has positive mean exactly when the underlying exceeds the strike
on a set of positive measure. Use the law of the nonnegative payoff at strike zero. -/
theorem integral_call_pos_iff (h : Integrable (fun ω ↦ max (X ω - K) 0) μ) :
    0 < ∫ ω, max (X ω - K) 0 ∂μ ↔ μ {ω | K < X ω} ≠ 0 := by
  let Y := fun ω ↦ max (X ω - K) 0
  have hY : AEMeasurable Y μ := h.aemeasurable
  have hYint : Integrable id (μ.map Y) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable hY).mpr h
  have hpos : Integrable (fun y ↦ max (y - 0) 0) (μ.map Y) := by
    simpa only [sub_zero, id_eq] using hYint.pos_part
  have he := callTransform_pos_iff_of_payoff_integrable 0 hpos
  rw [callTransform_map hY, Measure.map_apply_of_aemeasurable hY measurableSet_Ioi] at he
  simpa [Y, max_assoc, Set.preimage, lt_max_iff] using he

omit [IsFiniteMeasure μ] in
/-- **The positive part has a positive mean exactly when `X` is positive with positive
probability**: the call struck at `0` (`integral_call_pos_iff`). -/
theorem integral_max_zero_pos_iff (h : Integrable (fun ω ↦ max (X ω) 0) μ) :
    0 < ∫ ω, max (X ω) 0 ∂μ ↔ μ {ω | 0 < X ω} ≠ 0 := by
  simpa only [sub_zero] using integral_call_pos_iff (μ := μ) (X := X) (K := 0)
    (by simpa only [sub_zero] using h)

omit [IsFiniteMeasure μ] in
/-- **The put is worth something exactly when `X` falls below the strike with positive
probability.** -/
theorem integral_put_pos_iff (h : Integrable (fun ω ↦ max (K - X ω) 0) μ) :
    0 < ∫ ω, max (K - X ω) 0 ∂μ ↔ μ {ω | X ω < K} ≠ 0 := by
  rw [integral_pos_iff_support_of_nonneg (f := fun ω ↦ max (K - X ω) 0)
    (fun ω ↦ le_max_right _ _) h, pos_iff_ne_zero]
  have hs : Function.support (fun ω ↦ max (K - X ω) 0) = {ω | X ω < K} := by
    ext ω
    simp [Function.mem_support]
  rw [hs]

/-- **The call price is nonincreasing in the strike**: higher strikes are worth less
(`antitone_callTransform` at the law `μ.map X` of `X`). -/
theorem antitone_integral_call (hX : Integrable X μ) :
    Antitone fun K ↦ ∫ ω, max (X ω - K) 0 ∂μ := by
  have hid := (integrable_map_measure measurable_id.aestronglyMeasurable
    hX.aemeasurable).mpr hX
  rw [integral_call_eq_callTransform_map hX.aemeasurable]
  exact antitone_callTransform hid

/-- **The call price is Lipschitz in the strike**, with the total mass as constant:
`|(x − K)⁺ − (x − K')⁺| ≤ |K − K'|` (`lipschitzWith_callTransform` at the law `μ.map X`). -/
theorem lipschitzWith_integral_call (hX : Integrable X μ) :
    LipschitzWith (μ univ).toNNReal fun K ↦ ∫ ω, max (X ω - K) 0 ∂μ := by
  have huniv : (μ univ : ℝ≥0∞) = (μ.map X) univ := by
    rw [Measure.map_apply_of_aemeasurable hX.aemeasurable MeasurableSet.univ, Set.preimage_univ]
  have hid := (integrable_map_measure measurable_id.aestronglyMeasurable
    hX.aemeasurable).mpr hX
  rw [integral_call_eq_callTransform_map hX.aemeasurable, huniv]
  exact lipschitzWith_callTransform hid

/-- **The call price of an integrable variable is continuous in the strike.** -/
theorem continuous_integral_call (hX : Integrable X μ) :
    Continuous fun K ↦ ∫ ω, max (X ω - K) 0 ∂μ :=
  (lipschitzWith_integral_call hX).continuous

/-- **The call price is convex in the strike, under any law.** For an integrable `X` under a finite
measure `μ`, `k ↦ ∫ (X − k)⁺ dμ` is convex (`convexOn_callTransform` at the law `μ.map X`). -/
theorem convexOn_integral_call (hX : Integrable X μ) :
    ConvexOn ℝ univ fun k ↦ ∫ ω, max (X ω - k) 0 ∂μ := by
  have hid := (integrable_map_measure measurable_id.aestronglyMeasurable
    hX.aemeasurable).mpr hX
  rw [integral_call_eq_callTransform_map hX.aemeasurable]
  exact convexOn_callTransform hid

omit [IsFiniteMeasure μ] in
/-- **The call price vanishes at large strikes**: `∫ (X − K)⁺ dμ → 0` as `K → ∞`
(`tendsto_callTransform_atTop` at the law `μ.map X`). -/
theorem tendsto_integral_call_atTop (hX : Integrable X μ) :
    Tendsto (fun K ↦ ∫ ω, max (X ω - K) 0 ∂μ) atTop (𝓝 0) := by
  have hid := (integrable_map_measure measurable_id.aestronglyMeasurable
    hX.aemeasurable).mpr hX
  rw [integral_call_eq_callTransform_map hX.aemeasurable]
  exact tendsto_callTransform_atTop hid

end Variable

/-! ### Crossing a level -/

section Crossing

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω} [IsFiniteMeasure Q] {X Y : Ω → ℝ}

/-- The distance by which a move from `x` to `y` ends beyond the level `c`: it is `(y − c)⁺` if the
move starts below `c`, and `(c − y)⁺` if it starts at `c` or above. It is zero if the move stays on
its side of the level. -/
noncomputable def overshoot (c x y : ℝ) : ℝ := if x < c then max (y - c) 0 else max (c - y) 0

theorem overshoot_nonneg (c x y : ℝ) : 0 ≤ overshoot c x y := by
  unfold overshoot; split_ifs <;> exact le_max_right _ _

theorem measurable_overshoot (c : ℝ) : Measurable fun p : ℝ × ℝ ↦ overshoot c p.1 p.2 :=
  .ite (measurableSet_lt measurable_fst measurable_const) (by fun_prop) (by fun_prop)

/-- The overshoot is a difference of two call payoffs, minus the gain of one unit that is held if
the move starts at the level or above. -/
theorem overshoot_eq_sub (c x y : ℝ) :
    overshoot c x y = max (y - c) 0 - max (x - c) 0 - if c ≤ x then y - x else 0 := by
  unfold overshoot
  rcases lt_or_ge x c with h | h
  · rw [ite_eq_left h, ite_eq_right h.not_ge, max_eq_right (by linarith : x - c ≤ 0)]
    ring
  · rw [ite_eq_right h.not_gt, ite_eq_left h, max_eq_left (by linarith : 0 ≤ x - c)]
    rcases le_total y c with h' | h'
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring

/-- The overshoot of two integrable random variables is integrable, for a finite measure. -/
theorem integrable_overshoot (hX : Integrable X Q) (hY : Integrable Y Q) (c : ℝ) :
    Integrable (fun ω ↦ overshoot c (X ω) (Y ω)) Q := by
  have hs : NullMeasurableSet {ω | c ≤ X ω} Q :=
    nullMeasurableSet_le aemeasurable_const hX.1.aemeasurable
  simp_rw [overshoot_eq_sub]
  exact ((integrable_call hY c).sub (integrable_call hX c)).sub ((hY.sub hX).indicator₀ hs)

/-- **Crossing a level.** Let `X` and `Y` be integrable for a finite measure, with
`E[Y − X; X ≥ c] = 0`, for instance a martingale with two dates. Then the mean overshoot at the
level `c` is the difference of the prices of the calls with strike `c` on `Y` and on `X`. So it
depends only on the laws of `X` and of `Y`, not on their joint law. -/
theorem integral_overshoot (hX : Integrable X Q) (hY : Integrable Y Q) {c : ℝ}
    (h : ∫ ω in {ω | c ≤ X ω}, (Y ω - X ω) ∂Q = 0) :
    ∫ ω, overshoot c (X ω) (Y ω) ∂Q = callTransform (Q.map Y) c - callTransform (Q.map X) c := by
  have hs : NullMeasurableSet {ω | c ≤ X ω} Q :=
    nullMeasurableSet_le aemeasurable_const hX.1.aemeasurable
  have h0 : ∫ ω, (if c ≤ X ω then Y ω - X ω else 0) ∂Q = 0 := by
    rw [← integral_indicator₀ hs] at h
    exact h
  have hYX : Integrable (fun ω ↦ if c ≤ X ω then Y ω - X ω else 0) Q := (hY.sub hX).indicator₀ hs
  have hYX' : Integrable (fun ω ↦ max (Y ω - c) 0 - max (X ω - c) 0) Q :=
    (integrable_call hY c).sub (integrable_call hX c)
  simp_rw [overshoot_eq_sub]
  rw [integral_sub hYX' hYX, h0, sub_zero, integral_sub (integrable_call hY c)
    (integrable_call hX c), callTransform_map hY.aemeasurable, callTransform_map hX.aemeasurable]

end Crossing

/-! ### A book of calls -/

/-- **A mixture of hinges is a primitive of the distribution function**: for a finite measure `ν`,
`∫ ((x - a)⁺ - (y - a)⁺) dν(a) = ∫_y^x ν (-∞, u) du`. For a book of calls with the strikes
distributed as `ν` this is the change of the payoff between two prices of the underlying. -/
theorem integral_max_sub_max_eq (ν : Measure ℝ) [IsFiniteMeasure ν] (x y : ℝ) :
    ∫ a, (max (x - a) 0 - max (y - a) 0) ∂ν = ∫ u in y..x, ν.real (Iio u) := by
  have key {x y : ℝ} (hyx : y ≤ x) :
      ∫ a, (max (x - a) 0 - max (y - a) 0) ∂ν = ∫ u in y..x, ν.real (Iio u) := by
    have h1 (a : ℝ) : max (x - a) 0 - max (y - a) 0
        = ∫ u in Ioc y x, (Ioi a).indicator (fun _ ↦ (1 : ℝ)) u := by
      rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        inter_comm, Ioc_inter_Ioi, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc]
      rcases le_total a y with h | h
      · rw [max_eq_left h, max_eq_left (sub_nonneg.2 (h.trans hyx)), max_eq_left (sub_nonneg.2 h),
          max_eq_left (sub_nonneg.2 hyx)]
        ring
      · rw [max_eq_right h, max_eq_right (sub_nonpos.2 h), sub_zero]
    have h2 (u : ℝ) : ν.real (Iio u) = ∫ a, (Ioi a).indicator (fun _ ↦ (1 : ℝ)) u ∂ν := by
      have e : (fun a ↦ (Ioi a).indicator (fun _ ↦ (1 : ℝ)) u) = (Iio u).indicator 1 := by
        ext a
        simp [indicator]
      rw [e, integral_indicator_one measurableSet_Iio]
    simp only [h1, h2, intervalIntegral.integral_of_le hyx]
    refine integral_integral_swap (f := fun a u ↦ (Ioi a).indicator (fun _ ↦ (1 : ℝ)) u) ?_
    refine Integrable.of_bound (C := 1) (Measurable.aestronglyMeasurable ?_)
      (.of_forall fun p ↦ ?_)
    · have e : (Function.uncurry fun a u : ℝ ↦ (Ioi a).indicator (fun _ ↦ (1 : ℝ)) u)
          = {p : ℝ × ℝ | p.1 < p.2}.indicator fun _ ↦ 1 := by
        ext p
        simp [indicator, Function.uncurry]
      rw [e]
      exact measurable_const.indicator (measurableSet_lt measurable_fst measurable_snd)
    · by_cases hp : p.1 < p.2 <;> simp [Function.uncurry, indicator, hp]
  rcases le_total y x with h | h
  · exact key h
  · rw [intervalIntegral.integral_symm, ← key h, ← integral_neg]
    exact integral_congr_ae (.of_forall fun a ↦ by ring)

end MathFinLib
