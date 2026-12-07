/-
Copyright (c) 2026 Tasqo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tasqo, Raphael Coelho
-/
module

public import MathFin.Init
public import MathFin.Probability.Analysis.CallPayoff
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp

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

The statements about a random variable `X` under a measure `μ` are the general form; the
statements about `callTransform ρ` are their instance at `X = id`, and `callTransform_map` carries
one to the other.

## Main definitions

* `callTransform ρ K`: `∫ (x − K)⁺ dρ(x)`, the call price at strike `K` of the law `ρ`.

## Main results

* `callTransform_map`: the call transform of the law of `X` is `K ↦ ∫ (X − K)⁺ dμ`.
* `integral_call_pos_iff`, `integral_max_zero_pos_iff`, `integral_put_pos_iff`: the call is
  worth something exactly when `X` exceeds the strike with positive probability (at the strike
  `0`: the positive part has a positive mean exactly when `X` can be positive), and the put when
  `X` falls below it.
* `antitone_integral_call`, `antitone_callTransform`, `lipschitzWith_callTransform`,
  `continuous_callTransform`, `convexOn_callTransform`: the call transform is nonincreasing,
  convex and Lipschitz in the strike, with the total mass as constant; `convexOn_integral_call`,
  `lipschitzWith_integral_call` and `continuous_integral_call` are the statements for a random
  variable.
* `tendsto_integral_call_atTop`, `tendsto_callTransform_atTop`: the call transform vanishes at
  large strikes.
* `lintegral_lintegral_Ioo`: Tonelli for a tail integral,
  `∫ (∫_a^x f(y) dy) dρ(x) = ∫_a^∞ f(y) · ρ (y, ∞) dy`.
* `lintegral_Ioi_measure_Ioi`, `ofReal_callTransform`: the call payoff as an integral of the tail.
* `lintegral_rpow_neg_callTransform_mul_tail_lt_top`: `∫_{K₀}^∞ C(u)^{−θ} ρ(u, ∞) du < ∞` for
  `0 ≤ θ < 1`, where `C` is the call transform of a law with a finite mean and full support on the
  right (`C' = −ρ(u, ∞)`, so the integral is that of `−C^{−θ} C'`).

## Tags

call price in strike, stop-loss transform, layer cake, tail integral, MSC 60E05, MSC 91G20
-/

@[expose] public section

namespace MathFin

open Filter MeasureTheory Set Real
open scoped ENNReal NNReal Topology

/-- **The call transform of a law**: `callTransform ρ K = ∫ (x − K)⁺ dρ(x)`, the undiscounted
price at strike `K` of the call on a variable with law `ρ` (the stop-loss transform of a loss).
It is a Bochner integral, so it is `0` for a law with no finite mean; every statement about it
carries the integrability `Integrable id ρ` that makes it a price. -/
noncomputable def callTransform (ρ : Measure ℝ) (K : ℝ) : ℝ :=
  ∫ x, max (x - K) 0 ∂ρ

section Variable

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ} {K : ℝ}

/-- **The call transform of the law of `X` is the call price of `X`**:
`callTransform (μ.map X) K = ∫ (X − K)⁺ dμ`. -/
theorem callTransform_map (hX : AEMeasurable X μ) (K : ℝ) :
    callTransform (μ.map X) K = ∫ ω, max (X ω - K) 0 ∂μ :=
  integral_map hX ((continuous_id.sub continuous_const).max continuous_const).aestronglyMeasurable

/-- **The call is worth something exactly when `X` exceeds the strike with positive
probability.** -/
theorem integral_call_pos_iff (h : Integrable (fun ω ↦ max (X ω - K) 0) μ) :
    0 < ∫ ω, max (X ω - K) 0 ∂μ ↔ μ {ω | K < X ω} ≠ 0 := by
  rw [integral_pos_iff_support_of_nonneg (f := fun ω ↦ max (X ω - K) 0)
    (fun ω ↦ le_max_right _ _) h, pos_iff_ne_zero]
  have hs : Function.support (fun ω ↦ max (X ω - K) 0) = {ω | K < X ω} := by
    ext ω
    simp [Function.mem_support]
  rw [hs]

/-- **The positive part has a positive mean exactly when `X` is positive with positive
probability**: the call struck at `0` (`integral_call_pos_iff`). -/
theorem integral_max_zero_pos_iff (h : Integrable (fun ω ↦ max (X ω) 0) μ) :
    0 < ∫ ω, max (X ω) 0 ∂μ ↔ μ {ω | 0 < X ω} ≠ 0 := by
  simpa only [sub_zero] using
    integral_call_pos_iff (μ := μ) (X := X) (K := 0) (by simpa only [sub_zero] using h)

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

/-- **The call transform vanishes at large strikes**: `∫ (X − K)⁺ dμ → 0` as `K → ∞`, by
dominated convergence. -/
theorem tendsto_integral_call_atTop (hX : Integrable X μ) :
    Tendsto (fun K ↦ ∫ ω, max (X ω - K) 0 ∂μ) atTop (𝓝 0) := by
  simpa using tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atTop)
    (F := fun K ω ↦ max (X ω - K) 0) (f := fun _ ↦ 0) (fun ω ↦ |X ω|)
    (.of_forall fun K ↦ ((hX.aemeasurable.sub_const K).max aemeasurable_const).aestronglyMeasurable)
    (by
      filter_upwards [eventually_ge_atTop 0] with K hK
      exact .of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith [le_abs_self (X ω)]) (abs_nonneg _))
    hX.abs
    (.of_forall fun ω ↦ tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop (X ω)] with K hK
      exact (max_eq_right (by linarith)).symm))

variable [IsFiniteMeasure μ]

/-- **The call payoff of an integrable variable is integrable**, at every strike. -/
theorem integrable_call (hX : Integrable X μ) (K : ℝ) : Integrable (fun ω ↦ max (X ω - K) 0) μ :=
  (hX.sub (integrable_const K)).pos_part

/-- **The call price is nonincreasing in the strike**: higher strikes are worth less
(`antitone_call_payoff`, integrated). -/
theorem antitone_integral_call (hX : Integrable X μ) :
    Antitone fun K ↦ ∫ ω, max (X ω - K) 0 ∂μ :=
  fun K K' h ↦ integral_mono (integrable_call hX K') (integrable_call hX K)
    fun ω ↦ antitone_call_payoff (X ω) h


/-- **The call transform is Lipschitz in the strike**, with the total mass as constant:
`|(x − K)⁺ − (x − K')⁺| ≤ |K − K'|`. -/
theorem lipschitzWith_integral_call (hX : Integrable X μ) :
    LipschitzWith (μ univ).toNNReal fun K ↦ ∫ ω, max (X ω - K) 0 ∂μ := by
  refine LipschitzWith.of_dist_le_mul fun K K' ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, ← integral_sub (integrable_call hX K) (integrable_call hX K')]
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ ω, |max (X ω - K) 0 - max (X ω - K') 0| ∂μ ≤ ∫ _, |K - K'| ∂μ :=
        integral_mono ((integrable_call hX K).sub (integrable_call hX K')).abs (integrable_const _)
          fun ω ↦ abs_call_payoff_sub_le (X ω) K K'
    _ = ((μ univ).toNNReal : ℝ) * |K - K'| := by
        rw [integral_const, smul_eq_mul]
        rfl

/-- **The call price of an integrable variable is continuous in the strike.** -/
theorem continuous_integral_call (hX : Integrable X μ) :
    Continuous fun K ↦ ∫ ω, max (X ω - K) 0 ∂μ :=
  (lipschitzWith_integral_call hX).continuous

/-- **The call price is convex in the strike, under any law.** For an integrable `X` under a finite
measure `μ`, `k ↦ ∫ (X − k)⁺ dμ` is convex: integration against a positive measure preserves the
convexity of the payoff (`convexOn_call_payoff`), which is Mathlib's
`integral_convexOn_of_integrand_ae`. -/
theorem convexOn_integral_call (hX : Integrable X μ) :
    ConvexOn ℝ univ fun k ↦ ∫ ω, max (X ω - k) 0 ∂μ :=
  integral_convexOn_of_integrand_ae convex_univ (ae_of_all _ fun ω ↦ convexOn_call_payoff (X ω))
    fun k _ ↦ integrable_call hX k

end Variable

/-- **Tonelli for a tail integral**: `∫ (∫_a^x f(y) dy) dρ(x) = ∫_a^∞ f(y) · ρ (y, ∞) dy`. It is
the `ℝ≥0∞` form of Mathlib's layer cake `lintegral_comp_eq_lintegral_meas_lt_mul`, for an integrand
that need not be locally integrable. -/
theorem lintegral_lintegral_Ioo (ρ : Measure ℝ) [SFinite ρ] {f : ℝ → ℝ≥0∞} {a : ℝ}
    (hf : AEMeasurable f (volume.restrict (Ioi a))) :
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
`∫_{(0,∞)} f(a + t) dt = ∫_{(a,∞)} f(u) du`. -/
theorem lintegral_Ioi_add_left (f : ℝ → ℝ≥0∞) (a : ℝ) :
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
  rw [setLIntegral_congr_fun measurableSet_Ioi hset, lintegral_Ioi_add_left (fun u ↦ ρ (Ioi u)) a]

section Law

variable {ρ : Measure ℝ}

/-- **The call transform is the call price of the law's own variable.** -/
theorem callTransform_eq (K : ℝ) : callTransform ρ K = ∫ x, max (x - K) 0 ∂ρ := rfl

/-- **The call transform is nonnegative.** -/
theorem callTransform_nonneg (K : ℝ) : 0 ≤ callTransform ρ K :=
  integral_nonneg fun _ ↦ le_max_right _ _

/-- **The call is worth something exactly when the law charges the half-line above the
strike** (`integral_call_pos_iff`). -/
theorem callTransform_pos_iff [IsFiniteMeasure ρ] (hρ : Integrable id ρ) (K : ℝ) :
    0 < callTransform ρ K ↔ ρ (Ioi K) ≠ 0 :=
  integral_call_pos_iff (integrable_call hρ K)

/-- **The call transform is nonincreasing in the strike**: higher strikes are worth less
(`antitone_integral_call` for the law of the variable). -/
theorem antitone_callTransform [IsFiniteMeasure ρ] (hρ : Integrable id ρ) :
    Antitone (callTransform ρ) :=
  antitone_integral_call hρ

/-- **The call transform is Lipschitz in the strike**, with the total mass as constant
(`lipschitzWith_integral_call` for the law of the variable). -/
theorem lipschitzWith_callTransform [IsFiniteMeasure ρ] (hρ : Integrable id ρ) :
    LipschitzWith (ρ univ).toNNReal (callTransform ρ) :=
  lipschitzWith_integral_call hρ

/-- **The call transform is continuous in the strike.** -/
theorem continuous_callTransform [IsFiniteMeasure ρ] (hρ : Integrable id ρ) :
    Continuous (callTransform ρ) :=
  continuous_integral_call hρ

/-- **The call transform is convex in the strike** (`convexOn_integral_call` for the law of the
variable). -/
theorem convexOn_callTransform [IsFiniteMeasure ρ] (hρ : Integrable id ρ) :
    ConvexOn ℝ univ (callTransform ρ) :=
  convexOn_integral_call hρ

/-- **The call transform vanishes at large strikes** (`tendsto_integral_call_atTop` for the law of
the variable). -/
theorem tendsto_callTransform_atTop (hρ : Integrable id ρ) :
    Tendsto (callTransform ρ) atTop (𝓝 0) :=
  tendsto_integral_call_atTop hρ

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

end MathFin
