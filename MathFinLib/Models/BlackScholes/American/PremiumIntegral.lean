/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Models.BlackScholes.American.AmericanMarketPrice
public import MathFinLib.Models.BlackScholes.American.AmericanPutEuropeanBound
public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Foundation.Maturity
public import MathFinLib.Models.BlackScholes.American.Stopping.Regularity.BoundaryPhysicalUnits
public import MathFinLib.Models.BlackScholes.American.Stopping.Regularity.WaitingRate
public import MathFinLib.Models.BlackScholes.ImpliedVolExistence
public import MathFinLib.Models.BlackScholes.PriceLimits
public import MathFinLib.Probability.Martingales.ConditionalRate

/-!
# The early exercise premium of the American put as an integral

The American put is worth the European put plus the interest earned on the strike while the stock is
in the exercise region. With `P` the American value, `P_E` the European value and `b` the exercise
boundary as a function of the **time to maturity**, for the put without dividends

`P = P_E + ∫₀ᵀ e^{-ru} r K Q(S_u ≤ b(T - u)) du`.

The variable `u` is calendar time. Authors who write the boundary as a function of calendar time,
`B(u) = b(T - u)`, have `Q(S_u ≤ B(u))` here. At the spot `b(τ)` the American put is worth
`K - b(τ)`, and the formula becomes an integral equation for `b`.

With a dividend yield `q` of any sign the interest `r K` is replaced by the carry `r K - q S_u`.

## Method

The formula is the Doob–Meyer decomposition of the discounted option value `e^{-rt} V(S_t, T - t)`,
found from its conditional rate (`martingale_sub_integral_of_condExp_rate`): the expected loss over
a short wait is `(r K - q S_t) dt` in the exercise region, nothing in the continuation region, and
at most a constant times `dt` everywhere (`WaitingRate.lean`). The stock is on the boundary with
probability zero at each positive time. The usual derivation applies Itô's formula to a value that
is `C¹` across the boundary and `C²` off it, or the change-of-variable formula with local time on
curves; here smooth fit and continuity of the boundary are not used, only that the boundary is
monotone and that the value is bounded, continuous, and smooth inside the continuation region.

## Main definitions

* `exerciseCarry`: `r K - q S` at or below the exercise boundary, `0` above it.

## Main results

The rate satisfies `r ≥ 0` and the yield `q` is any real number, unless a condition is given.

* `martingale_discounted_americanPut_add_carry`: the Doob–Meyer decomposition.
* `americanPutValue_eq_bsDivPutPrice_add_carry`, `americanPutValue_eq_bsPutPrice_add_premium`: the
  premium formula with and without dividends, for every maturity `T ≥ 0`.
* `mul_brownianUsualExerciseBoundary_le`: `q b(τ) ≤ r K` for `τ > 0`.
* `brownianUsualExerciseBoundary_pos_iff`, `bsDivPutPrice_lt_americanPutValue_iff`: for a positive
  time to maturity the boundary is positive, and the American put strictly dearer than the European
  put at every positive spot, exactly when `r > 0` or `q < 0`.
* `americanPutValue_eq_bsDivPutFormula_add_integral`,
  `americanPutValue_eq_bsPutFormula_add_integral`: the premium formula in closed form, for `T > 0`;
  with dividends for `r > 0` or `q < 0`, without them for `r > 0`.
* `brownianUsualExerciseBoundary_integral_equation_dividend`,
  `brownianUsualExerciseBoundary_integral_equation`: the integral equation of the boundary, under
  the same conditions. Uniqueness of its solution is not proved.
* `MathFinLib.Contracts.BlackScholes.americanPrice_eq_price_europeanPut_add_premium`,
  `MathFinLib.Contracts.BlackScholes.price_europeanPut_lt_americanPrice_iff`,
  `MathFinLib.Contracts.BlackScholes.americanPrice_le_price_europeanPut_add_interest`: the premium
  formula, its sign and the bound `K (1 - e^{-rT})` for the prices of the Black–Scholes market under
  its Girsanov pricing measure.
* `exerciseThreshold_eq_brownianUsualExerciseBoundary`: every filtered Brownian motion with
  continuous paths has the same exercise boundary.

## References

* [P. Carr, R. A. Jarrow and R. Myneni, *Alternative characterizations of American put
  options*][CarrJarrowMyneni1992], for the premium formula
* [I. J. Kim, *The analytic valuation of American options*][Kim1990], for the premium formula with
  a dividend yield and the integral equation
* [G. Peskir, *On the American option problem*][Peskir2005], for the uniqueness of the solution of
  the integral equation, which is not proved here
* [K. Nedaiasl, A. Foroush Bastani and A. Rafiee, *A Product Integration Method for the
  Approximation of the Early Exercise Boundary in the American Option Pricing
  Problem*][NedaiaslBastaniRafiee2017], (2.8) and (2.11), which state the equation and the premium
  formula with a dividend yield; the statements here were compared with them

## Tags

American put, early exercise premium, exercise boundary, integral equation, Doob–Meyer
decomposition, free boundary, MSC 91G20, MSC 60G40, MSC 45D05, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Stopping

open Set Filter MeasureTheory ProbabilityTheory Boundary
open scoped NNReal ENNReal Topology

/-- **The carry of early exercise.** At time to maturity `τ` and spot `S`, the interest on the
strike less the dividends on the stock, `r K - q S`, when `S` is at or below the exercise boundary,
and `0` above it. -/
noncomputable def exerciseCarry (K r q σ : ℝ) (τ : ℝ≥0) (S : ℝ) : ℝ :=
  if S ≤ brownianUsualExerciseBoundary K r q σ τ then r * K - q * S else 0

section Carry

variable {K r q σ : ℝ}

/-- The carry is measurable in the time to maturity and the spot together. -/
theorem exerciseCarry_measurable (hK : 0 ≤ K) (hr : 0 ≤ r) :
    Measurable fun z : ℝ≥0 × ℝ ↦ exerciseCarry K r q σ z.1 z.2 :=
  Measurable.ite (measurableSet_le measurable_snd
    ((brownianUsualExerciseBoundary_antitone hK hr).measurable.comp measurable_fst))
    (measurable_const.sub (measurable_const.mul measurable_snd)) measurable_const

/-- The carry is bounded, since the exercise region lies below the strike. -/
theorem abs_exerciseCarry_le (hK : 0 ≤ K) (hr : 0 ≤ r) (τ : ℝ≥0) {S : ℝ} (hS : 0 ≤ S) :
    |exerciseCarry K r q σ τ S| ≤ (r + |q|) * K := by
  unfold exerciseCarry
  split_ifs with h
  · have h1 : S ≤ K := h.trans (brownianUsualExerciseBoundary_bounds hK hr τ).2
    calc |r * K - q * S| ≤ |r * K| + |q * S| := abs_sub _ _
      _ = r * K + |q| * S := by rw [abs_mul q, abs_of_nonneg (mul_nonneg hr hK), abs_of_nonneg hS]
      _ ≤ _ := by nlinarith [abs_nonneg q]
  · rw [abs_zero]; positivity

end Carry

section Drift

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {K r q σ S : ℝ}

/-- The cost, in normalized units, of waiting from time `i` to time `j` at log-moneyness `x`. -/
private noncomputable def waitingCost (r q σ : ℝ) (T i j : ℝ≥0) (x : ℝ) : ℝ :=
  canonicalPrice (normalizedRate r σ) (normalizedRate q σ) x (σ ^ 2 / 2 * ((T : ℝ) - i)).toNNReal -
    linearPriceEvolution (fun y ↦ canonicalPrice (normalizedRate r σ) (normalizedRate q σ) y
      (σ ^ 2 / 2 * ((T : ℝ) - j)).toNNReal) (normalizedRate r σ) (normalizedRate q σ)
      (σ ^ 2 / 2 * ((T : ℝ) - j)) x (σ ^ 2 / 2 * ((T : ℝ) - i))

omit mΩ in
private theorem gbmValue_eq_exp_logSpot (hK : 0 < K) (hS : 0 < S) (t : ℝ≥0) (ω : Ω) :
    gbmValue S (r - q) σ t (W t ω) = K * Real.exp (classicalLogSpot W K r q σ S t ω) := by
  simp only [classicalLogSpot, Real.exp_add, Real.exp_log (div_pos hS hK), gbmValue]
  field_simp

omit mΩ in
/-- The discounted American put along the stock, frozen at maturity, in canonical coordinates. -/
private theorem candidate_eq (hK : 0 < K) (hr : 0 ≤ r) (hσ : 0 < σ) (hS : 0 < S) (T t : ℝ≥0)
    (ω : Ω) :
    classicalCandidate W K r q σ S
      (fun x t => canonicalPrice (normalizedRate r σ) (normalizedRate q σ) x t.toNNReal) T t ω =
      Real.exp (-r * (min t T : ℝ≥0)) * brownianUsualAmericanPut K r q σ
        (gbmValue S (r - q) σ (min t T : ℝ≥0) (W (min t T) ω)) (T - min t T) := by
  have hpos : 0 < gbmValue S (r - q) σ (min t T : ℝ≥0) (W (min t T) ω) :=
    mul_pos hS (Real.exp_pos _)
  rw [brownianUsualAmericanPut_normalization hK hr hσ hpos, NNReal.coe_sub (min_le_right t T),
    gbmValue_eq_exp_logSpot hK hS, mul_div_cancel_left₀ _ hK.ne', Real.log_exp]
  simp only [classicalCandidate, NNReal.coe_min]

/-- The conditional increment of the discounted American put is minus the discounted waiting
cost. -/
private theorem condExp_candidate_sub (hW : IsFilteredPreBrownian W 𝓕 P) (hr : 0 ≤ r) (hσ : 0 < σ)
    {i j T : ℝ≥0} (hij : i ≤ j) (hjT : j ≤ T)
    (hint : ∀ t, Integrable (classicalCandidate W K r q σ S
      (fun x t => canonicalPrice (normalizedRate r σ) (normalizedRate q σ) x t.toNNReal) T t) P)
    (hmeas : StronglyMeasurable[𝓕 i] (classicalCandidate W K r q σ S
      (fun x t => canonicalPrice (normalizedRate r σ) (normalizedRate q σ) x t.toNNReal) T i)) :
    P[classicalCandidate W K r q σ S
      (fun x t => canonicalPrice (normalizedRate r σ) (normalizedRate q σ) x t.toNNReal) T j -
        classicalCandidate W K r q σ S
          (fun x t => canonicalPrice (normalizedRate r σ) (normalizedRate q σ) x t.toNNReal)
            T i | 𝓕 i] =ᵐ[P]
      fun ω ↦ -(Real.exp (-r * i) * K *
        waitingCost r q σ T i j (classicalLogSpot W K r q σ S i ω)) := by
  set k := normalizedRate r σ
  set h := normalizedRate q σ
  have hk : 0 ≤ k := by simp only [k, normalizedRate]; positivity
  set a := σ ^ 2 / 2 * ((T : ℝ) - j)
  set t := σ ^ 2 / 2 * ((T : ℝ) - i)
  set f : ℝ → ℝ := fun y ↦ canonicalPrice k h y a.toNNReal
  have hf : Continuous f := (canonicalPrice_clamped_continuous hk).comp
    (continuous_id.prodMk continuous_const)
  have hfb (y : ℝ) : ‖f y‖ ≤ 1 := by
    obtain ⟨h1, h2⟩ := canonicalPrice_bounds (h := h) hk y a.toNNReal
    rw [Real.norm_of_nonneg ((le_max_right _ _).trans h1)]
    exact h2
  have hY : classicalCandidate W K r q σ S (fun x t => canonicalPrice k h x t.toNNReal) T j =
      (Real.exp (-r * j) * K) •
        fun ω ↦ f (logState W (r - q - σ ^ 2 / 2) σ (Real.log (S / K)) j ω) := by
    funext ω
    simp only [classicalCandidate, min_eq_left hjT, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rfl
  have h1 := condExp_sub (hint j) (hint i) (𝓕 i)
  have h2 := condExp_smul (μ := P) (Real.exp (-r * j) * K)
    (fun ω ↦ f (logState W (r - q - σ ^ 2 / 2) σ (Real.log (S / K)) j ω)) (𝓕 i)
  have h3 := logState_isGaussianMarkov hW (r - q - σ ^ 2 / 2) σ (Real.log (S / K)) hf hfb hij
  have h4 := condExp_of_stronglyMeasurable (𝓕.le i) hmeas (hint i)
  have htime : 2 * (t - a) = σ ^ 2 * ((j : ℝ) - i) := by simp only [t, a]; ring
  have hrate : k * (t - a) = r * ((j : ℝ) - i) := by
    simp only [t, a, k, normalizedRate]; field_simp; ring
  have hdrift : (k - h - 1) * (t - a) = (r - q - σ ^ 2 / 2) * ((j : ℝ) - i) := by
    simp only [t, a, k, h, normalizedRate]; field_simp; ring
  have hexp : Real.exp (-r * j) = Real.exp (-r * i) * Real.exp (-k * (t - a)) := by
    rw [← Real.exp_add, neg_mul k, hrate]; congr 1; ring
  rw [← hY] at h2
  filter_upwards [h1, h2, h3] with ω h1 h2 h3
  rw [h1, Pi.sub_apply, h4, h2, Pi.smul_apply, h3, smul_eq_mul]
  have hL : logState W (r - q - σ ^ 2 / 2) σ (Real.log (S / K)) i ω =
      classicalLogSpot W K r q σ S i ω := rfl
  simp only [waitingCost, linearPriceEvolution, classicalCandidate, min_eq_left (hij.trans hjT)]
  rw [hL, hexp, ← htime, ← hdrift]
  ring

/-- The discounted waiting cost lies between `0` and `(r + max (-q) 0) K (j - i)`. -/
private theorem waitingCost_bounds (hK : 0 ≤ K) (hr : 0 ≤ r) (hσ : 0 < σ) {i j T : ℝ≥0}
    (hij : i ≤ j) (hjT : j ≤ T) (x : ℝ) :
    0 ≤ Real.exp (-r * i) * K * waitingCost r q σ T i j x ∧
      Real.exp (-r * i) * K * waitingCost r q σ T i j x ≤ (r + max (-q) 0) * K * ((j : ℝ) - i) := by
  have hk : 0 ≤ normalizedRate r σ := by unfold normalizedRate; positivity
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
  have hjT' : (j : ℝ) ≤ T := by exact_mod_cast hjT
  have ha : 0 ≤ σ ^ 2 / 2 * ((T : ℝ) - j) := mul_nonneg (by positivity) (by linarith)
  have hat : σ ^ 2 / 2 * ((T : ℝ) - j) ≤ σ ^ 2 / 2 * ((T : ℝ) - i) := by gcongr
  have h0 : 0 ≤ waitingCost r q σ T i j x :=
    sub_nonneg.mpr ((canonicalPrice_putWaiting hk).evolution_le ha hat x)
  have h1 := canonicalPrice_sub_evolution_le hk (normalizedRate q σ) ha hat x
  have hmax : max (-normalizedRate q σ) 0 * (σ ^ 2 / 2) = max (-q) 0 := by
    rw [max_mul_of_nonneg _ _ (by positivity : 0 ≤ σ ^ 2 / 2), zero_mul]
    congr 1
    unfold normalizedRate
    field_simp
  have hkr : normalizedRate r σ * (σ ^ 2 / 2) = r := by unfold normalizedRate; field_simp
  have h2 : waitingCost r q σ T i j x ≤ (r + max (-q) 0) * ((j : ℝ) - i) := by
    refine h1.trans (le_of_eq ?_)
    calc _ = (normalizedRate r σ * (σ ^ 2 / 2) +
          max (-normalizedRate q σ) 0 * (σ ^ 2 / 2)) * ((j : ℝ) - i) := by ring
      _ = _ := by rw [hmax, hkr]
  have he : Real.exp (-r * i) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [i.coe_nonneg])
  refine ⟨mul_nonneg (mul_nonneg (Real.exp_pos _).le hK) h0, ?_⟩
  calc _ ≤ 1 * K * waitingCost r q σ T i j x := by gcongr
    _ ≤ 1 * K * ((r + max (-q) 0) * ((j : ℝ) - i)) := by gcongr
    _ = _ := by ring

/-- Off the exercise boundary the discounted waiting cost has the discounted carry as its rate. -/
private theorem tendsto_waitingCost (hK : 0 < K) (hr : 0 ≤ r) (hσ : 0 < σ) {t T : ℝ≥0} (ht : t < T)
    {x : ℝ} (hx : K * Real.exp x ≠ brownianUsualExerciseBoundary K r q σ (T - t)) :
    Tendsto (fun δ : ℝ≥0 ↦ (δ : ℝ)⁻¹ * (Real.exp (-r * t) * K * waitingCost r q σ T t (t + δ) x))
      (𝓝[>] 0) (𝓝 (Real.exp (-r * t) * exerciseCarry K r q σ (T - t) (K * Real.exp x))) := by
  set k := normalizedRate r σ
  set h := normalizedRate q σ
  have hk : 0 ≤ k := by simp only [k, normalizedRate]; positivity
  set c : ℝ≥0 := ⟨σ ^ 2 / 2, by positivity⟩
  have hc : (c : ℝ) = σ ^ 2 / 2 := rfl
  have hc0 : 0 < c := by rw [← NNReal.coe_pos, hc]; positivity
  have hτ : 0 < T - t := tsub_pos_of_lt ht
  have hB : brownianUsualExerciseBoundary K r q σ (T - t) =
      K * canonicalStockBoundary k h ((c * (T - t) : ℝ≥0) : ℝ) := by
    conv_lhs => rw [← Real.toNNReal_coe (r := T - t)]
    rw [brownianUsualExerciseBoundary_eq_scaled_canonical hK hr hσ (NNReal.coe_pos.mpr hτ),
      NNReal.coe_mul, hc]
  have hne : Real.exp x ≠ canonicalStockBoundary k h ((c * (T - t) : ℝ≥0) : ℝ) :=
    fun he ↦ hx (by rw [hB, he])
  have hlim := canonicalPrice_tendsto_waitingRate_of_ne hk h (mul_pos hc0 hτ) hne
  have hmap : Tendsto (fun δ : ℝ≥0 ↦ c * δ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun δ : ℝ≥0 ↦ c * δ) (𝓝 0) (𝓝 (c * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact mul_pos hc0 hδ
  have hlim' := (hlim.comp hmap).const_mul (Real.exp (-r * t) * K * c)
  have hval : Real.exp (-r * t) * K * c * (if Real.exp x ≤
      canonicalStockBoundary k h ((c * (T - t) : ℝ≥0) : ℝ) then k - h * Real.exp x else 0) =
      Real.exp (-r * t) * exerciseCarry K r q σ (T - t) (K * Real.exp x) := by
    unfold exerciseCarry
    simp only [hB, mul_le_mul_iff_right₀ hK]
    split_ifs
    · simp only [k, h, normalizedRate, hc]; field_simp
    · simp
  rw [hval] at hlim'
  refine hlim'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ' : (0 : ℝ) < δ := hδ
  have hT1 : ((c * (T - t) : ℝ≥0) : ℝ) = σ ^ 2 / 2 * ((T : ℝ) - t) := by
    rw [NNReal.coe_mul, NNReal.coe_sub ht.le, hc]
  have hT2 : ((c * (T - t) : ℝ≥0) : ℝ) - ((c * δ : ℝ≥0) : ℝ) =
      σ ^ 2 / 2 * ((T : ℝ) - (t + δ : ℝ≥0)) := by
    rw [hT1, NNReal.coe_mul, hc, NNReal.coe_add]; ring
  have hN1 : (σ ^ 2 / 2 * ((T : ℝ) - t)).toNNReal = c * (T - t) := by
    rw [← hT1, Real.toNNReal_coe]
  have hN2 : (σ ^ 2 / 2 * ((T : ℝ) - (t + δ : ℝ≥0))).toNNReal = c * (T - t) - c * δ := by
    rw [← hT2, ← NNReal.sub_def]
  simp only [Function.comp_apply, hT2]
  simp only [hT1, waitingCost, hN1, hN2, NNReal.coe_mul]
  have : (c : ℝ) ≠ 0 := by exact_mod_cast hc0.ne'
  field_simp
  rfl

omit [IsProbabilityMeasure P] in
/-- The stock is at a given level at a given positive time with probability zero. -/
theorem gbmValue_ne_ae (hW : IsPreBrownianReal W P) (hσ : σ ≠ 0) (hS : S ≠ 0) (m b : ℝ) {t : ℝ≥0}
    (ht : 0 < t) : ∀ᵐ ω ∂P, gbmValue S m σ t (W t ω) ≠ b := by
  have hlaw := hW.hasLaw_eval t
  have hna := nullSingletonClass_gaussianReal (μ := 0) ht.ne'
  have hnull : (gaussianReal 0 t) {w | gbmValue S m σ t w = b} = 0 := by
    refine Set.Subsingleton.measure_zero (fun w₁ h₁ w₂ h₂ ↦ ?_) _
    have h := h₁.trans h₂.symm
    simp only [gbmValue] at h
    have h' := Real.exp_injective (mul_left_cancel₀ hS h)
    exact mul_left_cancel₀ hσ (add_left_cancel h')
  have hm : Measurable fun w ↦ gbmValue S m σ t w := by unfold gbmValue; fun_prop
  have hae : ∀ᵐ w ∂P.map (W t), gbmValue S m σ t w ≠ b := by
    rw [hlaw.map_eq, ae_iff]
    simpa using hnull
  exact ae_of_ae_map hlaw.aemeasurable hae

/-- The discounted carry along the stock, as a rate: it stops at the maturity `T`. -/
private noncomputable def carryRate (W : ℝ≥0 → Ω → ℝ) (K r q σ S : ℝ) (T t : ℝ≥0) (ω : Ω) : ℝ :=
  if t < T then Real.exp (-r * t) * exerciseCarry K r q σ (T - t) (gbmValue S (r - q) σ t (W t ω))
  else 0

omit [IsProbabilityMeasure P] in
private theorem carryRate_isStronglyProgressive (hW : IsFilteredPreBrownian W 𝓕 P)
    (hpaths : ∀ ω, Continuous fun t ↦ W t ω) (hK : 0 ≤ K) (hr : 0 ≤ r) (T : ℝ≥0) :
    IsStronglyProgressive 𝓕 (carryRate W K r q σ S T) := by
  intro i
  have h := hW.stronglyAdapted.isStronglyProgressive_of_continuous hpaths i
  have hφ : Measurable fun z : ℝ≥0 × ℝ ↦ if z.1 < T then Real.exp (-r * z.1) *
      exerciseCarry K r q σ (T - z.1) (gbmValue S (r - q) σ z.1 z.2) else 0 := by
    refine Measurable.ite (measurableSet_lt measurable_fst measurable_const) ?_ measurable_const
    refine Measurable.mul (by fun_prop) ((exerciseCarry_measurable hK hr).comp
      ((measurable_const.sub measurable_fst).prodMk ?_))
    fun_prop
  let : MeasurableSpace Ω := 𝓕 i
  exact (hφ.comp ((measurable_subtype_coe.comp measurable_fst).prodMk
    h.measurable)).stronglyMeasurable

omit mΩ in
private theorem abs_carryRate_le (hK : 0 ≤ K) (hr : 0 ≤ r) (hS : 0 ≤ S) (T t : ℝ≥0) (ω : Ω) :
    |carryRate W K r q σ S T t ω| ≤ (r + |q|) * K := by
  unfold carryRate
  split_ifs
  · have h1 : Real.exp (-r * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg])
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans
      (abs_exerciseCarry_le hK hr _ (mul_nonneg hS (Real.exp_pos _).le))
  · rw [abs_zero]; positivity

omit mΩ in
private theorem integral_carryRate (T t : ℝ≥0) (ω : Ω) :
    ∫ u in (0 : ℝ)..t, carryRate W K r q σ S T u.toNNReal ω =
      ∫ u in (0 : ℝ)..(min t T : ℝ≥0), Real.exp (-r * u) *
        exerciseCarry K r q σ (T - u.toNNReal) (gbmValue S (r - q) σ u (W u.toNNReal ω)) := by
  rw [intervalIntegral.integral_of_le t.coe_nonneg,
    intervalIntegral.integral_of_le (min t T).coe_nonneg]
  have h1 : ∫ u in Ioc (0 : ℝ) t, carryRate W K r q σ S T u.toNNReal ω =
      ∫ u in Ioc (0 : ℝ) t, (Iio (T : ℝ)).indicator (fun u ↦ Real.exp (-r * u) *
        exerciseCarry K r q σ (T - u.toNNReal) (gbmValue S (r - q) σ u (W u.toNNReal ω))) u := by
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have hu0 : (u.toNNReal : ℝ) = u := Real.coe_toNNReal _ hu.1.le
    have hiff : u.toNNReal < T ↔ u ∈ Iio (T : ℝ) := by
      rw [← NNReal.coe_lt_coe, hu0, mem_Iio]
    by_cases h : u ∈ Iio (T : ℝ)
    · simp only [carryRate, indicator_of_mem h, ite_eq_left (hiff.mpr h), hu0]
    · simp only [carryRate, indicator_of_notMem h, ite_eq_right (mt hiff.mp h)]
  rw [h1, setIntegral_indicator measurableSet_Iio]
  refine setIntegral_congr_set ?_
  rw [NNReal.coe_min]
  rcases lt_or_ge (t : ℝ) T with h | h
  · have : Ioc (0 : ℝ) t ⊆ Iio (T : ℝ) := fun u hu ↦ hu.2.trans_lt h
    rw [min_eq_left h.le, inter_eq_left.mpr this]
  · have : Ioc (0 : ℝ) t ∩ Iio (T : ℝ) = Ioo 0 (T : ℝ) := by
      ext u
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1.1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.le.trans h⟩, h2⟩
    rw [this, min_eq_right h]
    exact Ioo_ae_eq_Ioc

/-- **The Doob–Meyer decomposition of the discounted American put.** For a Brownian motion `W` of
the filtration `𝓕` with continuous paths, `K, σ, S > 0`, `r ≥ 0` and any dividend yield `q`, the
discounted American put along the stock `S_t = S e^{(r-q-σ²/2)t + σ W_t}`, frozen at the maturity
`T`, plus the accumulated carry of early exercise

`e^{-rt} V(S_t, T - t) + ∫₀ᵗ e^{-ru} (r K - q S_u) 1{S_u ≤ b(T - u)} du`

is a martingale. The option value is thus a supermartingale that loses exactly the interest on the
strike, less the dividends, while the stock is in the exercise region, and nothing outside it.

The proof takes no derivative of the value across the boundary: neither smooth fit nor continuity
of the boundary is used. -/
theorem martingale_discounted_americanPut_add_carry (hW : IsFilteredPreBrownian W 𝓕 P)
    (hpaths : ∀ ω, Continuous fun t ↦ W t ω) (hK : 0 < K) (hr : 0 ≤ r) (hσ : 0 < σ) (hS : 0 < S)
    (T : ℝ≥0) :
    Martingale (fun t ω ↦ Real.exp (-r * (min t T : ℝ≥0)) * brownianUsualAmericanPut K r q σ
          (gbmValue S (r - q) σ (min t T : ℝ≥0) (W (min t T) ω)) (T - min t T) +
        ∫ u in (0 : ℝ)..(min t T : ℝ≥0), Real.exp (-r * u) *
          exerciseCarry K r q σ (T - u.toNNReal) (gbmValue S (r - q) σ u (W u.toNNReal ω)))
      𝓕 P := by
  have hk : 0 ≤ normalizedRate r σ := by unfold normalizedRate; positivity
  set p : ℝ → ℝ → ℝ := fun x t =>
    canonicalPrice (normalizedRate r σ) (normalizedRate q σ) x t.toNNReal
  have hE : PutEnvelope p := canonicalPrice_putEnvelope hk
  set Y := classicalCandidate W K r q σ S p T
  have hYa : StronglyAdapted 𝓕 Y := fun t ↦ (classicalCandidate_adapted hE
    (fun t ↦ (hW.stronglyAdapted t).measurable) T t).stronglyMeasurable
  have hYi (t : ℝ≥0) : Integrable (Y t) P :=
    (integrable_const K).mono' ((hYa t).mono (𝓕.le t)).aestronglyMeasurable
      (ae_of_all _ (classicalCandidate_norm_le hE W hK.le hr T t))
  set a : ℝ≥0 → Ω → ℝ := fun t ω ↦ -carryRate W K r q σ S T t ω
  have ha : IsStronglyProgressive 𝓕 a := fun i ↦
    (carryRate_isStronglyProgressive hW hpaths hK.le hr T i).neg
  set C : ℝ≥0 := ⟨(r + max (-q) 0) * K, by positivity⟩
  have hfreeze (s : ℝ≥0) : Y s = Y (min s T) := by
    funext ω
    simp only [Y, classicalCandidate, min_assoc, min_self]
  -- the conditional increments, at every pair of times
  have hinc (t δ : ℝ≥0) (ht : t < T) : P[Y (t + δ) - Y t | 𝓕 t] =ᵐ[P] fun ω ↦
      -(Real.exp (-r * t) * K *
        waitingCost r q σ T t (min (t + δ) T) (classicalLogSpot W K r q σ S t ω)) := by
    rw [hfreeze (t + δ)]
    exact condExp_candidate_sub hW hr hσ (le_min le_self_add ht.le) (min_le_right _ _) hYi (hYa t)
  have hzero (t δ : ℝ≥0) (ht : T ≤ t) : P[Y (t + δ) - Y t | 𝓕 t] = 0 := by
    rw [hfreeze (t + δ), hfreeze t, min_eq_right ht, min_eq_right (ht.trans le_self_add), sub_self,
      condExp_zero]
  have hbd (t δ : ℝ≥0) (ht : t < T) (x : ℝ) :
      ‖-(Real.exp (-r * t) * K * waitingCost r q σ T t (min (t + δ) T) x)‖ ≤ C * δ := by
    obtain ⟨h1, h2⟩ := waitingCost_bounds (q := q) hK.le hr hσ (le_min le_self_add ht.le)
      (min_le_right (t + δ) T) x
    rw [norm_neg, Real.norm_of_nonneg h1]
    refine h2.trans ?_
    have h3 : ((min (t + δ) T : ℝ≥0) : ℝ) ≤ t + δ := by exact_mod_cast min_le_left (t + δ) T
    exact mul_le_mul_of_nonneg_left (by linarith) C.coe_nonneg
  have hM := martingale_sub_integral_of_condExp_rate (C := C) hYa hYi ha (fun t δ ↦ ?_)
    fun t ht ↦ ?_
  · convert hM using 1
    funext t ω
    rw [show Y t ω = _ from candidate_eq hK hr hσ hS T t ω]
    simp only [a, intervalIntegral.integral_neg, sub_neg_eq_add]
    rw [integral_carryRate]
  · rcases lt_or_ge t T with htT | htT
    · rw [eLpNorm_congr_ae (hinc t δ htT)]
      refine (eLpNorm_le_of_ae_bound (integrable_condExp.aestronglyMeasurable.congr (hinc t δ htT))
        (ae_of_all _ fun ω ↦ hbd t δ htT _)).trans ?_
      rw [measure_univ, ENNReal.one_rpow, one_mul, ← NNReal.coe_mul, ENNReal.ofReal_coe_nnreal,
        ENNReal.coe_mul]
    · simp [hzero t δ htT]
  · rcases lt_or_ge t T with htT | htT
    · set G : ℝ≥0 → Ω → ℝ := fun δ ω ↦ (δ : ℝ)⁻¹ * -(Real.exp (-r * t) * K *
        waitingCost r q σ T t (min (t + δ) T) (classicalLogSpot W K r q σ S t ω)) - a t ω
      have hGe (δ : ℝ≥0) : (δ : ℝ)⁻¹ • P[Y (t + δ) - Y t | 𝓕 t] - a t =ᵐ[P] G δ := by
        filter_upwards [hinc t δ htT] with ω hω
        simp only [G, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hω]
      have hGm (δ : ℝ≥0) : AEStronglyMeasurable (G δ) P :=
        ((integrable_condExp.aestronglyMeasurable.const_smul _).sub
          ((ha.stronglyAdapted t).mono (𝓕.le t)).aestronglyMeasurable).congr (hGe δ)
      have hGb (δ : ℝ≥0) (hδ : 0 < δ) (ω : Ω) : ‖G δ ω‖ ≤ C + (r + |q|) * K := by
        have hδ' : (0 : ℝ) < δ := hδ
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, norm_inv, Real.norm_of_nonneg hδ'.le, inv_mul_le_iff₀ hδ',
            mul_comm (δ : ℝ)]
          exact hbd t δ htT _
        · rw [norm_neg]
          exact abs_carryRate_le hK.le hr hS.le T t ω
      have hlim : Tendsto (fun δ : ℝ≥0 ↦ ∫⁻ ω, ‖G δ ω‖ₑ ∂P) (𝓝[>] 0) (𝓝 (∫⁻ _, 0 ∂P)) := by
        refine tendsto_lintegral_filter_of_dominated_convergence'
          (fun _ ↦ ENNReal.ofReal (C + (r + |q|) * K)) (Eventually.of_forall fun δ ↦ (hGm δ).eNorm)
          ?_ (by simp) ?_
        · filter_upwards [self_mem_nhdsWithin] with δ hδ
          refine ae_of_all _ fun ω ↦ ?_
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hGb δ hδ ω)
        · filter_upwards [gbmValue_ne_ae hW.toIsPreBrownianReal hσ.ne' hS.ne' (r - q)
            (brownianUsualExerciseBoundary K r q σ (T - t)) ht] with ω hω
          rw [gbmValue_eq_exp_logSpot hK hS] at hω
          have h1 := (tendsto_waitingCost hK hr hσ htT hω).neg.sub_const (a t ω)
          have h2 : -(Real.exp (-r * t) * exerciseCarry K r q σ (T - t)
              (K * Real.exp (classicalLogSpot W K r q σ S t ω))) - a t ω = 0 := by
            simp only [a, carryRate, ite_eq_left htT, gbmValue_eq_exp_logSpot hK hS]
            ring
          rw [h2] at h1
          have h3 : Tendsto (fun δ ↦ G δ ω) (𝓝[>] 0) (𝓝 0) := by
            refine h1.congr' ?_
            filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (tsub_pos_of_lt htT))] with δ hδ
            have h4 : t + δ ≤ T := by
              rw [add_comm]; exact (lt_tsub_iff_right.mp hδ).le
            simp only [G, min_eq_left h4]
            ring
          simpa using h3.eNorm
      rw [lintegral_zero] at hlim
      refine hlim.congr fun δ ↦ ?_
      rw [eLpNorm_congr_ae (hGe δ), eLpNorm_one_eq_lintegral_eNorm (hGm δ)]
    · have ha0 : a t = 0 := by
        funext ω; simp [a, carryRate, not_lt.mpr htT]
      simp [hzero t _ htT, ha0]

/-! ### The early exercise premium -/

/-- **Exercise at maturity is worth the European put**, at every maturity `T ≥ 0`; the closed form
`maturityReward_eq_bsDivPutFormula` needs `T > 0`. -/
theorem maturityReward_eq_bsDivPutPrice (hW : IsPreBrownianReal W P) (hK : 0 < K) (hσ : 0 < σ)
    (hS : 0 < S) (T : ℝ≥0) :
    ∫ ω, putReward W K r q σ S (fun _ ↦ T) ω ∂P = bsDivPutPrice K r q σ S T := by
  rcases eq_zero_or_pos T with rfl | hT
  · rw [integral_congr_ae (putReward_zero_ae hW.eval_zero_ae_eq_zero K r q σ S)]
    simp [bsDivPutPrice, bsPutPrice_zero_tau]
  · rw [maturityReward_eq_bsDivPutFormula hW hK hσ hS hT,
      bsDivPutPrice_eq_formula hS hK hσ (NNReal.coe_pos.mpr hT)]

/-- The discounted carry is integrable in time and sample together. -/
private theorem integrable_carry_prod (hW : IsFilteredPreBrownian W 𝓕 P)
    (hpaths : ∀ ω, Continuous fun t ↦ W t ω) (hK : 0 ≤ K) (hr : 0 ≤ r) (hS : 0 ≤ S) (T : ℝ≥0) :
    Integrable (fun p : ℝ × Ω ↦ Real.exp (-r * p.1) * exerciseCarry K r q σ (T - p.1.toNNReal)
      (gbmValue S (r - q) σ p.1 (W p.1.toNNReal p.2)))
      ((volume.restrict (Ioc (0 : ℝ) T)).prod P) := by
  have hWm : Measurable W.uncurry := measurable_uncurry_of_continuous_of_measurable hpaths
    fun t ↦ ((hW.stronglyAdapted t).mono (𝓕.le t)).measurable
  have hw : Measurable fun p : ℝ × Ω ↦ W p.1.toNNReal p.2 :=
    hWm.comp ((measurable_fst.real_toNNReal).prodMk measurable_snd)
  have hg : Measurable fun p : ℝ × Ω ↦ gbmValue S (r - q) σ p.1 (W p.1.toNNReal p.2) := by
    unfold gbmValue
    fun_prop
  have hm : Measurable fun p : ℝ × Ω ↦ Real.exp (-r * p.1) * exerciseCarry K r q σ
      (T - p.1.toNNReal) (gbmValue S (r - q) σ p.1 (W p.1.toNNReal p.2)) :=
    Measurable.mul (by fun_prop) ((exerciseCarry_measurable hK hr).comp
      ((measurable_const.sub measurable_fst.real_toNNReal).prodMk hg))
  refine .of_bound hm.aestronglyMeasurable ((r + |q|) * K) ?_
  have hmem : ∀ᵐ p : ℝ × Ω ∂(volume.restrict (Ioc (0 : ℝ) T)).prod P, p.1 ∈ Ioc (0 : ℝ) T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hmem] with p hp
  have h1 : Real.exp (-r * p.1) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hp.1])
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans
    (abs_exerciseCarry_le hK hr _ (mul_nonneg hS (Real.exp_pos _).le))

/-- The expected discounted carry is integrable in time. -/
theorem intervalIntegrable_expected_carry (hW : IsFilteredPreBrownian W 𝓕 P)
    (hpaths : ∀ ω, Continuous fun t ↦ W t ω) (hK : 0 ≤ K) (hr : 0 ≤ r) (hS : 0 ≤ S) (T : ℝ≥0) :
    IntervalIntegrable (fun u : ℝ ↦ Real.exp (-r * u) * ∫ ω, exerciseCarry K r q σ
      (T - u.toNNReal) (gbmValue S (r - q) σ u (W u.toNNReal ω)) ∂P) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg]
  have h := (integrable_carry_prod (q := q) (σ := σ) hW hpaths hK hr hS T).integral_prod_left
  simp only [integral_const_mul] at h
  exact h

/-- **The early exercise premium, for every dividend yield.** On any probability space carrying a
Brownian motion `W` of a filtration `𝓕` with continuous paths, for `K, σ, S > 0`, `r ≥ 0`, any `q`
and every maturity `T ≥ 0`, the American put is worth the European put plus

`∫₀ᵀ e^{-ru} E[(r K - q S_u) 1{S_u ≤ b(T - u)}] du`,

where `b` is the exercise boundary as a function of the time to maturity. The variable `u` is
calendar time, so the boundary is read at the remaining time `T - u`. -/
theorem americanPutValue_eq_bsDivPutPrice_add_carry (hW : IsFilteredPreBrownian W 𝓕 P)
    (hpaths : ∀ ω, Continuous fun t ↦ W t ω) (hK : 0 < K) (hr : 0 ≤ r) (hσ : 0 < σ) (hS : 0 < S)
    (T : ℝ≥0) :
    americanPutValue P 𝓕 W K r q σ S T = bsDivPutPrice K r q σ S T +
      ∫ u in (0 : ℝ)..T, Real.exp (-r * u) * ∫ ω, exerciseCarry K r q σ (T - u.toNNReal)
        (gbmValue S (r - q) σ u (W u.toNNReal ω)) ∂P := by
  have hzero := hW.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have hWm : Measurable W.uncurry := measurable_uncurry_of_continuous_of_measurable hpaths
    fun t ↦ ((hW.stronglyAdapted t).mono (𝓕.le t)).measurable
  have hprod := integrable_carry_prod (q := q) (σ := σ) hW hpaths hK.le hr hS.le T
  have hM := (martingale_discounted_americanPut_add_carry (q := q) hW hpaths hK hr hσ hS
    T).setIntegral_eq (zero_le (a := T)) MeasurableSet.univ
  simp only [setIntegral_univ, zero_min, min_self, NNReal.coe_zero, mul_zero, Real.exp_zero,
    one_mul, intervalIntegral.integral_same, add_zero, tsub_zero, tsub_self] at hM
  -- at time zero: the American value
  have h0 : ∫ ω, brownianUsualAmericanPut K r q σ (gbmValue S (r - q) σ 0 (W 0 ω)) T ∂P =
      americanPutValue P 𝓕 W K r q σ S T := by
    have : (fun ω ↦ brownianUsualAmericanPut K r q σ (gbmValue S (r - q) σ 0 (W 0 ω)) T) =ᵐ[P]
        fun _ ↦ americanPutValue P 𝓕 W K r q σ S T := by
      filter_upwards [hzero] with ω hω
      rw [americanPutValue_eq_brownianAmericanPut hW hpaths hS T,
        ← brownianUsualAmericanPut_eq_raw_of_pos hS T]
      simp [gbmValue, hω]
    rw [integral_congr_ae this]
    simp
  -- at maturity: the European value
  have hT (x : ℝ) (hx : 0 ≤ x) : brownianUsualAmericanPut K r q σ x 0 = max (K - x) 0 := by
    let μ := completedMeasure gaussianLimit
    have hz : ∀ᵐ ω ∂μ, brownian 0 ω = 0 := isBrownianReal_brownian.eval_zero_ae_eq_zero
    let : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
    exact value_at_expiry (P := μ) (𝓕 := brownianUsualFiltration) brownian_completed_measurable
      hz hK.le hr hx
  have hTr (ω : Ω) : Real.exp (-r * T) *
      brownianUsualAmericanPut K r q σ (gbmValue S (r - q) σ T (W T ω)) 0 =
        putReward W K r q σ S (fun _ ↦ T) ω := by
    have hpos : 0 ≤ gbmValue S (r - q) σ T (W T ω) := (mul_pos hS (Real.exp_pos _)).le
    rw [hT _ hpos, putReward]
  have hI : Integrable (fun ω ↦ ∫ u in (0 : ℝ)..T, Real.exp (-r * u) * exerciseCarry K r q σ
      (T - u.toNNReal) (gbmValue S (r - q) σ u (W u.toNNReal ω))) P := by
    simp only [intervalIntegral.integral_of_le T.coe_nonneg]
    exact hprod.integral_prod_right
  simp only [hTr] at hM
  rw [h0, integral_add (putReward_integrable hWm P hK.le hr hS.le measurable_const) hI,
    maturityReward_eq_bsDivPutPrice hW.toIsPreBrownianReal hK hσ hS T] at hM
  rw [hM]
  congr 1
  simp only [intervalIntegral.integral_of_le T.coe_nonneg, ← integral_const_mul]
  exact (integral_integral_swap (f := fun (u : ℝ) ω ↦ Real.exp (-r * u) * exerciseCarry K r q σ
    (T - u.toNNReal) (gbmValue S (r - q) σ u (W u.toNNReal ω))) hprod).symm

omit [IsProbabilityMeasure P] in
/-- Without dividends the expected carry is the interest on the strike times the probability of the
exercise region. -/
private theorem integral_exerciseCarry_zero (hW : IsPreBrownianReal W P)
    (τ u : ℝ≥0) :
    ∫ ω, exerciseCarry K r 0 σ τ (gbmValue S r σ u (W u ω)) ∂P =
      r * K * P.real {ω | gbmValue S r σ u (W u ω) ≤ brownianUsualExerciseBoundary K r 0 σ τ} := by
  have hm : NullMeasurableSet
      {ω | gbmValue S r σ u (W u ω) ≤ brownianUsualExerciseBoundary K r 0 σ τ} P := by
    have hg : Measurable fun w ↦ gbmValue S r σ u w := by unfold gbmValue; fun_prop
    exact (hW.hasLaw_eval u).aemeasurable.nullMeasurableSet_preimage
      (measurableSet_le hg measurable_const)
  have he : (fun ω ↦ exerciseCarry K r 0 σ τ (gbmValue S r σ u (W u ω))) =
      indicator {ω | gbmValue S r σ u (W u ω) ≤ brownianUsualExerciseBoundary K r 0 σ τ}
        fun _ ↦ r * K := by
    funext ω
    simp only [exerciseCarry, indicator, mem_ofPred_eq, zero_mul, sub_zero]
  rw [he, integral_indicator₀ hm, setIntegral_const, smul_eq_mul, mul_comm]

/-- **The early exercise premium of the American put (Carr–Jarrow–Myneni, Kim).** On any
probability space carrying a Brownian motion `W` of a filtration `𝓕` with continuous paths, for
`K, σ, S > 0`, `r ≥ 0` and every maturity `T ≥ 0`, the American put without dividends is worth the
European put plus the discounted interest on the strike over the time spent in the exercise region,

`P = P_E + ∫₀ᵀ e^{-ru} r K Q(S_u ≤ b(T - u)) du`,   `S_u = S e^{(r-σ²/2)u + σ W_u}`.

Here `u` is calendar time and `b` is the exercise boundary as a function of the time to maturity, so
the boundary at calendar time `u` is `b(T - u)`. Since `Q(S_u = b(T - u)) = 0` for `u > 0`
(`gbmValue_ne_ae`), the inequality may as well be strict. -/
theorem americanPutValue_eq_bsPutPrice_add_premium (hW : IsFilteredPreBrownian W 𝓕 P)
    (hpaths : ∀ ω, Continuous fun t ↦ W t ω) (hK : 0 < K) (hr : 0 ≤ r) (hσ : 0 < σ) (hS : 0 < S)
    (T : ℝ≥0) :
    americanPutValue P 𝓕 W K r 0 σ S T = bsPutPrice K r σ S T +
      ∫ u in (0 : ℝ)..T, Real.exp (-r * u) * (r * K) * P.real {ω | gbmValue S r σ u
        (W u.toNNReal ω) ≤ brownianUsualExerciseBoundary K r 0 σ (T - u.toNNReal)} := by
  rw [americanPutValue_eq_bsDivPutPrice_add_carry hW hpaths hK hr hσ hS T]
  congr 1
  · simp [bsDivPutPrice]
  · refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le T.coe_nonneg] at hu
    have h := integral_exerciseCarry_zero (K := K) (r := r) (σ := σ) (S := S)
      hW.toIsPreBrownianReal (T - u.toNNReal) u.toNNReal
    rw [Real.coe_toNNReal _ hu.1] at h
    simp only [sub_zero, h, mul_assoc]

/-- **The boundary in the formulas is that of the given model.** Over any filtered Brownian motion
with continuous paths the exercise threshold is `brownianUsualExerciseBoundary`. -/
theorem exerciseThreshold_eq_brownianUsualExerciseBoundary (hW : IsFilteredPreBrownian W 𝓕 P)
    (hpaths : ∀ ω, Continuous fun t ↦ W t ω) (hK : 0 ≤ K) (hr : 0 ≤ r) (T : ℝ≥0) :
    exerciseThreshold P 𝓕 W K r q σ T = brownianUsualExerciseBoundary K r q σ T := by
  have hWm : Measurable W.uncurry := measurable_uncurry_of_continuous_of_measurable hpaths
    fun t ↦ ((hW.stronglyAdapted t).mono (𝓕.le t)).measurable
  let μ := completedMeasure gaussianLimit
  have hz : ∀ᵐ ω ∂μ, brownian 0 ω = 0 := isBrownianReal_brownian.eval_zero_ae_eq_zero
  have hval {S : ℝ} (hS : 0 ≤ S) :
      americanPutValue P 𝓕 W K r q σ S T = brownianUsualAmericanPut K r q σ S T := by
    rcases hS.eq_or_lt with rfl | hS
    · rw [value_at_zero_spot hWm hW.toIsPreBrownianReal.eval_zero_ae_eq_zero hK hr]
      let : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
      exact (value_at_zero_spot (P := μ) brownian_completed_measurable hz hK hr).symm
    · rw [americanPutValue_eq_brownianAmericanPut hW hpaths hS,
        brownianUsualAmericanPut_eq_raw_of_pos hS]
  have hset : exerciseSet P 𝓕 W K r q σ T = {S | 0 ≤ S ∧ S ≤ K ∧
      brownianUsualAmericanPut K r q σ S T = K - S} := by
    ext S
    exact and_congr_right fun hS ↦ by rw [hval hS]
  rw [exerciseThreshold, hset]
  rfl

/-! ### When early exercise is worth something -/

/-- **The exercise boundary is at most `r K / q`**: for a positive dividend yield, a stock that has
been given up pays less in dividends than the strike earns in interest. For `q ≤ 0` the bound says
nothing. -/
theorem mul_brownianUsualExerciseBoundary_le (hK : 0 < K) (hr : 0 ≤ r) (hσ : 0 < σ) {τ : ℝ≥0}
    (hτ : 0 < τ) : q * brownianUsualExerciseBoundary K r q σ τ ≤ r * K := by
  have hb := (brownianUsualExerciseBoundary_bounds (q := q) (σ := σ) hK.le hr τ).1
  rcases le_or_gt q 0 with hq | hq
  · exact (mul_nonpos_of_nonpos_of_nonneg hq hb).trans (mul_nonneg hr hK.le)
  by_contra! hlt
  obtain ⟨S, hS1, hS2⟩ := exists_between ((div_lt_iff₀' hq).mpr hlt)
  have hS : 0 < S := (div_nonneg (mul_nonneg hr hK.le) hq.le).trans_lt hS1
  -- just below the boundary the cost of waiting is nonnegative, and its rate is `r K - q S`
  have hx : K * Real.exp (Real.log (S / K)) = S := by
    rw [Real.exp_log (div_pos hS hK), mul_div_cancel₀ _ hK.ne']
  have hlim := tendsto_waitingCost (q := q) hK hr hσ hτ (x := Real.log (S / K))
    (by rw [hx, tsub_zero]; exact hS2.ne)
  have h0 := ge_of_tendsto hlim (by
    filter_upwards [Ioo_mem_nhdsGT hτ] with δ hδ
    exact mul_nonneg (by positivity) (waitingCost_bounds (q := q) hK.le hr hσ (i := 0) zero_le
      (by rw [zero_add]; exact hδ.2.le) _).1)
  rw [hx, tsub_zero, exerciseCarry, ite_eq_left hS2.le] at h0
  have h1 : 0 ≤ r * K - q * S := by simpa using h0
  exact absurd ((div_lt_iff₀' hq).mp hS1) (by linarith)

/-- The carry of early exercise is nonnegative: the put is exercised only where the interest on the
strike is at least the dividends on the stock. -/
theorem exerciseCarry_nonneg (hK : 0 < K) (hr : 0 ≤ r) (hσ : 0 < σ) {τ : ℝ≥0} (hτ : 0 < τ)
    (hS : 0 ≤ S) : 0 ≤ exerciseCarry K r q σ τ S := by
  unfold exerciseCarry
  split_ifs with h
  · rcases le_or_gt q 0 with hq | hq
    · nlinarith [mul_nonneg hr hK.le]
    · linarith [mul_le_mul_of_nonneg_left h hq.le,
        mul_brownianUsualExerciseBoundary_le (q := q) hK hr hσ hτ]
  · exact le_rfl

omit [IsProbabilityMeasure P] in
/-- The mean of the stock. -/
private theorem integral_gbmValue (hW : IsPreBrownianReal W P) (m : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    Integrable (fun ω ↦ gbmValue S m σ u (W u.toNNReal ω)) P ∧
      ∫ ω, gbmValue S m σ u (W u.toNNReal ω) ∂P = Real.exp (m * u) * S := by
  have h (ω : Ω) : gbmValue S m σ u (W u.toNNReal ω) =
      S * Real.exp ((m - σ ^ 2 / 2) * u) * Real.exp (σ * W u.toNNReal ω) := by
    rw [gbmValue, Real.exp_add, mul_assoc]
  simp only [h]
  refine ⟨(integrable_exp_mul_eval hW u.toNNReal σ).const_mul _, ?_⟩
  rw [integral_const_mul, integral_exp_mul_eval hW, Real.coe_toNNReal _ hu, mul_assoc,
    ← Real.exp_add, mul_comm S]
  congr 2
  ring

/-- Were the boundary zero at the time to maturity `τ`, then at the horizon `τ + 1` nothing would be
earned from exercise before time `1`. For `q ≤ 0` the premium formula then bounds the exercise value
of a put with a small spot. -/
private theorem carry_le_of_boundary_eq_zero (hK : 0 < K) (hr : 0 ≤ r) (hσ : 0 < σ) (hq : q ≤ 0)
    {τ : ℝ≥0} (hb : brownianUsualExerciseBoundary K r q σ τ = 0) {S : ℝ} (hS : 0 < S) :
    K * (1 - Real.exp (-r)) + S * (Real.exp (-q) - 1) ≤
      S * (Real.exp (-(q * (τ + 1))) * Phi (bsd1 S K (r - q) σ (τ + 1))) := by
  have hT : (0 : ℝ) < ((τ + 1 : ℝ≥0) : ℝ) := by positivity
  have h1T : (1 : ℝ) ≤ ((τ + 1 : ℝ≥0) : ℝ) := by push_cast; linarith [τ.coe_nonneg]
  have hprem := americanPutValue_eq_bsDivPutPrice_add_carry (q := q) brownian_filtered
    continuous_brownian hK hr hσ hS (τ + 1)
  have hpay := (le_max_left (K - S) 0).trans (payoff_le_value (P := gaussianLimit)
    (𝓕 := brownianFiltration) (T := τ + 1) (q := q) (σ := σ) measurable_brownian_uncurry
    isBrownianReal_brownian.eval_zero_ae_eq_zero hK.le hr hS.le)
  have hint := intervalIntegrable_expected_carry (q := q) (σ := σ) brownian_filtered
    continuous_brownian hK.le hr hS.le (τ + 1)
  have h1m : (1 : ℝ) ∈ uIcc (0 : ℝ) ((τ + 1 : ℝ≥0) : ℝ) := by
    rw [uIcc_of_le hT.le]; exact ⟨zero_le_one, h1T⟩
  have hI1 := hint.mono_set (uIcc_subset_uIcc_left h1m)
  have hI2 := hint.mono_set (uIcc_subset_uIcc_right h1m)
  rw [← intervalIntegral.integral_add_adjacent_intervals hI1 hI2] at hprem
  -- before time `1` the boundary is zero
  have h0 : ∫ u in (0 : ℝ)..1, Real.exp (-r * u) * ∫ ω, exerciseCarry K r q σ
      (τ + 1 - u.toNNReal) (gbmValue S (r - q) σ u (brownian u.toNNReal ω)) ∂gaussianLimit = 0 := by
    refine (intervalIntegral.integral_congr fun u hu ↦ ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le zero_le_one] at hu
    have hle : τ ≤ τ + 1 - u.toNNReal :=
      le_tsub_of_add_le_right (by gcongr; exact Real.toNNReal_le_one.mpr hu.2)
    have hz : brownianUsualExerciseBoundary K r q σ (τ + 1 - u.toNNReal) ≤ 0 :=
      (brownianUsualExerciseBoundary_antitone hK.le hr hle).trans_eq hb
    have hc (w : ℝ) : exerciseCarry K r q σ (τ + 1 - u.toNNReal) (gbmValue S (r - q) σ u w) = 0 :=
      ite_eq_right (not_le.mpr (hz.trans_lt (mul_pos hS (Real.exp_pos _))))
    simp only [hc, integral_zero, mul_zero]
  -- afterwards the carry is at most `r K - q S_u`
  have h1 : ∫ u in (1 : ℝ)..((τ + 1 : ℝ≥0) : ℝ), Real.exp (-r * u) * ∫ ω, exerciseCarry K r q σ
      (τ + 1 - u.toNNReal) (gbmValue S (r - q) σ u (brownian u.toNNReal ω)) ∂gaussianLimit ≤
      ∫ u in (1 : ℝ)..((τ + 1 : ℝ≥0) : ℝ),
        (r * K * Real.exp (-r * u) - q * S * Real.exp (-q * u)) := by
    refine intervalIntegral.integral_mono_on h1T hI2
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun u hu ↦ ?_
    have hu0 : 0 ≤ u := zero_le_one.trans hu.1
    obtain ⟨hgi, hgm⟩ := integral_gbmValue (S := S) (σ := σ)
      isBrownianReal_brownian.toIsPreBrownianReal (r - q) hu0
    have hle : ∫ ω, exerciseCarry K r q σ (τ + 1 - u.toNNReal)
        (gbmValue S (r - q) σ u (brownian u.toNNReal ω)) ∂gaussianLimit ≤
        ∫ ω, (r * K - q * gbmValue S (r - q) σ u (brownian u.toNNReal ω)) ∂gaussianLimit := by
      refine integral_mono_of_nonneg (ae_of_all _ fun ω ↦ ?_)
        ((integrable_const _).sub (hgi.const_mul q)) (ae_of_all _ fun ω ↦ ?_)
      all_goals
        have hpos : 0 < gbmValue S (r - q) σ u (brownian u.toNNReal ω) :=
          mul_pos hS (Real.exp_pos _)
        have : 0 ≤ r * K - q * gbmValue S (r - q) σ u (brownian u.toNNReal ω) := by
          nlinarith [mul_nonneg hr hK.le]
        simp only [exerciseCarry]
        split_ifs <;> simp [this]
    rw [integral_sub (integrable_const _) (hgi.const_mul q), integral_const_mul q, hgm] at hle
    refine (mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le).trans_eq ?_
    have he : Real.exp (-q * u) = Real.exp (-r * u) * Real.exp ((r - q) * u) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [integral_const, probReal_univ, one_smul]
    rw [he]
    ring
  have h2 : ∫ u in (1 : ℝ)..((τ + 1 : ℝ≥0) : ℝ),
      (r * K * Real.exp (-r * u) - q * S * Real.exp (-q * u)) =
      (-K * Real.exp (-r * ((τ + 1 : ℝ≥0) : ℝ)) + S * Real.exp (-q * ((τ + 1 : ℝ≥0) : ℝ))) -
        (-K * Real.exp (-r * 1) + S * Real.exp (-q * 1)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u ↦
      -K * Real.exp (-r * u) + S * Real.exp (-q * u)) (fun u _ ↦ ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have hd (a : ℝ) : HasDerivAt (fun u ↦ Real.exp (a * u)) (Real.exp (a * u) * a) u := by
      simpa using ((hasDerivAt_id u).const_mul a).exp
    convert! ((hd (-r)).const_mul (-K)).add ((hd (-q)).const_mul S) using 1
    ring
  -- the European put is at most the forward plus `S e^{-qT} Φ(d₁)`
  have hE : bsDivPutPrice K r q σ S ((τ + 1 : ℝ≥0) : ℝ) ≤
      K * Real.exp (-r * ((τ + 1 : ℝ≥0) : ℝ)) - S * Real.exp (-q * ((τ + 1 : ℝ≥0) : ℝ)) +
        S * (Real.exp (-(q * ((τ + 1 : ℝ≥0) : ℝ))) *
          Phi (bsd1 S K (r - q) σ ((τ + 1 : ℝ≥0) : ℝ))) := by
    have hc : bsCallFormula K (r - q) σ S ((τ + 1 : ℝ≥0) : ℝ) ≤
        S * Phi (bsd1 S K (r - q) σ ((τ + 1 : ℝ≥0) : ℝ)) :=
      sub_le_self _ (by have := Phi_nonneg (bsd2 S K (r - q) σ ((τ + 1 : ℝ≥0) : ℝ)); positivity)
    rw [bsDivPutPrice_eq_formula hS hK hσ hT, bsDivPutFormula, bsPutFormula_eq_bsCallFormula]
    have he : Real.exp (-r * ((τ + 1 : ℝ≥0) : ℝ)) = Real.exp (-(q * ((τ + 1 : ℝ≥0) : ℝ))) *
        Real.exp (-((r - q) * ((τ + 1 : ℝ≥0) : ℝ))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [he, neg_mul q]
    nlinarith [mul_le_mul_of_nonneg_left hc (Real.exp_pos (-(q * ((τ + 1 : ℝ≥0) : ℝ)))).le]
  rw [h0, zero_add] at hprem
  rw [h2] at h1
  push_cast at *
  simp only [mul_one] at h1
  linarith

/-- **The exercise boundary is positive** when the interest rate is positive or the dividend yield
is negative, at every time to maturity. -/
theorem brownianUsualExerciseBoundary_pos (hK : 0 < K) (hr : 0 ≤ r) (hσ : 0 < σ)
    (h : 0 < r ∨ q < 0) (τ : ℝ≥0) : 0 < brownianUsualExerciseBoundary K r q σ τ := by
  rcases eq_zero_or_pos τ with rfl | hτ
  · rwa [brownianUsualExerciseBoundary_at_expiry hK.le hr]
  rcases lt_or_ge 0 q with hq | hq
  · -- a positive yield: the perpetual floor
    have hr := h.resolve_right hq.le.not_gt
    have hk : 0 < normalizedRate r σ := normalizedRate_pos hr hσ
    have hh : 0 ≤ normalizedRate q σ := by unfold normalizedRate; positivity
    rw [← Real.toNNReal_coe (r := τ),
      brownianUsualExerciseBoundary_eq_scaled_canonical hK hr.le hσ (NNReal.coe_pos.mpr hτ)]
    exact mul_pos hK ((Hyper.floor_pos hk (normalizedRate q σ)).trans_le
      (Hyper.stock_floor hk hh (by positivity)))
  -- otherwise a zero boundary contradicts the premium formula at small spots
  refine (brownianUsualExerciseBoundary_bounds hK.le hr τ).1.lt_of_ne' fun hb ↦ ?_
  have hc1 : 0 ≤ 1 - Real.exp (-r) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hc2 : 0 ≤ Real.exp (-q) - 1 := sub_nonneg.mpr (Real.one_le_exp (by linarith))
  have hc : 0 < K * (1 - Real.exp (-r)) + (Real.exp (-q) - 1) := by
    rcases h with h | h
    · have : 0 < 1 - Real.exp (-r) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
      positivity
    · have : 0 < Real.exp (-q) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
      positivity
  have hlim := ((tendsto_Phi_atBot.comp (tendsto_bsd_S_atBot (r := r - q) hK hσ
    (by positivity : (0 : ℝ) < τ + 1)).1).const_mul (Real.exp (-(q * (τ + 1)))))
  rw [mul_zero] at hlim
  refine hc.not_ge (ge_of_tendsto hlim ?_)
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with S hS
  refine le_of_mul_le_mul_left ?_ hS.1
  refine le_trans ?_ (carry_le_of_boundary_eq_zero hK hr hσ hq hb hS.1)
  nlinarith [mul_nonneg hK.le hc1, hS.2]

/-- **When the put is exercised early at all.** At a positive time to maturity the exercise boundary
is positive exactly when the interest rate is positive or the dividend yield is negative. Otherwise,
at a zero rate and without a negative yield, it is zero: waiting costs nothing. -/
theorem brownianUsualExerciseBoundary_pos_iff (hK : 0 < K) (hr : 0 ≤ r) (hσ : 0 < σ) {τ : ℝ≥0}
    (hτ : 0 < τ) : 0 < brownianUsualExerciseBoundary K r q σ τ ↔ 0 < r ∨ q < 0 := by
  refine ⟨fun hb ↦ ?_, fun h ↦ brownianUsualExerciseBoundary_pos hK hr hσ h τ⟩
  by_contra! h
  obtain rfl : r = 0 := h.1.antisymm hr
  have hτ' : (0 : ℝ) < τ := hτ
  have h1 := bsDivPutPrice_le_brownianUsualAmericanPut (q := q) hK hr hσ hb hτ
  rw [brownianUsualAmericanPut_boundary hK.le hr, bsDivPutPrice_eq_formula hb hK hσ hτ',
    bsDivPutFormula, bsPutFormula_eq_bsCallFormula] at h1
  set b := brownianUsualExerciseBoundary K 0 q σ τ
  have hC : 0 < bsCallFormula K (0 - q) σ b τ :=
    (le_max_right _ _).trans_lt (bsCallFormula_gt_intrinsic hK hτ' hb hσ)
  have he : Real.exp (-(q * τ)) * Real.exp (-((0 - q) * τ)) = 1 := by
    rw [← Real.exp_add]; simp
  have he1 : Real.exp (-(q * τ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [h.2])
  nlinarith [mul_pos (Real.exp_pos (-(q * τ))) hC]

/-! ### The premium in closed form -/

/-- The probability that the stock is at or below a level `B`, and the forward value it then has. -/
private theorem lower_digitals (hW : IsPreBrownianReal W P) (hS : 0 < S) (hσ : 0 < σ) (m : ℝ)
    {B : ℝ} (hB : 0 < B) {u : ℝ} (hu : 0 < u) (α β : ℝ) :
    ∫ ω, (if gbmValue S m σ u (W u.toNNReal ω) ≤ B then
        α - β * gbmValue S m σ u (W u.toNNReal ω) else 0) ∂P =
      α * Phi (-bsd2 S B m σ u) - β * (Real.exp (m * u) * (S * Phi (-bsd1 S B m σ u))) := by
  set X : Ω → ℝ := fun ω ↦ gbmValue S m σ u (W u.toNNReal ω)
  have hX (ω : Ω) : bsTerminal S m σ u (W u.toNNReal ω / Real.sqrt u) = X ω := by
    rw [bsTerminal_eq_gbmValue, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hu).ne']
  have he : Real.exp (m * u) * Real.exp (-m * u) = 1 := by rw [← Real.exp_add]; simp
  have hcash := bs_cash_or_nothing_formula_via_brownian P W hW (r := m) hS hB hσ hu
  have hasset := bs_asset_or_nothing_formula_via_brownian P W hW (r := m) hS hB hσ hu
  simp only [hX, integral_const_mul] at hcash hasset
  have hcash' : ∫ ω, (Ioi B).indicator (fun _ ↦ (1 : ℝ)) (X ω) ∂P = Phi (bsd2 S B m σ u) :=
    mul_left_cancel₀ (Real.exp_pos _).ne' hcash
  have hasset' : ∫ ω, (Ioi B).indicator (fun s ↦ s) (X ω) ∂P =
      Real.exp (m * u) * (S * Phi (bsd1 S B m σ u)) := by
    rw [← hasset, ← mul_assoc, he, one_mul]
  have hB' := hW.hasLaw_eval u.toNNReal
  have hXm : AEMeasurable X P := by
    have : Measurable fun w ↦ gbmValue S m σ u w := by unfold gbmValue; fun_prop
    exact this.comp_aemeasurable hB'.aemeasurable
  obtain ⟨hXi, hmean⟩ : Integrable X P ∧ ∫ ω, X ω ∂P = Real.exp (m * u) * S :=
    integral_gbmValue hW m hu.le
  have hi1 : Integrable (fun ω ↦ (Ioi B).indicator (fun _ ↦ (1 : ℝ)) (X ω)) P :=
    (integrable_const (1 : ℝ)).mono' ((measurable_const.indicator
      measurableSet_Ioi).comp_aemeasurable hXm).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
        simp only [indicator]; split_ifs <;> simp)
  have hi2 : Integrable (fun ω ↦ (Ioi B).indicator (fun s ↦ s) (X ω)) P :=
    hXi.norm.mono' ((measurable_id'.indicator measurableSet_Ioi).comp_aemeasurable
      hXm).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
        simp only [indicator]; split_ifs <;> simp)
  have hpt (ω : Ω) : (if X ω ≤ B then α - β * X ω else 0) =
      (α * (1 - (Ioi B).indicator (fun _ ↦ (1 : ℝ)) (X ω))) -
        β * (X ω - (Ioi B).indicator (fun s ↦ s) (X ω)) := by
    by_cases h : X ω ≤ B
    · simp [h, indicator, not_lt.mpr h]
    · simp [h, indicator, not_le.mp h]
  have hj1 : Integrable (fun ω ↦ α * (1 - (Ioi B).indicator (fun _ ↦ (1 : ℝ)) (X ω))) P :=
    ((integrable_const 1).sub hi1).const_mul α
  have hj2 : Integrable (fun ω ↦ β * (X ω - (Ioi B).indicator (fun s ↦ s) (X ω))) P :=
    (hXi.sub hi2).const_mul β
  change ∫ ω, (if X ω ≤ B then α - β * X ω else 0) ∂P = _
  simp only [hpt]
  rw [integral_sub hj1 hj2, integral_const_mul, integral_const_mul,
    integral_sub (integrable_const 1) hi1, integral_sub hXi hi2, hcash', hasset', hmean, Phi_neg,
    Phi_neg]
  simp only [integral_const, probReal_univ, one_smul]
  ring

/-- The discounted expected carry in terms of the normal distribution function. -/
private theorem discounted_expected_carry (hW : IsPreBrownianReal W P) (hK : 0 < K) (hr : 0 ≤ r)
    (hσ : 0 < σ) (h : 0 < r ∨ q < 0) (hS : 0 < S) (τ : ℝ≥0) {u : ℝ} (hu : 0 < u) :
    Real.exp (-r * u) * ∫ ω, exerciseCarry K r q σ τ (gbmValue S (r - q) σ u (W u.toNNReal ω)) ∂P =
      r * K * Real.exp (-r * u) *
          Phi (-bsd2 S (brownianUsualExerciseBoundary K r q σ τ) (r - q) σ u) -
        q * S * Real.exp (-q * u) *
          Phi (-bsd1 S (brownianUsualExerciseBoundary K r q σ τ) (r - q) σ u) := by
  have hdig := lower_digitals hW hS hσ (r - q) (brownianUsualExerciseBoundary_pos hK hr hσ h τ) hu
    (r * K) q
  have he : Real.exp (-q * u) = Real.exp (-r * u) * Real.exp ((r - q) * u) := by
    rw [← Real.exp_add]; congr 1; ring
  simp only [exerciseCarry]
  rw [hdig, he]
  ring

/-- **The early exercise premium in closed form, with dividends (Kim).** For `K, σ, S, T > 0`,
`r ≥ 0` and every dividend yield `q` with `r > 0` or `q < 0`, the American put is worth the
Black–Scholes–Merton put plus

`∫₀ᵀ (r K e^{-ru} Φ(-d₂(S, b(T-u), u)) - q S e^{-qu} Φ(-d₁(S, b(T-u), u))) du`,

with `d₁`, `d₂` at the drift `r - q`, and the boundary `b(T-u)` in the place of the strike. The
condition on `r` and `q` says that the boundary is positive
(`brownianUsualExerciseBoundary_pos_iff`); without it there is no premium
(`bsDivPutPrice_lt_americanPutValue_iff`). -/
theorem americanPutValue_eq_bsDivPutFormula_add_integral (hW : IsFilteredPreBrownian W 𝓕 P)
    (hpaths : ∀ ω, Continuous fun t ↦ W t ω) (hK : 0 < K) (hr : 0 ≤ r) (hσ : 0 < σ)
    (h : 0 < r ∨ q < 0) (hS : 0 < S) {T : ℝ≥0} (hT : 0 < T) :
    americanPutValue P 𝓕 W K r q σ S T = bsDivPutFormula K r q σ S T +
      ∫ u in (0 : ℝ)..T,
        (r * K * Real.exp (-r * u) *
            Phi (-bsd2 S (brownianUsualExerciseBoundary K r q σ (T - u.toNNReal)) (r - q) σ u) -
          q * S * Real.exp (-q * u) *
            Phi (-bsd1 S (brownianUsualExerciseBoundary K r q σ (T - u.toNNReal)) (r - q) σ u))
      := by
  rw [americanPutValue_eq_bsDivPutPrice_add_carry hW hpaths hK hr hσ hS T,
    bsDivPutPrice_eq_formula hS hK hσ (NNReal.coe_pos.mpr hT)]
  congr 1
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu ↦ ?_)
  rw [uIoc_of_le T.coe_nonneg] at hu
  exact discounted_expected_carry hW.toIsPreBrownianReal hK hr hσ h hS _ hu.1

/-- **The early exercise premium in closed form, without dividends.** For `K, r, σ, S, T > 0` the
American put is worth the Black–Scholes put plus
`∫₀ᵀ r K e^{-ru} Φ(-d₂(S, b(T-u), u)) du`, with the boundary in the place of the strike. -/
theorem americanPutValue_eq_bsPutFormula_add_integral (hW : IsFilteredPreBrownian W 𝓕 P)
    (hpaths : ∀ ω, Continuous fun t ↦ W t ω) (hK : 0 < K) (hr : 0 < r) (hσ : 0 < σ) (hS : 0 < S)
    {T : ℝ≥0} (hT : 0 < T) :
    americanPutValue P 𝓕 W K r 0 σ S T = bsPutFormula K r σ S T +
      ∫ u in (0 : ℝ)..T, r * K * Real.exp (-r * u) *
        Phi (-bsd2 S (brownianUsualExerciseBoundary K r 0 σ (T - u.toNNReal)) r σ u) := by
  simpa [bsDivPutFormula] using
    americanPutValue_eq_bsDivPutFormula_add_integral (q := 0) hW hpaths hK hr.le hσ (.inl hr) hS hT

/-- The expected carry is positive when the interest rate is positive or the yield negative. -/
private theorem integral_exerciseCarry_pos (hW : IsPreBrownianReal W P) (hK : 0 < K) (hr : 0 ≤ r)
    (hσ : 0 < σ) (h : 0 < r ∨ q < 0) (hS : 0 < S) {τ : ℝ≥0} (hτ : 0 < τ) {u : ℝ} (hu : 0 < u) :
    0 < ∫ ω, exerciseCarry K r q σ τ (gbmValue S (r - q) σ u (W u.toNNReal ω)) ∂P := by
  have hb := brownianUsualExerciseBoundary_pos hK hr hσ h τ
  have hpos (ω : Ω) : 0 < gbmValue S (r - q) σ u (W u.toNNReal ω) := mul_pos hS (Real.exp_pos _)
  have hm : AEStronglyMeasurable (fun ω ↦ exerciseCarry K r q σ τ
      (gbmValue S (r - q) σ u (W u.toNNReal ω))) P := by
    have hg : Measurable fun w ↦ gbmValue S (r - q) σ u w := by unfold gbmValue; fun_prop
    exact (((exerciseCarry_measurable hK.le hr).comp (measurable_const.prodMk hg)).comp_aemeasurable
      (hW.hasLaw_eval u.toNNReal).aemeasurable).aestronglyMeasurable
  have hi : Integrable (fun ω ↦ exerciseCarry K r q σ τ
      (gbmValue S (r - q) σ u (W u.toNNReal ω))) P :=
    .of_bound hm _ (ae_of_all _ fun ω ↦ abs_exerciseCarry_le hK.le hr τ (hpos ω).le)
  have h0 (ω : Ω) := exerciseCarry_nonneg (q := q) hK hr hσ hτ (hpos ω).le
  refine (integral_nonneg h0).lt_of_ne' fun hz ↦ ?_
  rw [integral_eq_zero_iff_of_nonneg h0 hi] at hz
  -- the carry vanishes only above the boundary, and the stock is below it with positive probability
  have hdig := lower_digitals hW hS hσ (r - q) hb hu 1 0
  have hzero : ∫ ω, (if gbmValue S (r - q) σ u (W u.toNNReal ω) ≤
      brownianUsualExerciseBoundary K r q σ τ then
        1 - 0 * gbmValue S (r - q) σ u (W u.toNNReal ω) else 0) ∂P = 0 := by
    refine integral_eq_zero_of_ae ?_
    have hne := gbmValue_ne_ae hW hσ.ne' hS.ne' (r - q) (brownianUsualExerciseBoundary K r q σ τ)
      (Real.toNNReal_pos.mpr hu)
    rw [Real.coe_toNNReal _ hu.le] at hne
    filter_upwards [hz, hne] with ω hω hne
    refine ite_eq_right fun hle ↦ ?_
    have hlt := hle.lt_of_ne hne
    simp only [exerciseCarry, ite_eq_left hle, Pi.zero_apply] at hω
    rcases le_or_gt q 0 with hq | hq
    · rcases h with h | h
      · nlinarith [mul_pos h hK, hpos ω]
      · nlinarith [mul_nonneg hr hK.le, hpos ω]
    · linarith [mul_lt_mul_of_pos_left hlt hq,
        mul_brownianUsualExerciseBoundary_le (q := q) hK hr hσ hτ]
  rw [hzero] at hdig
  linarith [Phi_pos (-bsd2 S (brownianUsualExerciseBoundary K r q σ τ) (r - q) σ u)]

/-- **When the right to exercise early is worth something.** For `K, σ, S, T > 0` and `r ≥ 0` the
American put is strictly dearer than the European put, at every spot, exactly when the interest rate
is positive or the dividend yield negative. In the remaining case, a zero rate and a yield `q ≥ 0`,
the two are worth the same (`bsDivPutPrice_le_americanPutValue`). -/
theorem bsDivPutPrice_lt_americanPutValue_iff (hW : IsFilteredPreBrownian W 𝓕 P)
    (hpaths : ∀ ω, Continuous fun t ↦ W t ω) (hK : 0 < K) (hr : 0 ≤ r) (hσ : 0 < σ) (hS : 0 < S)
    {T : ℝ≥0} (hT : 0 < T) :
    bsDivPutPrice K r q σ S T < americanPutValue P 𝓕 W K r q σ S T ↔ 0 < r ∨ q < 0 := by
  have hsub {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) T) : 0 < T - u.toNNReal :=
    tsub_pos_of_lt ((Real.toNNReal_lt_iff_lt_coe hu.1.le).mpr hu.2)
  rw [americanPutValue_eq_bsDivPutPrice_add_carry hW hpaths hK hr hσ hS T, lt_add_iff_pos_right]
  constructor
  · intro hlt
    by_contra h
    refine hlt.ne' ?_
    rw [intervalIntegral.integral_of_le T.coe_nonneg, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
    have hb := not_lt.mp (mt (brownianUsualExerciseBoundary_pos_iff hK hr hσ (hsub hu)).mp h)
    have hc (w : ℝ) : exerciseCarry K r q σ (T - u.toNNReal) (gbmValue S (r - q) σ u w) = 0 :=
      ite_eq_right (not_le.mpr (hb.trans_lt (mul_pos hS (Real.exp_pos _))))
    simp only [hc, integral_zero, mul_zero]
  · intro h
    exact intervalIntegral.intervalIntegral_pos_of_pos_on
      (intervalIntegrable_expected_carry hW hpaths hK.le hr hS.le T)
      (fun u hu ↦ mul_pos (Real.exp_pos _) (integral_exerciseCarry_pos hW.toIsPreBrownianReal hK hr
        hσ h hS (hsub hu) hu.1)) hT

/-- **The American put is strictly dearer than the Black–Scholes European put at every spot**, for a
positive rate and without dividends. -/
theorem bsPutFormula_lt_americanPutValue (hW : IsFilteredPreBrownian W 𝓕 P)
    (hpaths : ∀ ω, Continuous fun t ↦ W t ω) (hK : 0 < K) (hr : 0 < r) (hσ : 0 < σ) (hS : 0 < S)
    {T : ℝ≥0} (hT : 0 < T) :
    bsPutFormula K r σ S T < americanPutValue P 𝓕 W K r 0 σ S T := by
  have h := (bsDivPutPrice_lt_americanPutValue_iff (q := 0) hW hpaths hK hr.le hσ hS hT).mpr
    (.inl hr)
  rw [bsDivPutPrice_eq_formula hS hK hσ (NNReal.coe_pos.mpr hT)] at h
  simpa [bsDivPutFormula] using h

end Drift

/-! ### The integral equation of the exercise boundary -/

/-- **The integral equation of the exercise boundary, with dividends (Kim).** For `K, σ > 0`,
`r ≥ 0`, every dividend yield `q` with `r > 0` or `q < 0` and every time to maturity `τ > 0`, the
boundary `b` satisfies

`K - b(τ) = P_E(b(τ), τ) + ∫₀^τ (r K e^{-ru} Φ(-d₂(b(τ), b(τ-u), u))
  - q b(τ) e^{-qu} Φ(-d₁(b(τ), b(τ-u), u))) du`:

the premium formula at the spot `b(τ)`, where the put is worth its exercise value. The condition on
`r` and `q` says that the boundary is positive (`brownianUsualExerciseBoundary_pos_iff`). -/
theorem brownianUsualExerciseBoundary_integral_equation_dividend {K r q σ : ℝ} (hK : 0 < K)
    (hr : 0 ≤ r) (hσ : 0 < σ) (h : 0 < r ∨ q < 0) {τ : ℝ≥0} (hτ : 0 < τ) :
    K - brownianUsualExerciseBoundary K r q σ τ =
      bsDivPutFormula K r q σ (brownianUsualExerciseBoundary K r q σ τ) τ +
      ∫ u in (0 : ℝ)..τ,
        (r * K * Real.exp (-r * u) *
            Phi (-bsd2 (brownianUsualExerciseBoundary K r q σ τ)
              (brownianUsualExerciseBoundary K r q σ (τ - u.toNNReal)) (r - q) σ u) -
          q * brownianUsualExerciseBoundary K r q σ τ * Real.exp (-q * u) *
            Phi (-bsd1 (brownianUsualExerciseBoundary K r q σ τ)
              (brownianUsualExerciseBoundary K r q σ (τ - u.toNNReal)) (r - q) σ u)) := by
  have hb := brownianUsualExerciseBoundary_pos hK hr hσ h τ
  rw [← americanPutValue_eq_bsDivPutFormula_add_integral brownian_filtered continuous_brownian hK hr
    hσ h hb hτ, ← brownianUsualAmericanPut_boundary hK.le hr τ,
    brownianUsualAmericanPut_eq_raw_of_pos hb, brownianAmericanPut]

/-- **The integral equation of the exercise boundary.** For `K, r, σ > 0` and every time to maturity
`τ > 0`, the exercise boundary `b` of the American put without dividends satisfies

`K - b(τ) = P_E(b(τ), τ) + ∫₀^τ r K e^{-ru} Φ(-d₂(b(τ), b(τ-u), u)) du`.

With a maturity `T` and calendar time `t = T - τ` this is Peskir's equation for the boundary
`t ↦ b(T - t)`. That the boundary is its only solution in a given class is not claimed. -/
theorem brownianUsualExerciseBoundary_integral_equation {K r σ : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hσ : 0 < σ) {τ : ℝ≥0} (hτ : 0 < τ) :
    K - brownianUsualExerciseBoundary K r 0 σ τ =
      bsPutFormula K r σ (brownianUsualExerciseBoundary K r 0 σ τ) τ +
      ∫ u in (0 : ℝ)..τ, r * K * Real.exp (-r * u) *
        Phi (-bsd2 (brownianUsualExerciseBoundary K r 0 σ τ)
          (brownianUsualExerciseBoundary K r 0 σ (τ - u.toNNReal)) r σ u) := by
  simpa [bsDivPutFormula] using
    brownianUsualExerciseBoundary_integral_equation_dividend (q := 0) hK hr.le hσ (.inl hr) hτ

end MathFinLib.BlackScholes.AmericanPut.Stopping

namespace MathFinLib.Contracts.BlackScholes

open MeasureTheory ProbabilityTheory
open scoped NNReal
open MathFinLib MathFinLib.BlackScholes.AmericanPut.Stopping

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ} {μ : Measure Ω}
  [IsProbabilityMeasure μ]

/-- **The early exercise premium in the Black–Scholes market.** Let `Q` be the Girsanov pricing
measure of `θ = (m - r)/σ` with horizon `H ≥ T`. For `K, σ, S₀, T > 0`, `r ≥ 0` and `W` with
continuous paths, the American price of the put exceeds the price of the European put by
`∫₀ᵀ e^{-ru} r K Q(S_u ≤ b(T - u)) du`, where `S` is the asset of the market. The hypothesis `T > 0`
comes from `price_europeanPut_eq_bsPutPrice`; `americanPutValue_eq_bsPutPrice_add_premium` covers
`T = 0`. -/
theorem americanPrice_eq_price_europeanPut_add_premium (hWmeas : ∀ t, Measurable (W t))
    (hW : IsPreBrownianReal W μ) (hpaths : ∀ ω, Continuous fun t ↦ W t ω) {S_0 m r σ K : ℝ}
    {T H : ℝ≥0} (hσ : 0 < σ) (hTH : T ≤ H) (hK : 0 < K) (hr : 0 ≤ r) (hS : 0 < S_0) (hT : 0 < T) :
    (market μ hWmeas S_0 m r σ).americanPrice (constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
        (europeanPutPayoff K) T =
      (market μ hWmeas S_0 m r σ).price (constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
          (europeanPut K T) +
        ∫ u in (0 : ℝ)..T, Real.exp (-r * u) * (r * K) *
          (constGirsanovMeasure hW hWmeas ((m - r) / σ) H).real
            {ω | (market μ hWmeas S_0 m r σ).asset () u.toNNReal ω ≤
              brownianUsualExerciseBoundary K r 0 σ (T - u.toNNReal)} := by
  have := constGirsanovMeasure_isProbabilityMeasure hW hWmeas ((m - r) / σ) H
  have hB := isFilteredPreBrownian_girsanovDriver hW hWmeas ((m - r) / σ) H
  have hBc (ω : Ω) := continuous_girsanovDriver (hpaths ω) ((m - r) / σ) H
  rw [americanPrice_market_europeanPutPayoff hWmeas hW hpaths hσ hS K
      (isPricingMeasure_constGirsanovMeasure hW hWmeas hσ.ne' hTH),
    ← americanPutValue_eq_brownianAmericanPut hB hBc hS T,
    americanPutValue_eq_bsPutPrice_add_premium hB hBc hK hr hσ hS T,
    price_europeanPut_eq_bsPutPrice hW hWmeas hTH hσ.ne' (NNReal.coe_pos.mpr hT)]
  congr 1
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le T.coe_nonneg] at hu
  have huH : u.toNNReal ≤ H := (Real.toNNReal_le_iff_le_coe.mpr hu.2).trans hTH
  have hu0 : (u.toNNReal : ℝ) = u := Real.coe_toNNReal _ hu.1
  have hasset (ω : Ω) : (market μ hWmeas S_0 m r σ).asset () u.toNNReal ω =
      gbmValue S_0 r σ u (girsanovDriver W ((m - r) / σ) H u.toNNReal ω) := by
    rw [asset_market_eq_gbmValue hWmeas hσ.ne' huH, hu0]
  simp only [hasset]

/-- **Early exercise is worth at most the interest on the strike.** Under the same hypotheses the
American price of the put is at most the price of the European put plus `K (1 - e^{-rT})`: in
`americanPrice_eq_price_europeanPut_add_premium` a probability is at most one. -/
theorem americanPrice_le_price_europeanPut_add_interest (hWmeas : ∀ t, Measurable (W t))
    (hW : IsPreBrownianReal W μ) (hpaths : ∀ ω, Continuous fun t ↦ W t ω) {S_0 m r σ K : ℝ}
    {T H : ℝ≥0} (hσ : 0 < σ) (hTH : T ≤ H) (hK : 0 < K) (hr : 0 ≤ r) (hS : 0 < S_0) (hT : 0 < T) :
    (market μ hWmeas S_0 m r σ).americanPrice (constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
        (europeanPutPayoff K) T ≤
      (market μ hWmeas S_0 m r σ).price (constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
          (europeanPut K T) + K * (1 - Real.exp (-r * T)) := by
  have := constGirsanovMeasure_isProbabilityMeasure hW hWmeas ((m - r) / σ) H
  rw [americanPrice_eq_price_europeanPut_add_premium hWmeas hW hpaths hσ hTH hK hr hS hT,
    add_le_add_iff_left]
  have hFTC : ∫ u in (0 : ℝ)..T, Real.exp (-r * u) * (r * K) = K * (1 - Real.exp (-r * T)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u ↦ -K * Real.exp (-r * u))
      (fun u _ ↦ ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    · simp only [mul_zero, Real.exp_zero]
      ring
    · convert! (((hasDerivAt_id u).const_mul (-r)).exp).const_mul (-K) using 1
      simp only [id]
      ring
  rw [← hFTC, intervalIntegral.integral_of_le T.coe_nonneg,
    intervalIntegral.integral_of_le T.coe_nonneg]
  have h0 (u : ℝ) : 0 ≤ Real.exp (-r * u) * (r * K) := by positivity
  exact integral_mono_of_nonneg (ae_of_all _ fun u ↦ mul_nonneg (h0 u) measureReal_nonneg)
    ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioc_subset_Icc_self)
    (ae_of_all _ fun u ↦ mul_le_of_le_one_right (h0 u) measureReal_le_one)

/-- **The American put of the Black–Scholes market is strictly dearer than the European put exactly
when the interest rate is positive**, at every spot `S₀ > 0`, for `K, σ, T > 0`, `r ≥ 0` and `W`
with continuous paths, both prices being taken under the Girsanov pricing measure of
`θ = (m - r)/σ` with horizon `H ≥ T`. -/
theorem price_europeanPut_lt_americanPrice_iff (hWmeas : ∀ t, Measurable (W t))
    (hW : IsPreBrownianReal W μ) (hpaths : ∀ ω, Continuous fun t ↦ W t ω) {S_0 m r σ K : ℝ}
    {T H : ℝ≥0} (hσ : 0 < σ) (hTH : T ≤ H) (hK : 0 < K) (hr : 0 ≤ r) (hS : 0 < S_0) (hT : 0 < T) :
    (market μ hWmeas S_0 m r σ).price (constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
        (europeanPut K T) <
      (market μ hWmeas S_0 m r σ).americanPrice (constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
        (europeanPutPayoff K) T ↔ 0 < r := by
  have := constGirsanovMeasure_isProbabilityMeasure hW hWmeas ((m - r) / σ) H
  have hB := isFilteredPreBrownian_girsanovDriver hW hWmeas ((m - r) / σ) H
  have hBc (ω : Ω) := continuous_girsanovDriver (hpaths ω) ((m - r) / σ) H
  rw [americanPrice_market_europeanPutPayoff hWmeas hW hpaths hσ hS K
      (isPricingMeasure_constGirsanovMeasure hW hWmeas hσ.ne' hTH),
    ← americanPutValue_eq_brownianAmericanPut hB hBc hS T,
    price_europeanPut_eq_bsPutPrice hW hWmeas hTH hσ.ne' (NNReal.coe_pos.mpr hT)]
  simpa [bsDivPutPrice] using
    bsDivPutPrice_lt_americanPutValue_iff (q := 0) hB hBc hK hr hσ hS hT

end MathFinLib.Contracts.BlackScholes
