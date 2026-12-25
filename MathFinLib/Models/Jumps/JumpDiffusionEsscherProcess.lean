/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Models.Jumps.JumpDiffusionEsscherParameter
public import MathFinLib.Models.Jumps.JumpDiffusionExponent
public import MathFinLib.Models.Jumps.JumpDiffusionLevy
public import MathFinLib.Models.Jumps.JumpDiffusionMeasureChange
public import MathFinLib.Models.Jumps.JumpDiffusionOptionPrices
public import MathFinLib.Probability.Dependence.PathLaw
public import MathFinLib.Probability.Jumps.EsscherIncrements

/-!
# The Esscher measure of a jump-diffusion process

Let `X` be a jump-diffusion process with drift `b`, volatility `σ`, jump rate `Λ` and jump law `ν`,
and let `θ` be a number with `m = ∫ e^{θ x} dν < ∞`. The Esscher measure for the horizon `T` is `P`
with a density proportional to `e^{θ X_T}`. It is equivalent to `P`, and up to `T` the process `X`
is again a jump-diffusion for it, with drift `b + θ σ²`, the same volatility, jump rate `Λ m` and
the jump law `ν` tilted by `e^{θ x}`: the increments up to `T` are independent of the past and have
the laws that belong to these characteristics. So the law of the path of `X` on `[0, T]`, tilted by
`e^{θ x_T}`, is the law of the path of a jump-diffusion with the tilted characteristics. The
statements are about the times up to `T` only.

Let the price of a stock be `S₀ e^{X_t}`, let `r` be the interest rate and `κ` the Laplace exponent
of `X`. The Esscher measure for `θ` is a pricing measure up to `T` if and only if
`κ (1 + θ) - κ θ = r`. The price of a call under the Esscher measure is the call price function of
the tilted characteristics. Let the jumps have exponential moments of every order. If `σ ≠ 0` or
there are jumps of both signs, then exactly one `θ` has this property. Under the same hypothesis on
the moments, for every `σ` and jumps of any sign, the market has a pricing measure if and only if
one of the Esscher measures is one. Without the moments this is not proved, and it can fail: if
`σ ≠ 0`, `Λ > 0` and `∫ e^{u x} dν = ∞` for every `u ≠ 0`, no Esscher measure is a pricing measure.
For a process built from its drivers with a complete filtration,
`JumpDiffusionDrivers.exists_isPricingMeasure` still gives a pricing measure.

If the process is built from a Brownian motion, a Poisson process and the sizes of the jumps, the
Esscher measure is one of the measures of the theorem of Girsanov and Meyer
(`isDensityProcess_jumpDiffusion`), with the price of diffusion risk `-θ σ` and the change
`1 + φ x = e^{θ x}` of the jump intensity. For such a process the criterion `κ (1 + θ) - κ θ = r` is
the condition of `JumpDiffusionDrivers.isPricingMeasure_market_iff` for this pair. Here it is proved
without a complete filtration and without the drivers.

## Main results

* `JumpDiffusionProcess.indep_increment_tilted`, `JumpDiffusionProcess.hasLaw_increment_tilted`:
  the increments up to `T` under the Esscher measure.
* `JumpDiffusionProcess.map_path_tilted`: the law of the path on `[0, T]`.
* `JumpDiffusionProcess.isPricingMeasure_tilted_iff`: which Esscher measures price the stock.
* `JumpDiffusionProcess.existsUnique_isPricingMeasure_tilted`: exactly one does.
* `JumpDiffusionProcess.existsUnique_isPricingMeasure_tilted_of_steep`: the same in a range, for
  jumps with exponential moments on an interval.
* `JumpDiffusionProcess.price_europeanCall_market_tilted`: the price of a call.
* `JumpDiffusionProcess.ae_mul_le_or_ae_le_mul`: without an Esscher parameter the log-return stays
  on one side of `r t`.
* `JumpDiffusionProcess.exists_isPricingMeasure_iff`: when the market has a pricing measure.
* `JumpDiffusionProcess.exists_isPricingMeasure_iff_exists_tilted`: then an Esscher measure is one.
* `JumpDiffusionDrivers.tilted_eq_withDensity`: the density of the Esscher measure.

## References

* [H. U. Gerber and E. S. W. Shiu, *Option pricing by Esscher transforms*][GerberShiu1994]
* [R. Cont and P. Tankov, *Financial Modelling with Jump Processes*][ContTankov2004]

## Tags

Esscher transform, Esscher measure, jump-diffusion, equivalent martingale measure, pricing measure,
change of measure, MSC 91G20, MSC 60G51, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Real Set Filter Contracts
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {X : ℝ≥0 → Ω → ℝ} {b σ θ S₀ r : ℝ} {Λ : ℝ≥0} {ν : Measure ℝ}

namespace JumpDiffusionProcess

section Moments

variable [IsProbabilityMeasure ν]

/-- The Esscher measure is a probability measure equivalent to `P`, if `∫ e^{θ x} dν < ∞`. -/
theorem isEquivProbMeasure_tilted (h : JumpDiffusionProcess P 𝓕 X b σ Λ ν)
    (hθ : Integrable (fun x ↦ rexp (θ * x)) ν) (T : ℝ≥0) :
    IsEquivProbMeasure P (P.tilted fun ω ↦ θ * X T ω) := by
  have := h.isProbabilityMeasure
  exact MathFinLib.isEquivProbMeasure_tilted (h.integrable_exp_const_mul hθ T)

/-- **Under the Esscher measure the increments up to the horizon are independent of the past.** Let
`∫ e^{θ x} dν < ∞` and `s ≤ t ≤ T`. Then `X_t - X_s` is independent of `𝓕_s` under `P` tilted by
`e^{θ X_T}`. -/
theorem indep_increment_tilted (h : JumpDiffusionProcess P 𝓕 X b σ Λ ν)
    (hθ : Integrable (fun x ↦ rexp (θ * x)) ν) {s t T : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T) :
    Indep (MeasurableSpace.comap (fun ω ↦ X t ω - X s ω) inferInstance) (𝓕 s)
      (P.tilted fun ω ↦ θ * X T ω) := by
  have := h.isProbabilityMeasure
  exact MathFinLib.indep_increment_tilted (L := AddMonoidHom.mulLeft θ) h.adapted.adapted
    (measurable_const_mul θ) hst (h.indep s t hst) (h.indep t T htT)
    (h.integrable_exp_const_mul hθ T)

/-- Under the Esscher measure for the horizon `T ≥ t` the law of `X_t - X_s` is the law under `P`,
tilted by `e^{θ x}`. -/
theorem map_increment_tilted (h : JumpDiffusionProcess P 𝓕 X b σ Λ ν)
    (hθ : Integrable (fun x ↦ rexp (θ * x)) ν) {s t T : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T) :
    (P.tilted fun ω ↦ θ * X T ω).map (fun ω ↦ X t ω - X s ω)
      = (jumpDiffusionIncrementLaw b σ Λ ν (t - s)).tilted (θ * ·) := by
  have := h.isProbabilityMeasure
  rw [← (h.law s t hst).map_eq]
  exact MathFinLib.map_increment_tilted (L := AddMonoidHom.mulLeft θ) h.adapted.adapted
    (measurable_const_mul θ) hst (h.indep s t hst) (h.indep t T htT)
    (h.integrable_exp_const_mul hθ T)

/-- **The characteristics under the Esscher measure.** Let `m = ∫ e^{θ x} dν < ∞` and `s ≤ t ≤ T`.
Under `P` tilted by `e^{θ X_T}` the increment `X_t - X_s` has the law of the log-return over `t - s`
of a jump-diffusion with drift `b + θ σ²`, volatility `σ`, jump rate `Λ m` and the jump law `ν`
tilted by `e^{θ x}`. -/
theorem hasLaw_increment_tilted (h : JumpDiffusionProcess P 𝓕 X b σ Λ ν)
    (hθ : Integrable (fun x ↦ rexp (θ * x)) ν) {s t T : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T) :
    HasLaw (fun ω ↦ X t ω - X s ω) (jumpDiffusionIncrementLaw (b + θ * σ ^ 2) σ
      (Λ * jumpMoment ν θ) (ν.tilted (θ * ·)) (t - s)) (P.tilted fun ω ↦ θ * X T ω) where
  aemeasurable := ((h.law s t hst).aemeasurable).mono_ac (tilted_absolutelyContinuous P _)
  map_eq := by
    rw [h.map_increment_tilted hθ hst htT, jumpDiffusionIncrementLaw_tilted b σ Λ hθ]

/-- **The Esscher transform of the law of the path.** Let `X` be a jump-diffusion with drift `b`,
volatility `σ`, jump rate `Λ` and jump law `ν`, and let `m = ∫ e^{θ x} dν < ∞`. Tilt the law of the
path of `X` on `[0, T]` by `e^{θ x_T}`. The result is the law of the path on `[0, T]` of every
jump-diffusion `X'`, on any probability space, with drift `b + θ σ²`, volatility `σ`, jump rate
`Λ m` and the jump law `ν` tilted by `e^{θ x}`. Such processes exist
(`exists_jumpDiffusionProcess`). -/
theorem map_path_tilted (h : JumpDiffusionProcess P 𝓕 X b σ Λ ν)
    (hθ : Integrable (fun x ↦ rexp (θ * x)) ν) {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'} {𝓕' : Filtration ℝ≥0 mΩ'} {X' : ℝ≥0 → Ω' → ℝ}
    (h' : JumpDiffusionProcess P' 𝓕' X' (b + θ * σ ^ 2) σ (Λ * jumpMoment ν θ) (ν.tilted (θ * ·)))
    (T : ℝ≥0) :
    (P.map fun ω (t : Iic T) ↦ X t ω).tilted (fun x ↦ θ * x ⟨T, self_mem_Iic⟩)
      = P'.map fun ω (t : Iic T) ↦ X' t ω := by
  have := h.isProbabilityMeasure
  have : IsProbabilityMeasure (ν.tilted (θ * ·)) := isProbabilityMeasure_tilted hθ
  have hQ := h.isEquivProbMeasure_tilted hθ T
  have := hQ.isProb
  have hm (t : Iic T) : Measurable (X t) := ((h.adapted t).mono (𝓕.le t)).measurable
  have hm' (t : Iic T) : Measurable (X' t) := ((h'.adapted t).mono (𝓕'.le t)).measurable
  let 𝓖 : Filtration (Iic T) mΩ := ⟨fun t ↦ 𝓕 t, fun _ _ hst ↦ 𝓕.mono hst, fun t ↦ 𝓕.le t⟩
  have h1 : HasIndepIncrements (fun t : Iic T ↦ X t) (P.tilted fun ω ↦ θ * X T ω) :=
    hasIndepIncrements_of_indep_past 𝓖 (fun t ↦ (h.adapted t).measurable) fun s t hst ↦
      h.indep_increment_tilted hθ hst t.2
  have h2 : HasIndepIncrements (fun t : Iic T ↦ X' t) P' := by
    have := h'.isProbabilityMeasure
    let 𝓖' : Filtration (Iic T) mΩ' := ⟨fun t ↦ 𝓕' t, fun _ _ hst ↦ 𝓕'.mono hst, fun t ↦ 𝓕'.le t⟩
    exact hasIndepIncrements_of_indep_past 𝓖' (fun t ↦ (h'.adapted t).measurable) fun s t hst ↦
      h'.indep s t hst
  rw [← map_tilted_comp P (measurable_pi_iff.2 hm) (by fun_prop)]
  exact map_path_eq_of_hasIndepIncrements h1 h2 hm hm' (hQ.ac.ae_le h.zero) h'.zero
    fun s t hst ↦ (h.hasLaw_increment_tilted hθ hst t.2).map_eq.trans (h'.law s t hst).map_eq.symm

/-- The mean growth of `e^X` over `[s, t]` under the Esscher measure, for `t ≤ T`, is
`exp ((κ (1 + θ) - κ θ) (t - s))`, if `e^{θ x}` and `e^{(1 + θ) x}` are integrable over the jump
law. -/
theorem integral_exp_increment_tilted (h : JumpDiffusionProcess P 𝓕 X b σ Λ ν)
    (hθ : Integrable (fun x ↦ rexp (θ * x)) ν) (hθ1 : Integrable (fun x ↦ rexp ((1 + θ) * x)) ν)
    {s t T : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T) :
    ∫ ω, rexp (X t ω - X s ω) ∂(P.tilted fun ω ↦ θ * X T ω)
      = rexp ((jumpDiffusionExponent b σ Λ ν (1 + θ) - jumpDiffusionExponent b σ Λ ν θ)
          * (t - s)) := by
  have hm : AEMeasurable (fun ω ↦ X t ω - X s ω) (P.tilted fun ω ↦ θ * X T ω) :=
    ((h.law s t hst).aemeasurable).mono_ac (tilted_absolutelyContinuous P _)
  have h1 := integral_map hm (f := rexp) (by fun_prop)
  have h2 := integral_exp_mul_tilted_const_mul (jumpDiffusionIncrementLaw b σ Λ ν (t - s)) θ 1
  simp only [one_mul] at h2
  rw [← h1, h.map_increment_tilted hθ hst htT, h2,
    integral_exp_const_mul_jumpDiffusionIncrementLaw b σ Λ hθ1,
    integral_exp_const_mul_jumpDiffusionIncrementLaw b σ Λ hθ, ← Real.exp_sub, ← sub_mul,
    NNReal.coe_sub hst]

/-- Under the Esscher measure for the horizon `T` the price `e^{X_t}` has a finite mean at the times
`t ≤ T`, if `e^{θ x}` and `e^{(1 + θ) x}` are integrable over the jump law. -/
theorem integrable_exp_tilted (h : JumpDiffusionProcess P 𝓕 X b σ Λ ν)
    (hθ : Integrable (fun x ↦ rexp (θ * x)) ν) (hθ1 : Integrable (fun x ↦ rexp ((1 + θ) * x)) ν)
    {t T : ℝ≥0} (htT : t ≤ T) :
    Integrable (fun ω ↦ rexp (X t ω)) (P.tilted fun ω ↦ θ * X T ω) := by
  refine Integrable.of_integral_ne_zero ?_
  have h1 := h.integral_exp_increment_tilted hθ hθ1 zero_le htT
  have h2 : (fun ω ↦ rexp (X t ω - X 0 ω)) =ᵐ[P.tilted fun ω ↦ θ * X T ω]
      fun ω ↦ rexp (X t ω) := by
    filter_upwards [(tilted_absolutelyContinuous P _).ae_le h.zero] with ω hω
    rw [hω, sub_zero]
  rw [← integral_congr_ae h2, h1]
  exact (Real.exp_pos _).ne'

end Moments

/-! ### The market -/

variable [IsProbabilityMeasure ν]

/-- **Which Esscher measures price the stock.** Let `e^{θ x}` and `e^{(1 + θ) x}` be integrable over
the jump law, `S₀ ≠ 0` and `T > 0`. The measure `P` tilted by `e^{θ X_T}` is a pricing measure up to
`T` for the stock `S₀ e^{X_t}` and the interest rate `r` if and only if `κ (1 + θ) - κ θ = r`, with
the Laplace exponent `κ` of `X`. -/
theorem isPricingMeasure_tilted_iff (h : JumpDiffusionProcess P 𝓕 X b σ Λ ν) (hS₀ : S₀ ≠ 0)
    (hθ : Integrable (fun x ↦ rexp (θ * x)) ν) (hθ1 : Integrable (fun x ↦ rexp ((1 + θ) * x)) ν)
    {T : ℝ≥0} (hT : 0 < T) :
    (h.market S₀ r).IsPricingMeasure T (P.tilted fun ω ↦ θ * X T ω) ↔
      jumpDiffusionExponent b σ Λ ν (1 + θ) - jumpDiffusionExponent b σ Λ ν θ = r := by
  have hQ := h.isEquivProbMeasure_tilted hθ T
  have := hQ.isProb
  have hdefl (t : ℝ≥0) : (h.market S₀ r).deflated () t
      = (S₀ * rexp (-(r * t))) • fun ω ↦ rexp (X t ω) := by
    ext ω
    simp only [Market.deflated, market, Pi.smul_apply, smul_eq_mul, Real.exp_neg]
    ring
  have hint {t : ℝ≥0} (ht : t ≤ T) := h.integrable_exp_tilted hθ hθ1 ht
  have hmain (t : ℝ≥0) (ht : t ≤ T) (s : ℝ≥0) (hst : s ≤ t) :
      (P.tilted fun ω ↦ θ * X T ω)[(h.market S₀ r).deflated () t | 𝓕 s]
        =ᵐ[P.tilted fun ω ↦ θ * X T ω] fun ω ↦ rexp ((jumpDiffusionExponent b σ Λ ν (1 + θ)
          - jumpDiffusionExponent b σ Λ ν θ - r) * (t - s)) * (h.market S₀ r).deflated () s ω := by
    rw [hdefl t]
    filter_upwards [condExp_smul (μ := P.tilted fun ω ↦ θ * X T ω) (S₀ * rexp (-(r * t)))
      (fun ω ↦ rexp (X t ω)) (𝓕 s), condExp_exp_eq_of_indep_increment h.adapted
      (h.indep_increment_tilted hθ hst ht) (hint ht)] with ω h1 h2
    rw [h1, Pi.smul_apply, h2, h.integral_exp_increment_tilted hθ hθ1 hst ht, hdefl,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have h3 : rexp (-(r * t)) * rexp ((jumpDiffusionExponent b σ Λ ν (1 + θ)
        - jumpDiffusionExponent b σ Λ ν θ) * (t - s)) = rexp ((jumpDiffusionExponent b σ Λ ν (1 + θ)
          - jumpDiffusionExponent b σ Λ ν θ - r) * (t - s)) * rexp (-(r * s)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    linear_combination S₀ * rexp (X s ω) * h3
  constructor
  · intro hpm
    have h1 := (martingale_min_iff.1 (hpm.martingale ())).2.2 zero_le le_rfl
    obtain ⟨ω, h2, h3⟩ := (h1.and (hmain T le_rfl 0 zero_le)).exists
    have h4 : (h.market S₀ r).deflated () 0 ω ≠ 0 := by
      rw [hdefl]
      exact mul_ne_zero (mul_ne_zero hS₀ (Real.exp_pos _).ne') (Real.exp_pos _).ne'
    have h5 := (mul_eq_right₀ h4).1 (h2.trans h3).symm
    rw [Real.exp_eq_one_iff, NNReal.coe_zero, sub_zero] at h5
    exact sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_right (NNReal.coe_pos.2 hT).ne')
  · intro hr
    refine .of_isEquivProbMeasure hQ fun _ ↦ martingale_min_iff.2
      ⟨fun t _ ↦ (h.market S₀ r).stronglyAdapted_deflated () t,
        fun t ht ↦ by rw [hdefl]; exact (hint ht).smul _, fun s t hst ht ↦ ?_⟩
    refine ((hmain t ht s hst).trans (.of_forall fun ω ↦ ?_)).symm
    simp only [hr, sub_self, zero_mul, Real.exp_zero, one_mul]

/-- **The call under an Esscher measure.** Let `m = ∫ e^{θ x} dν < ∞` and `t ≤ T`. The discounted
mean payoff of a call with maturity `t` on the stock `S₀ e^{X_t}`, for the Esscher measure of the
horizon `T`, is the call price function of a jump-diffusion with drift `b + θ σ²`, volatility `σ`,
jump rate `Λ m` and the jump law `ν` tilted by `e^{θ x}`. If `∫ e^{(1 + θ) x} dν = ∞` the mean can
be infinite, and then both sides are the junk value `0`. The value is a price if the measure is a
pricing measure (`isPricingMeasure_tilted_iff`). -/
theorem price_europeanCall_market_tilted (h : JumpDiffusionProcess P 𝓕 X b σ Λ ν)
    (hθ : Integrable (fun x ↦ rexp (θ * x)) ν) (S₀ K r : ℝ) {t T : ℝ≥0} (htT : t ≤ T) :
    (h.market S₀ r).price (P.tilted fun ω ↦ θ * X T ω) (europeanCall K t)
      = jumpDiffusionCallPrice S₀ K r (b + θ * σ ^ 2) σ (Λ * jumpMoment ν θ) (ν.tilted (θ * ·))
          t := by
  have h1 := h.hasLaw_increment_tilted hθ zero_le htT
  rw [tsub_zero] at h1
  rw [Market.price_europeanCall_of_numeraire_exp (h.isMoneyMarket_market S₀ r),
    jumpDiffusionCallPrice_eq_integral, integral_const_mul,
    ← h1.integral_comp (f := fun y ↦ max (S₀ * rexp y - K) 0) (by fun_prop)]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [(tilted_absolutelyContinuous P _).ae_le h.zero] with ω hω
  simp only [market, Function.comp_apply, hω, sub_zero]

/-- **Exactly one Esscher measure prices the stock.** Let the jump law have exponential moments of
every order, and let `σ ≠ 0` or let there be jumps of both signs: `Λ > 0`, and `ν` charges the
positive and the negative numbers. Let `S₀ ≠ 0` and `T > 0`. For every interest rate `r` there is
exactly one `θ` for which `P` tilted by `e^{θ X_T}` is a pricing measure up to `T` for the stock
`S₀ e^{X_t}`. -/
theorem existsUnique_isPricingMeasure_tilted (h : JumpDiffusionProcess P 𝓕 X b σ Λ ν)
    (hν : ∀ u, Integrable (fun x ↦ rexp (u * x)) ν)
    (hσ : σ ≠ 0 ∨ 0 < Λ ∧ 0 < ν (Ioi 0) ∧ 0 < ν (Iio 0)) (hS₀ : S₀ ≠ 0) (r : ℝ) {T : ℝ≥0}
    (hT : 0 < T) :
    ∃! θ, (h.market S₀ r).IsPricingMeasure T (P.tilted fun ω ↦ θ * X T ω) := by
  simp only [h.isPricingMeasure_tilted_iff hS₀ (hν _) (hν _) hT]
  exact (forall_existsUnique_esscher_iff b σ Λ hν).2 hσ r

/-- **Exactly one Esscher measure in a range prices the stock**, for jumps with exponential moments
on an interval. Let `σ ≠ 0` and `Λ > 0`, let `∫ e^{u x} dν` be finite for `u ∈ (α, β)`,
`1 < β - α`, and let it tend to `+∞` at both ends. Let `S₀ ≠ 0` and `T > 0`. For every interest rate
`r` there is exactly one `θ ∈ (α, β - 1)` for which `P` tilted by `e^{θ X_T}` is a pricing measure
up to `T` for the stock `S₀ e^{X_t}`. In this range both `e^{θ x}` and `e^{(1 + θ) x}` are
integrable over the jump law. Nothing is said about the `θ` outside it. -/
theorem existsUnique_isPricingMeasure_tilted_of_steep (h : JumpDiffusionProcess P 𝓕 X b σ Λ ν)
    (hσ : σ ≠ 0) (hΛ : 0 < Λ) {α β : ℝ} (hαβ : 1 < β - α)
    (hI : ∀ u ∈ Ioo α β, Integrable (fun x ↦ rexp (u * x)) ν)
    (hα : Tendsto (fun u ↦ ∫ x, rexp (u * x) ∂ν) (𝓝[>] α) atTop)
    (hβ : Tendsto (fun u ↦ ∫ x, rexp (u * x) ∂ν) (𝓝[<] β) atTop) (hS₀ : S₀ ≠ 0) (r : ℝ)
    {T : ℝ≥0} (hT : 0 < T) :
    ∃! θ, θ ∈ Ioo α (β - 1) ∧
      (h.market S₀ r).IsPricingMeasure T (P.tilted fun ω ↦ θ * X T ω) := by
  have hiff (θ : ℝ) (hθ : θ ∈ Ioo α (β - 1)) :=
    h.isPricingMeasure_tilted_iff (r := r) hS₀ (hI θ ⟨hθ.1, by linarith [hθ.2]⟩)
      (hI (1 + θ) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩) hT
  exact (existsUnique_congr fun θ ↦ and_congr_right (hiff θ)).2
    (existsUnique_esscher_of_steep b σ r hσ hΛ hαβ hI hα hβ)

/-! ### Existence of a pricing measure -/

/-- Without a Gaussian part and without downward jumps the log-return grows at least at the rate
`b`. -/
private lemma ae_mul_le (h : JumpDiffusionProcess P 𝓕 X b 0 Λ ν)
    (hneg : Λ = 0 ∨ ν (Iio 0) = 0) (t : ℝ≥0) : ∀ᵐ ω ∂P, b * t ≤ X t ω := by
  have h1 : ∀ᵐ y ∂jumpDiffusionIncrementLaw b 0 Λ ν t, b * t ≤ y := by
    rcases hneg with rfl | hneg
    · rw [jumpDiffusionIncrementLaw_zero]
      simp [ae_dirac_eq]
    · rw [jumpDiffusionIncrementLaw,
        ae_map_iff (measurable_jumpDiffusionLogReturn b 0 t).aemeasurable measurableSet_Ici]
      have h2 (i : ℕ) : ∀ᵐ j ∂(Measure.infinitePi fun _ : ℕ ↦ ν), 0 ≤ j i := by
        refine (measurePreserving_eval_infinitePi (fun _ ↦ ν) i).quasiMeasurePreserving.ae
          (p := fun x ↦ 0 ≤ x) ?_
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 hneg] with x hx using not_lt.1 hx
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae
        (Measure.quasiMeasurePreserving_snd.ae (ae_all_iff.2 h2))] with ω hω
      simpa [jumpDiffusionLogReturn] using Finset.sum_nonneg fun i _ ↦ hω i
  rw [← (h.hasLaw t).map_eq] at h1
  exact ae_of_ae_map (h.hasLaw t).aemeasurable h1

/-- Without a Gaussian part and without upward jumps the log-return grows at most at the rate
`b`. -/
private lemma ae_le_mul (h : JumpDiffusionProcess P 𝓕 X b 0 Λ ν)
    (hpos : Λ = 0 ∨ ν (Ioi 0) = 0) (t : ℝ≥0) : ∀ᵐ ω ∂P, X t ω ≤ b * t := by
  have h1 := h.const_mul (-1)
  rw [mul_zero] at h1
  have : IsProbabilityMeasure (ν.map (-1 * ·)) := inferInstance
  filter_upwards [h1.ae_mul_le (hpos.imp_right fun h2 ↦ by
    rw [Measure.map_apply (by fun_prop) measurableSet_Iio]
    simpa using h2) t] with ω hω
  linarith

/-- **Without an Esscher parameter the log-return stays on one side of `r t`.** Let the jump law `ν`
have exponential moments of every order. If no `θ` satisfies `κ (1 + θ) - κ θ = r`, then almost
surely `X_t ≥ r t`, or almost surely `X_t ≤ r t`. -/
theorem ae_mul_le_or_ae_le_mul (h : JumpDiffusionProcess P 𝓕 X b σ Λ ν)
    (hν : ∀ u, Integrable (fun x ↦ rexp (u * x)) ν)
    (hr : ¬∃ θ, jumpDiffusionExponent b σ Λ ν (1 + θ) - jumpDiffusionExponent b σ Λ ν θ = r)
    (t : ℝ≥0) : (∀ᵐ ω ∂P, r * t ≤ X t ω) ∨ ∀ᵐ ω ∂P, X t ω ≤ r * t := by
  rw [exists_esscher_iff b σ r Λ hν] at hr
  obtain rfl : σ = 0 := by_contra fun hσ ↦ hr (.inl hσ)
  by_cases hd : (Λ = 0 ∨ ν (Iio 0) = 0) ∧ r ≤ b
  · refine .inl ((h.ae_mul_le hd.1 t).mono fun ω hω ↦ ?_)
    exact (mul_le_mul_of_nonneg_right hd.2 t.2).trans hω
  by_cases hu : (Λ = 0 ∨ ν (Ioi 0) = 0) ∧ b ≤ r
  · refine .inr ((h.ae_le_mul hu.1 t).mono fun ω hω ↦ ?_)
    exact hω.trans (mul_le_mul_of_nonneg_right hu.2 t.2)
  refine absurd (.inr (.inr ?_)) hr
  simp only [not_and_or, not_or, not_le, ← ne_eq, ← pos_iff_ne_zero] at hd hu
  rcases hd with ⟨h2, h3⟩ | h2 <;> rcases hu with ⟨h4, h5⟩ | h4
  · exact ⟨h2, .inl h3, .inl h5⟩
  · exact ⟨h2, .inl h3, .inr h4⟩
  · exact ⟨h4, .inr h2, .inl h5⟩
  · exact absurd h2 h4.not_gt

/-- **When the market has a pricing measure.** Let the jump law `ν` have exponential moments of
every order, `S₀ ≠ 0` and `T > 0`. The market of the stock `S₀ e^{X_t}` with the interest rate `r`
has a pricing measure up to `T` if and only if one of three cases holds: there is a Gaussian part,
`σ ≠ 0`; or there are no jumps and `r = b`; or there are jumps, and there are downward jumps or
`b < r`, and there are upward jumps or `r < b`. In the other cases, if no `θ` is an Esscher
parameter, almost surely `X_T ≥ r T` or almost surely `X_T ≤ r T` (`ae_mul_le_or_ae_le_mul`). -/
theorem exists_isPricingMeasure_iff (h : JumpDiffusionProcess P 𝓕 X b σ Λ ν)
    (hν : ∀ u, Integrable (fun x ↦ rexp (u * x)) ν) (hS₀ : S₀ ≠ 0) {T : ℝ≥0} (hT : 0 < T) :
    (∃ Q, (h.market S₀ r).IsPricingMeasure T Q) ↔
      σ ≠ 0 ∨ (r = b ∧ (Λ = 0 ∨ ν {0}ᶜ = 0)) ∨
        0 < Λ ∧ (0 < ν (Iio 0) ∨ b < r) ∧ (0 < ν (Ioi 0) ∨ r < b) := by
  have := h.isProbabilityMeasure
  rw [← exists_esscher_iff b σ r Λ hν]
  constructor
  · rintro ⟨Q, hQ⟩
    by_contra hc
    have : IsFiniteMeasure (h.market S₀ r).P := inferInstanceAs (IsFiniteMeasure P)
    obtain ⟨Q', hQ', hpm, -⟩ := hQ.exists_isEquivProbMeasure
    have hM := h.isMoneyMarket_market S₀ r
    have hdisc (ω : Ω) : (h.market S₀ r).deflator T ω * (h.market S₀ r).asset () T ω
        = S₀ * rexp (X T ω - r * T) := by
      rw [Market.deflator_of_numeraire_exp hM, sub_eq_neg_add, Real.exp_add]
      simp only [market, neg_mul, mul_left_comm]
    have hae {p : Ω → Prop} (hp : ∀ᵐ ω ∂P, p ω) : ∀ᵐ ω ∂Q', p ω := hQ'.ac.ae_le hp
    -- the discounted price stays on one side of `S₀`, so it is `S₀`
    have hone : ∀ᵐ ω ∂Q', S₀ * rexp (X T ω - r * T) = S₀ := by
      have h0 : ∀ᵐ ω ∂Q', (h.market S₀ r).asset () 0 ω = S₀ :=
        (hae h.zero).mono fun ω hω ↦ by simp [market, hω]
      have h1 := hpm.deflator_mul_asset_ae_eq (hM.numeraire_eq 0) () h0
      simp only [hdisc] at h1
      refine h1 ?_
      have hle (ω : Ω) (hω : r * T ≤ X T ω) : 1 ≤ rexp (X T ω - r * T) :=
        Real.one_le_exp (sub_nonneg.2 hω)
      have hge (ω : Ω) (hω : X T ω ≤ r * T) : rexp (X T ω - r * T) ≤ 1 :=
        Real.exp_le_one_iff.2 (sub_nonpos.2 hω)
      rcases hS₀.lt_or_gt with hS | hS <;> rcases h.ae_mul_le_or_ae_le_mul hν hc T with h2 | h2
      · exact .inr ((hae h2).mono fun ω hω ↦ by nlinarith [hle ω hω])
      · exact .inl ((hae h2).mono fun ω hω ↦ by nlinarith [hge ω hω])
      · exact .inl ((hae h2).mono fun ω hω ↦ by nlinarith [hle ω hω])
      · exact .inr ((hae h2).mono fun ω hω ↦ by nlinarith [hge ω hω])
    -- so the log-return is `r T`, and `0` is an Esscher parameter
    refine hc ⟨0, ?_⟩
    have h3 : ∫ ω, rexp (1 * X T ω) ∂P = rexp (jumpDiffusionExponent b σ Λ ν 1 * T) := by
      rw [← integral_exp_const_mul_jumpDiffusionIncrementLaw b σ Λ (hν 1)]
      exact (h.hasLaw T).integral_comp (f := fun x ↦ rexp (1 * x)) (by fun_prop)
    have h5 : (fun ω ↦ rexp (1 * X T ω)) =ᵐ[P] fun _ ↦ rexp (r * T) := by
      filter_upwards [hQ'.ac'.ae_le hone] with ω hω
      rw [one_mul, sub_eq_zero.1 ((Real.exp_eq_one_iff _).1 ((mul_eq_left₀ hS₀).1 hω))]
    rw [integral_congr_ae h5, integral_const, probReal_univ, one_smul, Real.exp_eq_exp] at h3
    have h4 := mul_right_cancel₀ (NNReal.coe_pos.2 hT).ne' h3
    simpa [jumpDiffusionExponent] using h4.symm
  · rintro ⟨θ, hθ⟩
    exact ⟨_, (h.isPricingMeasure_tilted_iff hS₀ (hν _) (hν _) hT).2 hθ⟩

/-- **If the market has a pricing measure, an Esscher measure is one.** Let the jump law have
exponential moments of every order, `S₀ ≠ 0` and `T > 0`. The market of the stock `S₀ e^{X_t}` has a
pricing measure up to `T` if and only if for some `θ` the measure `P` tilted by `e^{θ X_T}` is a
pricing measure up to `T`. -/
theorem exists_isPricingMeasure_iff_exists_tilted (h : JumpDiffusionProcess P 𝓕 X b σ Λ ν)
    (hν : ∀ u, Integrable (fun x ↦ rexp (u * x)) ν) (hS₀ : S₀ ≠ 0) {T : ℝ≥0} (hT : 0 < T) :
    (∃ Q, (h.market S₀ r).IsPricingMeasure T Q) ↔
      ∃ θ, (h.market S₀ r).IsPricingMeasure T (P.tilted fun ω ↦ θ * X T ω) := by
  rw [h.exists_isPricingMeasure_iff hν hS₀ hT, ← exists_esscher_iff b σ r Λ hν]
  simp only [h.isPricingMeasure_tilted_iff hS₀ (hν _) (hν _) hT]

end JumpDiffusionProcess

/-! ### The drivers -/

namespace JumpDiffusionDrivers

variable {W : ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → ℕ} {J : ℕ → Ω → ℝ} [IsProbabilityMeasure ν]

/-- **The density of the Esscher measure.** Let `∫ e^{θ x} dν < ∞`. For the log-return
`b t + σ W_t + ∑_{i < N_t} J_i` the Esscher measure of the horizon `T` has the density `Z_T` with
respect to `P`, where `Z` is the density process with the price of diffusion risk `-θ σ` and the
change `φ x = e^{θ x} - 1` of the jump intensity. So, for a complete filtration and `T > 0`, the
theorem of Girsanov and Meyer (`isLocalMartingale_iff_of_withDensity`) applies to it. -/
theorem tilted_eq_withDensity (h : JumpDiffusionDrivers P 𝓕 W N J Λ ν)
    (hθ : Integrable (fun x ↦ rexp (θ * x)) ν) (b σ : ℝ) (T : ℝ≥0) :
    (P.tilted fun ω ↦ θ * (b * T + σ * W T ω + compoundSum (N T) J ω))
      = P.withDensity fun ω ↦ ENNReal.ofReal
          (jumpDiffusionDensityProcess (-(θ * σ)) (fun x ↦ rexp (θ * x) - 1) Λ ν W N J T ω) := by
  have hX := h.jumpDiffusionProcess b σ
  have h1 : ∫ ω, rexp (θ * (b * T + σ * W T ω + compoundSum (N T) J ω)) ∂P
      = rexp (jumpDiffusionExponent b σ Λ ν θ * T) := by
    rw [← integral_exp_const_mul_jumpDiffusionIncrementLaw b σ Λ hθ]
    exact (hX.hasLaw T).integral_comp (f := fun x ↦ rexp (θ * x)) (by fun_prop)
  rw [Measure.tilted, h1]
  congr 1
  ext ω
  rw [jumpDiffusionDensityProcess_eq_exp (fun x ↦ by linarith [Real.exp_pos (θ * x)]),
    ← Real.exp_sub]
  congr 2
  simp only [add_sub_cancel, Real.log_exp, compoundSum, jumpDiffusionExponent, ← Finset.mul_sum]
  rw [integral_sub hθ (integrable_const 1), integral_const, probReal_univ, one_smul]
  ring

end JumpDiffusionDrivers

end MathFinLib
