/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.Rates.CMSContract
public import Mathlib.Probability.Moments.Variance

/-!
# The CMS convexity adjustment under the payment-date forward measure

A constant-maturity swap rate `S`, fixed at `T₀` and paid at `Tₚ > T₀`, is worth
`P(0, Tₚ) · 𝔼^{Tₚ}[S]` under the `Tₚ`-forward measure, while the annuity measure `Qᴬ` of the swap
(`Models/Rates/CMSContract.lean`) has `𝔼^A[S] = S₀`, today's par rate
(`SwapModel.integral_swapRate`). The **convexity adjustment** is the gap `𝔼^{Tₚ}[S] − S₀`.

* **One measure, two numéraires.** The payment-date measure at the fixing date `payDateMeasure`
  is the numéraire measure of the bond `P(T₀, Tₚ)` against the money market `1/D(T₀)`; the annuity
  measure is that of `A(T₀)`. By `changeOfNumeraire_numeraireMeasure` (`Pricing/Numeraire.lean`),
  `P(0, Tₚ) · 𝔼^{P}[Y] = A(0) · 𝔼^{A}[Y · P(T₀, Tₚ)/A(T₀)]` for every `Y`
  (`SwapModel.integral_payDateMeasure`).
* **It is the forward measure.** For an `𝓕 T₀`-measurable payoff, the tower property
  `𝔼[D(Tₚ) Y] = 𝔼[D(T₀) P(T₀, Tₚ) Y]` makes `payDateMeasure` agree with the library's
  `T`-forward measure `forwardMeasure Q (1/D(Tₚ))` (`integral_payDateMeasure_eq_forwardMeasure`).
* **The adjustment is a covariance** (`SwapModel.cms_adjustment_eq_covariance`): with
  `R = P(T₀, Tₚ)/A(T₀)`, the annuity-measure mean of `R` is `P(0, Tₚ)/A(0)`, and
  `𝔼^{Tₚ}[S] − S₀ = (A(0)/P(0, Tₚ)) · Cov^A(S, R)`.
* **The linear terminal swap-rate model** (`SwapModel.cms_adjustment_linear`): if `R = a + β S`
  (Hagan's linear TSR model, a hypothesis, not derived from a term-structure model), then
  `𝔼^{Tₚ}[S] − S₀ = (A(0) β / P(0, Tₚ)) · Var^A(S)`, nonnegative for `β ≥ 0`
  (`SwapModel.cms_adjustment_linear_nonneg`).

## Main definitions

* `payDateMeasure`: the numéraire measure of the bond `P(T₀, Tₚ)` at the fixing date.

## Main results

* `SwapModel.integral_payDateMeasure`, `integral_payDateMeasure_eq_forwardMeasure`,
  `SwapModel.cms_adjustment_eq_covariance`, `SwapModel.cms_adjustment_linear`,
  `SwapModel.cms_adjustment_linear_nonneg`.

## Scope

No term-structure model is asserted: the swap rate is the observed underlying of a `SwapModel`,
the `Tₚ`-bond a `HasBondPrice`. The closed form of the adjustment is under the linear terminal
swap-rate relation `P(T₀, Tₚ)/A(T₀) = a + β S` taken as a hypothesis; it is not derived from
Hull–White or any other curve model, and `β`, `a` are not identified.

## References

* [P. S. Hagan, *Convexity conundrums: pricing CMS swaps, caps, and floors*][Hagan2003]
* [P. Bilokon, *The Contract Is Not the Model*][Bilokon2026]
* [D. Brigo and F. Mercurio, *Interest Rate Models --- Theory and Practice*][BrigoMercurio2006],
  section 13.8
* [H. Geman, N. El Karoui and J.-C. Rochet, *Changes of numéraire, changes of probability measure
  and option pricing*][GemanElKarouiRochet1995]

## Tags

CMS convexity adjustment, constant maturity swap, forward measure, annuity measure, change of
numéraire, linear terminal swap rate model, MSC 91G30, JEL G12, JEL E43
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MathFinLib.Contracts

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q]
  {𝓕 : Filtration ℝ≥0 mΩ} {D : ℝ≥0 → Ω → ℝ} {X : ι → ℝ≥0 → Ω → ℝ} {σ : ι} {b : ℕ → ι}
  {T : ℕ → ℝ≥0} {n : ℕ} {δ : ℝ}

/-- **The payment-date measure at the fixing date**: the numéraire measure of the bond `P(T₀, Tₚ)`
(the underlying `bp`) against the money market `1/D(T₀)`, normalised by `P(0, Tₚ)`. -/
noncomputable def payDateMeasure (Q : Measure Ω) (D : ℝ≥0 → Ω → ℝ) (X : ι → ℝ≥0 → Ω → ℝ)
    (bp : ι) (T₀ Tₚ : ℝ≥0) : Measure Ω :=
  numeraireMeasure Q (fun ω ↦ (D T₀ ω)⁻¹) (X bp T₀) 1 (zeroCurve Q D Tₚ)

/-- **The payment-date measure is the forward measure** on `𝓕 T₀`-measurable payoffs: for a bond
`P(T₀, Tₚ)` of a stochastic discount factor with `D Tₚ` positive and measurable, an `𝓕 T₀`-
measurable `Y` with `D Tₚ · Y` integrable has the same expectation under `payDateMeasure` and under
the `Tₚ`-forward measure `forwardMeasure Q (1/D Tₚ)`. Both are `P(0, Tₚ)⁻¹ 𝔼[D Tₚ · Y]`, by the
tower property `HasBondPrice.integral_discount_mul`. -/
theorem integral_payDateMeasure_eq_forwardMeasure {bp : ι} {T₀ Tₚ : ℝ≥0}
    (hbp : HasBondPrice Q 𝓕 D X bp T₀ Tₚ) (hDm : Measurable (D T₀)) (hDpm : Measurable (D Tₚ))
    (hDp : ∀ ω, 0 < D Tₚ ω) (hbpm : Measurable (X bp T₀)) (hbpp : ∀ ω, 0 < X bp T₀ ω)
    {Y : Ω → ℝ} (hY : StronglyMeasurable[𝓕 T₀] Y) (hint : Integrable (fun ω ↦ D Tₚ ω * Y ω) Q) :
    ∫ ω, Y ω ∂(payDateMeasure Q D X bp T₀ Tₚ)
      = ∫ ω, Y ω ∂(forwardMeasure Q fun ω ↦ 1 / D Tₚ ω) := by
  obtain ⟨hP0, hfwd⟩ := integral_discount_mul_eq_forward (Q := Q) hDp hDpm hbp.integrable_D Y
  have hpay : zeroCurve Q D Tₚ * ∫ ω, Y ω * X bp T₀ ω / X bp T₀ ω ∂(payDateMeasure Q D X bp T₀ Tₚ)
      = 1 * ∫ ω, Y ω * X bp T₀ ω / (D T₀ ω)⁻¹ ∂Q :=
    changeOfNumeraire (Q := Q) (BT := fun ω ↦ (D T₀ ω)⁻¹) (NT := X bp T₀) (B0 := 1)
      (N0 := zeroCurve Q D Tₚ) (fun ω ↦ Y ω * X bp T₀ ω) hbpm hDm.inv hbpp
      (fun ω ↦ inv_pos.2 (hbp.D_pos ω)) zero_le_one hP0
  have e1 : ∫ ω, Y ω * X bp T₀ ω / X bp T₀ ω ∂(payDateMeasure Q D X bp T₀ Tₚ)
      = ∫ ω, Y ω ∂(payDateMeasure Q D X bp T₀ Tₚ) :=
    integral_congr_ae (ae_of_all _ fun ω ↦ mul_div_cancel_right₀ _ (hbpp ω).ne')
  have e2 : ∫ ω, Y ω * X bp T₀ ω / (D T₀ ω)⁻¹ ∂Q = ∫ ω, D T₀ ω * X bp T₀ ω * Y ω ∂Q :=
    integral_congr_ae (ae_of_all _ fun ω ↦ by simp only [div_inv_eq_mul]; ring)
  rw [e1, e2, one_mul, ← hbp.integral_discount_mul hY hint, ← hfwd] at hpay
  exact mul_left_cancel₀ hP0.ne' hpay

variable {bp : ι} {Tₚ : ℝ≥0}

/-- **Two numéraire measures of a swap model.** In a swap model, with `P(T₀, Tₚ)` a positive
measurable bond price of the same stochastic discount factor and `P(0, Tₚ) > 0`, for every `Y`,
`P(0, Tₚ) · 𝔼^{P}[Y] = A(0) · 𝔼^A[Y · P(T₀, Tₚ)/A(T₀)]`: the density of the payment-date measure
against the annuity measure is `P(T₀, Tₚ) A(0)/(A(T₀) P(0, Tₚ))`
(`changeOfNumeraire_numeraireMeasure`). -/
theorem SwapModel.integral_payDateMeasure (h : SwapModel Q 𝓕 D X σ b T n δ)
    (hbpm : Measurable (X bp (T 0))) (hbpp : ∀ ω, 0 < X bp (T 0) ω)
    (hP0 : 0 < zeroCurve Q D Tₚ) (Y : Ω → ℝ) :
    zeroCurve Q D Tₚ * ∫ ω, Y ω ∂(payDateMeasure Q D X bp (T 0) Tₚ)
      = annuity δ (fun i ↦ zeroCurve Q D (T i)) (Finset.Icc 1 n)
        * ∫ ω, Y ω * X bp (T 0) ω / CMS.annuityRandom δ (swapCurve X b (T 0)) (Finset.Icc 1 n) ω
          ∂(swapAnnuityMeasure Q D X b T n δ) := by
  have h1 : zeroCurve Q D Tₚ * ∫ ω, Y ω * X bp (T 0) ω / X bp (T 0) ω
        ∂(payDateMeasure Q D X bp (T 0) Tₚ)
      = annuity δ (fun i ↦ zeroCurve Q D (T i)) (Finset.Icc 1 n)
        * ∫ ω, Y ω * X bp (T 0) ω / CMS.annuityRandom δ (swapCurve X b (T 0)) (Finset.Icc 1 n) ω
          ∂(swapAnnuityMeasure Q D X b T n δ) :=
    changeOfNumeraire_numeraireMeasure (Q := Q) (BT := fun ω ↦ (D (T 0) ω)⁻¹)
      (N₁T := CMS.annuityRandom δ (swapCurve X b (T 0)) (Finset.Icc 1 n)) (N₂T := X bp (T 0))
      (B0 := 1) (N₁0 := annuity δ (fun i ↦ zeroCurve Q D (T i)) (Finset.Icc 1 n))
      (N₂0 := zeroCurve Q D Tₚ) (fun ω ↦ Y ω * X bp (T 0) ω) h.D_meas.inv h.annuity_meas hbpm
      (fun ω ↦ inv_pos.2 (h.D_pos ω)) h.annuity_pos hbpp zero_le_one h.annuity0_pos hP0
  have e1 : ∫ ω, Y ω * X bp (T 0) ω / X bp (T 0) ω ∂(payDateMeasure Q D X bp (T 0) Tₚ)
      = ∫ ω, Y ω ∂(payDateMeasure Q D X bp (T 0) Tₚ) :=
    integral_congr_ae (ae_of_all _ fun ω ↦ mul_div_cancel_right₀ _ (hbpp ω).ne')
  rw [e1] at h1
  exact h1

/-- **The annuity-measure mean of the bond-to-annuity ratio** `R = P(T₀, Tₚ)/A(T₀)`:
`A(0) · 𝔼^A[R] = P(0, Tₚ)`. The annuity measure prices the annuity-settled payoff `R · A(T₀)`
(`SwapModel.annuity0_mul_integral`), which is the bond `P(T₀, Tₚ)`, worth `P(0, Tₚ)` by the tower
property. -/
theorem SwapModel.annuity0_mul_integral_ratio (h : SwapModel Q 𝓕 D X σ b T n δ)
    (hbp : HasBondPrice Q 𝓕 D X bp (T 0) Tₚ) :
    annuity δ (fun i ↦ zeroCurve Q D (T i)) (Finset.Icc 1 n)
        * ∫ ω, X bp (T 0) ω / CMS.annuityRandom δ (swapCurve X b (T 0)) (Finset.Icc 1 n) ω
          ∂(swapAnnuityMeasure Q D X b T n δ)
      = zeroCurve Q D Tₚ := by
  rw [h.annuity0_mul_integral]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun ω ↦ ?_)) hbp.integral_discount
  beta_reduce
  rw [div_mul_cancel₀ _ (h.annuity_pos ω).ne']

/-- **The CMS convexity adjustment is a covariance under the annuity measure.** In a swap model
with a `Tₚ`-bond `P(T₀, Tₚ)` of the same discount factor (positive, measurable, `D Tₚ` positive and
measurable), and the swap rate `S` `𝓕 T₀`-measurable with `D Tₚ · S` integrable, the expected
swap rate under the `Tₚ`-forward measure exceeds today's par rate `S₀` by
`(A(0)/P(0, Tₚ)) · Cov^A(S, R)`, with `R = P(T₀, Tₚ)/A(T₀)` and `Cov^A` the covariance under the
annuity measure written as `𝔼^A[S R] − 𝔼^A[S] 𝔼^A[R]`. -/
theorem SwapModel.cms_adjustment_eq_covariance (h : SwapModel Q 𝓕 D X σ b T n δ)
    (hbp : HasBondPrice Q 𝓕 D X bp (T 0) Tₚ) (hDpm : Measurable (D Tₚ))
    (hDp : ∀ ω, 0 < D Tₚ ω) (hbpm : Measurable (X bp (T 0))) (hbpp : ∀ ω, 0 < X bp (T 0) ω)
    (hS : StronglyMeasurable[𝓕 (T 0)] (X σ (T 0)))
    (hint : Integrable (fun ω ↦ D Tₚ ω * X σ (T 0) ω) Q) :
    ∫ ω, X σ (T 0) ω ∂(forwardMeasure Q fun ω ↦ 1 / D Tₚ ω)
        - parSwapRate (zeroCurve Q D (T 0)) (zeroCurve Q D (T n))
          (annuity δ (fun i ↦ zeroCurve Q D (T i)) (Finset.Icc 1 n))
      = annuity δ (fun i ↦ zeroCurve Q D (T i)) (Finset.Icc 1 n) / zeroCurve Q D Tₚ
        * (∫ ω, X σ (T 0) ω * (X bp (T 0) ω
              / CMS.annuityRandom δ (swapCurve X b (T 0)) (Finset.Icc 1 n) ω)
            ∂(swapAnnuityMeasure Q D X b T n δ)
          - (∫ ω, X σ (T 0) ω ∂(swapAnnuityMeasure Q D X b T n δ))
            * ∫ ω, X bp (T 0) ω
                / CMS.annuityRandom δ (swapCurve X b (T 0)) (Finset.Icc 1 n) ω
              ∂(swapAnnuityMeasure Q D X b T n δ)) := by
  have hP0 : 0 < zeroCurve Q D Tₚ :=
    (integral_discount_mul_eq_forward (Q := Q) hDp hDpm hbp.integrable_D (fun _ ↦ 1)).1
  have k1 := h.integral_payDateMeasure hbpm hbpp hP0 (X σ (T 0))
  have k2 := h.annuity0_mul_integral_ratio hbp
  rw [integral_payDateMeasure_eq_forwardMeasure hbp h.D_meas hDpm hDp hbpm hbpp hS hint] at k1
  simp_rw [mul_div_assoc] at k1
  rw [← h.integral_swapRate]
  refine mul_left_cancel₀ hP0.ne' ?_
  rw [show ∀ c : ℝ, zeroCurve Q D Tₚ * (annuity δ (fun i ↦ zeroCurve Q D (T i))
      (Finset.Icc 1 n) / zeroCurve Q D Tₚ * c)
      = annuity δ (fun i ↦ zeroCurve Q D (T i)) (Finset.Icc 1 n) * c from fun c ↦ by
    field_simp]
  linear_combination k1 + (∫ ω, X σ (T 0) ω ∂(swapAnnuityMeasure Q D X b T n δ)) * k2

/-- **The CMS convexity adjustment in the linear terminal swap-rate model.** In the setting of
`SwapModel.cms_adjustment_eq_covariance`, suppose the bond-to-annuity ratio is affine in the swap
rate under the annuity measure, `P(T₀, Tₚ)/A(T₀) = a + β S` almost surely (the linear TSR model of
Hagan, a hypothesis, not derived from a term-structure model), and `S` is square-integrable under
the annuity measure. Then
`𝔼^{Tₚ}[S] − S₀ = (A(0) β / P(0, Tₚ)) · Var^A(S)`. -/
theorem SwapModel.cms_adjustment_linear (h : SwapModel Q 𝓕 D X σ b T n δ)
    (hbp : HasBondPrice Q 𝓕 D X bp (T 0) Tₚ) (hDpm : Measurable (D Tₚ))
    (hDp : ∀ ω, 0 < D Tₚ ω) (hbpm : Measurable (X bp (T 0))) (hbpp : ∀ ω, 0 < X bp (T 0) ω)
    (hS : StronglyMeasurable[𝓕 (T 0)] (X σ (T 0)))
    (hint : Integrable (fun ω ↦ D Tₚ ω * X σ (T 0) ω) Q) {a β : ℝ}
    (hlin : (fun ω ↦ X bp (T 0) ω
        / CMS.annuityRandom δ (swapCurve X b (T 0)) (Finset.Icc 1 n) ω)
      =ᵐ[swapAnnuityMeasure Q D X b T n δ] fun ω ↦ a + β * X σ (T 0) ω)
    (hS2 : MemLp (X σ (T 0)) 2 (swapAnnuityMeasure Q D X b T n δ)) :
    ∫ ω, X σ (T 0) ω ∂(forwardMeasure Q fun ω ↦ 1 / D Tₚ ω)
        - parSwapRate (zeroCurve Q D (T 0)) (zeroCurve Q D (T n))
          (annuity δ (fun i ↦ zeroCurve Q D (T i)) (Finset.Icc 1 n))
      = annuity δ (fun i ↦ zeroCurve Q D (T i)) (Finset.Icc 1 n) * β / zeroCurve Q D Tₚ
        * variance (X σ (T 0)) (swapAnnuityMeasure Q D X b T n δ) := by
  have := h.isProbabilityMeasure
  rw [h.cms_adjustment_eq_covariance hbp hDpm hDp hbpm hbpp hS hint]
  set μ := swapAnnuityMeasure Q D X b T n δ
  have hS1 : Integrable (X σ (T 0)) μ := hS2.integrable one_le_two
  have hSq : Integrable (fun ω ↦ X σ (T 0) ω ^ 2) μ := hS2.integrable_sq
  have eR : ∫ ω, X bp (T 0) ω
        / CMS.annuityRandom δ (swapCurve X b (T 0)) (Finset.Icc 1 n) ω ∂μ
      = a + β * ∫ ω, X σ (T 0) ω ∂μ := by
    rw [integral_congr_ae hlin, integral_add (integrable_const a) (hS1.const_mul β),
      integral_const_mul]
    simp
  have eSR : ∫ ω, X σ (T 0) ω * (X bp (T 0) ω
        / CMS.annuityRandom δ (swapCurve X b (T 0)) (Finset.Icc 1 n) ω) ∂μ
      = a * ∫ ω, X σ (T 0) ω ∂μ + β * ∫ ω, X σ (T 0) ω ^ 2 ∂μ := by
    have : ∀ᵐ ω ∂μ, X σ (T 0) ω * (X bp (T 0) ω
        / CMS.annuityRandom δ (swapCurve X b (T 0)) (Finset.Icc 1 n) ω)
        = a * X σ (T 0) ω + β * X σ (T 0) ω ^ 2 := by
      filter_upwards [hlin] with ω hω
      rw [hω]
      ring
    rw [integral_congr_ae this, integral_add (hS1.const_mul a) (hSq.const_mul β),
      integral_const_mul, integral_const_mul]
  have hv : variance (X σ (T 0)) μ
      = ∫ ω, X σ (T 0) ω ^ 2 ∂μ - (∫ ω, X σ (T 0) ω ∂μ) ^ 2 := variance_eq_sub hS2
  rw [eR, eSR, hv]
  ring

/-- In the linear terminal swap-rate model with `β ≥ 0` the CMS convexity adjustment is
nonnegative: the expected swap rate under the `Tₚ`-forward measure is at least today's par rate. -/
theorem SwapModel.cms_adjustment_linear_nonneg (h : SwapModel Q 𝓕 D X σ b T n δ)
    (hbp : HasBondPrice Q 𝓕 D X bp (T 0) Tₚ) (hDpm : Measurable (D Tₚ))
    (hDp : ∀ ω, 0 < D Tₚ ω) (hbpm : Measurable (X bp (T 0))) (hbpp : ∀ ω, 0 < X bp (T 0) ω)
    (hS : StronglyMeasurable[𝓕 (T 0)] (X σ (T 0)))
    (hint : Integrable (fun ω ↦ D Tₚ ω * X σ (T 0) ω) Q) {a β : ℝ} (hβ : 0 ≤ β)
    (hlin : (fun ω ↦ X bp (T 0) ω
        / CMS.annuityRandom δ (swapCurve X b (T 0)) (Finset.Icc 1 n) ω)
      =ᵐ[swapAnnuityMeasure Q D X b T n δ] fun ω ↦ a + β * X σ (T 0) ω)
    (hS2 : MemLp (X σ (T 0)) 2 (swapAnnuityMeasure Q D X b T n δ)) :
    parSwapRate (zeroCurve Q D (T 0)) (zeroCurve Q D (T n))
        (annuity δ (fun i ↦ zeroCurve Q D (T i)) (Finset.Icc 1 n))
      ≤ ∫ ω, X σ (T 0) ω ∂(forwardMeasure Q fun ω ↦ 1 / D Tₚ ω) := by
  have hP0 : 0 < zeroCurve Q D Tₚ :=
    (integral_discount_mul_eq_forward (Q := Q) hDp hDpm hbp.integrable_D (fun _ ↦ 1)).1
  rw [← sub_nonneg, h.cms_adjustment_linear hbp hDpm hDp hbpm hbpp hS hint hlin hS2]
  exact mul_nonneg (div_nonneg (mul_nonneg h.annuity0_pos.le hβ) hP0.le) (variance_nonneg _ _)

end MathFinLib.Contracts
