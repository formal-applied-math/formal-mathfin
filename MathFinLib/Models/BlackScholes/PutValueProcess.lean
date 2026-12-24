/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.DeltaHedge
public import MathFinLib.Models.BlackScholes.PDE
public import MathFinLib.Models.BlackScholes.PutGreeks
public import MathFinLib.Models.Jumps.JumpDiffusionBrownian

/-!
# The Black–Scholes put value as a function of time and as a process

Two routes lead to the discounted put value being a fair game.  The first is analytic: in the
log-price `x`, the value `u(t,x)` of the put with `T - t` to run has continuous derivatives
`∂ₜu`, `∂ₓu`, `∂ₓₓu` before maturity and solves
`∂ₜu + (r - σ²/2) ∂ₓu + σ²/2 ∂ₓₓu - r u = 0` there.  At maturity the payoff has a kink and the
value only converges to it, which is all a verification theorem for the pricing equation
(`exists_martingale_discounted_of_pde`) asks.  The second is probabilistic: the value is the
conditional expectation of the discounted payoff, so the discounted value, ending at the
discounted payoff, is a martingale.  This file proves the equation, the limit and the second
route.

## Main results

* `MathFinLib.bsPutFormula_logPrice_pde`
* `MathFinLib.tendsto_bsPutFormula_payoff`
* `ProbabilityTheory.IsFilteredPreBrownian.martingale_discounted_bsPut`

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Theorem 5.7.6

## Tags

European put, pricing equation, martingale, Black–Scholes, MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace MathFinLib

/-- **The Black–Scholes put value converges to the put payoff at maturity**, at the strike
included: if `S → S' > 0` and the time to maturity `τ → 0⁺`, the value tends to `(K − S')⁺`. This is
`tendsto_bsCallFormula_payoff` through put–call parity. -/
theorem tendsto_bsPutFormula_payoff {α : Type*} {l : Filter α} {K r σ S' : ℝ} {S τ : α → ℝ}
    (hK : 0 < K) (hσ : 0 < σ) (hS' : 0 < S') (hS : Tendsto S l (𝓝 S'))
    (hτ : Tendsto τ l (𝓝[>] 0)) :
    Tendsto (fun a ↦ bsPutFormula K r σ (S a) (τ a)) l (𝓝 (max (K - S') 0)) := by
  have hE : Tendsto (fun a ↦ Real.exp (-(r * τ a))) l (𝓝 1) := by
    simpa [Function.comp_def] using
      ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-(r * x))).tendsto 0).comp
        (hτ.mono_right nhdsWithin_le_nhds)
  have h := ((tendsto_bsCallFormula_payoff (r := r) hK hσ hS' hS hτ).add
    (hE.const_mul K)).sub hS
  rw [mul_one, show max (S' - K) 0 + K - S' = max (K - S') 0 by
    rcases le_total S' K with h | h <;> simp [h]] at h
  refine h.congr fun a ↦ ?_
  linarith [bsPutFormula_eq_bsCallFormula K r σ (S a) (τ a)]

/-- **The put value in log-price is a `C^{1,2}` solution of the pricing equation before
maturity.** With `u(t,x)` the Black–Scholes put value at spot `eˣ` with `T - t` to run, there
are continuous `u_t`, `u_x`, `u_xx` on the times before `T`, the derivatives of `u`, with
`u_t + (r - σ²/2) u_x + σ²/2 u_xx - r u = 0`. -/
theorem bsPutFormula_logPrice_pde {K r σ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (T : ℝ) :
    let u : ℝ × ℝ → ℝ := fun p ↦ bsPutFormula K r σ (Real.exp p.2) (T - p.1)
    ∃ u_t u_x u_xx : ℝ × ℝ → ℝ,
      (∀ p : ℝ × ℝ, p.1 < T →
        HasDerivAt (fun t ↦ u (t, p.2)) (u_t p) p.1 ∧
        HasDerivAt (fun x ↦ u (p.1, x)) (u_x p) p.2 ∧
        HasDerivAt (fun x ↦ u_x (p.1, x)) (u_xx p) p.2 ∧
        u_t p + (r - σ ^ 2 / 2) * u_x p + σ ^ 2 / 2 * u_xx p - r * u p = 0) ∧
      ContinuousOn u {p | p.1 < T} ∧ ContinuousOn u_t {p | p.1 < T} ∧
      ContinuousOn u_x {p | p.1 < T} ∧ ContinuousOn u_xx {p | p.1 < T} := by
  intro u
  let S (p : ℝ × ℝ) : ℝ := Real.exp p.2
  let d₁ (p : ℝ × ℝ) : ℝ := bsd1 (S p) K r σ (T - p.1)
  let d₂ (p : ℝ × ℝ) : ℝ := bsd2 (S p) K r σ (T - p.1)
  let φ (p : ℝ × ℝ) : ℝ := gaussianPDFReal 0 1 (d₁ p)
  let u_t (p : ℝ × ℝ) : ℝ := -(σ * S p * φ p / (2 * Real.sqrt (T - p.1))
    - r * K * Real.exp (-(r * (T - p.1))) * Phi (-d₂ p))
  let u_x (p : ℝ × ℝ) : ℝ := (Phi (d₁ p) - 1) * S p
  let u_xx (p : ℝ × ℝ) : ℝ :=
    φ p / (S p * σ * Real.sqrt (T - p.1)) * S p * S p + (Phi (d₁ p) - 1) * S p
  have hS (p : ℝ × ℝ) : 0 < S p := Real.exp_pos _
  have hsqrt : ContinuousOn (fun p : ℝ × ℝ ↦ Real.sqrt (T - p.1)) {p | p.1 < T} := by fun_prop
  have hsqrt0 : ∀ p ∈ {p : ℝ × ℝ | p.1 < T}, Real.sqrt (T - p.1) ≠ 0 :=
    fun p hp ↦ (Real.sqrt_pos.mpr (sub_pos.mpr hp)).ne'
  have hSc : Continuous S := by fun_prop
  have hd₁c : ContinuousOn d₁ {p | p.1 < T} := by
    refine ContinuousOn.div (ContinuousOn.add ?_ (by fun_prop))
      (continuousOn_const.mul hsqrt) fun p hp ↦ mul_ne_zero hσ.ne' (hsqrt0 p hp)
    exact (hSc.div_const K).continuousOn.log fun p _ ↦ (div_pos (hS p) hK).ne'
  have hd₂c : ContinuousOn d₂ {p | p.1 < T} := hd₁c.sub (continuousOn_const.mul hsqrt)
  have hφc : ContinuousOn φ {p | p.1 < T} :=
    (continuous_gaussianPDFReal 0 1).comp_continuousOn hd₁c
  have hΦ₁ : ContinuousOn (fun p ↦ Phi (d₁ p)) {p | p.1 < T} := continuous_Phi.comp_continuousOn
    hd₁c
  have hΦ₂ : ContinuousOn (fun p ↦ Phi (-d₂ p)) {p | p.1 < T} :=
    continuous_Phi.comp_continuousOn hd₂c.neg
  have hexp : ContinuousOn (fun p : ℝ × ℝ ↦ Real.exp (-(r * (T - p.1)))) {p | p.1 < T} := by
    fun_prop
  have hu_x : ContinuousOn u_x {p | p.1 < T} := (hΦ₁.sub continuousOn_const).mul hSc.continuousOn
  refine ⟨u_t, u_x, u_xx, fun p hp ↦ ?_, ?_, ?_, hu_x, ?_⟩
  · have hτ : 0 < T - p.1 := sub_pos.mpr hp
    have hsq : Real.sqrt (T - p.1) ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact HasDerivAt.comp_const_sub T p.1
        (hasDerivAt_bsPutFormula_tau (r := r) hK hσ (hS p) hτ)
    · exact (hasDerivAt_bsPutFormula_S (r := r) hK hσ (hS p) hτ).comp p.2 (Real.hasDerivAt_exp p.2)
    · exact (((hasDerivAt_Phi_bsd1_S (r := r) hK hσ (hS p) hτ).comp p.2
        (Real.hasDerivAt_exp p.2)).sub_const 1).mul (Real.hasDerivAt_exp p.2)
    · have hΦ := Phi_add_Phi_neg (d₁ p)
      have := (hS p).ne'
      have := hσ.ne'
      change u_t p + (r - σ ^ 2 / 2) * u_x p + σ ^ 2 / 2 * u_xx p
        - r * bsPutFormula K r σ (S p) (T - p.1) = 0
      rw [bsPutFormula, show bsd1 (S p) K r σ (T - p.1) = d₁ p from rfl,
        show bsd2 (S p) K r σ (T - p.1) = d₂ p from rfl,
        show Phi (-d₁ p) = 1 - Phi (d₁ p) by linarith]
      simp only [u_t, u_x, u_xx]
      field_simp
      ring
  · refine ContinuousOn.congr (f := fun p ↦ K * Real.exp (-(r * (T - p.1))) * Phi (-d₂ p)
      - S p * Phi (-d₁ p)) ?_ fun p _ ↦ rfl
    exact ((continuousOn_const.mul hexp).mul hΦ₂).sub
      (hSc.continuousOn.mul (continuous_Phi.comp_continuousOn hd₁c.neg))
  · exact (((continuousOn_const.mul hSc.continuousOn).mul hφc |>.div
      (continuousOn_const.mul hsqrt) fun p hp ↦ mul_ne_zero two_ne_zero (hsqrt0 p hp)).sub
      ((continuousOn_const.mul hexp).mul hΦ₂)).neg
  · exact (((hφc.div ((hSc.continuousOn.mul continuousOn_const).mul hsqrt) fun p hp ↦
      mul_ne_zero (mul_ne_zero (hS p).ne' hσ.ne') (hsqrt0 p hp)).mul hSc.continuousOn).mul
      hSc.continuousOn).add hu_x

end MathFinLib

namespace ProbabilityTheory.IsFilteredPreBrownian

open MathFinLib

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {B : ℝ≥0 → Ω → ℝ}

/-- **The discounted put value is a martingale up to maturity.** Before `T` it is `e^{-rt}` times
the Black–Scholes put value at the current price and the remaining time, and from `T` on it is
the discounted payoff. It is the conditional expectation of the discounted payoff
(`condExp_put_eq_bsPut`). -/
theorem martingale_discounted_bsPut (hB : IsFilteredPreBrownian B 𝓕 P) {r σ S₀ K : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hσ : 0 < σ) (T : ℝ≥0) :
    Martingale (fun t ω ↦ if t < T then Real.exp (-(r * t))
        * bsPutFormula K r σ (S₀ * Real.exp ((r - σ ^ 2 / 2) * t + σ * B t ω)) (T - t : ℝ≥0)
      else Real.exp (-(r * T))
        * max (K - S₀ * Real.exp ((r - σ ^ 2 / 2) * T + σ * B T ω)) 0) 𝓕 P := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  set g : Ω → ℝ := fun ω ↦ Real.exp (-(r * T))
    * max (K - S₀ * Real.exp ((r - σ ^ 2 / 2) * T + σ * B T ω)) 0 with hg
  have hBm (t : ℝ≥0) : Measurable[𝓕 t] (B t) := (hB.stronglyAdapted t).measurable
  have hgm (t : ℝ≥0) (ht : T ≤ t) : StronglyMeasurable[𝓕 t] g := by
    have := (hBm T).mono (𝓕.mono ht) le_rfl
    exact (by fun_prop : Measurable[𝓕 t] g).stronglyMeasurable
  have hgi : Integrable g P := by
    refine .of_bound ((hgm T le_rfl).mono (𝓕.le T)).aestronglyMeasurable
      (Real.exp (-(r * T)) * K) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (le_max_right _ _))]
    refine mul_le_mul_of_nonneg_left (max_le ?_ hK.le) (Real.exp_pos _).le
    exact sub_le_self _ (mul_pos hS₀ (Real.exp_pos _)).le
  set N : ℝ≥0 → Ω → ℝ := fun t ω ↦ if t < T then Real.exp (-(r * t))
      * bsPutFormula K r σ (S₀ * Real.exp ((r - σ ^ 2 / 2) * t + σ * B t ω)) (T - t : ℝ≥0)
    else g ω with hN
  change Martingale N 𝓕 P
  have hNm : StronglyAdapted 𝓕 N := fun t ↦ by
    by_cases ht : t < T
    · have := hBm t
      have := continuous_Phi.measurable
      simp only [hN, ite_eq_left ht, bsPutFormula, bsd2, bsd1]
      exact (by fun_prop : Measurable[𝓕 t] _).stronglyMeasurable
    · simpa only [hN, ite_eq_right ht] using hgm t (not_lt.mp ht)
  have hNg (t : ℝ≥0) : P[g | 𝓕 t] =ᵐ[P] N t := by
    by_cases ht : t < T
    · have he : g = Real.exp (-(r * t)) • fun ω ↦ Real.exp (-r * (T - t : ℝ≥0))
          * max (K - S₀ * Real.exp ((r - σ ^ 2 / 2) * T + σ * B T ω)) 0 := by
        funext ω
        rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Real.exp_add, NNReal.coe_sub ht.le]
        simp only [hg]
        ring_nf
      rw [he]
      filter_upwards [condExp_smul (μ := P) (Real.exp (-(r * t)))
        (fun ω ↦ Real.exp (-r * (T - t : ℝ≥0))
          * max (K - S₀ * Real.exp ((r - σ ^ 2 / 2) * T + σ * B T ω)) 0) (𝓕 t),
        hB.condExp_put_eq_bsPut (r := r) hS₀ hK hσ ht] with ω h1 h2
      rw [h1, Pi.smul_apply, h2, smul_eq_mul]
      simp only [hN, ite_eq_left ht, bsPutFormula, neg_mul]
    · rw [condExp_of_stronglyMeasurable (𝓕.le t) (hgm t (not_lt.mp ht)) hgi]
      exact .of_forall fun ω ↦ by simp only [hN, ite_eq_right ht]
  refine ⟨hNm, fun s t hst ↦ ?_⟩
  exact (condExp_congr_ae (hNg t).symm).trans
    ((condExp_condExp_of_le (𝓕.mono hst) (𝓕.le t)).trans (hNg s))

end ProbabilityTheory.IsFilteredPreBrownian
