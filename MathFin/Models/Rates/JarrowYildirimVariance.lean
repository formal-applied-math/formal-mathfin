/-
Copyright (c) 2026 Huishu Xue. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huishu Xue
-/
module

public import MathFin.Models.Rates.JarrowYildirim
public import MathFin.Models.Rates.JarrowYildirimDrift

/-!
# Gaussian inflation ratios and year-on-year caplets

Use one Wiener space at the payment horizon. Each account has a deterministic
log mean and a Wiener loading. The loading of the log index is the exchange
loading plus the nominal account loading minus the real account loading.
The log ratio therefore uses the difference of the two index loadings.
Tilting by the nominal discount changes the mean by a covariance term.

## Main definitions

* `jyAccount`: a terminal account with Gaussian log value.
* `HasJYLoadings`: the six integrated covariances for the index and account drivers.

## Main results

* `jyIndexTerminal_gaussian`: the exchange-rate definition reduces to one exponential.
* `jyYoyCaplet_price`: Black pricing for the ratio of two such index fixings.

## References

* [R. Jarrow and Y. Yildirim, Pricing inflation products][JarrowYildirim2003]
* [D. Brigo and F. Mercurio, *Interest Rate Models*][BrigoMercurio2006], §15.3

## Tags

Jarrow–Yildirim, year-on-year inflation, caplet, MSC 91G30, JEL E43
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathFin.WienerIntegralL2
open scoped NNReal InnerProductSpace

namespace MathFin.Inflation.JarrowYildirim

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q]
  {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B Q) (T : ℝ≥0)

local notation "Kern" => Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)))
local notation "W" => wienerIntegralLp B hB T

/-- A terminal account whose log is a deterministic mean plus a Wiener integral. -/
noncomputable def jyAccount (m : ℝ) (f : Kern) : Ω → ℝ :=
  fun ω ↦ Real.exp (m + W f ω)

omit [IsProbabilityMeasure Q] in
/-- The log loading and drift correction follow from the exchange-rate representation. -/
theorem jyIndexTerminal_gaussian (g n r : Kern) (I mₙ mᵣ : ℝ) :
    jyIndexTerminal hB T g I (jyAccount hB T mₙ n) (jyAccount hB T mᵣ r) =ᵐ[Q]
      fun ω ↦ I * Real.exp (mₙ - mᵣ - ⟪g, g⟫_ℝ / 2 + W (g + n - r) ω) := by
  rw [map_sub, map_add]
  filter_upwards [Lp.coeFn_sub (W g + W n) (W r), Lp.coeFn_add (W g) (W n)] with ω hs ha
  simp only [jyIndexTerminal, jyAccount, hs, Pi.sub_apply, ha, Pi.add_apply]
  rw [mul_assoc, mul_div_assoc, ← Real.exp_add, ← Real.exp_sub]
  congr 2
  ring

/-- Discounted value of a call on a log ratio with deterministic Wiener loading.
The covariance with the nominal log account enters with a minus sign. -/
theorem jyYoyCaplet_gaussian (m a K : ℝ) (n f : Kern) (hf : 0 < ‖f‖) (hK : 0 < K) :
    (∫ ω, max (Real.exp (a + W f ω) - K) 0 / jyAccount hB T m n ω ∂Q) =
      Real.exp (-m + ‖n‖ ^ 2 / 2) *
        blackCaplet (Real.exp (a - ⟪f, n⟫_ℝ + ‖f‖ ^ 2 / 2)) K ‖f‖ 1 1 := by
  let A := jyAccount hB T m n
  let Z := fun ω ↦ ⟪f, n⟫_ℝ / ‖f‖ + (1 / ‖f‖) * W f ω
  let F := Real.exp (a - ⟪f, n⟫_ℝ + ‖f‖ ^ 2 / 2)
  have hm : Measurable A := (measurable_const.add
    (Lp.stronglyMeasurable (W n)).measurable).exp
  have hp : ∀ ω, 0 < A ω := fun _ ↦ Real.exp_pos _
  have hP : (∫ ω, 1 / A ω ∂Q) = Real.exp (-m + ‖n‖ ^ 2 / 2) := by
    simpa only [A, jyAccount, one_div, ← Real.exp_neg, lp_two_norm_sq, one_mul, one_pow] using
      integral_exp_neg_add_mul_wienerIntegralLp hB T m 1 n
  have hZ : HasLaw Z (gaussianReal 0 1) (forwardMeasure Q A) := by
    have h := hasLaw_forwardMeasure_wienerIntegralLp_stopped hB T m 1 n f
      (⟪f, n⟫_ℝ / ‖f‖) (1 / ‖f‖) T
    rw [stoppedKernel_self, show ⟪f, n⟫_ℝ / ‖f‖ - 1 / ‖f‖ * 1 * ⟪f, n⟫_ℝ = 0 by ring,
      show (1 / ‖f‖) ^ 2 * ‖f‖ ^ 2 = 1 by field_simp] at h
    unfold A jyAccount
    simpa only [Z, Real.toNNReal_one, one_mul] using h
  have : IsProbabilityMeasure (forwardMeasure Q A) := hZ.isProbabilityMeasure_iff.2 inferInstance
  have hyp : BSCallHyp (forwardMeasure Q A) F K 0 ‖f‖ 1 Z :=
    ⟨⟨Real.exp_pos _, hf, one_pos, hZ⟩, hK⟩
  have he (ω : Ω) : bsTerminal F 0 ‖f‖ 1 (Z ω) = Real.exp (a + W f ω) := by
    unfold bsTerminal F Z
    rw [← Real.exp_add, Real.sqrt_one]
    congr 1
    field_simp
    ring
  have hb := black_futures_formula hyp 0
  simp only [he, neg_zero, zero_mul, Real.exp_zero, one_mul] at hb
  rw [← forwardMeasure_price (Q := Q) (fun ω ↦ max (Real.exp (a + W f ω) - K) 0)
    hm hp (hP.symm ▸ Real.exp_pos _), hP, hb]
  simp [blackCaplet, F]

/-- Exact discounted value of the positive part of the gross index ratio minus `K`.
Both fixings are expressed on the payment horizon. The earlier kernels should be
extended by zero after fixing. No joint index law or forward is assumed. -/
theorem jyYoyCaplet_price (g₁ n₁ r₁ g₂ n₂ r₂ : Kern) (I m₁ b₁ m₂ b₂ K : ℝ)
    (hI : 0 < I) (hK : 0 < K) (hf : 0 < ‖g₂ + n₂ - r₂ - (g₁ + n₁ - r₁)‖) :
    let A := jyAccount hB T m₂ n₂
    let X := jyIndexTerminal hB T g₁ I (jyAccount hB T m₁ n₁) (jyAccount hB T b₁ r₁)
    let Y := jyIndexTerminal hB T g₂ I A (jyAccount hB T b₂ r₂)
    let f := g₂ + n₂ - r₂ - (g₁ + n₁ - r₁)
    let a := m₂ - b₂ - ⟪g₂, g₂⟫_ℝ / 2 - (m₁ - b₁ - ⟪g₁, g₁⟫_ℝ / 2)
    (∫ ω, max (Y ω / X ω - K) 0 / A ω ∂Q) =
      Real.exp (-m₂ + ‖n₂‖ ^ 2 / 2) *
        blackCaplet (Real.exp (a - ⟪f, n₂⟫_ℝ + ‖f‖ ^ 2 / 2)) K ‖f‖ 1 1 := by
  intro A X Y f a
  rw [← jyYoyCaplet_gaussian hB T m₂ a K n₂ f hf hK]
  refine integral_congr_ae ?_
  filter_upwards [jyIndexTerminal_gaussian hB T g₁ n₁ r₁ I m₁ b₁,
    jyIndexTerminal_gaussian hB T g₂ n₂ r₂ I m₂ b₂,
    Lp.coeFn_sub (W (g₂ + n₂ - r₂)) (W (g₁ + n₁ - r₁))] with ω hx hy hw
  unfold X Y A f a
  rw [hx, hy, mul_div_mul_left _ _ hI.ne', ← Real.exp_sub, map_sub _ (g₂ + n₂ - r₂) (g₁ + n₁ - r₁),
    hw, Pi.sub_apply]
  ring_nf

/-- Covariances of the integrated index, nominal and real drivers with constant
volatilities and Hull–White loadings. The kernels need only realise this Gram matrix
at the payment horizon. This is weaker than a construction of the three SDEs. -/
structure HasJYLoadings (g n r : Kern) (ar an σI σr σn ρrI ρnI ρnr : ℝ) : Prop where
  /-- Variance of the exchange driver. -/
  index : ‖g‖ ^ 2 = ∫ _ in (0 : ℝ)..T, σI ^ 2
  /-- Variance of the integrated nominal rate. -/
  nominal : ‖n‖ ^ 2 = ∫ s in (0 : ℝ)..T, σn ^ 2 * vasicekBondB an (T - s) ^ 2
  /-- Variance of the integrated real rate. -/
  realRate : ‖r‖ ^ 2 = ∫ s in (0 : ℝ)..T, σr ^ 2 * vasicekBondB ar (T - s) ^ 2
  /-- Index and nominal covariance. -/
  indexNominal : ⟪g, n⟫_ℝ = ∫ s in (0 : ℝ)..T, ρnI * σI * σn * vasicekBondB an (T - s)
  /-- Index and real covariance. -/
  indexReal : ⟪g, r⟫_ℝ = ∫ s in (0 : ℝ)..T, ρrI * σI * σr * vasicekBondB ar (T - s)
  /-- Covariance of the two integrated rates. -/
  rates : ⟪n, r⟫_ℝ = ∫ s in (0 : ℝ)..T,
    ρnr * σn * σr * vasicekBondB an (T - s) * vasicekBondB ar (T - s)

variable {T} {g n r : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)))}
  {ar an σI σr σn ρrI ρnI ρnr : ℝ}

/-- The variance of the log-index loading is exactly the library's integrated variance. -/
theorem HasJYLoadings.variance (h : HasJYLoadings T g n r ar an σI σr σn ρrI ρnI ρnr) :
    ‖g + n - r‖ ^ 2 = jyVariance ar an σI σr σn ρrI ρnI ρnr T := by
  rw [norm_sub_sq_real, norm_add_sq_real, inner_add_left, h.index, h.nominal,
    h.realRate, h.indexNominal, h.indexReal, h.rates]
  simp only [mul_add, ← intervalIntegral.integral_const_mul]
  have hc (f : ℝ → ℝ) (hf : Continuous f) : IntervalIntegrable f volume 0 T :=
    hf.intervalIntegrable _ _
  unfold vasicekBondB
  repeat' first
    | rw [← intervalIntegral.integral_add (hc _ (by fun_prop)) (hc _ (by fun_prop))]
    | rw [← intervalIntegral.integral_sub (hc _ (by fun_prop)) (hc _ (by fun_prop))]
  apply intervalIntegral.integral_congr
  intro s _
  unfold jyVarIntegrand vasicekBondB
  ring

/-- Under the nominal forward measure the log-index shock keeps variance `jyVariance`
and its mean shifts by minus the covariance with the nominal log account. -/
theorem HasJYLoadings.forwardLaw (h : HasJYLoadings T g n r ar an σI σr σn ρrI ρnI ρnr)
    (m a : ℝ) :
    HasLaw (fun ω ↦ a + wienerIntegralLp B hB T (g + n - r) ω)
      (gaussianReal (a - ⟪g + n - r, n⟫_ℝ)
        (jyVariance ar an σI σr σn ρrI ρnI ρnr T).toNNReal)
      (forwardMeasure Q (jyAccount hB T m n)) := by
  have hl := hasLaw_forwardMeasure_wienerIntegralLp_stopped hB T m 1 n (g + n - r) a 1 T
  unfold jyAccount
  simpa only [stoppedKernel_self, one_mul, one_pow, h.variance] using hl

end MathFin.Inflation.JarrowYildirim
