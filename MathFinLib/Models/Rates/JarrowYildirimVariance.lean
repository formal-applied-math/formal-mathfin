/-
Copyright (c) 2026 Huishu Xue. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huishu Xue
-/
module

public import Mathlib.Analysis.Matrix.Order
public import MathFinLib.Probability.Brownian.Ito.Filtered.CorrelatedNoise
public import MathFinLib.Probability.Brownian.Wiener.WienerIntegralIndep
public import MathFinLib.Models.Rates.GaussianShortRateSDE
public import MathFinLib.Models.Rates.HJMDriftCondition
public import MathFinLib.Probability.Brownian.Ito.ItoFormulaUnrestrictedLocMart
public import MathFinLib.Models.Rates.JarrowYildirim
public import MathFinLib.Models.Rates.JarrowYildirimDrift
public import MathFinLib.Probability.Brownian.Wiener.WienerIntegralFiltration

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
* `jyMix`: correlation-factor columns acting on three orthogonal Wiener channels.
* `jyPathIndex`: the exchange exponential times the account ratio.
* `JYChannel` and `JYDrivers`: correlated drivers represented by Wiener isometries.
* `jyNoise`, `jyClock`, `jySlot` and `jyPacked`: rotations and scalar time changes.

## Main results

* `jyIndexTerminal_gaussian`: the exchange-rate definition reduces to one exponential.
* `jyYoyCaplet_price`: Black pricing for the ratio of two such index fixings.
* `HasJYLoadings.zcCaplet`: the zero-coupon call with integrated variance.
* `jyForward_martingale`: the forward price is a conditional expectation.
* `jyIndexTerminal_condExp`: the forward identity in the natural Wiener filtration.
* `exists_jyLoadings`: derive all six covariances from a correlation factor.
* `jyBondRatio_gaussian`: the two-date bond ratio under the exchange tilt.
* `jyPath_equations`: the joint path equations with logarithmic index dynamics.
* `jyAccount_integral`: identify the integrated SDE solution with its Gaussian kernel.
* `JYDrivers.zcCaplet` and `JYDrivers.yoyCaplet`: price options on the pathwise index.
* `jyDrivers_of_independent`: build the model drivers from independent Brownian paths.

## References

* [R. Jarrow and Y. Yildirim, Pricing inflation products][JarrowYildirim2003]
* [D. Brigo and F. Mercurio, *Interest Rate Models*][BrigoMercurio2006], §15.3

## Tags

Jarrow–Yildirim, year-on-year inflation, caplet, MSC 91G30, JEL E43
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathFinLib.WienerIntegralL2
open scoped NNReal InnerProductSpace

namespace MathFinLib.Inflation.JarrowYildirim

section Gaussian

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

/-- The zero-coupon index call with Gaussian accounts. Its Black forward is the
starting index times the ratio of the real and nominal discount factors. -/
theorem HasJYLoadings.zcCaplet (h : HasJYLoadings T g n r ar an σI σr σn ρrI ρnI ρnr)
    (I mₙ mᵣ K : ℝ) (hI : 0 < I) (hK : 0 < K)
    (hv : 0 < jyVariance ar an σI σr σn ρrI ρnI ρnr T) :
    (∫ ω, max (jyIndexTerminal hB T g I (jyAccount hB T mₙ n)
      (jyAccount hB T mᵣ r) ω - K) 0 / jyAccount hB T mₙ n ω ∂Q) =
      Real.exp (-mₙ + ‖n‖ ^ 2 / 2) *
        blackCaplet (I * Real.exp (-mᵣ + ‖r‖ ^ 2 / 2 - ⟪g, r⟫_ℝ) /
          Real.exp (-mₙ + ‖n‖ ^ 2 / 2)) K
          (Real.sqrt (jyVariance ar an σI σr σn ρrI ρnI ρnr T)) 1 1 := by
  rw [← h.variance] at hv ⊢
  rw [Real.sqrt_sq (norm_nonneg _)]
  have hf : 0 < ‖g + n - r‖ := lt_of_le_of_ne (norm_nonneg _) (by
    intro he
    rw [← he] at hv
    norm_num at hv)
  refine Eq.trans ?_ ((jyYoyCaplet_gaussian hB T mₙ
    (Real.log I + (mₙ - mᵣ - ⟪g, g⟫_ℝ / 2)) K n (g + n - r) hf hK).trans ?_)
  · apply integral_congr_ae
    filter_upwards [jyIndexTerminal_gaussian hB T g n r I mₙ mᵣ] with ω hw
    rw [hw, add_assoc (Real.log I), Real.exp_add (Real.log I), Real.exp_log hI]
  · rw [mul_div_assoc, ← Real.exp_sub, ← Real.exp_log hI, Real.log_exp, ← Real.exp_add,
      norm_sub_sq_real, norm_add_sq_real, inner_sub_left, inner_add_left,
      inner_add_left, real_inner_comm n r, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
    ring_nf

end Gaussian

section Mixing

open scoped MatrixOrder

variable (T : ℝ≥0)
local notation "H" => Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)))

/-- Mix the three orthogonal Wiener channels by a column of a correlation factor. -/
noncomputable def jyMix
    (e : (PiLp 2 (fun _ : Fin 3 ↦ H)) →ₗᵢ[ℝ] H) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (i : Fin 3) (f : H) : H :=
  e (WithLp.toLp 2 fun j ↦ A j i • f)

/-- Deterministic integrands on different channels have covariance equal to
their integrated product times the corresponding entry of the Gram matrix. -/
theorem jyMix_inner
    (e : (PiLp 2 (fun _ : Fin 3 ↦ H)) →ₗᵢ[ℝ] H) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (i j : Fin 3) {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc (0 : ℝ) T)))
    (hg : MemLp g 2 (volume.restrict (Set.Ioc (0 : ℝ) T))) :
    ⟪jyMix T e A i (hf.toLp f), jyMix T e A j (hg.toLp g)⟫_ℝ =
      ∫ s in (0 : ℝ)..T, (star A * A) i j * (f s * g s) := by
  rw [jyMix, jyMix, e.inner_map_map, PiLp.inner_apply,
    intervalIntegral.integral_of_le T.coe_nonneg, integral_const_mul]
  have he : ⟪hf.toLp f, hg.toLp g⟫_ℝ =
      ∫ s in Set.Ioc (0 : ℝ) T, f s * g s := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    rw [hx, hy, Real.inner_apply, mul_comm]
  rw [← he, Matrix.mul_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  simp only [real_inner_smul_left, real_inner_smul_right,
    Matrix.star_apply, star_trivial]
  ring

/-- A positive semidefinite correlation matrix gives all six integrated
covariances, including singular cases. The isometry represents three orthogonal
noise channels inside the scalar Wiener space at the payment horizon. -/
theorem exists_jyLoadings
    (e : (PiLp 2 (fun _ : Fin 3 ↦ H)) →ₗᵢ[ℝ] H)
    {ar an : ℝ} (hr : 0 < ar) (hn : 0 < an) (σI σr σn : ℝ)
    {ρrI ρnI ρnr : ℝ} (hrI : ρrI ^ 2 ≤ 1) (hnI : ρnI ^ 2 ≤ 1)
    (hd : 0 ≤ jyCorrDet ρrI ρnI ρnr) :
    ∃ g n r : H, HasJYLoadings T g n r ar an σI σr σn ρrI ρnI ρnr := by
  obtain ⟨A, hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (posSemidef_jyCorrMatrix hrI hnI hd).nonneg
  have hi : MemLp (fun _ : ℝ ↦ σI) 2 (volume.restrict (Set.Ioc (0 : ℝ) T)) :=
    memLp_const _
  have hN := (vasicekIntegratedKernel_memLp hn T).const_mul σn
  have hR := (vasicekIntegratedKernel_memLp hr T).const_mul σr
  refine ⟨jyMix T e A 0 (hi.toLp _), jyMix T e A 2 (hN.toLp _),
    jyMix T e A 1 (hR.toLp _), ?_⟩
  constructor <;> simp only [← real_inner_self_eq_norm_sq, jyMix_inner, ← hA] <;>
    apply intervalIntegral.integral_congr <;> intro s _ <;>
    simp [jyCorrMatrix, vasicekIntegratedKernel, vasicekBondB] <;> ring

end Mixing

section Forward

open Contracts

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {T : ℝ≥0}

private lemma weighted_integrable {D Y : Ω → ℝ} (hp : ∀ ω, 0 < D ω)
    (hm : Measurable D) (hi : Integrable D P) :
    Integrable Y (forwardMeasure P fun ω ↦ 1 / D ω) ↔ Integrable (D * Y) P := by
  have h0 := (integral_discount_mul_eq_forward hp hm hi Y).1
  simp only [forwardMeasure, numeraireMeasure, one_div, inv_inv]
  unfold numeraireDensity
  rw [integrable_withDensity_iff_integrable_smul'
    (show Measurable (fun ω ↦ ENNReal.ofReal (1 * 1 /
      ((∫ ω, D ω ∂P) * (D ω)⁻¹))) from by fun_prop)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have he (ω : Ω) : (ENNReal.ofReal (1 * 1 / ((∫ ω, D ω ∂P) * (D ω)⁻¹))).toReal • Y ω =
      (D * Y) ω / (∫ ω, D ω ∂P) := by
    have hd := hp ω
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, Pi.mul_apply]
    field_simp
  simp_rw [he]
  refine ⟨fun h ↦ ?_, fun h ↦ h.div_const _⟩
  exact (h.mul_const (∫ ω, D ω ∂P)).congr (ae_of_all _ fun ω ↦ div_mul_cancel₀ _ h0.ne')

private lemma weighted_condExp {D Y : Ω → ℝ} (hp : ∀ ω, 0 < D ω)
    (hm : Measurable D) (hi : Integrable D P) (hy : Integrable (D * Y) P)
    (𝓕 : Filtration ℝ≥0 m) (t : ℝ≥0) :
    let Q := forwardMeasure P fun ω ↦ 1 / D ω
    P[D * Y | 𝓕 t] =ᵐ[P] P[D | 𝓕 t] * Q[Y | 𝓕 t] := by
  intro Q
  have hG := 𝓕.le t
  have : IsProbabilityMeasure Q := forwardMeasure_isProbabilityMeasure
    (fun ω ↦ one_div_pos.mpr (hp ω)) (by simpa using hi)
  have hq : Integrable Y Q := (weighted_integrable hp hm hi).mpr hy
  have hc : Integrable (D * Q[Y | 𝓕 t]) P :=
    (weighted_integrable hp hm hi).mp integrable_condExp
  have e (X : Ω → ℝ) (A : Set Ω) (ha : MeasurableSet[𝓕 t] A) :
      (∫ ω, D ω ∂P) * (∫ ω in A, X ω ∂Q) = ∫ ω in A, (D * X) ω ∂P := by
    have h := (integral_discount_mul_eq_forward hp hm hi (A.indicator X)).2
    have he : (fun ω ↦ D ω * A.indicator X ω) = A.indicator (D * X) := by
      funext ω
      by_cases hw : ω ∈ A <;> simp [Set.indicator, hw]
    rwa [he, integral_indicator (hG _ ha), integral_indicator (hG _ ha)] at h
  have h : P[D * Y | 𝓕 t] =ᵐ[P] P[D * Q[Y | 𝓕 t] | 𝓕 t] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hG hc
      (fun _ _ _ ↦ integrable_condExp.integrableOn) (fun A ha _ ↦ ?_)
      stronglyMeasurable_condExp.aestronglyMeasurable
    rw [setIntegral_condExp hG hy ha, ← e Y A ha, ← e _ A ha, setIntegral_condExp hG hq ha]
  exact h.trans (condExp_mul_of_stronglyMeasurable_right stronglyMeasurable_condExp hc hi)

/-- The conditional payment discount is strictly positive almost surely.
Its zero set is observable, so the terminal discount would have integral zero there. -/
theorem paymentDiscount_pos {D : Ω → ℝ} (hp : ∀ ω, 0 < D ω) (hi : Integrable D P)
    (𝓕 : Filtration ℝ≥0 m) (t : ℝ≥0) : ∀ᵐ ω ∂P, 0 < (P[D | 𝓕 t]) ω := by
  let A := {ω | (P[D | 𝓕 t]) ω = 0}
  have ha : MeasurableSet[𝓕 t] A :=
    stronglyMeasurable_condExp.measurable (measurableSet_singleton _)
  have hz : (∫ ω in A, D ω ∂P) = 0 := by
    rw [← setIntegral_condExp (𝓕.le t) hi ha]
    exact setIntegral_eq_zero_of_forall_eq_zero fun _ hw ↦ hw
  have he : D =ᵐ[P.restrict A] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun ω ↦ (hp ω).le) hi.integrableOn).mp hz
  have hn : 0 ≤ᵐ[P] D := ae_of_all _ fun ω ↦ (hp ω).le
  filter_upwards [(ae_restrict_iff' (𝓕.le t _ ha)).mp he,
    condExp_nonneg (m := 𝓕 t) hn] with ω hw hω
  exact lt_of_le_of_ne hω fun h ↦ (hp ω).ne' (hw h.symm)

/-- Under the nominal payment measure the conditional terminal index is the spot
index times the real-to-nominal bond ratio. Here `Z` is the terminal exchange density
and `D`, `R` are nominal and real discount processes. Both bond prices are the
library's conditional prices. -/
theorem jyForward_condExp (𝓕 : Filtration ℝ≥0 m) (I : ℝ) {Z : Ω → ℝ}
    {D R : ℝ≥0 → Ω → ℝ} (t : ℝ≥0) (hd : ∀ ω, 0 < D T ω)
    (hm : Measurable (D T)) (hi : Integrable (D T) P)
    (hz : ∀ ω, 0 < Z ω) (hzm : Measurable Z) (hzi : Integrable Z P)
    (hr : Integrable (Z * R T) P) (hd₀ : ∀ ω, 0 < D t ω) (hr₀ : ∀ ω, 0 < R t ω) :
    let Q := forwardMeasure P fun ω ↦ 1 / D T ω
    let M := forwardMeasure P fun ω ↦ 1 / Z ω
    Q[fun ω ↦ I * Z ω * R T ω / D T ω | 𝓕 t] =ᵐ[Q] fun ω ↦
      (I * (P[Z | 𝓕 t]) ω * R t ω / D t ω) *
        (bondPrice M 𝓕 R t T ω / bondPrice P 𝓕 D t T ω) := by
  intro Q M
  let Y := fun ω ↦ I * Z ω * R T ω / D T ω
  have he : D T * Y = I • (Z * R T) := by
    funext ω
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Y]
    field_simp [(hd ω).ne']
  have hy : Integrable (D T * Y) P := he ▸ hr.smul I
  have hn := weighted_condExp hd hm hi hy 𝓕 t
  rw [he] at hn
  have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
  apply hac.ae_le
  filter_upwards [hn, weighted_condExp hz hzm hzi hr 𝓕 t,
    condExp_smul (μ := P) I (Z * R T) (𝓕 t), paymentDiscount_pos hd hi 𝓕 t] with ω hn hr hc hnz
  change (P[I • (Z * R T) | 𝓕 t]) ω = (P[D T | 𝓕 t]) ω * (Q[Y | 𝓕 t]) ω at hn
  change (P[Z * R T | 𝓕 t]) ω = (P[Z | 𝓕 t]) ω * (M[R T | 𝓕 t]) ω at hr
  rw [hc, Pi.smul_apply, smul_eq_mul, hr] at hn
  change (Q[Y | 𝓕 t]) ω = _
  rw [← mul_right_inj' hnz.ne', ← hn, bondPrice, bondPrice]
  field_simp [(hd₀ ω).ne', (hr₀ ω).ne']

/-- The bond ratio times the index is a martingale in the nominal payment
measure. The spot density is the conditional exchange density process. -/
theorem jyForward_martingale (𝓕 : Filtration ℝ≥0 m) (I : ℝ) {Z : Ω → ℝ}
    {D R : ℝ≥0 → Ω → ℝ} (hd : ∀ t ω, 0 < D t ω)
    (hm : StronglyAdapted 𝓕 D) (hi : Integrable (D T) P)
    (hz : ∀ ω, 0 < Z ω) (hzm : Measurable Z) (hzi : Integrable Z P)
    (hr : Integrable (Z * R T) P) (hr₀ : ∀ t ω, 0 < R t ω) (hrm : StronglyAdapted 𝓕 R) :
    let Q := forwardMeasure P fun ω ↦ 1 / D T ω
    let M := forwardMeasure P fun ω ↦ 1 / Z ω
    Martingale (fun t ω ↦ (I * (P[Z | 𝓕 t]) ω * R t ω / D t ω) *
      (bondPrice M 𝓕 R t T ω / bondPrice P 𝓕 D t T ω)) 𝓕 Q := by
  intro Q M
  have : IsProbabilityMeasure Q := forwardMeasure_isProbabilityMeasure
    (fun ω ↦ one_div_pos.mpr (hd T ω)) (by simpa using hi)
  refine (martingale_condExp (fun ω ↦ I * Z ω * R T ω / D T ω) 𝓕 Q).congr_ae ?_ (fun t ↦
    jyForward_condExp 𝓕 I t (hd T) ((hm T).mono (𝓕.le T)).measurable hi hz hzm hzi hr
      (hd t) (hr₀ t))
  intro t
  have hD := (hm t).measurable
  have hR := (hrm t).measurable
  have hZ : Measurable[𝓕 t] P[Z | 𝓕 t] := stronglyMeasurable_condExp.measurable
  have hN : Measurable[𝓕 t] P[D T | 𝓕 t] := stronglyMeasurable_condExp.measurable
  have hM : Measurable[𝓕 t] M[R T | 𝓕 t] := stronglyMeasurable_condExp.measurable
  exact ((((measurable_const.mul hZ).mul hR).div hD).mul
    ((hM.div hR).div (hN.div hD))).stronglyMeasurable

variable {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (hBm : ∀ u, Measurable (B u))
  {t : ℝ≥0} (ht : t ≤ T) (g : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) T)))

local notation "F" => Filtration.natural B (fun u ↦ Measurable.stronglyMeasurable (hBm u))
local notation "W" => wienerIntegralLp B hB

/-- Conditioning the terminal exchange density truncates its Wiener kernel.
The variance of the independent future cancels the remaining compensation. -/
theorem jyDensity_condExp :
    P[fun ω ↦ Real.exp (W T g ω - ⟪g, g⟫_ℝ / 2) | F t] =ᵐ[P]
      fun ω ↦ Real.exp (W t (kernelRestrict ht g) ω -
        ⟪kernelRestrict ht g, kernelRestrict ht g⟫_ℝ / 2) := by
  have h := condExp_exp_wienerIntegralLp hB hBm ht 0 g (-(⟪g, g⟫_ℝ / 2)) 0 (-1)
  simp only [zero_mul, add_zero, neg_one_mul, sub_neg_eq_add, neg_add_eq_sub,
    neg_sq, one_pow, one_mul] at h
  have he : (∫ s in Set.Ioc (0 : ℝ) t, kernelRestrict ht g s ^ 2) =
      ∫ s in Set.Ioc (0 : ℝ) t, g s ^ 2 :=
    integral_congr_ae ((kernelRestrict_coeFn ht g).pow_const 2)
  filter_upwards [h] with ω hw
  rw [hw, ← Real.exp_add, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    lp_two_norm_sq, lp_two_norm_sq, he, integral_sq_Ioc_split ht g]
  congr 1
  ring

/-- The conditional forward identity for the actual Wiener index, using the exchange
account for the real measure and the nominal account for the payment measure. -/
theorem jyIndexTerminal_condExp (I : ℝ) {D R : ℝ≥0 → Ω → ℝ}
    (hd : ∀ ω, 0 < D T ω) (hm : Measurable (D T)) (hi : Integrable (D T) P)
    (hr : Integrable (fun ω ↦ Real.exp (W T g ω - ⟪g, g⟫_ℝ / 2) * R T ω) P)
    (hd₀ : ∀ ω, 0 < D t ω) (hr₀ : ∀ ω, 0 < R t ω) :
    let Q := forwardMeasure P fun ω ↦ 1 / D T ω
    let M := forwardMeasure P (jyRealMeasureAccount hB T g)
    let X := jyIndexTerminal hB T g I (fun ω ↦ 1 / D T ω) (fun ω ↦ 1 / R T ω)
    let Y := jyIndexTerminal hB t (kernelRestrict ht g) I (fun ω ↦ 1 / D t ω) (fun ω ↦ 1 / R t ω)
    Q[X | F t] =ᵐ[Q] fun ω ↦ Y ω * (bondPrice M F R t T ω / bondPrice P F D t T ω) := by
  intro Q M X Y
  let Z := fun ω ↦ Real.exp (W T g ω - ⟪g, g⟫_ℝ / 2)
  have hzm : Measurable Z := ((Lp.stronglyMeasurable (W T g)).measurable.sub_const _).exp
  have hzi : Integrable Z P := by
    by_contra h
    exact one_ne_zero ((integral_jyExchangeDensity_eq_one hB T g).symm.trans (integral_undef h))
  have he : (fun ω ↦ 1 / Z ω) = jyRealMeasureAccount hB T g := by
    funext ω
    rw [jyRealMeasureAccount, one_div]
    exact (Real.exp_neg _).symm.trans (by rw [neg_sub])
  have h := jyForward_condExp (Z := Z) (R := R) F I t hd hm hi
    (fun _ ↦ Real.exp_pos _) hzm hzi hr hd₀ hr₀
  dsimp only at h
  rw [he] at h
  have hx : X = fun ω ↦ I * Z ω * R T ω / D T ω := by
    funext ω
    simp only [X, jyIndexTerminal, Z, one_div, div_inv_eq_mul]
    ring
  rw [hx]
  refine h.trans ?_
  have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
  apply hac.ae_le
  filter_upwards [jyDensity_condExp hB hBm ht g] with ω hw
  unfold Z
  rw [hw]
  simp only [Y, jyIndexTerminal, one_div, div_inv_eq_mul, M]
  ring

/-- Conditional Gaussian exponential with the remaining variance written as
the total variance less the variance accumulated by the observation date. -/
theorem jyExp_condExp (a : ℝ) :
    P[fun ω ↦ Real.exp (a + W T g ω) | F t] =ᵐ[P] fun ω ↦
      Real.exp (a + W t (kernelRestrict ht g) ω +
        (‖g‖ ^ 2 - ‖kernelRestrict ht g‖ ^ 2) / 2) := by
  have h := condExp_exp_wienerIntegralLp hB hBm ht 0 g a 0 (-1)
  simp only [zero_mul, add_zero, neg_one_mul, sub_neg_eq_add, neg_sq, one_pow, one_mul] at h
  have he : (∫ s in Set.Ioc (0 : ℝ) t, kernelRestrict ht g s ^ 2) =
      ∫ s in Set.Ioc (0 : ℝ) t, g s ^ 2 :=
    integral_congr_ae ((kernelRestrict_coeFn ht g).pow_const 2)
  filter_upwards [h] with ω hw
  rw [hw, ← Real.exp_add, lp_two_norm_sq, lp_two_norm_sq, he, integral_sq_Ioc_split ht g]
  congr 1
  ring

/-- The real bond in the nominal filtration. The kernel of the weighted
discount is the exchange loading minus the real log-account loading. -/
theorem jyRealBond_gaussian (r : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) T)))
    (a : ℝ) {R : ℝ≥0 → Ω → ℝ}
    (hr : R T =ᵐ[P] fun ω ↦ Real.exp (-a - W T r ω)) :
    let M := forwardMeasure P (jyRealMeasureAccount hB T g)
    let k := kernelRestrict ht (g - r)
    let z := kernelRestrict ht g
    bondPrice M F R t T =ᵐ[P] fun ω ↦
      Real.exp (-a + W t k ω - W t z ω + (‖g - r‖ ^ 2 - ‖k‖ ^ 2 -
        ‖g‖ ^ 2 + ‖z‖ ^ 2) / 2) / R t ω := by
  intro M k z
  let Z := fun ω ↦ Real.exp (W T g ω - ⟪g, g⟫_ℝ / 2)
  let b := -a - ⟪g, g⟫_ℝ / 2
  have hm : Measurable Z := ((Lp.stronglyMeasurable (W T g)).measurable.sub_const _).exp
  have hi : Integrable Z P := by
    by_contra h
    exact one_ne_zero ((integral_jyExchangeDensity_eq_one hB T g).symm.trans (integral_undef h))
  have he : (fun ω ↦ 1 / Z ω) = jyRealMeasureAccount hB T g := by
    funext ω
    rw [jyRealMeasureAccount, one_div]
    exact (Real.exp_neg _).symm.trans (by rw [neg_sub])
  have hx : Z * R T =ᵐ[P] fun ω ↦ Real.exp (b + W T (g - r) ω) := by
    rw [map_sub]
    filter_upwards [hr, Lp.coeFn_sub (W T g) (W T r)] with ω hu hw
    simp only [Pi.mul_apply, hu, hw, Pi.sub_apply, Z, b, ← Real.exp_add]
    congr 1
    ring
  have hy : Integrable (Z * R T) P := by
    refine Integrable.congr ?_ hx.symm
    have hl := integrable_one_div_exp_add_mul_wienerIntegralLp hB T (-b) (-1) (g - r)
    simpa only [one_div, ← Real.exp_neg, neg_one_mul, neg_add, neg_neg] using hl
  have hw := weighted_condExp (fun _ ↦ Real.exp_pos _) hm hi hy F t
  dsimp only at hw
  rw [he] at hw
  filter_upwards [hw, (condExp_congr_ae hx).trans (jyExp_condExp hB hBm ht (g - r) b),
    jyDensity_condExp hB hBm ht g] with ω hw hu hz
  change (P[Z * R T | F t]) ω = (P[Z | F t]) ω * (M[R T | F t]) ω at hw
  rw [hu] at hw
  unfold Z at hw
  rw [hz] at hw
  rw [bondPrice, ← mul_right_inj' (Real.exp_pos
    (W t z ω - ⟪z, z⟫_ℝ / 2)).ne', ← mul_div_assoc, ← hw, ← mul_div_assoc, ← Real.exp_add]
  unfold b
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  congr 2
  ring

/-- The two-date real-to-nominal price ratio from Gaussian log accounts.
The three remaining-variance terms come from conditioning the weighted real
discount, the exchange density and the nominal discount respectively. -/
theorem jyBondRatio_gaussian (r n : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) T)))
    (a b : ℝ) {R D : ℝ≥0 → Ω → ℝ}
    (hr : R T =ᵐ[P] fun ω ↦ Real.exp (-a - W T r ω))
    (hn : D T =ᵐ[P] fun ω ↦ Real.exp (-b - W T n ω)) :
    let M := forwardMeasure P (jyRealMeasureAccount hB T g)
    let k := kernelRestrict ht (g - r)
    let z := kernelRestrict ht g
    let d := kernelRestrict ht (-n)
    (fun ω ↦ bondPrice M F R t T ω / bondPrice P F D t T ω) =ᵐ[P] fun ω ↦
      D t ω / R t ω * Real.exp (b - a + W t k ω - W t z ω - W t d ω +
        (‖g - r‖ ^ 2 - ‖k‖ ^ 2 - ‖g‖ ^ 2 + ‖z‖ ^ 2 - ‖n‖ ^ 2 + ‖d‖ ^ 2) / 2) := by
  intro M k z d
  have hd : D T =ᵐ[P] fun ω ↦ Real.exp (-b + W T (-n) ω) := by
    rw [map_neg]
    filter_upwards [hn, Lp.coeFn_neg (W T n)] with ω h h'
    rw [h, h', Pi.neg_apply, sub_eq_add_neg]
  filter_upwards [jyRealBond_gaussian hB hBm ht g r a hr,
    (condExp_congr_ae hd).trans (jyExp_condExp hB hBm ht (-n) (-b))] with ω h₁ h₂
  rw [h₁, bondPrice, h₂, norm_neg, div_div_div_comm, ← Real.exp_sub]
  rw [div_div_eq_mul_div]
  unfold k z d
  ring_nf

open Rates ItoIntegralL2 ItoIntegralLocalised

/-- Index as the exchange stochastic exponential times the ratio of the two
accumulated money-market accounts. -/
noncomputable def jyPathIndex (n r X : ℝ≥0 → Ω → ℝ) (I σ : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  I * Real.exp (σ * X t ω - σ ^ 2 * t / 2) *
    Real.exp (∫ s in Set.Ioc 0 t, n s ω ∂timeMeasure) /
    Real.exp (∫ s in Set.Ioc 0 t, r s ω ∂timeMeasure)

/-- Simultaneous nominal-measure integral equations on a common filtered space.
The index equation is in logarithmic form. The drivers may be correlated.
The real forcing includes the correction identified by `jyRealRate_drift`. -/
theorem jyPath_equations {N R X : ℝ≥0 → Ω → ℝ}
    (hN : IsFilteredPreBrownian N 𝓕 P) (hR : IsFilteredPreBrownian R 𝓕 P)
    (hX : IsFilteredPreBrownian X 𝓕 P)
    (cn : ∀ ω, Continuous fun t ↦ N t ω) (cr : ∀ ω, Continuous fun t ↦ R t ω)
    (θn θr : ℝ → ℝ) (hn : Continuous θn) (hr : Continuous θr)
    (an ar σn σr σI ρ n₀ r₀ I : ℝ) (hI : 0 < I) (U : ℝ≥0) :
    let mn := fun s ↦ ((hN.stronglyAdapted s).mono (𝓕.le s)).measurable
    let mr := fun s ↦ ((hR.stronglyAdapted s).mono (𝓕.le s)).measurable
    let n := gaussRatePath θn an σn n₀ P mn U
    let r := gaussRatePath (fun s ↦ θr s - ρ * σr * σI) ar σr r₀ P mr U
    let Y := jyPathIndex n r X I σI
    ∀ᵐ ω ∂P, Y 0 ω = I ∧ ∀ u ∈ Set.Icc (0 : ℝ≥0) U,
      n u ω = n₀ + (∫ s in Set.Ioc 0 u, θn s - an * n s ω ∂timeMeasure) +
        predItoIntegral (μ := P) U mn (isStronglyPredictable_const mn σn) u ω ∧
      r u ω = r₀ + (∫ s in Set.Ioc 0 u, θr s - ρ * σr * σI - ar * r s ω ∂timeMeasure) +
        predItoIntegral (μ := P) U mr (isStronglyPredictable_const mr σr) u ω ∧
      0 < Y u ω ∧
      Real.log (Y u ω) = Real.log I + (∫ s in Set.Ioc 0 u, n s ω ∂timeMeasure) -
        (∫ s in Set.Ioc 0 u, r s ω ∂timeMeasure) - σI ^ 2 * u / 2 + σI * X u ω := by
  intro mn mr n r Y
  filter_upwards [gaussRatePath_solves_sde hN.toIsPreBrownianReal mn cn U θn hn an σn n₀,
    gaussRatePath_solves_sde hR.toIsPreBrownianReal mr cr U
      (fun s ↦ θr s - ρ * σr * σI) (hr.sub continuous_const) ar σr r₀,
    hX.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hnω hrω hx
  refine ⟨by simp [Y, jyPathIndex, hx], fun u hu ↦ ⟨hnω u hu, hrω u hu, ?_, ?_⟩⟩
  · unfold Y jyPathIndex
    positivity
  · unfold Y jyPathIndex
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul hI.ne' (by positivity), Real.log_exp, Real.log_exp, Real.log_exp]
    ring

end Forward

open ItoFormulaAdapted Rates ItoIntegralL2 ItoIntegralLocalised

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (hBm : ∀ s, Measurable (B s))
local notation "W" => wienerIntegralLp B hB
omit [IsProbabilityMeasure P] in
/-- The integrated loading is the difference between the constant shock
and the terminal short-rate shock, divided by the speed of mean reversion. -/
theorem jyAccount_kernel {κ : ℝ} (hκ : 0 < κ) (u : ℝ≥0) :
    ∀ᵐ ω ∂P, κ * W u (vasicekIntegratedKernelLp hκ u) ω =
      W u (expKernelLp 0 u) ω - W u (vasicekKernelLp κ hκ.le u) ω := by
  have he : κ • vasicekIntegratedKernelLp hκ u =
      expKernelLp 0 u - vasicekKernelLp κ hκ.le u := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul κ (vasicekIntegratedKernelLp hκ u),
      Lp.coeFn_sub (expKernelLp 0 u) (vasicekKernelLp κ hκ.le u),
      (vasicekIntegratedKernel_memLp hκ u).coeFn_toLp, (expKernel_memLp 0 u).coeFn_toLp,
      (vasicekKernel_memLp κ hκ.le u).coeFn_toLp] with x hs hd hi hz hk
    rw [hs, hd, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, vasicekIntegratedKernelLp,
      expKernelLp, vasicekKernelLp, hi, hz, hk, vasicekIntegratedKernel, vasicekKernel,
      zero_mul, Real.exp_zero, mul_div_cancel₀ _ hκ.ne']
  filter_upwards [wienerIntegralLp_smul_ae hB u κ (vasicekIntegratedKernelLp hκ u),
    Lp.coeFn_sub (W u (expKernelLp 0 u)) (W u (vasicekKernelLp κ hκ.le u))] with ω hs hd
  rw [← hs, he, map_sub, hd, Pi.sub_apply]

/-- The path integral of the actual Hull–White SDE solution is the Gaussian
log account, at each fixed date up to the construction horizon. -/
theorem jyAccount_integral (hc : ∀ ω, Continuous fun s ↦ B s ω)
    (θ : ℝ → ℝ) (hθ : Continuous θ) {κ : ℝ} (hκ : 0 < κ) (σ r₀ : ℝ)
    {u U : ℝ≥0} (hu : u ≤ U) :
    (fun ω ↦ ∫ s in Set.Ioc 0 u, gaussRatePath θ κ σ r₀ P hBm U s ω ∂timeMeasure)
      =ᵐ[P] HullWhite.integratedRate hB θ κ σ r₀ hκ u := by
  have hpath : ∀ᵐ ω ∂P, ContinuousOn (fun s ↦ gaussDriver P hBm κ U s ω)
      (Set.Icc 0 U) :=
    ItoFormulaAdapted.ae_continuousOn_localItoProcess hB U hBm hc
      (σ := fun s _ ↦ Real.exp (κ * (s : ℝ))) (fun _ ↦ stronglyMeasurable_const)
      (fun _ ↦ by fun_prop) (b := fun _ _ ↦ (0 : ℝ)) (fun _ ↦ continuous_const) 0
  have hd : Continuous (HullWhite.deterministic θ κ r₀) :=
    continuous_iff_continuousAt.mpr fun s ↦
      (HullWhite.deterministic_solves_ODE θ hθ κ r₀ s).continuousAt
  filter_upwards [hpath, gaussRatePath_solves_sde hB hBm hc U (fun _ ↦ 0)
    continuous_const κ σ 0, gaussRatePath_solves_sde hB hBm hc U (fun _ ↦ 0)
    continuous_const 0 σ 0, gaussDriver_ae_eq_wienerIntegralLp hB hBm hc hκ.le hu,
    gaussDriver_ae_eq_wienerIntegralLp hB hBm hc (le_refl 0) hu,
    jyAccount_kernel hB hκ u, wienerIntegralLp_kernel_eq hB hκ.le u]
    with ω hp hs hz hw hw₀ hk hwk
  let Y := fun s : ℝ≥0 ↦ σ * Real.exp (-(κ * s)) * gaussDriver P hBm κ U s ω
  have hy : ContinuousOn Y (Set.Icc 0 u) :=
    (by fun_prop : Continuous fun s : ℝ≥0 ↦ σ * Real.exp (-(κ * s))).continuousOn.mul
      (hp.mono (Set.Icc_subset_Icc_right hu))
  have hs' := hs u ⟨bot_le, hu⟩
  have hz' := hz u ⟨bot_le, hu⟩
  have hzero (k x : ℝ) : HullWhite.deterministic (fun _ ↦ 0) k 0 x = 0 := by
    simp [HullWhite.deterministic]
  simp only [gaussRatePath, hzero, zero_add, zero_mul, neg_zero, Real.exp_zero,
    mul_one, sub_zero, integral_zero, hw₀] at hz'
  simp only [gaussRatePath, hzero, zero_add, zero_sub, integral_neg, integral_const_mul,
    hw, ← hz'] at hs'
  have hi : (∫ s in Set.Ioc 0 u, Y s ∂timeMeasure) =
      σ * W u (vasicekIntegratedKernelLp hκ u) ω := by
    rw [hwk] at hk
    apply mul_left_cancel₀ hκ.ne'
    unfold Y
    linear_combination hs' - σ * hk
  have ht := (hd.comp NNReal.continuous_coe).integrableOn_Icc
    (μ := timeMeasure) (a := 0) (b := u)
  unfold gaussRatePath HullWhite.integratedRate HullWhite.integratedMean
  erw [integral_add (ht.mono_set Set.Ioc_subset_Icc_self)
    (hy.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self), hi,
    HJM.setIntegral_timeMeasure_Ioc_eq_intervalIntegral (show (0 : ℝ≥0) ≤ u from bot_le)
      (HullWhite.deterministic θ κ r₀), NNReal.coe_zero]

include hBm in
/-- The zero-speed driver has constant loading and recovers the original Brownian motion. -/
theorem jyIndex_driver (hc : ∀ ω, Continuous fun s ↦ B s ω) (u : ℝ≥0) :
    ⇑(W u (expKernelLp 0 u)) =ᵐ[P] B u := by
  refine (gaussDriver_ae_eq_wienerIntegralLp hB hBm hc (le_refl 0) (le_refl u)).symm.trans ?_
  filter_upwards [ae_localItoIntegral_one_eq hB u hBm hc] with ω h
  simpa [gaussDriver, localItoProcess, AdaptedDrift.driftPath] using h u ⟨bot_le, le_rfl⟩

/-- The exchange variance equals elapsed time times squared index volatility. -/
theorem jyIndex_kernel_variance (σ : ℝ) (u : ℝ≥0) :
    ‖σ • expKernelLp 0 u‖ ^ 2 = σ ^ 2 * u := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, lp_two_norm_sq]
  have he : (∫ x in Set.Ioc (0 : ℝ) u, expKernelLp 0 u x ^ 2) =
      ∫ _ in Set.Ioc (0 : ℝ) u, (1 : ℝ) := by
    apply integral_congr_ae
    filter_upwards [(expKernel_memLp 0 u).coeFn_toLp] with x hx
    rw [expKernelLp, hx]
    simp
  rw [he, ← intervalIntegral.integral_of_le u.coe_nonneg, intervalIntegral.integral_const]
  simp

local notation "K(" s ")" => Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (s : ℝ)))

/-- Realize a driver's deterministic Wiener integrals in the common terminal
Gaussian space. The source horizon can precede the payment date. -/
def JYChannel {C : ℝ≥0 → Ω → ℝ} (hC : IsPreBrownianReal C P) (u T : ℝ≥0)
    (J : K(u) →ₗᵢ[ℝ] K(T)) : Prop :=
  ∀ f, wienerIntegralLp C hC u f =ᵐ[P] W T (J f)

/-- The exponential of the time integral of a short-rate path is exactly
the Gaussian account used by the pricing theorem. -/
theorem JYChannel.account {C : ℝ≥0 → Ω → ℝ} (hC : IsPreBrownianReal C P)
    (hm : ∀ s, Measurable (C s)) (hc : ∀ ω, Continuous fun s ↦ C s ω)
    {u T : ℝ≥0} (hu : u ≤ T) {J : K(u) →ₗᵢ[ℝ] K(T)} (hj : JYChannel hB hC u T J)
    (θ : ℝ → ℝ) (hθ : Continuous θ) {κ : ℝ} (hκ : 0 < κ) (σ r₀ : ℝ) :
    (fun ω ↦ Real.exp (∫ s in Set.Ioc 0 u, gaussRatePath θ κ σ r₀ P hm T s ω ∂timeMeasure))
      =ᵐ[P] jyAccount hB T (HullWhite.integratedMean θ κ r₀ u)
        (J (σ • vasicekIntegratedKernelLp hκ u)) := by
  filter_upwards [jyAccount_integral hC hm hc θ hθ hκ σ r₀ hu,
    wienerIntegralLp_smul_ae hC u σ (vasicekIntegratedKernelLp hκ u),
    hj (σ • vasicekIntegratedKernelLp hκ u)] with ω he hs hj
  rw [he, HullWhite.integratedRate, jyAccount, ← hj, hs]

/-- Three filtered Brownian drivers represented on a common terminal Wiener space.
Coordinates are the index, real rate and nominal rate in that order. The isometries
act on all deterministic integrands and do not specify any rate or price. -/
structure JYDrivers (hB : IsPreBrownianReal B P) (T : ℝ≥0) (ρrI ρnI ρnr : ℝ) where
  /-- Information shared by the three drivers. -/
  filtration : Filtration ℝ≥0 m
  /-- Driver paths. -/
  X : Fin 3 → ℝ≥0 → Ω → ℝ
  /-- Brownian increments relative to the common filtration. -/
  law : ∀ i, IsFilteredPreBrownian (X i) filtration P
  /-- Continuous versions used for the path integrals. -/
  cont : ∀ i ω, Continuous fun s ↦ X i s ω
  /-- Embed each observation horizon into the payment space. -/
  J : ∀ u : ℝ≥0, u ≤ T → Fin 3 → K(u) →ₗᵢ[ℝ] K(T)
  /-- Compatibility of stochastic integrals across all dates. -/
  channel : ∀ u hu i, JYChannel hB (law i).toIsPreBrownianReal u T (J u hu i)
  /-- Instantaneous correlation acts on the inner product of arbitrary kernels. -/
  corr : ∀ i j (f g : K(T)), ⟪J T le_rfl i f, J T le_rfl j g⟫_ℝ =
    jyCorrMatrix ρrI ρnI ρnr i j * ⟪f, g⟫_ℝ

namespace JYDrivers

variable {hB} {T : ℝ≥0} {ρrI ρnI ρnr : ℝ} (d : JYDrivers hB T ρrI ρnI ρnr)
  {ar an : ℝ} (hr : 0 < ar) (hn : 0 < an) (σI σr σn : ℝ)
  (θn θr : ℝ → ℝ) (hθn : Continuous θn) (hθr : Continuous θr) (n₀ r₀ I : ℝ)

omit [IsProbabilityMeasure P] in
/-- Each path coordinate is measurable at a fixed time. -/
theorem meas (i : Fin 3) (s : ℝ≥0) : Measurable (d.X i s) :=
  (((d.law i).stronglyAdapted s).mono (d.filtration.le s)).measurable

local notation "G₀" u:arg h:arg => d.J u h 0 (σI • expKernelLp 0 u)
local notation "N₀" u:arg h:arg => d.J u h 2 (σn • vasicekIntegratedKernelLp hn u)
local notation "R₀" u:arg h:arg => d.J u h 1 (σr • vasicekIntegratedKernelLp hr u)
local notation "θᵣ" => (fun s ↦ θr s - ρrI * σr * σI)
local notation "nPath" => gaussRatePath θn an σn n₀ P (d.meas 2) T
local notation "rPath" => gaussRatePath θᵣ ar σr r₀ P (d.meas 1) T
local notation "Y" => jyPathIndex nPath rPath (d.X 0) I σI
local notation "Mn" => HullWhite.integratedMean θn an n₀
local notation "Mr" => HullWhite.integratedMean θᵣ ar r₀

omit [IsProbabilityMeasure P] in
/-- The model's actual log-account and exchange kernels have the six
integrated covariances used by the variance and forward-law theorems. -/
theorem loadings :
    HasJYLoadings T (G₀ T le_rfl) (N₀ T le_rfl) (R₀ T le_rfl) ar an σI σr σn ρrI ρnI ρnr := by
  constructor <;>
    simp only [← real_inner_self_eq_norm_sq, d.corr, real_inner_smul_left,
      real_inner_smul_right, inner_eq_integral_mul, intervalIntegral.integral_of_le T.coe_nonneg,
      ← integral_const_mul] <;>
    apply integral_congr_ae <;>
    filter_upwards [(expKernel_memLp 0 T).coeFn_toLp,
      (vasicekIntegratedKernel_memLp hn T).coeFn_toLp,
      (vasicekIntegratedKernel_memLp hr T).coeFn_toLp] with s h₀ h₁ h₂ <;>
    simp only [expKernelLp, vasicekIntegratedKernelLp, h₀, h₁, h₂] <;>
    simp [jyCorrMatrix, vasicekBondB, vasicekIntegratedKernel] <;> ring

include hθn hθr in
/-- The index built from the time integrals of both short-rate paths agrees
with the common Gaussian representation at each fixing date. -/
theorem index_eq {u : ℝ≥0} (hu : u ≤ T) :
    Y u =ᵐ[P] jyIndexTerminal hB T (G₀ u hu) I
      (jyAccount hB T (Mn u) (N₀ u hu)) (jyAccount hB T (Mr u) (R₀ u hu)) := by
  filter_upwards [JYChannel.account hB _ (d.meas 2) (d.cont 2) hu (d.channel u hu 2)
    θn hθn hn σn n₀, JYChannel.account hB _ (d.meas 1) (d.cont 1) hu (d.channel u hu 1)
    θᵣ (hθr.sub continuous_const) hr σr r₀,
    jyIndex_driver (d.law 0).toIsPreBrownianReal (d.meas 0) (d.cont 0) u,
    wienerIntegralLp_smul_ae (d.law 0).toIsPreBrownianReal u σI (expKernelLp 0 u),
    d.channel u hu 0 (σI • expKernelLp 0 u)] with ω h₁ h₂ h₃ h₄ h₅
  rw [jyPathIndex, jyIndexTerminal, h₁, h₂, ← h₅, h₄, h₃, real_inner_self_eq_norm_sq,
    LinearIsometry.norm_map, jyIndex_kernel_variance]

include hθn hθr in
/-- Discounted call on the terminal index from the two short-rate paths.
The variance uses the model parameters alone. -/
theorem zcCaplet (K : ℝ) (hI : 0 < I) (hK : 0 < K)
    (hv : 0 < jyVariance ar an σI σr σn ρrI ρnI ρnr T) :
    let n := N₀ T le_rfl
    let r := R₀ T le_rfl
    let g := G₀ T le_rfl
    (∫ ω, max (Y T ω - K) 0 /
      Real.exp (∫ s in Set.Ioc 0 T, nPath s ω ∂timeMeasure) ∂P) =
      Real.exp (-Mn T + ‖n‖ ^ 2 / 2) *
        blackCaplet (I * Real.exp (-Mr T + ‖r‖ ^ 2 / 2 - ⟪g, r⟫_ℝ) /
          Real.exp (-Mn T + ‖n‖ ^ 2 / 2)) K
          (Real.sqrt (jyVariance ar an σI σr σn ρrI ρnI ρnr T)) 1 1 := by
  intro n r g
  refine Eq.trans ?_ (HasJYLoadings.zcCaplet hB (d.loadings hr hn σI σr σn)
    I (Mn T) (Mr T) K hI hK hv)
  apply integral_congr_ae
  filter_upwards [d.index_eq hr hn σI σr σn θn θr hθn hθr n₀ r₀ I le_rfl,
    JYChannel.account hB _ (d.meas 2) (d.cont 2) le_rfl (d.channel T le_rfl 2)
      θn hθn hn σn n₀] with ω hx ha
  rw [hx, ha]

include hθn hθr in
/-- Exact discounted call on the gross year-on-year ratio of pathwise
indices. Both dates use the same drivers and the same rate paths. -/
theorem yoyCaplet {S : ℝ≥0} (hs : S ≤ T) (K : ℝ) (hI : 0 < I) (hK : 0 < K)
    (hf : 0 < ‖G₀ T le_rfl + N₀ T le_rfl - R₀ T le_rfl - (G₀ S hs + N₀ S hs - R₀ S hs)‖) :
    let n := N₀ T le_rfl
    let f := G₀ T le_rfl + n - R₀ T le_rfl - (G₀ S hs + N₀ S hs - R₀ S hs)
    let a := Mn T - Mr T - ⟪G₀ T le_rfl, G₀ T le_rfl⟫_ℝ / 2 -
      (Mn S - Mr S - ⟪G₀ S hs, G₀ S hs⟫_ℝ / 2)
    (∫ ω, max (Y T ω / Y S ω - K) 0 /
      Real.exp (∫ s in Set.Ioc 0 T, nPath s ω ∂timeMeasure) ∂P) =
      Real.exp (-Mn T + ‖n‖ ^ 2 / 2) *
        blackCaplet (Real.exp (a - ⟪f, n⟫_ℝ + ‖f‖ ^ 2 / 2)) K ‖f‖ 1 1 := by
  intro n f a
  have hp := jyYoyCaplet_price hB T (G₀ S hs) (N₀ S hs) (R₀ S hs)
    (G₀ T le_rfl) (N₀ T le_rfl) (R₀ T le_rfl) I (Mn S) (Mr S) (Mn T) (Mr T) K hI hK hf
  dsimp only at hp
  refine Eq.trans ?_ hp
  apply integral_congr_ae
  filter_upwards [d.index_eq hr hn σI σr σn θn θr hθn hθr n₀ r₀ I le_rfl,
    d.index_eq hr hn σI σr σn θn θr hθn hθr n₀ r₀ I hs,
    JYChannel.account hB _ (d.meas 2) (d.cont 2) le_rfl (d.channel T le_rfl 2)
      θn hθn hn σn n₀] with ω ht hs ha
  rw [ht, hs, ha]

end JYDrivers


section Independent

open FilteredIto.CommonNoise
open scoped MatrixOrder

variable {𝓕 : Filtration ℝ≥0 m} {X : Fin 3 → ℝ≥0 → Ω → ℝ}

/-- Project the independent index, real and nominal noise sources along a column. -/
noncomputable def jyNoise (X : Fin 3 → ℝ≥0 → Ω → ℝ) (a : Fin 3 → ℝ)
    (s : ℝ≥0) : Ω → ℝ := ∑ j, fun ω ↦ a j * X j s ω

/-- Covariance of two projections at arbitrary dates on the same space. -/
theorem jyNoise_cov (h : IsBrownianFamily X 𝓕 P) (a b : Fin 3 → ℝ) (s t : ℝ≥0) :
    cov[jyNoise X a s, jyNoise X b t; P] =
      (∑ j, a j * b j) * (min s t : ℝ≥0) := by
  have hi (j u) := ((h.law j).isGaussianProcess.hasGaussianLaw_eval u).memLp_two
  rw [jyNoise, jyNoise, covariance_sum_sum (fun i ↦ (hi i s).const_mul (a i))
    (fun j ↦ (hi j t).const_mul (b j)), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · rw [covariance_const_mul_left, covariance_const_mul_right,
      (h.law i).covariance_eval, mul_assoc]
  · intro j _ hji
    have hind := (h.pair hji.symm).independent_eval s t
    rw [covariance_const_mul_left, covariance_const_mul_right,
      hind.covariance_eq_zero (hi i s) (hi j t), mul_zero, mul_zero]
  · simp

/-- Unit projections are Brownian with respect to the full common filtration. -/
theorem jyNoise_filtered (h : IsBrownianFamily X 𝓕 P) (a : Fin 3 → ℝ)
    (ha : ∑ j, a j * a j = 1) : IsFilteredPreBrownian (jyNoise X a) 𝓕 P := by
  have hg : IsGaussianProcess (jyNoise X a) P := by
    constructor
    intro I
    have hi := h.paths_independent.comp
      (fun i (p : ℝ≥0 → ℝ) ↦ fun s : I ↦ a i * p s) (by intro i; fun_prop)
    have hx (i : Fin 3) :=
      ((h.law i).isGaussianProcess.smul (fun _ ↦ a i)).hasGaussianLaw I
    convert iIndepFun.hasGaussianLaw_fun_sum hx hi using 1
    funext ω s
    simp [jyNoise, Finset.restrict]
  have hl : IsPreBrownianReal (jyNoise X a) P := by
    apply hg.isPreBrownianReal_of_covariance
    · intro t
      simp only [jyNoise, Finset.sum_apply]
      rw [integral_finsetSum _ (fun i _ ↦ ((h.law i).integrable_eval t).const_mul (a i))]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [integral_const_mul, (h.law i).integral_eval, mul_zero]
    · intro s t hst
      rw [jyNoise_cov h, ha, one_mul, min_eq_left hst]
  apply isFilteredPreBrownian_of_indep_shift hl
  · intro t
    exact Finset.stronglyMeasurable_sum _ fun i _ ↦ (h.adapted i t).const_mul _
  · intro s f hf
    have hi := (h.indepFun_future hf).comp measurable_id
      (show Measurable (fun z : Fin 3 → ℝ≥0 → ℝ ↦ fun u ↦ ∑ i, a i * z i u) by fun_prop)
    convert hi using 1
    · rfl
    funext ω u
    simp [jyNoise, mul_sub, Finset.sum_sub_distrib]

local notation "H(" s ")" => Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (s : ℝ)))

/-- Rotation commutes with integration for every square-integrable kernel.
Prove this on step functions first and then pass to the continuous extension. -/
theorem jyNoise_integral (h : IsBrownianFamily X 𝓕 P) (a : Fin 3 → ℝ)
    (ha : ∑ j, a j * a j = 1) (u : ℝ≥0) (f : H(u)) :
    wienerIntegralLp _ (jyNoise_filtered h a ha).toIsPreBrownianReal u f =
      ∑ i, a i • wienerIntegralLp _ (h.law i) u f := by
  let hb := (jyNoise_filtered h a ha).toIsPreBrownianReal
  have he (k : StepIndex u) : wienerIncrementLp _ hb k =
      ∑ i, a i • wienerIncrementLp _ (h.law i) k := by
    apply Lp.ext
    filter_upwards [(memLp_increment hb k.1.1 k.1.2).coeFn_toLp,
      Lp.coeFn_fun_finsetSum Finset.univ (fun i ↦ a i • wienerIncrementLp _ (h.law i) k),
      ae_all_iff.mpr (fun i ↦ Lp.coeFn_smul (a i) (wienerIncrementLp _ (h.law i) k)),
      ae_all_iff.mpr (fun i ↦ (memLp_increment (h.law i) k.1.1 k.1.2).coeFn_toLp)]
      with ω hw hs hm hi
    rw [hs, wienerIncrementLp, hw]
    simp only [jyNoise, Finset.sum_apply, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hm i, Pi.smul_apply, smul_eq_mul, wienerIncrementLp, hi i, mul_sub]
  have hd : (fun g ↦ wienerIntegralLp _ hb u g) =
      fun g ↦ ∑ i, a i • wienerIntegralLp _ (h.law i) u g := by
    apply (stepAssembly_denseRange u).equalizer (by fun_prop) (by fun_prop)
    funext x
    simp only [Function.comp_apply, wienerIntegralLp_stepAssembly, wienerAssembly,
      Finsupp.linearCombination_apply, Finsupp.sum, he, Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ smul_comm _ _ _
  exact congrFun hd f

/-- Three successive pieces of one Brownian clock. The last piece continues
past payment, so the resulting process is defined for all nonnegative times. -/
noncomputable def jyClock (T : ℝ≥0) : Fin 3 → ℝ≥0 → ℝ≥0 :=
  ![fun s ↦ min (3 * s) T, fun s ↦ min (3 * s - T) T, fun s ↦ 3 * s - (T + T)]

/-- Concatenate three independent drivers at triple speed, rescaling amplitude. -/
noncomputable def jyPacked (X : Fin 3 → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (s : ℝ≥0) : Ω → ℝ :=
  ∑ j, fun ω ↦ (Real.sqrt 3)⁻¹ * X j (jyClock T j s) ω

/-- The three clock readings add to three times elapsed time. -/
theorem jyClock_total (T s : ℝ≥0) : ∑ i, jyClock T i s = 3 * s := by
  rw [Fin.sum_univ_three]
  change min (3 * s) T + min (3 * s - T) T + (3 * s - (T + T)) = _
  rw [← tsub_tsub, add_assoc, add_comm (min (3 * s - T) T), tsub_add_min, add_comm,
    tsub_add_min]

/-- Concatenation gives a scalar Brownian motion for terminal Wiener integrals.
It is not used as the information filtration of the market. -/
theorem jyPacked_law (h : IsBrownianFamily X 𝓕 P) (T : ℝ≥0) :
    IsPreBrownianReal (jyPacked X T) P := by
  let c := (Real.sqrt 3)⁻¹
  have hg : IsGaussianProcess (jyPacked X T) P := by
    constructor
    intro I
    have hi := h.paths_independent.comp
      (fun i (p : ℝ≥0 → ℝ) ↦ fun s : I ↦ c * p (jyClock T i s)) (by intro i; fun_prop)
    have hx (i : Fin 3) := (((h.law i).isGaussianProcess.comp_right
      (jyClock T i)).smul (fun _ ↦ c)).hasGaussianLaw I
    convert iIndepFun.hasGaussianLaw_fun_sum hx hi using 1
    funext ω s
    simp [jyPacked, Finset.restrict, c]
  apply hg.isPreBrownianReal_of_covariance
  · intro t
    simp only [jyPacked, Finset.sum_apply]
    rw [integral_finsetSum _ (fun j _ ↦ ((h.law j).integrable_eval (jyClock T j t)).const_mul c)]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [integral_const_mul, (h.law i).integral_eval, mul_zero]
  intro s t hst
  have hi (j u) := ((h.law j).isGaussianProcess.hasGaussianLaw_eval (jyClock T j u)).memLp_two
  rw [jyPacked, jyPacked, covariance_sum_sum (fun i ↦ (hi i s).const_mul c)
    (fun j ↦ (hi j t).const_mul c)]
  calc
    _ = ∑ i, c * (c * (jyClock T i s : ℝ)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i]
      · have hh : jyClock T i s ≤ jyClock T i t := by
          have ht : 3 * s ≤ 3 * t := by gcongr
          fin_cases i
          · exact min_le_min_right _ ht
          · exact min_le_min_right _ (tsub_le_tsub_right ht T)
          · exact tsub_le_tsub_right ht (T + T)
        rw [covariance_const_mul_left, covariance_const_mul_right,
          (h.law i).covariance_eval, min_eq_left hh]
      · intro j _ hji
        have hind := (h.pair hji.symm).independent_eval (jyClock T i s) (jyClock T j t)
        rw [covariance_const_mul_left, covariance_const_mul_right,
          hind.covariance_eq_zero (hi i s) (hi j t), mul_zero, mul_zero]
      · simp
    _ = _ := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← NNReal.coe_sum, jyClock_total]
      unfold c
      push_cast
      field_simp
      norm_num

/-- Time in the concatenated path corresponding to a date on one coordinate. -/
noncomputable def jySlot (T : ℝ≥0) (i : Fin 3) (s : ℝ≥0) : ℝ≥0 :=
  (![0, T, T + T] i + s) / 3

/-- Dates up to maturity fit in their assigned slot. -/
theorem jySlot_le {T s : ℝ≥0} (i : Fin 3) (hs : s ≤ T) : jySlot T i s ≤ T := by
  rw [jySlot, div_le_iff₀ (by norm_num : (0 : ℝ≥0) < 3)]
  have h : ![0, T, T + T] i ≤ T + T := by
    fin_cases i
    · exact bot_le
    · exact le_self_add
    · exact le_rfl
  exact (add_le_add h hs).trans_eq (by ring)

/-- Every coordinate increment can be read from a single slot of the scalar path. -/
theorem jyPacked_increment {T s t : ℝ≥0} (i : Fin 3) (hs : s ≤ T) (ht : t ≤ T) (ω : Ω) :
    Real.sqrt 3 * (jyPacked X T (jySlot T i t) ω - jyPacked X T (jySlot T i s) ω) =
      X i t ω - X i s ω := by
  have hs' (z : ℝ≥0) : 3 * jySlot T i z = ![0, T, T + T] i + z :=
    mul_div_cancel₀ _ (by norm_num)
  have hslot (z : ℝ≥0) :
      jyPacked X T (jySlot T i z) ω = (Real.sqrt 3)⁻¹ *
        (X 0 (min (![0, T, T + T] i + z) T) ω +
         X 1 (min (![0, T, T + T] i + z - T) T) ω +
         X 2 (![0, T, T + T] i + z - (T + T)) ω) := by
    simp [jyPacked, Fin.sum_univ_three, jyClock, hs', mul_add]
  rw [hslot t, hslot s, ← mul_sub, mul_inv_cancel_left₀ (by positivity)]
  fin_cases i
  · simp [min_eq_left hs, min_eq_left ht, tsub_eq_zero_of_le hs, tsub_eq_zero_of_le ht,
      tsub_eq_zero_of_le (hs.trans (le_self_add : T ≤ T + T)),
      tsub_eq_zero_of_le (ht.trans (le_self_add : T ≤ T + T))]
  · simp [min_eq_left hs, min_eq_left ht, tsub_eq_zero_of_le (add_le_add_right hs T),
      tsub_eq_zero_of_le (add_le_add_right ht T)]
  · simp [add_assoc]
    simp [← add_assoc]

private noncomputable def jyWiener {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (T : ℝ≥0) : H(T) →ₗᵢ[ℝ] Lp ℝ 2 P :=
  ⟨(wienerIntegralLp B hB T).toLinearMap, wienerIntegralLp_norm hB T⟩

private theorem jyPacked_range (h : IsBrownianFamily X 𝓕 P) {u T : ℝ≥0}
    (hu : u ≤ T) (i : Fin 3) (f : H(u)) :
    wienerIntegralLp _ (h.law i) u f ∈
      LinearMap.range (jyWiener (jyPacked_law h T) T).toLinearMap := by
  let L := jyWiener (jyPacked_law h T) T
  let R := LinearMap.range L.toLinearMap
  have he (k : StepIndex u) : wienerIncrementLp _ (h.law i) k ∈ R := by
    have ht := k.2.2.trans hu
    have hs := k.2.1.trans ht
    let j : StepIndex T := ⟨(jySlot T i k.1.1, jySlot T i k.1.2),
      by dsimp [jySlot]; gcongr; exact k.2.1, jySlot_le i ht⟩
    have hj : wienerIncrementLp _ (jyPacked_law h T) j ∈ R := by
      refine ⟨stepAssembly T (Finsupp.single j 1), ?_⟩
      change wienerIntegralLp _ (jyPacked_law h T) T _ = _
      rw [wienerIntegralLp_stepAssembly, wienerAssembly, Finsupp.linearCombination_single,
        one_smul]
    refine (show wienerIncrementLp _ (h.law i) k =
        Real.sqrt 3 • wienerIncrementLp _ (jyPacked_law h T) j from ?_) ▸ ?_
    · apply Lp.ext
      filter_upwards [(memLp_increment (h.law i) k.1.1 k.1.2).coeFn_toLp,
        (memLp_increment (jyPacked_law h T) j.1.1 j.1.2).coeFn_toLp,
        Lp.coeFn_smul (Real.sqrt 3) (wienerIncrementLp _ (jyPacked_law h T) j)]
        with ω hx hy hm
      rw [hm, Pi.smul_apply, smul_eq_mul, wienerIncrementLp, wienerIncrementLp, hx, hy]
      exact (jyPacked_increment i hs ht ω).symm
    · exact R.smul_mem _ hj
  refine (stepAssembly_denseRange u).induction_on (p := fun z ↦
    wienerIntegralLp _ (h.law i) u z ∈ R) f ?_ ?_
  · exact L.isometry.isClosedEmbedding.isClosed_range.preimage
      (wienerIntegralLp _ (h.law i) u).continuous
  intro x
  rw [wienerIntegralLp_stepAssembly, wienerAssembly, Finsupp.linearCombination_apply,
    Finsupp.sum]
  exact R.sum_mem fun k _ ↦ R.smul_mem _ (he k)

private theorem jyNoise_channel (h : IsBrownianFamily X 𝓕 P) {u T : ℝ≥0}
    (hu : u ≤ T) (a : Fin 3 → ℝ) (ha : ∑ j, a j * a j = 1) :
    ∃ J : H(u) →ₗᵢ[ℝ] H(T), JYChannel (jyPacked_law h T)
      (jyNoise_filtered h a ha).toIsPreBrownianReal u T J := by
  let L := jyWiener (jyPacked_law h T) T
  let R := LinearMap.range L.toLinearMap
  let F := jyWiener (jyNoise_filtered h a ha).toIsPreBrownianReal u
  have hf (f : H(u)) : F f ∈ R := by
    change wienerIntegralLp _ (jyNoise_filtered h a ha).toIsPreBrownianReal u f ∈ R
    rw [jyNoise_integral h a ha]
    exact R.sum_mem fun i _ ↦ R.smul_mem _ (jyPacked_range h hu i f)
  let G : H(u) →ₗᵢ[ℝ] R := ⟨F.toLinearMap.codRestrict R hf, fun f ↦ F.norm_map f⟩
  refine ⟨L.equivRange.symm.toLinearIsometry.comp G, fun f ↦ ?_⟩
  have he : F f = L (L.equivRange.symm (G f)) :=
    congrArg Subtype.val (L.equivRange.apply_symm_apply (G f)).symm
  exact Filter.EventuallyEq.of_eq (congrArg (fun z : Lp ℝ 2 P ↦ (z : Ω → ℝ)) he)

private theorem jyIndependent_inner (h : IsBrownianFamily X 𝓕 P) (T : ℝ≥0)
    (i j : Fin 3) (hij : i ≠ j) (f g : H(T)) :
    ⟪wienerIntegralLp _ (h.law i) T f, wienerIntegralLp _ (h.law j) T g⟫_ℝ = 0 := by
  have hm (k t) := ((h.adapted k t).mono (𝓕.le t)).measurable
  have hi := indepFun_wienerIntegral_of_indepFun (h.law i) (h.law j) (hm i) (hm j)
    (h.indepFun_paths hij) T f g
  have hz := (wienerIntegralLp_hasLaw_gaussian (h.law i) T f).integral_eq
  rw [integral_id_gaussianReal] at hz
  rw [inner_eq_integral_mul, hi.integral_fun_mul_eq_mul_integral
    (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _), hz, zero_mul]

/-- Correlated driver construction on the original filtered probability space.
An arbitrary positive semidefinite correlation matrix, including a singular one,
acts on three independent Brownian paths. The auxiliary scalar Brownian path
represents all their deterministic Wiener integrals at every fixing. -/
theorem jyDrivers_of_independent (h : IsBrownianFamily X 𝓕 P)
    (hc : ∀ i ω, Continuous fun s ↦ X i s ω) (T : ℝ≥0) {ρrI ρnI ρnr : ℝ}
    (hr : ρrI ^ 2 ≤ 1) (hn : ρnI ^ 2 ≤ 1) (hd : 0 ≤ jyCorrDet ρrI ρnI ρnr) :
    ∃ d : JYDrivers (jyPacked_law h T) T ρrI ρnI ρnr, d.filtration = 𝓕 ∧
      ∀ i j s t, cov[d.X i s, d.X j t; P] =
        jyCorrMatrix ρrI ρnI ρnr i j * (min s t : ℝ≥0) := by
  obtain ⟨A, hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (posSemidef_jyCorrMatrix hr hn hd).nonneg
  let a := fun i j ↦ A j i
  have he (i j) : ∑ k, a i k * a j k = jyCorrMatrix ρrI ρnI ρnr i j := by
    rw [hA, Matrix.mul_apply]
    simp [Matrix.star_apply, a]
  have ha (i) : ∑ j, a i j * a i j = 1 := by
    rw [he]
    fin_cases i <;> simp [jyCorrMatrix]
  choose J hj using fun u (hu : u ≤ T) i ↦ jyNoise_channel h hu (a i) (ha i)
  refine ⟨⟨𝓕, fun i ↦ jyNoise X (a i), fun i ↦ jyNoise_filtered h (a i) (ha i),
    ?_, J, hj, ?_⟩, rfl, fun i j s t ↦ ?_⟩
  · intro i ω
    simp only [jyNoise, Finset.sum_apply]
    exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul (hc j ω)
  · intro i j f g
    let L := jyWiener (jyPacked_law h T) T
    have hm (k) (z : H(T)) : L (J T le_rfl k z) =
        ∑ l, a k l • wienerIntegralLp _ (h.law l) T z := by
      rw [← jyNoise_integral h (a k) (ha k)]
      exact Lp.ext (hj T le_rfl k z).symm
    rw [← L.inner_map_map, hm, hm, sum_inner, ← he, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    rw [inner_sum, Finset.sum_eq_single l]
    · rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]
      exact congrArg (fun z ↦ a i l * (a j l * z)) ((jyWiener (h.law l) T).inner_map_map f g)
    · intro k _ hk
      rw [real_inner_smul_left, real_inner_smul_right,
        jyIndependent_inner h T l k hk.symm, mul_zero, mul_zero]
    · simp
  · exact (jyNoise_cov h (a i) (a j) s t).trans (by rw [he])


end Independent

end MathFinLib.Inflation.JarrowYildirim
