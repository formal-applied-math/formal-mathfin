/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Analysis.ConcaveDeriv
public import MathFinLib.Probability.Laws.Strassen

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Convex order is the order of the call prices

A convex function less its tangent at `0` is a mixture of out-of-the-money calls and puts, with its
second derivative measure as weights. Hence for two laws with the same mass and mean the difference
of the means of a convex function is the integral of the differences of the call prices
(`integral_convex_sub_integral_convex`): static replication by calls, in the mean, with no
derivative asked of the payoff.

So the calls decide the convex order. Two laws with the same mass and a first moment are in convex
order exactly when their means agree and the call prices are ordered at every strike
(`convexOrder_iff_callTransform_le`). With Strassen's theorem, ordered call prices are the condition
for a martingale kernel between the two laws (`exists_martingaleKernel_iff_callTransform_le`): this
is the absence of calendar arbitrage between two maturities.

## Main results

* `ConvexOn.add_leftDeriv_zero_mul_le`: a convex function lies above its left tangent at `0`.
* `integral_convex_sub_integral_convex`: the difference of the means of a convex function under two
  laws with the same mass and mean, by the call prices.
* `ConvexOrder.of_callTransform_le`: ordered call prices and equal means give the convex order.
* `convexOrder_iff_callTransform_le`: the equivalence.
* `exists_martingaleKernel_iff_callTransform_le`: the same condition for a martingale kernel.

## References

* [M. Shaked and J. G. Shanthikumar, *Stochastic Orders*][ShakedShanthikumar2007], Theorem 3.A.1
* [V. Strassen, *The existence of probability measures with given marginals*][Strassen1965],
  Theorem 8, for the martingale step
* [P. Carr and D. Madan, *Towards a theory of volatility trading*][CarrMadan1998], for convex
  payoffs as mixtures of calls

## Tags

convex order, stop-loss order, call prices, static replication, calendar arbitrage, MSC 60E15,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set

/-- The payoff at the strike `K` of the option that is out of the money at the price `0`: the
call for `K ≥ 0` and the put for `K < 0`. -/
private noncomputable def outPayoff (K x : ℝ) : ℝ := if 0 ≤ K then max (x - K) 0 else max (K - x) 0

private theorem outPayoff_nonneg (K x : ℝ) : 0 ≤ outPayoff K x := by
  unfold outPayoff
  split_ifs <;> exact le_max_right _ _

private theorem measurable_outPayoff : Measurable fun p : ℝ × ℝ ↦ outPayoff p.1 p.2 :=
  Measurable.ite (measurableSet_le measurable_const measurable_fst)
    (by fun_prop) (by fun_prop)

/-- A convex function less its tangent at `0` is a mixture of out-of-the-money options. -/
private theorem integral_outPayoff {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) (x : ℝ) :
    Integrable (fun K ↦ outPayoff K x) hf.secondDerivMeasure ∧
      ∫ K, outPayoff K x ∂hf.secondDerivMeasure
        = f x - f 0 - derivWithin f (Iio 0) 0 * x := by
  obtain ⟨R, hR⟩ : ∃ R : ℝ, |x| < R := ⟨|x| + 1, lt_add_one _⟩
  have hR0 : 0 < R := (abs_nonneg x).trans_lt hR
  obtain ⟨hxl, hxr⟩ := abs_lt.1 hR
  set ν := hf.secondDerivMeasure.restrict (Ico (-R) R) with hν
  have : IsFiniteMeasure ν :=
    isFiniteMeasure_restrict.2 ((measure_mono Ico_subset_Icc_self).trans_lt
      isCompact_Icc.measure_lt_top).ne
  have hzero (K : ℝ) (hK : K ∉ Ico (-R) R) : outPayoff K x = 0 := by
    rw [mem_Ico, not_and_or, not_le, not_lt] at hK
    unfold outPayoff
    rcases hK with h | h
    · rw [ite_eq_right (by linarith), max_eq_right (by linarith)]
    · rw [ite_eq_left (by linarith), max_eq_right (by linarith)]
  have hm (y : ℝ) : Measurable fun K ↦ outPayoff K y :=
    measurable_outPayoff.comp (measurable_id.prodMk measurable_const)
  have hi : Integrable (fun K ↦ outPayoff K x) ν := by
    refine Integrable.of_bound (C := 2 * R) (hm x).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with K hK
    rw [Real.norm_of_nonneg (outPayoff_nonneg K x)]
    unfold outPayoff
    split_ifs <;> exact max_le (by linarith [hK.1, hK.2]) (by linarith)
  refine ⟨IntegrableOn.integrable_of_forall_notMem_eq_zero hi hzero, ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, ← hν]
  have hlip (y : ℝ) : Integrable (fun K ↦ max (y - K) 0 - max (0 - K) 0) ν := by
    refine Integrable.of_bound (C := |y - 0|) (by fun_prop) (.of_forall fun K ↦ ?_)
    rw [Real.norm_eq_abs]
    refine (abs_max_sub_max_le_abs _ _ _).trans_eq ?_
    rw [sub_sub_sub_cancel_right]
  have hind : Integrable ((Iio (0 : ℝ)).indicator fun _ ↦ x) ν :=
    (integrable_const x).indicator measurableSet_Iio
  have hsplit (K : ℝ) : outPayoff K x
      = (max (x - K) 0 - max (0 - K) 0) - (Iio (0 : ℝ)).indicator (fun _ ↦ x) K := by
    unfold outPayoff
    rcases le_or_gt 0 K with h | h
    · rw [ite_eq_left h, indicator_of_notMem (show K ∉ Iio (0 : ℝ) from not_lt.2 h),
        max_eq_right (show 0 - K ≤ 0 by linarith), sub_zero, sub_zero]
    · rw [ite_eq_right (not_le.2 h), indicator_of_mem (show K ∈ Iio (0 : ℝ) from h),
        max_eq_left (show 0 ≤ 0 - K by linarith)]
      rcases le_total x K with h' | h'
      · rw [max_eq_left (sub_nonneg.2 h'), max_eq_right (sub_nonpos.2 h')]
        ring
      · rw [max_eq_right (sub_nonpos.2 h'), max_eq_left (sub_nonneg.2 h')]
        ring
  have hmass (u : ℝ) (hl : -R ≤ u) (hr : u ≤ R) :
      ν.real (Iio u) = derivWithin f (Iio u) u - derivWithin f (Iio (-R)) (-R) := by
    have h1 : Iio u ∩ Ico (-R) R = Ico (-R) u := by
      rw [inter_comm, Ico_inter_Iio, min_eq_right hr]
    rw [measureReal_def, hν, Measure.restrict_apply measurableSet_Iio, h1,
      hf.secondDerivMeasure_Ico, ENNReal.toReal_ofReal (sub_nonneg.2 (hf.monotone_leftDeriv hl))]
  have hsub : ∫ u in (0 : ℝ)..x, ν.real (Iio u)
      = f x - f 0 - x * derivWithin f (Iio (-R)) (-R) := by
    have h1 : EqOn (fun u ↦ ν.real (Iio u))
        (fun u ↦ derivWithin f (Iio u) u - derivWithin f (Iio (-R)) (-R)) (uIcc 0 x) := by
      intro u hu
      have h2 : u ∈ Icc (-R) R :=
        ordConnected_Icc.uIcc_subset ⟨by linarith, hR0.le⟩ ⟨hxl.le, hxr.le⟩ hu
      exact hmass u h2.1 h2.2
    rw [intervalIntegral.integral_congr h1,
      intervalIntegral.integral_sub hf.monotone_leftDeriv.intervalIntegrable
        intervalIntegrable_const,
      ← hf.sub_eq_integral_leftDeriv isOpen_univ (mem_univ 0) (mem_univ x),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  simp only [hsplit]
  rw [integral_sub (hlip x) hind, integral_max_sub_max_eq, hsub,
    integral_indicator_const x measurableSet_Iio, hmass 0 (by linarith) hR0.le, smul_eq_mul]
  ring

/-- The mean of a convex function under one law, as a mixture of the means of the out-of-the-money
options. -/
private theorem integral_integral_outPayoff {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h1 : Integrable (fun x ↦ x) μ) {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) (hfi : Integrable f μ) :
    Integrable (fun K ↦ ∫ x, outPayoff K x ∂μ) hf.secondDerivMeasure ∧
      ∫ K, ∫ x, outPayoff K x ∂μ ∂hf.secondDerivMeasure
        = ∫ x, f x ∂μ - f 0 * μ.real univ - derivWithin f (Iio 0) 0 * ∫ x, x ∂μ := by
  have hfi' : Integrable (fun x ↦ f x - f 0) μ := hfi.sub (integrable_const _)
  have hg : Integrable (fun x ↦ f x - f 0 - derivWithin f (Iio 0) 0 * x) μ :=
    hfi'.sub (h1.const_mul _)
  have hp : Integrable (fun p : ℝ × ℝ ↦ outPayoff p.2 p.1) (μ.prod hf.secondDerivMeasure) := by
    refine (integrable_prod_iff
      (measurable_outPayoff.comp measurable_swap).aestronglyMeasurable).2
      ⟨.of_forall fun x ↦ (integral_outPayoff hf x).1, hg.congr (.of_forall fun x ↦ ?_)⟩
    change _ = ∫ K, ‖outPayoff K x‖ ∂hf.secondDerivMeasure
    simp only [Real.norm_of_nonneg (outPayoff_nonneg _ _), (integral_outPayoff hf x).2]
  refine ⟨hp.integral_prod_right, ?_⟩
  rw [← integral_integral_swap (f := fun x K ↦ outPayoff K x) hp]
  simp only [(integral_outPayoff hf _).2]
  rw [integral_sub hfi' (h1.const_mul _), integral_sub hfi (integrable_const _),
    integral_const, integral_const_mul, smul_eq_mul, mul_comm (μ.real univ)]

/-- **The difference of the means of a convex payoff under two laws with the same mass and mean**
is the integral of the differences of the call prices against the second derivative measure of the
payoff: `∫ f dν - ∫ f dμ = ∫ (C_ν (K) - C_μ (K)) f'' (dK)`, where `C (K)` is the integral of
`(x - K)⁺`. The measures are finite, with finite first moments, and `f` is integrable under
both. -/
theorem integral_convex_sub_integral_convex {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμ : Integrable (fun x ↦ x) μ) (hν : Integrable (fun x ↦ x) ν)
    (hmass : μ.real univ = ν.real univ) (hmean : ∫ x, x ∂μ = ∫ x, x ∂ν) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ univ f) (hfμ : Integrable f μ) (hfν : Integrable f ν) :
    Integrable (fun K ↦ ∫ x, max (x - K) 0 ∂ν - ∫ x, max (x - K) 0 ∂μ) hf.secondDerivMeasure ∧
      ∫ x, f x ∂ν - ∫ x, f x ∂μ
        = ∫ K, (∫ x, max (x - K) 0 ∂ν - ∫ x, max (x - K) 0 ∂μ) ∂hf.secondDerivMeasure := by
  have hcall {ρ : Measure ℝ} [IsFiniteMeasure ρ] (hρ : Integrable (fun x ↦ x) ρ) (K : ℝ) :
      ∫ x, outPayoff K x ∂ρ = ∫ x, max (x - K) 0 ∂ρ
        - (if 0 ≤ K then 0 else ∫ x, x ∂ρ - ρ.real univ * K) := by
    have hi : Integrable (fun x ↦ max (x - K) 0) ρ := (hρ.sub (integrable_const K)).pos_part
    split_ifs with h
    · simp only [outPayoff, ite_eq_left h, sub_zero]
    · have e (x : ℝ) : outPayoff K x = max (x - K) 0 - (x - K) := by
        rw [outPayoff, ite_eq_right h]
        rcases le_total x K with h' | h'
        · rw [max_eq_left (sub_nonneg.2 h'), max_eq_right (sub_nonpos.2 h')]
          ring
        · rw [max_eq_right (sub_nonpos.2 h'), max_eq_left (sub_nonneg.2 h')]
          ring
      have hx : Integrable (fun x ↦ x - K) ρ := hρ.sub (integrable_const K)
      simp only [e]
      rw [integral_sub hi hx, integral_sub hρ (integrable_const K), integral_const, smul_eq_mul]
  have hdiff : (fun K ↦ ∫ x, max (x - K) 0 ∂ν - ∫ x, max (x - K) 0 ∂μ)
      = fun K ↦ ∫ x, outPayoff K x ∂ν - ∫ x, outPayoff K x ∂μ := by
    funext K
    rw [hcall hν, hcall hμ, hmass, hmean]
    ring
  obtain ⟨hi1, he1⟩ := integral_integral_outPayoff hμ hf hfμ
  obtain ⟨hi2, he2⟩ := integral_integral_outPayoff hν hf hfν
  rw [hdiff]
  refine ⟨hi2.sub hi1, ?_⟩
  rw [integral_sub hi2 hi1, he1, he2, hmass, hmean]
  ring

/-- A convex function on `ℝ` lies above its left tangent at `0`. -/
theorem _root_.ConvexOn.add_leftDeriv_zero_mul_le {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) (x : ℝ) :
    f 0 + derivWithin f (Iio 0) 0 * x ≤ f x := by
  have := integral_nonneg (μ := hf.secondDerivMeasure) (f := fun K ↦ outPayoff K x)
    fun K ↦ outPayoff_nonneg K x
  rw [(integral_outPayoff hf x).2] at this
  linarith

/-- **Ordered call prices give the convex order**: two finite laws with first moments, the same mass
and the same mean are in convex order when the call prices are ordered at every strike. -/
theorem ConvexOrder.of_callTransform_le {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : Integrable (fun x ↦ x) μ) (hν : Integrable (fun x ↦ x) ν)
    (hmass : μ.real univ = ν.real univ) (hmean : ∫ x, x ∂μ = ∫ x, x ∂ν)
    (h : ∀ K, callTransform μ K ≤ callTransform ν K) : ConvexOrder μ ν := by
  intro φ hφ hφμ hφν
  rw [← sub_nonneg, (integral_convex_sub_integral_convex hμ hν hmass hmean hφ hφμ hφν).2]
  exact integral_nonneg fun K ↦ sub_nonneg.2 (h K)

/-- **Convex order is the order of the call prices at a common mean**, for two finite laws with first
moments and the same mass. -/
theorem convexOrder_iff_callTransform_le {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : Integrable (fun x ↦ x) μ) (hν : Integrable (fun x ↦ x) ν)
    (hmass : μ.real univ = ν.real univ) :
    ConvexOrder μ ν ↔
      ∫ x, x ∂μ = ∫ x, x ∂ν ∧ ∀ K, callTransform μ K ≤ callTransform ν K :=
  ⟨fun h ↦ ⟨h.integral_id_eq hμ hν, fun K ↦ h.callTransform_le K
      (hμ.sub (integrable_const K)).pos_part (hν.sub (integrable_const K)).pos_part⟩,
    fun h ↦ .of_callTransform_le hμ hν hmass h.1 h.2⟩

/-- **Two laws are the marginals of a martingale step exactly when the call prices are ordered.** For
probability laws `μ` and `ν` on `ℝ` with first moments there is a Markov kernel with barycentre `x`
at `μ`-almost every `x` that carries `μ` to `ν` if and only if the means agree and the call price of
`μ` is at most that of `ν` at every strike. -/
theorem exists_martingaleKernel_iff_callTransform_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : Integrable (fun x ↦ x) μ) (hν : Integrable (fun x ↦ x) ν) :
    (∃ κ : Kernel ℝ ℝ, IsMarkovKernel κ ∧ κ ∘ₘ μ = ν ∧
      ∀ᵐ x ∂μ, Integrable id (κ x) ∧ ∫ y, y ∂(κ x) = x) ↔
      ∫ x, x ∂μ = ∫ x, x ∂ν ∧ ∀ K, callTransform μ K ≤ callTransform ν K :=
  (convexOrder_iff_exists_martingaleKernel hμ hν).symm.trans
    (convexOrder_iff_callTransform_le hμ hν (by simp only [probReal_univ]))

end MathFinLib
