/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import MathFinLib.Probability.Laws.CallTransform
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Convex order

A law `μ` on a real vector space is below `ν` in **convex order**, `μ ≤cx ν`, when
`∫ φ dμ ≤ ∫ φ dν` for every convex `φ`. Spreading mass out (a mean-preserving spread) moves a law
up. The order compares risk at a fixed mean: the identity and its negative are convex, so ordered
laws with a first moment have the same mean. Martingale couplings, peacocks and the best-case
aggregation of risks are stated in it. Jensen's inequality and the equality of the means hold for
vector-valued laws; the results on calls, puts and supports are for laws on `ℝ`.

The definition quantifies over the convex `φ` integrable under both laws. The results below use
three families of convex functions: the identity, the calls `(x − K)⁺` and the puts `(K − x)⁺`.
A call with price zero under `ν` pins `ν` below its strike, so convex order passes bounds on the
support down: when the calls and puts at the bounds are integrable under both laws, `μ ≤cx ν`
lives inside every interval `ν` lives in.

## Main definitions

* `ConvexOrder μ ν`: `∫ φ dμ ≤ ∫ φ dν` for every convex `φ` integrable under both.

## Main results

* `ConvexOrder.refl`: every law is below itself.
* `ConvexOrder.dirac_integral_le`: the point mass at the mean is below the law (Jensen's
  inequality). It is the smallest law with that mean.
* `ConvexOrder.integral_id_eq`: ordered laws with a first moment have the same mean.
* `ConvexOrder.callTransform_le`, `ConvexOrder.integral_put_le`: ordered laws have ordered call
  and put prices at every strike.
* `ConvexOrder.ae_le_of_ae_le`, `ConvexOrder.ae_ge_of_ae_ge`: if `ν` lives below (above) `t`, so
  does every `μ ≤cx ν`.
* `integrable_of_ae_mem_Icc`: a continuous function is integrable against a finite law on a
  compact interval, which supplies the integrability hypotheses for laws of bounded support.

## References

* [M. Shaked and J. G. Shanthikumar, *Stochastic Orders*][ShakedShanthikumar2007], Ch. 3
* [C. Bernard, X. Jiang and R. Wang, *Risk aggregation with dependence
  uncertainty*][BernardJiangWang2014]

## Tags

convex order, stochastic order, mean-preserving spread, stop-loss order, call prices, risk
aggregation, MSC 60E15, MSC 91G70, JEL G32
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory Set

/-- **Convex order**: `μ ≤cx ν` when `∫ φ dμ ≤ ∫ φ dν` for every convex `φ : E → ℝ`
integrable under both laws. -/
def ConvexOrder {E : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E]
    (μ ν : Measure E) : Prop :=
  ∀ ⦃φ : E → ℝ⦄, ConvexOn ℝ univ φ → Integrable φ μ → Integrable φ ν →
    ∫ x, φ x ∂μ ≤ ∫ x, φ x ∂ν

/-- A continuous function is integrable against a finite law that lives on `[a, b]`. -/
lemma integrable_of_ae_mem_Icc {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ}
    (hf : Continuous f) {a b : ℝ} (h : ∀ᵐ x ∂μ, x ∈ Icc a b) : Integrable f μ := by
  have := hf.integrableOn_Icc (μ := μ) (a := a) (b := b)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem h] at this

namespace ConvexOrder

section Vector

variable {E : Type*}

lemma refl [AddCommGroup E] [Module ℝ E] [MeasurableSpace E] (μ : Measure E) : ConvexOrder μ μ :=
  fun _ _ _ _ ↦ le_rfl

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- **Jensen's inequality, in convex order**: the point mass at the mean of a law is below the
law. A convex function is continuous in finite dimension, so `ConvexOn.map_integral_le` applies. -/
lemma dirac_integral_le [FiniteDimensional ℝ E] [BorelSpace E] (ν : Measure E)
    [IsProbabilityMeasure ν] (hν : Integrable id ν) :
    ConvexOrder (Measure.dirac (∫ x, x ∂ν)) ν := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  intro φ hφ _ hφν
  rw [integral_dirac]
  exact hφ.map_integral_le (by simpa using hφ.continuousOn_interior) isClosed_univ
    (ae_of_all _ fun _ ↦ mem_univ _) hν hφν

/-- **Spreading a law away from its mean moves it up in convex order.** With `m` the mean of `ν` and
`0 ≤ a ≤ b`, the law of `m + a (Y - m)` is below the law of `m + b (Y - m)`: the first variable is
the average of the second and of the constant `m`, with weights `a / b` and `1 - a / b`. -/
lemma map_add_smul_sub_mono [FiniteDimensional ℝ E] [BorelSpace E] {ν : Measure E}
    [IsProbabilityMeasure ν] (hν : Integrable id ν) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ConvexOrder (ν.map fun y ↦ ∫ x, x ∂ν + a • (y - ∫ x, x ∂ν))
      (ν.map fun y ↦ ∫ x, x ∂ν + b • (y - ∫ x, x ∂ν)) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hν' : Integrable (fun y : E ↦ y) ν := hν
  set m : E := ∫ x, x ∂ν with hm
  have hg (c : ℝ) : AEMeasurable (fun y : E ↦ m + c • (y - m)) ν :=
    (by fun_prop : Continuous fun y : E ↦ m + c • (y - m)).aemeasurable
  intro φ hφ hφa hφb
  have hc : Continuous φ := continuousOn_univ.1 (hφ.continuousOn isOpen_univ)
  replace hφa : Integrable (fun y ↦ φ (m + a • (y - m))) ν :=
    (integrable_map_measure hc.aestronglyMeasurable (hg a)).1 hφa
  replace hφb : Integrable (fun y ↦ φ (m + b • (y - m))) ν :=
    (integrable_map_measure hc.aestronglyMeasurable (hg b)).1 hφb
  rw [integral_map (hg a) hc.aestronglyMeasurable, integral_map (hg b) hc.aestronglyMeasurable]
  obtain rfl | hb := (ha.trans hab).eq_or_lt
  · rw [le_antisymm hab ha]
  have hd : Integrable (fun y : E ↦ b • (y - m)) ν := (hν'.sub (integrable_const m)).smul b
  have hmean : ∫ y, (m + b • (y - m)) ∂ν = m := by
    rw [integral_add (integrable_const _) hd, integral_smul, integral_sub hν' (integrable_const m)]
    simp [← hm]
  have hjensen : φ m ≤ ∫ y, φ (m + b • (y - m)) ∂ν := by
    have := hφ.map_integral_le hc.continuousOn isClosed_univ (ae_of_all _ fun _ ↦ mem_univ _)
      ((integrable_const m).add hd) hφb
    change φ (∫ y, (m + b • (y - m)) ∂ν) ≤ _ at this
    rwa [hmean] at this
  have ha1 : 0 ≤ 1 - a / b := sub_nonneg.2 (div_le_one_of_le₀ hab hb.le)
  have hpt (y : E) : φ (m + a • (y - m)) ≤ a / b * φ (m + b • (y - m)) + (1 - a / b) * φ m := by
    have hy : m + a • (y - m) = (a / b) • (m + b • (y - m)) + (1 - a / b) • m := by
      rw [smul_add, smul_smul, div_mul_cancel₀ _ hb.ne']
      module
    rw [hy]
    exact hφ.2 (mem_univ _) (mem_univ _) (div_nonneg ha hb.le) ha1 (by ring)
  calc ∫ y, φ (m + a • (y - m)) ∂ν
      ≤ ∫ y, (a / b * φ (m + b • (y - m)) + (1 - a / b) * φ m) ∂ν :=
        integral_mono hφa ((hφb.const_mul _).add (integrable_const _)) hpt
    _ = a / b * ∫ y, φ (m + b • (y - m)) ∂ν + (1 - a / b) * φ m := by
        rw [integral_add (hφb.const_mul _) (integrable_const _), integral_const_mul]
        simp
    _ ≤ ∫ y, φ (m + b • (y - m)) ∂ν := by
        linarith [mul_le_mul_of_nonneg_left hjensen ha1]

/-- **Ordered laws have equal means.** A continuous linear functional and its negative are both
convex, and functionals separate points. -/
lemma integral_id_eq [CompleteSpace E] {μ ν : Measure E} (h : ConvexOrder μ ν)
    (hμ : Integrable id μ) (hν : Integrable id ν) : ∫ x, x ∂μ = ∫ x, x ∂ν := by
  have key (l : E →L[ℝ] ℝ) : l (∫ x, id x ∂μ) ≤ l (∫ x, id x ∂ν) := by
    rw [← l.integral_comp_comm hμ, ← l.integral_comp_comm hν]
    exact h (l.toLinearMap.convexOn convex_univ) (l.integrable_comp hμ) (l.integrable_comp hν)
  rw [← sub_eq_zero]
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun l ↦ ?_
  rw [map_sub, sub_eq_zero]
  exact le_antisymm (key l) (neg_le_neg_iff.1 (key (-l)))

end Vector

variable {μ ν : Measure ℝ}

/-- **Ordered laws have ordered call prices**: `callTransform μ K ≤ callTransform ν K`. -/
lemma callTransform_le (h : ConvexOrder μ ν) (K : ℝ)
    (hμ : Integrable (fun x ↦ max (x - K) 0) μ) (hν : Integrable (fun x ↦ max (x - K) 0) ν) :
    callTransform μ K ≤ callTransform ν K :=
  h (convexOn_call_payoff_spot K) hμ hν

/-- **Ordered laws have ordered put prices**: `∫ (K − x)⁺ dμ ≤ ∫ (K − x)⁺ dν`. -/
lemma integral_put_le (h : ConvexOrder μ ν) (K : ℝ)
    (hμ : Integrable (fun x ↦ max (K - x) 0) μ) (hν : Integrable (fun x ↦ max (K - x) 0) ν) :
    ∫ x, max (K - x) 0 ∂μ ≤ ∫ x, max (K - x) 0 ∂ν :=
  h (convexOn_call_payoff K) hμ hν

/-- **Convex order passes an upper bound of the support down.** If `ν` lives on `(-∞, t]`, the
call struck at `t` is worth nothing under `ν`, hence under `μ ≤cx ν`, so `μ` lives there too. -/
lemma ae_le_of_ae_le (h : ConvexOrder μ ν) {t : ℝ}
    (hμ : Integrable (fun x ↦ max (x - t) 0) μ) (hν : Integrable (fun x ↦ max (x - t) 0) ν)
    (ht : ∀ᵐ x ∂ν, x ≤ t) : ∀ᵐ x ∂μ, x ≤ t := by
  have h0 : callTransform ν t = 0 :=
    integral_eq_zero_of_ae (ht.mono fun x hx ↦ max_eq_right (sub_nonpos.2 hx))
  have hμ0 : ∫ x, max (x - t) 0 ∂μ = 0 :=
    le_antisymm ((h.callTransform_le t hμ hν).trans_eq h0) (callTransform_nonneg (ρ := μ) t)
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ le_max_right _ _) hμ).1 hμ0]
    with x hx
  exact sub_nonpos.1 (max_eq_right_iff.1 hx)

/-- **Convex order passes a lower bound of the support down**, through the put struck at `t`. -/
lemma ae_ge_of_ae_ge (h : ConvexOrder μ ν) {t : ℝ}
    (hμ : Integrable (fun x ↦ max (t - x) 0) μ) (hν : Integrable (fun x ↦ max (t - x) 0) ν)
    (ht : ∀ᵐ x ∂ν, t ≤ x) : ∀ᵐ x ∂μ, t ≤ x := by
  have h0 : ∫ x, max (t - x) 0 ∂ν = 0 :=
    integral_eq_zero_of_ae (ht.mono fun x hx ↦ max_eq_right (sub_nonpos.2 hx))
  have hμ0 : ∫ x, max (t - x) 0 ∂μ = 0 :=
    le_antisymm ((h.integral_put_le t hμ hν).trans_eq h0)
      (integral_nonneg fun _ ↦ le_max_right _ _)
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ le_max_right _ _) hμ).1 hμ0]
    with x hx
  exact sub_nonpos.1 (max_eq_right_iff.1 hx)

end ConvexOrder

end MathFinLib
