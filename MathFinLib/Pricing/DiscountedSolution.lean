/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoFormulaTime
public import MathFinLib.Probability.Martingales.BoundedLocalMartingale

/-!
# The discounted solution of the pricing equation along a diffusion state

Let `Y = localState hB y a hL` be a state driven by a Brownian family, with continuous adapted
drift `a` and diffusion `b`, and let `u(t,x)` be `C^{1,2}`.  If `u` solves

`∂ₜu + ∑ᵢ aᵢ ∂ᵢu + ½ ∑ᵢₖ (∑ₘ bᵢₘ bₖₘ) ∂ᵢ∂ₖu - r u = 0`

along the state, then `e^{-rt} u(t,Y_t) - u(0,y)`, frozen at the horizon `T`, has a version that
is a continuous local martingale.  If `u` is moreover bounded along the state, it is a martingale
and `E[e^{-rT} u(T,Y_T)] = E[u(0,y)]`.

The coefficients are processes, so they need not be functions of the state.  The law is the one
under which `B` is a Brownian family: for a price, a risk-neutral one, with `a` the risk-neutral
drift.  The function `u` is given; its existence is not proved here.

## Main results

* `exists_isLocalMartingale_discounted_of_pde`
* `integral_discounted_eq_of_pde`

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Theorem 5.7.6
* [B. Øksendal, *Stochastic Differential Equations*][Oksendal2003], Theorem 8.2.1

## Tags

pricing equation, local martingale, Feynman–Kac formula, diffusion, MSC 91G20, MSC 60G44, JEL G13
-/

@[expose] public section

noncomputable section
namespace MathFinLib.FilteredIto.CommonIto

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal ENNReal Topology

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {ι J : Type*} [Fintype J] [Fintype ι] [DecidableEq ι]
  {B : J → ℝ≥0 → Ω → ℝ} {y : ι → Ω → ℝ} {a : ι → ℝ≥0 → Ω → ℝ} {b : ι → J → ℝ≥0 → Ω → ℝ}

/-- **The discounted solution of the pricing equation is a local martingale.** -/
theorem exists_isLocalMartingale_discounted_of_pde (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hy : ∀ i, Measurable[ℱ 0] (y i))
    (ha : ∀ i, StronglyAdapted ℱ (a i)) (haCont : ∀ i ω, Continuous fun t ↦ a i t ω)
    (hb : ∀ i j, StronglyAdapted ℱ (b i j)) (hbCont : ∀ i j ω, Continuous fun t ↦ b i j t ω)
    {u u_t : ℝ × (ι → ℝ) → ℝ} {u_x : ι → ℝ × (ι → ℝ) → ℝ} {u_xx : ι → ι → ℝ × (ι → ℝ) → ℝ}
    (hu_t : ∀ p, HasLineDerivAt ℝ u (u_t p) p (1, 0))
    (hu_x : ∀ i p, HasLineDerivAt ℝ u (u_x i p) p (0, Pi.single i 1))
    (hu_xx : ∀ i k p, HasLineDerivAt ℝ (u_x i) (u_xx i k p) p (0, Pi.single k 1))
    (huc : Continuous u) (hu_tc : Continuous u_t) (hu_xc : ∀ i, Continuous (u_x i))
    (hu_xxc : ∀ i k, Continuous (u_xx i k)) (r : ℝ) :
    let hL : ∀ i j, PathwiseSquareIntegrable ℱ T (b i j) :=
      fun i j ↦ PathwiseSquareIntegrable.ofContinuous (hb i j) (hbCont i j)
    let Y := localState hB y a hL
    (∀ᵐ ω ∂μ, ∀ s ∈ Set.Ioc 0 T, u_t ((s : ℝ), fun k ↦ Y k s ω)
      + ∑ i, u_x i ((s : ℝ), fun k ↦ Y k s ω) * a i s ω
      + (1 / 2) * ∑ i, ∑ k, u_xx i k ((s : ℝ), fun k ↦ Y k s ω) * ∑ m, b i m s ω * b k m s ω
      - r * u ((s : ℝ), fun k ↦ Y k s ω) = 0) →
    ∃ M : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous fun t ↦ M t ω) ∧ StronglyAdapted ℱ M ∧
      IsLocalMartingale M ℱ μ ∧
      ∀ᵐ ω ∂μ, ∀ t, M t ω
        = Real.exp (-r * (min t T : ℝ≥0)) * u (((min t T : ℝ≥0) : ℝ), fun i ↦ Y i (min t T) ω)
          - u (0, fun i ↦ y i ω) := by
  intro hL Y hpde
  -- the discounted function and its derivatives
  let D (p : ℝ × (ι → ℝ)) : ℝ := Real.exp (-r * p.1)
  have hDc : Continuous D := Real.continuous_exp.comp (continuous_const.mul continuous_fst)
  have ht (p : ℝ × (ι → ℝ)) : HasLineDerivAt ℝ (fun p ↦ D p * u p)
      (D p * (u_t p - r * u p)) p (1, 0) := by
    have hD : HasDerivAt (fun s : ℝ ↦ D (p + s • (1, 0))) (D p * -r) 0 := by
      have h := (((hasDerivAt_id' (0 : ℝ)).const_add p.1).const_mul (-r)).exp
      simpa [D] using h
    refine (hD.mul (hu_t p)).congr_deriv ?_
    simp only [zero_smul, add_zero]
    ring
  have hspace {v v' : ℝ × (ι → ℝ) → ℝ} {i : ι}
      (hv : ∀ p, HasLineDerivAt ℝ v (v' p) p (0, Pi.single i 1)) (p : ℝ × (ι → ℝ)) :
      HasLineDerivAt ℝ (fun p ↦ D p * v p) (D p * v' p) p (0, Pi.single i 1) := by
    have h := (hv p).const_mul (D p)
    simpa [HasLineDerivAt, D] using h
  obtain ⟨M, hMc, hMa, hM, hMeq⟩ := exists_isLocalMartingale_of_localState_time_drift_eq_zero
    (T := T) h0 hB hBc hy ha haCont hb hbCont (f := fun p ↦ D p * u p)
    (f_t := fun p ↦ D p * (u_t p - r * u p)) (f_x := fun i p ↦ D p * u_x i p)
    (f_xx := fun i k p ↦ D p * u_xx i k p) ht (fun i ↦ hspace (hu_x i))
    (fun i k ↦ hspace (hu_xx i k)) (hDc.mul huc)
    (hDc.mul (hu_tc.sub (continuous_const.mul huc))) (fun i ↦ hDc.mul (hu_xc i))
    (fun i k ↦ hDc.mul (hu_xxc i k)) (by
      filter_upwards [hpde] with ω h s hs
      refine Eq.trans ?_ ((congrArg (D ((s : ℝ), fun k ↦ Y k s ω) * ·) (h s hs)).trans
        (mul_zero _))
      simp only [Y, mul_assoc, ← Finset.mul_sum]
      ring)
  refine ⟨M, hMc, hMa, hM, ?_⟩
  filter_upwards [hMeq] with ω h t
  rw [h t]
  simp [D, Y]

/-- **The price as an expectation.** If the solution of the pricing equation is bounded along the
state, its discounted value at the horizon has the expectation of its value at time zero. -/
theorem integral_discounted_eq_of_pde (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hy : ∀ i, Measurable[ℱ 0] (y i))
    (ha : ∀ i, StronglyAdapted ℱ (a i)) (haCont : ∀ i ω, Continuous fun t ↦ a i t ω)
    (hb : ∀ i j, StronglyAdapted ℱ (b i j)) (hbCont : ∀ i j ω, Continuous fun t ↦ b i j t ω)
    {u u_t : ℝ × (ι → ℝ) → ℝ} {u_x : ι → ℝ × (ι → ℝ) → ℝ} {u_xx : ι → ι → ℝ × (ι → ℝ) → ℝ}
    (hu_t : ∀ p, HasLineDerivAt ℝ u (u_t p) p (1, 0))
    (hu_x : ∀ i p, HasLineDerivAt ℝ u (u_x i p) p (0, Pi.single i 1))
    (hu_xx : ∀ i k p, HasLineDerivAt ℝ (u_x i) (u_xx i k p) p (0, Pi.single k 1))
    (huc : Continuous u) (hu_tc : Continuous u_t) (hu_xc : ∀ i, Continuous (u_x i))
    (hu_xxc : ∀ i k, Continuous (u_xx i k)) {r C : ℝ} :
    let hL : ∀ i j, PathwiseSquareIntegrable ℱ T (b i j) :=
      fun i j ↦ PathwiseSquareIntegrable.ofContinuous (hb i j) (hbCont i j)
    let Y := localState hB y a hL
    (∀ᵐ ω ∂μ, ∀ s ∈ Set.Ioc 0 T, u_t ((s : ℝ), fun k ↦ Y k s ω)
      + ∑ i, u_x i ((s : ℝ), fun k ↦ Y k s ω) * a i s ω
      + (1 / 2) * ∑ i, ∑ k, u_xx i k ((s : ℝ), fun k ↦ Y k s ω) * ∑ m, b i m s ω * b k m s ω
      - r * u ((s : ℝ), fun k ↦ Y k s ω) = 0) →
    (∀ᵐ ω ∂μ, ∀ s ≤ T, |u ((s : ℝ), fun k ↦ Y k s ω)| ≤ C) →
    (∀ᵐ ω ∂μ, |u (0, fun i ↦ y i ω)| ≤ C) →
    ∫ ω, Real.exp (-r * T) * u ((T : ℝ), fun i ↦ Y i T ω) ∂μ
      = ∫ ω, u (0, fun i ↦ y i ω) ∂μ := by
  intro hL Y hpde hbdd hbdd0
  obtain ⟨M, -, hMa, hM, hMeq⟩ := exists_isLocalMartingale_discounted_of_pde (T := T) h0 hB hBc hy
    ha haCont hb hbCont hu_t hu_x hu_xx huc hu_tc hu_xc hu_xxc r hpde
  have hbound : ∀ᵐ ω ∂μ, ∀ t, ‖M t ω‖ ≤ Real.exp (|r| * T) * C + C := by
    filter_upwards [hMeq, hbdd, hbdd0] with ω h hC hC0 t
    have ht : min t T ≤ T := min_le_right _ _
    rw [h t, Real.norm_eq_abs]
    refine (abs_sub _ _).trans (add_le_add ?_ hC0)
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul (Real.exp_le_exp.mpr ?_) (hC _ ht) (abs_nonneg _) (Real.exp_pos _).le
    calc -r * (min t T : ℝ≥0) ≤ |r| * (min t T : ℝ≥0) :=
          mul_le_mul_of_nonneg_right (neg_le_abs r) (NNReal.coe_nonneg _)
      _ ≤ |r| * T := mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) (abs_nonneg r)
  have hMart : Martingale M ℱ μ := by
    refine Locally.martingale_of_dominated (Locally.mono (fun _ h ↦ h.1) hM) hMa fun t ↦ ?_
    exact ⟨fun _ ↦ Real.exp (|r| * T) * C + C, integrable_const _,
      hbound.mono fun ω h s _ ↦ h s⟩
  have hmean : ∫ ω, M T ω ∂μ = 0 := by
    have h := hMart.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ T) MeasurableSet.univ
    simp only [Measure.restrict_univ] at h
    rw [← h]
    refine integral_eq_zero_of_ae ?_
    have hy0 : ∀ᵐ ω ∂μ, ∀ i, Y i 0 ω = y i ω := by
      refine ae_all_iff.mpr fun i ↦ ?_
      filter_upwards [ae_all_iff.mpr fun j ↦ localItoMod_zero_ae (hB.filtered j) (hBc j)
        (hL i j)] with ω h
      change y i ω + MathFinLib.AdaptedDrift.driftPath (a i) 0 ω + ∑ j, _ = y i ω
      rw [Finset.sum_eq_zero fun j _ ↦ h j]
      simp [MathFinLib.AdaptedDrift.driftPath]
    filter_upwards [hMeq, hy0] with ω h h0'
    have hstart : (fun i ↦ localState hB y a hL i 0 ω) = fun i ↦ y i ω := funext h0'
    rw [h 0]
    simp [hstart]
  have hint : Integrable (fun ω ↦ u (0, fun i ↦ y i ω)) μ := by
    refine Integrable.of_bound (huc.measurable.comp (measurable_const.prodMk
      (Measurable.of_eval fun i ↦ (hy i).mono (ℱ.le 0) le_rfl))).aestronglyMeasurable C ?_
    exact hbdd0.mono fun ω h ↦ (Real.norm_eq_abs _).trans_le h
  have hsplit : (fun ω ↦ Real.exp (-r * T) * u ((T : ℝ), fun i ↦ Y i T ω))
      =ᵐ[μ] fun ω ↦ M T ω + u (0, fun i ↦ y i ω) := by
    filter_upwards [hMeq] with ω h
    rw [h T, min_self, sub_add_cancel]
  rw [integral_congr_ae hsplit, integral_add (hMart.integrable T) hint, hmean, zero_add]

end MathFinLib.FilteredIto.CommonIto
