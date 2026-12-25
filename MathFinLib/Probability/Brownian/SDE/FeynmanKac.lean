/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoProcess
public import MathFinLib.Probability.Brownian.SDE.ItoExpectation
public import MathFinLib.Probability.Brownian.SDE.ScalarSolution

/-!
# The Feynman–Kac formula

Let `dXⁱ = aⁱ dt + ∑ⱼ σⁱʲ dBʲ` on `[0, T]` for finitely many `i`, and let `ρ` be a rate, a
predictable process that is integrable in time. If `u(t, x)` satisfies

`∂ₜu + ∑ᵢ aⁱ ∂ᵢu + ½ ∑ᵢₖ (∑ⱼ σⁱʲ σᵏʲ) ∂ᵢₖu = ρ u`

along the path of `X` before `T`, then `e^{-∫₀ᵗ ρ ds} u(t, X_t)` has no drift. On a filtration that
contains the null sets at time zero it therefore agrees almost surely with a continuous local
martingale. If it is dominated by an integrable variable, then

`E[e^{-∫₀ᵀ ρ ds} u(T, X_T) | ℱ_t] = e^{-∫₀ᵗ ρ ds} u(t, X_t)` for `t ≤ T`.

This is one theorem for every model whose state is an Itô process. The coefficients and the rate
are processes, so they can be functions of time and of the state, and the state can have any finite
number of coordinates and of Brownian motions. For the solution of a stochastic differential
equation the condition on `u` is the backward equation, asked on a set `D` that the solution does
not leave (`IsSDESolution.condExp_discounted_eq`). If `D` contains a boundary that the solution can
reach, the equation and the derivatives of `u` are asked for there too.

## Where the hypotheses are used

* **The derivatives of `u` are asked for before `T` only**, on an open set that contains the path.
  At `T` the values `u(t, X_t)` have to converge, so the terminal value may have a kink.
* **The discounted value is dominated by an integrable variable.** A bounded `u` with a rate that is
  bounded below is the simplest case (`abs_exp_neg_driftPath_mul_le`); a `u` that grows with the
  state is allowed when the maximum of the state is integrable to the right power.
* **The filtration need not contain the null sets.** The proof adds them, and the conditional
  expectation does not see them.

This is the verification direction: `u` is given. That the conditional expectation of a payoff is
such a function is proved in `MathFinLib.Probability.Brownian.SDE.FeynmanKacConstruction` for smooth
coefficients, a smooth payoff and a constant rate.

## Main results

* `HasItoDifferential.exp_neg_driftPath_mul_comp`: the differential of `e^{-∫ ρ} u(t, X_t)`.
* `HasItoDifferential.exists_isLocalMartingale_discounted`: without drift it is a local martingale.
* `HasItoDifferential.condExp_discounted_eq`, `HasItoDifferential.integral_discounted_eq`: the
  Feynman–Kac formula, conditional and at time zero.
* `IsSDESolution.condExp_discounted_eq`, `IsSDESolution.integral_discounted_eq`: the formula for
  the solution of `dX = b(t, X) dt + σ(t, X) dB` with the rate `c(t, X)`.
* `IsScalarSDESolution.condExp_discounted_eq`, `IsScalarSDESolution.integral_discounted_eq`: the
  same for one real process, with the equation written with ordinary derivatives.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Theorem 5.7.6
* [B. Oksendal, *Stochastic Differential Equations*][Oksendal2003], Theorem 8.2.1

## Tags

Feynman–Kac formula, backward Kolmogorov equation, pricing equation, discount factor, killing rate,
verification theorem, Itô process, MSC 60H10, MSC 60H30, MSC 35K10, MSC 91G20
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.AdaptedDrift (driftPath driftPath_zero driftPath_const)
open MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonNoise
open MathFinLib.FilteredIto.CommonIto (itoDriftND)
open MathFinLib.FilteredIto.CommonPredictable (timeMeasureT)
open scoped NNReal ENNReal

namespace MathFinLib

variable {Ω ι J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [Fintype ι] [DecidableEq ι] [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
  {T : ℝ≥0} {hB : IsBrownianFamily B ℱ μ}

/-! ### A bound for the discounted value -/

omit [IsProbabilityMeasure μ] [Fintype ι] [DecidableEq ι] [Fintype J] mΩ in
/-- With a rate at least `-K` on `(0, t]`, and `t ≤ T`, the discounted value of a quantity at most
`C` in absolute value is at most `e^{|K| T} C`. -/
theorem abs_exp_neg_driftPath_mul_le {ρ : ℝ≥0 → Ω → ℝ} {ω : Ω} {t : ℝ≥0} (ht : t ≤ T)
    (hi : IntegrableOn (fun s ↦ ρ s ω) (Ioc 0 t) timeMeasure) {K C x : ℝ}
    (hK : ∀ s ∈ Ioc 0 t, -K ≤ ρ s ω) (hx : |x| ≤ C) :
    |Real.exp (-driftPath ρ t ω) * x| ≤ Real.exp (|K| * T) * C := by
  have h1 : -|K| * t ≤ driftPath ρ t ω := by
    have h2 : ∫ _ in Ioc 0 t, -|K| ∂timeMeasure = -|K| * t := by
      rw [setIntegral_const, measureReal_def, timeMeasure_Ioc, NNReal.coe_zero, sub_zero,
        ENNReal.toReal_ofReal t.coe_nonneg, smul_eq_mul, mul_comm]
    rw [← h2]
    exact setIntegral_mono_on (integrableOn_const (by
      rw [timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top)) hi measurableSet_Ioc fun s hs ↦
        (neg_le_neg (le_abs_self K)).trans (hK s hs)
  have h3 : |K| * t ≤ |K| * T := mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 ht) (abs_nonneg K)
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul (Real.exp_le_exp.2 (by linarith)) hx (abs_nonneg _) (Real.exp_pos _).le

namespace HasItoDifferential

variable {X a : ι → ℝ≥0 → Ω → ℝ} {σ : ι → J → ℝ≥0 → Ω → ℝ} {ρ : ℝ≥0 → Ω → ℝ}
  {u u_t : ℝ × (ι → ℝ) → ℝ} {u_x : ι → ℝ × (ι → ℝ) → ℝ} {u_xx : ι → ι → ℝ × (ι → ℝ) → ℝ}
  {U : Set (ℝ × (ι → ℝ))}

/-! ### The discounted value as an Itô process -/

/-- **The differential of the discounted value.** With `D_t = e^{-∫₀ᵗ ρ ds}` and `u` of class
`C^{1,2}` on an open set that `(t, X_t)` does not leave, `d(D u(t, X))` has the drift
`D (∂ₜu + ∑ᵢ aⁱ ∂ᵢu + ½ ∑ᵢₖ (∑ⱼ σⁱʲ σᵏʲ) ∂ᵢₖu - ρ u)` and the noise `D ∑ᵢ ∂ᵢu σⁱʲ`. -/
theorem exp_neg_driftPath_mul_comp (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hX : ∀ i, HasItoDifferential hB T (X i) (a i) (σ i))
    (hρ : PredictableMemLp ℱ μ T 1 ρ) (hU : IsOpen U) (hu : HasC12On u u_t u_x u_xx U)
    (hXU : ∀ᵐ ω ∂μ, ∀ t ≤ T, ((t : ℝ), fun i ↦ X i t ω) ∈ U) :
    HasItoDifferential hB T
      (fun t ω ↦ Real.exp (-driftPath ρ t ω) * u ((t : ℝ), fun i ↦ X i t ω))
      (fun s ω ↦ Real.exp (-driftPath ρ s ω)
        * (itoDriftND u_t u_x u_xx ((s : ℝ), fun i ↦ X i s ω) (fun i ↦ a i s ω)
            (fun i j ↦ σ i j s ω) - ρ s ω * u ((s : ℝ), fun i ↦ X i s ω)))
      fun j s ω ↦ Real.exp (-driftPath ρ s ω)
        * ∑ i, u_x i ((s : ℝ), fun k ↦ X k s ω) * σ i j s ω := by
  have hR : HasItoDifferential hB T (driftPath ρ) ρ fun _ _ _ ↦ 0 :=
    .of_driftPath hB hBc (x := fun _ ↦ 0) measurable_const hρ
      (ae_of_all _ fun _ _ _ ↦ (zero_add _).symm)
  have hd (x : ℝ) : deriv (fun x ↦ Real.exp (-x)) x = -Real.exp (-x) :=
    (hasDerivAt_neg' x).exp.deriv.trans (mul_neg_one _)
  have hD := comp_scalar hBc h0 hR isOpen_univ (g := fun x ↦ Real.exp (-x))
    (by fun_prop : ContDiff ℝ 2 fun x : ℝ ↦ Real.exp (-x)).contDiffOn
    (ae_of_all _ fun _ _ _ ↦ mem_univ _)
  refine (mul hBc h0 hD (comp_time_of_isOpen hBc h0 hX hU hu hXU)).congr
    (ae_of_all _ fun _ _ _ ↦ rfl) (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_)
    fun j ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_
  · simp only [hd, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    ring
  · simp only [mul_zero, add_zero]

/-- Along a solution of the equation the discounted value has no drift. -/
private lemma discounted_of_pde (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hX : ∀ i, HasItoDifferential hB T (X i) (a i) (σ i))
    (hρ : PredictableMemLp ℱ μ T 1 ρ) (hU : IsOpen U) (hu : HasC12On u u_t u_x u_xx U)
    (hXU : ∀ᵐ ω ∂μ, ∀ t ≤ T, ((t : ℝ), fun i ↦ X i t ω) ∈ U)
    (hpde : ∀ᵐ ω ∂μ, ∀ᵐ (s : ℝ≥0) ∂timeMeasureT T,
      itoDriftND u_t u_x u_xx ((s : ℝ), fun i ↦ X i s ω) (fun i ↦ a i s ω) (fun i j ↦ σ i j s ω)
        = ρ s ω * u ((s : ℝ), fun i ↦ X i s ω)) :
    HasItoDifferential hB T
      (fun t ω ↦ Real.exp (-driftPath ρ t ω) * u ((t : ℝ), fun i ↦ X i t ω)) (fun _ _ ↦ 0)
      fun j s ω ↦ Real.exp (-driftPath ρ s ω)
        * ∑ i, u_x i ((s : ℝ), fun k ↦ X k s ω) * σ i j s ω := by
  refine (exp_neg_driftPath_mul_comp hBc h0 hX hρ hU hu hXU).congr
    (ae_of_all _ fun _ _ _ ↦ rfl) ?_ fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl
  filter_upwards [hpde] with ω h
  filter_upwards [h] with s hs
  simp only [hs, sub_self, mul_zero]

/-- **The discounted solution of the pricing equation is a local martingale.** Let `u` be of class
`C^{1,2}` on an open set that `(t, X_t)` does not leave during `[0, T]`, with
`∂ₜu + ∑ᵢ aⁱ ∂ᵢu + ½ ∑ᵢₖ (∑ⱼ σⁱʲ σᵏʲ) ∂ᵢₖu = ρ u` along the path. Then, on a filtration that
contains the null sets at time zero, `e^{-∫₀ᵗ ρ ds} u(t, X_t) - u(0, X_0)` agrees on `[0, T]`,
almost surely, with a continuous local martingale that starts at zero. Nothing is asked of the size
of `u`. -/
theorem exists_isLocalMartingale_discounted (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hX : ∀ i, HasItoDifferential hB T (X i) (a i) (σ i))
    (hρ : PredictableMemLp ℱ μ T 1 ρ) (hU : IsOpen U) (hu : HasC12On u u_t u_x u_xx U)
    (hXU : ∀ᵐ ω ∂μ, ∀ t ≤ T, ((t : ℝ), fun i ↦ X i t ω) ∈ U)
    (hpde : ∀ᵐ ω ∂μ, ∀ᵐ (s : ℝ≥0) ∂timeMeasureT T,
      itoDriftND u_t u_x u_xx ((s : ℝ), fun i ↦ X i s ω) (fun i ↦ a i s ω) (fun i j ↦ σ i j s ω)
        = ρ s ω * u ((s : ℝ), fun i ↦ X i s ω)) :
    ∃ M : ℝ≥0 → Ω → ℝ, IsLocalMartingale M ℱ μ ∧ StronglyAdapted ℱ M ∧
      (∀ ω, Continuous fun t ↦ M t ω) ∧ (∀ ω, M 0 ω = 0) ∧
      ∀ᵐ ω ∂μ, ∀ t ≤ T, Real.exp (-driftPath ρ t ω) * u ((t : ℝ), fun i ↦ X i t ω)
        = u (0, fun i ↦ X i 0 ω) + M t ω := by
  obtain ⟨M, hM, hMa, hMc, hM0, -, hMe⟩ :=
    (discounted_of_pde hBc h0 hX hρ hU hu hXU hpde).exists_isLocalMartingale h0 hBc
  refine ⟨M, hM, hMa, hMc, hM0, ?_⟩
  filter_upwards [hMe] with ω h t ht
  have h1 := h t
  simpa only [min_eq_left ht, driftPath_const, driftPath_zero, neg_zero, Real.exp_zero, one_mul,
    NNReal.coe_zero, mul_zero, add_zero] using h1

/-! ### The formula -/

/-- **The Feynman–Kac formula.** Let `dXⁱ = aⁱ dt + ∑ⱼ σⁱʲ dBʲ` on `[0, T]` for finitely many `i`,
let the rate `ρ` be predictable and almost surely integrable in time, and let `u(t, x)` be of class
`C^{1,2}` on an open set that contains `(t, X_t)` for `t < T`, with
`∂ₜu + ∑ᵢ aⁱ ∂ᵢu + ½ ∑ᵢₖ (∑ⱼ σⁱʲ σᵏʲ) ∂ᵢₖu = ρ u` along the path before `T`. If
`u(t, X_t)` is known at time `t` and tends to `u(T, X_T)` as `t` increases to `T`, and
`|e^{-∫₀ᵗ ρ ds} u(t, X_t)|` is at most an integrable variable for all `t ≤ T`, then
`E[e^{-∫₀ᵀ ρ ds} u(T, X_T) | ℱ_t] = e^{-∫₀ᵗ ρ ds} u(t, X_t)` for `t ≤ T`.
The filtration need not contain the null sets. -/
theorem condExp_discounted_eq (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hX : ∀ i, HasItoDifferential hB T (X i) (a i) (σ i)) (hρ : IsStronglyPredictable ℱ ρ)
    (hρi : ∀ᵐ ω ∂μ, IntegrableOn (fun s ↦ ρ s ω) (Ioc 0 T) timeMeasure)
    (hU : IsOpen U) (hu : HasC12On u u_t u_x u_xx U)
    (hXU : ∀ᵐ ω ∂μ, ∀ t < T, ((t : ℝ), fun i ↦ X i t ω) ∈ U)
    (hpde : ∀ᵐ ω ∂μ, ∀ᵐ (s : ℝ≥0) ∂timeMeasureT T, s < T →
      itoDriftND u_t u_x u_xx ((s : ℝ), fun i ↦ X i s ω) (fun i ↦ a i s ω) (fun i j ↦ σ i j s ω)
        = ρ s ω * u ((s : ℝ), fun i ↦ X i s ω))
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun s : ℝ≥0 ↦ u ((s : ℝ), fun i ↦ X i s ω)) (𝓝[<] T)
      (𝓝 (u ((T : ℝ), fun i ↦ X i T ω))))
    (hm : ∀ t ≤ T, StronglyMeasurable[ℱ t] fun ω ↦ u ((t : ℝ), fun i ↦ X i t ω))
    {G : Ω → ℝ} (hG : Integrable G μ)
    (hVG : ∀ᵐ ω ∂μ, ∀ t ≤ T,
      |Real.exp (-driftPath ρ t ω) * u ((t : ℝ), fun i ↦ X i t ω)| ≤ G ω)
    {t : ℝ≥0} (ht : t ≤ T) :
    μ[fun ω ↦ Real.exp (-driftPath ρ T ω) * u ((T : ℝ), fun i ↦ X i T ω) | ℱ t]
      =ᵐ[μ] fun ω ↦ Real.exp (-driftPath ρ t ω) * u ((t : ℝ), fun i ↦ X i t ω) := by
  let V (s : ℝ≥0) (ω : Ω) : ℝ := Real.exp (-driftPath ρ s ω) * u ((s : ℝ), fun i ↦ X i s ω)
  have hRa : StronglyAdapted ℱ (driftPath ρ) :=
    AdaptedDrift.stronglyAdapted_driftPath_of_isStronglyProgressive hρ.isStronglyProgressive
  have hVm (s : ℝ≥0) (hs : s ≤ T) : StronglyMeasurable[ℱ s] (V s) :=
    (Real.continuous_exp.comp_stronglyMeasurable (hRa s).neg).mul (hm s hs)
  have hVi (s : ℝ≥0) (hs : s ≤ T) : Integrable (V s) μ :=
    hG.mono' ((hVm s hs).mono (ℱ.le s)).aestronglyMeasurable (hVG.mono fun ω h ↦ h s hs)
  have hself (s : ℝ≥0) (hs : s ≤ T) : μ[V s | ℱ s] = V s :=
    condExp_of_stronglyMeasurable (ℱ.le s) (hVm s hs) (hVi s hs)
  change μ[V T | ℱ t] =ᵐ[μ] V t
  rcases ht.eq_or_lt with h | htT
  · rw [h]
    exact .of_eq (hself T le_rfl)
  -- before the horizon the discounted value is an Itô process without drift
  have key (S : ℝ≥0) (htS : t ≤ S) (hST : S < T) : μ[V S | ℱ t] =ᵐ[μ] V t := by
    have h0 : nullsAlg mΩ μ ≤ ItoLocalMartingale.nullAugmentation ℱ μ 0 := le_sup_right
    have hle : timeMeasureT S ≤ timeMeasureT T :=
      Measure.restrict_mono_set _ (Ioc_subset_Ioc_right hST.le)
    have hρS : PredictableMemLp (ItoLocalMartingale.nullAugmentation ℱ μ) μ S 1 ρ :=
      .of_ae h0 (FilteredIto.CommonLift.predictable_mono (fun _ ↦ le_sup_left) hρ)
        (hρi.mono fun ω h ↦ memLp_one_iff_integrable.2 (Integrable.mono_measure h hle))
    have hV := discounted_of_pde hBc h0
      (fun i ↦ ((hX i).nullAugmentation hBc).mono_horizon hBc hST.le) hρS hU hu
      (hXU.mono fun ω h s hs ↦ h s (hs.trans_lt hST)) (by
        filter_upwards [hpde] with ω h
        filter_upwards [ae_mono hle h, ae_restrict_mem measurableSet_Ioc] with s h1 hs
        exact h1 (hs.2.trans_lt hST))
    -- kept constant after the horizon it is adapted at all times
    have hV' := hV.congr (Y := fun s ω ↦ V (min s T) ω)
      (ae_of_all _ fun ω s hs ↦ by
        change V s ω = V (min s T) ω
        rw [min_eq_left (hs.trans hST.le)])
      (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl)
      fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl
    have h := ae_eq_condExp_of_nullAugmentation (hB := hB) hBc hV'
      (fun s ↦ (hVm _ (min_le_right s T)).mono (ℱ.mono (min_le_left s T)))
      ((lintegral_mono_ae (hVG.mono fun ω h ↦ runningSup_le fun s _ ↦ by
        rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal
          ((h _ (min_le_right s T)).trans (le_abs_self _)))).trans_lt hG.2).ne
      (by simp) htS
    simp only [min_eq_left ht, min_eq_left hST.le, integral_zero, sub_zero] at h
    exact h.symm
  -- and the horizon is the limit of earlier times
  obtain ⟨S, -, hS, hSl⟩ := exists_seq_strictMono_tendsto' htT
  have hlimV : ∀ᵐ ω ∂μ, Tendsto (fun s ↦ V s ω) (𝓝[<] T) (𝓝 (V T ω)) := by
    filter_upwards [hlim, hρi] with ω h1 h2
    have h3 : Tendsto (fun s ↦ driftPath ρ s ω) (𝓝[<] T) (𝓝 (driftPath ρ T ω)) :=
      Tendsto.mono_left (AdaptedDrift.continuousOn_setIntegral_Ioc h2 T ⟨zero_le, le_rfl⟩)
        (nhdsWithin_le_iff.2 (Icc_mem_nhdsLT ((zero_le (a := t)).trans_lt htT)))
    exact ((Real.continuous_exp.tendsto _).comp h3.neg).mul h1
  refine (tendsto_condExp_unique (fun n ↦ V (S n)) (fun _ ↦ V t) (V T) (V t)
    (fun n ↦ hVi _ (hS n).2.le) (fun _ ↦ hVi t ht) ?_ (ae_of_all _ fun _ ↦ tendsto_const_nhds)
    G hG G hG (fun n ↦ hVG.mono fun ω h ↦ h _ (hS n).2.le) (fun _ ↦ hVG.mono fun ω h ↦ h t ht)
    fun n ↦ ?_).trans (.of_eq (hself t ht))
  · filter_upwards [hlimV] with ω h
    exact h.comp (tendsto_nhdsWithin_iff.2 ⟨hSl, Eventually.of_forall fun n ↦ (hS n).2⟩)
  · exact (key (S n) (hS n).1.le (hS n).2).trans (.of_eq (hself t ht).symm)

/-- **The Feynman–Kac formula at time zero**: under the hypotheses of `condExp_discounted_eq`,
`E[e^{-∫₀ᵀ ρ ds} u(T, X_T)] = E[u(0, X_0)]`. -/
theorem integral_discounted_eq (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hX : ∀ i, HasItoDifferential hB T (X i) (a i) (σ i)) (hρ : IsStronglyPredictable ℱ ρ)
    (hρi : ∀ᵐ ω ∂μ, IntegrableOn (fun s ↦ ρ s ω) (Ioc 0 T) timeMeasure)
    (hU : IsOpen U) (hu : HasC12On u u_t u_x u_xx U)
    (hXU : ∀ᵐ ω ∂μ, ∀ t < T, ((t : ℝ), fun i ↦ X i t ω) ∈ U)
    (hpde : ∀ᵐ ω ∂μ, ∀ᵐ (s : ℝ≥0) ∂timeMeasureT T, s < T →
      itoDriftND u_t u_x u_xx ((s : ℝ), fun i ↦ X i s ω) (fun i ↦ a i s ω) (fun i j ↦ σ i j s ω)
        = ρ s ω * u ((s : ℝ), fun i ↦ X i s ω))
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun s : ℝ≥0 ↦ u ((s : ℝ), fun i ↦ X i s ω)) (𝓝[<] T)
      (𝓝 (u ((T : ℝ), fun i ↦ X i T ω))))
    (hm : ∀ t ≤ T, StronglyMeasurable[ℱ t] fun ω ↦ u ((t : ℝ), fun i ↦ X i t ω))
    {G : Ω → ℝ} (hG : Integrable G μ)
    (hVG : ∀ᵐ ω ∂μ, ∀ t ≤ T,
      |Real.exp (-driftPath ρ t ω) * u ((t : ℝ), fun i ↦ X i t ω)| ≤ G ω) :
    ∫ ω, Real.exp (-driftPath ρ T ω) * u ((T : ℝ), fun i ↦ X i T ω) ∂μ
      = ∫ ω, u (0, fun i ↦ X i 0 ω) ∂μ := by
  rw [← integral_condExp (ℱ.le 0), integral_congr_ae
    (condExp_discounted_eq hBc hX hρ hρi hU hu hXU hpde hlim hm hG hVG zero_le)]
  simp only [driftPath_zero, neg_zero, Real.exp_zero, one_mul, NNReal.coe_zero]

end HasItoDifferential

/-! ### Solutions of stochastic differential equations -/

namespace FilteredIto.IsSDESolution

variable {b : ℝ≥0 → (ι → ℝ) → ι → ℝ} {σ : ℝ≥0 → (ι → ℝ) → ι → J → ℝ} {y : Ω → ι → ℝ}
  {X : ℝ≥0 → Ω → ι → ℝ} {c : ℝ≥0 → (ι → ℝ) → ℝ} {D : Set (ι → ℝ)}
  {u u_t : ℝ × (ι → ℝ) → ℝ} {u_x : ι → ℝ × (ι → ℝ) → ℝ} {u_xx : ι → ι → ℝ × (ι → ℝ) → ℝ}
  {U : Set (ℝ × (ι → ℝ))}

/-- **The Feynman–Kac formula for a diffusion.** Let `X` solve `dX = b(t, X) dt + σ(t, X) dB` on
`[0, T]` and stay almost surely in the set `D`, let `c(t, X)` be integrable in time, and let `u` be
continuous on `[0, T] × D`, of class `C^{1,2}` on an open set that contains `[0, T) × D`, with
`∂ₜu + ∑ᵢ bⁱ ∂ᵢu + ½ ∑ᵢₖ (∑ⱼ σⁱʲ σᵏʲ) ∂ᵢₖu = c u` on `(0, T) × D`. If
`|e^{-∫₀ᵗ c(s, X_s) ds} u(t, X_t)|` is at most an integrable variable for all `t ≤ T`, then
`E[e^{-∫₀ᵀ c(s, X_s) ds} u(T, X_T) | ℱ_t] = e^{-∫₀ᵗ c(s, X_s) ds} u(t, X_t)` for `t ≤ T`.
Nothing is asked outside `D`. A boundary that the solution can reach belongs to `D`, so the equation
is asked there too, and `u` is of class `C^{1,2}` on a neighbourhood of it. -/
theorem condExp_discounted_eq (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsSDESolution hB b σ T y X) (hb : Measurable (Function.uncurry b))
    (hc : Measurable (Function.uncurry c))
    (hci : ∀ᵐ ω ∂μ, IntegrableOn (fun s ↦ c s (X s ω)) (Ioc 0 T) timeMeasure)
    (hD : ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω ∈ D) (hU : IsOpen U) (hu : HasC12On u u_t u_x u_xx U)
    (hDU : ∀ t : ℝ≥0, t < T → ∀ x ∈ D, ((t : ℝ), x) ∈ U)
    (huc : ContinuousOn u (Icc 0 (T : ℝ) ×ˢ D))
    (hum : ∀ t : ℝ≥0, t ≤ T → Measurable fun x ↦ u ((t : ℝ), x))
    (hpde : ∀ t : ℝ≥0, 0 < t → t < T → ∀ x ∈ D,
      itoDriftND u_t u_x u_xx ((t : ℝ), x) (b t x) (σ t x) = c t x * u ((t : ℝ), x))
    {G : Ω → ℝ} (hG : Integrable G μ)
    (hVG : ∀ᵐ ω ∂μ, ∀ t ≤ T,
      |Real.exp (-driftPath (fun s ω ↦ c s (X s ω)) t ω) * u ((t : ℝ), X t ω)| ≤ G ω)
    {t : ℝ≥0} (ht : t ≤ T) :
    μ[fun ω ↦ Real.exp (-driftPath (fun s ω ↦ c s (X s ω)) T ω) * u ((T : ℝ), X T ω) | ℱ t]
      =ᵐ[μ] fun ω ↦ Real.exp (-driftPath (fun s ω ↦ c s (X s ω)) t ω) * u ((t : ℝ), X t ω) := by
  refine HasItoDifferential.condExp_discounted_eq (X := fun i t ω ↦ X t ω i)
    (a := fun i s ω ↦ b s (X s ω) i) (σ := fun i j s ω ↦ σ s (X s ω) i j) hBc
    (fun i ↦ h.hasItoDifferential hBc hb i) (isStronglyPredictable_comp hc h.adapted h.continuous)
    hci hU hu (hD.mono fun ω h1 s hs ↦ hDU s hs _ (h1 s hs.le)) ?_ ?_
    (fun s hs ↦ ((hum s hs).comp (h.adapted s).measurable).stronglyMeasurable) hG hVG ht
  · filter_upwards [hD] with ω h1
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs hsT
    exact hpde s hs.1 hsT _ (h1 s hs.2)
  · filter_upwards [hD] with ω h1
    exact (huc _ ⟨⟨T.2, le_rfl⟩, h1 T le_rfl⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨((NNReal.continuous_coe.prodMk (h.continuous ω)).tendsto T).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun s (hs : s < T) ↦
          ⟨⟨s.2, NNReal.coe_le_coe.2 hs.le⟩, h1 s hs.le⟩⟩)

/-- **The Feynman–Kac formula for a diffusion at time zero**: under the hypotheses of
`condExp_discounted_eq`, `E[e^{-∫₀ᵀ c(s, X_s) ds} u(T, X_T)] = E[u(0, y)]`, where `y` is the start
of the solution. -/
theorem integral_discounted_eq (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsSDESolution hB b σ T y X) (hb : Measurable (Function.uncurry b))
    (hc : Measurable (Function.uncurry c))
    (hci : ∀ᵐ ω ∂μ, IntegrableOn (fun s ↦ c s (X s ω)) (Ioc 0 T) timeMeasure)
    (hD : ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω ∈ D) (hU : IsOpen U) (hu : HasC12On u u_t u_x u_xx U)
    (hDU : ∀ t : ℝ≥0, t < T → ∀ x ∈ D, ((t : ℝ), x) ∈ U)
    (huc : ContinuousOn u (Icc 0 (T : ℝ) ×ˢ D))
    (hum : ∀ t : ℝ≥0, t ≤ T → Measurable fun x ↦ u ((t : ℝ), x))
    (hpde : ∀ t : ℝ≥0, 0 < t → t < T → ∀ x ∈ D,
      itoDriftND u_t u_x u_xx ((t : ℝ), x) (b t x) (σ t x) = c t x * u ((t : ℝ), x))
    {G : Ω → ℝ} (hG : Integrable G μ)
    (hVG : ∀ᵐ ω ∂μ, ∀ t ≤ T,
      |Real.exp (-driftPath (fun s ω ↦ c s (X s ω)) t ω) * u ((t : ℝ), X t ω)| ≤ G ω) :
    ∫ ω, Real.exp (-driftPath (fun s ω ↦ c s (X s ω)) T ω) * u ((T : ℝ), X T ω) ∂μ
      = ∫ ω, u (0, y ω) ∂μ := by
  rw [← integral_condExp (ℱ.le 0)]
  refine integral_congr_ae ((h.condExp_discounted_eq hBc hb hc hci hD hU hu hDU huc hum hpde hG hVG
    zero_le).trans ?_)
  filter_upwards [h.zero_ae hBc] with ω h1
  simp only [driftPath_zero, neg_zero, Real.exp_zero, one_mul, NNReal.coe_zero, h1]

end FilteredIto.IsSDESolution

/-! ### One real process -/

namespace FilteredIto.IsScalarSDESolution

variable {b : ℝ≥0 → ℝ → ℝ} {σ : ℝ≥0 → ℝ → J → ℝ} {y : Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} {c : ℝ≥0 → ℝ → ℝ}
  {D : Set ℝ} {u u_t u_x u_xx : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}

/-- **The Feynman–Kac formula for one real process.** Let `X` solve
`dX = b(t, X) dt + ∑ⱼ σⱼ(t, X) dBʲ` on `[0, T]` and stay almost surely in the set `D`, let `c(t, X)`
be integrable in time, and let `u` be continuous on `[0, T] × D`, of class `C^{1,2}` on an open set
that contains `[0, T) × D`, with `∂ₜu + b ∂ₓu + ½ (∑ⱼ σⱼ²) ∂ₓₓu = c u` on `(0, T) × D`. If
`|e^{-∫₀ᵗ c(s, X_s) ds} u(t, X_t)|` is at most an integrable variable for all `t ≤ T`, then
`E[e^{-∫₀ᵀ c(s, X_s) ds} u(T, X_T) | ℱ_t] = e^{-∫₀ᵗ c(s, X_s) ds} u(t, X_t)` for `t ≤ T`.
`HasC12On.of_scalar` gives the hypothesis `hu` from the ordinary derivatives. -/
theorem condExp_discounted_eq (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsScalarSDESolution hB b σ T y X) (hb : Measurable (Function.uncurry b))
    (hc : Measurable (Function.uncurry c))
    (hci : ∀ᵐ ω ∂μ, IntegrableOn (fun s ↦ c s (X s ω)) (Ioc 0 T) timeMeasure)
    (hD : ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω ∈ D) (hU : IsOpen U)
    (hu : HasC12On (fun p : ℝ × (Unit → ℝ) ↦ u p.1 (p.2 ())) (fun p ↦ u_t p.1 (p.2 ()))
      (fun _ p ↦ u_x p.1 (p.2 ())) (fun _ _ p ↦ u_xx p.1 (p.2 ()))
      ((fun p ↦ (p.1, p.2 ())) ⁻¹' U))
    (hDU : ∀ t : ℝ≥0, t < T → ∀ x ∈ D, ((t : ℝ), x) ∈ U)
    (huc : ContinuousOn (Function.uncurry u) (Icc 0 (T : ℝ) ×ˢ D))
    (hum : ∀ t : ℝ≥0, t ≤ T → Measurable (u t))
    (hpde : ∀ t : ℝ≥0, 0 < t → t < T → ∀ x ∈ D,
      u_t t x + b t x * u_x t x + 1 / 2 * (∑ j, σ t x j ^ 2) * u_xx t x = c t x * u t x)
    {G : Ω → ℝ} (hG : Integrable G μ)
    (hVG : ∀ᵐ ω ∂μ, ∀ t ≤ T,
      |Real.exp (-driftPath (fun s ω ↦ c s (X s ω)) t ω) * u t (X t ω)| ≤ G ω)
    {t : ℝ≥0} (ht : t ≤ T) :
    μ[fun ω ↦ Real.exp (-driftPath (fun s ω ↦ c s (X s ω)) T ω) * u T (X T ω) | ℱ t]
      =ᵐ[μ] fun ω ↦ Real.exp (-driftPath (fun s ω ↦ c s (X s ω)) t ω) * u t (X t ω) := by
  have hcu : Measurable (Function.uncurry fun (t : ℝ≥0) (x : Unit → ℝ) ↦ c t (x ())) :=
    hc.comp (measurable_fst.prodMk ((measurable_pi_apply ()).comp measurable_snd))
  refine IsSDESolution.condExp_discounted_eq (c := fun t x ↦ c t (x ()))
    (D := {x : Unit → ℝ | x () ∈ D}) hBc h (measurable_uncurry_unit hb) hcu hci hD
    (hU.preimage (by fun_prop)) hu (fun t ht x hx ↦ hDU t ht _ hx)
    (huc.comp (f := fun p : ℝ × (Unit → ℝ) ↦ (p.1, p.2 ())) (by fun_prop) fun p hp ↦ hp)
    (fun t ht ↦ (hum t ht).comp (measurable_pi_apply ())) (fun t h0 ht x hx ↦ ?_) hG hVG ht
  rw [← hpde t h0 ht (x ()) hx, itoDriftND]
  simp only [Finset.univ_unique, Finset.sum_singleton, sq]
  ring

/-- **The Feynman–Kac formula for one real process at time zero**: under the hypotheses of
`condExp_discounted_eq`, `E[e^{-∫₀ᵀ c(s, X_s) ds} u(T, X_T)] = E[u(0, y)]`, where `y` is the start
of the solution. -/
theorem integral_discounted_eq (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsScalarSDESolution hB b σ T y X) (hb : Measurable (Function.uncurry b))
    (hc : Measurable (Function.uncurry c))
    (hci : ∀ᵐ ω ∂μ, IntegrableOn (fun s ↦ c s (X s ω)) (Ioc 0 T) timeMeasure)
    (hD : ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω ∈ D) (hU : IsOpen U)
    (hu : HasC12On (fun p : ℝ × (Unit → ℝ) ↦ u p.1 (p.2 ())) (fun p ↦ u_t p.1 (p.2 ()))
      (fun _ p ↦ u_x p.1 (p.2 ())) (fun _ _ p ↦ u_xx p.1 (p.2 ()))
      ((fun p ↦ (p.1, p.2 ())) ⁻¹' U))
    (hDU : ∀ t : ℝ≥0, t < T → ∀ x ∈ D, ((t : ℝ), x) ∈ U)
    (huc : ContinuousOn (Function.uncurry u) (Icc 0 (T : ℝ) ×ˢ D))
    (hum : ∀ t : ℝ≥0, t ≤ T → Measurable (u t))
    (hpde : ∀ t : ℝ≥0, 0 < t → t < T → ∀ x ∈ D,
      u_t t x + b t x * u_x t x + 1 / 2 * (∑ j, σ t x j ^ 2) * u_xx t x = c t x * u t x)
    {G : Ω → ℝ} (hG : Integrable G μ)
    (hVG : ∀ᵐ ω ∂μ, ∀ t ≤ T,
      |Real.exp (-driftPath (fun s ω ↦ c s (X s ω)) t ω) * u t (X t ω)| ≤ G ω) :
    ∫ ω, Real.exp (-driftPath (fun s ω ↦ c s (X s ω)) T ω) * u T (X T ω) ∂μ
      = ∫ ω, u 0 (y ω) ∂μ := by
  rw [← integral_condExp (ℱ.le 0)]
  refine integral_congr_ae ((h.condExp_discounted_eq hBc hb hc hci hD hU hu hDU huc hum hpde hG hVG
    zero_le).trans ?_)
  filter_upwards [h.zero_ae hBc] with ω h1
  simp only [driftPath_zero, neg_zero, Real.exp_zero, one_mul, NNReal.coe_zero, h1]

end FilteredIto.IsScalarSDESolution

end MathFinLib
