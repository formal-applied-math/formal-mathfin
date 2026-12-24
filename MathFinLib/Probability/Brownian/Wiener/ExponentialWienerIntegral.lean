/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon, Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Wiener.WienerIntegralByParts
public import MathFinLib.Probability.Brownian.Wiener.WienerIntegralCut

/-!
# The Wiener integral of an exponential, on every path

For a Brownian motion `B` with continuous paths the Wiener integral `∫₀ᵗ σ e^{κs} dB_s` is almost
surely the integral by parts

  `X_t = e^{κt} σ (B_t - B_0) - κ ∫₀ᵗ e^{κs} σ (B_s - B_0) ds`,

which is defined on every path and for all times at once, without a probability measure. This file
takes it as the integral. The process `J_t = e^{-κt} X_t` is the Ornstein–Uhlenbeck process with
speed `κ` that starts from zero, and it solves its equation on every continuous path:

  `J_t = σ (B_t - B_0) - κ ∫₀ᵗ J_s ds`.

Its integral over time is also explicit, `∫₀ᵗ J_s ds = ∫₀ᵗ e^{-κ(t-s)} σ (B_s - B_0) ds`, and
almost surely it is `σ` times the Wiener integral of the kernel `∫_u^t e^{-κ(s-u)} ds`. Both
identities hold for every real `κ`; at `κ = 0` the process is `σ (B_t - B_0)`.

## Main definitions

* `MathFinLib.WienerByParts.expWienerIntegral`: the process `X`.

## Main results

* `MathFinLib.WienerByParts.expWienerIntegral_ae_eq_wienerIntegralLp`: at each time `X_t` is almost
  surely the Wiener integral of `s ↦ σ e^{κs}` over `(0, t]`.
* `MathFinLib.WienerByParts.isGaussianProcess_expWienerIntegral`: `X` is a Gaussian process.
* `MathFinLib.WienerByParts.exp_neg_mul_expWienerIntegral`: the equation of `J`, on every
  continuous path.
* `MathFinLib.WienerByParts.exp_neg_mul_expWienerIntegral_ae_eq`: at each time `J_t` is almost
  surely `σ` times the Wiener integral of `s ↦ e^{-κ(t-s)}`.
* `MathFinLib.WienerByParts.integral_exp_neg_mul_expWienerIntegral_ae_eq`: the integral of `J` over
  time as a Wiener integral.

## Source

The process, its continuity and measurability, its identification with a Wiener integral and its
Gaussianity are Anoop R. Menon's, from MindFormal (commit `f21542b`,
`MindFormal/Tools/ReflectedOU/ExpIntegral.lean`, `ProcessLaw.lean`, Apache-2.0). Changes in this
port: the identification with the Wiener integral goes through this library's Riemann-sum bridge
(`MathFinLib.WienerByParts.wienerIntegralLp_kernelLp_ae_eq`) and the cut-off kernels of
`MathFinLib.WienerCut`, in place of MindFormal's Itô filtration.

## References

* [A. R. Menon, *MindFormal*][MenonMindFormal], `MindFormal/Tools/ReflectedOU/ProcessLaw.lean`
* [I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  §5.6

## Tags

Ornstein–Uhlenbeck process, Wiener integral, integration by parts, Gaussian process,
stochastic Fubini theorem, MSC 60G15, MSC 60H05, MSC 60H10
-/

@[expose] public section

noncomputable section

namespace MathFinLib.WienerByParts

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open MathFinLib.WienerCut WienerIntegralL2

variable {Ω : Type*}

/-- The Wiener integral `∫₀ᵗ σ e^{κs} dB_s` by parts,
`X_t = e^{κt} σ (B_t - B_0) - κ ∫₀ᵗ e^{κs} σ (B_s - B_0) ds`, defined on every path. -/
def expWienerIntegral (κ σ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (κ * t) * (σ * (B t ω - B 0 ω)) -
    ∫ s in (0 : ℝ)..(t : ℝ), κ * Real.exp (κ * s) * (σ * (B s.toNNReal ω - B 0 ω))

section Path

variable {B : ℝ≥0 → Ω → ℝ} {ω : Ω}

theorem continuous_expWienerIntegral (κ σ : ℝ) (hc : Continuous (fun t ↦ B t ω)) :
    Continuous (fun t ↦ expWienerIntegral κ σ B t ω) := by
  have hi : Continuous (fun s : ℝ ↦ κ * Real.exp (κ * s) * (σ * (B s.toNNReal ω - B 0 ω))) :=
    (by fun_prop : Continuous (fun s : ℝ ↦ κ * Real.exp (κ * s))).mul
      (continuous_const.mul ((hc.comp continuous_real_toNNReal).sub continuous_const))
  exact ((by fun_prop : Continuous (fun t : ℝ≥0 ↦ Real.exp (κ * t))).mul
    (continuous_const.mul (hc.sub continuous_const))).sub
    ((intervalIntegral.continuous_primitive (fun a b ↦ hi.intervalIntegrable a b)
      (a := (0 : ℝ))).comp NNReal.continuous_coe)

/-- `X_t` is known once the path up to time `t` is. The `σ`-algebra is any, for example that of a
filtration at `t`. -/
theorem measurable_expWienerIntegral {m : MeasurableSpace Ω} {t : ℝ≥0}
    (hBm : ∀ s ≤ t, Measurable (B s)) (hBc : ∀ ω, Continuous fun s ↦ B s ω) (κ σ : ℝ) :
    Measurable (expWienerIntegral κ σ B t) := by
  have hu : Measurable (Function.uncurry fun (s : ℝ) (ω : Ω) ↦
      κ * Real.exp (κ * s) * (σ * (B (min s.toNNReal t) ω - B 0 ω))) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ω ↦ (by fun_prop : Continuous (fun s : ℝ ↦ κ * Real.exp (κ * s))).mul
        (continuous_const.mul (((hBc ω).comp
          (continuous_real_toNNReal.min continuous_const)).sub continuous_const)))
      (fun s ↦ ((hBm _ (min_le_right _ _)).sub (hBm 0 bot_le)).const_mul σ |>.const_mul _)
  have hi := (hu.comp measurable_swap).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc (0 : ℝ) (t : ℝ)))
  have he : expWienerIntegral κ σ B t = fun ω ↦ Real.exp (κ * t) * (σ * (B t ω - B 0 ω)) -
      ∫ s in Ioc (0 : ℝ) t, κ * Real.exp (κ * s) * (σ * (B (min s.toNNReal t) ω - B 0 ω)) := by
    funext ω
    rw [expWienerIntegral, intervalIntegral.integral_of_le t.coe_nonneg]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have h : min s.toNNReal t = s.toNNReal := min_eq_left (Real.toNNReal_le_iff_le_coe.2 hs.2)
    simp only [h]
  rw [he]
  exact (((hBm t le_rfl).sub (hBm 0 bot_le)).const_mul σ |>.const_mul _).sub hi.measurable

/-! ### The linear equation -/

/-- **The solution of the linear equation `y' = f - κ y`** with `y 0 = y₀` and `f` continuous, by an
integrating factor: `y t = e^{-κt} (y₀ + ∫₀ᵗ e^{κs} f s ds)`. -/
theorem hasDerivAt_exp_neg_mul_add_integral {f : ℝ → ℝ} (hf : Continuous f) (κ y₀ t : ℝ) :
    HasDerivAt (fun t ↦ Real.exp (-(κ * t)) * (y₀ + ∫ s in (0 : ℝ)..t, Real.exp (κ * s) * f s))
      (f t - κ * (Real.exp (-(κ * t)) * (y₀ + ∫ s in (0 : ℝ)..t, Real.exp (κ * s) * f s))) t := by
  have hc : Continuous fun s : ℝ ↦ Real.exp (κ * s) * f s := by fun_prop
  have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-(κ * x))) (Real.exp (-(κ * t)) * -κ) t := by
    simpa using ((hasDerivAt_id t).const_mul κ).neg.exp
  refine (h1.mul ((hc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add y₀)).congr_deriv ?_
  have h2 : Real.exp (-(κ * t)) * Real.exp (κ * t) = 1 := by rw [← Real.exp_add]; simp
  linear_combination f t * h2

/-- The process `e^{-κt} X_t` in terms of the solution of `y' = σ (B - B_0) - κ y`. -/
theorem exp_neg_mul_expWienerIntegral_eq_sub (κ σ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    Real.exp (-(κ * t)) * expWienerIntegral κ σ B t ω = σ * (B t ω - B 0 ω)
      - κ * (Real.exp (-(κ * t))
        * ∫ s in (0 : ℝ)..t, Real.exp (κ * s) * (σ * (B s.toNNReal ω - B 0 ω))) := by
  have h : Real.exp (-(κ * t)) * Real.exp (κ * t) = 1 := by rw [← Real.exp_add]; simp
  simp only [expWienerIntegral, mul_assoc κ, intervalIntegral.integral_const_mul]
  linear_combination (σ * (B t ω - B 0 ω)) * h

/-- **The integral over time of `e^{-κs} X_s`**, on every continuous path and for every real `κ`:
`∫₀ᵗ e^{-κs} X_s ds = e^{-κt} ∫₀ᵗ e^{κs} σ (B_s - B_0) ds`. Both sides solve
`y' = σ (B - B_0) - κ y` from zero. -/
theorem integral_exp_neg_mul_expWienerIntegral (κ σ : ℝ) (hc : Continuous (fun t ↦ B t ω))
    (t : ℝ≥0) :
    ∫ s in (0 : ℝ)..t, Real.exp (-(κ * s)) * expWienerIntegral κ σ B s.toNNReal ω
      = Real.exp (-(κ * t))
        * ∫ s in (0 : ℝ)..t, Real.exp (κ * s) * (σ * (B s.toNNReal ω - B 0 ω)) := by
  have hb : Continuous fun s : ℝ ↦ σ * (B s.toNNReal ω - B 0 ω) :=
    continuous_const.mul ((hc.comp continuous_real_toNNReal).sub continuous_const)
  have hd (x : ℝ) := hasDerivAt_exp_neg_mul_add_integral hb κ 0 x
  simp only [zero_add] at hd
  have hi : Continuous fun x : ℝ ↦ σ * (B x.toNNReal ω - B 0 ω) - κ * (Real.exp (-(κ * x))
      * ∫ s in (0 : ℝ)..x, Real.exp (κ * s) * (σ * (B s.toNNReal ω - B 0 ω))) :=
    hb.sub (continuous_const.mul (continuous_iff_continuousAt.2 fun x ↦ (hd x).continuousAt))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := (t : ℝ))
    (fun x _ ↦ hd x) (hi.intervalIntegrable _ _)
  simp only [intervalIntegral.integral_same, mul_zero, sub_zero] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le t.coe_nonneg] at hs
  have h1 := exp_neg_mul_expWienerIntegral_eq_sub κ σ B s.toNNReal ω
  rw [Real.coe_toNNReal s hs.1] at h1
  exact h1

/-- **The Ornstein–Uhlenbeck equation, on every continuous path.** The process `J_t = e^{-κt} X_t`
satisfies `J_t = σ (B_t - B_0) - κ ∫₀ᵗ J_s ds` for all `t`. -/
theorem exp_neg_mul_expWienerIntegral (κ σ : ℝ) (hc : Continuous (fun t ↦ B t ω)) (t : ℝ≥0) :
    Real.exp (-(κ * t)) * expWienerIntegral κ σ B t ω = σ * (B t ω - B 0 ω)
      - κ * ∫ s in (0 : ℝ)..t, Real.exp (-(κ * s)) * expWienerIntegral κ σ B s.toNNReal ω := by
  rw [integral_exp_neg_mul_expWienerIntegral κ σ hc, exp_neg_mul_expWienerIntegral_eq_sub]

end Path

/-! ### The Wiener integrals -/

/-- The kernel `s ↦ σ e^{κs}`. -/
theorem continuous_expKernel (κ σ : ℝ) : Continuous fun s : ℝ ↦ σ * Real.exp (κ * s) := by
  fun_prop

theorem hasDerivAt_expKernel (κ σ s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ σ * Real.exp (κ * x)) (σ * κ * Real.exp (κ * s)) s := by
  have h := (((hasDerivAt_id s).const_mul κ).exp).const_mul σ
  refine h.congr_deriv ?_
  simp only [id]
  ring

theorem kernelRestrict_kernelLp {g : ℝ → ℝ} (hgc : Continuous g) {t T : ℝ≥0} (htT : t ≤ T) :
    kernelRestrict htT (kernelLp hgc T) = kernelLp hgc t := by
  refine Lp.ext ?_
  have h2 : ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) T), (kernelLp hgc T) x = g x :=
    MemLp.coeFn_toLp (memLp_kernel hgc T)
  have h3 : ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) t), (kernelLp hgc t) x = g x :=
    MemLp.coeFn_toLp (memLp_kernel hgc t)
  filter_upwards [kernelRestrict_coeFn htT (kernelLp hgc T),
    h2.filter_mono (ae_mono (volume_restrict_Ioc_mono htT)), h3] with x h1 h2 h3
  exact h1.trans (h2.trans h3.symm)

variable {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}

/-- **At each time `X_t` is the Wiener integral** of `s ↦ σ e^{κs}` over `(0, t]`, almost surely. -/
theorem expWienerIntegral_ae_eq_wienerIntegralLp (hB : IsPreBrownianReal B μ)
    (hBm : ∀ s, Measurable (B s)) (hBc : ∀ ω, Continuous fun s ↦ B s ω) (κ σ : ℝ) (t : ℝ≥0) :
    expWienerIntegral κ σ B t =ᵐ[μ]
      wienerIntegralLp B hB t (kernelLp (continuous_expKernel κ σ) t) := by
  filter_upwards [wienerIntegralLp_kernelLp_ae_eq hB hBm hBc (continuous_expKernel κ σ)
    (hasDerivAt_expKernel κ σ) (by fun_prop) t, hB.eval_zero_ae_eq_zero] with ω h1 h0
  have hI : ∫ s in (0 : ℝ)..(t : ℝ), κ * Real.exp (κ * s) * (σ * B s.toNNReal ω) =
      ∫ s in (0 : ℝ)..(t : ℝ), σ * κ * Real.exp (κ * s) * B s.toNNReal ω :=
    intervalIntegral.integral_congr fun s _ ↦ by ring
  rw [h1]
  simp only [expWienerIntegral, h0, sub_zero]
  rw [hI]
  ring

/-- For `t ≤ T`, `X_t` is almost surely the Wiener integral over the horizon `T` of the cut-off
kernel `σ e^{κ·} 𝟙_{(0,t]}`. -/
theorem expWienerIntegral_ae_eq_kernelCut (hB : IsPreBrownianReal B μ)
    (hBm : ∀ s, Measurable (B s)) (hBc : ∀ ω, Continuous fun s ↦ B s ω) (κ σ : ℝ) {t T : ℝ≥0}
    (htT : t ≤ T) :
    expWienerIntegral κ σ B t =ᵐ[μ]
      wienerIntegralLp B hB T (kernelCut t (kernelLp (continuous_expKernel κ σ) T)) := by
  rw [wienerIntegralLp_kernelCut hB htT, kernelRestrict_kernelLp (continuous_expKernel κ σ) htT]
  exact expWienerIntegral_ae_eq_wienerIntegralLp hB hBm hBc κ σ t

/-- **`X` is a Gaussian process.** Finitely many of its values are Wiener integrals over the common
horizon `max I`. -/
theorem isGaussianProcess_expWienerIntegral (hB : IsPreBrownianReal B μ)
    (hBm : ∀ s, Measurable (B s)) (hBc : ∀ ω, Continuous fun s ↦ B s ω) (κ σ : ℝ) :
    IsGaussianProcess (expWienerIntegral κ σ B) μ := by
  classical
  refine ⟨fun I ↦ ?_⟩
  let T := I.sup id
  have hT (i : I) : (i : ℝ≥0) ≤ T := Finset.le_sup (f := id) i.2
  refine (hasGaussianLaw_wienerIntegralLp hB T fun i : I ↦
    kernelCut (i : ℝ≥0) (kernelLp (continuous_expKernel κ σ) T)).congr ?_
  filter_upwards [ae_all_iff.mpr fun i : I ↦
    expWienerIntegral_ae_eq_kernelCut hB hBm hBc κ σ (hT i)] with ω hω
  funext i
  exact (hω i).symm

theorem integral_expWienerIntegral (hB : IsPreBrownianReal B μ) (hBm : ∀ s, Measurable (B s))
    (hBc : ∀ ω, Continuous fun s ↦ B s ω) (κ σ : ℝ) (t : ℝ≥0) :
    ∫ ω, expWienerIntegral κ σ B t ω ∂μ = 0 :=
  (integral_congr_ae (expWienerIntegral_ae_eq_wienerIntegralLp hB hBm hBc κ σ t)).trans
    (integral_wienerIntegralLp hB t _)

/-- The kernel `s ↦ e^{-κ(t-s)}` of the Ornstein–Uhlenbeck process at time `t`. -/
theorem continuous_exp_neg_mul_sub (κ t : ℝ) :
    Continuous fun s : ℝ ↦ Real.exp (-(κ * (t - s))) := by
  fun_prop

private lemma exp_neg_mul_integral_eq (κ σ : ℝ) (t : ℝ≥0) {ω : Ω} (h0 : B 0 ω = 0) :
    Real.exp (-(κ * t)) * ∫ s in (0 : ℝ)..t, Real.exp (κ * s) * (σ * (B s.toNNReal ω - B 0 ω))
      = σ * ∫ s in (0 : ℝ)..t, Real.exp (-(κ * (t - s))) * B s.toNNReal ω := by
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have h : Real.exp (-(κ * (t - s))) = Real.exp (-(κ * t)) * Real.exp (κ * s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [h, h0]
  ring

/-- **The Ornstein–Uhlenbeck process as a Wiener integral**: at each time `e^{-κt} X_t` is almost
surely `σ ∫₀ᵗ e^{-κ(t-s)} dB_s`. -/
theorem exp_neg_mul_expWienerIntegral_ae_eq (hB : IsPreBrownianReal B μ)
    (hBm : ∀ s, Measurable (B s)) (hBc : ∀ ω, Continuous fun s ↦ B s ω) (κ σ : ℝ) (t : ℝ≥0) :
    (fun ω ↦ Real.exp (-(κ * t)) * expWienerIntegral κ σ B t ω) =ᵐ[μ] fun ω ↦
      σ * wienerIntegralLp B hB t (kernelLp (continuous_exp_neg_mul_sub κ t) t) ω := by
  have hd (x : ℝ) : HasDerivAt (fun s : ℝ ↦ Real.exp (-(κ * (t - s))))
      (κ * Real.exp (-(κ * (t - x)))) x :=
    (((hasDerivAt_id x).const_sub (t : ℝ)).const_mul κ).neg.exp.congr_deriv (by simp [mul_comm])
  filter_upwards [wienerIntegralLp_kernelLp_ae_eq hB hBm hBc (continuous_exp_neg_mul_sub κ t) hd
    (by fun_prop) t, hB.eval_zero_ae_eq_zero] with ω h1 h0
  rw [h1, exp_neg_mul_expWienerIntegral_eq_sub, exp_neg_mul_integral_eq κ σ t h0, h0]
  simp only [mul_assoc κ, intervalIntegral.integral_const_mul, sub_self, mul_zero, neg_zero,
    Real.exp_zero]
  ring

/-- **The integral over time of the Ornstein–Uhlenbeck process is a Wiener integral.** Let
`g' u = -e^{-κ(T-u)}` and `g T = 0`, so that `g u = ∫_u^T e^{-κ(s-u)} ds`. Then almost surely
`∫₀ᵀ e^{-κs} X_s ds = σ ∫₀ᵀ g dB`. For `κ ≠ 0` the kernel is `(1 - e^{-κ(T-u)}) / κ`, and for
`κ = 0` it is `T - u`. This is the exchange of the two integrals of the stochastic Fubini theorem,
by parts on the path. -/
theorem integral_exp_neg_mul_expWienerIntegral_ae_eq (hB : IsPreBrownianReal B μ)
    (hBm : ∀ s, Measurable (B s)) (hBc : ∀ ω, Continuous fun s ↦ B s ω) (κ σ : ℝ) (T : ℝ≥0)
    {g : ℝ → ℝ} (hgc : Continuous g) (hg : ∀ u, HasDerivAt g (-Real.exp (-(κ * (T - u)))) u)
    (hgT : g T = 0) :
    (fun ω ↦ ∫ s in (0 : ℝ)..T, Real.exp (-(κ * s)) * expWienerIntegral κ σ B s.toNNReal ω)
      =ᵐ[μ] fun ω ↦ σ * wienerIntegralLp B hB T (kernelLp hgc T) ω := by
  filter_upwards [wienerIntegralLp_kernelLp_ae_eq hB hBm hBc hgc hg (by fun_prop) T,
    hB.eval_zero_ae_eq_zero] with ω h1 h0
  rw [h1, integral_exp_neg_mul_expWienerIntegral κ σ (hBc ω), exp_neg_mul_integral_eq κ σ T h0,
    hgT]
  simp only [neg_mul, intervalIntegral.integral_neg]
  ring

end MathFinLib.WienerByParts
