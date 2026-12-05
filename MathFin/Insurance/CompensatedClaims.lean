/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Insurance.CramerLundberg
public import MathFin.Models.Jumps.JumpDiffusionLevy

/-!
# The compensated claims process and the Lundberg exponential martingale

In the Cramér–Lundberg model the aggregate claims `S_t = ∑_{i≤N_t} Xᵢ` form a compound-Poisson
process: adapted to a filtration `𝓕`, starting at `0`, with each increment `S_t − S_s` independent
of `𝓕_s` and of the compound-Poisson law `compoundPoissonMeasure (λ(t − s)) F`, `F` the claim law.
That is a `JumpDiffusionProcess` with no drift and no diffusion (`b = σ = 0`), whose increment law
is the compound-Poisson law (`jumpDiffusionIncrementLaw_eq_conv` at `σ = 0`). So the library's
jump-diffusion results read as results on the claims process:

* the **compensated claims process** `S_t − λ𝔼[X]·t` is an `𝓕`-martingale
  (`martingale_compensated_claims`), the martingale the ruin bound stops, and the surplus
  `U_t = u + c t − S_t` has mean `u + (c − λ𝔼[X])t`, growing exactly under the net-profit condition
  `c > λ𝔼[X]` (`integral_surplus`);
* at an **adjustment coefficient** `R` (`λ(M(R) − 1) − cR = 0`) the exponential `e^{−R U_t}` is an
  `𝓕`-martingale (`lundbergExp_martingale_process`): the continuous-time form of the Lundberg
  exponential martingale of `Insurance/Lundberg.lean`.

The hypothesis is the law of the increments given the past, as for every jump-diffusion process
(`Models/Jumps/JumpDiffusionProcess.lean`); constructing the process from Poisson arrivals is not
done here.

## Main results

* `martingale_compensated_claims`: `S_t − λ𝔼[X]t` is an `𝓕`-martingale.
* `integral_surplus`: `𝔼[U_t] = u + (c − λ𝔼[X])t`.
* `lundbergExp_martingale_process`: `e^{−R U_t}` is an `𝓕`-martingale at an adjustment coefficient.

## References

* [S. Asmussen and H. Albrecher, *Ruin Probabilities*][AsmussenAlbrecher2010], Ch. I and IV

## Tags

compensated claims process, aggregate claims, Cramér–Lundberg model, Lundberg exponential
martingale, net profit condition, compound Poisson process, MSC 91G05, MSC 60G44, JEL G22
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {S : ℝ≥0 → Ω → ℝ} {lam : ℝ≥0} {F : Measure ℝ} [IsProbabilityMeasure F]

/-- **The compensated claims process is a martingale.** If the aggregate claims `S` are a
compound-Poisson process of rate `λ` and claim law `F` (a `JumpDiffusionProcess` with `b = σ = 0`)
and the claims have a mean, `t ↦ S_t − λ𝔼[X]t` is an `𝓕`-martingale. -/
theorem martingale_compensated_claims (h : JumpDiffusionProcess P 𝓕 S 0 0 lam F)
    (hF : Integrable id F) :
    Martingale (fun (t : ℝ≥0) ω ↦ S t ω - lam * (∫ x, x ∂F) * t) 𝓕 P := by
  simpa only [zero_add] using h.martingale_sub_mean hF

/-- **The mean surplus.** For compound-Poisson aggregate claims with a mean claim `𝔼[X]`, the
surplus `u + c t − S_t` has mean `u + (c − λ𝔼[X])t`: it drifts upwards exactly when the premium rate
exceeds the mean claim rate (the net-profit condition `c > λ𝔼[X]`). -/
theorem integral_surplus (h : JumpDiffusionProcess P 𝓕 S 0 0 lam F) (hF : Integrable id F)
    (u c : ℝ) (t : ℝ≥0) :
    ∫ ω, (u + c * t - S t ω) ∂P = u + (c - lam * ∫ x, x ∂F) * t := by
  have := h.isProbabilityMeasure
  have hS : Integrable (S t) P :=
    (h.hasLaw t).integrable (integrable_id_jumpDiffusionIncrementLaw 0 0 lam F hF t)
  have hmean : ∫ ω, S t ω ∂P = lam * (∫ x, x ∂F) * t := by
    have h1 : ∫ ω, S t ω ∂P = ∫ y, y ∂(jumpDiffusionIncrementLaw 0 0 lam F t) :=
      (h.hasLaw t).integral_comp (f := fun x : ℝ ↦ x) aestronglyMeasurable_id
    rw [h1, integral_id_jumpDiffusionIncrementLaw_of_integrable 0 0 lam F hF]
    ring
  rw [integral_sub (integrable_const _) hS, integral_const, probReal_univ, one_smul, hmean]
  ring

/-- **The Lundberg exponential is a martingale of the claims process.** If the aggregate claims `S`
are a compound-Poisson process of rate `λ` and claim law `F` with a finite exponential moment at
`R`, and `R` is an adjustment coefficient, `λ(𝔼[e^{R X}] − 1) − cR = 0`, then
`t ↦ e^{−R(u + c t − S_t)}` is an `𝓕`-martingale: its increments `e^{R(S_t − S_s) − Rc(t − s)}`
are independent of the past with mean `e^{(λ(M(R) − 1) − cR)(t − s)} = 1`. -/
theorem lundbergExp_martingale_process (h : JumpDiffusionProcess P 𝓕 S 0 0 lam F) {u c R : ℝ}
    (hF : Integrable (fun x ↦ Real.exp (R * x)) F)
    (hadj : IsLundbergAdjustmentCoefficient lam c R fun r ↦ ∫ x, Real.exp (r * x) ∂F) :
    Martingale (fun (t : ℝ≥0) ω ↦ Real.exp (-R * (u + c * t - S t ω))) 𝓕 P := by
  have := h.isProbabilityMeasure
  have hexp (s t : ℝ≥0) (hst : s ≤ t) : ∫ ω, Real.exp (R * (S t ω - S s ω)) ∂P
      = Real.exp (lam * (∫ x, Real.exp (R * x) ∂F - 1) * (t - s : ℝ≥0)) := by
    have h1 : ∫ ω, Real.exp (R * (S t ω - S s ω)) ∂P
        = ∫ y, Real.exp (R * y) ∂(jumpDiffusionIncrementLaw 0 0 lam F (t - s)) :=
      (h.law s t hst).integral_comp (f := fun y : ℝ ↦ Real.exp (R * y))
        (measurable_const_mul R).exp.aestronglyMeasurable
    rw [h1, integral_exp_const_mul_jumpDiffusionIncrementLaw 0 0 lam hF, jumpDiffusionExponent]
    simp
  have hX : StronglyAdapted 𝓕 fun (t : ℝ≥0) ω ↦ -R * (u + c * t - S t ω) := fun t ↦
    stronglyMeasurable_const.mul (stronglyMeasurable_const.sub (h.adapted t))
  have hdiff (s t : ℝ≥0) (hst : s ≤ t) (ω : Ω) :
      -R * (u + c * t - S t ω) - -R * (u + c * s - S s ω)
        = R * (S t ω - S s ω) - R * c * (t - s : ℝ≥0) := by
    rw [NNReal.coe_sub hst]
    ring
  have hind (s t : ℝ≥0) (hst : s ≤ t) :
      Indep (MeasurableSpace.comap (fun ω ↦ -R * (u + c * t - S t ω)
        - -R * (u + c * s - S s ω)) inferInstance) (𝓕 s) P := by
    refine indep_of_indep_of_le_left (h.indep s t hst) ?_
    have hg : Measurable fun y : ℝ ↦ R * y - R * c * (t - s : ℝ≥0) := by fun_prop
    have hfun : (fun ω ↦ -R * (u + c * t - S t ω) - -R * (u + c * s - S s ω))
        = (fun y : ℝ ↦ R * y - R * c * (t - s : ℝ≥0)) ∘ fun ω ↦ S t ω - S s ω :=
      funext (hdiff s t hst)
    rw [hfun, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hg.comap_le
  have hint (t : ℝ≥0) : Integrable (fun ω ↦ Real.exp (-R * (u + c * t - S t ω))) P := by
    have h1 := (h.hasLaw t).integrable_comp (f := fun y : ℝ ↦ Real.exp (R * y))
      (integrable_exp_mul_jumpDiffusionIncrementLaw 0 0 lam hF t)
    refine (h1.const_mul (Real.exp (-R * (u + c * t)))).congr (ae_of_all _ fun ω ↦ ?_)
    simp only [Function.comp_apply]
    rw [← Real.exp_add]
    congr 1
    ring
  have hmean (s t : ℝ≥0) (hst : s ≤ t) : ∫ ω, Real.exp (-R * (u + c * t - S t ω)
      - -R * (u + c * s - S s ω)) ∂P = Real.exp ((0 : ℝ) - 0) := by
    have hsplit (ω : Ω) : Real.exp (-R * (u + c * t - S t ω) - -R * (u + c * s - S s ω))
        = Real.exp (R * (S t ω - S s ω)) * Real.exp (-(R * c * (t - s : ℝ≥0))) := by
      rw [← Real.exp_add, hdiff s t hst]
      congr 1
    simp_rw [hsplit]
    rw [integral_mul_const, hexp s t hst, ← Real.exp_add, sub_self]
    congr 1
    have : lam * (∫ x, Real.exp (R * x) ∂F - 1) - c * R = 0 := hadj
    linear_combination ((t - s : ℝ≥0) : ℝ) * this
  simpa only [sub_zero] using martingale_exp_sub_of_indep_increments (ψ := fun _ ↦ (0 : ℝ)) hX
    hind hint hmean

end MathFin
