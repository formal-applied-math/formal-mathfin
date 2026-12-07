/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFin.Init
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.StrongLaw

/-!
# The Monte Carlo estimator: consistency and error bars

The estimator every simulation pricer is, in any measurable space of draws. For draws
`Z : ℕ → Ω → E` and a payoff `H : E → ℝ`, `sampleMean H Z n` is the average of the first `n`
sampled payoffs `H (Z i)`.

* **Consistency (strong law).** If the draws are pairwise independent, identically distributed, and
  `H ∘ Z 0` is integrable, the sample mean converges almost surely to `𝔼[H ∘ Z 0]`
  (`sampleMean_tendsto_ae`). This is Mathlib's Etemadi strong law (`strong_law_ae_real`): pairwise
  independence is all it uses.
* **Error bars (CLT).** If the draws are independent (`iIndepFun`) and identically distributed and
  `H ∘ Z 0` is in `L²`, then `√n · (sampleMean n − 𝔼[H ∘ Z 0])` converges in distribution to the
  centred normal law of variance `Var[H ∘ Z 0]` (`sampleMean_clt`; library form
  `sampleMean_clt_library`, Mathlib's `tendstoInDistribution_inv_sqrt_mul_sum_sub`). Unlike the
  strong law this needs full independence. A scheme whose draws are dependent, such as
  antithetic pairs, fits both parts once the draw is taken to be the pair and `H` the pair's
  average, since the pairs are independent and identically distributed.

Nothing here knows about prices: the law of the draws, the payoff and the identification of
`𝔼[H ∘ Z 0]` with a price are the caller's. `MathFin/Models/BlackScholes/MonteCarloPricer.lean`
reads the standard normal draw and the Black–Scholes payoffs.

## Main definitions

* `MathFin.MonteCarlo.sampleMean`: the average of `n` sampled payoffs `H (Z i ω)`.

## Main results

* `MathFin.MonteCarlo.sampleMean_tendsto_ae`: almost-sure convergence to `𝔼[H ∘ Z 0]` under
  pairwise independence.
* `MathFin.MonteCarlo.sampleMean_clt_library`, `MathFin.MonteCarlo.sampleMean_clt`: the CLT, in
  Mathlib's form and in the desk form `√n · (sampleMean n − 𝔼) ⇒ 𝓝(0, Var)`.

## References

* [P. Glasserman, *Monte Carlo Methods in Financial Engineering*][Glasserman2003], §1.1; §1.1.2

## Tags

Monte Carlo, law of large numbers, central limit theorem, estimator consistency, sample mean,
simulation pricing, MSC 65C05, MSC 60F15, MSC 60F05, JEL C63
-/

@[expose] public section

namespace MathFin.MonteCarlo

open MeasureTheory ProbabilityTheory Filter Function
open scoped Topology

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {mE : MeasurableSpace E} {μ : Measure Ω}
  {Z : ℕ → Ω → E} {H : E → ℝ}

/-- **The Monte Carlo sample mean**: the average of `n` payoffs `H (Z i)` of the draws `Z i`. -/
noncomputable def sampleMean (H : E → ℝ) (Z : ℕ → Ω → E) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range n, H (Z i ω)) / (n : ℝ)

/-- **Monte Carlo consistency** (strong law, Etemadi's pairwise form): for pairwise independent,
identically distributed draws and a measurable payoff `H` with `H ∘ Z 0` integrable, the sample
mean converges almost surely to `𝔼[H ∘ Z 0]`. -/
theorem sampleMean_tendsto_ae (hH : Measurable H) (hint : Integrable (fun ω ↦ H (Z 0 ω)) μ)
    (hid : ∀ i, IdentDistrib (Z i) (Z 0) μ μ) (hindep : _root_.Pairwise ((· ⟂ᵢ[μ] ·) on Z)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ sampleMean H Z n ω) atTop (𝓝 (∫ ω', H (Z 0 ω') ∂μ)) :=
  strong_law_ae_real (X := fun i ω ↦ H (Z i ω)) hint
    (fun _ _ hij ↦ (hindep hij).comp hH hH) fun i ↦ (hid i).comp hH

/-- **Monte Carlo error bars**, library form: for independent, identically distributed draws and a
measurable payoff `H` with `H ∘ Z 0 ∈ L²`,
`(√n)⁻¹ · (∑_{i<n} H (Z i) − n · 𝔼[H ∘ Z 0]) ⇒ 𝓝(0, Var[H ∘ Z 0])` in distribution, against any
random variable `Y` of that Gaussian law. -/
theorem sampleMean_clt_library [IsProbabilityMeasure μ] (hH : Measurable H)
    (hL2 : MemLp (fun ω ↦ H (Z 0 ω)) 2 μ) (hid : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hindep : iIndepFun Z μ) {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ'] {Y : Ω' → ℝ}
    (hY : HasLaw Y (gaussianReal 0 (Var[fun ω ↦ H (Z 0 ω); μ]).toNNReal) μ') :
    TendstoInDistribution
      (fun (n : ℕ) (ω : Ω) ↦ (Real.sqrt (n : ℝ))⁻¹ *
        (∑ i ∈ Finset.range n, H (Z i ω) - (n : ℝ) * ∫ ω', H (Z 0 ω') ∂μ))
      atTop Y (fun _ ↦ μ) μ' :=
  tendstoInDistribution_inv_sqrt_mul_sum_sub hY hL2 (hindep.comp (fun _ ↦ H) fun _ ↦ hH)
    fun i ↦ (hid i).comp hH

/-- The algebraic identity equating the library CLT integrand with the desk estimator:
`(√n)⁻¹ · (s − n·m) = √n · (s/n − m)`. -/
private lemma inv_sqrt_mul_sub_eq (s m n : ℝ) (hn : 0 ≤ n) :
    (Real.sqrt n)⁻¹ * (s - n * m) = Real.sqrt n * (s / n - m) := by
  rcases eq_or_lt_of_le hn with h0 | hpos
  · subst h0
    simp
  have hn0 : n ≠ 0 := ne_of_gt hpos
  have hnz : Real.sqrt n ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  field_simp [Real.mul_self_sqrt hn]
  rw [Real.sq_sqrt hn]

/-- **Monte Carlo error bars**, desk form: `√n · (sampleMean n − 𝔼[H ∘ Z 0]) ⇒ 𝓝(0, Var[H ∘ Z 0])`
in distribution, for independent, identically distributed draws and `H ∘ Z 0 ∈ L²`. The limit is
`gaussianReal 0 (Var[H ∘ Z 0; μ]).toNNReal`, not the standard normal. -/
theorem sampleMean_clt [IsProbabilityMeasure μ] (hH : Measurable H)
    (hL2 : MemLp (fun ω ↦ H (Z 0 ω)) 2 μ) (hid : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hindep : iIndepFun Z μ) :
    TendstoInDistribution
      (fun (n : ℕ) (ω : Ω) ↦ Real.sqrt (n : ℝ) *
        (sampleMean H Z n ω - ∫ ω', H (Z 0 ω') ∂μ))
      atTop (id : ℝ → ℝ) (fun _ ↦ μ)
      (gaussianReal 0 (Var[fun ω ↦ H (Z 0 ω); μ]).toNNReal) := by
  have hlib := sampleMean_clt_library (μ' := gaussianReal 0
      (Var[fun ω ↦ H (Z 0 ω); μ]).toNNReal) (Y := (id : ℝ → ℝ))
    hH hL2 hid hindep ⟨by fun_prop, Measure.map_id⟩
  refine TendstoInDistribution.congr (fun n ↦ ?_) Filter.EventuallyEq.rfl hlib
  filter_upwards with ω
  simp only [sampleMean]
  exact inv_sqrt_mul_sub_eq _ _ _ (by positivity)

end MathFin.MonteCarlo
