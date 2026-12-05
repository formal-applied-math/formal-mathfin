/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Probability.Jumps.CompoundPoissonMGF
public import MathFin.Probability.Jumps.CompoundSum
public import MathFin.Probability.Jumps.PoissonRandomMeasure
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Probability.Independence.InfinitePi

/-!
# The compound-Poisson law and its convolution semigroup

The law of the compound sum `∑_{i<N} Xᵢ` of a `Poisson(Λ)` count `N` and i.i.d. summands of law
`ν`, independent of the count, is `compoundPoissonMeasure Λ ν`: the image of
`Poisson(Λ) ⊗ ν^ℕ` under `(n, x) ↦ ∑_{i<n} xᵢ`. It is the law of the jump part of a jump-diffusion
over a period with expected jump count `Λ` (`Models/Jumps/JumpDiffusionProcess.lean`) and of the
aggregate claims of a collective risk model.

Its characteristic function is `exp(Λ(φ_ν(t) − 1))`, with `φ_ν` that of `ν`
(`charFun_compoundPoissonMeasure`): for a fixed count the characteristic function of an
independent sum is the product `φ_ν(t)ⁿ` (Mathlib's `iIndepFun.charFun_map_fun_finsetSum_eq_prod`),
and the Poisson generating function over `ℂ` (`PoissonPgf.integral_pow_poissonMeasure_complex`)
integrates the count out. The convolution semigroup
`compoundPoissonMeasure Λ₁ ν ∗ compoundPoissonMeasure Λ₂ ν = compoundPoissonMeasure (Λ₁ + Λ₂) ν`
is then the product of the characteristic functions determining the law
(`compoundPoissonMeasure_conv`), the compound analogue of Mathlib's
`poissonMeasure_conv_poissonMeasure`. Where the jump law has the exponential moment `∫ e^{θx} dν`,
the moment-generating function is `exp(Λ(∫ e^{θx} dν − 1))`
(`integral_exp_mul_compoundPoissonMeasure`), the aggregate-loss moment-generating function of
`Probability/Jumps/CompoundPoissonMGF.lean`.

## Main definitions

* `compoundPoissonMeasure Λ ν`: the law of a `Poisson(Λ)` number of i.i.d. summands of law `ν`.

## Main results

* `charFun_compoundPoissonMeasure`: its characteristic function is `exp(Λ(φ_ν(t) − 1))`.
* `compoundPoissonMeasure_conv`: `compoundPoissonMeasure Λ₁ ν ∗ compoundPoissonMeasure Λ₂ ν
  = compoundPoissonMeasure (Λ₁ + Λ₂) ν`.
* `integral_exp_mul_compoundPoissonMeasure`: its moment-generating function.

## References

* [Cont and Tankov, *Financial Modelling with Jump Processes*][ContTankov2004], Ch. 3
* [K. Sato, *Lévy Processes and Infinitely Divisible Distributions*][Sato1999], Ch. 1
* [Klugman, Panjer and Willmot, *Loss Models*][KlugmanPanjerWillmot], Thm 9.3

## Tags

compound Poisson, convolution semigroup, characteristic function, Lévy process, aggregate loss,
MSC 60G51, MSC 60E07, MSC 91G05
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The **compound-Poisson law**: the law of `∑_{i<N} Xᵢ` for a `Poisson(Λ)` count `N` and i.i.d.
summands `Xᵢ` of law `ν`, all independent; the image of `Poisson(Λ) ⊗ ν^ℕ` under
`(n, x) ↦ ∑_{i<n} xᵢ`. -/
noncomputable def compoundPoissonMeasure (Λ : ℝ≥0) (ν : Measure ℝ) : Measure ℝ :=
  ((poissonMeasure Λ).prod (Measure.infinitePi fun _ : ℕ ↦ ν)).map
    fun p ↦ ∑ i ∈ Finset.range p.1, p.2 i

instance isProbabilityMeasure_compoundPoissonMeasure (Λ : ℝ≥0) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (compoundPoissonMeasure Λ ν) :=
  by unfold compoundPoissonMeasure; infer_instance

variable {Λ Λ₁ Λ₂ : ℝ≥0} {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- **The compound-Poisson law has characteristic function `exp(Λ(φ_ν(t) − 1))`.** For a fixed
count `n` the sum of `n` independent summands of law `ν` has characteristic function `φ_ν(t)ⁿ`; the
Poisson generating function over `ℂ` integrates the count out. -/
theorem charFun_compoundPoissonMeasure (Λ : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (t : ℝ) :
    charFun (compoundPoissonMeasure Λ ν) t = Complex.exp (Λ * (charFun ν t - 1)) := by
  have hn (n : ℕ) : ∫ x, Complex.exp (t * (∑ i ∈ Finset.range n, x i : ℝ) * Complex.I)
      ∂(Measure.infinitePi fun _ : ℕ ↦ ν) = charFun ν t ^ n := by
    have hind : iIndepFun (fun (i : ℕ) (x : ℕ → ℝ) ↦ x i) (Measure.infinitePi fun _ : ℕ ↦ ν) :=
      iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun _ x ↦ x) (by fun_prop)
    have h := congrFun (iIndepFun.charFun_map_fun_finsetSum_eq_prod (s := Finset.range n)
      (fun i _ ↦ (measurable_pi_apply i).aemeasurable) (hind.restrict _)) t
    rw [Finset.prod_congr rfl fun c _ ↦
      by rw [(measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) c).map_eq],
      Finset.prod_const, Finset.card_range] at h
    replace h : charFun (Measure.map (fun ω : ℕ → ℝ ↦ ∑ i ∈ Finset.range n, ω i)
        (Measure.infinitePi fun _ : ℕ ↦ ν)) t = charFun ν t ^ n := h
    rw [← h, charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
  have hm : Measurable fun p : ℕ × (ℕ → ℝ) ↦
      Complex.exp (t * (∑ i ∈ Finset.range p.1, p.2 i : ℝ) * Complex.I) :=
    have := measurable_sum_range_prod
    by fun_prop
  have hb (p : ℕ × (ℕ → ℝ)) :
      ‖Complex.exp (t * (∑ i ∈ Finset.range p.1, p.2 i : ℝ) * Complex.I)‖ = 1 := by
    rw [← Complex.ofReal_mul]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [charFun_apply_real, compoundPoissonMeasure, integral_map
    measurable_sum_range_prod.aemeasurable (by fun_prop), integral_prod _
    ((integrable_const (1 : ℝ)).mono hm.aestronglyMeasurable
      (ae_of_all _ fun p ↦ by simpa only [norm_one] using (hb p).le))]
  calc _ = ∫ n, charFun ν t ^ n ∂(poissonMeasure Λ) := integral_congr_ae (ae_of_all _ hn)
    _ = _ := PoissonPgf.integral_pow_poissonMeasure_complex Λ _

/-- **The compound-Poisson laws form a convolution semigroup in the rate**:
`compoundPoissonMeasure Λ₁ ν ∗ compoundPoissonMeasure Λ₂ ν = compoundPoissonMeasure (Λ₁ + Λ₂) ν`.
The characteristic functions `exp(Λ(φ_ν − 1))` multiply, and a law is determined by its
characteristic function. It is the compound analogue of `poissonMeasure_conv_poissonMeasure`: the
increments of a compound-Poisson process over disjoint periods are independent with these laws. -/
theorem compoundPoissonMeasure_conv (Λ₁ Λ₂ : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    compoundPoissonMeasure Λ₁ ν ∗ compoundPoissonMeasure Λ₂ ν
      = compoundPoissonMeasure (Λ₁ + Λ₂) ν := by
  refine Measure.ext_of_charFun ?_
  ext t
  rw [charFun_conv, charFun_compoundPoissonMeasure, charFun_compoundPoissonMeasure,
    charFun_compoundPoissonMeasure, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **No jumps, no sum**: at rate `0` the compound-Poisson law is the point mass at `0`. -/
theorem compoundPoissonMeasure_zero (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    compoundPoissonMeasure 0 ν = Measure.dirac 0 := by
  refine Measure.ext_of_charFun ?_
  ext t
  simp [charFun_compoundPoissonMeasure]

/-- **The canonical compound-Poisson model**: on `ℕ × (ℕ → ℝ)` with `Poisson(Λ) ⊗ ν^ℕ`, the first
coordinate is a `Poisson(Λ)` count independent of the i.i.d. coordinates of the second, each of
law `ν`. -/
theorem isCompoundPoisson_canonical (Λ : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IsCompoundPoisson ((poissonMeasure Λ).prod (Measure.infinitePi fun _ : ℕ ↦ ν)) Λ
      (fun p ↦ p.1) (fun i p ↦ p.2 i) ∧
    ∀ i, HasLaw (fun p : ℕ × (ℕ → ℝ) ↦ p.2 i) ν
      ((poissonMeasure Λ).prod (Measure.infinitePi fun _ : ℕ ↦ ν)) := by
  have hsizes : MeasurePreserving (fun p : ℕ × (ℕ → ℝ) ↦ p.2)
      ((poissonMeasure Λ).prod (Measure.infinitePi fun _ : ℕ ↦ ν))
      (Measure.infinitePi fun _ : ℕ ↦ ν) := measurePreserving_snd
  have hJ (i : ℕ) : HasLaw (fun p : ℕ × (ℕ → ℝ) ↦ p.2 i) ν
      ((poissonMeasure Λ).prod (Measure.infinitePi fun _ : ℕ ↦ ν)) :=
    ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) i).comp hsizes).hasLaw
  refine ⟨⟨measurePreserving_fst.hasLaw, ?_, fun i ↦ (hJ i).identDistrib (hJ 0),
    indepFun_prod (μ := poissonMeasure Λ) (ν := Measure.infinitePi fun _ : ℕ ↦ ν)
      measurable_id measurable_id⟩, hJ⟩
  refine (iIndepFun_iff_map_fun_eq_infinitePi_map (X := fun i (p : ℕ × (ℕ → ℝ)) ↦ p.2 i)
    fun i ↦ (measurable_pi_apply i).comp measurable_snd).2 ?_
  refine hsizes.map_eq.trans ?_
  congr 1
  funext i
  exact (hJ i).map_eq.symm

/-- **The moment-generating function of the compound-Poisson law.** Where the jump law has the
exponential moment `∫ e^{θx} dν < ∞`,
`∫ e^{θy} d(compoundPoissonMeasure Λ ν)(y) = exp(Λ(∫ e^{θx} dν − 1))`: the aggregate-loss
moment-generating function `compoundPoisson_mgf_of_indepFun`, read on the canonical space
`Poisson(Λ) ⊗ ν^ℕ`. -/
theorem integral_exp_mul_compoundPoissonMeasure (Λ : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {θ : ℝ} (hθ : Integrable (fun x ↦ Real.exp (θ * x)) ν) :
    ∫ y, Real.exp (θ * y) ∂(compoundPoissonMeasure Λ ν)
      = Real.exp (Λ * (∫ x, Real.exp (θ * x) ∂ν - 1)) := by
  obtain ⟨h, hJ⟩ := isCompoundPoisson_canonical Λ ν
  have hint : Integrable (fun p : ℕ × (ℕ → ℝ) ↦ Real.exp (θ * p.2 0))
      ((poissonMeasure Λ).prod (Measure.infinitePi fun _ : ℕ ↦ ν)) := by
    have h0 := hJ 0
    rw [← h0.map_eq] at hθ
    exact (integrable_map_measure (measurable_const_mul θ).exp.aestronglyMeasurable
      h0.aemeasurable).1 hθ
  rw [compoundPoissonMeasure, integral_map measurable_sum_range_prod.aemeasurable
    (measurable_const_mul θ).exp.aestronglyMeasurable]
  refine (compoundPoisson_mgf_of_indepFun Λ θ _ h.hasLaw_N h.iIndepFun_X h.identDistrib_X
    h.indepFun_N_X hint).trans ?_
  exact congrArg (fun v ↦ Real.exp (Λ * (v - 1)))
    ((hJ 0).integral_comp (measurable_const_mul θ).exp.aestronglyMeasurable)

namespace IsCompoundPoisson

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {N : Ω → ℕ} {X : ℕ → Ω → ℝ}
  {Λ : ℝ≥0}

/-- **A compound-Poisson random sum has the compound-Poisson law** of its summand's law:
`∑_{i<N} Xᵢ ∼ compoundPoissonMeasure Λ (law X₀)`. The pair (count, summands) has the product law
`Poisson(Λ) ⊗ (law X₀)^ℕ`, and the compound sum is its image under `(n, x) ↦ ∑_{i<n} xᵢ`. -/
theorem hasLaw_compoundSum (h : IsCompoundPoisson μ Λ N X) :
    HasLaw (compoundSum N X) (compoundPoissonMeasure Λ (μ.map (X 0))) μ := by
  have := h.isProbabilityMeasure
  have hpair : AEMeasurable (fun ω ↦ (N ω, fun i ↦ X i ω)) μ :=
    h.hasLaw_N.aemeasurable.prodMk h.aemeasurable_X
  have hY : μ.map (fun ω i ↦ X i ω) = Measure.infinitePi fun _ : ℕ ↦ μ.map (X 0) := by
    rw [h.iIndepFun_X.map_fun_eq_infinitePi_map₀' (fun i ↦ (h.identDistrib_X i).aemeasurable_fst)]
    congr 1
    funext i
    exact (h.identDistrib_X i).map_eq
  refine ⟨measurable_sum_range_prod.comp_aemeasurable hpair, ?_⟩
  rw [compoundPoissonMeasure, ← hY, ← h.hasLaw_N.map_eq,
    ← (indepFun_iff_map_prod_eq_prod_map_map h.hasLaw_N.aemeasurable h.aemeasurable_X).1
      h.indepFun_N_X,
    AEMeasurable.map_map_of_aemeasurable measurable_sum_range_prod.aemeasurable hpair]
  rfl

end IsCompoundPoisson

end MathFin
