/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Init
public import MathFin.Probability.Analysis.LpMulIsometry
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Stochastic Fubini for an `L²`-continuous linear map

A stochastic integral on a finite measure space `(S, m)` is a continuous linear map
`I : Lp ℝ 2 m →L[ℝ] F` (the Wiener, Itô and Lévy integrals all are, in `F = Lp ℝ 2 P`; the Wiener
and Itô cases are instantiated in `StochasticFubiniIto`). A parameter integral `∫ φ u dν(u)` of
`L²`-valued integrands commutes with `I`, because `I` is
continuous linear (`ContinuousLinearMap.integral_comp_comm`). What makes this the *stochastic
Fubini theorem* is the representative of the left side: the Bochner integral
`∫ φ u dν(u)` in `Lp ℝ 2 m` is the class of the pointwise parameter integral
`x ↦ ∫ ψ u x dν(u)` of any jointly integrable representatives `ψ u = φ u` (`m`-a.e.).
`coeFn_integral_ae_eq` proves that representative fact (by testing against indicators of
measurable sets and the scalar Fubini theorem), and `stochFubini_ofCLM` combines it with the
commutation.

No `StochasticIntegralTower` class is introduced: `I` as an explicit continuous linear map is
already maximal generality; the isometry of the towers is never used.

The hypotheses of `stochFubini_ofCLM` are regularity of a parameter family, and two of them
follow from the third once the family has jointly measurable representatives:
`jointIntegrable_of_integrable_lp` shows that a Bochner integrable family `φ : A → Lp ℝ 2 m`
with a jointly measurable representative `ψ` is jointly integrable, because the `L¹` norm on a
finite measure is dominated by the `L²` norm. And the Bochner integrability itself holds for a
jointly measurable kernel `k` on a countably generated space (`aestronglyMeasurable_toLp_kernel`,
by the second countability of `L²` there), so only the size `∫ ‖φ u‖ du < ∞` remains to be checked.

## Main definitions

* `JointIntegrable`: joint integrability of a family of representatives on `ν ⊗ m`.

## Main results

* `coeFn_integral_ae_eq`: the `Lp ℝ 2 m`-valued Bochner integral `∫ u, φ u ∂ν` is
  `m`-a.e. the pointwise integral `x ↦ ∫ u, ψ u x ∂ν`, for `ψ` jointly integrable.
* `stochFubini_ofCLM`: for every continuous linear `I : Lp ℝ 2 m →L[ℝ] F`,
  `∫ u, I (φ u) ∂ν = I g` for any `g ∈ Lp ℝ 2 m` representing `x ↦ ∫ u, ψ u x ∂ν`.
* `integral_norm_le_norm_mul`: on a finite measure `∫ ‖g‖ ≤ ‖g‖₂ · m(univ)^{1/2}`.
* `jointIntegrable_of_integrable_lp`: a Bochner integrable `L²`-family with a jointly measurable
  representative is jointly integrable.
* `aestronglyMeasurable_toLp_kernel`: a jointly measurable kernel is an a.e. strongly measurable
  map into `Lp ℝ 2 τ` over a countably generated space.

## References

* [M. Veraar, *The stochastic Fubini theorem revisited*][Veraar2012], Thm 2.2

## Tags

stochastic Fubini theorem, stochastic integral, Bochner integral, continuous linear map,
L2 space, MSC 60H05
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace MathFin
namespace StochasticFubini

variable {A S : Type*} {mA : MeasurableSpace A} {mS : MeasurableSpace S}
  {ν : Measure A} {m : Measure S}

/-- **Joint integrability** of a family of representatives `ψ : A → S → ℝ` on the product
`ν ⊗ m`. An abbreviation so that the product `σ`-algebra is the one of the implicit `mS`
(not the instance on a type such as `ℝ≥0 × Ω` that already carries the predictable one). -/
abbrev JointIntegrable (ψ : A → S → ℝ) (ν : Measure A) (m : Measure S) : Prop :=
  Integrable (Function.uncurry ψ) (ν.prod m)

/-- On a finite measure space the set integral over a measurable `s` commutes with the `Lp`-valued
parameter integral: the set integral is the continuous linear functional `⟪1_s, ·⟫`. -/
lemma setIntegral_integral_lp [IsFiniteMeasure m] (φ : A → Lp ℝ 2 m) (hφ : Integrable φ ν)
    {s : Set S} (hs : MeasurableSet s) :
    ∫ x in s, (∫ u, φ u ∂ν) x ∂m = ∫ u, ∫ x in s, φ u x ∂m ∂ν := by
  have key (f : Lp ℝ 2 m) : innerSL ℝ (indicatorConstLp 2 hs (measure_ne_top m s) (1 : ℝ)) f
      = ∫ x in s, f x ∂m := by
    simpa using L2.inner_indicatorConstLp_one hs (measure_ne_top m s) f
  calc ∫ x in s, (∫ u, φ u ∂ν) x ∂m
      = innerSL ℝ (indicatorConstLp 2 hs (measure_ne_top m s) (1 : ℝ)) (∫ u, φ u ∂ν) :=
        (key _).symm
    _ = ∫ u, innerSL ℝ (indicatorConstLp 2 hs (measure_ne_top m s) (1 : ℝ)) (φ u) ∂ν :=
        ((innerSL ℝ (indicatorConstLp 2 hs (measure_ne_top m s) (1 : ℝ))).integral_comp_comm
          hφ).symm
    _ = ∫ u, ∫ x in s, φ u x ∂m ∂ν := integral_congr_ae (ae_of_all _ fun u ↦ key (φ u))

/-- **The `L²`-representative fact.** The Bochner integral `∫ u, φ u ∂ν` in `Lp ℝ 2 m` is
`m`-a.e. the pointwise parameter integral `x ↦ ∫ u, ψ u x ∂ν`, where `ψ u` represents
`φ u` for `ν`-almost every `u` and `(u, x) ↦ ψ u x` is jointly integrable (on a finite `m` this
follows from joint square-integrability). -/
theorem coeFn_integral_ae_eq [IsFiniteMeasure m] [SFinite ν] (φ : A → Lp ℝ 2 m)
    (hφ : Integrable φ ν) (ψ : A → S → ℝ) (hψ : JointIntegrable ψ ν m)
    (hφψ : ∀ᵐ u ∂ν, ⇑(φ u) =ᵐ[m] ψ u) :
    ⇑(∫ u, φ u ∂ν) =ᵐ[m] fun x ↦ ∫ u, ψ u x ∂ν := by
  replace hψ : Integrable (Function.uncurry ψ) (ν.prod m) := hψ
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun s _ _ ↦ ?_) (fun s _ _ ↦ ?_)
    fun s hs _ ↦ ?_
  · exact ((Lp.memLp _).integrable one_le_two).integrableOn
  · exact hψ.integral_prod_right.integrableOn
  · have hs' : Integrable (Function.uncurry ψ) (ν.prod (m.restrict s)) :=
      hψ.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
    rw [setIntegral_integral_lp φ hφ hs]
    calc ∫ u, ∫ x in s, φ u x ∂m ∂ν = ∫ u, ∫ x in s, ψ u x ∂m ∂ν :=
          integral_congr_ae (hφψ.mono fun u hu ↦
            integral_congr_ae (hu.filter_mono (ae_mono Measure.restrict_le_self)))
      _ = ∫ x in s, ∫ u, ψ u x ∂ν ∂m := integral_integral_swap hs'

/-- **Stochastic Fubini for a continuous linear integral** (tower-agnostic). If `I` is a
continuous linear map out of `Lp ℝ 2 m` (a Wiener, Itô or Lévy integral), `φ : A → Lp ℝ 2 m`
is Bochner integrable (`∫ ‖φ u‖₂ dν < ∞`, Veraar's sharp condition), `ψ` is a jointly integrable
family of representatives of `φ`, and `g ∈ Lp ℝ 2 m` represents the integrated integrand
`x ↦ ∫ u, ψ u x ∂ν`, then
`∫ u, I (φ u) ∂ν = I g`: the parameter integral of the stochastic integrals is the stochastic
integral of the parameter integral. -/
theorem stochFubini_ofCLM {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [IsFiniteMeasure m] [SFinite ν] (I : Lp ℝ 2 m →L[ℝ] F) (φ : A → Lp ℝ 2 m)
    (hφ : Integrable φ ν) (ψ : A → S → ℝ) (hψ : JointIntegrable ψ ν m)
    (hφψ : ∀ u, ⇑(φ u) =ᵐ[m] ψ u) (g : Lp ℝ 2 m) (hg : ⇑g =ᵐ[m] fun x ↦ ∫ u, ψ u x ∂ν) :
    ∫ u, I (φ u) ∂ν = I g := by
  rw [I.integral_comp_comm hφ]
  exact congrArg I (Lp.ext ((coeFn_integral_ae_eq φ hφ ψ hψ (ae_of_all _ hφψ)).trans hg.symm))

/-- **On a finite measure the `L¹` norm is dominated by the `L²` norm**:
`∫ ‖g‖ ≤ ‖g‖₂ · m(univ)^{1/2}` (the exponent is written `1/1 - 1/2`, as in
`eLpNorm_le_eLpNorm_mul_rpow_measure_univ`). -/
lemma integral_norm_le_norm_mul [IsFiniteMeasure m] (g : Lp ℝ 2 m) :
    ∫ x, ‖g x‖ ∂m ≤
      ‖g‖ * (m Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)).toReal := by
  have hg := Lp.aestronglyMeasurable g
  have hexp : (0 : ℝ) ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal := by norm_num
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (μ := m) (f := ⇑g)
    one_le_two hg
  rw [integral_norm_eq_lintegral_eNorm hg, ← eLpNorm_one_eq_lintegral_eNorm hg, Lp.norm_def,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top g)
    (ENNReal.rpow_ne_top_of_nonneg hexp (measure_ne_top m _))) h1

/-- **A Bochner integrable `L²`-family with a jointly measurable representative is jointly
integrable.** If `φ : A → Lp ℝ 2 m` is Bochner integrable (`∫ ‖φ u‖ dν < ∞`, Veraar's condition)
and `ψ` is jointly a.e. strongly measurable with `φ u = ψ u` for almost every `u`, then `ψ` is
jointly integrable on `ν ⊗ m`: on a finite `m` the section integrals `∫ ‖ψ u‖ dm` are bounded by
`‖φ u‖₂` times a constant (`integral_norm_le_norm_mul`). -/
theorem jointIntegrable_of_integrable_lp [SFinite ν] [IsFiniteMeasure m] (φ : A → Lp ℝ 2 m)
    (hφ : Integrable φ ν) (ψ : A → S → ℝ)
    (hψm : AEStronglyMeasurable (Function.uncurry ψ) (ν.prod m))
    (hφψ : ∀ᵐ u ∂ν, ⇑(φ u) =ᵐ[m] ψ u) : JointIntegrable ψ ν m := by
  refine (integrable_prod_iff hψm).2 ⟨?_, ?_⟩
  · filter_upwards [hφψ] with u hu
    exact ((Lp.memLp (φ u)).integrable one_le_two).congr hu
  · refine Integrable.mono'
      (hφ.norm.mul_const (m Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)).toReal)
      hψm.norm.integral_prod_right' ?_
    filter_upwards [hφψ] with u hu
    have h3 : ∫ y, ‖Function.uncurry ψ (u, y)‖ ∂m ≤ ‖φ u‖ *
        (m Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)).toReal :=
      calc ∫ y, ‖Function.uncurry ψ (u, y)‖ ∂m = ∫ y, ‖φ u y‖ ∂m :=
            integral_congr_ae (hu.mono fun y hy ↦ by simp only [Function.uncurry_apply_pair, hy])
        _ ≤ _ := integral_norm_le_norm_mul (φ u)
    exact (Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)).trans_le h3

/-- A map into a second-countable metric space is measurable as soon as all its distance
functions `a ↦ dist (K a) x` are. -/
theorem measurable_of_measurable_dist {α E : Type*} [MeasurableSpace α] [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {K : α → E}
    (h : ∀ x, Measurable fun a ↦ dist (K a) x) : Measurable K := by
  refine measurable_of_isOpen fun U hU ↦ ?_
  have H : ∀ x : U, ∃ ε > 0, Metric.ball (x : E) ε ⊆ U := fun x ↦ Metric.isOpen_iff.1 hU x x.2
  choose ε hε hεU using H
  obtain ⟨T, hTc, hT⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : U ↦ Metric.ball (x : E) (ε x)) fun x ↦ Metric.isOpen_ball
  have hUeq : U = ⋃ x ∈ T, Metric.ball (x : E) (ε x) := by
    rw [hT]
    exact Set.Subset.antisymm
      (fun y hy ↦ Set.mem_iUnion.2 ⟨⟨y, hy⟩, Metric.mem_ball_self (hε ⟨y, hy⟩)⟩)
      (Set.iUnion_subset hεU)
  rw [hUeq, Set.preimage_iUnion₂]
  exact MeasurableSet.biUnion hTc fun x _ ↦ measurableSet_lt (h x) measurable_const

/-- **A jointly measurable kernel is a Borel measurable map into `L²`.** For `k : α → X → ℝ`
jointly measurable with each `k a` in `L²(τ)` on a countably generated space, `a ↦ [k a]` is
measurable for the Borel σ-algebra of the (second countable) space `Lp ℝ 2 τ`: its distance
functions `a ↦ ‖[k a] - x‖ = (∫ (k a - x)² dτ)^{1/2}` are measurable by Tonelli. -/
theorem measurable_toLp_kernel {α X : Type*} [MeasurableSpace α] [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X] {τ : Measure X} [SFinite τ]
    {k : α → X → ℝ} (hk : Measurable (Function.uncurry k)) (hmem : ∀ a, MemLp (k a) 2 τ) :
    @Measurable α (Lp ℝ 2 τ) _ (borel (Lp ℝ 2 τ)) fun a ↦ (hmem a).toLp (k a) := by
  let : MeasurableSpace (Lp ℝ 2 τ) := borel _
  have : BorelSpace (Lp ℝ 2 τ) := ⟨rfl⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  refine measurable_of_measurable_dist fun x ↦ ?_
  have hkx : Measurable fun q : α × X ↦ (k q.1 q.2 - x q.2) ^ 2 :=
    (hk.sub ((Lp.stronglyMeasurable x).measurable.comp measurable_snd)).pow_const 2
  have h1 : Measurable fun a ↦ ∫ v, (k a v - x v) ^ 2 ∂τ :=
    hkx.stronglyMeasurable.integral_prod_right'.measurable
  have h2 (a : α) :
      dist ((hmem a).toLp (k a)) x = Real.sqrt (∫ v, (k a v - x v) ^ 2 ∂τ) := by
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg ((hmem a).toLp (k a) - x)),
      lp_two_norm_sq ((hmem a).toLp (k a) - x)]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub ((hmem a).toLp (k a)) x, (hmem a).coeFn_toLp] with v h3 h4
    rw [h3, Pi.sub_apply, h4]
  change Measurable fun a ↦ dist ((hmem a).toLp (k a)) x
  rw [show (fun a ↦ dist ((hmem a).toLp (k a)) x) = fun a ↦ Real.sqrt (∫ v, (k a v - x v) ^ 2 ∂τ)
    from funext h2]
  exact Real.continuous_sqrt.measurable.comp h1

/-- A jointly measurable kernel, each section in `L²(τ)`, is an a.e. strongly measurable map into
`Lp ℝ 2 τ` for every measure `ν` on the parameter space. -/
theorem aestronglyMeasurable_toLp_kernel {α X : Type*} {mα : MeasurableSpace α}
    [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X] {τ : Measure X} [SFinite τ]
    {k : α → X → ℝ} (hk : Measurable (Function.uncurry k)) (hmem : ∀ a, MemLp (k a) 2 τ)
    (ν : Measure α) :
    AEStronglyMeasurable (fun a ↦ (hmem a).toLp (k a)) ν := by
  letI : MeasurableSpace (Lp ℝ 2 τ) := borel _
  have : BorelSpace (Lp ℝ 2 τ) := ⟨rfl⟩
  haveI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  exact (measurable_toLp_kernel hk hmem).stronglyMeasurable.aestronglyMeasurable

end StochasticFubini
end MathFin
