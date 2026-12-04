/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import BrownianMotion.Gaussian.BrownianMotion
public import BrownianMotion.StochasticIntegral.SimpleProcess
public import MathFin.Probability.Brownian.Ito.ItoIsometryAdapted
public import MathFin.Probability.Analysis.LpMulIsometry
public import BrownianMotion.StochasticIntegral.Predictable
public import Mathlib.RingTheory.PiTensorProduct
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ReduceModChar
public import Std.Tactic.BVDecide.Normalize.Prop
public import Mathlib.Tactic.Polynomial.Basic

/-!
# The base of the Itô integral against Brownian motion

What the general-filtration Itô integral (`Filtered/Common*.lean`) and the stack built on the
natural filtration share, and what neither owns: the time axis, the elementary integrand, the
natural Brownian filtration, and the small measure-theoretic and arithmetic lemmas both stacks
cite. This module imports no Itô-integral module, so each stack can import it without the other.

## Main definitions

* `natFiltration`: the natural Brownian filtration `𝓕ᴮ_t = σ(B_u : u ≤ t)`.
* `timeMeasure`: Lebesgue measure on the time axis `ℝ≥0`.
* `elemIntegrand`: the elementary integrand `Z · 1_{(a,b]}`, a bounded weight on `Ω` switched on
  over a time band.
* `mulBddCLM`: multiplication by a bounded measurable function as a continuous operator on `L²`.
* `afterFactor`: the factor `(t, ω) ↦ 𝟙_{a < t} · Z ω`, switched on strictly after `a`.

## Main results

* `SimpleProcess.coe_finset_sum` — Degenne's `coe_add`, summed over a `Finset` (an upstream
  candidate).
* `timeMeasure_Ioc`, `timeMeasure_Ioc_inter`, `timeMeasure_singleton` — the measure of a band, of
  the overlap of two bands, and of a time point.
* `ae_fst_ne_zero_prod` — the time origin is `timeMeasure.prod μ`-null.
* `clamped_increment_eq` — the increment of a clamped single-band contribution is a Brownian
  increment over a shifted band (pure `min`/`max` algebra).
* `overlap_truncate_eq_truncate_overlap` — truncating two bands at `T` and then overlapping them
  is overlapping and then truncating (pure `ℝ`).
* `coeFn_mulBddCLM`, `abs_afterFactor_le` — the characterising a.e. identity of `mulBddCLM`, and
  the bound `afterFactor` inherits from `Z`.

## References

* [I. Karatzas and S. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991]

## Tags

Brownian motion, stochastic integration, time measure, natural filtration, MSC 60H05
-/

@[expose] public section

namespace ProbabilityTheory.SimpleProcess

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [MeasurableSpace E] [NormedSpace ℝ E] [BorelSpace E]
  [SecondCountableTopology E] {𝓕 : MeasureTheory.Filtration ι mΩ}

/-- The coercion of a finite sum of simple processes is the sum of the coercions: `coe_zero` and
`coe_add` make the coercion an additive map, and `map_sum` sums it. -/
theorem coe_finset_sum {κ : Type*} (s : Finset κ) (W : κ → SimpleProcess E 𝓕) :
    ⇑(∑ k ∈ s, W k) = ∑ k ∈ s, ⇑(W k) :=
  map_sum (⟨⟨fun V ↦ ⇑V, coe_zero⟩, coe_add⟩ : SimpleProcess E 𝓕 →+ ι → Ω → E) W s

end ProbabilityTheory.SimpleProcess

namespace MathFin
namespace ItoIntegralL2

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal InnerProductSpace

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {B : ℝ≥0 → Ω → ℝ}

/-- The **natural Brownian filtration** `𝓕ᴮ_t = σ(B_u : u ≤ t)`. -/
noncomputable def natFiltration (hBmeas : ∀ t, Measurable (B t)) : Filtration ℝ≥0 mΩ :=
  Filtration.natural B (fun t ↦ (hBmeas t).stronglyMeasurable)

/-- `B` is adapted to its own natural filtration
(Mathlib's `Filtration.stronglyAdapted_natural`). -/
theorem stronglyAdapted_natFiltration (hBmeas : ∀ t, Measurable (B t)) :
    StronglyAdapted (natFiltration hBmeas) B :=
  Filtration.stronglyAdapted_natural _


/-! ### The time measure `ν` — Lebesgue on `ℝ≥0`

The CLM domain is `L2Predictable ν μ = Lp ℝ 2 ((ν.prod μ).trim 𝓕.predictable_le_prod)`
(Degenne's `L2M`). The interval overlap appearing in the isometry **is** Lebesgue length
(it comes from `E[(Bₜ−Bₛ)²] = t−s`), so `ν` must be Lebesgue measure on the time axis `ℝ≥0`.
Since `ℝ≥0` carries no canonical `volume`, we take the comap of `volume` along the (closed,
hence measurable) embedding `ℝ≥0 ↪ ℝ`. -/

/-- The coercion `ℝ≥0 → ℝ` as a measurable embedding (it is a closed embedding). -/
lemma measurableEmbedding_nnrealCoe : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
  NNReal.isClosedEmbedding_coe.measurableEmbedding

/-- Lebesgue measure on the time axis `ℝ≥0` — the comap of `volume` along `ℝ≥0 ↪ ℝ`. -/
noncomputable def timeMeasure : Measure ℝ≥0 := Measure.comap ((↑) : ℝ≥0 → ℝ) volume

/-- `timeMeasure` of a time interval `(a, b]` is its length `b - a`. -/
lemma timeMeasure_Ioc (a b : ℝ≥0) :
    timeMeasure (Set.Ioc a b) = ENNReal.ofReal ((b : ℝ) - a) := by
  have himg : ((↑) : ℝ≥0 → ℝ) '' Set.Ioc a b = Set.Ioc (a : ℝ) b := by
    ext x
    simp only [Set.mem_image, Set.mem_Ioc]
    constructor
    · rintro ⟨y, ⟨hay, hyb⟩, rfl⟩
      exact ⟨by exact_mod_cast hay, by exact_mod_cast hyb⟩
    · rintro ⟨hax, hxb⟩
      have hx0 : 0 ≤ x := le_of_lt (lt_of_le_of_lt a.coe_nonneg hax)
      exact ⟨⟨x, hx0⟩, ⟨by exact_mod_cast hax, by exact_mod_cast hxb⟩, rfl⟩
  rw [timeMeasure, measurableEmbedding_nnrealCoe.comap_apply, himg, Real.volume_Ioc]

/-- The `vol((p.1,p.2] ∩ (q.1,q.2])` factor of the Itô-isometry double sum, as a
`timeMeasure` of the intersection of two time intervals. -/
lemma timeMeasure_Ioc_inter (a b c d : ℝ≥0) :
    timeMeasure (Set.Ioc a b ∩ Set.Ioc c d)
      = ENNReal.ofReal (min (b : ℝ) d - max (a : ℝ) c) := by
  rw [Set.Ioc_inter_Ioc, timeMeasure_Ioc, NNReal.coe_min, NNReal.coe_max]

/-- `timeMeasure` is finite on compacts (comap of `volume`, which is, along the
continuous measurable embedding `ℝ≥0 ↪ ℝ`). -/
instance : IsFiniteMeasureOnCompacts timeMeasure :=
  IsFiniteMeasureOnCompacts.comap' volume NNReal.continuous_coe measurableEmbedding_nnrealCoe

/-- `timeMeasure` is σ-finite (Lebesgue on the locally compact, σ-compact `ℝ≥0`). -/
instance : SigmaFinite timeMeasure := inferInstance

/-- `timeMeasure` of a single time point is `0` (Lebesgue is non-atomic). -/
lemma timeMeasure_singleton (a : ℝ≥0) : timeMeasure {a} = 0 := by
  rw [timeMeasure, measurableEmbedding_nnrealCoe.comap_apply, Set.image_singleton,
    Real.volume_singleton]


/-- **The elementary integrand** `Z·1_{(a,b]}`: a bounded weight on `Ω` switched on over a
time band. It is the atom of every simple process (`rectTerm` below is this at the band `p`
with weight `V.value p`) and, in the tower above, the integrand on which a stochastic integral
is pinned to its Riemann–Stieltjes value. It depends on neither the driver nor the
filtration. -/
noncomputable def elemIntegrand (a b : ℝ≥0) (Z : Ω → ℝ) : ℝ≥0 × Ω → ℝ :=
  fun z ↦ (Set.Ioc a b).indicator (fun _ ↦ (1 : ℝ)) z.1 * Z z.2


/-- The time origin is `timeMeasure.prod μ`-null, the time fibre `{⊥}` being Lebesgue-null. -/
lemma ae_fst_ne_zero_prod (μ : Measure Ω) [SFinite μ] :
    ∀ᵐ z : ℝ≥0 × Ω ∂(timeMeasure.prod μ), z.1 ≠ 0 := by
  rw [Filter.eventually_iff, mem_ae_iff,
      show {z : ℝ≥0 × Ω | z.1 ≠ 0}ᶜ = {(0 : ℝ≥0)} ×ˢ (Set.univ : Set Ω) from by ext z; simp,
      Measure.prod_prod, timeMeasure_singleton, zero_mul]


end ItoIntegralL2

namespace ItoIntegralProcess

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {Ω : Type*} {B : ℝ≥0 → Ω → ℝ}

/-- **Clamped-increment identity.** For `u ≤ v` and `i ≤ j`, the increment between
times `i` and `j` of the single-interval contribution `t ↦ B_{v∧t} − B_{u∧t}` is
the Brownian increment over `[u∨i, (u∨i)∨(v∧j)]` — so it is a martingale
difference past `𝓕_i`. (`B` is an arbitrary path here; pure `min`/`max` algebra.) -/
lemma clamped_increment_eq {u v i j : ℝ≥0} (huv : u ≤ v) (hij : i ≤ j)
    (ω : Ω) :
    (B (min v j) ω - B (min u j) ω) - (B (min v i) ω - B (min u i) ω)
      = B (max (max u i) (min v j)) ω - B (max u i) ω := by
  rcases le_total i u with h1 | h1 <;> rcases le_total j u with h2 | h2 <;>
    rcases le_total i v with h3 | h3 <;> rcases le_total j v with h4 | h4 <;>
      simp_all <;> grind

end ItoIntegralProcess

namespace ItoIntegralProcessGeneral

/-- **Band-overlap reconciliation (pure ℝ).** B1a's time-indexed isometry expresses the
overlap of two predictable rectangles as `max 0 (min(p.2∧t, q.2∧t) − max(p.1∧t, q.1∧t))`
(each endpoint individually truncated at `t`), whereas the band-restricted cross-integral
(`integral_rectTerm_mul_band`) produces `max 0 (min(p.2∧q.2, t) − max(p.1, q.1))` (the joint
overlap intersected with `(0,t]`). These are equal: both measure the length of
`(p.1,p.2] ∩ (q.1,q.2] ∩ (0,t]`. When the joint overlap is nonempty its left endpoint
`max p.1 q.1 < t`, so the individual `∧t`-truncations on the left are inert; when empty,
both clamp to `0`. -/
lemma overlap_truncate_eq_truncate_overlap (P1 P2 Q1 Q2 T : ℝ) :
    max 0 (min (min P2 T) (min Q2 T) - max (min P1 T) (min Q1 T))
      = max 0 (min (min P2 Q2) T - max P1 Q1) := by
  -- The right endpoints coincide unconditionally: `(P2∧T)∧(Q2∧T) = (P2∧Q2)∧T`.
  have hR : min (min P2 T) (min Q2 T) = min (min P2 Q2) T := by
    rw [min_min_min_comm, min_self]
  rw [hR]
  rcases le_total (max P1 Q1) T with hLT | hLT
  · -- Overlap can be nonempty: the left `∧t`-truncations are inert.
    rw [min_eq_left ((le_max_left P1 Q1).trans hLT),
        min_eq_left ((le_max_right P1 Q1).trans hLT)]
  · -- `max P1 Q1 ≥ T ≥` right endpoint: both differences are `≤ 0`, both clamp to `0`.
    have hRle : min (min P2 Q2) T ≤ T := min_le_right _ _
    have hL : max (min P1 T) (min Q1 T) = T := by
      apply le_antisymm (max_le (min_le_right _ _) (min_le_right _ _))
      rcases le_total P1 Q1 with h | h
      · rw [max_eq_right h] at hLT; exact le_max_of_le_right (le_min hLT le_rfl)
      · rw [max_eq_left h] at hLT; exact le_max_of_le_left (le_min hLT le_rfl)
    rw [hL, max_eq_left (by linarith : min (min P2 Q2) T - T ≤ 0),
        max_eq_left (by linarith : min (min P2 Q2) T - max P1 Q1 ≤ 0)]

end ItoIntegralProcessGeneral

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {Ω : Type*}

/-! ### Multiplication by a bounded measurable function on `L²`

The one reusable abstraction of the locality files. Both scalings needed there — by
`afterFactor a Z` on the predictable `L²(trim_T)`, and by `Z` itself on `L²(μ)`
— are instances. -/

section MulBdd

variable {α : Type*} {mα : MeasurableSpace α} {ν : Measure α}

/-- `g·f` is `L²` whenever `f` is and `g` is measurable and bounded. -/
theorem memLp_mul_of_bdd {g : α → ℝ} (hg : Measurable g) {C : ℝ} (hgC : ∀ x, |g x| ≤ C)
    (f : Lp ℝ 2 ν) : MemLp (fun x ↦ g x * f x) 2 ν := by
  refine MemLp.mono ((Lp.memLp f).const_mul C)
    (hg.stronglyMeasurable.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right ((hgC x).trans (le_abs_self C)) (abs_nonneg _)

/-- **Multiplication by a bounded measurable function is a continuous operator on `L²`**,
of operator norm at most `|C|`. Pointwise multiplication descends to `Lp` classes
because the pointwise bound `|g·f| ≤ |C|·|f|` survives the a.e. quotient. -/
noncomputable def mulBddCLM (ν : Measure α) {g : α → ℝ} (hg : Measurable g) {C : ℝ}
    (hgC : ∀ x, |g x| ≤ C) : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_mul_of_bdd hg hgC f).toLp _
      map_add' := fun f₁ f₂ ↦ by
        refine Lp.ext ?_
        filter_upwards [(memLp_mul_of_bdd hg hgC (f₁ + f₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_mul_of_bdd hg hgC f₁).toLp (fun x ↦ g x * f₁ x))
            ((memLp_mul_of_bdd hg hgC f₂).toLp (fun x ↦ g x * f₂ x)),
          (memLp_mul_of_bdd hg hgC f₁).coeFn_toLp, (memLp_mul_of_bdd hg hgC f₂).coeFn_toLp,
          Lp.coeFn_add f₁ f₂] with x e0 e1 e2 e3 e4
        simp only [e0, e1, e2, e3, e4, Pi.add_apply]
        ring
      map_smul' := fun c f ↦ by
        refine Lp.ext ?_
        filter_upwards [(memLp_mul_of_bdd hg hgC (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_mul_of_bdd hg hgC f).toLp (fun x ↦ g x * f x)),
          (memLp_mul_of_bdd hg hgC f).coeFn_toLp, Lp.coeFn_smul c f] with x e0 e1 e2 e3
        simp only [e0, e1, e2, e3, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        ring }
    |C| (fun f ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [(memLp_mul_of_bdd hg hgC f).coeFn_toLp] with x hx
      rw [hx, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right ((hgC x).trans (le_abs_self C)) (abs_nonneg _))

/-- The characterising a.e. identity for `mulBddCLM`. -/
theorem coeFn_mulBddCLM (ν : Measure α) {g : α → ℝ} (hg : Measurable g) {C : ℝ}
    (hgC : ∀ x, |g x| ≤ C) (f : Lp ℝ 2 ν) :
    ⇑(mulBddCLM ν hg hgC f) =ᵐ[ν] fun x ↦ g x * f x :=
  (memLp_mul_of_bdd hg hgC f).coeFn_toLp

end MulBdd

/-! ### The `𝓕_a`-measurable factor, switched on after `a` -/

/-- A `𝓕_a`-measurable factor `Z`, switched on strictly after time `a`:
`(t, ω) ↦ 𝟙_{a < t}·Z ω`. The switch is not cosmetic — `(t, ω) ↦ Z ω` is not a
predictable process, and this is the smallest correction that makes it one. -/
noncomputable def afterFactor (a : ℝ≥0) (Z : Ω → ℝ) : ℝ≥0 × Ω → ℝ :=
  fun p ↦ if a < p.1 then Z p.2 else 0

/-- `afterFactor` inherits a bound on `Z` (the `max … 0` covers the switched-off
region without assuming `Ω` nonempty). -/
lemma abs_afterFactor_le {a : ℝ≥0} {Z : Ω → ℝ} {C : ℝ} (hZb : ∀ ω, |Z ω| ≤ C)
    (p : ℝ≥0 × Ω) : |afterFactor a Z p| ≤ max C 0 := by
  simp only [afterFactor]
  split_ifs with h
  · exact (hZb p.2).trans (le_max_left _ _)
  · simp


end MathFin
