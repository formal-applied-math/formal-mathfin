/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla, Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.BrownianFamily
public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoLinear
public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoMaximal
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-!
# Weak solutions of a stochastic differential equation

The equation is `dX = b(t, X) dt + σ(t, X) dB` for a state in `ι → ℝ` with `ι` finite, and for a
finite Brownian family `B` on **any** filtration. The state is written in coordinates because the
Itô formula of the library is.

A *solution* on a given space with a given `B` is a continuous adapted process that satisfies the
integral equation. A *weak solution* is a solution on some space with some `B`. What is left of it
when the space is forgotten is its *law*, a measure on the paths `C(ℝ≥0, ι → ℝ)`. The file has the
definitions of *uniqueness in law* and of *pathwise uniqueness*, both among the solutions with paths
in a given set `𝒞`, for example the paths that stay at zero once they are there.

## Conventions

* **Integrability on every path.** The integrands are admissible for the Lebesgue integral and for
  `localItoMod` on every path. The usual definition asks this almost surely.
* **The filtration** need not contain the null sets or be right continuous.
* **The start** is any random variable that is known at time zero, with no moment.
* **The driver.** The weak solutions, and the two notions of uniqueness, are for Brownian families
  with all paths continuous.
* **Pathwise uniqueness is for two solutions on one filtration**, as in Revuz and Yor. Karatzas and
  Shreve (Definition 5.3.2) allow two filtrations with one Brownian motion, which is formally more.
  If the coefficients are integrable along every continuous path it follows
  (`SDEPathwiseUniqueOn.ae_eq_of_filtrations` in `YamadaWatanabe.lean`).

## Main definitions

* `IsSDESolution hB b σ T y X`: `X` solves the equation on `[0, T]` with the start `y`.
* `SolvesSDE hB b σ X`: the process with the paths `X ω` solves the equation on every `[0, T]`.
* `IsWeakSolutionLaw b σ Q`: `Q` is the law of a weak solution.
* `SDEUniqueInLawOn b σ 𝒞`, `SDEUniqueInLaw b σ`: uniqueness in law.
* `SDEPathwiseUniqueOn b σ 𝒞`, `SDEPathwiseUnique b σ`: pathwise uniqueness.
* `PathIntegrableCoeff b σ T`, `IsPathIntegrableCoeff b σ`: along every continuous path the drift is
  integrable and the diffusion coefficient square integrable in time, on `[0, T]` and on every
  `[0, T]`.

## Main results

* `forall_isSDESolution_iff`: a solution on every horizon with the start `y`, in the two forms.
* `IsSDESolution.mono_horizon`: a solution on `[0, T]` is one on each shorter interval.
* `integrableOn_comp_of_norm_le`, `integrableOn_sq_comp_of_norm_le`: a coefficient that is bounded
  along a path gives integrands of the two integrals.
* `IsPathIntegrableCoeff.of_locallyBounded`, `IsPathIntegrableCoeff.of_continuous`: coefficients
  that are bounded on bounded sets of times and states are path-integrable, and so are continuous
  coefficients that do not depend on time.
* `IsSDESolution.congr`, `SolvesSDE.exists_forall_start`: a solution may be changed on a null set.
* `SDEUniqueInLaw.existsUnique_isWeakSolutionLaw`: existence and uniqueness of the law of the
  solution from a given law of the start.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Section 5.3
* [D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*][RevuzYor], Chapter IX, §1

## Tags

stochastic differential equation, weak solution, uniqueness in law, pathwise uniqueness, MSC 60H10
-/

@[expose] public section

noncomputable section

namespace MathFinLib.FilteredIto

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.LocalIto
open scoped NNReal ENNReal

universe u v

/-! ### Solutions on a given space -/

section Solution

variable {Ω ι J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [Fintype ι] [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}

/-- **`X` solves `dX = b(t, X) dt + σ(t, X) dB`, `X₀ = y`, on `[0, T]`**, for the Brownian family
`B` on the filtration `ℱ`. The paths are continuous, the drift is integrable and the diffusion
coefficient square integrable in time on each path, and the integral equation holds almost surely
at all times of `[0, T]` at once. After `T` nothing is asked but continuity and adaptedness. -/
structure IsSDESolution (hB : IsBrownianFamily B ℱ μ) (b : ℝ≥0 → (ι → ℝ) → ι → ℝ)
    (σ : ℝ≥0 → (ι → ℝ) → ι → J → ℝ) (T : ℝ≥0) (y : Ω → ι → ℝ) (X : ℝ≥0 → Ω → ι → ℝ) : Prop where
  /-- `X` is adapted to `ℱ`. -/
  adapted : StronglyAdapted ℱ X
  /-- Every path is continuous. -/
  continuous : ∀ ω, Continuous fun t ↦ X t ω
  /-- The drift is integrable in time on every path. -/
  drift : ∀ i ω, IntegrableOn (fun s ↦ b s (X s ω) i) (Ioc 0 T) timeMeasure
  /-- The diffusion coefficient is an integrand of the local Itô integral. -/
  diffusion : ∀ i j, PathwiseSquareIntegrable ℱ T fun s ω ↦ σ s (X s ω) i j
  /-- The integral equation, on one event of full measure for all times. -/
  equation : ∀ᵐ ω ∂μ, ∀ t ≤ T, ∀ i, X t ω i = y ω i + ∫ s in Ioc 0 t, b s (X s ω) i ∂timeMeasure
    + ∑ j, localItoMod (hB.filtered j) (diffusion i j) t ω

/-- The process with the paths `X ω` solves `dX = b(t, X) dt + σ(t, X) dB` on `[0, ∞)`: it is a
solution on each `[0, T]`. The start is not prescribed; it is the value of the path at zero. -/
def SolvesSDE (hB : IsBrownianFamily B ℱ μ) (b : ℝ≥0 → (ι → ℝ) → ι → ℝ)
    (σ : ℝ≥0 → (ι → ℝ) → ι → J → ℝ) (X : Ω → C(ℝ≥0, ι → ℝ)) : Prop :=
  ∀ T, IsSDESolution hB b σ T (fun ω ↦ X ω 0) fun t ω ↦ X ω t

variable {b : ℝ≥0 → (ι → ℝ) → ι → ℝ} {σ : ℝ≥0 → (ι → ℝ) → ι → J → ℝ} {T : ℝ≥0}
  {y : Ω → ι → ℝ} {X : ℝ≥0 → Ω → ι → ℝ}

omit [Fintype ι] in
/-- A process given by a drift and by integrals against the Brownian family is at time zero its
start, almost surely. -/
theorem ae_eq_start_of_equation [Finite ι] (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {D : ℝ≥0 → Ω → ι → ℝ} {d : Ω → ι → ℝ}
    {β : ℝ≥0 → Ω → ι → ℝ} {γ : ℝ≥0 → Ω → ι → J → ℝ}
    (hγ : ∀ i j, PathwiseSquareIntegrable ℱ T fun s ω ↦ γ s ω i j)
    (h : ∀ᵐ ω ∂μ, ∀ t ≤ T, ∀ i, D t ω i = d ω i + ∫ s in Ioc 0 t, β s ω i ∂timeMeasure
      + ∑ j, localItoMod (hB.filtered j) (hγ i j) t ω) : D 0 =ᵐ[μ] d := by
  filter_upwards [h, ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦
    localItoMod_zero_ae (hB.filtered j) (hBc j) (hγ i j)] with ω h1 h2
  funext i
  rw [h1 0 zero_le i, Ioc_self, setIntegral_empty, add_zero,
    Finset.sum_eq_zero fun j _ ↦ h2 i j, add_zero]

omit [Fintype ι] in
/-- A solution starts from its initial value, almost surely. -/
theorem IsSDESolution.zero_ae [Finite ι] {hB : IsBrownianFamily B ℱ μ}
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (h : IsSDESolution hB b σ T y X) :
    X 0 =ᵐ[μ] y :=
  ae_eq_start_of_equation (β := fun s ω ↦ b s (X s ω)) (γ := fun s ω ↦ σ s (X s ω)) hB hBc
    h.diffusion h.equation

omit [Fintype ι] in
/-- The initial value may be changed on a null set. -/
theorem IsSDESolution.congr_start {hB : IsBrownianFamily B ℱ μ}
    (h : IsSDESolution hB b σ T y X) {y' : Ω → ι → ℝ} (hy : y =ᵐ[μ] y') :
    IsSDESolution hB b σ T y' X where
  adapted := h.adapted
  continuous := h.continuous
  drift := h.drift
  diffusion := h.diffusion
  equation := by
    filter_upwards [h.equation, hy] with ω h1 h2 t ht i
    rw [h1 t ht i, h2]

omit [Fintype ι] in
/-- A solution on `[0, T]` is one on each shorter interval. -/
theorem IsSDESolution.mono_horizon [Finite ι] {hB : IsBrownianFamily B ℱ μ}
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {t : ℝ≥0} (h : IsSDESolution hB b σ T y X)
    (ht : t ≤ T) : IsSDESolution hB b σ t y X where
  adapted := h.adapted
  continuous := h.continuous
  drift i ω := (h.drift i ω).mono_set (Ioc_subset_Ioc_right ht)
  diffusion i j := (h.diffusion i j).mono_horizon ht
  equation := by
    filter_upwards [h.equation, ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦
      localItoMod_eq_of_le_horizon (hB.filtered j) (hBc j) ((h.diffusion i j).mono_horizon ht)
        (h.diffusion i j) ht] with ω h1 h2 s hs i
    rw [h1 s (hs.trans ht) i]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ (h2 i j s hs).symm

omit [Fintype ι] in
/-- The two forms of a solution on `[0, ∞)` with the start `y`. -/
theorem forall_isSDESolution_iff [Finite ι] {hB : IsBrownianFamily B ℱ μ}
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {X : Ω → C(ℝ≥0, ι → ℝ)} :
    (∀ T, IsSDESolution hB b σ T y fun t ω ↦ X ω t) ↔
      SolvesSDE hB b σ X ∧ ∀ᵐ ω ∂μ, X ω 0 = y ω :=
  ⟨fun h ↦ have h0 : (fun ω ↦ X ω 0) =ᵐ[μ] y := (h 0).zero_ae hBc
    ⟨fun T ↦ (h T).congr_start h0.symm, h0⟩, fun h T ↦ (h.1 T).congr_start h.2⟩

omit [Fintype ι] in
/-- The value of a solution at the time `t` is known at the time `t`. -/
theorem SolvesSDE.measurable_apply [Finite ι] {hB : IsBrownianFamily B ℱ μ}
    {X : Ω → C(ℝ≥0, ι → ℝ)} (hX : SolvesSDE hB b σ X) (t : ℝ≥0) :
    Measurable[ℱ t] fun ω ↦ X ω t :=
  ((hX 0).adapted t).measurable

omit [Fintype ι] in
/-- A solution is a random element of the space of paths. -/
theorem SolvesSDE.measurable [Finite ι] {hB : IsBrownianFamily B ℱ μ}
    {X : Ω → C(ℝ≥0, ι → ℝ)} (hX : SolvesSDE hB b σ X) : Measurable X :=
  ContinuousMap.measurable_iff_eval.2 fun t ↦ (hX.measurable_apply t).mono (ℱ.le t) le_rfl

end Solution

/-- Two random paths that agree on `[0, n]` for every `n`, almost surely, agree almost surely. -/
theorem ae_eq_of_forall_nat {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [TopologicalSpace E]
    {X X' : Ω → C(ℝ≥0, E)} (h : ∀ n : ℕ, ∀ᵐ ω ∂μ, ∀ t ≤ (n : ℝ≥0), X ω t = X' ω t) :
    ∀ᵐ ω ∂μ, X ω = X' ω := by
  filter_upwards [ae_all_iff.2 h] with ω h1
  ext1 t
  obtain ⟨n, hn⟩ := exists_nat_ge t
  exact h1 n t hn

/-! ### Weak solutions, uniqueness in law, pathwise uniqueness -/

section Weak

variable {ι : Type u} {J : Type v} [Fintype J] (b : ℝ≥0 → (ι → ℝ) → ι → ℝ)
  (σ : ℝ≥0 → (ι → ℝ) → ι → J → ℝ) {𝒞 𝒞' : Set C(ℝ≥0, ι → ℝ)}

/-- `Q` is the law of a **weak solution** of `dX = b(t, X) dt + σ(t, X) dB`: of a solution on some
filtered probability space with some Brownian family with continuous paths. The spaces are those of
the universe of `ι` and `J`, which has room for the paths of the solution and of the driver. -/
def IsWeakSolutionLaw (Q : Measure C(ℝ≥0, ι → ℝ)) : Prop :=
  ∃ (Ω : Type max u v) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (B : J → ℝ≥0 → Ω → ℝ) (hB : IsBrownianFamily B ℱ P)
    (X : Ω → C(ℝ≥0, ι → ℝ)),
    (∀ j ω, Continuous fun t ↦ B j t ω) ∧ SolvesSDE hB b σ X ∧ P.map X = Q

/-- **Uniqueness in law** among the solutions whose paths lie in `𝒞` almost surely: two weak
solutions, on two spaces, with the same law of the start have the same law of the path. This does
not say that there is a solution. -/
def SDEUniqueInLawOn (𝒞 : Set C(ℝ≥0, ι → ℝ)) : Prop :=
  ∀ Q Q' : Measure C(ℝ≥0, ι → ℝ), IsWeakSolutionLaw b σ Q → IsWeakSolutionLaw b σ Q' →
    (∀ᵐ x ∂Q, x ∈ 𝒞) → (∀ᵐ x ∂Q', x ∈ 𝒞) →
    Q.map (fun x ↦ x 0) = Q'.map (fun x ↦ x 0) → Q = Q'

/-- **Uniqueness in law** among all solutions. -/
def SDEUniqueInLaw : Prop := SDEUniqueInLawOn b σ univ

/-- **Pathwise uniqueness** among the solutions whose paths lie in `𝒞` almost surely: two solutions
on one filtered space, for one Brownian family with continuous paths, with the same start, agree
almost surely. This does not say that there is a solution. -/
def SDEPathwiseUniqueOn (𝒞 : Set C(ℝ≥0, ι → ℝ)) : Prop :=
  ∀ (Ω : Type max u v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (B : J → ℝ≥0 → Ω → ℝ) (hB : IsBrownianFamily B ℱ P),
    (∀ j ω, Continuous fun t ↦ B j t ω) → ∀ X X' : Ω → C(ℝ≥0, ι → ℝ),
    SolvesSDE hB b σ X → SolvesSDE hB b σ X' → (∀ᵐ ω ∂P, X ω ∈ 𝒞) → (∀ᵐ ω ∂P, X' ω ∈ 𝒞) →
    (∀ᵐ ω ∂P, X ω 0 = X' ω 0) → ∀ᵐ ω ∂P, X ω = X' ω

/-- **Pathwise uniqueness** among all solutions. -/
def SDEPathwiseUnique : Prop := SDEPathwiseUniqueOn b σ univ

variable {b σ}

/-- Uniqueness in law among more solutions is the stronger statement. -/
theorem SDEUniqueInLawOn.mono (h : SDEUniqueInLawOn b σ 𝒞') (h𝒞 : 𝒞 ⊆ 𝒞') :
    SDEUniqueInLawOn b σ 𝒞 := fun Q Q' hQ hQ' h1 h2 ↦
  h Q Q' hQ hQ' (h1.mono fun _ hx ↦ h𝒞 hx) (h2.mono fun _ hx ↦ h𝒞 hx)

/-- Pathwise uniqueness among more solutions is the stronger statement. -/
theorem SDEPathwiseUniqueOn.mono (h : SDEPathwiseUniqueOn b σ 𝒞') (h𝒞 : 𝒞 ⊆ 𝒞') :
    SDEPathwiseUniqueOn b σ 𝒞 := fun Ω _ P _ ℱ B hB hBc X X' hX hX' h1 h2 ↦
  h Ω P ℱ B hB hBc X X' hX hX' (h1.mono fun _ hx ↦ h𝒞 hx) (h2.mono fun _ hx ↦ h𝒞 hx)

/-- **Existence and uniqueness of the law**: with uniqueness in law, a weak solution whose start has
the law `μ₀` has the only law of a weak solution with that start. -/
theorem SDEUniqueInLaw.existsUnique_isWeakSolutionLaw (h : SDEUniqueInLaw b σ)
    {μ₀ : Measure (ι → ℝ)} (hex : ∃ Q, IsWeakSolutionLaw b σ Q ∧ Q.map (fun x ↦ x 0) = μ₀) :
    ∃! Q, IsWeakSolutionLaw b σ Q ∧ Q.map (fun x ↦ x 0) = μ₀ := by
  obtain ⟨Q, hQ, h0⟩ := hex
  exact ⟨Q, ⟨hQ, h0⟩, fun Q' ⟨hQ', h0'⟩ ↦ h Q' Q hQ' hQ
    (ae_of_all _ fun _ ↦ mem_univ _) (ae_of_all _ fun _ ↦ mem_univ _) (h0'.trans h0.symm)⟩

end Weak

/-! ### A coefficient along a continuous adapted process -/

section Coefficient

variable {Ω ι J : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} [Finite ι]
  {X : ℝ≥0 → Ω → ι → ℝ} {T : ℝ≥0}

/-- A jointly measurable function of time and of a continuous adapted process is predictable. -/
theorem isStronglyPredictable_comp {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {f : ℝ≥0 → (ι → ℝ) → E}
    (hf : Measurable (Function.uncurry f)) (hX : StronglyAdapted ℱ X)
    (hXc : ∀ ω, Continuous fun t ↦ X t ω) :
    IsStronglyPredictable ℱ fun t ω ↦ f t (X t ω) := by
  have h1 : IsStronglyPredictable ℱ fun (t : ℝ≥0) (_ : Ω) ↦ t :=
    StronglyAdapted.isStronglyPredictable_of_leftContinuous (fun _ ↦ stronglyMeasurable_const)
      fun _ _ ↦ continuous_id.continuousWithinAt
  have h2 : IsStronglyPredictable ℱ X :=
    StronglyAdapted.isStronglyPredictable_of_leftContinuous hX
      fun ω _ ↦ (hXc ω).continuousWithinAt
  exact (hf.comp (h1.measurable.prodMk h2.measurable)).stronglyMeasurable

omit [Finite ι] in
/-- A coefficient that is bounded along a path on `[0, T]` is integrable in time there. -/
theorem integrableOn_comp_of_norm_le {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {f : ℝ≥0 → (ι → ℝ) → E}
    (hf : Measurable (Function.uncurry f)) {x : ℝ≥0 → ι → ℝ} (hx : Measurable x) {C : ℝ}
    (hC : ∀ s ≤ T, ‖f s (x s)‖ ≤ C) : IntegrableOn (fun s ↦ f s (x s)) (Ioc 0 T) timeMeasure :=
  Measure.integrableOn_of_bounded (M := C) (by rw [timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top)
    (hf.comp (measurable_id.prodMk hx)).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs ↦ hC s hs.2))

omit [Finite ι] in
/-- The entries of a matrix coefficient that is bounded along a path on `[0, T]` are square
integrable in time there. -/
theorem integrableOn_sq_comp_of_norm_le [Fintype J] [Fintype ι] {σ : ℝ≥0 → (ι → ℝ) → ι → J → ℝ}
    (hσ : Measurable (Function.uncurry σ)) {x : ℝ≥0 → ι → ℝ} (hx : Measurable x) {C : ℝ}
    (hC : ∀ s ≤ T, ‖σ s (x s)‖ ≤ C) (i : ι) (j : J) :
    IntegrableOn (fun s ↦ σ s (x s) i j ^ 2) (Ioc 0 T) timeMeasure :=
  integrableOn_comp_of_norm_le (f := fun s x ↦ σ s x i j ^ 2) (C := C ^ 2)
    (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hσ)).pow_const 2) hx
    fun s hs ↦ by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (((norm_le_pi_norm _ j).trans
        (norm_le_pi_norm _ i)).trans (hC s hs)) 2

end Coefficient

/-! ### Coefficients that are integrable along the paths -/

section PathIntegrable

variable {Ω ι J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {b : ℝ≥0 → (ι → ℝ) → ι → ℝ} {σ : ℝ≥0 → (ι → ℝ) → ι → J → ℝ} {T : ℝ≥0}

/-- **Path-integrable coefficients on `[0, T]`**: jointly measurable, and along every continuous
path the drift is integrable and the diffusion coefficient square integrable in time on `[0, T]`. -/
structure PathIntegrableCoeff (b : ℝ≥0 → (ι → ℝ) → ι → ℝ) (σ : ℝ≥0 → (ι → ℝ) → ι → J → ℝ)
    (T : ℝ≥0) : Prop where
  /-- The drift is jointly measurable in time and state. -/
  measurable_drift : Measurable (Function.uncurry b)
  /-- The diffusion coefficient is jointly measurable in time and state. -/
  measurable_diffusion : Measurable (Function.uncurry σ)
  /-- The drift is integrable in time along every continuous path. -/
  drift : ∀ {x : ℝ≥0 → ι → ℝ}, Continuous x → ∀ i,
    IntegrableOn (fun s ↦ b s (x s) i) (Ioc 0 T) timeMeasure
  /-- The diffusion coefficient is square integrable in time along every continuous path. -/
  diffusion : ∀ {x : ℝ≥0 → ι → ℝ}, Continuous x → ∀ i j,
    IntegrableOn (fun s ↦ σ s (x s) i j ^ 2) (Ioc 0 T) timeMeasure

/-- **Path-integrable coefficients**: on every `[0, T]`. -/
def IsPathIntegrableCoeff (b : ℝ≥0 → (ι → ℝ) → ι → ℝ) (σ : ℝ≥0 → (ι → ℝ) → ι → J → ℝ) : Prop :=
  ∀ T, PathIntegrableCoeff b σ T

/-- **Coefficients that are bounded on bounded sets of states**, uniformly in `t ≤ T`, are
path-integrable on `[0, T]` if they are jointly measurable. -/
theorem PathIntegrableCoeff.of_locallyBounded [Fintype ι] [Fintype J]
    (hb : Measurable (Function.uncurry b)) (hσ : Measurable (Function.uncurry σ))
    (h : ∀ R : ℝ≥0, ∃ C : ℝ, ∀ t ≤ T, ∀ x, ‖x‖ ≤ R → ‖b t x‖ ≤ C ∧ ‖σ t x‖ ≤ C) :
    PathIntegrableCoeff b σ T := by
  have hC {x : ℝ≥0 → ι → ℝ} (hx : Continuous x) :
      ∃ C : ℝ, ∀ s ≤ T, ‖b s (x s)‖ ≤ C ∧ ‖σ s (x s)‖ ≤ C := by
    obtain ⟨R, hR⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
      hx.continuousOn
    obtain ⟨C, hC⟩ := h R.toNNReal
    exact ⟨C, fun s hs ↦ hC s hs _ ((hR s ⟨zero_le, hs⟩).trans (Real.le_coe_toNNReal R))⟩
  refine ⟨hb, hσ, fun hx i ↦ ?_, fun hx i j ↦ ?_⟩
  · obtain ⟨C, hC⟩ := hC hx
    exact (integrableOn_comp_of_norm_le hb hx.measurable fun s hs ↦ (hC s hs).1).eval i
  · obtain ⟨C, hC⟩ := hC hx
    exact integrableOn_sq_comp_of_norm_le hσ hx.measurable (fun s hs ↦ (hC s hs).2) i j

/-- **Locally bounded coefficients are path-integrable**: it is enough that they are jointly
measurable, and bounded on bounded sets of times and states. -/
theorem IsPathIntegrableCoeff.of_locallyBounded [Fintype ι] [Fintype J]
    (hb : Measurable (Function.uncurry b)) (hσ : Measurable (Function.uncurry σ))
    (h : ∀ T R : ℝ≥0, ∃ C : ℝ, ∀ t ≤ T, ∀ x, ‖x‖ ≤ R → ‖b t x‖ ≤ C ∧ ‖σ t x‖ ≤ C) :
    IsPathIntegrableCoeff b σ := fun T ↦ .of_locallyBounded hb hσ (h T)

/-- **Continuous coefficients that do not depend on time are path-integrable.** -/
theorem IsPathIntegrableCoeff.of_continuous [Fintype ι] [Fintype J] {b : (ι → ℝ) → ι → ℝ}
    {σ : (ι → ℝ) → ι → J → ℝ} (hb : Continuous b) (hσ : Continuous σ) :
    IsPathIntegrableCoeff (fun _ ↦ b) fun _ ↦ σ := by
  refine .of_locallyBounded (hb.measurable.comp measurable_snd) (hσ.measurable.comp measurable_snd)
    fun _ R ↦ ?_
  have hK : IsCompact (Metric.closedBall (0 : ι → ℝ) R) := isCompact_closedBall 0 _
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hb.continuousOn
  obtain ⟨C', hC'⟩ := hK.exists_bound_of_continuousOn hσ.continuousOn
  exact ⟨max C C', fun _ _ x hx ↦ ⟨(hC x (mem_closedBall_zero_iff.2 hx)).trans (le_max_left _ _),
    (hC' x (mem_closedBall_zero_iff.2 hx)).trans (le_max_right _ _)⟩⟩

variable [Finite ι] {X Y : ℝ≥0 → Ω → ι → ℝ}

/-- The drift along a continuous adapted process is predictable. -/
theorem PathIntegrableCoeff.isStronglyPredictable_drift (hc : PathIntegrableCoeff b σ T)
    (hX : StronglyAdapted ℱ X) (hXc : ∀ ω, Continuous fun t ↦ X t ω) (i : ι) :
    IsStronglyPredictable ℱ fun s ω ↦ b s (X s ω) i :=
  isStronglyPredictable_comp (f := fun s x ↦ b s x i)
    ((measurable_pi_apply i).comp hc.measurable_drift) hX hXc

/-- The diffusion coefficient along a continuous adapted process is an integrand of the local Itô
integral. -/
theorem PathIntegrableCoeff.pathwiseSquareIntegrable (hc : PathIntegrableCoeff b σ T)
    (hX : StronglyAdapted ℱ X) (hXc : ∀ ω, Continuous fun t ↦ X t ω) (i : ι) (j : J) :
    PathwiseSquareIntegrable ℱ T fun s ω ↦ σ s (X s ω) i j where
  predictable := isStronglyPredictable_comp (f := fun s x ↦ σ s x i j)
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hc.measurable_diffusion)) hX hXc
  integrable_sq ω := hc.diffusion (hXc ω) i j

/-- **A solution may be changed on a null set of paths**, and after the horizon: a continuous
adapted process that agrees with a solution on `[0, T]` almost surely is a solution. -/
theorem IsSDESolution.congr [Fintype J] [IsProbabilityMeasure μ] {B : J → ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianFamily B ℱ μ} {y : Ω → ι → ℝ} (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hc : PathIntegrableCoeff b σ T) (hX : IsSDESolution hB b σ T y X) (hY : StronglyAdapted ℱ Y)
    (hYc : ∀ ω, Continuous fun t ↦ Y t ω) (h : ∀ᵐ ω ∂μ, ∀ t ≤ T, Y t ω = X t ω) :
    IsSDESolution hB b σ T y Y where
  adapted := hY
  continuous := hYc
  drift i ω := hc.drift (hYc ω) i
  diffusion := hc.pathwiseSquareIntegrable hY hYc
  equation := by
    have h1 (i : ι) (j : J) := localItoMod_congr (hB.filtered j) (hBc j) (hX.diffusion i j)
      (hc.pathwiseSquareIntegrable hY hYc i j) (h.mono fun ω hω ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [hω s hs.2])
    filter_upwards [h, hX.equation, ae_all_iff.2 fun i ↦ ae_all_iff.2 (h1 i)]
      with ω h2 h3 h4 t ht i
    rw [h2 t ht, h3 t ht i, Finset.sum_congr rfl fun j _ ↦ h4 i j t ht]
    congr 2
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [h2 s (hs.2.trans ht)]

/-- **A start on every path.** A solution that starts from the point `x` almost surely can be
changed on an event of probability zero that is known at time zero, so that it starts there on every
path. -/
theorem SolvesSDE.exists_forall_start [Fintype J] [IsProbabilityMeasure μ]
    {B : J → ℝ≥0 → Ω → ℝ} {hB : IsBrownianFamily B ℱ μ} (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hc : IsPathIntegrableCoeff b σ) {X : Ω → C(ℝ≥0, ι → ℝ)} (hX : SolvesSDE hB b σ X) {x : ι → ℝ}
    (hXx : ∀ᵐ ω ∂μ, X ω 0 = x) :
    ∃ Y, SolvesSDE hB b σ Y ∧ (∀ ω, Y ω 0 = x) ∧ ∀ᵐ ω ∂μ, Y ω = X ω := by
  classical
  let S : Set Ω := {ω | X ω 0 = x}
  have hS : MeasurableSet[ℱ 0] S := hX.measurable_apply 0 (measurableSet_singleton x)
  let Y (ω : Ω) : C(ℝ≥0, ι → ℝ) := if ω ∈ S then X ω else ContinuousMap.const _ x
  have hY (ω : Ω) (hω : ω ∈ S) : Y ω = X ω := ite_eq_left hω
  have hYad : StronglyAdapted ℱ fun t ω ↦ Y ω t := fun t ↦ by
    have he : (fun ω ↦ Y ω t) = fun ω ↦ if ω ∈ S then X ω t else x := by
      funext ω
      by_cases hω : ω ∈ S <;> simp [Y, hω]
    change StronglyMeasurable[ℱ t] fun ω ↦ Y ω t
    rw [he]
    exact StronglyMeasurable.ite (ℱ.mono zero_le _ hS) ((hX t).adapted t) stronglyMeasurable_const
  have hYs (T : ℝ≥0) : IsSDESolution hB b σ T (fun _ ↦ x) fun t ω ↦ Y ω t :=
    ((forall_isSDESolution_iff hBc).2 ⟨hX, hXx⟩ T).congr hBc (hc T) hYad
      (fun ω ↦ (Y ω).continuous) (hXx.mono fun ω hω t _ ↦ by rw [hY ω hω])
  refine ⟨Y, ((forall_isSDESolution_iff hBc).1 hYs).1, fun ω ↦ ?_, hXx.mono hY⟩
  by_cases hω : ω ∈ S
  · rw [hY ω hω]
    exact hω
  · simp only [Y, ite_eq_right hω, ContinuousMap.const_apply]

end PathIntegrable

end MathFinLib.FilteredIto
