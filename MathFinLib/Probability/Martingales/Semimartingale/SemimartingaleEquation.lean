/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.FiniteMeasureFamily
public import MathFinLib.Probability.Martingales.Semimartingale.SemimartingaleGronwall
public import MathFinLib.Probability.Martingales.Semimartingale.StochasticExponential

/-!
# Stochastic differential equations driven by semimartingales

Let `Z k`, for finitely many `k`, be integrators, for example semimartingales, with jumps or
without, and let `J i`, for finitely many `i`, be adapted càdlàg processes. The equation is

`X i = J i + ∑ k, ∫ F(X) i k₋ dZ k`.

The coefficient `F` may look at the whole past of `X`. It maps adapted càdlàg processes to adapted
càdlàg processes, and it is Lipschitz: `|F(X)ₜ - F(Y)ₜ| ≤ Kₜ sup_{s ≤ t} |Xₛ - Yₛ|`, with an adapted
increasing constant `K` which is random and finite, but need not be bounded or right-continuous.
Then the equation has exactly one solution for all times, up to indistinguishability. The measure is
finite and the filtration complete; the filtration need not be right-continuous.

One of the drivers can be the time `t`, which gives the drift terms `∫ F(X) dt`. The drivers and `J`
are arbitrary in their class. No moment is asked for, nothing starts from `0`, and the jumps of the
drivers may be large. There is no explosion, because the coefficient grows at most linearly. A
component of the solution is an integrator if and only if that of `J` is; under the usual conditions
the integrators are the semimartingales. The left limit in the integrand matters: with `F(X)` itself
in the place of `F(X)₋` the integrand would see the jump of the driver.

The theorem is due to Doléans-Dade (1976) and Protter (1977) for coefficients `f(t, ω, X_{t-})`;
coefficients which depend on the past are in Protter's book. The book asks in addition that `F(X)`
and `F(Y)` agree before a stopping time if `X` and `Y` do. For the Lipschitz condition stated here
this follows and is not asked for. In the other direction the constant `K` is adapted here, and the
coefficient is càdlàg in time: coefficients which are only measurable in time are not included.

The library's equation `dX = b(t, X) dt + σ(t, X) dB` for a Brownian family (`SolvesSDE`,
`IsLipschitzCoeff.exists_unique_solvesSDE`) is not derived from this one. Its coefficients need only
be measurable in time, and its filtration need not be complete.

The wealth of a fund with a floor solves such an equation: the amount in the risky asset is a
function of the wealth. This is constant proportion portfolio insurance ([BlackPerold1992], and
[ContTankov2009] for prices with jumps). The example `PortfolioInsurance` treats it.

## Proof

The steps `X⁰ = J`, `Xⁿ⁺¹ = J + ∑ ∫ F(Xⁿ)₋ dZ` converge, since the differences of two steps are
summable uniformly on bounded intervals outside an event of small probability. This and uniqueness
follow from the stochastic Gronwall lemma of `SemimartingaleGronwall`, which goes along slices of
time on which the drivers move little. The solution is not pasted together from small intervals.

## Main definitions

* `IsFunctionalLipschitz 𝓕 P K F`: `F` is a Lipschitz coefficient with the random constant `K`.
* `IsSemimartingaleEquationSolution 𝓕 P Z J F X`: `X` solves the equation.

## Main results

* `exists_isSemimartingaleEquationSolution`: a solution exists for all times.
* `IsSemimartingaleEquationSolution.ae_eq`: two solutions are indistinguishable.
* `IsSemimartingaleEquationSolution.isIntegrator_iff`: `X i` is an integrator if and only if `J i`
  is one.
* `isFunctionalLipschitz_of_lipschitz`: the coefficients `f(t, ω, X_t)` with `f` Lipschitz in the
  state. For `f` which depends on the state alone see `isFunctionalLipschitz_of_lipschitzWith`.
* `isSemimartingaleEquationSolution_unit_iff`: the equation with one unknown and one driver.
* `stochInt_time_leftProcess_ae_eq`: with the driver `t` the integral is `∫ F(X) dt`.
* `exists_isFunctionalLipschitz_linear`: the coefficients `A X + b`, with adapted càdlàg `A`, `b`.
* `isSemimartingaleEquationSolution_iff_eq_mul_stochasticExp`: the stochastic exponential is the
  case `F(X) = X`.
* `tendstoUcp_sub_of_isFunctionalLipschitz`: Lipschitz coefficients with one constant are
  equicontinuous.

## References

* [F. Black and A. F. Perold, *Theory of constant proportion portfolio insurance*][BlackPerold1992],
  and [R. Cont and P. Tankov, *Constant proportion portfolio insurance in the presence of jumps in
  asset prices*][ContTankov2009], for the application
* [C. Doléans-Dade, *On the existence and unicity of solutions of stochastic integral
  equations*][DoleansDade1976]
* [P. E. Protter, *On the existence, uniqueness, convergence and explosions of solutions of systems
  of stochastic integral equations*][Protter1977]
* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapter V

## Tags

stochastic differential equation, semimartingale, Lipschitz coefficient, existence, uniqueness,
Picard iteration, linear equation, stochastic exponential, jump process, MSC 60H10
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open MathFinLib.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal Topology MeasureTheory.Filtration

variable {Ω ι κ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-! ### Lipschitz coefficients -/

/-- `F` is a **Lipschitz coefficient** with the constant `K`, a functional Lipschitz operator in the
words of Protter's book. It maps a family `X i`, `i ∈ ι`, of adapted càdlàg processes to adapted
càdlàg processes `F X i k`, the coefficient of the driver `k` in the equation for `X i`. The
constant `K t ω` is known at the time `t`, finite, and does not decrease in `t`. For two families
`X`, `Y`, almost surely at all times `t`, `|F(X)ₜ - F(Y)ₜ| ≤ Kₜ sup_{s ≤ t} |Xₛ - Yₛ|`, where the
supremum is also over the components. So the value of `F X` at `t` depends, almost surely, only on
the paths of `X` up to `t`. -/
structure IsFunctionalLipschitz (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (K : ℝ≥0 → Ω → ℝ≥0)
    (F : (ι → ℝ≥0 → Ω → ℝ) → ι → κ → ℝ≥0 → Ω → ℝ) : Prop where
  measurable_const : ∀ t, Measurable[𝓕 t] (K t)
  monotone_const : ∀ ω, Monotone (K · ω)
  adapted : ∀ X, (∀ i, StronglyAdapted 𝓕 (X i)) → (∀ i ω, IsCadlag (X i · ω)) →
    ∀ i k, StronglyAdapted 𝓕 (F X i k)
  cadlag : ∀ X, (∀ i, StronglyAdapted 𝓕 (X i)) → (∀ i ω, IsCadlag (X i · ω)) →
    ∀ i k ω, IsCadlag (F X i k · ω)
  le : ∀ X Y, (∀ i, StronglyAdapted 𝓕 (X i)) → (∀ i ω, IsCadlag (X i · ω)) →
    (∀ i, StronglyAdapted 𝓕 (Y i)) → (∀ i ω, IsCadlag (Y i · ω)) →
    ∀ᵐ ω ∂P, ∀ t i k, ‖F X i k t ω - F Y i k t ω‖ₑ ≤ K t ω * ⨆ j, supUpTo t (X j - Y j) ω

/-- **The left limits of the coefficients** grow at most linearly in the difference of the arguments
strictly before the present time, as long as the Lipschitz constant is at most `c`. -/
theorem IsFunctionalLipschitz.enorm_leftProcess_sub_le {K : ℝ≥0 → Ω → ℝ≥0}
    {F : (ι → ℝ≥0 → Ω → ℝ) → ι → κ → ℝ≥0 → Ω → ℝ} (hF : IsFunctionalLipschitz 𝓕 P K F)
    {X Y : ι → ℝ≥0 → Ω → ℝ} (hX : ∀ i, StronglyAdapted 𝓕 (X i)) (hXc : ∀ i ω, IsCadlag (X i · ω))
    (hY : ∀ i, StronglyAdapted 𝓕 (Y i)) (hYc : ∀ i ω, IsCadlag (Y i · ω)) (i : ι) (k : κ) :
    ∀ᵐ ω ∂P, ∀ (c : ℝ≥0) (t : ℝ≥0), 0 < t → (∀ s < t, K s ω ≤ c) →
      ‖leftProcess (F X i k - F Y i k) (t, ω)‖ₑ
        ≤ c * supBefore (fun j ↦ X j - Y j) (fun _ ↦ (t : WithTop ℝ≥0)) ω := by
  filter_upwards [hF.le X Y hX hXc hY hYc] with ω h c t ht hc
  have : (𝓝[<] t).NeBot := neBot_nhdsLT_of_pos ht
  have hlim := tendsto_leftProcess (((hF.cadlag X hX hXc i k ω).sub (hF.cadlag Y hY hYc i k ω)).2 t)
    (Z := F X i k - F Y i k)
  refine le_of_tendsto ((continuous_eNorm.tendsto _).comp hlim) ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
  refine (h s i k).trans (mul_le_mul' (ENNReal.coe_le_coe.2 (hc s hs)) (iSup_le fun j ↦ ?_))
  exact supUpTo_le_iff.2 fun u hu ↦ enorm_le_supBefore (fun j ↦ X j - Y j) j
    (WithTop.coe_lt_coe.2 (hu.trans_lt hs))

/-- **Lipschitz coefficients with one constant are equicontinuous** for the uniform convergence on
bounded intervals in probability, for a finite measure: if `Xₙ → X`, then `Fₙ(Xₙ) - Fₙ(X) → 0`. -/
theorem tendstoUcp_sub_of_isFunctionalLipschitz [Finite ι] [IsFiniteMeasure P]
    {K : ℝ≥0 → Ω → ℝ≥0} {α : Type*} {l : Filter α}
    {Fn : α → (ι → ℝ≥0 → Ω → ℝ) → ι → κ → ℝ≥0 → Ω → ℝ}
    (hF : ∀ a, IsFunctionalLipschitz 𝓕 P K (Fn a))
    {Xn : α → ι → ℝ≥0 → Ω → ℝ} {X : ι → ℝ≥0 → Ω → ℝ}
    (hXn : ∀ a i, StronglyAdapted 𝓕 (Xn a i)) (hXnc : ∀ a i ω, IsCadlag (Xn a i · ω))
    (hX : ∀ i, StronglyAdapted 𝓕 (X i)) (hXc : ∀ i ω, IsCadlag (X i · ω))
    (h : ∀ i, TendstoUcp P (fun a ↦ Xn a i) l (X i)) (i : ι) (k : κ) :
    TendstoUcp P (fun a ↦ Fn a (Xn a) i k - Fn a X i k) l 0 := by
  have := Fintype.ofFinite ι
  refine tendstoUcp_of_eventually_le fun T ε hε ↦ ?_
  rcases eq_or_ne ε ∞ with rfl | hεt
  · exact .of_forall fun _ ↦ le_top
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  rcases l.eq_or_neBot with rfl | hl
  · exact eventually_bot
  obtain ⟨a₀, -⟩ := hl.nonempty_of_mem univ_mem
  obtain ⟨c, hc⟩ := exists_nat_forall_measure_le (P := P) (f := fun ω ↦ (K T ω : ℝ≥0∞))
    ((((hF a₀).measurable_const T).mono (𝓕.le T) le_rfl).coe_nnreal_ennreal)
    (fun _ ↦ ENNReal.coe_ne_top) hε2
  have hc1 : (c : ℝ≥0∞) + 1 ≠ ∞ := by finiteness
  have hc0 : (c : ℝ≥0∞) + 1 ≠ 0 := by simp
  have hev : ∀ᶠ a in l, ∀ j, P {ω | ε / (c + 1) ≤ supUpTo T (Xn a j - X j) ω}
      ≤ ε / 2 / (Fintype.card ι + 1) := eventually_all.2 fun j ↦
    (h j).eventually_le T (ENNReal.div_pos hε.ne' hc1) (ENNReal.div_pos hε2.ne' (by finiteness))
  filter_upwards [hev] with a ha
  rw [sub_zero]
  have hsub : {ω | ε ≤ supUpTo T (Fn a (Xn a) i k - Fn a X i k) ω} ≤ᵐ[P] ({ω | (c : ℝ≥0∞) ≤ K T ω} ∪
      ⋃ j, {ω | ε / (c + 1) ≤ supUpTo T (Xn a j - X j) ω} : Set Ω) := by
    filter_upwards [(hF a).le (Xn a) X (hXn a) (hXnc a) hX hXc] with ω h1 (h2 : ε ≤ _)
    by_contra h3
    obtain ⟨h4, h5⟩ := not_or.1 h3
    have h5' (j : ι) : supUpTo T (Xn a j - X j) ω < ε / (c + 1) :=
      not_le.1 fun h ↦ h5 (mem_iUnion.2 ⟨j, h⟩)
    have h6 : supUpTo T (Fn a (Xn a) i k - Fn a X i k) ω ≤ c * (ε / (c + 1)) :=
      supUpTo_le_iff.2 fun t ht ↦ (h1 t i k).trans (mul_le_mul' ((ENNReal.coe_le_coe.2
        ((hF a).monotone_const ω ht)).trans (le_of_lt (not_le.1 h4)))
          (iSup_le fun j ↦ (supUpTo_mono ht _ ω).trans (h5' j).le))
    refine (h2.trans h6).not_gt ?_
    calc (c : ℝ≥0∞) * (ε / (c + 1)) < (c + 1) * (ε / (c + 1)) :=
          (ENNReal.mul_lt_mul_iff_left (ENNReal.div_pos hε.ne' hc1).ne'
            (ENNReal.div_ne_top hεt hc0)).2 (ENNReal.lt_add_right (by finiteness) one_ne_zero)
      _ = ε := ENNReal.mul_div_cancel hc0 hc1
  refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add (hc _ le_rfl) ((measure_iUnion_fintype_le _ _).trans
    ((Finset.sum_le_sum fun j _ ↦ ha j).trans (?_ : _ ≤ ε / 2)))).trans_eq (ENNReal.add_halves ε)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc (Fintype.card ι : ℝ≥0∞) * (ε / 2 / (Fintype.card ι + 1))
      ≤ (Fintype.card ι + 1) * (ε / 2 / (Fintype.card ι + 1)) := by
        gcongr
        exact le_self_add
    _ = ε / 2 := ENNReal.mul_div_cancel (by simp) (by finiteness)

/-- **A Lipschitz coefficient is continuous** for the uniform convergence on bounded intervals in
probability, for a finite measure. -/
theorem IsFunctionalLipschitz.tendstoUcp [Finite ι] [IsFiniteMeasure P] {K : ℝ≥0 → Ω → ℝ≥0}
    {F : (ι → ℝ≥0 → Ω → ℝ) → ι → κ → ℝ≥0 → Ω → ℝ} (hF : IsFunctionalLipschitz 𝓕 P K F)
    {α : Type*} {l : Filter α} {Xn : α → ι → ℝ≥0 → Ω → ℝ} {X : ι → ℝ≥0 → Ω → ℝ}
    (hXn : ∀ a i, StronglyAdapted 𝓕 (Xn a i)) (hXnc : ∀ a i ω, IsCadlag (Xn a i · ω))
    (hX : ∀ i, StronglyAdapted 𝓕 (X i)) (hXc : ∀ i ω, IsCadlag (X i · ω))
    (h : ∀ i, TendstoUcp P (fun a ↦ Xn a i) l (X i)) (i : ι) (k : κ) :
    TendstoUcp P (fun a ↦ F (Xn a) i k) l (F X i k) := by
  simpa using (tendstoUcp_sub_of_isFunctionalLipschitz (fun _ ↦ hF) hXn hXnc hX hXc h i k).add
    (tendstoUcp_const (F X i k))

/-! ### Integrals of left limits against several integrators -/

section LeftLimits

variable [Fintype κ] [IsFiniteMeasure P] [𝓕.IsComplete P] {Z : κ → ℝ≥0 → Ω → ℝ}
  {A B : κ → ℝ≥0 → Ω → ℝ}

/-- The integral of the left limits of adapted càdlàg processes against integrators is an
integrator. -/
theorem isIntegrator_sumInt_leftProcess (hZ : ∀ k, IsIntegrator 𝓕 P (Z k))
    (hA : ∀ k, StronglyAdapted 𝓕 (A k)) (hAc : ∀ k ω, IsCadlag (A k · ω)) :
    IsIntegrator 𝓕 P (sumInt 𝓕 P Z fun k ↦ leftProcess (A k)) :=
  isIntegrator_sumInt hZ (fun k ↦ stronglyMeasurable_leftProcess (hA k) (hAc k))
    fun k ↦ isLocallyBounded_leftProcess (hA k) (hAc k)

/-- The integral of the left limits of a difference is the difference of the integrals. -/
theorem sumInt_leftProcess_sub_ae_eq (hZ : ∀ k, IsIntegrator 𝓕 P (Z k))
    (hA : ∀ k, StronglyAdapted 𝓕 (A k)) (hAc : ∀ k ω, IsCadlag (A k · ω))
    (hB : ∀ k, StronglyAdapted 𝓕 (B k)) (hBc : ∀ k ω, IsCadlag (B k · ω)) :
    ∀ᵐ ω ∂P, ∀ t, sumInt 𝓕 P Z (fun k ↦ leftProcess (A k - B k)) t ω
      = sumInt 𝓕 P Z (fun k ↦ leftProcess (A k)) t ω
        - sumInt 𝓕 P Z (fun k ↦ leftProcess (B k)) t ω := by
  filter_upwards [ae_all_iff.2 fun k ↦ (hZ k).isIntegralOperator_stochInt.add_smul (-1) _ _
    (stronglyMeasurable_leftProcess (hA k) (hAc k)) (isLocallyBounded_leftProcess (hA k) (hAc k))
    (stronglyMeasurable_leftProcess (hB k) (hBc k))
    (isLocallyBounded_leftProcess (hB k) (hBc k))] with ω h t
  simp only [sumInt, Finset.sum_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 := h k t
  rw [neg_one_smul, ← sub_eq_add_neg, neg_one_mul, ← sub_eq_add_neg] at h1
  rw [leftProcess_sub (hAc k) (hBc k), h1]

/-- If adapted càdlàg integrands converge uniformly on bounded intervals in probability, then so do
the integrals of their left limits. -/
theorem tendstoUcp_sumInt_leftProcess (hZ : ∀ k, IsIntegrator 𝓕 P (Z k))
    {An : ℕ → κ → ℝ≥0 → Ω → ℝ} (hAn : ∀ n k, StronglyAdapted 𝓕 (An n k))
    (hAnc : ∀ n k ω, IsCadlag (An n k · ω)) (hA : ∀ k, StronglyAdapted 𝓕 (A k))
    (hAc : ∀ k ω, IsCadlag (A k · ω)) (h : ∀ k, TendstoUcp P (fun n ↦ An n k) atTop (A k)) :
    TendstoUcp P (fun n ↦ sumInt 𝓕 P Z fun k ↦ leftProcess (An n k)) atTop
      (sumInt 𝓕 P Z fun k ↦ leftProcess (A k)) := by
  classical
  have hs (s : Finset κ) : TendstoUcp P
      (fun n ↦ ∑ k ∈ s, stochInt 𝓕 P (Z k) (leftProcess (An n k))) atTop
      (∑ k ∈ s, stochInt 𝓕 P (Z k) (leftProcess (A k))) := by
    induction s using Finset.induction_on with
    | empty => exact tendstoUcp_const 0
    | insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      exact ((hZ k).isIntegralOperator_stochInt.tendstoUcp_leftProcess (fun n ↦ hAn n k)
        (fun n ↦ hAnc n k) (hA k) (hAc k) (h k)).add ih
  exact hs Finset.univ

end LeftLimits

/-! ### Existence and uniqueness -/

/-- `X` **solves the equation** `X i = J i + ∑ k, ∫ F(X) i k₋ dZ k`: the drivers `Z k` are
integrators with an integral, the processes `X i` are adapted and càdlàg, and almost surely the
equation holds at all times. The integrand is the process of the left limits of the coefficient.

The integral is `stochInt`. It is part of the definition that each driver has an integral operator:
for a finite measure and a complete filtration every integrator has one
(`IsIntegrator.exists_isIntegralOperator`), but in general it need not, and `stochInt` is then the
process `0`. If the left limits of `F X i k` are not predictable and locally bounded (they are if
`F X i k` is adapted and càdlàg), that term is the process `0` too; the theorems ask for such
coefficients. -/
structure IsSemimartingaleEquationSolution [Fintype κ] (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (Z : κ → ℝ≥0 → Ω → ℝ) (J : ι → ℝ≥0 → Ω → ℝ)
    (F : (ι → ℝ≥0 → Ω → ℝ) → ι → κ → ℝ≥0 → Ω → ℝ) (X : ι → ℝ≥0 → Ω → ℝ) : Prop where
  integrator : ∀ k, IsIntegrator 𝓕 P (Z k)
  exists_integral : ∀ k, ∃ I, IsIntegralOperator 𝓕 P (Z k) I
  adapted : ∀ i, StronglyAdapted 𝓕 (X i)
  cadlag : ∀ i ω, IsCadlag (X i · ω)
  eq : ∀ i, ∀ᵐ ω ∂P, ∀ t,
    X i t ω = J i t ω + sumInt 𝓕 P Z (fun k ↦ leftProcess (F X i k)) t ω

section Solution

variable [Fintype κ] [IsFiniteMeasure P] [𝓕.IsComplete P] {Z : κ → ℝ≥0 → Ω → ℝ}
  {J : ι → ℝ≥0 → Ω → ℝ} {F : (ι → ℝ≥0 → Ω → ℝ) → ι → κ → ℝ≥0 → Ω → ℝ} {K : ℝ≥0 → Ω → ℝ≥0}
  {X Y : ι → ℝ≥0 → Ω → ℝ}

/-- **Uniqueness.** Let the measure be finite and the filtration complete. For finitely many
integrators `Z k`, jumps allowed, a finite family `J` and a Lipschitz coefficient `F` any two
solutions of `X i = J i + ∑ k, ∫ F(X) i k₋ dZ k` are indistinguishable. -/
theorem IsSemimartingaleEquationSolution.ae_eq [Finite ι]
    (hX : IsSemimartingaleEquationSolution 𝓕 P Z J F X)
    (hY : IsSemimartingaleEquationSolution 𝓕 P Z J F Y) (hF : IsFunctionalLipschitz 𝓕 P K F) :
    ∀ᵐ ω ∂P, ∀ i t, X i t ω = Y i t ω := by
  have hZ := hX.integrator
  obtain ⟨ρ, hρ, hρK⟩ := exists_isPreLocalizingSequence_forall_le P hF.measurable_const
    hF.monotone_const
  have hA (i k) := hF.adapted X hX.adapted hX.cadlag i k
  have hAc (i k) := hF.cadlag X hX.adapted hX.cadlag i k
  have hB (i k) := hF.adapted Y hY.adapted hY.cadlag i k
  have hBc (i k) := hF.cadlag Y hY.adapted hY.cadlag i k
  have key (T : ℝ≥0) (ε : ℝ≥0∞) (hε : 0 < ε) (i : ι) :
      P {ω | ε ≤ supUpTo T (X i - Y i) ω} ≤ ε := by
    obtain ⟨δ, hδ, h⟩ := exists_forall_measure_supUpTo_le_of_eq_add (ι := ι) hZ hρ (fun n ↦ n) T hε
    refine h (fun i ↦ X i - Y i) (fun _ ↦ 0) (fun i k ↦ leftProcess (F X i k - F Y i k))
      (fun i ↦ (hX.adapted i).sub (hY.adapted i)) (fun i ω ↦ (hX.cadlag i ω).sub (hY.cadlag i ω))
      (fun _ _ ↦ stronglyMeasurable_zero) (fun _ _ ↦ .const)
      (fun i k ↦ stronglyMeasurable_leftProcess ((hA i k).sub (hB i k))
        fun ω ↦ (hAc i k ω).sub (hBc i k ω))
      (fun i k ↦ isLocallyBounded_leftProcess ((hA i k).sub (hB i k))
        fun ω ↦ (hAc i k ω).sub (hBc i k ω)) (fun i k ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) i
    · filter_upwards [hF.enorm_leftProcess_sub_le hX.adapted hX.cadlag hY.adapted hY.cadlag i k]
        with ω h n t ht hn
      exact h n t ht fun s hs ↦ hρK n ω s ((WithTop.coe_lt_coe.2 hs).trans_le hn)
    · filter_upwards [hX.eq i, hY.eq i, sumInt_leftProcess_sub_ae_eq hZ (hA i) (hAc i) (hB i)
        (hBc i)] with ω h1 h2 h3 t
      rw [h3 t, Pi.sub_apply, Pi.sub_apply, h1 t, h2 t]
      simp
    · have e : {ω : Ω | δ ≤ supUpTo T (0 : ℝ≥0 → Ω → ℝ) ω} = ∅ := by
        refine eq_empty_of_forall_notMem fun ω (hω : δ ≤ _) ↦ (hδ.trans_le hω).ne' ?_
        exact nonpos_iff_eq_zero.1 (supUpTo_le_iff.2 fun t _ ↦ by simp)
      rw [e, measure_empty]
      exact zero_le
  refine ae_all_iff.2 fun i ↦ ?_
  have h : TendstoUcp P (fun _ : ℕ ↦ X i) atTop (Y i) :=
    tendstoUcp_of_eventually_le fun T ε hε ↦ .of_forall fun _ ↦ key T ε hε i
  exact (tendstoUcp_const (l := atTop) (X i)).ae_eq h

/-- **Existence.** Let the measure be finite and the filtration complete. For finitely many
integrators `Z k`, jumps allowed, a finite family of adapted càdlàg processes `J i` and a Lipschitz
coefficient `F` the equation `X i = J i + ∑ k, ∫ F(X) i k₋ dZ k` has a solution for all times. -/
theorem exists_isSemimartingaleEquationSolution [Finite ι] (hZ : ∀ k, IsIntegrator 𝓕 P (Z k))
    (hJ : ∀ i, StronglyAdapted 𝓕 (J i)) (hJc : ∀ i ω, IsCadlag (J i · ω))
    (hF : IsFunctionalLipschitz 𝓕 P K F) :
    ∃ X, IsSemimartingaleEquationSolution 𝓕 P Z J F X := by
  obtain ⟨ρ, hρ, hρK⟩ := exists_isPreLocalizingSequence_forall_le P hF.measurable_const
    hF.monotone_const
  -- the iteration
  let Φ (X : ι → ℝ≥0 → Ω → ℝ) (i : ι) : ℝ≥0 → Ω → ℝ :=
    J i + sumInt 𝓕 P Z fun k ↦ leftProcess (F X i k)
  let X (n : ℕ) : ι → ℝ≥0 → Ω → ℝ := Φ^[n] J
  have hXs (n : ℕ) : X (n + 1) = Φ (X n) := Function.iterate_succ_apply' Φ n J
  have hX (n : ℕ) : (∀ i, StronglyAdapted 𝓕 (X n i)) ∧ ∀ i ω, IsCadlag (X n i · ω) := by
    induction n with
    | zero => exact ⟨hJ, hJc⟩
    | succ n ih =>
      have h (i : ι) := isIntegrator_sumInt_leftProcess hZ (hF.adapted _ ih.1 ih.2 i)
        (hF.cadlag _ ih.1 ih.2 i)
      rw [hXs]
      exact ⟨fun i ↦ (hJ i).add (h i).adapted, fun i ω ↦ (hJc i ω).add ((h i).cadlag ω)⟩
  have hA (n i k) := hF.adapted (X n) (hX n).1 (hX n).2 i k
  have hAc (n i k) := hF.cadlag (X n) (hX n).1 (hX n).2 i k
  -- the iterates form a Cauchy sequence
  have hcau (T : ℝ≥0) (ε : ℝ≥0∞) (hε : 0 < ε) : ∃ M : ℕ, ∀ p q, M ≤ q →
      ∀ i, P {ω | ε ≤ supUpTo T (∑ n ∈ Finset.Ico q p, (X (n + 1) i - X n i)) ω} ≤ ε := by
    refine exists_forall_measure_supUpTo_sum_Ico_le hZ hρ (c := fun n ↦ n)
      (U := fun n i ↦ X (n + 1) i - X n i)
      (G := fun n i k ↦ leftProcess (F (X (n + 1)) i k - F (X n) i k))
      (fun n i ↦ ((hX _).1 i).sub ((hX n).1 i)) (fun n i ω ↦ ((hX _).2 i ω).sub ((hX n).2 i ω))
      (fun n i k ↦ stronglyMeasurable_leftProcess ((hA _ i k).sub (hA n i k))
        fun ω ↦ (hAc _ i k ω).sub (hAc n i k ω))
      (fun n i k ↦ isLocallyBounded_leftProcess ((hA _ i k).sub (hA n i k))
        fun ω ↦ (hAc _ i k ω).sub (hAc n i k ω)) (fun n i k ↦ ?_) (fun n i ↦ ?_) T hε
    · filter_upwards [hF.enorm_leftProcess_sub_le (hX (n + 1)).1 (hX (n + 1)).2 (hX n).1 (hX n).2
        i k] with ω h m t ht hm
      exact h m t ht fun s hs ↦ hρK m ω s ((WithTop.coe_lt_coe.2 hs).trans_le hm)
    · filter_upwards [sumInt_leftProcess_sub_ae_eq hZ (hA (n + 1) i) (hAc (n + 1) i) (hA n i)
        (hAc n i)] with ω h t
      rw [h t, hXs (n + 1), hXs n]
      simp only [Φ, Pi.sub_apply, Pi.add_apply]
      ring
  choose W hWa hWc hW using fun i ↦ exists_tendstoUcp_of_cauchy (Yn := fun n ↦ X n i)
    (fun n ↦ (hX n).1 i) (fun n ↦ (hX n).2 i) fun T ε hε ↦ by
      obtain ⟨M, hM⟩ := hcau T ε hε
      have h {p q : ℕ} (hq : M ≤ q) (hqp : q ≤ p) :
          P {ω | ε ≤ supUpTo T (X p i - X q i) ω} ≤ ε := by
        have := hM p q hq i
        rwa [Finset.sum_Ico_sub (fun n ↦ X n i) hqp] at this
      refine ⟨M, fun p hp q hq ↦ ?_⟩
      rcases le_total q p with hqp | hqp
      · exact h hq hqp
      · simp only [supUpTo_sub_comm T (X p i)]
        exact h hp hqp
  refine ⟨W, hZ, fun k ↦ (hZ k).exists_isIntegralOperator, hWa, hWc, fun i ↦ ?_⟩
  -- pass to the limit in the iteration
  have h1 := tendstoUcp_sumInt_leftProcess hZ (fun n ↦ hA n i) (fun n ↦ hAc n i)
    (hF.adapted W hWa hWc i) (hF.cadlag W hWa hWc i)
    fun k ↦ hF.tendstoUcp (fun n ↦ (hX n).1) (fun n ↦ (hX n).2) hWa hWc hW i k
  have h2 : TendstoUcp P (fun n ↦ X (n + 1) i) atTop
      (J i + sumInt 𝓕 P Z fun k ↦ leftProcess (F W i k)) := by
    simp only [hXs]
    exact (tendstoUcp_const (J i)).add h1
  exact ((hW i).comp (tendsto_add_atTop_nat 1)).ae_eq h2

/-- **The solution is an integrator if and only if `J` is**: a component `X i` of a solution is an
integrator if and only if the adapted càdlàg process `J i` is one. Under the usual conditions the
integrators are the semimartingales (`isIntegrator_iff_isSemimartingale`). -/
theorem IsSemimartingaleEquationSolution.isIntegrator_iff
    (hX : IsSemimartingaleEquationSolution 𝓕 P Z J F X) (hF : IsFunctionalLipschitz 𝓕 P K F) {i : ι}
    (hJ : StronglyAdapted 𝓕 (J i)) (hJc : ∀ ω, IsCadlag (J i · ω)) :
    IsIntegrator 𝓕 P (X i) ↔ IsIntegrator 𝓕 P (J i) := by
  have hI := isIntegrator_sumInt_leftProcess hX.integrator (hF.adapted X hX.adapted hX.cadlag i)
    (hF.cadlag X hX.adapted hX.cadlag i)
  refine ⟨fun h ↦ (h.add (hI.const_smul (-1))).congr hJ hJc ?_, fun h ↦
    (h.add hI).congr (hX.adapted i) (hX.cadlag i) ((hX.eq i).mono fun _ h t ↦ (h t).symm)⟩
  filter_upwards [hX.eq i] with ω hω t
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hω t]
  ring

end Solution

/-! ### Coefficients which depend on the present value -/

/-- **Coefficients `f(t, ω, X_t)`.** Let `f · · x` be adapted and càdlàg for each vector `x`, for
finitely many unknowns. Let `x ↦ f t ω x` be Lipschitz for the maximum norm, with a constant `K t ω`
which is known at the time `t`, finite, and does not decrease in `t`. Then `X ↦ f(·, X)` is a
Lipschitz coefficient. The integrand of the equation is then the left limit of `f(t, X_t)`. -/
theorem isFunctionalLipschitz_of_lipschitz [Fintype ι] {K : ℝ≥0 → Ω → ℝ≥0}
    (hK : ∀ t, Measurable[𝓕 t] (K t)) (hKm : ∀ ω, Monotone (K · ω))
    {f : ℝ≥0 → Ω → (ι → ℝ) → ι → κ → ℝ} (hf : ∀ x i k, StronglyAdapted 𝓕 fun t ω ↦ f t ω x i k)
    (hfc : ∀ x i k ω, IsCadlag fun t ↦ f t ω x i k)
    (hL : ∀ t ω x y i k, |f t ω x i k - f t ω y i k| ≤ K t ω * ‖x - y‖) :
    IsFunctionalLipschitz 𝓕 P K fun X i k t ω ↦ f t ω (fun j ↦ X j t ω) i k where
  measurable_const := hK
  monotone_const := hKm
  adapted X hX _ i k t := by
    have h1 : @StronglyMeasurable _ _ _ (@Prod.instMeasurableSpace _ _ _ (𝓕 t))
        (Function.uncurry fun x ω ↦ f t ω x i k) := by
      let : MeasurableSpace Ω := 𝓕 t
      refine stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (fun ω ↦ ?_)
        fun x ↦ hf x i k t
      exact (LipschitzWith.of_dist_le_mul (K := K t ω) fun x y ↦ by
        rw [Real.dist_eq, dist_eq_norm]
        exact hL t ω x y i k).continuous
    let : MeasurableSpace Ω := 𝓕 t
    exact h1.comp_measurable
      ((measurable_pi_iff.2 fun j ↦ (hX j t).measurable).prodMk measurable_id)
  cadlag X _ hXc i k ω := by
    refine isCadlag_comp_of_lipschitz (g := fun t x ↦ f t ω x i k) (x := fun t j ↦ X j t ω)
      (hKm ω) (fun x ↦ hfc x i k ω) (fun t x y ↦ hL t ω x y i k) ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · exact continuousWithinAt_pi.2 fun j ↦ (hXc j ω).isRightContinuous t
    · choose y hy using fun j ↦ (hXc j ω).tendsto_nhdsLT t
      exact ⟨y, tendsto_pi_nhds.2 hy⟩
  le X Y _ _ _ _ := .of_forall fun ω t i k ↦ by
    set S := ⨆ j, supUpTo t (X j - Y j) ω with hS
    rcases eq_or_ne S ∞ with h | h
    · rcases eq_or_ne (K t ω) 0 with h0 | h0
      · have := hL t ω (fun j ↦ X j t ω) (fun j ↦ Y j t ω) i k
        rw [h0, NNReal.coe_zero, zero_mul, abs_nonpos_iff] at this
        rw [this, eNorm_zero]
        exact zero_le
      · rw [h, ENNReal.mul_top (ENNReal.coe_ne_zero.2 h0)]
        exact le_top
    have h1 : ‖(fun j ↦ X j t ω) - fun j ↦ Y j t ω‖ ≤ S.toReal :=
      (pi_norm_le_iff_of_nonneg ENNReal.toReal_nonneg).2 fun j ↦ by
        rw [← toReal_eNorm]
        exact ENNReal.toReal_mono h ((enorm_le_supUpTo (X j - Y j) le_rfl ω).trans
          (le_iSup (fun j ↦ supUpTo t (X j - Y j) ω) j))
    rw [← ENNReal.ofReal_toReal h, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (K t ω).coe_nonneg, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal ((hL t ω _ _ i k).trans (by gcongr))

/-- **Coefficients `g(X_t)`.** For finitely many unknowns, let the functions `g i k` be Lipschitz
with the constant `L` for the maximum norm. Then `X ↦ g(X)` is a Lipschitz coefficient. -/
theorem isFunctionalLipschitz_of_lipschitzWith [Fintype ι] {L : ℝ≥0} {g : ι → κ → (ι → ℝ) → ℝ}
    (hg : ∀ i k, LipschitzWith L (g i k)) :
    IsFunctionalLipschitz 𝓕 P (fun _ _ ↦ L) fun X i k t ω ↦ g i k fun j ↦ X j t ω :=
  isFunctionalLipschitz_of_lipschitz (f := fun _ _ x i k ↦ g i k x) (fun _ ↦ measurable_const)
    (fun _ ↦ monotone_const) (fun _ _ _ _ ↦ stronglyMeasurable_const) (fun _ _ _ _ ↦ .const)
    fun _ _ x y i k ↦ by simpa [Real.dist_eq, dist_eq_norm] using (hg i k).dist_le_mul x y

/-! ### One unknown and one driver -/

/-- The equation for one unknown and one driver is `X = J + ∫ G(X)₋ dZ`, for an integrator `Z` that
has an integral. For a finite measure and a complete filtration every integrator has one
(`IsIntegrator.exists_isIntegralOperator`). -/
theorem isSemimartingaleEquationSolution_unit_iff {Z J X : ℝ≥0 → Ω → ℝ} (hZ : IsIntegrator 𝓕 P Z)
    (hI : ∃ I, IsIntegralOperator 𝓕 P Z I) {G : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ} :
    IsSemimartingaleEquationSolution 𝓕 P (fun _ : Unit ↦ Z) (fun _ : Unit ↦ J)
        (fun X _ _ ↦ G (X ())) (fun _ ↦ X) ↔
      StronglyAdapted 𝓕 X ∧ (∀ ω, IsCadlag (X · ω)) ∧
        ∀ᵐ ω ∂P, ∀ t, X t ω = J t ω + stochInt 𝓕 P Z (leftProcess (G X)) t ω := by
  refine ⟨fun h ↦ ⟨h.adapted (), h.cadlag (), ?_⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨fun _ ↦ hZ,
    fun _ ↦ hI, fun _ ↦ h1, fun _ ↦ h2, fun _ ↦ ?_⟩⟩
  · simpa [sumInt] using h.eq ()
  · simpa [sumInt] using h3

/-! ### The driver `dt` -/

/-- **With the driver `t` the integral is the Lebesgue integral**: `∫₀ᵗ X₋ ds = ∫₀ᵗ X ds` for an
adapted càdlàg `X`, a finite measure and a complete filtration. So the equation contains drift terms
`∫ F(X) ds`; the left limits do not matter in them, because they differ from the values at countably
many times at most. -/
theorem stochInt_time_leftProcess_ae_eq [IsFiniteMeasure P] [𝓕.IsComplete P] {X : ℝ≥0 → Ω → ℝ}
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω)) :
    ∀ᵐ ω ∂P, ∀ t, stochInt 𝓕 P (fun (t : ℝ≥0) _ ↦ (t : ℝ)) (leftProcess X) t ω
      = ∫ s in Ioc 0 t, X s ω ∂timeMeasure := by
  have hH := stronglyMeasurable_leftProcess hX hXc
  have hb : IsLocallyBounded 𝓕 P _ := isLocallyBounded_leftProcess hX hXc
  filter_upwards [isIntegrator_time.isIntegralOperator_stochInt.time_ae_eq
    (.of_forall fun _ _ ↦ rfl) hH hb] with ω h1 t
  exact (h1 t).trans (integral_congr_ae (ae_restrict_of_ae (ae_leftProcess_eq (hXc ω))))

/-! ### Linear equations -/

/-- **Linear coefficients.** Let the matrix `A` and the vector `b` have adapted càdlàg entries, for
finitely many unknowns and drivers. Then `X ↦ A X + b` is a Lipschitz coefficient. Its constant is
random: it is the sum of the running maxima of the entries of `A`. No bound of `A` is asked for. -/
theorem exists_isFunctionalLipschitz_linear [Fintype ι] [Finite κ] (P : Measure Ω)
    {A : ι → κ → ι → ℝ≥0 → Ω → ℝ} {b : ι → κ → ℝ≥0 → Ω → ℝ}
    (hA : ∀ i k j, StronglyAdapted 𝓕 (A i k j)) (hAc : ∀ i k j ω, IsCadlag (A i k j · ω))
    (hb : ∀ i k, StronglyAdapted 𝓕 (b i k)) (hbc : ∀ i k ω, IsCadlag (b i k · ω)) :
    ∃ K, IsFunctionalLipschitz 𝓕 P K
      fun X i k t ω ↦ ∑ j, A i k j t ω * X j t ω + b i k t ω := by
  have := Fintype.ofFinite κ
  refine ⟨fun t ω ↦ ∑ i, ∑ k, ∑ j, (supUpTo t (A i k j) ω).toNNReal,
    isFunctionalLipschitz_of_lipschitz (f := fun t ω x i k ↦ ∑ j, A i k j t ω * x j + b i k t ω)
      (fun t ↦ ?_) (fun ω s t hst ↦ ?_) (fun x i k t ↦ ?_) (fun x i k ω ↦ ?_)
      fun t ω x y i k ↦ ?_⟩
  · exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun k _ ↦
      Finset.measurable_sum _ fun j _ ↦ (measurable_supUpTo (hA i k j)
        (fun ω ↦ (hAc i k j ω).isRightContinuous) t).ennreal_toNNReal
  · refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    exact ENNReal.toNNReal_mono (supUpTo_lt_top (hAc i k j ω) t).ne (supUpTo_mono hst _ ω)
  · exact (Finset.stronglyMeasurable_fun_sum _ fun j _ ↦ (hA i k j t).mul_const (x j)).add
      (hb i k t)
  · classical
    have hs (s : Finset ι) : IsCadlag fun t ↦ ∑ j ∈ s, A i k j t ω * x j := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih =>
        simp only [Finset.sum_insert hj]
        exact ((hAc i k j ω).mul .const).add ih
    exact (hs Finset.univ).add (hbc i k ω)
  · have h1 (j : ι) : |A i k j t ω| ≤ ((supUpTo t (A i k j) ω).toNNReal : ℝ) := by
      rw [← Real.norm_eq_abs, ← toReal_eNorm]
      exact ENNReal.toReal_mono (supUpTo_lt_top (hAc i k j ω) t).ne
        (enorm_le_supUpTo _ le_rfl ω)
    have h2 : ∑ j, (supUpTo t (A i k j) ω).toNNReal
        ≤ ∑ i, ∑ k, ∑ j, (supUpTo t (A i k j) ω).toNNReal :=
      (Finset.single_le_sum (f := fun k ↦ ∑ j, (supUpTo t (A i k j) ω).toNNReal)
        (fun _ _ ↦ zero_le) (Finset.mem_univ k)).trans (Finset.single_le_sum
          (f := fun i ↦ ∑ k, ∑ j, (supUpTo t (A i k j) ω).toNNReal) (fun _ _ ↦ zero_le)
          (Finset.mem_univ i))
    calc |∑ j, A i k j t ω * x j + b i k t ω - (∑ j, A i k j t ω * y j + b i k t ω)|
        = |∑ j, A i k j t ω * (x - y) j| := by
          congr 1
          simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
          ring
      _ ≤ ∑ j, |A i k j t ω| * ‖x - y‖ := (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (x - y) j) (abs_nonneg _))
      _ ≤ ∑ j, ((supUpTo t (A i k j) ω).toNNReal : ℝ) * ‖x - y‖ := by
          gcongr with j
          exact h1 j
      _ = ((∑ j, (supUpTo t (A i k j) ω).toNNReal : ℝ≥0) : ℝ) * ‖x - y‖ := by
          rw [← Finset.sum_mul, NNReal.coe_sum]
      _ ≤ _ := by
          gcongr

/-- **The stochastic exponential is the case of the coefficient `X`**, with one unknown and one
driver. For an integrator `X`, a finite measure and a complete filtration, an adapted càdlàg `Y`
solves `Y = Y₀ + ∫ Y₋ dX` if and only if `Y = Y₀ ℰ(X)` up to indistinguishability. -/
theorem isSemimartingaleEquationSolution_iff_eq_mul_stochasticExp [IsFiniteMeasure P]
    [𝓕.IsComplete P] {X Y : ℝ≥0 → Ω → ℝ} (hX : IsIntegrator 𝓕 P X) (hY : StronglyAdapted 𝓕 Y)
    (hYc : ∀ ω, IsCadlag (Y · ω)) :
    IsSemimartingaleEquationSolution 𝓕 P (fun _ : Unit ↦ X) (fun _ : Unit ↦ fun _ ↦ Y 0)
        (fun V _ _ ↦ V ()) (fun _ ↦ Y) ↔
      ∀ᵐ ω ∂P, ∀ t, Y t ω = Y 0 ω * stochasticExp (stochInt 𝓕 P X) X t ω := by
  rw [← eq_add_integral_iff_eq_mul_stochasticExp hX.isIntegralOperator_stochInt hX.adapted
    hX.cadlag hY hYc]
  exact (isSemimartingaleEquationSolution_unit_iff hX hX.exists_isIntegralOperator (G := id)).trans
    ⟨fun h ↦ h.2.2, fun h ↦ ⟨hY, hYc, h⟩⟩

end MathFinLib
