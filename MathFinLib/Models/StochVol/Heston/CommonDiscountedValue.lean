/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.StochVol.Heston.CommonAffineTransform
public import MathFinLib.Probability.Brownian.SDE.DiscountedSolution

/-!
# The discounted value of a solution of the Heston equation

For a Heston state `(X, V)` and a function `u(t,x,v)`, `C^{1,2}` on the times before `τ`, solving

`∂ₜu + (r − q − v/2) ∂ₓu + κ(θ − v) ∂ᵥu + ½ v ∂ₓₓu + ρ ξ v ∂ₓᵥu + ½ ξ² v ∂ᵥᵥu − r u = 0`

for `v ≥ 0`, and `S < τ`, the discounted value `e^{−rt} u(t,X_t,V_t) − u(0,x₀,v₀)`, frozen at `S`,
has a version that is a continuous local martingale, on a filtration that contains the `μ`-null
sets at time zero.  On any filtration, if `u` solves the equation before the horizon `T`, is
bounded there and is continuous up to `T`, then `E[e^{−rT} u(T,X_T,V_T)] = u(0,x₀,v₀)`.  No
derivative is asked at `T`, so the payoff `u(T,·)` may have a kink.

## Main results

* `IsHestonState.exists_isLocalMartingale_discounted`
* `IsHestonState.integral_discounted_eq`

## References

* [S. Heston, *A closed-form solution for options with stochastic volatility*][Heston1993]

## Tags

Heston model, stochastic volatility, pricing equation, local martingale, Feynman–Kac formula,
MSC 91G20, MSC 60G44, JEL G13
-/

@[expose] public section

noncomputable section
namespace MathFinLib.Heston
open MathFinLib.FilteredIto
namespace CommonAffineTransform

open MeasureTheory ProbabilityTheory Filter Topology
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.CommonIto
  MathFinLib.FilteredIto.CommonPredictable MathFinLib.FilteredIto.LocalIto
  MathFinLib.Heston.CommonHestonIto
open MathFinLib.ItoLocalMartingale (nullsAlg nullAugmentation)
open scoped NNReal ENNReal Topology

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B Z : ℝ≥0 → Ω → ℝ}

/-- The log-price and variance of a Heston state are the `localState` of continuous adapted
coefficients, whose generator is the Heston operator. -/
private theorem exists_heston_coefficients {hP : IsBrownianFamily ![B, Z] ℱ μ}
    (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hBc : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω) (hZc : ∀ ω, Continuous fun t : ℝ≥0 ↦ Z t ω)
    {T : ℝ≥0} {p : Parameters} (hρ : |p.rho| ≤ 1) {x₀ v₀ : ℝ} {X V : ℝ≥0 → Ω → ℝ}
    {φ : Fin 3 → Fin 2 → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)}
    (hY : ItoProcFrom hP T (hestonY X V) (fun i _ ↦ hestonY0 x₀ v₀ i) (hestonDrift p V)
      (hestonDiff p V) φ)
    (hVa : StronglyAdapted ℱ V) (hVc : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ V t ω) (Set.Icc 0 T))
    (hVn : ∀ᵐ ω ∂μ, ∀ t ≤ T, 0 ≤ V t ω) :
    ∃ (a : Fin 2 → ℝ≥0 → Ω → ℝ) (b : Fin 2 → Fin 2 → ℝ≥0 → Ω → ℝ)
      (_ : ∀ i, StronglyAdapted ℱ (a i)) (_ : ∀ i ω, Continuous fun t ↦ a i t ω)
      (hb : ∀ i j, StronglyAdapted ℱ (b i j)) (hbC : ∀ i j ω, Continuous fun t ↦ b i j t ω),
      (∀ᵐ ω ∂μ, ∀ t ≤ T, (fun i ↦ localState hP (fun i _ ↦ ![x₀, v₀] i) a
        (fun i j ↦ PathwiseSquareIntegrable.ofContinuous (T := T) (hb i j) (hbC i j)) i t ω)
          = ![X t ω, V t ω]) ∧
      ∀ᵐ ω ∂μ, ∀ s ≤ T, ∀ (g : ℝ) (g₁ : Fin 2 → ℝ) (g₂ : Fin 2 → Fin 2 → ℝ),
        g + ∑ i, g₁ i * a i s ω + 1 / 2 * ∑ i, ∑ k, g₂ i k * ∑ m, b i m s ω * b k m s ω
          = g + (p.r - p.q - V s ω / 2) * g₁ 0 + p.kappa * (p.theta - V s ω) * g₁ 1
            + 1 / 2 * (V s ω * g₂ 0 0 + p.rho * p.xi * V s ω * (g₂ 0 1 + g₂ 1 0)
              + p.xi ^ 2 * V s ω * g₂ 1 1) := by
  -- a version of the variance with every path continuous
  obtain ⟨W, hWa, hWc, hW⟩ := exists_continuous_version (T := T) (μ := μ) h0 hVa hVc
  let a : Fin 2 → ℝ≥0 → Ω → ℝ :=
    ![fun s ω ↦ (p.r - p.q) - (1 / 2 : ℝ) * W s ω, fun s ω ↦ p.kappa * (p.theta - W s ω)]
  let b : Fin 2 → Fin 2 → ℝ≥0 → Ω → ℝ := fun i ↦ hestonDiff p W i.succ
  have ha : ∀ i, StronglyAdapted ℱ (a i) := Fin.forall_fin_two.mpr
    ⟨fun t ↦ stronglyMeasurable_const.sub (stronglyMeasurable_const.mul (hWa t)),
      fun t ↦ stronglyMeasurable_const.mul (stronglyMeasurable_const.sub (hWa t))⟩
  have haC : ∀ i ω, Continuous fun t ↦ a i t ω := Fin.forall_fin_two.mpr
    ⟨fun ω ↦ continuous_const.sub (continuous_const.mul (hWc ω)),
      fun ω ↦ continuous_const.mul (continuous_const.sub (hWc ω))⟩
  have hsa (c : ℝ) : StronglyAdapted ℱ (fun s ω ↦ c * Real.sqrt (W s ω)) := fun t ↦
    stronglyMeasurable_const.mul (Real.continuous_sqrt.comp_stronglyMeasurable (hWa t))
  have hsc (c : ℝ) (ω : Ω) : Continuous fun s ↦ c * Real.sqrt (W s ω) :=
    continuous_const.mul (hWc ω).sqrt
  have hb : ∀ i j, StronglyAdapted ℱ (b i j) := Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨hsa _, hsa _⟩,
      Fin.forall_fin_two.mpr ⟨hsa _, fun _ ↦ stronglyMeasurable_const⟩⟩
  have hbC : ∀ i j ω, Continuous fun t ↦ b i j t ω := Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨hsc _, hsc _⟩,
      Fin.forall_fin_two.mpr ⟨hsc _, fun _ ↦ continuous_const⟩⟩
  have hBc' : ∀ j ω, Continuous fun t : ℝ≥0 ↦ ![B, Z] j t ω :=
    Fin.forall_fin_two.mpr ⟨hBc, hZc⟩
  have hbW : ∀ i j, StronglyAdapted ℱ (hestonDiff p W i j) := Fin.forall_fin_succ.mpr
    ⟨Fin.forall_fin_two.mpr ⟨fun _ ↦ stronglyMeasurable_const, fun _ ↦ stronglyMeasurable_const⟩,
      hb⟩
  have hbWC : ∀ i j ω, Continuous fun t ↦ hestonDiff p W i j t ω := Fin.forall_fin_succ.mpr
    ⟨Fin.forall_fin_two.mpr ⟨fun _ ↦ continuous_const, fun _ ↦ continuous_const⟩, hbC⟩
  refine ⟨a, b, ha, haC, hb, hbC, ?_, ?_⟩
  · have hsub : ∀ᵐ ω ∂μ, ∀ i : Fin 3, ∀ t ≤ T, hestonY X V i t ω
        = localState hP (fun i _ ↦ hestonY0 x₀ v₀ i) ![fun _ _ ↦ 1, a 0, a 1]
          (b := hestonDiff p W)
          (fun i j ↦ PathwiseSquareIntegrable.ofContinuous (T := T) (hbW i j) (hbWC i j))
          i t ω := by
      refine ae_eq_localState_of_itoProcFrom hBc' hY hbW hbWC ?_ ?_
      · filter_upwards [hW] with ω h i s hs
        fin_cases i <;> simp [hestonDrift, a, h s hs]
      · filter_upwards [hW] with ω h i j s hs
        fin_cases i <;> fin_cases j <;> simp [hestonDiff, h s hs]
    filter_upwards [hsub] with ω h t ht
    funext i
    fin_cases i
    · exact (h 1 t ht).symm
    · exact (h 2 t ht).symm
  · filter_upwards [hW, hVn] with ω hw hn s hs g g₁ g₂
    have hsq : Real.sqrt (V s ω) ^ 2 = V s ω := Real.sq_sqrt (hn s hs)
    have hos := sq_add_orthogonalWeight_sq hρ
    simp only [Fin.sum_univ_two, a, b, hestonDiff, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hw s hs]
    linear_combination (1 / 2 * g₂ 0 0 * Real.sqrt (V s ω) ^ 2) * hos
      + (1 / 2 * g₂ 0 0 + 1 / 2 * p.rho * p.xi * (g₂ 0 1 + g₂ 1 0)
        + 1 / 2 * p.xi ^ 2 * g₂ 1 1) * hsq

/-- **The discounted solution of the Heston equation is a local martingale.** Coordinates `0` and
`1` of the state argument of `u` are the log-price and the variance. The derivatives of `u` and
the equation are asked before a time `τ > S` only; the conclusion is frozen at `S`. -/
theorem IsHestonState.exists_isLocalMartingale_discounted {hP : IsBrownianFamily ![B, Z] ℱ μ}
    {T : ℝ≥0} {p : Parameters} {hρ : |p.rho| ≤ 1} {x₀ v₀ : ℝ} {X V : ℝ≥0 → Ω → ℝ}
    (hS : IsHestonState hP T p hρ x₀ v₀ X V) (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hBc : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω) (hZc : ∀ ω, Continuous fun t : ℝ≥0 ↦ Z t ω)
    {u u_t : ℝ × (Fin 2 → ℝ) → ℝ} {u_x : Fin 2 → ℝ × (Fin 2 → ℝ) → ℝ}
    {u_xx : Fin 2 → Fin 2 → ℝ × (Fin 2 → ℝ) → ℝ} {τ : ℝ} {S : ℝ≥0} (hSτ : (S : ℝ) < τ)
    (hST : S ≤ T)
    (hu_t : ∀ z : ℝ × (Fin 2 → ℝ), z.1 < τ → HasLineDerivAt ℝ u (u_t z) z (1, 0))
    (hu_x : ∀ i, ∀ z : ℝ × (Fin 2 → ℝ), z.1 < τ →
      HasLineDerivAt ℝ u (u_x i z) z (0, Pi.single i 1))
    (hu_xx : ∀ i k, ∀ z : ℝ × (Fin 2 → ℝ), z.1 < τ →
      HasLineDerivAt ℝ (u_x i) (u_xx i k z) z (0, Pi.single k 1))
    (huc : ContinuousOn u {z | z.1 < τ}) (hu_tc : ContinuousOn u_t {z | z.1 < τ})
    (hu_xc : ∀ i, ContinuousOn (u_x i) {z | z.1 < τ})
    (hu_xxc : ∀ i k, ContinuousOn (u_xx i k) {z | z.1 < τ})
    (hpde : ∀ (t : ℝ≥0) (x v : ℝ), t ≤ S → 0 ≤ v →
      u_t ((t : ℝ), ![x, v]) + (p.r - p.q - v / 2) * u_x 0 ((t : ℝ), ![x, v])
        + p.kappa * (p.theta - v) * u_x 1 ((t : ℝ), ![x, v])
        + 1 / 2 * (v * u_xx 0 0 ((t : ℝ), ![x, v])
          + p.rho * p.xi * v * (u_xx 0 1 ((t : ℝ), ![x, v]) + u_xx 1 0 ((t : ℝ), ![x, v]))
          + p.xi ^ 2 * v * u_xx 1 1 ((t : ℝ), ![x, v]))
        - p.r * u ((t : ℝ), ![x, v]) = 0) :
    ∃ M : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous fun t ↦ M t ω) ∧ StronglyAdapted ℱ M ∧
      IsLocalMartingale M ℱ μ ∧
      ∀ᵐ ω ∂μ, ∀ t, M t ω
        = Real.exp (-p.r * (min t S : ℝ≥0))
            * u (((min t S : ℝ≥0) : ℝ), ![X (min t S) ω, V (min t S) ω])
          - u (0, ![x₀, v₀]) := by
  obtain ⟨Hv, Hx, hHv, hHx, heqV, heqX⟩ := hS.kernels
  have hY := hestonItoProc hP hBc hZc p hρ hS.predX hS.predV hS.contX hS.contV hHv hHx heqV heqX
  obtain ⟨a, b, ha, haC, hb, hbC, hstate, hgen⟩ := exists_heston_coefficients h0 hBc hZc hρ
    hY.toFrom (IsStronglyPredictable.stronglyAdapted hS.predV) hS.contV hS.nonneg
  have hBc' : ∀ j ω, Continuous fun t : ℝ≥0 ↦ ![B, Z] j t ω :=
    Fin.forall_fin_two.mpr ⟨hBc, hZc⟩
  obtain ⟨M, hMc, hMa, hM, hMeq⟩ := exists_isLocalMartingale_discounted_of_pde (T := T)
    (y := fun i _ ↦ ![x₀, v₀] i) h0 hP hBc' (fun _ ↦ measurable_const) ha haC hb hbC hSτ hST
    hu_t hu_x hu_xx huc hu_tc hu_xc hu_xxc p.r (by
      filter_upwards [hstate, hgen, hS.nonneg] with ω hs hg hn s hsm
      have hsT : s ≤ T := hsm.2.trans hST
      rw [hs s hsT, hg s hsT]
      exact hpde s (X s ω) (V s ω) hsm.2 (hn s hsT))
  refine ⟨M, hMc, hMa, hM, ?_⟩
  filter_upwards [hMeq, hstate] with ω h hs t
  have hy0 : (fun i ↦ ![x₀, v₀] i) = ![x₀, v₀] := rfl
  rw [h t, hs _ ((min_le_right _ _).trans hST), hy0]

/-- **The price under the Heston model as an expectation**, for a `C^{1,2}` solution before the
horizon that is bounded and continuous up to it, on any filtration. -/
theorem IsHestonState.integral_discounted_eq {hP : IsBrownianFamily ![B, Z] ℱ μ}
    {T : ℝ≥0} {p : Parameters} {hρ : |p.rho| ≤ 1} {x₀ v₀ : ℝ} {X V : ℝ≥0 → Ω → ℝ}
    (hS : IsHestonState hP T p hρ x₀ v₀ X V)
    (hBc : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω) (hZc : ∀ ω, Continuous fun t : ℝ≥0 ↦ Z t ω)
    {u u_t : ℝ × (Fin 2 → ℝ) → ℝ} {u_x : Fin 2 → ℝ × (Fin 2 → ℝ) → ℝ}
    {u_xx : Fin 2 → Fin 2 → ℝ × (Fin 2 → ℝ) → ℝ}
    (hu_t : ∀ z : ℝ × (Fin 2 → ℝ), z.1 < T → HasLineDerivAt ℝ u (u_t z) z (1, 0))
    (hu_x : ∀ i, ∀ z : ℝ × (Fin 2 → ℝ), z.1 < T →
      HasLineDerivAt ℝ u (u_x i z) z (0, Pi.single i 1))
    (hu_xx : ∀ i k, ∀ z : ℝ × (Fin 2 → ℝ), z.1 < T →
      HasLineDerivAt ℝ (u_x i) (u_xx i k z) z (0, Pi.single k 1))
    (huT : ContinuousOn u {z | z.1 ≤ (T : ℝ)}) (hu_tc : ContinuousOn u_t {z | z.1 < (T : ℝ)})
    (hu_xc : ∀ i, ContinuousOn (u_x i) {z | z.1 < (T : ℝ)})
    (hu_xxc : ∀ i k, ContinuousOn (u_xx i k) {z | z.1 < (T : ℝ)}) {C : ℝ}
    (hbu : ∀ (t : ℝ≥0) (x v : ℝ), t < T → 0 ≤ v → |u ((t : ℝ), ![x, v])| ≤ C)
    (hpde : ∀ (t : ℝ≥0) (x v : ℝ), t < T → 0 ≤ v →
      u_t ((t : ℝ), ![x, v]) + (p.r - p.q - v / 2) * u_x 0 ((t : ℝ), ![x, v])
        + p.kappa * (p.theta - v) * u_x 1 ((t : ℝ), ![x, v])
        + 1 / 2 * (v * u_xx 0 0 ((t : ℝ), ![x, v])
          + p.rho * p.xi * v * (u_xx 0 1 ((t : ℝ), ![x, v]) + u_xx 1 0 ((t : ℝ), ![x, v]))
          + p.xi ^ 2 * v * u_xx 1 1 ((t : ℝ), ![x, v]))
        - p.r * u ((t : ℝ), ![x, v]) = 0) :
    ∫ ω, Real.exp (-p.r * T) * u ((T : ℝ), ![X T ω, V T ω]) ∂μ = u (0, ![x₀, v₀]) := by
  obtain ⟨Hv, Hx, hHv, hHx, heqV, heqX⟩ := hS.kernels
  have hY := hestonItoProc hP hBc hZc p hρ hS.predX hS.predV hS.contX hS.contV hHv hHx heqV heqX
  have hBc' : ∀ j ω, Continuous fun t : ℝ≥0 ↦ ![B, Z] j t ω :=
    Fin.forall_fin_two.mpr ⟨hBc, hZc⟩
  -- the expectation does not see the filtration: add the null sets
  have hP' := hP.nullAugmentation
  have h0 : nullsAlg mΩ μ ≤ nullAugmentation ℱ μ 0 := le_sup_right
  have hle : ∀ t, ℱ t ≤ nullAugmentation ℱ μ t := fun _ ↦ le_sup_left
  obtain ⟨a, b, ha, haC, hb, hbC, hstate, hgen⟩ := exists_heston_coefficients h0 hBc hZc hρ
    (hY.toFrom.lift hle hP' hBc')
    (fun t ↦ (IsStronglyPredictable.stronglyAdapted hS.predV t).mono (hle t))
    hS.contV hS.nonneg
  have h := integral_discounted_eq_of_pde (T := T) (y := fun i _ ↦ ![x₀, v₀] i) h0 hP' hBc'
    (fun _ ↦ measurable_const) ha haC hb hbC hu_t hu_x hu_xx
    (huT.mono fun z (hz : z.1 < (T : ℝ)) ↦ hz.le) hu_tc hu_xc hu_xxc (r := p.r) (C := C)
    (by
      filter_upwards [hstate, hgen, hS.nonneg] with ω hs hg hn s hsm
      rw [hs s hsm.2.le, hg s hsm.2.le]
      exact hpde s (X s ω) (V s ω) hsm.2 (hn s hsm.2.le))
    (by
      filter_upwards [hstate, hS.nonneg] with ω hs hn s hsT
      rw [hs s hsT.le]
      exact hbu s (X s ω) (V s ω) hsT (hn s hsT.le))
    (by
      filter_upwards [hstate, hS.contX, hS.contV] with ω hs hx hv
      have hle' : 𝓝[<] T ≤ 𝓝[Set.Icc 0 T] T := by
        rcases eq_zero_or_pos T with hT | hT
        · have : Set.Iio T = ∅ :=
            Set.eq_empty_of_forall_notMem fun x hx ↦ not_lt_zero (hT ▸ hx : x < 0)
          rw [this, nhdsWithin_empty]
          exact bot_le
        · exact nhdsWithin_le_iff.mpr (Icc_mem_nhdsLT hT)
      have hTm : T ∈ Set.Icc 0 T := ⟨zero_le, le_rfl⟩
      have hpath : Tendsto (fun s : ℝ≥0 ↦ ((s : ℝ), ![X s ω, V s ω])) (𝓝[<] T)
          (𝓝[{z | z.1 ≤ (T : ℝ)}] ((T : ℝ), ![X T ω, V T ω])) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · refine (NNReal.continuous_coe.tendsto T |>.mono_left nhdsWithin_le_nhds).prodMk_nhds
            (tendsto_pi_nhds.mpr fun i ↦ ?_)
          fin_cases i
          · exact (hx T hTm).mono_left hle'
          · exact (hv T hTm).mono_left hle'
        · filter_upwards [self_mem_nhdsWithin] with s hs
          exact NNReal.coe_le_coe.mpr (le_of_lt hs)
      rw [hs T le_rfl]
      refine ((huT _ (le_refl (T : ℝ))).tendsto.comp hpath).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hsT
      rw [Function.comp_apply, hs s (le_of_lt hsT)])
  have hT : ∀ᵐ ω ∂μ, Real.exp (-p.r * T) * u ((T : ℝ), ![X T ω, V T ω])
      = Real.exp (-p.r * T) * u ((T : ℝ), fun i ↦ localState hP' (fun i _ ↦ ![x₀, v₀] i) a
        (fun i j ↦ PathwiseSquareIntegrable.ofContinuous (T := T) (hb i j) (hbC i j)) i T ω) := by
    filter_upwards [hstate] with ω hs
    rw [hs T le_rfl]
  have hy0 : (fun i ↦ ![x₀, v₀] i) = ![x₀, v₀] := rfl
  rw [integral_congr_ae hT, h, hy0, integral_const, probReal_univ, one_smul]

end CommonAffineTransform
end MathFinLib.Heston
