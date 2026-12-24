/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Brownian.SDE.DiscountedSolution
public import MathFinLib.Probability.Brownian.SDE.FeynmanKacSDE
public import MathFinLib.Probability.Martingales.DriftPath

/-! # Feynman–Kac with a discount rate that depends on the state

Let `X` solve `dX = b(X) dt + σ(X) dB` on `[0, T]` and let the discount rate be a function `c(X)`
of the state. If `u(t, y)` is bounded and solves

`∂ₜu + b(y) ∂ᵧu + ½ σ(y)² ∂ᵧᵧu − c(y) u = 0`,

then `e^{−∫₀ᵗ c(X) ds} u(t, X_t)` is a martingale, so that for `t ≤ T`

`𝔼[e^{−∫₀ᵀ c(X) ds} u(T, X_T) | ℱ_t] = e^{−∫₀ᵗ c(X) ds} u(t, X_t)`

(`condExp_discounted_eq_of_pde`). This is the case the constant rate of `feynman_kac_sde` does not
cover, and the one a short rate needs: there `c(y) = y`.

The proof adds the integrated rate as a second coordinate. The pair `(X, ∫ c(X) ds)` is an Itô
process whose second coordinate has no noise, and `e^{−z} u(t, y)` solves the equation of this pair
without a rate, so the verification theorem `exists_martingale_discounted_of_pde` applies.

## Where the hypotheses are used

* **The equation is asked only on the state space.** `S` is any set that `X` does not leave, and the
  equation, the bound on `u` and the lower bound on the rate are asked only for `y ∈ S`. For the
  Cox–Ingersoll–Ross equation `S = [0, ∞)`: the coefficient `σ(y) = ξ √(max y 0)` satisfies the
  bond equation only there, the bond function is bounded only there, and no boundary condition at
  `0` appears. Whether `X` reaches the boundary plays no role.
* **The derivatives of `u` are asked for before the horizon only**, on the whole line, and `u` is
  continuous up to the horizon. No bound on the derivatives is asked for.
* **The rate is bounded below on `S`**, so the discount factor is bounded on `[0, T]`. Without this
  the discounted value can fail to be integrable, and Mathlib's conditional expectation of a
  function that is not integrable is `0`.

## Main results

* `condExp_discounted_eq_of_pde`: the conditional formula, on every filtration for which `B` is a
  Brownian family, from an initial value known at time `0`.
* `IsLipschitzSDESolution.itoProc`: a strong solution is an Itô process from its starting point.
* `IsLipschitzSDESolution.condExp_discounted_eq_of_pde`,
  `IsLipschitzSDESolution.integral_discounted_eq_of_pde`: the formula and its value at time `0`
  for a strong solution.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991]
* [B. Oksendal, *Stochastic Differential Equations*][Oksendal2003]

## Tags

Feynman–Kac formula, killing rate, discount factor, short rate, verification theorem, stochastic
differential equation, MSC 60H10, MSC 60H30, MSC 60J60, MSC 91G30
-/

@[expose] public section

noncomputable section
namespace MathFinLib.FilteredIto

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.FilteredIto.CommonIto MathFinLib.FilteredIto.CommonNoise
open MathFinLib.FilteredIto.LocalIto
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT)
open MathFinLib.ItoLocalMartingale (nullsAlg nullAugmentation)
open MathFinLib.AdaptedDrift
open MathFinLib.ItoIntegralL2 (natFiltration timeMeasure timeMeasure_Ioc)
open scoped NNReal ENNReal Topology

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

namespace CommonIto

/-- The pair `(X, ∫ c(X) ds)` of the state and the integrated rate is the `localState` of adapted
coefficients with continuous paths, equal on `[0, T]` to `(b(X), c(X))` and `(σ(X), 0)`. -/
private theorem exists_rate_coefficients {hP : IsBrownianFamily (fun _ : Unit ↦ B) ℱ μ}
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hBc : ∀ ω, Continuous fun t ↦ B t ω) {b σ c : ℝ → ℝ}
    (hb : Continuous b) (hσ : Continuous σ) (hc : Continuous c) {x : Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}
    {φ : Unit → Unit → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)}
    (hX : ItoProc hP T (fun _ : Unit ↦ X) (fun _ ↦ x) (fun _ s ω ↦ b (X s ω))
      (fun _ _ s ω ↦ σ (X s ω)) φ) :
    ∃ (a : Fin 2 → ℝ≥0 → Ω → ℝ) (β : Fin 2 → Unit → ℝ≥0 → Ω → ℝ)
      (_ : ∀ i, StronglyAdapted ℱ (a i)) (_ : ∀ i ω, Continuous fun t ↦ a i t ω)
      (hβ : ∀ i j, StronglyAdapted ℱ (β i j)) (hβC : ∀ i j ω, Continuous fun t ↦ β i j t ω),
      (∀ᵐ ω ∂μ, ∀ t ≤ T, (fun i ↦ localState hP (fun i ω ↦ ![x ω, 0] i) a
        (fun i j ↦ PathwiseSquareIntegrable.ofContinuous (T := T) (hβ i j) (hβC i j)) i t ω)
          = ![X t ω, driftPath (fun s ω ↦ c (X s ω)) t ω]) ∧
      ∀ᵐ ω ∂μ, ∀ s ≤ T, a 0 s ω = b (X s ω) ∧ a 1 s ω = c (X s ω) ∧
        β 0 () s ω = σ (X s ω) ∧ β 1 () s ω = 0 := by
  -- a version of the state with every path continuous
  obtain ⟨W, hWa, hWc, hW⟩ := exists_continuous_version (T := T) (μ := μ) h0
    (fun t ↦ ((hX.proc ()).adapted t).stronglyMeasurable) (hX.proc ()).cont
  let a : Fin 2 → ℝ≥0 → Ω → ℝ := ![fun s ω ↦ b (W s ω), fun s ω ↦ c (W s ω)]
  let β : Fin 2 → Unit → ℝ≥0 → Ω → ℝ := fun i _ ↦ ![fun s ω ↦ σ (W s ω), fun _ _ ↦ 0] i
  have ha : ∀ i, StronglyAdapted ℱ (a i) := Fin.forall_fin_two.mpr
    ⟨fun t ↦ hb.comp_stronglyMeasurable (hWa t), fun t ↦ hc.comp_stronglyMeasurable (hWa t)⟩
  have haC : ∀ i ω, Continuous fun t ↦ a i t ω := Fin.forall_fin_two.mpr
    ⟨fun ω ↦ hb.comp (hWc ω), fun ω ↦ hc.comp (hWc ω)⟩
  have hβ : ∀ i j, StronglyAdapted ℱ (β i j) := Fin.forall_fin_two.mpr
    ⟨fun _ t ↦ hσ.comp_stronglyMeasurable (hWa t), fun _ _ ↦ stronglyMeasurable_const⟩
  have hβC : ∀ i j ω, Continuous fun t ↦ β i j t ω := Fin.forall_fin_two.mpr
    ⟨fun _ ω ↦ hσ.comp (hWc ω), fun _ _ ↦ continuous_const⟩
  refine ⟨a, β, ha, haC, hβ, hβC, ?_, ?_⟩
  · have h1 := ae_eq_localState_of_itoProc (fun _ ↦ hBc) hX (a' := fun _ ↦ a 0)
      (b' := fun _ ↦ β 0) (fun _ ↦ hβ 0) (fun _ ↦ hβC 0)
      (hW.mono fun ω h _ s hs ↦ congrArg b (h s hs).symm)
      (hW.mono fun ω h _ _ s hs ↦ congrArg σ (h s hs).symm)
    have h2 := localItoMod_eq_zero (T := T) (hP.filtered ()) hBc
      (PathwiseSquareIntegrable.ofContinuous (hβ 1 ()) (hβC 1 ()))
    filter_upwards [h1, h2, hW] with ω h1 h2 hw t ht
    funext i
    fin_cases i
    · exact (h1 () t ht).symm
    · change (0 : ℝ) + driftPath (a 1) t ω + ∑ j : Unit, localItoMod (hP.filtered j)
        (PathwiseSquareIntegrable.ofContinuous (T := T) (hβ 1 j) (hβC 1 j)) t ω = _
      rw [Fintype.sum_unique, zero_add]
      refine (congrArg _ (h2 t ht)).trans ((add_zero _).trans ?_)
      change driftPath (a 1) t ω = driftPath (fun s ω ↦ c (X s ω)) t ω
      exact driftPath_congr fun s hs ↦ congrArg c (hw s (hs.2.trans ht))
  · filter_upwards [hW] with ω hw s hs
    exact ⟨congrArg b (hw s hs), congrArg c (hw s hs), congrArg σ (hw s hs), rfl⟩

/-- **Feynman–Kac with a discount rate that depends on the state (verification form).** Let `X`
solve `dX = b(X) dt + σ(X) dB` on `[0, T]` from an initial value known at time `0`, with continuous
`b` and `σ`, on a filtration for which `B` is a Brownian motion with future increments independent
of the past, and let `X` stay almost surely in a set `S` on which the continuous rate `c` is bounded
below. Let `u(t, y)` be continuous for `t ≤ T`, with continuous derivatives `∂ₜu`, `∂ᵧu`, `∂ᵧᵧu` for
`t < T`, and for `y ∈ S` let `|u(t, y)| ≤ C` on `[0, T]` and

`∂ₜu + b(y) ∂ᵧu + ½ σ(y)² ∂ᵧᵧu − c(y) u = 0`   on `[0, T)`.

Then for `t ≤ T`, almost surely,
`𝔼[e^{−∫₀ᵀ c(X) ds} u(T, X_T) | ℱ_t] = e^{−∫₀ᵗ c(X) ds} u(t, X_t)`. -/
theorem condExp_discounted_eq_of_pde {hP : IsBrownianFamily (fun _ : Unit ↦ B) ℱ μ}
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) {b σ c : ℝ → ℝ}
    (hb : Continuous b) (hσ : Continuous σ) (hc : Continuous c) {x : Ω → ℝ}
    (hx : Measurable[ℱ 0] x) {X : ℝ≥0 → Ω → ℝ}
    {φ : Unit → Unit → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)}
    (hX : ItoProc hP T (fun _ : Unit ↦ X) (fun _ ↦ x) (fun _ s ω ↦ b (X s ω))
      (fun _ _ s ω ↦ σ (X s ω)) φ)
    {S : Set ℝ} (hS : ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω ∈ S) {K C : ℝ} (hK : ∀ y ∈ S, -K ≤ c y)
    {u u_t u_x u_xx : ℝ × ℝ → ℝ}
    (hu_t : ∀ z : ℝ × ℝ, z.1 < T → HasDerivAt (fun s ↦ u (s, z.2)) (u_t z) z.1)
    (hu_x : ∀ z : ℝ × ℝ, z.1 < T → HasDerivAt (fun y ↦ u (z.1, y)) (u_x z) z.2)
    (hu_xx : ∀ z : ℝ × ℝ, z.1 < T → HasDerivAt (fun y ↦ u_x (z.1, y)) (u_xx z) z.2)
    (huc : ContinuousOn u {z | z.1 ≤ (T : ℝ)}) (hu_tc : ContinuousOn u_t {z | z.1 < (T : ℝ)})
    (hu_xc : ContinuousOn u_x {z | z.1 < (T : ℝ)})
    (hu_xxc : ContinuousOn u_xx {z | z.1 < (T : ℝ)})
    (hC : ∀ (t : ℝ≥0) (y : ℝ), t ≤ T → y ∈ S → |u (t, y)| ≤ C)
    (hpde : ∀ (t : ℝ≥0) (y : ℝ), t < T → y ∈ S →
      u_t (t, y) + b y * u_x (t, y) + 1 / 2 * (σ y ^ 2 * u_xx (t, y)) - c y * u (t, y) = 0)
    {t : ℝ≥0} (ht : t ≤ T) :
    μ[fun ω ↦ Real.exp (-driftPath (fun s ω ↦ c (X s ω)) T ω) * u (T, X T ω) | ℱ t]
      =ᵐ[μ] fun ω ↦ Real.exp (-driftPath (fun s ω ↦ c (X s ω)) t ω) * u (t, X t ω) := by
  set R : ℝ≥0 → Ω → ℝ := driftPath fun s ω ↦ c (X s ω) with hR
  have hXp : IsStronglyPredictable ℱ X := (hX.proc ()).pred.stronglyMeasurable
  have hcX : IsStronglyPredictable ℱ (fun s ω ↦ c (X s ω)) := hc.comp_stronglyMeasurable hXp
  have hRa : StronglyAdapted ℱ R :=
    stronglyAdapted_driftPath_of_isStronglyProgressive hcX.isStronglyProgressive
  have hucx (s : ℝ≥0) (hs : s ≤ T) : Continuous fun y ↦ u (s, y) :=
    huc.comp_continuous (by fun_prop) fun y ↦ NNReal.coe_le_coe.2 hs
  have hDa (s : ℝ≥0) (hs : s ≤ T) :
      StronglyMeasurable[ℱ s] fun ω ↦ Real.exp (-R s ω) * u (s, X s ω) :=
    (Real.continuous_exp.comp_stronglyMeasurable (hRa s).neg).mul
      ((hucx s hs).comp_stronglyMeasurable (hXp.stronglyAdapted s))
  -- on the state space the discount factor is bounded
  have hRb : ∀ᵐ ω ∂μ, ∀ s ≤ T, Real.exp (-R s ω) ≤ Real.exp (|K| * T) := by
    filter_upwards [hS, (hX.proc ()).cont] with ω h hcont s hs
    have hint : IntegrableOn (fun r ↦ c (X r ω)) (Ioc 0 s) timeMeasure :=
      ((hc.comp_continuousOn hcont).integrableOn_compact isCompact_Icc).mono_set
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs))
    have h1 : -|K| * s ≤ R s ω := by
      have h2 : ∫ _ in Ioc 0 s, -|K| ∂timeMeasure = -|K| * s := by
        rw [setIntegral_const, measureReal_def, timeMeasure_Ioc, NNReal.coe_zero, sub_zero,
          ENNReal.toReal_ofReal s.coe_nonneg, smul_eq_mul, mul_comm]
      rw [← h2]
      exact setIntegral_mono_on (integrableOn_const (by
        rw [timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top)) hint measurableSet_Ioc fun r hr ↦
          (neg_le_neg (le_abs_self K)).trans (hK _ (h r (hr.2.trans hs)))
    have h3 : |K| * s ≤ |K| * T :=
      mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hs) (abs_nonneg K)
    exact Real.exp_le_exp.2 (by linarith)
  have hDb : ∀ᵐ ω ∂μ, ∀ s ≤ T,
      |Real.exp (-R s ω) * u (s, X s ω)| ≤ Real.exp (|K| * T) * C := by
    filter_upwards [hS, hRb] with ω h h' s hs
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (h' s hs) (hC s _ hs (h s hs)) (abs_nonneg _) (Real.exp_pos _).le
  have hDi (s : ℝ≥0) (hs : s ≤ T) : Integrable (fun ω ↦ Real.exp (-R s ω) * u (s, X s ω)) μ :=
    .of_bound ((hDa s hs).mono (ℱ.le s)).aestronglyMeasurable _
      (hDb.mono fun ω h ↦ (Real.norm_eq_abs _).trans_le (h s hs))
  -- the filtration with the null sets
  have hP' := hP.nullAugmentation
  have h0 : nullsAlg mΩ μ ≤ nullAugmentation ℱ μ 0 := le_sup_right
  have hle : ∀ t, ℱ t ≤ nullAugmentation ℱ μ t := fun _ ↦ le_sup_left
  obtain ⟨a, β, ha, haC, hβ, hβC, hstate, hcoef⟩ := exists_rate_coefficients h0 hBc hb hσ hc
    (hX.lift hle hP' fun _ ↦ hBc)
  -- the discounted solution, as a function of the state and the integrated rate
  let U : ℝ × (Fin 2 → ℝ) → ℝ := fun p ↦ Real.exp (-p.2 1) * u (p.1, p.2 0)
  let U_t : ℝ × (Fin 2 → ℝ) → ℝ := fun p ↦ Real.exp (-p.2 1) * u_t (p.1, p.2 0)
  let U_x : Fin 2 → ℝ × (Fin 2 → ℝ) → ℝ := ![fun p ↦ Real.exp (-p.2 1) * u_x (p.1, p.2 0),
    fun p ↦ -(Real.exp (-p.2 1) * u (p.1, p.2 0))]
  let U_xx : Fin 2 → Fin 2 → ℝ × (Fin 2 → ℝ) → ℝ :=
    ![![fun p ↦ Real.exp (-p.2 1) * u_xx (p.1, p.2 0),
        fun p ↦ -(Real.exp (-p.2 1) * u_x (p.1, p.2 0))],
      ![fun p ↦ -(Real.exp (-p.2 1) * u_x (p.1, p.2 0)),
        fun p ↦ Real.exp (-p.2 1) * u (p.1, p.2 0)]]
  have hmap {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f {z | z.1 < (T : ℝ)}) :
      ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) ↦ Real.exp (-p.2 1) * f (p.1, p.2 0))
        {p | p.1 < (T : ℝ)} :=
    (by fun_prop : Continuous fun p : ℝ × (Fin 2 → ℝ) ↦ Real.exp (-p.2 1)).continuousOn.mul
      (hf.comp (by fun_prop) fun p hp ↦ hp)
  have hu1 : ContinuousOn u {z | z.1 < (T : ℝ)} :=
    huc.mono fun z (hz : z.1 < (T : ℝ)) ↦ show z.1 ≤ (T : ℝ) from hz.le
  -- a derivative in the state, and one in the integrated rate
  have hd0 {f f' : ℝ × ℝ → ℝ} (p : ℝ × (Fin 2 → ℝ))
      (h : HasDerivAt (fun y ↦ f (p.1, y)) (f' (p.1, p.2 0)) (p.2 0)) :
      HasLineDerivAt ℝ (fun p : ℝ × (Fin 2 → ℝ) ↦ Real.exp (-p.2 1) * f (p.1, p.2 0))
        (Real.exp (-p.2 1) * f' (p.1, p.2 0)) p (0, Pi.single 0 1) := by
    have h' := (HasDerivAt.comp_const_add (p.2 0) 0 (by simpa using h)).const_mul
      (Real.exp (-p.2 1))
    simpa [HasLineDerivAt] using h'
  have hd1 (f : ℝ × ℝ → ℝ) (p : ℝ × (Fin 2 → ℝ)) :
      HasLineDerivAt ℝ (fun p : ℝ × (Fin 2 → ℝ) ↦ Real.exp (-p.2 1) * f (p.1, p.2 0))
        (-(Real.exp (-p.2 1) * f (p.1, p.2 0))) p (0, Pi.single 1 1) := by
    have h' := (((hasDerivAt_id (0 : ℝ)).const_add (p.2 1)).neg.exp).mul_const (f (p.1, p.2 0))
    simpa [HasLineDerivAt] using h'
  have hdt (p : ℝ × (Fin 2 → ℝ)) (hp : p.1 < T) : HasLineDerivAt ℝ U (U_t p) p (1, 0) := by
    have h' := (HasDerivAt.comp_const_add p.1 0 (by simpa using hu_t (p.1, p.2 0) hp)).const_mul
      (Real.exp (-p.2 1))
    simpa [HasLineDerivAt, U, U_t] using h'
  obtain ⟨M, -, -, hM, hMeq⟩ := exists_martingale_discounted_of_pde (T := T)
    (y := fun i ω ↦ ![x ω, 0] i) (u := U) (u_t := U_t) (u_x := U_x) (u_xx := U_xx) (r := 0)
    (C := Real.exp (|K| * T) * C) h0 hP' (fun _ ↦ hBc)
    (Fin.forall_fin_two.mpr ⟨hx.mono (hle 0) le_rfl, measurable_const⟩) ha haC hβ hβC
    { time := fun p hp ↦ hdt p (interior_subset hp)
      space := Fin.forall_fin_two.mpr
        ⟨fun p hp ↦ hd0 p (hu_x (p.1, p.2 0) hp), fun p _ ↦ hd1 u p⟩
      space_space := Fin.forall_fin_two.mpr
        ⟨Fin.forall_fin_two.mpr ⟨fun p hp ↦ hd0 p (hu_xx (p.1, p.2 0) hp), fun p _ ↦ hd1 u_x p⟩,
          Fin.forall_fin_two.mpr ⟨fun p hp ↦ (hd0 p (hu_x (p.1, p.2 0) hp)).neg,
            fun p _ ↦ (hd1 u p).neg.congr_deriv (neg_neg _)⟩⟩
      continuousOn := hmap hu1
      continuousOn_time := hmap hu_tc
      continuousOn_space := Fin.forall_fin_two.mpr ⟨hmap hu_xc, (hmap hu1).neg⟩
      continuousOn_space_space := Fin.forall_fin_two.mpr
        ⟨Fin.forall_fin_two.mpr ⟨hmap hu_xxc, (hmap hu_xc).neg⟩,
          Fin.forall_fin_two.mpr ⟨(hmap hu_xc).neg, hmap hu1⟩⟩ }
    (by
      filter_upwards [hstate, hcoef, hS] with ω hs hcf hSω s hsm
      obtain ⟨h1, h2, h3, h4⟩ := hcf s hsm.2.le
      rw [hs s hsm.2.le]
      simp only [Fin.sum_univ_two, Fintype.sum_unique, h1, h2, h3, h4, U_t, U_x, U_xx, U,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination Real.exp (-R s ω) * hpde s (X s ω) hsm.2 (hSω s hsm.2.le))
    (by
      filter_upwards [hstate, hDb] with ω hs hb s hsT
      rw [hs s hsT.le]
      exact hb s hsT.le)
    (by
      filter_upwards [hstate, (hX.proc ()).cont] with ω hs hcont
      have hle' : 𝓝[<] T ≤ 𝓝[Icc 0 T] T := by
        rcases eq_zero_or_pos T with hT | hT
        · have : Iio T = ∅ := eq_empty_of_forall_notMem fun x hx ↦ not_lt_zero (hT ▸ hx : x < 0)
          rw [this, nhdsWithin_empty]
          exact bot_le
        · exact nhdsWithin_le_iff.mpr (Icc_mem_nhdsLT hT)
      have hTm : T ∈ Icc 0 T := ⟨zero_le, le_rfl⟩
      have h1 : Tendsto (fun s : ℝ≥0 ↦ ((s : ℝ), X s ω)) (𝓝[<] T)
          (𝓝[{z | z.1 ≤ (T : ℝ)}] ((T : ℝ), X T ω)) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨((NNReal.continuous_coe.tendsto T).mono_left nhdsWithin_le_nhds).prodMk_nhds
              ((hcont T hTm).mono_left hle'),
            eventually_nhdsWithin_of_forall fun s (hs : s < T) ↦
              show (s : ℝ) ≤ T from NNReal.coe_le_coe.2 hs.le⟩
      have h2 : Tendsto (fun s ↦ R s ω) (𝓝[<] T) (𝓝 (R T ω)) :=
        (continuousOn_primitive (hc.comp_continuousOn hcont) T hTm).mono_left hle'
      rw [hs T le_rfl]
      refine (((Real.continuous_exp.tendsto _).comp h2.neg).mul
        ((huc _ (le_refl (T : ℝ))).tendsto.comp h1)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hsT
      rw [hs s (le_of_lt hsT)]
      rfl)
  -- the martingale property, first with the null sets and then on the given filtration
  have hMD (s : ℝ≥0) (hs : s ≤ T) : (fun ω ↦ Real.exp (-R s ω) * u (s, X s ω))
      =ᵐ[μ] M s + fun ω ↦ u (0, x ω) := by
    filter_upwards [hMeq, hstate] with ω h1 h2
    rw [Pi.add_apply, h1 s, min_eq_left hs, h2 s hs]
    simp [U, R]
  have h0i : Integrable (fun ω ↦ u (0, x ω)) μ := by
    refine ((hDi T le_rfl).sub (hM.integrable T)).congr ?_
    filter_upwards [hMD T le_rfl] with ω h
    rw [Pi.sub_apply, h, Pi.add_apply, add_sub_cancel_left]
  have h0m : StronglyMeasurable[nullAugmentation ℱ μ t] fun ω ↦ u (0, x ω) :=
    ((hucx 0 zero_le).comp_stronglyMeasurable (by simpa using hx.stronglyMeasurable)).mono
      ((ℱ.mono zero_le).trans (hle t))
  have hG : μ[fun ω ↦ Real.exp (-R T ω) * u (T, X T ω) | nullAugmentation ℱ μ t]
      =ᵐ[μ] fun ω ↦ Real.exp (-R t ω) * u (t, X t ω) := by
    refine (condExp_congr_ae (hMD T le_rfl)).trans ((condExp_add (hM.integrable T) h0i _).trans ?_)
    rw [condExp_of_stronglyMeasurable ((nullAugmentation ℱ μ).le t) h0m h0i]
    exact ((hM.condExp_ae_eq ht).add .rfl).trans (hMD t ht).symm
  refine (condExp_condExp_of_le (hle t) ((nullAugmentation ℱ μ).le t)).symm.trans
    ((condExp_congr_ae hG).trans ?_)
  rw [condExp_of_stronglyMeasurable (ℱ.le t) (hDa t ht) (hDi t ht)]

end CommonIto

variable {hBmeas : ∀ t, Measurable (B t)} {b σ : ℝ → ℝ} {x₀ : ℝ} {X : ℝ≥0 → Ω → ℝ}
  {H : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))}

/-- **A strong solution is an Itô process from its starting point**, driven by the one-member family
`(B)` on the natural filtration, with drift `b(X)` and diffusion `σ(X)`. The coefficients are
continuous and the solution has almost surely continuous paths. -/
theorem IsLipschitzSDESolution.itoProc (hX : IsLipschitzSDESolution T hBmeas b σ x₀ X H)
    (hB : IsPreBrownianReal B μ) (hBcont : ∀ ω, Continuous fun t ↦ B t ω) (hb : Continuous b)
    (hσ : Continuous σ) (hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ X t ω) (Icc 0 T)) :
    ItoProc (isBrownianFamily_natFiltration hB hBmeas) T (fun _ : Unit ↦ X) (fun _ _ ↦ x₀)
      (fun _ s ω ↦ b (X s ω)) (fun _ _ s ω ↦ σ (X s ω)) (fun _ _ ↦ H) := by
  have h := sdeItoProc hB T hBmeas hBcont hb hσ hX hcont
  exact ⟨fun _ ↦ h.proc 1, h.drift.mono fun _ h _ ↦ h 1, fun _ j ↦ h.diff 1 j,
    fun _ j ↦ h.ker 1 j, h.eq.mono fun _ h _ ↦ h 1⟩

/-- **Feynman–Kac with a rate `c(X)` for a strong solution, conditional form**: the hypotheses on
`S`, `c` and `u` are those of `CommonIto.condExp_discounted_eq_of_pde`, the filtration is the
natural one of the Brownian motion. -/
theorem IsLipschitzSDESolution.condExp_discounted_eq_of_pde
    (hX : IsLipschitzSDESolution T hBmeas b σ x₀ X H)
    (hB : IsPreBrownianReal B μ) (hBcont : ∀ ω, Continuous fun t ↦ B t ω) (hb : Continuous b)
    (hσ : Continuous σ) (hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ X t ω) (Icc 0 T))
    {c : ℝ → ℝ} (hc : Continuous c) {S : Set ℝ} (hS : ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω ∈ S) {K C : ℝ}
    (hK : ∀ y ∈ S, -K ≤ c y) {u u_t u_x u_xx : ℝ × ℝ → ℝ}
    (hu_t : ∀ z : ℝ × ℝ, z.1 < T → HasDerivAt (fun s ↦ u (s, z.2)) (u_t z) z.1)
    (hu_x : ∀ z : ℝ × ℝ, z.1 < T → HasDerivAt (fun y ↦ u (z.1, y)) (u_x z) z.2)
    (hu_xx : ∀ z : ℝ × ℝ, z.1 < T → HasDerivAt (fun y ↦ u_x (z.1, y)) (u_xx z) z.2)
    (huc : ContinuousOn u {z | z.1 ≤ (T : ℝ)}) (hu_tc : ContinuousOn u_t {z | z.1 < (T : ℝ)})
    (hu_xc : ContinuousOn u_x {z | z.1 < (T : ℝ)})
    (hu_xxc : ContinuousOn u_xx {z | z.1 < (T : ℝ)})
    (hC : ∀ (t : ℝ≥0) (y : ℝ), t ≤ T → y ∈ S → |u (t, y)| ≤ C)
    (hpde : ∀ (t : ℝ≥0) (y : ℝ), t < T → y ∈ S →
      u_t (t, y) + b y * u_x (t, y) + 1 / 2 * (σ y ^ 2 * u_xx (t, y)) - c y * u (t, y) = 0)
    {t : ℝ≥0} (ht : t ≤ T) :
    μ[fun ω ↦ Real.exp (-driftPath (fun s ω ↦ c (X s ω)) T ω) * u (T, X T ω) |
        natFiltration hBmeas t]
      =ᵐ[μ] fun ω ↦ Real.exp (-driftPath (fun s ω ↦ c (X s ω)) t ω) * u (t, X t ω) :=
  CommonIto.condExp_discounted_eq_of_pde hBcont hb hσ hc measurable_const
    (hX.itoProc hB hBcont hb hσ hcont) hS hK hu_t hu_x hu_xx huc hu_tc hu_xc hu_xxc hC hpde ht

/-- **Feynman–Kac with a rate `c(X)` for a strong solution**: with the hypotheses of
`CommonIto.condExp_discounted_eq_of_pde` on `S`, `c` and `u`,
`𝔼[e^{−∫₀ᵀ c(X) ds} u(T, X_T)] = u(0, x₀)`. -/
theorem IsLipschitzSDESolution.integral_discounted_eq_of_pde
    (hX : IsLipschitzSDESolution T hBmeas b σ x₀ X H)
    (hB : IsPreBrownianReal B μ) (hBcont : ∀ ω, Continuous fun t ↦ B t ω) (hb : Continuous b)
    (hσ : Continuous σ) (hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ X t ω) (Icc 0 T))
    {c : ℝ → ℝ} (hc : Continuous c) {S : Set ℝ} (hS : ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω ∈ S) {K C : ℝ}
    (hK : ∀ y ∈ S, -K ≤ c y) {u u_t u_x u_xx : ℝ × ℝ → ℝ}
    (hu_t : ∀ z : ℝ × ℝ, z.1 < T → HasDerivAt (fun s ↦ u (s, z.2)) (u_t z) z.1)
    (hu_x : ∀ z : ℝ × ℝ, z.1 < T → HasDerivAt (fun y ↦ u (z.1, y)) (u_x z) z.2)
    (hu_xx : ∀ z : ℝ × ℝ, z.1 < T → HasDerivAt (fun y ↦ u_x (z.1, y)) (u_xx z) z.2)
    (huc : ContinuousOn u {z | z.1 ≤ (T : ℝ)}) (hu_tc : ContinuousOn u_t {z | z.1 < (T : ℝ)})
    (hu_xc : ContinuousOn u_x {z | z.1 < (T : ℝ)})
    (hu_xxc : ContinuousOn u_xx {z | z.1 < (T : ℝ)})
    (hC : ∀ (t : ℝ≥0) (y : ℝ), t ≤ T → y ∈ S → |u (t, y)| ≤ C)
    (hpde : ∀ (t : ℝ≥0) (y : ℝ), t < T → y ∈ S →
      u_t (t, y) + b y * u_x (t, y) + 1 / 2 * (σ y ^ 2 * u_xx (t, y)) - c y * u (t, y) = 0) :
    ∫ ω, Real.exp (-driftPath (fun s ω ↦ c (X s ω)) T ω) * u (T, X T ω) ∂μ = u (0, x₀) := by
  have h0 := (hX.itoProc hB hBcont hb hσ hcont).initial_ae (fun _ ↦ hBcont) ()
  have h := hX.condExp_discounted_eq_of_pde hB hBcont hb hσ hcont hc hS hK hu_t hu_x hu_xx huc
    hu_tc hu_xc hu_xxc hC hpde (zero_le : (0 : ℝ≥0) ≤ T)
  have h' : (fun ω ↦ Real.exp (-driftPath (fun s ω ↦ c (X s ω)) 0 ω) * u ((0 : ℝ≥0), X 0 ω))
      =ᵐ[μ] fun _ ↦ u (0, x₀) := by
    filter_upwards [h0] with ω hω
    rw [driftPath_zero, neg_zero, Real.exp_zero, one_mul, hω, NNReal.coe_zero]
  rw [← integral_condExp ((natFiltration hBmeas).le 0), integral_congr_ae (h.trans h'),
    integral_const, probReal_univ, one_smul]

end MathFinLib.FilteredIto
