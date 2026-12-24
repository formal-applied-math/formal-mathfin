/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Brownian.Girsanov.GirsanovPredictableTheta
public import MathFinLib.Probability.Martingales.Semimartingale.CovariationOfIntegral
public import MathFinLib.Probability.Martingales.Semimartingale.ItoFormulaComplete
public import MathFinLib.Probability.Martingales.Semimartingale.JumpSeries
public import MathFinLib.Probability.Martingales.Semimartingale.LocalMartingaleIntegral
public import Mathlib.Analysis.BoundedVariation

/-!
# The stochastic exponential and the stochastic logarithm

Let `X` be an adapted càdlàg process with an integral operator `I`, for example a semimartingale.
Its stochastic exponential is

`ℰ(X)_t = exp (X_t - X_0 - [X, X]ᶜ_t / 2) ∏_{0 < s ≤ t} (1 + ΔX_s) e^{-ΔX_s}`,

where `ΔX` are the jumps and `[X, X]ᶜ` is the quadratic variation without the jumps. For a finite
measure and a complete filtration it is, up to indistinguishability, the only adapted càdlàg
solution of `Z = 1 + ∫ Z₋ dX`. The jumps are arbitrary: `ℰ(X)` changes its sign at a jump below
`-1`, and it stays at `0` after a jump `-1`.

Conversely, let `S` have an integral operator, and let neither its paths nor their left limits
vanish. Then, for a finite measure and a complete filtration, `S` is `S₀ ℰ(X)` for its stochastic
logarithm `X = ∫ dS / S₋`. So a positive price whose left limits are positive and its process of
returns determine each other, up to the starting values.

The mathematics is classical: the exponential and its equation are due to Doléans-Dade (1970), the
product formula to Yor (1976), and Protter's book treats both in chapter II.

The integrands `Z₋` and `1 / S₋` are admissible for the integral, which asks for predictable
processes in `IsLocallyBounded`. That is proved here and not assumed: the left limits of an adapted
càdlàg process are locally bounded (`isLocallyBounded_leftProcess`), and so is `1 / S₋` if neither
`S` nor `S₋` vanishes and the filtration is complete (`isLocallyBounded_inv_leftProcess`). The
filtration need not be right-continuous.

All identities between processes hold almost surely for all times at once. The paths of `X` and of a
solution are càdlàg at every `ω`, where textbooks ask for almost every `ω`. The starting value `X₀`
is subtracted in the definition, so `ℰ(X)_0 = 1` almost surely, also if `X₀ ≠ 0`
(`stochasticExp_zero_ae_eq`); many books assume `X₀ = 0`.

## Proof

Itô's formula for a process with jumps shows that `e^X` solves a linear equation, whose driving
process is `X + [X, X]ᶜ / 2 + ∑ (e^{ΔX} - 1 - ΔX)`. A product of solutions of two linear equations
solves the equation driven by `X + Y + [X, Y]`. With these two rules, multiplication of a solution
by `exp (-(X - X₀ - [X, X]ᶜ / 2))` leaves an equation driven by the jumps `(1 + ΔX) e^{-ΔX} - 1`
alone, and `eq_mul_tprod_iff` solves it path by path. This gives existence and uniqueness for all
jumps, without a quotient `Z / ℰ(X)` and without a positive solution.

## Main definitions

* `stochasticExp I X`: the stochastic exponential `ℰ(X)`.
* `stochasticLog I S`: the stochastic logarithm `∫ dS / S₋`.

## Main results

* `ae_summable_stochasticExp`: the product in the definition converges absolutely.
* `exists_eq_stochasticExp`: `ℰ(X)` has an adapted càdlàg version, which solves `Z = 1 + ∫ Z₋ dX`.
* `eq_add_integral_iff_eq_mul_stochasticExp`: `Z = Z₀ + ∫ Z₋ dX` if and only if `Z = Z₀ ℰ(X)`.
* `ae_stochasticExp_eq_leftProcess_mul`: `ℰ(X)_t = ℰ(X)_{t-} (1 + ΔX_t)`.
* `ae_stochasticExp_ne_zero_iff`, `ae_stochasticExp_pos_iff`: zeros and sign.
* `stochasticExp_mul_ae_eq`: Yor's formula `ℰ(X) ℰ(Y) = ℰ(X + Y + [X, Y])`.
* `exists_stochasticExp_mul_eq_one`: `1 / ℰ(X)` is a stochastic exponential if `ΔX ≠ -1`.
* `eq_mul_stochasticExp_stochasticLog`, `one_add_jump_stochasticLog_ae_eq`: `S = S₀ ℰ(∫ dS / S₋)`,
  and the jumps of `∫ dS / S₋` are `S / S₋ - 1`.
* `eq_mul_stochasticExp_iff_sub_zero_eq_stochasticLog`: the logarithm inverts the exponential.
* `isLocalMartingale_of_eq_mul_stochasticExp`: the adapted càdlàg version of `ℰ(X)` is a local
  martingale if `X` is one.
* `isLocalMartingale_iff_of_eq_mul_stochasticExp`: a stochastic exponential without zeros is a
  local martingale exactly if its logarithm is one.
* `stoppedProcess_eq_mul_stochasticExp`: a stopped exponential is the exponential of the stopped
  process.
* `stochasticExp_of_continuous`: `ℰ(X) = exp (X - X₀ - [X, X] / 2)` along a continuous path.
* `stochasticExp_add_ae_eq`: `ℰ(Y + V) = exp (Y - Y₀ - [Y, Y] / 2) ∏ (1 + ΔV)` for a continuous `Y`
  and a sum of jumps `V`. The jump-diffusion of `Models/Jumps/JumpDiffusionPrice.lean` is a case.
* `IsLocalBracket.stochasticExp_ae_eq_contDoleansExp`: the exponential `contDoleansExp` of the
  library's Girsanov theorem is the stochastic exponential of a continuous local martingale.

## References

* [C. Doléans-Dade, *Quelques applications de la formule de changement de variables pour les
  semimartingales*][DoleansDade1970], for the exponential and its equation
* [M. Yor, *Sur les intégrales stochastiques optionnelles et une suite remarquable de formules
  exponentielles*][Yor1976], for the product formula
* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapter II

## Tags

stochastic exponential, Doléans-Dade exponential, stochastic logarithm, Yor's formula, linear
stochastic differential equation, semimartingale, jump, MSC 60H10, MSC 60H05, MSC 60G48
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {A B V X X' Y Z W S : ℝ≥0 → Ω → ℝ} {I I' J K L M : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ}

/-- The **stochastic exponential** of a process `X` with jumps `ΔX`,
`ℰ(X)_t = exp (X_t - X_0 - [X, X]ᶜ_t / 2) ∏_{0 < s ≤ t} (1 + ΔX_s) e^{-ΔX_s}`,
where `[X, X]ᶜ` is the continuous part of the quadratic variation, computed with the integral
operator `I` of `X`. For an adapted càdlàg `X` and a finite measure the product converges
absolutely, almost surely (`ae_summable_stochasticExp`). On a path where a product does not
converge, `∏'` is `1` by convention. -/
noncomputable def stochasticExp (I : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0)
    (ω : Ω) : ℝ :=
  Real.exp (X t ω - X 0 ω - covariationContinuousPart I I X X t ω / 2)
    * ∏' s : Ioc 0 t, (1 + (X s ω - leftProcess X (s, ω)))
      * Real.exp (-(X s ω - leftProcess X (s, ω)))

/-- **The product in the stochastic exponential converges absolutely.** Let `P` be finite, and let
`X` be adapted and càdlàg with an integral operator. Almost surely, for all `t`, the numbers
`(1 + ΔX_s) e^{-ΔX_s} - 1` for `0 < s ≤ t` are absolutely summable, and the product of the factors
`(1 + ΔX_s) e^{-ΔX_s}` converges. -/
theorem ae_summable_stochasticExp [IsFiniteMeasure P] (hI : IsIntegralOperator 𝓕 P X I)
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω)) : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (Summable fun s : Ioc 0 t ↦ (1 + (X s ω - leftProcess X (s, ω)))
        * Real.exp (-(X s ω - leftProcess X (s, ω))) - 1) ∧
      Multipliable fun s : Ioc 0 t ↦ (1 + (X s ω - leftProcess X (s, ω)))
        * Real.exp (-(X s ω - leftProcess X (s, ω))) := by
  filter_upwards [ae_summable_jump hI hX hXc isBigO_one_add_mul_exp_neg_sub_one] with ω h t
  refine ⟨h t, ?_⟩
  have h1 := Real.multipliable_one_add_of_summable (h t)
  simpa only [add_sub_cancel] using h1

/-! ### Two rules for the linear equation -/

/-- **The product rule for the linear equation.** Let the measure be finite, the filtration complete
and all processes adapted and càdlàg. If `Z = Z₀ + ∫ Z₋ dX` and `W = W₀ + ∫ W₋ dY`, then
`Z W = Z₀ W₀ + ∫ (Z W)₋ d(X + Y + [X, Y])`. Here `L` is an integral operator for `[X, Y]`. -/
theorem mul_ae_eq_add_integral [IsFiniteMeasure P] [𝓕.IsComplete P]
    (hI : IsIntegralOperator 𝓕 P X I) (hJ : IsIntegralOperator 𝓕 P Y J)
    (hL : IsIntegralOperator 𝓕 P (covariation I J X Y) L) (hX : StronglyAdapted 𝓕 X)
    (hXc : ∀ ω, IsCadlag (X · ω)) (hY : StronglyAdapted 𝓕 Y) (hYc : ∀ ω, IsCadlag (Y · ω))
    (hZ : StronglyAdapted 𝓕 Z) (hZc : ∀ ω, IsCadlag (Z · ω)) (hW : StronglyAdapted 𝓕 W)
    (hWc : ∀ ω, IsCadlag (W · ω)) (hZe : ∀ᵐ ω ∂P, ∀ t, Z t ω = Z 0 ω + I (leftProcess Z) t ω)
    (hWe : ∀ᵐ ω ∂P, ∀ t, W t ω = W 0 ω + J (leftProcess W) t ω) :
    ∀ᵐ ω ∂P, ∀ t, Z t ω * W t ω = Z 0 ω * W 0 ω + (I (leftProcess (Z * W)) t ω
      + J (leftProcess (Z * W)) t ω + L (leftProcess (Z * W)) t ω) := by
  have hZs := stronglyMeasurable_leftProcess hZ hZc
  have hZb := isLocallyBounded_leftProcess (P := P) hZ hZc
  have hWs := stronglyMeasurable_leftProcess hW hWc
  have hWb := isLocallyBounded_leftProcess (P := P) hW hWc
  have hZ0 : ∀ᵐ ω ∂P, ∀ t, I (leftProcess Z) t ω - I (leftProcess Z) 0 ω = Z t ω - Z 0 ω := by
    filter_upwards [hZe, hI.zero_ae_eq hZs hZb] with ω h1 h2 t
    rw [h1 t, h2]
    ring
  have hW0 : ∀ᵐ ω ∂P, ∀ t, J (leftProcess W) t ω - J (leftProcess W) 0 ω = W t ω - W 0 ω := by
    filter_upwards [hWe, hJ.zero_ae_eq hWs hWb] with ω h1 h2 t
    rw [h1 t, h2]
    ring
  filter_upwards [covariation_ae_eq_of_sub_zero (hI.assoc hZs hZb)
      ((hI.assoc hZs hZb).iff_of_sub_zero.2 hZ0) (hJ.assoc hWs hWb)
      ((hJ.assoc hWs hWb).iff_of_sub_zero.2 hW0) (hI.adapted _ hZs hZb) (hI.cadlag _ hZs hZb)
      hZ hZc (hJ.adapted _ hWs hWb) (hJ.cadlag _ hWs hWb) hW hWc hZ0 hW0,
    covariation_integral_ae_eq hI hJ hL hX hXc hY hYc hZs hZb hWs hWb] with ω h1 h2 t
  have h3 := h1 t
  rw [h2 t, covariation] at h3
  rw [leftProcess_mul hZc hWc]
  rw [mul_comm (leftProcess W)] at h3
  linear_combination -h3

/-- **The ordinary exponential solves a linear equation**: `e^X = e^{X₀} + ∫ e^{X₋} dR` for
`R = X + [X, X]ᶜ / 2 + ∑ (e^{ΔX} - 1 - ΔX)`. Here the measure is finite, the filtration is complete,
and `X` is adapted and càdlàg. The process `B` stands for the sum over the jumps, and `M` and `J`
are integral operators for `[X, X]ᶜ` and `B`. -/
theorem exp_ae_eq_add_integral [IsFiniteMeasure P] [𝓕.IsComplete P]
    (hI : IsIntegralOperator 𝓕 P X I) (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω))
    (hM : IsIntegralOperator 𝓕 P (covariationContinuousPart I I X X) M)
    (hJ : IsIntegralOperator 𝓕 P B J)
    (hB : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, HasSum (fun s : Ioc 0 t ↦ Real.exp (X s ω - leftProcess X (s, ω)) - 1
      - (X s ω - leftProcess X (s, ω))) (B t ω - B 0 ω)) :
    ∀ᵐ ω ∂P, ∀ t, Real.exp (X t ω) = Real.exp (X 0 ω)
      + (I (leftProcess fun t ω ↦ Real.exp (X t ω)) t ω
        + 1 / 2 * M (leftProcess fun t ω ↦ Real.exp (X t ω)) t ω
        + J (leftProcess fun t ω ↦ Real.exp (X t ω)) t ω) := by
  have hE := leftProcess_comp hXc Real.continuous_exp
  have ha : StronglyAdapted 𝓕 fun t ω ↦ Real.exp (X t ω) := fun t ↦
    Real.continuous_exp.comp_stronglyMeasurable (hX t)
  have hc (ω : Ω) : IsCadlag fun t ↦ Real.exp (X t ω) :=
    (isCadlag_comp_prodMk (hXc ω) (φ := fun p ↦ Real.exp p.2)
      (Real.continuous_exp.comp continuous_snd)).1
  filter_upwards [ito_formula_cadlag_real hI hX hXc hM isOpen_univ
      (f := Real.exp) Real.contDiff_exp.contDiffOn (.of_forall fun _ _ ↦ ⟨mem_univ _, mem_univ _⟩),
    hJ.ae_hasSum_of_hasSum (a := fun s ω ↦ Real.exp (X s ω - leftProcess X (s, ω)) - 1
      - (X s ω - leftProcess X (s, ω))) hB (stronglyMeasurable_leftProcess ha hc)
      (isLocallyBounded_leftProcess ha hc)] with ω h1 h2 t
  have h3 := (h1 t).2
  simp only [Real.deriv_exp] at h3
  rw [hE] at h2 ⊢
  rw [h3, ← (h2 t).tsum_eq]
  have h4 (s : Ioc 0 t) : Real.exp (X s ω) - Real.exp (leftProcess X (s, ω))
        - Real.exp (leftProcess X (s, ω)) * (X s ω - leftProcess X (s, ω))
      = Real.exp (leftProcess X (s, ω)) * (Real.exp (X s ω - leftProcess X (s, ω)) - 1
        - (X s ω - leftProcess X (s, ω))) := by
    have h5 : Real.exp (X s ω)
        = Real.exp (leftProcess X (s, ω)) * Real.exp (X s ω - leftProcess X (s, ω)) := by
      rw [← Real.exp_add, add_sub_cancel]
    linear_combination h5
  rw [tsum_congr h4]
  ring

/-- The two exponentials used below: `N = exp (c (X - X₀ - C / 2))` with `C = [X, X]ᶜ` solves the
equation driven by `c X + (c² - c) C / 2 + ∑ (e^{c ΔX} - 1 - c ΔX)`. -/
private lemma exp_mul_ae_eq_add_integral [IsFiniteMeasure P] [𝓕.IsComplete P] (c : ℝ)
    (hI : IsIntegralOperator 𝓕 P X I) (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω))
    {C : ℝ≥0 → Ω → ℝ} (hC : IsFiniteVariationProcess 𝓕 C)
    (hCe : ∀ᵐ ω ∂P, ∀ t, covariationContinuousPart I I X X t ω = C t ω)
    (hM : IsIntegralOperator 𝓕 P C M) (hJ : IsIntegralOperator 𝓕 P B J)
    (hB : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, HasSum (fun s : Ioc 0 t ↦
      Real.exp (c * (X s ω - leftProcess X (s, ω))) - 1 - c * (X s ω - leftProcess X (s, ω)))
        (B t ω - B 0 ω)) {N : ℝ≥0 → Ω → ℝ}
    (hN : N = fun t ω ↦ Real.exp (c * (X t ω - X 0 ω - C t ω / 2))) :
    StronglyAdapted 𝓕 N ∧ (∀ ω, IsCadlag (N · ω)) ∧ ∀ᵐ ω ∂P, ∀ t, N t ω = 1
      + (c * I (leftProcess N) t ω + (c ^ 2 - c) / 2 * M (leftProcess N) t ω
        + J (leftProcess N) t ω) := by
  set F : ℝ≥0 → Ω → ℝ := fun t ω ↦ -(c / 2) * C t ω - c * X 0 ω with hFdef
  have hF : StronglyAdapted 𝓕 F := fun t ↦
    ((hC.adapted t).const_mul (-(c / 2))).sub (((hX 0).mono (𝓕.mono zero_le)).const_mul c)
  have hFc (ω : Ω) : Continuous (F · ω) := by
    have := hC.continuous ω
    fun_prop
  have hG : IsIntegralOperator 𝓕 P F fun H ↦ (-(c / 2)) • M H :=
    (hM.const_smul (-(c / 2))).iff_of_sub_zero.2 (.of_forall fun ω t ↦ by
      simp only [hFdef, Pi.smul_apply, smul_eq_mul]
      ring)
  set K : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ := fun H ↦ (-(c / 2)) • M H + c • I H with hKdef
  have hK : IsIntegralOperator 𝓕 P (F + c • X) K := hG.add (hI.const_smul c)
  have hKa : StronglyAdapted 𝓕 (F + c • X) := fun t ↦ (hF t).add ((hX t).const_smul c)
  have hKc (ω : Ω) : IsCadlag ((F + c • X) · ω) := (hFc ω).isCadlag.add ((hXc ω).const_smul c)
  have hv (b : ℝ) : LocallyBoundedVariationOn (fun _ : ℝ≥0 ↦ b) univ :=
    (monotone_const.monotoneOn _).locallyBoundedVariationOn
  have hFv : ∀ᵐ ω ∂P, Continuous (F · ω) ∧ LocallyBoundedVariationOn (F · ω) univ :=
    .of_forall fun ω ↦ ⟨hFc ω, locallyBoundedVariationOn_sub
      (LocallyBoundedVariationOn.mul (hv (-(c / 2))) (hC.boundedVariation ω)) (hv (c * X 0 ω))⟩
  have hl (ω : Ω) (s : ℝ≥0) : (F + c • X) s ω - leftProcess (F + c • X) (s, ω)
      = c * (X s ω - leftProcess X (s, ω)) := by
    have h1 := leftLim_add_mul (hFc ω).isCadlag (hXc ω) c s
    rw [(hFc ω).continuousWithinAt.leftLim_eq] at h1
    change F s ω + c * X s ω - leftLim (fun s ↦ F s ω + c * X s ω) s = _
    rw [h1, leftProcess]
    ring
  have hMK : IsIntegralOperator 𝓕 P (covariationContinuousPart K K (F + c • X) (F + c • X))
      fun H ↦ (c ^ 2) • M H := by
    refine (hM.const_smul (c ^ 2)).iff_of_sub_zero.2 ?_
    filter_upwards [hCe, covariation_add_smul_of_continuous_ae_eq hK hG hI hK hF
        (fun ω ↦ (hFc ω).isCadlag) hFv hX hXc hKa hKc,
      covariation_add_smul_of_continuous_ae_eq hK hG hI hI hF (fun ω ↦ (hFc ω).isCadlag) hFv hX hXc
        hX hXc] with ω h1 h2 h3 t
    have h4 (t : ℝ≥0) : covariationContinuousPart K K (F + c • X) (F + c • X) t ω
        = c ^ 2 * C t ω := by
      rw [← h1 t, covariationContinuousPart, covariationContinuousPart, h2 t, covariation_comm I,
        h3 t]
      simp only [hl]
      rw [mul_sub, ← tsum_mul_left]
      exact congrArg₂ _ (by ring) (tsum_congr fun s ↦ by ring)
    rw [h4, h4]
    rfl
  have he : (fun t ω ↦ Real.exp ((F + c • X) t ω)) = N := by
    ext t ω
    simp only [hN, hFdef, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    ring
  have h1 := exp_ae_eq_add_integral hK hKa hKc hMK hJ (by simpa only [hl] using hB)
  rw [he] at h1
  refine ⟨he ▸ fun t ↦ Real.continuous_exp.comp_stronglyMeasurable (hKa t), fun ω ↦ ?_,
    h1.mono fun ω h t ↦ ?_⟩
  · rw [← he]
    exact (isCadlag_comp_prodMk (hKc ω) (φ := fun p ↦ Real.exp p.2)
      (Real.continuous_exp.comp continuous_snd)).1
  · have h2 : Real.exp ((F + c • X) 0 ω) = 1 := by
      simp only [hFdef, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hC.zero]
      rw [show -(c / 2) * 0 - c * X 0 ω + c * X 0 ω = 0 by ring, Real.exp_zero]
    have h3 := h t
    rw [h2] at h3
    simp only [hKdef, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h3
    rw [show N t ω = Real.exp ((F + c • X) t ω) from (congrFun (congrFun he t) ω).symm]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [h3]
    ring

/-! ### The equation `Z = Z₀ + ∫ Z₋ dX`

From here to the inverse the measure is finite, the filtration is complete, and `X` and `Y` are
adapted càdlàg processes with integral operators. -/

/-- The driving process of a product. Let `C = [X, X]ᶜ`, and let `B` be the sum of the jumps
`g (ΔX)`. For `Y = C + B - X` the process `X + Y + [X, Y]` is the sum of the jumps
`g (ΔX) + g (ΔX) ΔX - (ΔX)²`. -/
private lemma ae_hasSum_add_covariation [IsFiniteMeasure P] {g : ℝ → ℝ}
    (hI : IsIntegralOperator 𝓕 P X I) (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω))
    {C : ℝ≥0 → Ω → ℝ} (hC : IsFiniteVariationProcess 𝓕 C)
    (hCe : ∀ᵐ ω ∂P, ∀ t, covariationContinuousPart I I X X t ω = C t ω)
    (hM : IsIntegralOperator 𝓕 P C M) (hB : IsCadlagFiniteVariation 𝓕 B)
    (hJ : IsIntegralOperator 𝓕 P B J) (hBs : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      HasSum (fun s : Ioc 0 t ↦ g (X s ω - leftProcess X (s, ω))) (B t ω - B 0 ω)) :
    ∃ K, IsIntegralOperator 𝓕 P (C + (1 : ℝ) • (B + (-1 : ℝ) • X)) K ∧
      (∀ H t ω, K H t ω = M H t ω + J H t ω - I H t ω) ∧
      StronglyAdapted 𝓕 (C + (1 : ℝ) • (B + (-1 : ℝ) • X)) ∧
      (∀ ω, IsCadlag ((C + (1 : ℝ) • (B + (-1 : ℝ) • X)) · ω)) ∧ ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      HasSum (fun s : Ioc 0 t ↦ g (X s ω - leftProcess X (s, ω)) + g (X s ω - leftProcess X (s, ω))
          * (X s ω - leftProcess X (s, ω)) - (X s ω - leftProcess X (s, ω)) ^ 2)
        ((X + (C + (1 : ℝ) • (B + (-1 : ℝ) • X))
          + covariation I K X (C + (1 : ℝ) • (B + (-1 : ℝ) • X))) t ω - B 0 ω) := by
  have hBX := hJ.add (hI.const_smul (-1))
  have hBXa : StronglyAdapted 𝓕 (B + (-1 : ℝ) • X) := fun t ↦
    (hB.adapted t).add ((hX t).const_smul (-1 : ℝ))
  have hBXc (ω : Ω) : IsCadlag ((B + (-1 : ℝ) • X) · ω) :=
    (hB.cadlag ω).add ((hXc ω).const_smul (-1 : ℝ))
  have hK := hM.add (hBX.const_smul 1)
  refine ⟨_, hK, fun H t ω ↦ ?_, fun t ↦ (hC.adapted t).add ((hBXa t).const_smul (1 : ℝ)),
    fun ω ↦ (hC.continuous ω).isCadlag.add ((hBXc ω).const_smul (1 : ℝ)), ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  filter_upwards [hBs, hCe, ae_tsum_sq_jump_le_covariation_self hI hX hXc,
    ae_hasSum_covariation_of_hasSum (a := fun s ω ↦ g (X s ω - leftProcess X (s, ω)))
      hJ hI hB.adapted hB.cadlag hX hXc hBs,
    covariation_add_smul_ae_eq hBX hJ hI hI hB.adapted hB.cadlag hX hXc hX hXc,
    covariation_add_smul_of_continuous_ae_eq hK hM hBX hI hC.adapted
      (fun ω ↦ (hC.continuous ω).isCadlag)
      (.of_forall fun ω ↦ ⟨hC.continuous ω, hC.boundedVariation ω⟩) hBXa hBXc hX hXc]
    with ω h2 h3 h4 h5 h6 h7 t
  have h9 : HasSum (fun s : Ioc 0 t ↦ (X s ω - leftProcess X (s, ω)) ^ 2)
      (covariation I I X X t ω - C t ω) := by
    rw [← h3 t, covariationContinuousPart, sub_sub_cancel]
    simp only [← sq]
    exact (h4 t).1.hasSum
  convert ((h2 t).add (h5 t)).sub h9 using 1
  rw [Pi.add_apply, Pi.add_apply, covariation_comm, h7, h6]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Existence and uniqueness for `Z = Z₀ + ∫ Z₋ dX`. Both parts multiply a solution by an ordinary
exponential, so that only an equation driven by jumps is left. -/
private lemma exists_solution_and_unique [IsFiniteMeasure P] [𝓕.IsComplete P]
    (hI : IsIntegralOperator 𝓕 P X I) (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω)) :
    (∃ Z : ℝ≥0 → Ω → ℝ, StronglyAdapted 𝓕 Z ∧ (∀ ω, IsCadlag (Z · ω)) ∧
      (∀ᵐ ω ∂P, ∀ t, Z t ω = stochasticExp I X t ω) ∧
      ∀ᵐ ω ∂P, ∀ t, Z t ω = 1 + I (leftProcess Z) t ω) ∧
    ∀ Z : ℝ≥0 → Ω → ℝ, StronglyAdapted 𝓕 Z → (∀ ω, IsCadlag (Z · ω)) →
      (∀ᵐ ω ∂P, ∀ t, Z t ω = Z 0 ω + I (leftProcess Z) t ω) →
      ∀ᵐ ω ∂P, ∀ t, Z t ω = Z 0 ω * stochasticExp I X t ω := by
  -- the continuous part of the quadratic variation
  obtain ⟨C, hC, hCe⟩ := exists_isFiniteVariationProcess_covariationContinuousPart hI hI hX hXc hX
    hXc
  have hM := hC.toIsCadlagFiniteVariation.isIntegralOperator (P := P)
  set M := hC.toIsCadlagFiniteVariation.stieltjesOperator
  -- the process of the jumps `(1 + ΔX) e^{-ΔX} - 1`, and the product
  set d : ℝ≥0 → Ω → ℝ := fun s ω ↦ X s ω - leftProcess X (s, ω) with hd
  set w : ℝ≥0 → Ω → ℝ := fun s ω ↦ (1 + d s ω) * Real.exp (-d s ω) - 1 with hw
  obtain ⟨A, hA, hAs⟩ := exists_isCadlagFiniteVariation_jumpSum
    (g := fun x ↦ (1 + x) * Real.exp (-x) - 1) hI hX hXc
    (((measurable_id.const_add 1).mul measurable_neg.exp).sub_const 1)
    isBigO_one_add_mul_exp_neg_sub_one
  have hAw : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, HasSum (fun s : Ioc 0 t ↦ w s ω) (A t ω - A 0 ω) :=
    hAs.mono fun ω h t ↦ by simpa only [hA.zero, sub_zero] using h t
  have hJA := hA.isIntegralOperator (P := P)
  set JA := hA.stieltjesOperator
  obtain ⟨V, hV, hVc, hVe⟩ := exists_jumpProd hI hX hXc
  have hV0 : ∀ᵐ ω ∂P, V 0 ω = 1 := hVe.mono fun ω h ↦ by
    have : IsEmpty (Ioc (0 : ℝ≥0) 0) := by simp
    rw [h 0, tprod_empty]
  have hiff {D : ℝ≥0 → Ω → ℝ} (hD : StronglyAdapted 𝓕 D) (hDc : ∀ ω, IsCadlag (D · ω)) :
      ∀ᵐ ω ∂P, (∀ t, D t ω = D 0 ω + JA (leftProcess D) t ω) ↔
        ∀ t, D t ω = D 0 ω * V t ω := by
    filter_upwards [hVe, hAw, hJA.ae_hasSum_of_hasSum hAw (stronglyMeasurable_leftProcess hD hDc)
      (isLocallyBounded_leftProcess hD hDc)] with ω h1 h2 h3
    have h4 := eq_mul_tprod_iff (w := (w · ω)) (fun t ↦ (h2 t).summable) (hDc ω)
    have h5 (t : ℝ≥0) : ∏' s : Ioc 0 t, (1 + w s ω) = V t ω := by
      rw [h1 t]
      exact tprod_congr fun s ↦ add_sub_cancel _ _
    have h6 (t : ℝ≥0) : ∑' s : Ioc 0 t, leftLim (D · ω) s * w s ω = JA (leftProcess D) t ω :=
      (h3 t).tsum_eq
    simpa only [h5, h6] using h4
  refine ⟨?_, fun D hD hDc hDe ↦ ?_⟩
  · -- multiply `V` by `exp (X - X₀ - C / 2)`
    obtain ⟨B, hB, hBs⟩ := exists_isCadlagFiniteVariation_jumpSum
      (g := fun x ↦ Real.exp (1 * x) - 1 - 1 * x) hI hX hXc
      ((((measurable_const_mul (1 : ℝ)).exp).sub_const 1).sub (measurable_const_mul 1))
      (isBigO_exp_mul_sub 1)
    have hBw : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, HasSum (fun s : Ioc 0 t ↦ Real.exp (1 * d s ω) - 1 - 1 * d s ω)
        (B t ω - B 0 ω) := hBs.mono fun ω h t ↦ by simpa only [hB.zero, sub_zero] using h t
    have hJ := hB.isIntegralOperator (P := P)
    set J := hB.stieltjesOperator
    set N : ℝ≥0 → Ω → ℝ := fun t ω ↦ Real.exp (1 * (X t ω - X 0 ω - C t ω / 2)) with hNdef
    obtain ⟨hN, hNc, hNe⟩ := exp_mul_ae_eq_add_integral 1 hI hX hXc hC hCe hM hJ hBw hNdef
    have hN0 (ω : Ω) : N 0 ω = 1 := by simp [hNdef, hC.zero]
    have hXB : StronglyAdapted 𝓕 (X + B) := hX.add hB.adapted
    have hXBc (ω : Ω) : IsCadlag ((X + B) · ω) := (hXc ω).add (hB.cadlag ω)
    obtain ⟨L, hL⟩ := exists_isIntegralOperator_covariation (hI.add hJ) hJA hXB hXBc hA.adapted
      hA.cadlag
    -- the driving process of the product has the increments of `X`
    have hT := (((hI.add hJ).add hJA).add hL).iff_of_sub_zero (Y := X) |>.2 <| by
      filter_upwards [hAw, hBw, ae_hasSum_covariation_of_hasSum hJA (hI.add hJ) hA.adapted hA.cadlag
        hXB hXBc hAw] with ω h1 h2 h3
      have h4 (t : ℝ≥0) : covariation (fun H ↦ I H + J H) JA (X + B) A t ω
          = -(A t ω - A 0 ω) - (B t ω - B 0 ω) := by
        have h5 := ((h1 t).add (h2 t)).add (h3 t)
        rw [covariation_comm]
        have h6 : HasSum (fun _ : Ioc 0 t ↦ (0 : ℝ)) (A t ω - A 0 ω + (B t ω - B 0 ω)
            + covariation JA (fun H ↦ I H + J H) A (X + B) t ω) := h5.congr_fun fun s ↦ by
          have h7 := sub_leftLim_of_hasSum (w := fun s ↦ Real.exp (1 * d s ω) - 1 - 1 * d s ω)
            h2 s.2.1
          have h8 : leftProcess (X + B) (s, ω) = leftProcess X (s, ω) + leftLim (B · ω) s := by
            have := leftLim_add_mul (hXc ω) (hB.cadlag ω) 1 s
            simp only [one_mul] at this
            exact this
          have h9 : Real.exp (d s ω) * Real.exp (-d s ω) = 1 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          rw [h8, Pi.add_apply, Pi.add_apply, show X s ω + B s ω - (leftProcess X (s, ω)
            + leftLim (B · ω) s) = d s ω + (B s ω - leftLim (B · ω) s) by simp only [hd]; ring, h7]
          simp only [hw, one_mul]
          linear_combination -(1 + d s ω) * h9
        linear_combination h6.unique hasSum_zero
      intro t
      simp only [Pi.add_apply]
      rw [h4 t, h4 0]
      ring
    have hNV : StronglyAdapted 𝓕 (N * V) := hN.mul hV
    have hNVc (ω : Ω) : IsCadlag ((N * V) · ω) := (hNc ω).mul (hVc ω)
    refine ⟨N * V, hNV, hNVc, ?_, ?_⟩
    · filter_upwards [hVe, hCe] with ω h1 h2 t
      rw [Pi.mul_apply, Pi.mul_apply, h1, stochasticExp, h2 t, hNdef]
      simp only [one_mul]
    · filter_upwards [mul_ae_eq_add_integral (hI.add hJ) hJA hL hXB hXBc hA.adapted hA.cadlag hN hNc
          hV hVc (hNe.mono fun ω h t ↦ by
            rw [h t, hN0]
            simp only [Pi.add_apply]
            ring) ((hiff hV hVc).mp (hV0.mono fun ω h1 h2 ↦ h2.2 fun t ↦ by rw [h1, one_mul])),
        hT.ae_eq hI (stronglyMeasurable_leftProcess hNV hNVc)
          (isLocallyBounded_leftProcess hNV hNVc), hV0] with ω h1 h2 h3 t
      rw [← h2 t, Pi.mul_apply, Pi.mul_apply, h1 t, hN0, h3, one_mul]
      simp only [Pi.add_apply]
  · -- multiply the solution by `exp (-(X - X₀ - C / 2))`
    obtain ⟨B, hB, hBs⟩ := exists_isCadlagFiniteVariation_jumpSum
      (g := fun x ↦ Real.exp (-1 * x) - 1 - -1 * x) hI hX hXc
      ((((measurable_const_mul (-1 : ℝ)).exp).sub_const 1).sub (measurable_const_mul (-1)))
      (isBigO_exp_mul_sub (-1))
    have hBw : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        HasSum (fun s : Ioc 0 t ↦ Real.exp (-1 * d s ω) - 1 - -1 * d s ω) (B t ω - B 0 ω) :=
      hBs.mono fun ω h t ↦ by simpa only [hB.zero, sub_zero] using h t
    have hJ := hB.isIntegralOperator (P := P)
    set J := hB.stieltjesOperator
    set N : ℝ≥0 → Ω → ℝ := fun t ω ↦ Real.exp (-1 * (X t ω - X 0 ω - C t ω / 2)) with hNdef
    obtain ⟨hN, hNc, hNe⟩ := exp_mul_ae_eq_add_integral (-1) hI hX hXc hC hCe hM hJ hBw hNdef
    have hN0 (ω : Ω) : N 0 ω = 1 := by simp [hNdef, hC.zero]
    obtain ⟨K, hK, hKe, hY, hYc, hXY⟩ := ae_hasSum_add_covariation
      (g := fun x ↦ Real.exp (-1 * x) - 1 - -1 * x) hI hX hXc hC hCe hM hB hJ hBw
    obtain ⟨L, hL⟩ := exists_isIntegralOperator_covariation hI hK hX hXc hY hYc
    -- the driving process of the product has the increments of `A`
    have hT := ((hI.add hK).add hL).iff_of_sub_zero (Y := A) |>.2 <| by
      filter_upwards [hAs, hXY] with ω h1 h2 t
      have h3 (t : ℝ≥0) := (h2 t).unique ((h1 t).congr_fun fun s ↦ by
        rw [neg_one_mul]
        ring)
      linear_combination h3 t - h3 0
    have hDN : StronglyAdapted 𝓕 (D * N) := hD.mul hN
    have hDNc (ω : Ω) : IsCadlag ((D * N) · ω) := (hDc ω).mul (hNc ω)
    filter_upwards [hiff hDN hDNc, mul_ae_eq_add_integral hI hK hL hX hXc hY hYc hD hDc hN hNc hDe
        (hNe.mono fun ω h t ↦ by
          rw [h t, hN0, hKe]
          ring),
      hT.ae_eq hJA (stronglyMeasurable_leftProcess hDN hDNc)
        (isLocallyBounded_leftProcess hDN hDNc), hVe, hCe] with ω h1 h2 h3 h4 h5 t
    have h6 := h1.1 (fun t ↦ by
      rw [← h3 t]
      exact h2 t) t
    simp only [Pi.mul_apply, hN0, mul_one] at h6
    have h7 : N t ω * Real.exp (X t ω - X 0 ω - C t ω / 2) = 1 := by
      rw [hNdef, ← Real.exp_add, neg_one_mul, neg_add_cancel, Real.exp_zero]
    rw [stochasticExp, ← h4, h5 t]
    linear_combination Real.exp (X t ω - X 0 ω - C t ω / 2) * h6 - D t ω * h7

section Equation

variable [IsFiniteMeasure P] [𝓕.IsComplete P]

/-- **The stochastic exponential solves `Z = 1 + ∫ Z₋ dX`.** Let the measure be finite and the
filtration complete, and let `X` be adapted and càdlàg with an integral operator `I`. There is an
adapted càdlàg process `Z` with `Z = 1 + ∫ Z₋ dX`, and it is indistinguishable from `ℰ(X)`. The
jumps of `X` are arbitrary. -/
theorem exists_eq_stochasticExp (hI : IsIntegralOperator 𝓕 P X I) (hX : StronglyAdapted 𝓕 X)
    (hXc : ∀ ω, IsCadlag (X · ω)) :
    ∃ Z : ℝ≥0 → Ω → ℝ, StronglyAdapted 𝓕 Z ∧ (∀ ω, IsCadlag (Z · ω)) ∧
      (∀ᵐ ω ∂P, ∀ t, Z t ω = stochasticExp I X t ω) ∧
      ∀ᵐ ω ∂P, ∀ t, Z t ω = 1 + I (leftProcess Z) t ω :=
  (exists_solution_and_unique hI hX hXc).1

omit [IsFiniteMeasure P] [𝓕.IsComplete P] in
/-- The starting value of a solution. -/
private lemma zero_ae_eq_of_ae_eq_add_integral {a : Ω → ℝ} (hI : IsIntegralOperator 𝓕 P X I)
    (hZ : StronglyAdapted 𝓕 Z) (hZc : ∀ ω, IsCadlag (Z · ω))
    (h : ∀ᵐ ω ∂P, ∀ t, Z t ω = a ω + I (leftProcess Z) t ω) : ∀ᵐ ω ∂P, Z 0 ω = a ω := by
  filter_upwards [h, hI.zero_ae_eq (stronglyMeasurable_leftProcess hZ hZc)
    (isLocallyBounded_leftProcess hZ hZc)] with ω h1 h2
  rw [h1, h2, add_zero]

/-- The stochastic exponential starts from `1`, almost surely. -/
theorem stochasticExp_zero_ae_eq (hI : IsIntegralOperator 𝓕 P X I) (hX : StronglyAdapted 𝓕 X)
    (hXc : ∀ ω, IsCadlag (X · ω)) : ∀ᵐ ω ∂P, stochasticExp I X 0 ω = 1 := by
  obtain ⟨Z, hZ, hZc, h1, h2⟩ := exists_eq_stochasticExp hI hX hXc
  filter_upwards [h1, zero_ae_eq_of_ae_eq_add_integral hI hZ hZc h2] with ω h1 h2
  rw [← h1 0, h2]

omit [IsFiniteMeasure P] in
/-- Two indistinguishable adapted càdlàg processes have the same integral of their left limits. -/
theorem IsIntegralOperator.leftProcess_ae_eq (hI : IsIntegralOperator 𝓕 P X I)
    (hZ : StronglyAdapted 𝓕 Z) (hZc : ∀ ω, IsCadlag (Z · ω)) (hW : StronglyAdapted 𝓕 W)
    (hWc : ∀ ω, IsCadlag (W · ω)) (h : ∀ᵐ ω ∂P, ∀ t, Z t ω = W t ω) :
    ∀ᵐ ω ∂P, ∀ t, I (leftProcess Z) t ω = I (leftProcess W) t ω :=
  (hI.ae_eq_of_ae_eqOn ((isLocalizingSequence_const_top 𝓕 P).isStoppingTime 0)
    (stronglyMeasurable_leftProcess hZ hZc) (isLocallyBounded_leftProcess hZ hZc)
    (stronglyMeasurable_leftProcess hW hWc) (isLocallyBounded_leftProcess hW hWc)
    (h.mono fun _ h t _ _ ↦ leftProcess_congr h t)).mono fun _ h t ↦ h t le_top

/-- **All solutions of `Z = Z₀ + ∫ Z₋ dX`.** Let the measure be finite and the filtration complete,
and let `X` be adapted and càdlàg with an integral operator. An adapted càdlàg process `Z` solves
the equation if and only if `Z = Z₀ ℰ(X)` up to indistinguishability. The jumps of `X` are
arbitrary. In particular a solution is determined by its starting value. -/
theorem eq_add_integral_iff_eq_mul_stochasticExp (hI : IsIntegralOperator 𝓕 P X I)
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω)) (hZ : StronglyAdapted 𝓕 Z)
    (hZc : ∀ ω, IsCadlag (Z · ω)) :
    (∀ᵐ ω ∂P, ∀ t, Z t ω = Z 0 ω + I (leftProcess Z) t ω) ↔
      ∀ᵐ ω ∂P, ∀ t, Z t ω = Z 0 ω * stochasticExp I X t ω := by
  refine ⟨(exists_solution_and_unique hI hX hXc).2 Z hZ hZc, fun h ↦ ?_⟩
  obtain ⟨E, hE, hEc, hE1, hE2⟩ := exists_eq_stochasticExp hI hX hXc
  -- the starting value, as a process which is constant in time
  set W : ℝ≥0 → Ω → ℝ := fun _ ω ↦ Z 0 ω
  have hW : StronglyAdapted 𝓕 W := fun t ↦ (hZ 0).mono (𝓕.mono zero_le)
  have hWc (ω : Ω) : IsCadlag (W · ω) := IsCadlag.const
  have hO : IsIntegralOperator 𝓕 P W fun H ↦ (0 : ℝ) • I H :=
    (hI.const_smul 0).iff_of_sub_zero.2 (.of_forall fun ω t ↦ by simp [W])
  have h0 : ∀ᵐ ω ∂P, ∀ t, covariation I (fun H ↦ (0 : ℝ) • I H) X W t ω = 0 := by
    rw [covariation_comm]
    exact covariation_ae_eq_zero hO hI hW hWc (.of_forall fun ω ↦
      (monotone_const.monotoneOn _).locallyBoundedVariationOn) hX hXc
      (.of_forall fun ω t ↦ .inl continuousAt_const)
  have hL : IsIntegralOperator 𝓕 P (covariation I (fun H ↦ (0 : ℝ) • I H) X W)
      fun H ↦ (0 : ℝ) • I H :=
    hO.iff_of_sub_zero.2 (h0.mono fun ω h t ↦ by rw [h, h]; simp [W])
  have hE0 := zero_ae_eq_of_ae_eq_add_integral hI hE hEc hE2
  filter_upwards [h, hE1, hE0, mul_ae_eq_add_integral hI hO hL hX hXc hW hWc hE hEc hW hWc
      (by filter_upwards [hE2, hE0] with ω h1 h2 t; rw [h1 t, h2])
      (.of_forall fun ω t ↦ by simp [W]),
    hI.leftProcess_ae_eq hZ hZc (hE.mul hW) (fun ω ↦ (hEc ω).mul (hWc ω)) (by
      filter_upwards [h, hE1] with ω h1 h2 t
      rw [Pi.mul_apply, Pi.mul_apply, h2, h1 t, mul_comm])] with ω h1 h2 h3 h4 h5 t
  have h6 := h4 t
  simp only [Pi.smul_apply, zero_smul, add_zero, h3, one_mul] at h6
  rw [h5, h1 t, ← h2, mul_comm]
  exact h6

/-- The stochastic exponential depends only on the increments of `X`, up to indistinguishability,
and not on the choice of the integral operator. -/
theorem stochasticExp_ae_eq_of_sub_zero (hI : IsIntegralOperator 𝓕 P X I)
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω)) (hI' : IsIntegralOperator 𝓕 P X' I')
    (hX' : StronglyAdapted 𝓕 X') (hXc' : ∀ ω, IsCadlag (X' · ω))
    (h : ∀ᵐ ω ∂P, ∀ t, X t ω - X 0 ω = X' t ω - X' 0 ω) :
    ∀ᵐ ω ∂P, ∀ t, stochasticExp I X t ω = stochasticExp I' X' t ω := by
  obtain ⟨E, hE, hEc, hE1, hE2⟩ := exists_eq_stochasticExp hI hX hXc
  have hEs := stronglyMeasurable_leftProcess hE hEc
  have hEb := isLocallyBounded_leftProcess (P := P) hE hEc
  have hE0 := zero_ae_eq_of_ae_eq_add_integral hI hE hEc hE2
  have h1 := (eq_add_integral_iff_eq_mul_stochasticExp hI' hX' hXc' hE hEc).1 (by
    filter_upwards [hE2, hE0, (hI.iff_of_sub_zero.2 h).ae_eq hI' hEs hEb] with ω h1 h2 h3 t
    rw [h1 t, h2, h3])
  filter_upwards [hE1, hE0, h1] with ω h1 h2 h3 t
  rw [← h1, h3, h2, one_mul]

/-- **Yor's formula**: `ℰ(X) ℰ(Y) = ℰ(X + Y + [X, Y])`. Let the measure be finite and the filtration
complete, and let `X` and `Y` be adapted and càdlàg with integral operators. Here `K` is any
integral operator for `X + Y + [X, Y]`; there is one by `exists_isIntegralOperator_covariation`. -/
theorem stochasticExp_mul_ae_eq (hI : IsIntegralOperator 𝓕 P X I) (hJ : IsIntegralOperator 𝓕 P Y J)
    (hK : IsIntegralOperator 𝓕 P (X + Y + covariation I J X Y) K) (hX : StronglyAdapted 𝓕 X)
    (hXc : ∀ ω, IsCadlag (X · ω)) (hY : StronglyAdapted 𝓕 Y) (hYc : ∀ ω, IsCadlag (Y · ω)) :
    ∀ᵐ ω ∂P, ∀ t, stochasticExp I X t ω * stochasticExp J Y t ω
      = stochasticExp K (X + Y + covariation I J X Y) t ω := by
  obtain ⟨L, hL⟩ := exists_isIntegralOperator_covariation hI hJ hX hXc hY hYc
  obtain ⟨Z, hZ, hZc, hZ1, hZ2⟩ := exists_eq_stochasticExp hI hX hXc
  obtain ⟨W, hW, hWc, hW1, hW2⟩ := exists_eq_stochasticExp hJ hY hYc
  have hZ0 := zero_ae_eq_of_ae_eq_add_integral hI hZ hZc hZ2
  have hW0 := zero_ae_eq_of_ae_eq_add_integral hJ hW hWc hW2
  have hZW : StronglyAdapted 𝓕 (Z * W) := hZ.mul hW
  have hZWc (ω : Ω) : IsCadlag ((Z * W) · ω) := (hZc ω).mul (hWc ω)
  have h1 := mul_ae_eq_add_integral hI hJ hL hX hXc hY hYc hZ hZc hW hWc
    (by filter_upwards [hZ2, hZ0] with ω h1 h2 t; rw [h1 t, h2])
    (by filter_upwards [hW2, hW0] with ω h1 h2 t; rw [h1 t, h2])
  have h2 := (eq_add_integral_iff_eq_mul_stochasticExp hK
    ((hX.add hY).add (stronglyAdapted_covariation hI hJ hX hXc hY hYc))
    (fun ω ↦ ((hXc ω).add (hYc ω)).add (isCadlag_covariation hI hJ hX hXc hY hYc ω)) hZW hZWc).1 (by
      filter_upwards [h1, ((hI.add hJ).add hL).ae_eq hK (stronglyMeasurable_leftProcess hZW hZWc)
        (isLocallyBounded_leftProcess hZW hZWc)] with ω h1 h2 t
      rw [← h2]
      exact h1 t)
  filter_upwards [h2, hZ1, hW1, hZ0, hW0] with ω h1 h2 h3 h4 h5 t
  have h6 := h1 t
  simp only [Pi.mul_apply, h4, h5, one_mul, h2, h3] at h6
  exact h6

/-! ### Zeros and sign -/

/-- The stochastic exponential is adapted, because the filtration is complete. -/
theorem stronglyAdapted_stochasticExp (hI : IsIntegralOperator 𝓕 P X I) (hX : StronglyAdapted 𝓕 X)
    (hXc : ∀ ω, IsCadlag (X · ω)) : StronglyAdapted 𝓕 (stochasticExp I X) := by
  obtain ⟨Z, hZ, -, h, -⟩ := exists_eq_stochasticExp hI hX hXc
  refine fun t ↦ ?_
  let : MeasurableSpace Ω := 𝓕 t
  refine Measurable.stronglyMeasurable fun S hS ↦ ?_
  have h1 : stochasticExp I X t =ᵐ[P] Z t := h.mono fun ω h ↦ (h t).symm
  exact Filtration.IsComplete.measurableSet_of_ae_eq ((hZ t).measurable hS) (h1.preimage S)

/-- Almost all paths of the stochastic exponential are càdlàg. -/
theorem ae_isCadlag_stochasticExp (hI : IsIntegralOperator 𝓕 P X I) (hX : StronglyAdapted 𝓕 X)
    (hXc : ∀ ω, IsCadlag (X · ω)) : ∀ᵐ ω ∂P, IsCadlag (stochasticExp I X · ω) := by
  obtain ⟨Z, -, hZc, h, -⟩ := exists_eq_stochasticExp hI hX hXc
  exact h.mono fun ω h ↦ (funext h : (Z · ω) = _) ▸ hZc ω

/-- The left limits of the stochastic exponential. -/
theorem ae_leftProcess_stochasticExp (hI : IsIntegralOperator 𝓕 P X I) (hX : StronglyAdapted 𝓕 X)
    (hXc : ∀ ω, IsCadlag (X · ω)) : ∀ᵐ ω ∂P, ∀ t, leftProcess (stochasticExp I X) (t, ω)
      = Real.exp (leftProcess X (t, ω) - X 0 ω - covariationContinuousPart I I X X t ω / 2)
        * ∏' s : Ioo 0 t, (1 + (X s ω - leftProcess X (s, ω)))
          * Real.exp (-(X s ω - leftProcess X (s, ω))) := by
  obtain ⟨C, hC, hCe⟩ := exists_isFiniteVariationProcess_covariationContinuousPart hI hI hX hXc hX
    hXc
  filter_upwards [hCe, ae_summable_jump hI hX hXc isBigO_one_add_mul_exp_neg_sub_one] with ω h1 h2 t
  obtain ⟨h3, -, h4, -⟩ := tprod_one_add_Ioc (w := fun s ↦ (1 + (X s ω - leftProcess X (s, ω)))
    * Real.exp (-(X s ω - leftProcess X (s, ω))) - 1) h2
  simp only [add_sub_cancel] at h3 h4
  rw [← h4 t, leftProcess]
  simp only [stochasticExp, h1]
  rcases eq_or_neBot (𝓝[<] t) with h | h
  · simp only [leftProcess, leftLim_eq_of_eq_bot _ h]
  · exact leftLim_eq_of_tendsto ((Real.continuous_exp.tendsto _ |>.comp
      ((((hXc ω).tendsto_nhdsLT_leftLim t).sub_const _).sub
        (((hC.continuous ω).tendsto t).mono_left nhdsWithin_le_nhds |>.div_const 2))).mul
      (h3.tendsto_nhdsLT_leftLim t))

/-- **The jumps of the stochastic exponential**: `ℰ(X)_t = ℰ(X)_{t-} (1 + ΔX_t)`. -/
theorem ae_stochasticExp_eq_leftProcess_mul (hI : IsIntegralOperator 𝓕 P X I)
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω)) : ∀ᵐ ω ∂P, ∀ t,
      stochasticExp I X t ω
        = leftProcess (stochasticExp I X) (t, ω) * (1 + (X t ω - leftProcess X (t, ω))) := by
  obtain ⟨Z, hZ, hZc, h1, h2⟩ := exists_eq_stochasticExp hI hX hXc
  have hZs := stronglyMeasurable_leftProcess hZ hZc
  have hZb := isLocallyBounded_leftProcess (P := P) hZ hZc
  filter_upwards [h1, h2, hI.jump_ae_eq hZs hZb] with ω h1 h2 h3 t
  have h4 : leftProcess Z (t, ω) = 1 + leftLim (I (leftProcess Z) · ω) t := by
    have := leftLim_add_mul (IsCadlag.const (c := (1 : ℝ))) (hI.cadlag _ hZs hZb ω) 1 t
    rw [leftProcess, show (Z · ω) = _ from funext h2]
    simpa only [one_mul, leftLim_fun_const] using this
  have h5 := h3 t
  rw [← leftProcess_congr h1, ← h1 t, h2 t]
  simp only [leftProcess] at h4 h5 ⊢
  linear_combination h5 - h4

/-- **The zeros of the stochastic exponential.** It is `0` from the first jump `ΔX = -1` on, and
nowhere else. The left limits vanish only after that time. -/
theorem ae_stochasticExp_ne_zero_iff (hI : IsIntegralOperator 𝓕 P X I) (hX : StronglyAdapted 𝓕 X)
    (hXc : ∀ ω, IsCadlag (X · ω)) : ∀ᵐ ω ∂P, ∀ t,
      (stochasticExp I X t ω ≠ 0 ↔ ∀ s ∈ Ioc 0 t, X s ω - leftProcess X (s, ω) ≠ -1) ∧
      (leftProcess (stochasticExp I X) (t, ω) ≠ 0 ↔
        ∀ s ∈ Ioo 0 t, X s ω - leftProcess X (s, ω) ≠ -1) := by
  filter_upwards [ae_leftProcess_stochasticExp hI hX hXc,
    ae_tsum_sq_jump_le_covariation_self hI hX hXc] with ω h1 h2 t
  have h3 := tprod_one_add_mul_exp_neg_ne_zero_iff
    (x := fun s : Ioc 0 t ↦ X s ω - leftProcess X (s, ω)) (h2 t).1
  have h4 := tprod_one_add_mul_exp_neg_ne_zero_iff
    (x := fun s : Ioo 0 t ↦ X s ω - leftProcess X (s, ω))
    (summable_Ioo (w := fun s ↦ (X s ω - leftProcess X (s, ω)) ^ 2) (h2 t).1)
  rw [h1, stochasticExp, mul_ne_zero_iff, mul_ne_zero_iff, h3, h4]
  simp only [Subtype.forall, ne_eq, Real.exp_ne_zero, not_false_eq_true, true_and, and_self]

/-- **The sign of the stochastic exponential**: all values are positive if and only if all jumps of
`X` are greater than `-1`. In this case the left limits are positive as well. -/
theorem ae_stochasticExp_pos_iff (hI : IsIntegralOperator 𝓕 P X I) (hX : StronglyAdapted 𝓕 X)
    (hXc : ∀ ω, IsCadlag (X · ω)) : ∀ᵐ ω ∂P,
      ((∀ t, 0 < stochasticExp I X t ω) ↔ ∀ t, -1 < X t ω - leftProcess X (t, ω)) ∧
      ((∀ t, -1 < X t ω - leftProcess X (t, ω)) →
        ∀ t, 0 < leftProcess (stochasticExp I X) (t, ω)) := by
  filter_upwards [ae_leftProcess_stochasticExp hI hX hXc, ae_isCadlag_stochasticExp hI hX hXc,
    ae_stochasticExp_eq_leftProcess_mul hI hX hXc,
    ae_tsum_sq_jump_le_covariation_self hI hX hXc] with ω h1 h2 h3 h4
  refine ⟨⟨fun h t ↦ ?_, fun h t ↦ mul_pos (Real.exp_pos _) (tprod_one_add_mul_exp_neg_pos
      (x := fun s : Ioc 0 t ↦ X s ω - leftProcess X (s, ω)) (h4 t).1 fun s ↦ h s)⟩, fun h t ↦ ?_⟩
  · have h5 : 0 ≤ leftProcess (stochasticExp I X) (t, ω) := by
      rcases eq_or_neBot (𝓝[<] t) with h0 | h0
      · rw [leftProcess, leftLim_eq_of_eq_bot _ h0]
        exact (h t).le
      · exact ge_of_tendsto' (h2.tendsto_nhdsLT_leftLim t) fun s ↦ (h s).le
    have h6 := h3 t ▸ h t
    linarith [(pos_iff_pos_of_mul_pos h6).1 (h5.lt_of_ne' (left_ne_zero_of_mul h6.ne'))]
  · rw [h1]
    exact mul_pos (Real.exp_pos _) (tprod_one_add_mul_exp_neg_pos
      (x := fun s : Ioo 0 t ↦ X s ω - leftProcess X (s, ω))
      (summable_Ioo (w := fun s ↦ (X s ω - leftProcess X (s, ω)) ^ 2) (h4 t).1) fun s ↦ h s)

/-! ### The inverse -/

/-- The stochastic exponential of a process which is constant in time is `1`. -/
theorem stochasticExp_ae_eq_one (hI : IsIntegralOperator 𝓕 P X I) (hX : StronglyAdapted 𝓕 X)
    (hXc : ∀ ω, IsCadlag (X · ω)) (h : ∀ᵐ ω ∂P, ∀ t, X t ω = X 0 ω) :
    ∀ᵐ ω ∂P, ∀ t, stochasticExp I X t ω = 1 := by
  have h1 : leftProcess (1 : ℝ≥0 → Ω → ℝ) = 1 := funext fun z ↦ leftLim_fun_const 1 z.1
  have h2 := (eq_add_integral_iff_eq_mul_stochasticExp hI hX hXc (Z := 1)
    (fun t ↦ stronglyMeasurable_const) fun ω ↦ IsCadlag.const).1 (by
      filter_upwards [hI.one_ae_eq, h] with ω h2 h3 t
      rw [h1, h2, h3 t, sub_self, add_zero]
      rfl)
  filter_upwards [h2] with ω h2 t
  simpa using (h2 t).symm

/-- **The inverse of a stochastic exponential** is one. Let the measure be finite and the filtration
complete, and let `X` be adapted and càdlàg with an integral operator. If almost surely no jump of
`X` is `-1`, then `1 / ℰ(X) = ℰ(Y)` for `Y = -X + [X, X]ᶜ + ∑ (ΔX)² / (1 + ΔX)`. The process `Y`
starts from `-X₀`. -/
theorem exists_stochasticExp_mul_eq_one (hI : IsIntegralOperator 𝓕 P X I)
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω))
    (h : ∀ᵐ ω ∂P, ∀ t, X t ω - leftProcess X (t, ω) ≠ -1) :
    ∃ Y J, IsIntegralOperator 𝓕 P Y J ∧ StronglyAdapted 𝓕 Y ∧ (∀ ω, IsCadlag (Y · ω)) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, Y t ω = -X t ω + covariationContinuousPart I I X X t ω
        + ∑' s : Ioc 0 t, (X s ω - leftProcess X (s, ω)) ^ 2
          / (1 + (X s ω - leftProcess X (s, ω)))) ∧
      ∀ᵐ ω ∂P, ∀ t, stochasticExp I X t ω * stochasticExp J Y t ω = 1 := by
  obtain ⟨C, hC, hCe⟩ := exists_isFiniteVariationProcess_covariationContinuousPart hI hI hX hXc hX
    hXc
  obtain ⟨B, hB, hBs⟩ := exists_isCadlagFiniteVariation_jumpSum (g := fun x ↦ x ^ 2 / (1 + x))
    hI hX hXc ((measurable_id.pow_const 2).div (measurable_id.const_add 1)) isBigO_sq_div_one_add
  obtain ⟨K, hK, -, hY, hYc, hXY⟩ := ae_hasSum_add_covariation (g := fun x ↦ x ^ 2 / (1 + x))
    hI hX hXc hC hCe hC.toIsCadlagFiniteVariation.isIntegralOperator hB hB.isIntegralOperator
    (hBs.mono fun ω h t ↦ by simpa only [hB.zero, sub_zero] using h t)
  obtain ⟨L, hL⟩ := exists_isIntegralOperator_covariation hI hK hX hXc hY hYc
  refine ⟨_, K, hK, hY, hYc, ?_, ?_⟩
  · filter_upwards [hCe, hBs] with ω h1 h2 t
    rw [h1, (h2 t).tsum_eq]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · filter_upwards [stochasticExp_mul_ae_eq hI hK ((hI.add hK).add hL) hX hXc hY hYc,
      stochasticExp_ae_eq_one ((hI.add hK).add hL)
        ((hX.add hY).add (stronglyAdapted_covariation hI hK hX hXc hY hYc))
        (fun ω ↦ ((hXc ω).add (hYc ω)).add (isCadlag_covariation hI hK hX hXc hY hYc ω)) (by
          filter_upwards [hXY, h] with ω h1 h2 t
          have h3 (t : ℝ≥0) := (h1 t).unique (hasSum_zero.congr_fun fun s ↦ by
            have h4 : 1 + (X s ω - leftProcess X (s, ω)) ≠ 0 := fun h ↦ h2 s (by linarith)
            field_simp
            ring)
          linear_combination h3 t - h3 0)] with ω h1 h2 t
    rw [h1, h2]

/-- **A stopped exponential is the exponential of the stopped process.** If `Z = Z₀ ℰ(X)` and `σ`
is a stopping time, then `Z^σ = Z₀ ℰ(X^σ)`. -/
theorem stoppedProcess_eq_mul_stochasticExp
    (hI : IsIntegralOperator 𝓕 P X I) (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω))
    (hZ : StronglyAdapted 𝓕 Z) (hZc : ∀ ω, IsCadlag (Z · ω))
    (h : ∀ᵐ ω ∂P, ∀ t, Z t ω = Z 0 ω * stochasticExp I X t ω) {σ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime 𝓕 σ) :
    ∀ᵐ ω ∂P, ∀ t, stoppedProcess Z σ t ω = stoppedProcess Z σ 0 ω
      * stochasticExp (fun H ↦ stoppedProcess (I H) σ) (stoppedProcess X σ) t ω := by
  have hZa := stronglyAdapted_stoppedProcess hZ (fun ω ↦ (hZc ω).isRightContinuous) hσ
  have hZc' (ω : Ω) : IsCadlag (stoppedProcess Z σ · ω) := (hZc ω).stoppedProcess σ
  have hXa := stronglyAdapted_stoppedProcess hX (fun ω ↦ (hXc ω).isRightContinuous) hσ
  refine (eq_add_integral_iff_eq_mul_stochasticExp (hI.stopped hσ) hXa
    (fun ω ↦ (hXc ω).stoppedProcess σ) hZa hZc').1 ?_
  filter_upwards [(eq_add_integral_iff_eq_mul_stochasticExp hI hX hXc hZ hZc).2 h,
    hI.ae_eq_of_eqOn hσ (stronglyMeasurable_leftProcess hZa hZc')
      (isLocallyBounded_leftProcess hZa hZc') (stronglyMeasurable_leftProcess hZ hZc)
      (isLocallyBounded_leftProcess hZ hZc) fun ω t h0 ht ↦ leftProcess_stoppedProcess hZc h0 ht]
    with ω h1 h2 t
  have h3 := h2 _ ((coe_untopA_min t (σ ω)).trans_le (min_le_right _ _))
  rw [stoppedProcess_eq_of_le (show ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ σ ω from bot_le)]
  exact (h1 _).trans (congrArg (Z 0 ω + ·) h3.symm)

end Equation

/-! ### The stochastic logarithm

Here the filtration is complete, and `S` is an adapted càdlàg process with an integral operator. -/

/-- The **stochastic logarithm** `∫ dS / S₋` of a process `S`, with an integral operator `I` for
`S`. It is meant for processes with `S ≠ 0` and `S₋ ≠ 0`; then `1 / S₋` is predictable and locally
bounded. Otherwise `1 / 0` is read as `0`, and no property is claimed. -/
noncomputable def stochasticLog (I : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ) (S : ℝ≥0 → Ω → ℝ) :
    ℝ≥0 → Ω → ℝ :=
  I fun z ↦ (leftProcess S z)⁻¹

section Logarithm

variable [𝓕.IsComplete P]

/-- The process `1 / S₋` is predictable. -/
theorem stronglyMeasurable_inv_leftProcess (hS : StronglyAdapted 𝓕 S)
    (hSc : ∀ ω, IsCadlag (S · ω)) :
    StronglyMeasurable[𝓕.predictable] fun z ↦ (leftProcess S z)⁻¹ :=
  let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  (stronglyMeasurable_leftProcess hS hSc).measurable.inv.stronglyMeasurable

/-- If neither the paths of `S` nor their left limits vanish, then `1 / S₋` is locally bounded. -/
theorem isLocallyBounded_inv_leftProcess (hS : StronglyAdapted 𝓕 S) (hSc : ∀ ω, IsCadlag (S · ω))
    (h0 : ∀ᵐ ω ∂P, ∀ t, S t ω ≠ 0 ∧ leftProcess S (t, ω) ≠ 0) :
    IsLocallyBounded 𝓕 P fun z ↦ (leftProcess S z)⁻¹ :=
  isLocallyBounded_comp_leftVector (X := fun _ : Unit ↦ S) (D := {y | y () ≠ 0})
    (fun _ ↦ hS) (fun _ ↦ hSc) h0 (u := fun y ↦ (y ())⁻¹)
    ((continuous_apply ()).continuousOn.inv₀ fun _ hy ↦ hy)

/-- The stochastic logarithm has the integral operator `K ↦ ∫ K / S₋ dS`. -/
theorem isIntegralOperator_stochasticLog (hI : IsIntegralOperator 𝓕 P S I)
    (hS : StronglyAdapted 𝓕 S) (hSc : ∀ ω, IsCadlag (S · ω))
    (h0 : ∀ᵐ ω ∂P, ∀ t, S t ω ≠ 0 ∧ leftProcess S (t, ω) ≠ 0) :
    IsIntegralOperator 𝓕 P (stochasticLog I S) fun K ↦ I (K * fun z ↦ (leftProcess S z)⁻¹) :=
  hI.assoc (stronglyMeasurable_inv_leftProcess hS hSc) (isLocallyBounded_inv_leftProcess hS hSc h0)

/-- The stochastic logarithm is adapted. -/
theorem stronglyAdapted_stochasticLog (hI : IsIntegralOperator 𝓕 P S I)
    (hS : StronglyAdapted 𝓕 S) (hSc : ∀ ω, IsCadlag (S · ω))
    (h0 : ∀ᵐ ω ∂P, ∀ t, S t ω ≠ 0 ∧ leftProcess S (t, ω) ≠ 0) :
    StronglyAdapted 𝓕 (stochasticLog I S) :=
  hI.adapted _ (stronglyMeasurable_inv_leftProcess hS hSc)
    (isLocallyBounded_inv_leftProcess hS hSc h0)

/-- The paths of the stochastic logarithm are càdlàg. -/
theorem isCadlag_stochasticLog (hI : IsIntegralOperator 𝓕 P S I)
    (hS : StronglyAdapted 𝓕 S) (hSc : ∀ ω, IsCadlag (S · ω))
    (h0 : ∀ᵐ ω ∂P, ∀ t, S t ω ≠ 0 ∧ leftProcess S (t, ω) ≠ 0) (ω : Ω) :
    IsCadlag (stochasticLog I S · ω) :=
  hI.cadlag _ (stronglyMeasurable_inv_leftProcess hS hSc)
    (isLocallyBounded_inv_leftProcess hS hSc h0) ω

/-- **The jumps of the stochastic logarithm**: `1 + ΔX_t = S_t / S_{t-}` for `X = ∫ dS / S₋`, if
neither the paths of `S` nor their left limits vanish. So `ΔX ≠ -1`, and `ΔX > -1` if `S` and `S₋`
are positive. -/
theorem one_add_jump_stochasticLog_ae_eq (hI : IsIntegralOperator 𝓕 P S I)
    (hS : StronglyAdapted 𝓕 S) (hSc : ∀ ω, IsCadlag (S · ω))
    (h0 : ∀ᵐ ω ∂P, ∀ t, S t ω ≠ 0 ∧ leftProcess S (t, ω) ≠ 0) : ∀ᵐ ω ∂P, ∀ t,
      1 + (stochasticLog I S t ω - leftProcess (stochasticLog I S) (t, ω))
        = S t ω / leftProcess S (t, ω) := by
  filter_upwards [h0, hI.jump_ae_eq (stronglyMeasurable_inv_leftProcess hS hSc)
    (isLocallyBounded_inv_leftProcess hS hSc h0)] with ω h1 h2 t
  have h3 := (h1 t).2
  have h4 : stochasticLog I S t ω - leftProcess (stochasticLog I S) (t, ω)
      = (leftProcess S (t, ω))⁻¹ * (S t ω - leftProcess S (t, ω)) := h2 t
  rw [h4]
  field_simp
  ring

/-- `∫ (1 / S₋) S₋ dX = X - X₀`. -/
private lemma integral_inv_mul_leftProcess_ae_eq (hJ : IsIntegralOperator 𝓕 P Y J)
    (hS : StronglyAdapted 𝓕 S) (hSc : ∀ ω, IsCadlag (S · ω))
    (h0 : ∀ᵐ ω ∂P, ∀ t, S t ω ≠ 0 ∧ leftProcess S (t, ω) ≠ 0) :
    ∀ᵐ ω ∂P, ∀ t, J ((fun z ↦ (leftProcess S z)⁻¹) * leftProcess S) t ω = Y t ω - Y 0 ω := by
  filter_upwards [hJ.one_ae_eq, hJ.ae_eq_of_ae_eqOn
    ((isLocalizingSequence_const_top 𝓕 P).isStoppingTime 0)
    ((stronglyMeasurable_inv_leftProcess hS hSc).mul (stronglyMeasurable_leftProcess hS hSc))
    ((isLocallyBounded_inv_leftProcess hS hSc h0).mul (isLocallyBounded_leftProcess hS hSc))
    stronglyMeasurable_one (isLocallyBounded_of_bounded (c := 1) (by simp))
    (h0.mono fun ω h t _ _ ↦ inv_mul_cancel₀ (h t).2)] with ω h1 h2 t
  rw [h2 t le_top, h1]

/-- **Every process which does not vanish is a stochastic exponential.** Let the measure be finite
and the filtration complete. Let `S` be adapted and càdlàg with an integral operator, and let almost
surely neither the path nor its left limits vanish. Then `S = S₀ ℰ(X)` for the stochastic logarithm
`X = ∫ dS / S₋`. -/
theorem eq_mul_stochasticExp_stochasticLog [IsFiniteMeasure P] (hI : IsIntegralOperator 𝓕 P S I)
    (hS : StronglyAdapted 𝓕 S) (hSc : ∀ ω, IsCadlag (S · ω))
    (h0 : ∀ᵐ ω ∂P, ∀ t, S t ω ≠ 0 ∧ leftProcess S (t, ω) ≠ 0) : ∀ᵐ ω ∂P, ∀ t,
      S t ω = S 0 ω * stochasticExp (fun K ↦ I (K * fun z ↦ (leftProcess S z)⁻¹))
        (stochasticLog I S) t ω := by
  refine (eq_add_integral_iff_eq_mul_stochasticExp (isIntegralOperator_stochasticLog hI hS hSc h0)
    (stronglyAdapted_stochasticLog hI hS hSc h0) (isCadlag_stochasticLog hI hS hSc h0) hS hSc).1 ?_
  filter_upwards [integral_inv_mul_leftProcess_ae_eq hI hS hSc h0] with ω h t
  rw [mul_comm (leftProcess S), h]
  ring

/-- **The stochastic logarithm inverts the stochastic exponential.** Let `S` be as in
`eq_mul_stochasticExp_stochasticLog`. An adapted càdlàg process `Y` with an integral operator
satisfies `S = S₀ ℰ(Y)` if and only if `Y - Y₀ = ∫ dS / S₋`. -/
theorem eq_mul_stochasticExp_iff_sub_zero_eq_stochasticLog [IsFiniteMeasure P]
    (hI : IsIntegralOperator 𝓕 P S I) (hS : StronglyAdapted 𝓕 S) (hSc : ∀ ω, IsCadlag (S · ω))
    (h0 : ∀ᵐ ω ∂P, ∀ t, S t ω ≠ 0 ∧ leftProcess S (t, ω) ≠ 0) (hJ : IsIntegralOperator 𝓕 P Y J)
    (hY : StronglyAdapted 𝓕 Y) (hYc : ∀ ω, IsCadlag (Y · ω)) :
    (∀ᵐ ω ∂P, ∀ t, S t ω = S 0 ω * stochasticExp J Y t ω) ↔
      ∀ᵐ ω ∂P, ∀ t, Y t ω - Y 0 ω = stochasticLog I S t ω := by
  have hs := stronglyMeasurable_leftProcess hS hSc
  have hb := isLocallyBounded_leftProcess (P := P) hS hSc
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · -- `G ↦ ∫ G S₋ dY` is an integral operator for `S`
    have h1 := (eq_add_integral_iff_eq_mul_stochasticExp hJ hY hYc hS hSc).2 h
    have hK : IsIntegralOperator 𝓕 P S fun G ↦ J (G * leftProcess S) :=
      (hJ.assoc hs hb).iff_of_sub_zero.2 (by
        filter_upwards [h1, hJ.zero_ae_eq hs hb] with ω h1 h2 t
        rw [h1 t, h2]
        ring)
    filter_upwards [integral_inv_mul_leftProcess_ae_eq hJ hS hSc h0,
      hI.ae_eq hK (stronglyMeasurable_inv_leftProcess hS hSc)
        (isLocallyBounded_inv_leftProcess hS hSc h0)] with ω h1 h2 t
    rw [stochasticLog, h2, h1]
  · filter_upwards [eq_mul_stochasticExp_stochasticLog hI hS hSc h0,
      stochasticExp_ae_eq_of_sub_zero hJ hY hYc (isIntegralOperator_stochasticLog hI hS hSc h0)
        (stronglyAdapted_stochasticLog hI hS hSc h0) (isCadlag_stochasticLog hI hS hSc h0) (by
          filter_upwards [h, hI.zero_ae_eq (stronglyMeasurable_inv_leftProcess hS hSc)
            (isLocallyBounded_inv_leftProcess hS hSc h0)] with ω h1 h2 t
          rw [h1, show stochasticLog I S 0 ω = 0 from h2, sub_zero])] with ω h1 h2 t
    rw [h2]
    exact h1 t

end Logarithm

/-! ### Local martingales and continuous processes -/

/-- **The stochastic exponential of a local martingale is a local martingale.** Let the measure be
finite and the filtration complete, and let the local martingale `X` be adapted and càdlàg with an
integral operator. The filtration need not be right-continuous. Every adapted càdlàg process `Z`
which is indistinguishable from `Z₀ ℰ(X)` is a local martingale. The starting value `Z₀` need not be
integrable. -/
theorem isLocalMartingale_of_eq_mul_stochasticExp [IsFiniteMeasure P] [𝓕.IsComplete P]
    (hI : IsIntegralOperator 𝓕 P X I) (hX : StronglyAdapted 𝓕 X)
    (hXc : ∀ ω, IsCadlag (X · ω)) (hXm : IsLocalMartingale X 𝓕 P) (hZ : StronglyAdapted 𝓕 Z)
    (hZc : ∀ ω, IsCadlag (Z · ω)) (h : ∀ᵐ ω ∂P, ∀ t, Z t ω = Z 0 ω * stochasticExp I X t ω) :
    IsLocalMartingale Z 𝓕 P := by
  obtain ⟨E, hE, hEc, hE1, hE2⟩ := exists_eq_stochasticExp hI hX hXc
  have hEs := stronglyMeasurable_leftProcess hE hEc
  have hEb := isLocallyBounded_leftProcess (P := P) hE hEc
  have h1 := (isLocalMartingale_add (Martingale.IsLocalMartingale (martingale_const 𝓕 P (1 : ℝ))
    fun _ ↦ IsCadlag.const) (hI.isLocalMartingale hXm hEs hEb)).mul_of_measurable_bot
    (hZ 0).measurable
  refine isLocalMartingale_congr_ae h1 hZ hZc ?_
  filter_upwards [h, hE1, hE2] with ω h1 h2 h3 t
  rw [h1 t, ← h2, h3 t]

/-- **A stochastic exponential without zeros is a local martingale exactly if its logarithm is.**
Let `Z = Z₀ ℰ(X)`, where neither `Z` nor its left limits vanish. Then `Z` is a local martingale if
and only if `X` is one. For a price `Z` the process `X` is the cumulative return. -/
theorem isLocalMartingale_iff_of_eq_mul_stochasticExp [IsFiniteMeasure P] [𝓕.IsComplete P]
    (hZ : StronglyAdapted 𝓕 Z) (hZc : ∀ ω, IsCadlag (Z · ω))
    (h0 : ∀ᵐ ω ∂P, ∀ t, Z t ω ≠ 0 ∧ leftProcess Z (t, ω) ≠ 0) (hI : IsIntegralOperator 𝓕 P X I)
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω))
    (h : ∀ᵐ ω ∂P, ∀ t, Z t ω = Z 0 ω * stochasticExp I X t ω) :
    IsLocalMartingale Z 𝓕 P ↔ IsLocalMartingale X 𝓕 P := by
  refine ⟨fun hm ↦ ?_, fun hm ↦ isLocalMartingale_of_eq_mul_stochasticExp hI hX hXc hm hZ hZc h⟩
  have hs := stronglyMeasurable_leftProcess hZ hZc
  have hb := isLocallyBounded_leftProcess (P := P) hZ hZc
  have hJ : IsIntegralOperator 𝓕 P Z _ := (hI.assoc hs hb).iff_of_sub_zero.2 (by
    filter_upwards [(eq_add_integral_iff_eq_mul_stochasticExp hI hX hXc hZ hZc).2 h,
      hI.zero_ae_eq hs hb] with ω h1 h2 t
    rw [h2, h1 t]
    ring)
  have h1 := (eq_mul_stochasticExp_iff_sub_zero_eq_stochasticLog hJ hZ hZc h0 hI hX hXc).1 h
  refine isLocalMartingale_congr_ae (isLocalMartingale_add
    (isLocalMartingale_const (P := P) (hX 0)) (hJ.isLocalMartingale hm
      (stronglyMeasurable_inv_leftProcess hZ hZc)
      (isLocallyBounded_inv_leftProcess hZ hZc h0))) hX hXc ?_
  filter_upwards [h1] with ω h1 t
  have := h1 t
  rw [stochasticLog] at this
  linarith

/-- Along a continuous path the stochastic exponential is `exp (X - X₀ - [X, X] / 2)`. -/
theorem stochasticExp_of_continuous {ω : Ω} (h : Continuous (X · ω)) (t : ℝ≥0) :
    stochasticExp I X t ω
      = Real.exp (X t ω - X 0 ω - covariation I I X X t ω / 2) := by
  have h1 (s : ℝ≥0) : X s ω - leftProcess X (s, ω) = 0 := by
    rw [leftProcess, h.continuousWithinAt.leftLim_eq, sub_self]
  simp only [stochasticExp, covariationContinuousPart, h1, mul_zero, tsum_zero, sub_zero, add_zero,
    neg_zero, Real.exp_zero, mul_one, tprod_one]

/-! ### A continuous part and a sum of jumps -/

/-- **The stochastic exponential of a continuous process plus a sum of jumps.** Let the measure be
finite, and let `Y` and `Y + V` have integral operators. Let `Y` and `V` be adapted, `Y` continuous,
and `V` càdlàg and the sum of its jumps: almost surely `V_t - V_0 = ∑_{0 < s ≤ t} ΔV_s` for all `t`,
with an absolutely convergent sum. Then
`ℰ(Y + V)_t = exp (Y_t - Y_0 - [Y, Y]_t / 2) ∏_{0 < s ≤ t} (1 + ΔV_s)` for all `t`, almost
surely. -/
theorem stochasticExp_add_ae_eq [IsFiniteMeasure P] (hI : IsIntegralOperator 𝓕 P (Y + V) I)
    (hJ : IsIntegralOperator 𝓕 P Y J) (hY : StronglyAdapted 𝓕 Y) (hYc : ∀ ω, Continuous (Y · ω))
    (hV : StronglyAdapted 𝓕 V) (hVc : ∀ ω, IsCadlag (V · ω))
    (hVs : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      HasSum (fun s : Ioc 0 t ↦ V s ω - leftProcess V (s, ω)) (V t ω - V 0 ω)) :
    ∀ᵐ ω ∂P, ∀ t, stochasticExp I (Y + V) t ω
      = Real.exp (Y t ω - Y 0 ω - covariation J J Y Y t ω / 2)
        * ∏' s : Ioc 0 t, (1 + (V s ω - leftProcess V (s, ω))) := by
  have hYc' (ω : Ω) : IsCadlag (Y · ω) := (hYc ω).isCadlag
  have hX : StronglyAdapted 𝓕 (Y + V) := hY.add hV
  have hXc (ω : Ω) : IsCadlag ((Y + V) · ω) := (hYc' ω).add (hVc ω)
  have hjump (ω : Ω) (s : ℝ≥0) : (Y + V) s ω - leftProcess (Y + V) (s, ω)
      = V s ω - leftProcess V (s, ω) := by
    have h1 := leftLim_add_mul (hYc' ω) (hVc ω) 1 s
    have h2 : leftLim (Y · ω) s = Y s ω := (hYc ω).continuousAt.continuousWithinAt.leftLim_eq
    simp only [one_mul] at h1
    have h3 : leftProcess (Y + V) (s, ω) = Y s ω + leftProcess V (s, ω) := by
      rw [← h2]
      exact h1
    rw [h3, Pi.add_apply, Pi.add_apply]
    ring
  -- an integral operator for `V`
  have hK := (hI.add (hJ.const_smul (-1))).iff_of_sub_zero (Y := V) |>.2 <| .of_forall fun ω t ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  set K : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ := fun H ↦ I H + (-1 : ℝ) • J H
  have hVv : ∀ᵐ ω ∂P, LocallyBoundedVariationOn (V · ω) univ := by
    filter_upwards [hVs] with ω h
    have h1 := locallyBoundedVariationOn_tsum_Ioc (w := fun s ↦ V s ω - leftProcess V (s, ω))
      fun t ↦ (h t).summable
    have h2 : (V · ω) = fun t ↦ ∑' s : Ioc 0 t, (V s ω - leftProcess V (s, ω)) - -V 0 ω := by
      ext t
      rw [(h t).tsum_eq, sub_neg_eq_add, sub_add_cancel]
    rw [h2]
    exact locallyBoundedVariationOn_sub h1 (monotoneOn_const.locallyBoundedVariationOn)
  have hI' : IsIntegralOperator 𝓕 P (Y + (1 : ℝ) • V) I := by rwa [one_smul]
  filter_upwards [hVs, covariation_add_smul_ae_eq hI' hJ hK hI hY hYc' hV hVc hX hXc,
    covariation_add_smul_ae_eq hI' hJ hK hJ hY hYc' hV hVc hY hYc',
    covariation_ae_eq_zero hK hJ hV hVc hVv hY hYc' (.of_forall fun ω t ↦
      .inr (hYc ω).continuousAt),
    ae_hasSum_covariation hK hI hV hVc hVv hX hXc] with ω h1 h2 h3 h4 h5 t
  have h6 : covariationContinuousPart I I (Y + V) (Y + V) t ω = covariation J J Y Y t ω := by
    have h7 : ∑' s : Ioc 0 t, ((Y + V) s ω - leftProcess (Y + V) (s, ω))
        * ((Y + V) s ω - leftProcess (Y + V) (s, ω)) = covariation K I V (Y + V) t ω := by
      rw [← (h5 t).tsum_eq]
      exact tsum_congr fun s ↦ congrArg (· * _) (hjump ω s)
    simp only [one_smul, one_mul] at h2 h3
    rw [covariationContinuousPart, h7, h2 t, add_sub_cancel_right, covariation_comm, h3 t, h4 t,
      add_zero]
  have h8 : HasProd (fun s : Ioc 0 t ↦ Real.exp (-(V s ω - leftProcess V (s, ω))))
      (Real.exp (-(V t ω - V 0 ω))) := (h1 t).neg.rexp
  have h9 : Multipliable fun s : Ioc 0 t ↦ 1 + (V s ω - leftProcess V (s, ω)) :=
    Real.multipliable_one_add_of_summable (h1 t).summable
  rw [stochasticExp, h6]
  simp only [hjump]
  rw [h9.tprod_mul h8.multipliable, h8.tprod_eq, Pi.add_apply, Pi.add_apply, Pi.add_apply,
    Pi.add_apply, mul_comm (tprod _), ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-! ### Continuous local martingales -/

/-- **The stochastic exponential of a continuous local martingale is `exp (M - A / 2)`.** Let `P` be
a probability measure, `𝓕` complete, and `M` an adapted continuous local martingale from `0` with
bracket `A`. Then `ℰ(M)_t = exp (M_t - A_t / 2)` for all `t`, almost surely. -/
theorem IsLocalBracket.stochasticExp_ae_eq [IsProbabilityMeasure P] [𝓕.IsComplete P]
    {M : ℝ≥0 → Ω → ℝ} (hA : IsLocalBracket 𝓕 P M A) (hM : IsLocalMartingale M 𝓕 P)
    (had : StronglyAdapted 𝓕 M) (hc : ∀ ω, Continuous (M · ω)) (h0 : ∀ ω, M 0 ω = 0)
    (hI : IsIntegralOperator 𝓕 P M I) :
    ∀ᵐ ω ∂P, ∀ t, stochasticExp I M t ω = Real.exp (M t ω - A t ω / 2) := by
  filter_upwards [hA.covariation_ae_eq hM had hc h0 hI] with ω h t
  rw [stochasticExp_of_continuous (hc ω), h t, h0, sub_zero]

/-- **The Doléans exponential of the Girsanov theorem is a stochastic exponential.** Let `P` be a
probability measure, `𝓕` complete, and `M` an adapted continuous local martingale from `0` with
bracket `∫₀ᵗ θ² ds`. Then `ℰ(M)` is the process `contDoleansExp` of `-M` and `θ`, which is
`exp (M_t - ½ ∫₀ᵗ θ² ds)`, for all `t`, almost surely. -/
theorem IsLocalBracket.stochasticExp_ae_eq_contDoleansExp [IsProbabilityMeasure P]
    [𝓕.IsComplete P] {M θ : ℝ≥0 → Ω → ℝ}
    (hA : IsLocalBracket 𝓕 P M fun t ω ↦ ∫ s in Ioc 0 t, (θ s ω) ^ 2 ∂ItoIntegralL2.timeMeasure)
    (hM : IsLocalMartingale M 𝓕 P) (had : StronglyAdapted 𝓕 M) (hc : ∀ ω, Continuous (M · ω))
    (h0 : ∀ ω, M 0 ω = 0) (hI : IsIntegralOperator 𝓕 P M I) :
    ∀ᵐ ω ∂P, ∀ t, stochasticExp I M t ω = contDoleansExp (-M t) θ t ω := by
  filter_upwards [hA.stochasticExp_ae_eq hM had hc h0 hI] with ω h t
  rw [h t, contDoleansExp, Pi.neg_apply, neg_neg]
  congr 1
  ring

end MathFinLib
