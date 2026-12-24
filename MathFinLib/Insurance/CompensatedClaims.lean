/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Insurance.CramerLundberg
public import MathFinLib.Models.Jumps.JumpDiffusionExponent
public import MathFinLib.Models.Jumps.JumpDiffusionLevy
public import MathFinLib.Probability.Laws.ExponentialMGF

/-!
# The compensated claims process, the Lundberg exponential martingale and ruin

In the Cramér–Lundberg model the aggregate claims `S_t = ∑_{i<N_t} Xᵢ` form a compound-Poisson
process: adapted to a filtration `𝓕`, starting at `0`, with each increment `S_t − S_s` independent
of `𝓕_s` and of the compound-Poisson law `compoundPoissonMeasure (λ(t − s)) F`, `F` the claim law.
That is a `JumpDiffusionProcess` with no drift and no diffusion (`b = σ = 0`), whose increment law
is the compound-Poisson law (`jumpDiffusionIncrementLaw_eq_conv` at `σ = 0`). So the library's
jump-diffusion results read as results on the claims process:

* the **compensated claims process** `S_t − λ𝔼[X]·t` is an `𝓕`-martingale
  (`martingale_compensated_claims`), and the surplus
  `U_t = u + c t − S_t` has mean `u + (c − λ𝔼[X])t`, growing exactly under the net-profit condition
  `c > λ𝔼[X]` (`integral_surplus`);
* at an **adjustment coefficient** `R` (`λ(M(R) − 1) − cR = 0`) the exponential `e^{−R U_t}` is an
  `𝓕`-martingale (`lundbergExp_martingale_process`): the continuous-time form of the Lundberg
  exponential martingale of `Insurance/Lundberg.lean`;
* so, for right-continuous paths, ruin has probability at most `e^{−R u}` (`claimsProcess_ruin_le`),
  by the exponential ruin bound of `Insurance/Lundberg.lean` applied in continuous time.

**Jump-diffusion surpluses.** The same bound holds for a surplus `u + X` with `X` a jump-diffusion
of Laplace exponent `κ`: at every `γ ≥ 0` with `κ(−γ) ≤ 0`
(`JumpDiffusionProcess.measure_exists_nonpos_le_exp`), and at the end `γ_c` of the range where
`κ(−γ)` is finite if it is nonpositive below `γ_c`
(`JumpDiffusionProcess.measure_exists_nonpos_le_exp_of_forall_lt`). For the Cramér–Lundberg model
perturbed by a Brownian motion, with claims of law `Exp(α)`, the exponent is explicit
(`perturbed_ruin_le`). These are cases (B) and (D) of Theorem 1 and Proposition 1 of Spielmann
(2017), who states them for Lévy processes; `JumpDiffusionProcess` has finitely many jumps in
bounded time, and a Lévy surplus of infinite activity takes the bound from
`supermartingale_exp_of_indep_increments` and `measure_exists_nonpos_le_exp`.

`JumpDiffusionProcess` constrains the laws of the increments and not the paths, so right-continuity
is a hypothesis of the ruin bounds. It cannot be dropped: moving the paths to a negative value at
one independent uniform time changes no increment law and makes ruin certain.

The hypothesis is the law of the increments given the past, as for every jump-diffusion process
(`Models/Jumps/JumpDiffusionProcess.lean`). For a Poisson count and independent claims it is proved
in `Models/Jumps/JumpDiffusionPrice.lean` (`IsPoissonProcess.jumpDiffusionProcess_compoundSum`), and
`Insurance/PoissonRuin.lean` has the ruin bound for that case.

## Main definitions

* `perturbedRuinRate p σ β α`: the exponent `γ₋` of the ruin bound for a Brownian term and claims of
  law `Exp(α)`.

## Main results

* `martingale_compensated_claims`: `S_t − λ𝔼[X]t` is an `𝓕`-martingale.
* `integral_surplus`: `𝔼[U_t] = u + (c − λ𝔼[X])t`.
* `lundbergExp_martingale_process`: `e^{−R U_t}` is an `𝓕`-martingale at an adjustment coefficient.
* `claimsProcess_ruin_le`: `ℙ(∃ t, U_t < 0) ≤ e^{−R u}`.
* `JumpDiffusionProcess.measure_exists_nonpos_le_exp`,
  `JumpDiffusionProcess.measure_exists_nonpos_le_exp_of_forall_lt`: the ruin bounds for a
  jump-diffusion surplus.
* `perturbed_ruin_le`: the bound `e^{−γ₋ u}` for a Brownian term and exponential claims.

## References

* [S. Asmussen and H. Albrecher, *Ruin Probabilities*][AsmussenAlbrecher2010], Ch. I and IV
* [J. Spielmann, *Classification of the bounds on the probability of ruin for Lévy processes with
  light-tailed jumps*][Spielmann2017], Theorem 1 (B), (D) and Proposition 1

## Tags

compensated claims process, aggregate claims, Cramér–Lundberg model, Lundberg exponential
martingale, net profit condition, compound Poisson process, ruin probability, perturbed
Cramér–Lundberg model, MSC 91G05, MSC 60G44, JEL G22
-/

@[expose] public section

namespace MathFinLib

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

/-! ### Ruin -/

/-- **Lundberg's inequality for a claims process given in continuous time.** Let the aggregate
claims `S` be a compound-Poisson process of rate `λ` and claim law `F`, with right-continuous paths
almost surely, and let `R ≥ 0` solve the Cramér–Lundberg equation `λ(𝔼[e^{R X}] − 1) − cR = 0` with
`e^{R X}` integrable. Then the surplus `u + c t − S_t` is ever negative with probability at most
`e^{−R u}`. The exponential martingale of the surplus itself is bounded
(`lundbergExp_martingale_process`, `measure_exists_neg_le_exp`), not the walk at the claim times, so
the claims may have any sign. -/
theorem claimsProcess_ruin_le (h : JumpDiffusionProcess P 𝓕 S 0 0 lam F) {c R : ℝ} (u : ℝ)
    (hR : 0 ≤ R) (hF : Integrable (fun x ↦ Real.exp (R * x)) F)
    (hadj : IsLundbergAdjustmentCoefficient lam c R fun r ↦ ∫ x, Real.exp (r * x) ∂F)
    (hc : ∀ᵐ ω ∂P, IsRightContinuous (S · ω)) :
    P {ω | ∃ t : ℝ≥0, u + c * t - S t ω < 0} ≤ ENNReal.ofReal (Real.exp (-R * u)) := by
  have := h.isProbabilityMeasure
  refine measure_exists_neg_le_exp hR (h.zero.mono fun ω hω ↦ ?_)
    (lundbergExp_martingale_process h hF hadj).supermartingale (hc.mono fun ω hω t ↦ ?_)
  · rw [bot_eq_zero, hω, NNReal.coe_zero, mul_zero, add_zero, sub_zero]
  · exact (by fun_prop : Continuous fun t : ℝ≥0 ↦ u + c * (t : ℝ)).continuousWithinAt.sub (hω t)

namespace JumpDiffusionProcess

variable {X : ℝ≥0 → Ω → ℝ} {b σ : ℝ} {Λ : ℝ≥0} {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- For a jump-diffusion `X` and `γ` with `∫ e^{−γx} dν < ∞`, the exponential `e^{−γ(u + X)}` is an
`𝓕`-supermartingale when the Laplace exponent `κ` is nonpositive at `−γ`. -/
theorem supermartingale_exp_neg_mul (h : JumpDiffusionProcess P 𝓕 X b σ Λ ν) {γ : ℝ}
    (hν : Integrable (fun x ↦ Real.exp (-γ * x)) ν) (hκ : jumpDiffusionExponent b σ Λ ν (-γ) ≤ 0)
    (u : ℝ) : Supermartingale (fun t ω ↦ Real.exp (-γ * (u + X t ω))) 𝓕 P := by
  have := h.isProbabilityMeasure
  have hd (s t : ℝ≥0) (ω : Ω) :
      -γ * (u + X t ω) - -γ * (u + X s ω) = -γ * (X t ω - X s ω) := by ring
  refine supermartingale_exp_of_indep_increments
    (fun t ↦ ((h.adapted t).const_add u).const_mul (-γ)) (fun s t hst ↦ ?_) (fun t ↦ ?_)
    fun s t hst ↦ ?_
  · exact indep_of_indep_of_le_left (h.indep s t hst)
      (MeasurableSpace.comap_le_comap_of_eq_comp (-γ * ·) (measurable_const_mul (-γ))
        (funext (hd s t)))
  · refine ((h.integrable_exp_const_mul hν t).const_mul (Real.exp (-γ * u))).congr
      (ae_of_all _ fun ω ↦ ?_)
    simp only
    rw [← Real.exp_add, ← mul_add]
  · simp_rw [hd]
    refine ((h.law s t hst).integral_comp (f := fun y : ℝ ↦ Real.exp (-γ * y))
      (measurable_const_mul (-γ)).exp.aestronglyMeasurable).trans_le ?_
    rw [integral_exp_const_mul_jumpDiffusionIncrementLaw b σ Λ hν]
    exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hκ (NNReal.coe_nonneg _))

/-- **The exponential ruin bound for a jump-diffusion surplus.** Let `X` be a jump-diffusion with
Laplace exponent `κ` and right-continuous paths almost surely. If `γ ≥ 0`, `∫ e^{−γx} dν < ∞` for
the jump law `ν` and `κ(−γ) ≤ 0`, then the surplus `u + X` is ever at or below zero with probability
at most `e^{−γu}`. At a root of `κ(−γ) = 0` the hypothesis holds with equality. -/
theorem measure_exists_nonpos_le_exp (h : JumpDiffusionProcess P 𝓕 X b σ Λ ν)
    (hc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) {γ : ℝ} (hγ : 0 ≤ γ)
    (hν : Integrable (fun x ↦ Real.exp (-γ * x)) ν) (hκ : jumpDiffusionExponent b σ Λ ν (-γ) ≤ 0)
    (u : ℝ) : P {ω | ∃ t, u + X t ω ≤ 0} ≤ ENNReal.ofReal (Real.exp (-γ * u)) :=
  have := h.isProbabilityMeasure
  MathFinLib.measure_exists_nonpos_le_exp hγ
    (h.zero.mono fun ω hω ↦ by rw [bot_eq_zero, hω, add_zero])
    (h.supermartingale_exp_neg_mul hν hκ u)
    (hc.mono fun _ hω ↦ hω.continuous_comp (continuous_const_add u))

/-- **The ruin bound when the Laplace exponent stays nonpositive up to the end of its range.** If
`∫ e^{−γx} dν < ∞` and `κ(−γ) ≤ 0` for every `γ` in `(0, γ_c)`, then `u + X` is ever at or below
zero with probability at most `e^{−γ_c u}`. Nothing is assumed at `γ_c` itself, where the
exponential moment may be infinite. -/
theorem measure_exists_nonpos_le_exp_of_forall_lt (h : JumpDiffusionProcess P 𝓕 X b σ Λ ν)
    (hc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) {γc : ℝ} (hγc : 0 < γc)
    (hν : ∀ γ ∈ Set.Ioo 0 γc, Integrable (fun x ↦ Real.exp (-γ * x)) ν)
    (hκ : ∀ γ ∈ Set.Ioo 0 γc, jumpDiffusionExponent b σ Λ ν (-γ) ≤ 0) (u : ℝ) :
    P {ω | ∃ t, u + X t ω ≤ 0} ≤ ENNReal.ofReal (Real.exp (-γc * u)) :=
  have := h.isProbabilityMeasure
  MathFinLib.measure_exists_nonpos_le_exp_of_forall_lt hγc
    (h.zero.mono fun ω hω ↦ by rw [bot_eq_zero, hω, add_zero])
    (fun γ hγ ↦ h.supermartingale_exp_neg_mul (hν γ hγ) (hκ γ hγ) u)
    (hc.mono fun _ hω ↦ hω.continuous_comp (continuous_const_add u))

end JumpDiffusionProcess

/-! ### The Cramér–Lundberg model perturbed by a Brownian motion -/

/-- The smaller root `γ₋ = (σ²α + 2p − √((σ²α − 2p)² + 8σ²β)) / (2σ²)` of
`σ²γ² − (σ²α + 2p)γ + 2(pα − β) = 0`, for the premium rate `p`, the volatility `σ`, the claim rate
`β` and claims of law `Exp(α)`. It is junk at `σ = 0`. -/
noncomputable def perturbedRuinRate (p σ β α : ℝ) : ℝ :=
  (σ ^ 2 * α + 2 * p - √((σ ^ 2 * α - 2 * p) ^ 2 + 8 * σ ^ 2 * β)) / (2 * σ ^ 2)

/-- For `σ ≠ 0`, `α > 0` and `β ≥ 0`, the root `γ₋` is positive exactly when the premium exceeds the
mean claims, `β/α < p`. -/
theorem perturbedRuinRate_pos_iff {p σ β α : ℝ} (hσ : σ ≠ 0) (hα : 0 < α) (hβ : 0 ≤ β) :
    0 < perturbedRuinRate p σ β α ↔ β / α < p := by
  have hσ2 : 0 < σ ^ 2 := by positivity
  rw [perturbedRuinRate, div_pos_iff_of_pos_right (by positivity), sub_pos, div_lt_iff₀ hα]
  constructor
  · intro h
    have h1 := (Real.sqrt_lt' ((Real.sqrt_nonneg _).trans_lt h)).1 h
    nlinarith
  · intro h
    have hp : 0 < p := by
      by_contra hp
      nlinarith
    rw [Real.sqrt_lt' (by positivity)]
    nlinarith

/-- **The Laplace exponent of the perturbed Cramér–Lundberg surplus.** For the premium rate `p`, the
volatility `σ`, claims at rate `β` of law `Exp(α)` and `γ < α`,
`κ(−γ) = −pγ + σ²γ²/2 + β(α/(α − γ) − 1)`. -/
theorem jumpDiffusionExponent_neg_expMeasure (p σ : ℝ) (β : ℝ≥0) {α γ : ℝ} (hα : 0 < α)
    (hγ : γ < α) :
    jumpDiffusionExponent p σ β ((expMeasure α).map (fun x ↦ -x)) (-γ)
      = -p * γ + σ ^ 2 * γ ^ 2 / 2 + β * (α / (α - γ) - 1) := by
  have h : ∫ x, Real.exp (-γ * x) ∂((expMeasure α).map (fun x ↦ -x)) = α / (α - γ) := by
    rw [integral_map measurable_neg.aemeasurable (by fun_prop)]
    simp only [neg_mul_neg]
    exact mgf_id_expMeasure hα hγ
  rw [jumpDiffusionExponent, h]
  ring

/-- For `σ ≠ 0` and `β ≥ 0` the root `γ₋` is at most `α`, below which the claims have exponential
moments: the quadratic `σ²γ² − (σ²α + 2p)γ + 2(pα − β)` is `−2β ≤ 0` at `γ = α`. -/
theorem perturbedRuinRate_le {p σ β α : ℝ} (hσ : σ ≠ 0) (hβ : 0 ≤ β) :
    perturbedRuinRate p σ β α ≤ α := by
  have hσ2 : 0 < σ ^ 2 := by positivity
  rw [perturbedRuinRate, div_le_iff₀ (by positivity)]
  have h : 2 * p - σ ^ 2 * α ≤ √((σ ^ 2 * α - 2 * p) ^ 2 + 8 * σ ^ 2 * β) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [mul_nonneg hσ2.le hβ]
  linarith

/-- **Ruin in the Cramér–Lundberg model perturbed by a Brownian motion.** The surplus is `u + X`,
with `X_t = p t + σ W_t − ∑_{i<N_t} Uᵢ`: a jump-diffusion with drift `p`, volatility `σ ≠ 0` and
jumps `−Uᵢ` at rate `β`, the claims `Uᵢ` of law `Exp(α)`, and right-continuous paths almost surely.
For `u ≥ 0` it is ever at or below zero with probability at most `e^{−γ₋ u}`, with `γ₋` the root
`perturbedRuinRate`. The root never exceeds `α` (`perturbedRuinRate_le`), so the Laplace exponent is
nonpositive at `−γ` for every `γ` in `(0, γ₋)`, where the claims have exponential moments. The bound
is below `1` for `u > 0` exactly when `p > β/α` (`perturbedRuinRate_pos_iff`). -/
theorem perturbed_ruin_le {X : ℝ≥0 → Ω → ℝ} {p σ α : ℝ} {β : ℝ≥0} (hσ : σ ≠ 0) (hα : 0 < α)
    (h : JumpDiffusionProcess P 𝓕 X p σ β ((expMeasure α).map (fun x ↦ -x)))
    (hc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) {u : ℝ} (hu : 0 ≤ u) :
    P {ω | ∃ t, u + X t ω ≤ 0}
      ≤ ENNReal.ofReal (Real.exp (-perturbedRuinRate p σ β α * u)) := by
  have := isProbabilityMeasure_expMeasure hα
  have := h.isProbabilityMeasure
  have hle : perturbedRuinRate p σ β α ≤ α := perturbedRuinRate_le hσ β.coe_nonneg
  rcases le_or_gt (perturbedRuinRate p σ β α) 0 with hm | hm
  · refine prob_le_one.trans (ENNReal.one_le_ofReal.2 (Real.one_le_exp ?_))
    exact mul_nonneg (neg_nonneg.2 hm) hu
  refine h.measure_exists_nonpos_le_exp_of_forall_lt hc hm (fun γ hγ ↦ ?_) (fun γ hγ ↦ ?_) u
  · rw [integrable_map_measure (by fun_prop) measurable_neg.aemeasurable]
    simpa only [Function.comp_def, neg_mul_neg] using
      integrable_exp_mul_expMeasure hα (hγ.2.trans_le hle)
  · have hγα : γ < α := hγ.2.trans_le hle
    have hγr : γ < perturbedRuinRate p σ β α := hγ.2
    have hσ2 : 0 < σ ^ 2 := by positivity
    rw [jumpDiffusionExponent_neg_expMeasure p σ β hα hγα]
    -- below its smaller root the quadratic is nonnegative
    have hB : 0 ≤ σ ^ 2 * γ ^ 2 - (σ ^ 2 * α + 2 * p) * γ + 2 * (p * α - β) := by
      rw [perturbedRuinRate, lt_div_iff₀ (by positivity)] at hγr
      have hs := Real.sq_sqrt (show 0 ≤ (σ ^ 2 * α - 2 * p) ^ 2 + 8 * σ ^ 2 * β by positivity)
      have h1 : √((σ ^ 2 * α - 2 * p) ^ 2 + 8 * σ ^ 2 * β)
          ≤ σ ^ 2 * α + 2 * p - γ * (2 * σ ^ 2) := by linarith
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rw [hs] at h2
      nlinarith
    have hγα' : 0 < α - γ := sub_pos.2 hγα
    have hfac : -p * γ + σ ^ 2 * γ ^ 2 / 2 + β * (α / (α - γ) - 1)
        = -(γ / (α - γ) * (σ ^ 2 * γ ^ 2 - (σ ^ 2 * α + 2 * p) * γ + 2 * (p * α - β)) / 2) := by
      field_simp
      ring
    rw [hfac]
    have := hγ.1
    exact neg_nonpos.2 (by positivity)

end MathFinLib
