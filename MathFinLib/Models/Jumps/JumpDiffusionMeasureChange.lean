/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Models.Jumps.JumpDiffusionPrice
public import MathFinLib.Pricing.Market
public import MathFinLib.Probability.Martingales.Semimartingale.GirsanovMeyer
public import MathFinLib.Probability.Martingales.Semimartingale.PredictableBracket

/-!
# Changes of measure for a jump-diffusion, and the price of jump risk

A stock follows a jump-diffusion with the returns
`X_t = (r - k) t + σ W_t + ∑_{i < N_t} (e^{J_i} - 1)` (`jumpDiffusionReturns`), where `W` is a
Brownian motion, `N` a Poisson process of rate `Λ` and the log-jump sizes `J_i` have the law `ν`
(`JumpDiffusionDrivers`). Which changes of measure make the discounted price a martingale? This file
answers the question for the densities with a constant price `θ` of diffusion risk and a function
`φ > -1` of the jump size,

`Z_t = exp (-(Λ ∫ φ dν + θ² / 2) t - θ W_t) ∏_{i < N_t} (1 + φ (J_i))`

(`jumpDiffusionDensityProcess`). `Z` is a positive martingale and the stochastic exponential of
`L_t = -θ W_t + ∑_{i < N_t} φ (J_i) - Λ (∫ φ dν) t`. Fix a horizon `T > 0` and let `Q` have the
density `Z_T`. By the theorem of Girsanov and Meyer a process `X`, stopped at `T`, is a local
martingale for `Q` if and only if `X + [X, L]`, stopped at `T`, is one for `P`. For two
jump-diffusions with the same drivers the covariation is explicit
(`covariation_jumpDiffusion_ae_eq`). This gives the drift, the intensity and the condition on the
price.

* **Drift.** `W_t + θ t` is a local martingale for `Q` up to `T`.
* **Intensity.** `∑_{i < N_t} f (J_i) - Λ (∫ f (1 + φ) dν) t` is a martingale for `Q` up to `T`.
  Jumps of size `x` come with the intensity `Λ (1 + φ x) ν(dx)` in place of `Λ ν(dx)`, and
  `𝔼_Q ∑_{i < N_T} f (J_i) = Λ T ∫ f (1 + φ) dν`.
* **Law.** Up to `T` the process `W_t + θ t` and the jumps have for `Q` the Laplace functional of a
  Brownian motion and of independent Poisson jumps with the intensity `Λ (1 + φ x) ν(dx)`
  (`JumpDiffusionDrivers.martingale_exp_withDensity`).
* **Price.** The discounted price is a martingale for `Q` up to `T` if and only if
  `Λ ∫ (eˣ - 1) (1 + φ) dν = k + σ θ`: the mean gain from the jumps under `Q` makes up for the
  drift. If `∫ eˣ dν < ∞`, so that the price has a finite mean for `P`, the condition reads
  `Λ ∫ (eˣ - 1) dν - k = σ θ - Λ ∫ (eˣ - 1) φ dν`.

The left side of the last equation is the expected excess return of the stock per unit of time. The
right side is the sum of a premium `σ θ` for the diffusion and a premium `-Λ ∫ (eˣ - 1) φ dν` for
the jumps, and it is minus the rate of the covariation `[X, L]` of the returns with the density
(`JumpDiffusionDrivers.covariation_returns_ae_eq_and_martingale`). A density which rises when the
price falls, `φ > 0` for `x < 0`, gives a positive premium.

One equation for the number `θ` and the function `φ` does not fix the measure. If `σ ≠ 0` and
`S₀ ≠ 0`, every measurable `φ > -1` with `∫ |φ| dν` and `∫ eˣ (1 + φ) dν` finite belongs to a
pricing measure of the market up to each `T > 0` (`JumpDiffusionDrivers.exists_isPricingMeasure`),
with the jump intensity `Λ (1 + φ x) ν(dx)`: the price of the stock does not tell the price of a
claim on the jumps.

## What is not proved

`θ` and `φ` do not depend on time or on the state, so not every equivalent measure is covered. The
law of the drivers for `Q` is given by its Laplace functional, not as a statement
`JumpDiffusionDrivers` for `Q`. That structure asks for one law of all the sizes `J_i`, and under
`Q` the sizes of the jumps after `T` keep the law `ν`. The Esscher measure is one of these measures
(`JumpDiffusionDrivers.tilted_eq_withDensity`), and the law of the path under it is known
(`JumpDiffusionProcess.map_path_tilted`). The law of Merton for one date
(`Models/Jumps/Market.lean`) is not identified with a law of the price under these measures.

## Main definitions

* `jumpDiffusionDensityProcess`: the density process for `θ` and `φ`.
* `JumpDiffusionProcess.market`: the market of the stock `S₀ e^{X_t}` for a jump-diffusion `X`, with
  the money account as numéraire.
* `JumpDiffusionDrivers.market`: the same for the log-return built from the drivers.

## Main results

* `covariation_jumpDiffusion_ae_eq`: the covariation of two jump-diffusions with the same drivers.
* `JumpDiffusionDrivers.isCompensator_compoundSum`: the compensator of a compound sum, and so of the
  jump count.
* `JumpDiffusionDrivers.isLocalMartingale_stoppedProcess_iff`,
  `JumpDiffusionDrivers.martingale_exp_iff`: when a jump-diffusion is a local martingale, and when
  its exponential is a martingale.
* `JumpDiffusionDrivers.isLocalMartingale_iff_of_withDensity`: which jump-diffusions are local
  martingales for the new measure.
* `JumpDiffusionDrivers.isLocalMartingale_brownian_add`,
  `JumpDiffusionDrivers.martingale_compoundSum_sub`,
  `JumpDiffusionDrivers.integral_compoundSum_withDensity`: the new drift and the new intensity.
* `JumpDiffusionDrivers.martingale_exp_withDensity`,
  `JumpDiffusionDrivers.integral_exp_withDensity`: the law of the drivers for the new measure.
* `JumpDiffusionDrivers.isLocalMartingale_discounted_iff`,
  `JumpDiffusionDrivers.martingale_discounted_iff`,
  `JumpDiffusionDrivers.isPricingMeasure_market_iff_integral_mul`: when the discounted price is a
  martingale for the new measure.
* `JumpDiffusionDrivers.isPricingMeasure_market_iff`: the condition on the premia.
* `JumpDiffusionDrivers.exists_isPricingMeasure`: every such `φ` is the jump part of a pricing
  measure.

## References

* [Cont and Tankov, *Financial Modelling with Jump Processes*][ContTankov2004]
* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapter III
* [R. C. Merton, *Option pricing when underlying stock returns are discontinuous*][Merton1976]
* [J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*][JacodShiryaev2003],
  chapter II, for compensators

## Tags

jump-diffusion, change of measure, Girsanov theorem, market price of risk, jump risk premium,
equivalent martingale measure, incomplete market, MSC 60G51, MSC 60G44, MSC 91G20, JEL G12, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → ℕ} {J : ℕ → Ω → ℝ} {Λ : ℝ≥0} {ν : Measure ℝ}
  {X L : ℝ≥0 → Ω → ℝ} {I K : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ}

/-! ### The covariation of two jump-diffusions with the same drivers -/

section Covariation

variable {U V : ℕ → Ω → ℝ} {b σ b' σ' : ℝ}

/-- A linear drift plus a compound sum has paths of finite variation. -/
private lemma isCadlagFiniteVariation_drift_add_compoundSum (hN : IsPoissonProcess N Λ P)
    (hU : StronglyAdapted 𝓕 fun t ↦ compoundSum (N t) U) (b : ℝ) :
    IsCadlagFiniteVariation 𝓕 fun t ω ↦ b * t + compoundSum (N t) U ω :=
  (isFiniteVariationProcess_const_mul_time b).toIsCadlagFiniteVariation.add
    (isCadlagFiniteVariation_compoundSum hN hU)

/-- The jump at `s` of a continuous path plus a compound sum is the sum of the terms which are added
at `s`. -/
private lemma sub_leftLim_add_compoundSum (hN : IsPoissonProcess N Λ P) {ω : Ω} {c : ℝ≥0 → ℝ}
    (hc : Continuous c) (s : ℝ≥0) :
    c s + compoundSum (N s) U ω - leftLim (fun t ↦ c t + compoundSum (N t) U ω) s
      = ∑ i ∈ Finset.Ico (leftLim (N · ω) s) (N s ω), U i ω := by
  have h1 := leftLim_add_mul hc.isCadlag
    (isCadlag_comp_nat (hN.mono ω) (hN.rightCont ω) fun k ↦ ∑ i ∈ Finset.range k, U i ω) 1 s
  simp only [one_mul] at h1
  have h2 := leftLim_comp_nat (hN.mono ω) (fun k ↦ ∑ i ∈ Finset.range k, U i ω) s
  have h3 : leftLim (N · ω) s ≤ N s ω := (hN.mono ω).leftLim_le le_rfl
  rw [show (fun t ↦ c t + compoundSum (N t) U ω)
    = fun t ↦ c t + ∑ i ∈ Finset.range (N t ω), U i ω from rfl, h1, h2,
    hc.continuousAt.continuousWithinAt.leftLim_eq, Finset.sum_Ico_eq_sub _ h3, compoundSum]
  ring

/-- **The covariation of two jump-diffusions with the same drivers.** Let `P` be a probability
measure, `𝓕` complete, `W` a Brownian motion of `𝓕` with continuous paths and `N` a Poisson process,
and let the compound sums of `U` and of `V` along `N` be adapted. For
`X_t = b t + σ W_t + ∑_{i < N_t} U_i` and `L_t = b' t + σ' W_t + ∑_{i < N_t} V_i`, with any integral
operators, `[X, L]_t = σ σ' t + ∑_{i < N_t} U_i V_i` for all `t`, almost surely. -/
theorem covariation_jumpDiffusion_ae_eq [IsProbabilityMeasure P] [𝓕.IsComplete P]
    (hW : IsFilteredPreBrownian W 𝓕 P) (hWc : ∀ ω, Continuous (W · ω))
    (hN : IsPoissonProcess N Λ P) (hU : StronglyAdapted 𝓕 fun t ↦ compoundSum (N t) U)
    (hV : StronglyAdapted 𝓕 fun t ↦ compoundSum (N t) V)
    (hX : X = fun t ω ↦ b * t + σ * W t ω + compoundSum (N t) U ω)
    (hL : L = fun t ω ↦ b' * t + σ' * W t ω + compoundSum (N t) V ω)
    (hI : IsIntegralOperator 𝓕 P X I) (hK : IsIntegralOperator 𝓕 P L K) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, covariation I K X L t ω
      = σ * σ' * t + compoundSum (N t) (fun i ω ↦ U i ω * V i ω) ω := by
  have hWc' (ω : Ω) : IsCadlag (W · ω) := (hWc ω).isCadlag
  obtain ⟨⟨G, hG⟩, hGG⟩ := isIntegralOperator_drift_brownian hW hWc (b := 0) (σ := 1)
    (Y := W) (by ext; ring)
  obtain ⟨hXa, hXc, -⟩ := exists_isIntegralOperator_jumpDiffusion hW hWc hN hU hX
  obtain ⟨hLa, hLc, -⟩ := exists_isIntegralOperator_jumpDiffusion hW hWc hN hV hL
  have hA := isCadlagFiniteVariation_drift_add_compoundSum hN hU b
  have hB := isCadlagFiniteVariation_drift_add_compoundSum hN hV b'
  set A : ℝ≥0 → Ω → ℝ := fun t ω ↦ b * t + compoundSum (N t) U ω
  set B : ℝ≥0 → Ω → ℝ := fun t ω ↦ b' * t + compoundSum (N t) V ω
  have hXA : X = A + σ • W := by
    subst hX
    ext t ω
    simp only [A, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hLB : L = B + σ' • W := by
    subst hL
    ext t ω
    simp only [B, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hAo := hA.isIntegralOperator (P := P)
  have hBo := hB.isIntegralOperator (P := P)
  filter_upwards [covariation_add_smul_ae_eq (hXA ▸ hI) hAo hG hK hA.adapted hA.cadlag
      hW.stronglyAdapted hWc' hLa hLc,
    covariation_add_smul_ae_eq (hLB ▸ hK) hBo hG hG hB.adapted hB.cadlag hW.stronglyAdapted hWc'
      hW.stronglyAdapted hWc', hGG G hG,
    covariation_ae_eq_zero hBo hG hB.adapted hB.cadlag (.of_forall hB.boundedVariation)
      hW.stronglyAdapted hWc' (.of_forall fun ω t ↦ .inr (hWc ω).continuousAt),
    ae_hasSum_covariation hAo hK hA.adapted hA.cadlag (.of_forall hA.boundedVariation) hLa hLc,
    hN.ae_le_leftLim_add_one] with ω h1 h2 h3 h4 h5 h6 t
  have h7 := (hasSum_jump_compoundSum (hN.mono ω) (hN.rightCont ω)
    (U := fun i ω ↦ U i ω * V i ω) rfl).2 t
  have h8 : covariation hA.stieltjesOperator K A L t ω
      = compoundSum (N t) (fun i ω ↦ U i ω * V i ω) ω := by
    rw [show compoundSum (N 0) (fun i ω ↦ U i ω * V i ω) ω = 0 by simp [compoundSum, hN.zero],
      sub_zero] at h7
    refine (h5 t).unique (h7.congr_fun fun s ↦ ?_)
    have h9 := sub_leftLim_add_compoundSum hN (U := U) (ω := ω) (c := fun t ↦ b * t)
      (by fun_prop) s
    have h10 := sub_leftLim_add_compoundSum hN (U := V) (ω := ω)
      (c := fun t ↦ b' * t + σ' * W t ω) (by have := hWc ω; fun_prop) s
    have h11 := sub_leftLim_add_compoundSum hN (U := fun i ω ↦ U i ω * V i ω) (ω := ω)
      (c := fun _ ↦ 0) continuous_const s
    simp only [zero_add] at h11
    rw [show A s ω - leftLim (A · ω) s = _ from h9, leftProcess, h11]
    simp only [hL]
    rw [h10]
    obtain h | h : N s ω = leftLim (N · ω) s ∨ N s ω = leftLim (N · ω) s + 1 := by
      have h12 : leftLim (N · ω) s ≤ N s ω := (hN.mono ω).leftLim_le le_rfl
      have := h6 s
      lia
    · simp [h]
    · simp [h]
  have h9 : covariation K G L W t ω = σ' * t := by
    rw [hLB, h2 t, h4 t, h3 t]
    ring
  rw [hXA, h1 t, h8, covariation_comm G K, h9]
  ring

end Covariation

namespace JumpDiffusionDrivers

variable [IsProbabilityMeasure ν]

/-- **The jump sizes may be read through a function**: if `J` are the log-jump sizes of drivers, so
are `g (J_i)`, with the image law. -/
theorem map (h : JumpDiffusionDrivers P 𝓕 W N J Λ ν) {g : ℝ → ℝ} (hg : Measurable g) :
    JumpDiffusionDrivers P 𝓕 W N (fun i ω ↦ g (J i ω)) Λ (ν.map g) := by
  have hG : Measurable fun p : ℝ × ℕ × (ℕ → ℝ) ↦ (p.1, p.2.1, fun i ↦ g (p.2.2 i)) := by fun_prop
  refine ⟨h.brownian, h.continuous, h.poisson, fun t ↦ ?_, fun s t hst ↦ ?_, fun s t hst ↦ ?_⟩
  · have h1 : jumpDiffusionPast W N (fun i ω ↦ g (J i ω)) t
        = (fun p : ℝ × ℕ × (ℕ → ℝ) ↦ (p.1, p.2.1, fun i ↦ if i < p.2.1 then g (p.2.2 i) else 0))
          ∘ jumpDiffusionPast W N J t := by
      ext ω : 1
      simp only [jumpDiffusionPast, comp_apply, Prod.mk.injEq, true_and]
      ext i
      split_ifs <;> rfl
    rw [h1]
    refine Measurable.comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      (Measurable.of_eval fun i ↦ Measurable.ite ?_ (by fun_prop) measurable_const))) (h.adapted t)
    exact (measurable_fst.comp measurable_snd) (MeasurableSet.of_discrete (s := Ioi i))
  · have h1 : jumpDiffusionPeriod W N (fun i ω ↦ g (J i ω)) s t
        = (fun p : ℝ × ℕ × (ℕ → ℝ) ↦ (p.1, p.2.1, fun i ↦ g (p.2.2 i)))
          ∘ jumpDiffusionPeriod W N J s t := rfl
    rw [h1, ← MeasurableSpace.comap_comp]
    exact indep_of_indep_of_le_left (h.indep s t hst) (MeasurableSpace.comap_mono hG.comap_le)
  · have h1 : (jumpDiffusionMeasure (Λ * (t - s)) ν).map
        (fun p : ℝ × ℕ × (ℕ → ℝ) ↦ (p.1, p.2.1, fun i ↦ g (p.2.2 i)))
        = jumpDiffusionMeasure (Λ * (t - s)) (ν.map g) := by
      have : IsProbabilityMeasure (ν.map g) :=
        (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
      rw [jumpDiffusionMeasure, jumpDiffusionMeasure,
        ← Measure.infinitePi_map_pi (μ := fun _ : ℕ ↦ ν) (f := fun _ ↦ g) fun _ ↦ hg,
        show (fun p : ℝ × ℕ × (ℕ → ℝ) ↦ (p.1, p.2.1, fun i ↦ g (p.2.2 i)))
          = Prod.map id (Prod.map id fun x i ↦ g (x i)) from rfl,
        ← Measure.map_prod_map _ _ measurable_id (by fun_prop),
        ← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id, Measure.map_id]
    exact h1 ▸ HasLaw.comp ⟨hG.aemeasurable, rfl⟩ (h.law s t hst)

/-- **The compensated jump-diffusion is a martingale**: for a measurable `u` with `∫ |u| dν < ∞` the
process `X_t = b t + σ W_t + ∑_{i < N_t} u (J_i)` minus `(b + Λ ∫ u dν) t` is a martingale. -/
theorem martingale_sub_mean (h : JumpDiffusionDrivers P 𝓕 W N J Λ ν) {u : ℝ → ℝ}
    (hu : Measurable u) (hui : Integrable u ν) (b σ : ℝ) :
    Martingale (fun (t : ℝ≥0) ω ↦ b * t + σ * W t ω + compoundSum (N t) (fun i ω ↦ u (J i ω)) ω
      - (b + Λ * ∫ x, u x ∂ν) * t) 𝓕 P := by
  have : IsProbabilityMeasure (ν.map u) :=
    (Measure.isProbabilityMeasure_map_iff hu.aemeasurable).2 inferInstance
  have h1 := ((h.map hu).jumpDiffusionProcess b σ).martingale_sub_mean
    ((integrable_map_measure aestronglyMeasurable_id hu.aemeasurable).2 hui)
  rwa [show ∫ x, x ∂(ν.map u) = ∫ x, u x ∂ν from
    integral_map hu.aemeasurable aestronglyMeasurable_id] at h1

/-- **The compensator of a compound sum of the drivers.** For a measurable `u` with
`∫ |u| dν < ∞` the deterministic process `Λ (∫ u dν) t` is the predictable compensator of
`∑_{i < N_t} u (J_i)`. With `u = 1` it says that `Λ t` is the compensator of the count `N_t`. -/
theorem isCompensator_compoundSum (h : JumpDiffusionDrivers P 𝓕 W N J Λ ν) {u : ℝ → ℝ}
    (hu : Measurable u) (hui : Integrable u ν) :
    IsCompensator 𝓕 P (fun t ω ↦ compoundSum (N t) (fun i ω ↦ u (J i ω)) ω)
      (fun (t : ℝ≥0) _ ↦ Λ * (∫ x, u x ∂ν) * t) := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hA := isCadlagFiniteVariation_compoundSum h.poisson (h.stronglyAdapted_compoundSum hu)
  have hB := isFiniteVariationProcess_const_mul_time (𝓕 := 𝓕) (Λ * ∫ x, u x ∂ν)
  have h1 := h.martingale_sub_mean hu hui 0 0
  simp only [zero_mul, zero_add] at h1
  exact ⟨hB.toIsCadlagFiniteVariation,
    StronglyAdapted.isStronglyPredictable_of_leftContinuous hB.adapted
      fun ω _ ↦ (hB.continuous ω).continuousWithinAt,
    ProbabilityTheory.Martingale.IsLocalMartingale h1
      fun ω ↦ (hA.cadlag ω).sub (hB.continuous ω).isCadlag⟩

/-- **When a jump-diffusion is a local martingale.** Let `𝓕` be complete, `u` measurable with `∫ |u|
dν < ∞` and `T > 0`. Then `X_t = b t + σ W_t + ∑_{i < N_t} u (J_i)`, stopped at `T`, is a local
martingale if and only if `b + Λ ∫ u dν = 0`. -/
theorem isLocalMartingale_stoppedProcess_iff [𝓕.IsComplete P]
    (h : JumpDiffusionDrivers P 𝓕 W N J Λ ν) {u : ℝ → ℝ} (hu : Measurable u)
    (hui : Integrable u ν) {b σ : ℝ}
    (hX : X = fun t ω ↦ b * t + σ * W t ω + compoundSum (N t) (fun i ω ↦ u (J i ω)) ω)
    {T : ℝ≥0} (hT : 0 < T) :
    IsLocalMartingale (stoppedProcess X fun _ ↦ T) 𝓕 P ↔ b + Λ * ∫ x, u x ∂ν = 0 := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  obtain ⟨hXa, hXc, -⟩ := exists_isIntegralOperator_jumpDiffusion h.brownian h.continuous h.poisson
    (h.stronglyAdapted_compoundSum hu) hX
  have h1 := h.martingale_sub_mean hu hui b σ
  set c := b + Λ * ∫ x, u x ∂ν
  have hc := isFiniteVariationProcess_const_mul_time (𝓕 := 𝓕) c
  have h2 : IsLocalMartingale (X - fun (t : ℝ≥0) _ ↦ c * t) 𝓕 P := Locally.of_prop
    ⟨by rw [hX]; exact h1, fun ω ↦ (hXc ω).sub (hc.continuous ω).isCadlag⟩
  have h3 := isLocalMartingale_stoppedProcess h2
    ((hXa.sub hc.adapted) 0) (isStoppingTime_const 𝓕 T)
  constructor
  · intro h4
    -- the motion `c t`, stopped at `T`, is a continuous local martingale of finite variation
    have h5 : IsLocalMartingale (stoppedProcess (fun (t : ℝ≥0) (_ : Ω) ↦ c * t) fun _ ↦ T) 𝓕 P := by
      convert isLocalMartingale_sub h4 h3 using 1
      ext t ω
      simp only [stoppedProcess, Pi.sub_apply]
      ring
    have hv := hc.toIsCadlagFiniteVariation.stoppedProcess (isStoppingTime_const 𝓕 T)
    obtain ⟨ω, h6⟩ := (ae_forall_eq_zero_of_isLocalMartingale_of_locallyBoundedVariation h5
      hv.adapted (fun ω ↦ by simp only [stoppedProcess_coe_const]; fun_prop) hv.boundedVariation
      hv.zero).exists
    have h7 := h6 T
    simp only [stoppedProcess_coe_const, min_self] at h7
    exact (mul_eq_zero.1 h7).resolve_right (NNReal.coe_pos.2 hT).ne'
  · intro h4
    simpa only [h4, zero_mul, show X - (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) = X from sub_zero X]
      using h3

/-- **When the exponential of a jump-diffusion is a martingale.** Let `g` be measurable with
`∫ e^g dν < ∞` and `c ≠ 0`. Then `c exp (b t + σ W_t + ∑_{i < N_t} g (J_i))` is a martingale if and
only if `b + σ² / 2 + Λ (∫ e^g dν - 1) = 0`. -/
theorem martingale_exp_iff (h : JumpDiffusionDrivers P 𝓕 W N J Λ ν) {g : ℝ → ℝ}
    (hg : Measurable g) (hgi : Integrable (fun x ↦ Real.exp (g x)) ν) {c : ℝ} (hc : c ≠ 0)
    (b σ : ℝ) :
    Martingale (fun (t : ℝ≥0) ω ↦
      c * Real.exp (b * t + σ * W t ω + compoundSum (N t) (fun i ω ↦ g (J i ω)) ω)) 𝓕 P ↔
      b + σ ^ 2 / 2 + Λ * (∫ x, Real.exp (g x) ∂ν - 1) = 0 := by
  have : IsProbabilityMeasure (ν.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  have h1 := ((h.map hg).jumpDiffusionProcess b σ).martingale_iff
    ((integrable_map_measure Real.measurable_exp.aestronglyMeasurable hg.aemeasurable).2 hgi) hc 0
  rw [integral_map hg.aemeasurable Real.measurable_exp.aestronglyMeasurable] at h1
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul] at h1
  rw [h1]
  constructor <;> intro h2 <;> linarith

end JumpDiffusionDrivers

/-! ### The density -/

/-- **The density process of a change of measure for a jump-diffusion**,
`Z_t = exp (-(Λ ∫ φ dν + θ² / 2) t - θ W_t) ∏_{i < N_t} (1 + φ (J_i))`. The number `θ` is the market
price of the diffusion risk, and `1 + φ x` is the factor by which the intensity of the jumps of size
`x` changes. It is a martingale for a `ν`-integrable `φ > -1`
(`JumpDiffusionDrivers.martingale_jumpDiffusionDensityProcess`). -/
noncomputable def jumpDiffusionDensityProcess (θ : ℝ) (φ : ℝ → ℝ) (Λ : ℝ≥0) (ν : Measure ℝ)
    (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (J : ℕ → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp ((-(Λ * ∫ x, φ x ∂ν) - θ ^ 2 / 2) * t - θ * W t ω)
    * ∏ i ∈ Finset.range (N t ω), (1 + φ (J i ω))

/-- **The market of a stock with a jump-diffusion log-return**: the stock at the price `S₀ e^{X_t}`
and the money account `e^{r t}` as numéraire. -/
noncomputable def JumpDiffusionProcess.market {b σ : ℝ}
    (h : JumpDiffusionProcess P 𝓕 X b σ Λ ν) (S₀ r : ℝ) : Market Unit Ω where
  P := P
  𝓕 := 𝓕
  asset _ t ω := S₀ * Real.exp (X t ω)
  numeraire t _ := Real.exp (r * t)
  numeraire_pos _ _ := Real.exp_pos _
  asset_adapted _ t := (Real.continuous_exp.comp_stronglyMeasurable (h.adapted t)).const_mul S₀
  numeraire_adapted _ := stronglyMeasurable_const

/-- The numéraire is the money account at the rate `r`. -/
lemma JumpDiffusionProcess.isMoneyMarket_market {b σ : ℝ}
    (h : JumpDiffusionProcess P 𝓕 X b σ Λ ν) (S₀ r : ℝ) :
    (h.market S₀ r).IsMoneyMarket r :=
  ⟨fun _ _ ↦ rfl⟩

/-- **The market of a stock with jumps**: the stock at the price `jumpDiffusionPrice S₀ r σ k`, in
units of the money account `e^{r t}`. It is the market of the log-return of the drivers with the
drift `r - σ² / 2 - k`. Its expected excess return per unit of time is `Λ ∫ (eˣ - 1) dν - k`. -/
noncomputable def JumpDiffusionDrivers.market [IsProbabilityMeasure ν]
    (h : JumpDiffusionDrivers P 𝓕 W N J Λ ν) (S₀ r σ k : ℝ) : Market Unit Ω :=
  (h.jumpDiffusionProcess (r - σ ^ 2 / 2 - k) σ).market S₀ r

section Density

variable {θ : ℝ} {φ : ℝ → ℝ}

/-- The density is positive for `φ > -1`. -/
lemma jumpDiffusionDensityProcess_pos (hφ : ∀ x, -1 < φ x) (t : ℝ≥0) (ω : Ω) :
    0 < jumpDiffusionDensityProcess θ φ Λ ν W N J t ω :=
  mul_pos (Real.exp_pos _) (Finset.prod_pos fun i _ ↦ by linarith [hφ (J i ω)])

/-- For `φ > -1` the density is `exp (b t - θ W_t + ∑_{i < N_t} log (1 + φ (J_i)))` with
`b = -Λ ∫ φ dν - θ² / 2`. -/
lemma jumpDiffusionDensityProcess_eq_exp (hφ : ∀ x, -1 < φ x) (t : ℝ≥0) (ω : Ω) :
    jumpDiffusionDensityProcess θ φ Λ ν W N J t ω
      = Real.exp ((-(Λ * ∫ x, φ x ∂ν) - θ ^ 2 / 2) * t + -θ * W t ω
        + compoundSum (N t) (fun i ω ↦ Real.log (1 + φ (J i ω))) ω) := by
  rw [Real.exp_add _ (compoundSum _ _ _), compoundSum, Real.exp_sum, jumpDiffusionDensityProcess,
    neg_mul, ← sub_eq_add_neg]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ (Real.exp_log (by linarith [hφ (J i ω)])).symm

namespace JumpDiffusionDrivers

variable [IsProbabilityMeasure ν] (h : JumpDiffusionDrivers P 𝓕 W N J Λ ν) (hφm : Measurable φ)
  (hφi : Integrable φ ν) (hφ : ∀ x, -1 < φ x)
include h hφm hφi hφ

/-- **The density process is a martingale**, for a measurable `φ > -1` with `∫ |φ| dν < ∞`. -/
theorem martingale_jumpDiffusionDensityProcess (θ : ℝ) :
    Martingale (jumpDiffusionDensityProcess θ φ Λ ν W N J) 𝓕 P := by
  have e (x : ℝ) : Real.exp (Real.log (1 + φ x)) = 1 + φ x :=
    Real.exp_log (by linarith [hφ x])
  have h1 := (h.martingale_exp_iff (g := fun x ↦ Real.log (1 + φ x)) (by fun_prop)
    (by simp only [e]; exact (integrable_const 1).add hφi) one_ne_zero
    (-(Λ * ∫ x, φ x ∂ν) - θ ^ 2 / 2) (-θ)).2 (by
      simp only [e]
      rw [integral_add (integrable_const 1) hφi]
      simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
      ring)
  simp only [one_mul] at h1
  convert h1 using 1
  ext t ω
  exact jumpDiffusionDensityProcess_eq_exp hφ t ω

omit [IsProbabilityMeasure ν] hφi hφ in
/-- **The density process is a stochastic exponential.** Let `𝓕` be complete and `φ` measurable, and
let `K` be an integral operator of `L_t = -Λ (∫ φ dν) t - θ W_t + ∑_{i < N_t} φ (J_i)`. Then the
paths of the density `Z` are càdlàg and `Z = Z_0 ℰ(L)` almost surely. -/
theorem jumpDiffusionDensityProcess_ae_eq_stochasticExp [𝓕.IsComplete P] {θ : ℝ}
    (hL : L = fun t ω ↦ -(Λ * ∫ x, φ x ∂ν) * t + -θ * W t ω
      + compoundSum (N t) (fun i ω ↦ φ (J i ω)) ω) (hK : IsIntegralOperator 𝓕 P L K) :
    (∀ ω, IsCadlag (jumpDiffusionDensityProcess θ φ Λ ν W N J · ω)) ∧
      ∀ᵐ ω ∂P, ∀ t, jumpDiffusionDensityProcess θ φ Λ ν W N J t ω
        = jumpDiffusionDensityProcess θ φ Λ ν W N J 0 ω * stochasticExp K L t ω := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have ha := h.stronglyAdapted_compoundSum hφm
  have e : jumpDiffusionDensityProcess θ φ Λ ν W N J = fun (t : ℝ≥0) ω ↦ 1
      * (Real.exp ((-(Λ * ∫ x, φ x ∂ν) - (-θ) ^ 2 / 2) * t + -θ * W t ω)
        * ∏ i ∈ Finset.range (N t ω), (1 + φ (J i ω))) := by
    ext t ω
    rw [jumpDiffusionDensityProcess, one_mul, neg_sq, neg_mul, ← sub_eq_add_neg]
  refine ⟨(jumpDiffusion_ae_eq_add_integral h.brownian h.continuous h.poisson ha hL hK e).2.1, ?_⟩
  filter_upwards [stochasticExp_jumpDiffusion_ae_eq h.brownian h.continuous h.poisson ha hL hK,
    h.brownian.eval_zero_ae_eq_zero] with ω h1 h2 t
  rw [h1 t, e]
  simp [h2, h.poisson.zero]

omit hφi hφ in
/-- **The covariation of the returns with the density, and its rate.** Let `𝓕` be complete, `φ`
measurable and `∫ |(eˣ - 1) φ x| dν < ∞`. Let `R` be the returns of the stock and `L` the stochastic
logarithm of the density, with any integral operators. Then
`[R, L]_t = -σ θ t + ∑_{i < N_t} (e^{J_i} - 1) φ (J_i)`, and this process minus
`(-σ θ + Λ ∫ (eˣ - 1) φ dν) t` is a martingale. The rate is minus the expected excess return which
the new measure asks for in `isPricingMeasure_market_iff`. -/
theorem covariation_returns_ae_eq_and_martingale [𝓕.IsComplete P]
    (hν : Integrable (fun x ↦ (Real.exp x - 1) * φ x) ν) (r σ k θ : ℝ)
    (hL : L = fun t ω ↦ -(Λ * ∫ x, φ x ∂ν) * t + -θ * W t ω
      + compoundSum (N t) (fun i ω ↦ φ (J i ω)) ω) (hK : IsIntegralOperator 𝓕 P L K)
    (hI : IsIntegralOperator 𝓕 P (jumpDiffusionReturns r σ k W N J) I) :
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, covariation I K (jumpDiffusionReturns r σ k W N J) L t ω
      = -(σ * θ) * t + compoundSum (N t) (fun i ω ↦ (Real.exp (J i ω) - 1) * φ (J i ω)) ω) ∧
    Martingale (fun (t : ℝ≥0) ω ↦ -(σ * θ) * t
      + compoundSum (N t) (fun i ω ↦ (Real.exp (J i ω) - 1) * φ (J i ω)) ω
      - (-(σ * θ) + Λ * ∫ x, (Real.exp x - 1) * φ x ∂ν) * t) 𝓕 P := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  constructor
  · filter_upwards [covariation_jumpDiffusion_ae_eq h.brownian h.continuous h.poisson
      (h.stronglyAdapted_compoundSum (f := fun x ↦ Real.exp x - 1) (by fun_prop))
      (h.stronglyAdapted_compoundSum hφm) rfl hL hI hK] with ω h1 t
    exact (h1 t).trans (by ring)
  · simpa only [zero_mul, add_zero] using h.martingale_sub_mean
      (u := fun x ↦ (Real.exp x - 1) * φ x) (by fun_prop) hν (-(σ * θ)) 0

variable {Q : Measure Ω} {T : ℝ≥0} {θ : ℝ}
  (hQ : Q = P.withDensity fun ω ↦ ENNReal.ofReal (jumpDiffusionDensityProcess θ φ Λ ν W N J T ω))
include hQ

/-- **The new measure**: for a measurable `φ > -1` with `∫ |φ| dν < ∞` and a complete filtration the
measure with the density `Z_T` is a probability measure equivalent to `P`, and its density process
is `Z` stopped at `T`. -/
theorem isDensityProcess_jumpDiffusion [𝓕.IsComplete P] :
    IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      IsDensityProcess 𝓕 P Q
        (stoppedProcess (jumpDiffusionDensityProcess θ φ Λ ν W N J) fun _ ↦ T) := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  obtain ⟨-, -, K, hK⟩ := exists_isIntegralOperator_jumpDiffusion h.brownian h.continuous
    h.poisson (h.stronglyAdapted_compoundSum hφm) (b := -(Λ * ∫ x, φ x ∂ν)) (σ := -θ) rfl
  have hc := (h.jumpDiffusionDensityProcess_ae_eq_stochasticExp hφm rfl hK).1
  have hm := h.martingale_jumpDiffusionDensityProcess hφm hφi hφ θ
  have h0 (t : ℝ≥0) (ω : Ω) := (jumpDiffusionDensityProcess_pos (θ := θ) (Λ := Λ) (ν := ν) (W := W)
    (N := N) (J := J) hφ t ω)
  have hTm : Measurable (jumpDiffusionDensityProcess θ φ Λ ν W N J T) :=
    ((hm.stronglyAdapted T).mono (𝓕.le T)).measurable
  subst hQ
  refine ⟨⟨?_⟩, withDensity_absolutelyContinuous _ _, withDensity_absolutelyContinuous'
    (by fun_prop) (.of_forall fun ω ↦ (ENNReal.ofReal_pos.2 (h0 T ω)).ne'), ?_⟩
  · rw [withDensity_apply _ .univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hm.integrable T) (.of_forall fun ω ↦ (h0 T ω).le)]
    have h1 := hm.setIntegral_eq (zero_le (a := T)) (MeasurableSet.univ (α := Ω))
    rw [setIntegral_univ, setIntegral_univ] at h1
    have h2 : ∫ ω, jumpDiffusionDensityProcess θ φ Λ ν W N J 0 ω ∂P = ∫ _, (1 : ℝ) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [h.brownian.eval_zero_ae_eq_zero] with ω h2
      simp [jumpDiffusionDensityProcess, h2, h.poisson.zero]
    rw [← h1, h2]
    simp
  · convert isDensityProcess_min hm hc (fun t ω ↦ (h0 t ω).le) T using 1
    ext t ω
    exact stoppedProcess_coe _ (fun _ ↦ T) t ω

/-- **Which jump-diffusions are local martingales for the new measure.** Let `𝓕` be complete, `φ >
-1` measurable with `∫ |φ| dν < ∞`, and let `Q` have the density `Z_T` for a `T > 0`. Let `u` be
measurable with `∫ |u| (1 + φ) dν < ∞`. Then `X_t = b t + σ W_t + ∑_{i < N_t} u (J_i)`, stopped at
`T`, is a local martingale for `Q` if and only if `b + Λ ∫ u (1 + φ) dν = σ θ`.

This is the theorem of Girsanov and Meyer for the drivers: the process `X + [X, L]` is again a
jump-diffusion for `P`, with the drift `b - σ θ` and the jumps `u (J_i) (1 + φ (J_i))`. -/
theorem isLocalMartingale_iff_of_withDensity [𝓕.IsComplete P] (hT : 0 < T) {u : ℝ → ℝ}
    (hu : Measurable u) (hui : Integrable (fun x ↦ u x * (1 + φ x)) ν) {b σ : ℝ}
    (hX : X = fun t ω ↦ b * t + σ * W t ω + compoundSum (N t) (fun i ω ↦ u (J i ω)) ω) :
    IsLocalMartingale (stoppedProcess X fun _ ↦ T) 𝓕 Q ↔
      b + Λ * ∫ x, u x * (1 + φ x) ∂ν = σ * θ := by
  obtain ⟨hQp, hQP, hPQ, hZ⟩ := h.isDensityProcess_jumpDiffusion hφm hφi hφ hQ
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hUa := h.stronglyAdapted_compoundSum hu
  have hVa := h.stronglyAdapted_compoundSum hφm
  obtain ⟨hXa, hXc, I, hI⟩ := exists_isIntegralOperator_jumpDiffusion h.brownian h.continuous
    h.poisson hUa hX
  obtain ⟨L, hL⟩ : ∃ L : ℝ≥0 → Ω → ℝ, L = fun t ω ↦ -(Λ * ∫ x, φ x ∂ν) * t + -θ * W t ω
    + compoundSum (N t) (fun i ω ↦ φ (J i ω)) ω := ⟨_, rfl⟩
  obtain ⟨hLa, hLc, K, hK⟩ := exists_isIntegralOperator_jumpDiffusion h.brownian h.continuous
    h.poisson hVa hL
  obtain ⟨hZc, hZe⟩ := h.jumpDiffusionDensityProcess_ae_eq_stochasticExp hφm hL hK
  rw [hZ.isLocalMartingale_stoppedProcess_iff hPQ (isStoppingTime_const 𝓕 T)
    (h.martingale_jumpDiffusionDensityProcess hφm hφi hφ θ).stronglyAdapted hZc hXa hXc hI hK hLa
    hLc hZe]
  set Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ (b - σ * θ) * t + σ * W t ω
    + compoundSum (N t) (fun i ω ↦ u (J i ω) * (1 + φ (J i ω))) ω with hY
  obtain ⟨hYa, hYc, -⟩ := exists_isIntegralOperator_jumpDiffusion h.brownian h.continuous
    h.poisson (h.stronglyAdapted_compoundSum (f := fun x ↦ u x * (1 + φ x)) (by fun_prop)) hY
  have h1 : ∀ᵐ ω ∂P, ∀ t, (X + covariation I K X L) t ω = Y t ω := by
    filter_upwards [covariation_jumpDiffusion_ae_eq h.brownian h.continuous h.poisson hUa hVa hX hL
      hI hK] with ω h2 t
    rw [Pi.add_apply, Pi.add_apply, h2 t, hX, hY]
    simp only [compoundSum, mul_add, mul_one, Finset.sum_add_distrib]
    ring
  have h2 := h.isLocalMartingale_stoppedProcess_iff (u := fun x ↦ u x * (1 + φ x)) (by fun_prop)
    hui hY hT
  have hτ := isStoppingTime_const 𝓕 T
  have hCa := hXa.add (stronglyAdapted_covariation hI hK hXa hXc hLa hLc)
  have hCc (ω : Ω) := (hXc ω).add (isCadlag_covariation hI hK hXa hXc hLa hLc ω)
  have h3 : IsLocalMartingale (stoppedProcess (X + covariation I K X L) fun _ ↦ T) 𝓕 P ↔
      IsLocalMartingale (stoppedProcess Y fun _ ↦ T) 𝓕 P :=
    ⟨fun h4 ↦ isLocalMartingale_stoppedProcess_congr hτ h4 hYa hYc (h1.mono fun ω h5 t _ ↦ h5 t),
      fun h4 ↦ isLocalMartingale_stoppedProcess_congr hτ h4 hCa hCc
        (h1.mono fun ω h5 t _ ↦ (h5 t).symm)⟩
  rw [h3, h2]
  constructor <;> intro h4 <;> linarith

/-- **The new intensity of the jumps.** Let `𝓕` be complete, `φ > -1` measurable with `∫ |φ| dν <
∞`, and let `Q` have the density `Z_T` for a `T > 0`. For a measurable `f` with `∫ |f| (1 + φ) dν <
∞` the process `∑_{i < N_t} f (J_i) - Λ (∫ f (1 + φ) dν) t`, stopped at `T`, is a martingale for
`Q`. Under `Q` jumps of size `x` come with the intensity `Λ (1 + φ x) ν(dx)`. -/
theorem martingale_compoundSum_sub [𝓕.IsComplete P] (hT : 0 < T) {f : ℝ → ℝ}
    (hf : Measurable f) (hfi : Integrable (fun x ↦ f x * (1 + φ x)) ν) :
    Martingale (stoppedProcess (fun (t : ℝ≥0) ω ↦
      compoundSum (N t) (fun i ω ↦ f (J i ω)) ω - Λ * (∫ x, f x * (1 + φ x) ∂ν) * t) fun _ ↦ T)
      𝓕 Q := by
  obtain ⟨hQp, -⟩ := h.isDensityProcess_jumpDiffusion hφm hφi hφ hQ
  set D : (ℝ → ℝ) → ℝ≥0 → Ω → ℝ := fun f t ω ↦ compoundSum (N (min t T)) (fun i ω ↦ f (J i ω)) ω
    - Λ * (∫ x, f x * (1 + φ x) ∂ν) * (min t T : ℝ≥0) with hD
  have e (f : ℝ → ℝ) : stoppedProcess (fun (t : ℝ≥0) ω ↦ compoundSum (N t) (fun i ω ↦ f (J i ω)) ω
      - Λ * (∫ x, f x * (1 + φ x) ∂ν) * t) (fun _ ↦ T) = D f :=
    funext₂ fun t ω ↦ stoppedProcess_coe _ (fun _ ↦ T) t ω
  have hloc {f : ℝ → ℝ} (hf : Measurable f) (hfi : Integrable (fun x ↦ f x * (1 + φ x)) ν) :
      IsLocalMartingale (D f) 𝓕 Q := e f ▸
    (h.isLocalMartingale_iff_of_withDensity hφm hφi hφ hQ hT hf hfi
      (b := -(Λ * ∫ x, f x * (1 + φ x) ∂ν)) (σ := 0) (by ext; ring)).2 (by ring)
  have ha {f : ℝ → ℝ} (hf : Measurable f) : StronglyAdapted 𝓕 (D f) := fun t ↦
    ((h.stronglyAdapted_compoundSum hf _).mono (𝓕.mono (min_le_left t T))).sub
      stronglyMeasurable_const
  -- the sum of the absolute values up to `T` is integrable
  have hsum : Integrable (compoundSum (N T) fun i ω ↦ |f (J i ω)|) Q := by
    have hc : 0 ≤ ∫ x, |f x| * (1 + φ x) ∂ν :=
      integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _) (by linarith [hφ x])
    have hi : Integrable (fun x ↦ |f x| * (1 + φ x)) ν := hfi.abs.congr (.of_forall fun x ↦ by
      change |f x * (1 + φ x)| = _
      rw [abs_mul, abs_of_pos (show 0 < 1 + φ x by linarith [hφ x])])
    have h1 := supermartingale_of_isLocalMartingale_of_integrable_le (hloc hf.abs hi) (ha hf.abs)
      (by simp [hD, compoundSum, h.poisson.zero]) fun S ↦
        ⟨fun _ ↦ -(Λ * (∫ x, |f x| * (1 + φ x) ∂ν) * T), integrable_const _,
          .of_forall fun ω t _ ↦ by
            have h2 : (0 : ℝ) ≤ compoundSum (N (min t T)) (fun i ω ↦ |f (J i ω)|) ω :=
              Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
            have h3 : Λ * (∫ x, |f x| * (1 + φ x) ∂ν) * (min t T : ℝ≥0)
                ≤ Λ * (∫ x, |f x| * (1 + φ x) ∂ν) * T := by
              gcongr
              exact min_le_right t T
            simp only [hD]
            linarith⟩
    refine ((h1.integrable T).add (integrable_const
      (Λ * (∫ x, |f x| * (1 + φ x) ∂ν) * T))).congr (.of_forall fun ω ↦ ?_)
    simp [hD]
  rw [e]
  refine Locally.martingale_of_dominated ((hloc hf hfi).mono fun _ h1 ↦ h1.1) (ha hf) fun t ↦
    ⟨_, hsum.add (integrable_const (|Λ * ∫ x, f x * (1 + φ x) ∂ν| * T)), .of_forall fun ω s _ ↦ ?_⟩
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
      fun _ _ _ ↦ abs_nonneg _)
    exact Finset.range_subset_range.2 (h.poisson.mono ω (min_le_right s T))
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (NNReal.coe_nonneg _)]
    exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 (min_le_right s T)) (abs_nonneg _)

/-- **The mean of a sum over the jumps under the new measure**, under the hypotheses of
`martingale_compoundSum_sub`: `𝔼_Q ∑_{i < N_T} f (J_i) = Λ T ∫ f (1 + φ) dν`. -/
theorem integral_compoundSum_withDensity [𝓕.IsComplete P] (hT : 0 < T) {f : ℝ → ℝ}
    (hf : Measurable f) (hfi : Integrable (fun x ↦ f x * (1 + φ x)) ν) :
    ∫ ω, compoundSum (N T) (fun i ω ↦ f (J i ω)) ω ∂Q = Λ * T * ∫ x, f x * (1 + φ x) ∂ν := by
  obtain ⟨hQp, -⟩ := h.isDensityProcess_jumpDiffusion hφm hφi hφ hQ
  have h1 := h.martingale_compoundSum_sub hφm hφi hφ hQ hT hf hfi
  have h2 := h1.setIntegral_eq (zero_le (a := T)) (MeasurableSet.univ (α := Ω))
  have e (t : ℝ≥0) (ω : Ω) := stoppedProcess_coe (fun (t : ℝ≥0) ω ↦ compoundSum (N t)
    (fun i ω ↦ f (J i ω)) ω - Λ * (∫ x, f x * (1 + φ x) ∂ν) * t) (fun _ ↦ T) t ω
  have h3 := h1.integrable T
  rw [setIntegral_univ, setIntegral_univ, integral_congr_ae (.of_forall (e 0)),
    integral_congr_ae (.of_forall (e T))] at h2
  simp only [min_self, zero_min, h.poisson.zero, compoundSum, Finset.range_zero,
    Finset.sum_empty, NNReal.coe_zero, mul_zero, sub_zero, integral_zero] at h2
  have h4 : Integrable (compoundSum (N T) fun i ω ↦ f (J i ω)) Q := by
    refine (h3.add (integrable_const (Λ * (∫ x, f x * (1 + φ x) ∂ν) * T))).congr
      (.of_forall fun ω ↦ ?_)
    rw [Pi.add_apply, e, min_self, sub_add_cancel]
  have h5 := integral_sub h4 (integrable_const (μ := Q) (Λ * (∫ x, f x * (1 + φ x) ∂ν) * T))
  simp only [compoundSum, integral_const, probReal_univ, one_smul] at h5 ⊢
  linarith

/-- **The law of the drivers under the new measure**, as exponential martingales. Let `𝓕` be
complete, `φ > -1` measurable with `∫ |φ| dν < ∞`, and let `Q` have the density `Z_T`. Let `a` be a
number and `g` measurable with `∫ e^g (1 + φ) dν < ∞`, for example `g ≤ 0`. Then
`exp (a (W_t + θ t) + ∑_{i < N_t} g (J_i) - c t)` with `c = a² / 2 + Λ ∫ (e^g - 1) (1 + φ) dν`,
stopped at `T`, is a martingale for `Q`.

So for `s ≤ t ≤ T` the pair of the increment of `W + θ t` and the jumps in `(s, t]` has, given
`𝓕_s`, the Laplace functional of a Brownian increment and of independent Poisson jumps with the
intensity `Λ (1 + φ x) ν(dx)`. -/
theorem martingale_exp_withDensity [𝓕.IsComplete P] {g : ℝ → ℝ} (hg : Measurable g)
    (hgi : Integrable (fun x ↦ Real.exp (g x) * (1 + φ x)) ν) (a : ℝ) :
    Martingale (stoppedProcess (fun (t : ℝ≥0) ω ↦ Real.exp (a * (W t ω + θ * t)
      + compoundSum (N t) (fun i ω ↦ g (J i ω)) ω
      - (a ^ 2 / 2 + Λ * ∫ x, (Real.exp (g x) - 1) * (1 + φ x) ∂ν) * t)) fun _ ↦ T) 𝓕 Q := by
  obtain ⟨hQp, -, -, hZ⟩ := h.isDensityProcess_jumpDiffusion hφm hφi hφ hQ
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  set c : ℝ := a ^ 2 / 2 + Λ * ∫ x, (Real.exp (g x) - 1) * (1 + φ x) ∂ν with hc
  have e1 (x : ℝ) : Real.exp (g x + Real.log (1 + φ x)) = Real.exp (g x) * (1 + φ x) := by
    rw [Real.exp_add, Real.exp_log (by linarith [hφ x])]
  have e2 : ∫ x, (Real.exp (g x) - 1) * (1 + φ x) ∂ν
      = ∫ x, Real.exp (g x) * (1 + φ x) ∂ν - (1 + ∫ x, φ x ∂ν) := by
    have h1 : Integrable (fun x ↦ 1 + φ x) ν := (integrable_const 1).add hφi
    have h2 : ∫ x, (1 + φ x) ∂ν = 1 + ∫ x, φ x ∂ν := by
      rw [integral_add (integrable_const 1) hφi]
      simp
    rw [← h2, ← integral_sub hgi h1]
    exact integral_congr_ae (.of_forall fun x ↦ by ring)
  have h1 := martingale_min_of_martingale ((h.martingale_exp_iff
    (g := fun x ↦ g x + Real.log (1 + φ x)) (by fun_prop) (by simpa only [e1] using hgi)
    one_ne_zero (a * θ - c - Λ * ∫ x, φ x ∂ν - θ ^ 2 / 2) (a - θ)).2
      (by simp only [e1]; rw [hc, e2]; ring)) T
  rw [show stoppedProcess _ (fun _ ↦ (T : WithTop ℝ≥0)) = _ from
    funext₂ fun t ω ↦ stoppedProcess_coe _ (fun _ ↦ T) t ω]
  refine (hZ.martingale_iff fun t ↦ ?_).2 ?_
  · have h2 : StronglyMeasurable[𝓕 (min t T)] fun ω ↦ W (min t T) ω + θ * (min t T : ℝ≥0) :=
      (h.brownian.stronglyAdapted (min t T)).add stronglyMeasurable_const
    have h3 := ((h2.const_mul a).add (h.stronglyAdapted_compoundSum hg (min t T))).sub
      (stronglyMeasurable_const (β := ℝ) (b := c * (min t T : ℝ≥0)))
    exact (Real.continuous_exp.comp_stronglyMeasurable h3).mono (𝓕.mono (min_le_left t T))
  · convert h1 using 1
    ext t ω
    rw [Pi.mul_apply, Pi.mul_apply, stoppedProcess_coe, jumpDiffusionDensityProcess_eq_exp hφ,
      ← Real.exp_add, one_mul]
    simp only [compoundSum, Finset.sum_add_distrib]
    congr 1
    ring

/-- **The Laplace transform of the drivers under the new measure**, under the hypotheses of
`martingale_exp_withDensity`:
`𝔼_Q exp (a (W_T + θ T) + ∑_{i < N_T} g (J_i)) = exp (T (a² / 2 + Λ ∫ (e^g - 1) (1 + φ) dν))`. -/
theorem integral_exp_withDensity [𝓕.IsComplete P] {g : ℝ → ℝ} (hg : Measurable g)
    (hgi : Integrable (fun x ↦ Real.exp (g x) * (1 + φ x)) ν) (a : ℝ) :
    ∫ ω, Real.exp (a * (W T ω + θ * T) + compoundSum (N T) (fun i ω ↦ g (J i ω)) ω) ∂Q
      = Real.exp ((a ^ 2 / 2 + Λ * ∫ x, (Real.exp (g x) - 1) * (1 + φ x) ∂ν) * T) := by
  obtain ⟨hQp, hQP, -⟩ := h.isDensityProcess_jumpDiffusion hφm hφi hφ hQ
  have h1 := (h.martingale_exp_withDensity hφm hφi hφ hQ hg hgi a).setIntegral_eq
    (zero_le (a := T)) (MeasurableSet.univ (α := Ω))
  simp only [setIntegral_univ, stoppedProcess_coe, min_self, zero_min] at h1
  have h2 : ∀ᵐ ω ∂Q, W 0 ω = 0 := hQP h.brownian.eval_zero_ae_eq_zero
  rw [integral_congr_ae (g := fun _ ↦ (1 : ℝ)) (h2.mono fun ω h3 ↦ by
    simp [h3, h.poisson.zero, compoundSum])] at h1
  simp only [Real.exp_sub, integral_div, integral_const, probReal_univ, one_smul] at h1
  exact ((eq_div_iff (Real.exp_pos _).ne').1 h1).symm.trans (one_mul _)

/-- **The new drift of the Brownian motion.** Let `𝓕` be complete, `φ > -1` measurable with `∫ |φ|
dν < ∞`, and let `Q` have the density `Z_T` for a `T > 0`. Then `W_t + θ t`, stopped at `T`, is a
local martingale for `Q`. -/
theorem isLocalMartingale_brownian_add [𝓕.IsComplete P] (hT : 0 < T) :
    IsLocalMartingale (stoppedProcess (fun (t : ℝ≥0) ω ↦ W t ω + θ * t) fun _ ↦ T) 𝓕 Q :=
  (h.isLocalMartingale_iff_of_withDensity hφm hφi hφ hQ hT (u := fun _ ↦ 0) measurable_const
    (by simp) (b := θ) (σ := 1) (by ext; simp [compoundSum]; ring)).2 (by simp)

/-- **When the discounted price is a local martingale for the new measure.** Let `𝓕` be complete,
`φ > -1` measurable with `∫ |φ| dν < ∞`, and let `Q` have the density `Z_T` for a `T > 0`. Let
`∫ eˣ (1 + φ) dν` be finite and `S₀ ≠ 0`. Then the discounted price, stopped at `T`, is a local
martingale for `Q` if and only if `Λ ∫ (eˣ - 1) (1 + φ) dν = k + σ θ`. The price need not have a
finite mean for `P`.

A stochastic exponential without zeros is a local martingale exactly if its logarithm is
(`isLocalMartingale_iff_of_eq_mul_stochasticExp`), so this is `isLocalMartingale_iff_of_withDensity`
for the returns. -/
theorem isLocalMartingale_discounted_iff [𝓕.IsComplete P] (hT : 0 < T)
    (hν : Integrable (fun x ↦ Real.exp x * (1 + φ x)) ν) {S₀ : ℝ} (hS₀ : S₀ ≠ 0) (r σ k : ℝ) :
    IsLocalMartingale (stoppedProcess (fun (t : ℝ≥0) ω ↦
        Real.exp (-r * t) * jumpDiffusionPrice S₀ r σ k W N J t ω) fun _ ↦ T) 𝓕 Q ↔
      Λ * ∫ x, (Real.exp x - 1) * (1 + φ x) ∂ν = k + σ * θ := by
  obtain ⟨hQp, hQP, hPQ, -⟩ := h.isDensityProcess_jumpDiffusion hφm hφi hφ hQ
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have : 𝓕.IsComplete Q := .of_absolutelyContinuous hPQ
  have h5 : Integrable (fun x ↦ (Real.exp x - 1) * (1 + φ x)) ν := by
    simp only [sub_mul, one_mul]
    exact hν.sub ((integrable_const 1).add hφi)
  have hτ := isStoppingTime_const 𝓕 T
  have e : (fun (t : ℝ≥0) ω ↦ Real.exp (-r * t) * jumpDiffusionPrice S₀ r σ k W N J t ω)
      = jumpDiffusionPrice S₀ 0 σ k W N J := by
    ext t ω
    simp only [jumpDiffusionPrice]
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  obtain ⟨hSa, hSc, ⟨I, hI⟩, hSe⟩ := h.jumpDiffusionPrice_ae_eq_add_integral S₀ 0 σ k
  obtain ⟨hRa, hRc, -⟩ := exists_isIntegralOperator_jumpDiffusion h.brownian h.continuous
    h.poisson (h.stronglyAdapted_compoundSum (f := fun x ↦ Real.exp x - 1) (by fun_prop))
    (X := jumpDiffusionReturns 0 σ k W N J) rfl
  rw [e]
  set S := jumpDiffusionPrice S₀ 0 σ k W N J
  set R := jumpDiffusionReturns 0 σ k W N J
  have h1 := (eq_add_integral_iff_eq_mul_stochasticExp hI hRa hRc hSa hSc).1 (by
    filter_upwards [hSe I hI, hI.zero_ae_eq (stronglyMeasurable_leftProcess hSa hSc)
      (isLocallyBounded_leftProcess hSa hSc)] with ω h3 h4 t
    rw [h3 t, h3 0, h4, add_zero])
  have h2 := stoppedProcess_eq_mul_stochasticExp hI hRa hRc hSa hSc h1 hτ
  have h3 (ω : Ω) (t : ℝ≥0) : stoppedProcess S (fun _ ↦ T) t ω ≠ 0 ∧
      leftProcess (stoppedProcess S fun _ ↦ T) (t, ω) ≠ 0 := by
    have hY : IsCadlag fun t : ℝ≥0 ↦ (0 - σ ^ 2 / 2) * t - k * t + σ * W t ω
        + compoundSum (N t) J ω := by
      have h4 := isCadlag_comp_nat (h.poisson.mono ω) (h.poisson.rightCont ω)
        fun n ↦ ∑ i ∈ Finset.range n, J i ω
      have h5 : Continuous fun t : ℝ≥0 ↦ (0 - σ ^ 2 / 2) * t - k * t + σ * W t ω := by
        have := h.continuous ω
        fun_prop
      exact h5.isCadlag.add h4
    set Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ (0 - σ ^ 2 / 2) * t - k * t + σ * W t ω + compoundSum (N t) J ω
    have h4 (t : ℝ≥0) : stoppedProcess S (fun _ ↦ T) t ω
        = S₀ * Real.exp (stoppedProcess Y (fun _ ↦ T) t ω) := rfl
    refine ⟨h4 t ▸ mul_ne_zero hS₀ (Real.exp_ne_zero _), ?_⟩
    simp only [leftProcess, h4]
    rw [leftLim_comp_of_continuous (φ := fun x ↦ S₀ * Real.exp x) (by fun_prop)
      ((IsCadlag.stoppedProcess (X := Y) hY _).tendsto_nhdsLT_leftLim t)]
    exact mul_ne_zero hS₀ (Real.exp_ne_zero _)
  rw [isLocalMartingale_iff_of_eq_mul_stochasticExp
    (stronglyAdapted_stoppedProcess hSa (fun ω ↦ (hSc ω).isRightContinuous) hτ)
    (fun ω ↦ (hSc ω).stoppedProcess _) (.of_forall fun ω t ↦ h3 ω t)
    ((hI.stopped hτ).of_absolutelyContinuous hQP hPQ)
    (stronglyAdapted_stoppedProcess hRa (fun ω ↦ (hRc ω).isRightContinuous) hτ)
    (fun ω ↦ (hRc ω).stoppedProcess _) (hQP.ae_le h2),
    h.isLocalMartingale_iff_of_withDensity hφm hφi hφ hQ hT (u := fun x ↦ Real.exp x - 1)
      (by fun_prop) h5 (b := 0 - k) (σ := σ) (X := R) rfl]
  constructor <;> intro h7 <;> linarith

/-- **When the discounted price is a martingale for the new measure**: under the hypotheses of
`isLocalMartingale_discounted_iff` the same condition is necessary and sufficient for a true
martingale. -/
theorem martingale_discounted_iff [𝓕.IsComplete P] (hT : 0 < T)
    (hν : Integrable (fun x ↦ Real.exp x * (1 + φ x)) ν) {S₀ : ℝ} (hS₀ : S₀ ≠ 0) (r σ k : ℝ) :
    Martingale (stoppedProcess (fun (t : ℝ≥0) ω ↦
        Real.exp (-r * t) * jumpDiffusionPrice S₀ r σ k W N J t ω) fun _ ↦ T) 𝓕 Q ↔
      Λ * ∫ x, (Real.exp x - 1) * (1 + φ x) ∂ν = k + σ * θ := by
  obtain ⟨hQp, -, -, hZ⟩ := h.isDensityProcess_jumpDiffusion hφm hφi hφ hQ
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  obtain ⟨hSa, hSc, -⟩ := h.jumpDiffusionPrice_ae_eq_add_integral S₀ r σ k
  set S := jumpDiffusionPrice S₀ r σ k W N J
  have hc : Continuous fun t : ℝ≥0 ↦ Real.exp (-r * t) := by fun_prop
  have hDa : StronglyAdapted 𝓕 fun (t : ℝ≥0) ω ↦ Real.exp (-r * t) * S t ω := fun t ↦
    (hSa t).const_mul _
  have hDc (ω : Ω) : IsCadlag fun t : ℝ≥0 ↦ Real.exp (-r * t) * S t ω := hc.isCadlag.mul (hSc ω)
  refine ⟨fun hm ↦ (h.isLocalMartingale_discounted_iff hφm hφi hφ hQ hT hν hS₀ r σ k).1
    (Locally.of_prop ⟨hm, fun ω ↦ (hDc ω).stoppedProcess _⟩), fun hk ↦ ?_⟩
  have e (x : ℝ) : Real.exp (x + Real.log (1 + φ x)) = Real.exp x * (1 + φ x) := by
    rw [Real.exp_add, Real.exp_log (by linarith [hφ x])]
  have h1 := (h.martingale_exp_iff (g := fun x ↦ x + Real.log (1 + φ x)) (by fun_prop)
    (by simpa only [e] using hν) hS₀
    (-(σ ^ 2 / 2) - k - Λ * ∫ x, φ x ∂ν - θ ^ 2 / 2) (σ - θ)).2 (by
      simp only [e, sub_mul, one_mul] at hk ⊢
      rw [integral_sub (g := fun x ↦ 1 + φ x) hν ((integrable_const 1).add hφi),
        integral_add (integrable_const 1) hφi] at hk
      simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at hk
      linarith)
  rw [hZ.martingale_stoppedProcess_iff hDa (fun ω ↦ (hDc ω).isRightContinuous)
    (isStoppingTime_const 𝓕 T)]
  convert martingale_min_of_martingale h1 T using 1
  ext t ω
  rw [stoppedProcess_coe _ fun _ ↦ T, Pi.mul_apply, Pi.mul_apply, stoppedProcess_coe _ fun _ ↦ T,
    min_eq_left (min_le_right t T), jumpDiffusionDensityProcess_eq_exp hφ]
  simp only [S, jumpDiffusionPrice, compoundSum, Finset.sum_add_distrib]
  rw [mul_left_comm, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

/-- **Which of the new measures price the stock.** Under the hypotheses of
`isLocalMartingale_discounted_iff` the new measure prices the market of the stock up to `T` if and
only if `Λ ∫ (eˣ - 1) (1 + φ) dν = k + σ θ`. -/
theorem isPricingMeasure_market_iff_integral_mul [𝓕.IsComplete P] (hT : 0 < T)
    (hν : Integrable (fun x ↦ Real.exp x * (1 + φ x)) ν) {S₀ : ℝ} (hS₀ : S₀ ≠ 0) (r σ k : ℝ) :
    (h.market S₀ r σ k).IsPricingMeasure T Q ↔
      Λ * ∫ x, (Real.exp x - 1) * (1 + φ x) ∂ν = k + σ * θ := by
  obtain ⟨hQp, hQP, hPQ, -⟩ := h.isDensityProcess_jumpDiffusion hφm hφi hφ hQ
  rw [← h.martingale_discounted_iff hφm hφi hφ hQ hT hν hS₀ r σ k]
  have e : (fun t ↦ (h.market S₀ r σ k).deflated () (min t T)) = stoppedProcess
      (fun (t : ℝ≥0) ω ↦ Real.exp (-r * t) * jumpDiffusionPrice S₀ r σ k W N J t ω) fun _ ↦ T := by
    ext t ω
    rw [stoppedProcess_coe _ fun _ ↦ T, Market.deflated, neg_mul, Real.exp_neg, mul_comm,
      ← div_eq_mul_inv]
    simp only [market, JumpDiffusionProcess.market, jumpDiffusionPrice, sub_mul]
  exact ⟨fun h1 ↦ e ▸ h1.martingale (), fun h1 ↦ ⟨hQp, hQP.trim _, hPQ.trim _, fun _ ↦ e ▸ h1⟩⟩

/-- **The premia of a pricing measure.** Let `𝓕` be complete, `φ > -1` measurable with
`∫ |φ| dν < ∞`, and let `Q` have the density `Z_T` for a `T > 0`. Let `∫ eˣ dν` and `∫ eˣ |φ| dν` be
finite and `S₀ ≠ 0`. Then `Q` prices the market of the stock up to `T` if and only if the expected
excess return of the stock, `Λ ∫ (eˣ - 1) dν - k`, is the premium `σ θ` for the diffusion plus the
premium `-Λ ∫ (eˣ - 1) φ dν` for the jumps. -/
theorem isPricingMeasure_market_iff [𝓕.IsComplete P] (hT : 0 < T)
    (hν : Integrable Real.exp ν) (hνφ : Integrable (fun x ↦ Real.exp x * φ x) ν) {S₀ : ℝ}
    (hS₀ : S₀ ≠ 0) (r σ k : ℝ) :
    (h.market S₀ r σ k).IsPricingMeasure T Q ↔
      Λ * ∫ x, (Real.exp x - 1) ∂ν - k = σ * θ - Λ * ∫ x, (Real.exp x - 1) * φ x ∂ν := by
  have h1 : Integrable (fun x ↦ Real.exp x - 1) ν := hν.sub (integrable_const 1)
  have h2 : Integrable (fun x ↦ (Real.exp x - 1) * φ x) ν := by
    simp only [sub_mul, one_mul]
    exact hνφ.sub hφi
  rw [h.isPricingMeasure_market_iff_integral_mul hφm hφi hφ hQ hT
    (by simp only [mul_add, mul_one]; exact hν.add hνφ) hS₀ r σ k]
  simp only [mul_add, mul_one]
  rw [integral_add h1 h2]
  constructor <;> intro h3 <;> linarith

omit hQ in
/-- **Every jump intensity belongs to a pricing measure.** Let `𝓕` be complete, `σ ≠ 0`, `S₀ ≠ 0`
and `T > 0`, let `φ > -1` be measurable, and let `∫ |φ| dν` and `∫ eˣ (1 + φ) dν` be finite. Then
the market of the stock has a pricing measure `Q` up to `T` under which jumps of size `x` come with
the intensity `Λ (1 + φ x) ν(dx)`: for every measurable `f` with `∫ |f| (1 + φ) dν < ∞` the process
`∑_{i < N_t} f (J_i) - Λ (∫ f (1 + φ) dν) t`, stopped at `T`, is a martingale for `Q`, and
`𝔼_Q ∑_{i < N_T} f (J_i) = Λ T ∫ f (1 + φ) dν`. -/
theorem exists_isPricingMeasure [𝓕.IsComplete P] (hT : 0 < T)
    (hν : Integrable (fun x ↦ Real.exp x * (1 + φ x)) ν) {S₀ σ : ℝ} (hS₀ : S₀ ≠ 0) (hσ : σ ≠ 0)
    (r k : ℝ) : ∃ Q, (h.market S₀ r σ k).IsPricingMeasure T Q ∧
      ∀ f : ℝ → ℝ, Measurable f → Integrable (fun x ↦ f x * (1 + φ x)) ν →
        Martingale (stoppedProcess (fun (t : ℝ≥0) ω ↦ compoundSum (N t) (fun i ω ↦ f (J i ω)) ω
          - Λ * (∫ x, f x * (1 + φ x) ∂ν) * t) fun _ ↦ T) 𝓕 Q ∧
        ∫ ω, compoundSum (N T) (fun i ω ↦ f (J i ω)) ω ∂Q = Λ * T * ∫ x, f x * (1 + φ x) ∂ν :=
  ⟨_, (h.isPricingMeasure_market_iff_integral_mul hφm hφi hφ rfl hT hν hS₀ r σ k
      (θ := (Λ * ∫ x, (Real.exp x - 1) * (1 + φ x) ∂ν - k) / σ)).2 (by
      rw [mul_div_cancel₀ _ hσ, add_sub_cancel]),
    fun _ hf hfi ↦ ⟨h.martingale_compoundSum_sub hφm hφi hφ rfl hT hf hfi,
      h.integral_compoundSum_withDensity hφm hφi hφ rfl hT hf hfi⟩⟩

end JumpDiffusionDrivers

end Density

end MathFinLib
