/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.SDE.ItoExpectation
public import MathFinLib.Probability.Brownian.Ito.TimeMeasureIntegral
public import MathFinLib.Probability.Gaussian.WeakForwardUniqueness
public import Mathlib.MeasureTheory.Function.FactorsThrough

/-! # Gyöngy mimicry — the generator-matching core and the weak forward equation

Bagaria ch. 9 / Thm 9.6 (Gyöngy 1986): for an Itô process `dX_t = β_t dt + ∑ⱼ δʲ_t dW^j_t` with
bounded adapted `β, δ` and uniformly nondegenerate diffusion (`∑ⱼ (δʲ_t)² ≥ λ > 0`), the Markov
diffusion with coefficients
`a(t, x) = 𝔼[β_t | X_t = x]`, `b²(t, x) = 𝔼[∑ⱼ (δʲ_t)² | X_t = x]` has the same one-time
marginals as `X`. The existence and uniqueness of the mimicking diffusion `Y` (an SDE with
merely-measurable coefficients, which neither `LipschitzSolution.lean` nor `HolderSolution.lean`
covers) are not proved; this module proves the generator-matching part of the argument and states
the mimicry under a flow-uniqueness hypothesis.

The process is given by its Itô differential (`HasItoDifferential`) on any filtration, for a finite
family of Brownian motions, with bounded path-continuous coefficients
(`IsBoundedCoeffItoProcess`). Its marginals then satisfy, by Itô's formula in the mean,

  `𝔼[f(X_s)] = 𝔼[f(X_0)] + ∫₀ˢ 𝔼[f'(X_u) β_u + ½ f''(X_u) ∑ⱼ (δʲ_u)²] du`

for `f` of class `C²` with bounded `f'`, `f''`, and conditioning on `X_u` replaces the coefficients
by functions of the state.

## Main definitions

* `IsBoundedCoeffItoProcess hB T X β δ`: `dX = β dt + ∑ⱼ δʲ dBʲ` on `[0, T]`, with `β`,
  `δʲ` bounded, `X`, `β`, `δʲ` measurable at each time with continuous paths, and `X_0`
  integrable.
* `sigmaGen`: `σ(X_t)`, the pullback of the Borel σ-algebra along `X t`.
* `driftCoeff`, `diffCoeffSq`: the Gyöngy coefficients `a_t = 𝔼[β_t | σ(X_t)]` and
  `b²_t = 𝔼[∑ⱼ (δʲ_t)² | σ(X_t)]`.
* `generatorIntegrand`: `f'(X_s) β_s + ½ f''(X_s) ∑ⱼ (δʲ_s)²`, the drift of `f(X_s)`.
* `reindexed`: the real-time reindexing `s ↦ X (max s 0)` of an `ℝ≥0`-indexed process.

## Main results

* `tower_identity`, `expectation_beta_eq_a`, `expectation_deltaSq_eq_b2`: the generator-matching
  identities.
* `IsBoundedCoeffItoProcess.lintegral_runningSup_ne_top`, `IsBoundedCoeffItoProcess.integrable`:
  the maximum of `|X|` on `[0, T]` is integrable.
* `IsBoundedCoeffItoProcess.integral_comp_eq`: the mean of `f(X_s)`, `s ≤ T`.
* `marginal_flow_weak_equation`, `marginal_flow_weak_equation_fn`: the weak forward equation, as a
  derivative in `t ∈ (0, T)`, with the conditional expectations and with Borel coefficient
  functions `â`, `b̂²`.
* `exists_driftCoeff_fn`, `exists_diffCoeffSq_fn`: the coefficient functions exist (Doob–Dynkin).
* `gyongy_mimicry_gated`: one-time-marginal mimicry of `X` by a given `Y`, under a
  flow-uniqueness hypothesis stated for `MathFinLib.IsWeakForwardFlow`.
* `gyongy_mimicry_const`: the same at constant coefficients, where that hypothesis is
  `MathFinLib.weakForwardUniqueConst`.

## Tags

Gyöngy theorem, mimicking theorem, Markovian projection, local volatility, forward equation,
Fokker–Planck, marginal distributions, MSC 60J60, MSC 60H30, MSC 91G20
-/

@[expose] public section

namespace MathFinLib.GyongyMimicry

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.FilteredIto.CommonNoise (IsBrownianFamily)
open MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open scoped NNReal ENNReal

section Smoothness

/-- From `ContDiff ℝ 2 f` plus the two `HasDerivAt` links pinning `f'` and `f''` as the
first and second derivatives of `f`, the second derivative `f''` is continuous — the `C²`
half (continuous second derivative) of the test-function class of Bagaria ch. 9 / Thm 9.6's
proof. No `Measurable f''` hypothesis is needed: measurability of `f''`
(and of `f'' ∘ X_t`, see `GyongyMimicry.measurable_f2_comp`) is *derived* from the smoothness
package.

Route: `contDiff_succ_iff_deriv` turns `ContDiff ℝ 2 f` into `ContDiff ℝ 1 (deriv f)`;
`ContDiff.continuous_deriv` then makes `deriv (deriv f)` continuous; the two `HasDerivAt`
chains identify `deriv f = f'` and `deriv f' = f''` by `funext`. -/
theorem continuous_f2_of_contDiff2 {f f' f'' : ℝ → ℝ} (h2 : ContDiff ℝ 2 f)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x) :
    Continuous f'' := by
  have h1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp h2).2.2
  have hderivf : deriv f = f' := funext fun x => (hf x).deriv
  have hderivf' : deriv f' = f'' := funext fun x => (hf' x).deriv
  rw [← hderivf', ← hderivf]
  exact h1.continuous_deriv le_rfl

/-- `ContDiff ℝ 2 g` follows from the three-step `HasDerivAt` chain `g, g', g'', g'''`: the
converse of `continuous_f2_of_contDiff2`. -/
lemma contDiff_two_of_hasDerivAt_chain {g g' g'' g''' : ℝ → ℝ}
    (h1 : ∀ x, HasDerivAt g (g' x) x) (h2 : ∀ x, HasDerivAt g' (g'' x) x)
    (h3 : ∀ x, HasDerivAt g'' (g''' x) x) : ContDiff ℝ 2 g := by
  have hderivg : deriv g = g' := funext fun x => (h1 x).deriv
  have hderivg' : deriv g' = g'' := funext fun x => (h2 x).deriv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x => (h1 x).differentiableAt, by simp, ?_⟩
  rw [hderivg, contDiff_one_iff_deriv, hderivg']
  exact ⟨fun x => (h2 x).differentiableAt,
    continuous_iff_continuousAt.2 fun x => (h3 x).differentiableAt.continuousAt⟩

end Smoothness

section Setup

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- `σ(X_t)`: the pullback of Borel measurability along `X t` — the σ-algebra generated by
the time-`t` marginal variable (the "condition on `X_t`" of Thm 9.6). -/
abbrev sigmaGen (X : ℝ → Ω → ℝ) (t : ℝ) : MeasurableSpace Ω :=
  Real.measurableSpace.comap (X t)

/-- `σ(X_t)` is a sub-σ-algebra of the ambient one as soon as `X t` is measurable. -/
theorem sigmaGen_le (X : ℝ → Ω → ℝ) (t : ℝ) (hX : Measurable (X t)) :
    sigmaGen X t ≤ mΩ :=
  hX.comap_le

/-- Gyöngy's drift coefficient at time `t`, as a random variable:
`a_t = 𝔼[β_t | σ(X_t)]`. (A conditional expectation is defined only up to μ-a.e.
equality; all statements below integrate, so the representative is irrelevant.) -/
noncomputable def driftCoeff (μ : Measure Ω) (X β : ℝ → Ω → ℝ) (t : ℝ) : Ω → ℝ :=
  μ[β t | sigmaGen X t]

/-- Gyöngy's squared-diffusion coefficient: `b²_t = 𝔼[∑ⱼ (δʲ_t)² | σ(X_t)]`. -/
noncomputable def diffCoeffSq {J : Type*} [Fintype J] (μ : Measure Ω) (X : ℝ → Ω → ℝ)
    (δ : J → ℝ → Ω → ℝ) (t : ℝ) : Ω → ℝ :=
  μ[fun ω => ∑ j, δ j t ω * δ j t ω | sigmaGen X t]

omit mΩ in
/-- Elementary Doob–Dynkin half: `f ∘ X` is `σ(X)`-measurable for Borel-measurable `f`.
One line from the definition of `MeasurableSpace.comap`. (The full factorization form of
Doob–Dynkin in this Mathlib rev is `MeasureTheory.StronglyMeasurable.exists_eq_measurable_comp`.) -/
theorem measurable_comp_comap {X : Ω → ℝ} {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable[Real.measurableSpace.comap X] (fun ω => f (X ω)) := by
  intro s hs
  exact ⟨f ⁻¹' s, MeasurableSet.preimage hs hf, rfl⟩

omit mΩ in
/-- `f ∘ X t` is `σ(X_t)`-strongly-measurable for Borel `f` — the fact that licenses
`f'(X_t)` "passing through" the conditional expectation in Thm 9.6's proof. -/
theorem stronglyMeasurable_test (X : ℝ → Ω → ℝ) (t : ℝ) {f : ℝ → ℝ}
    (hf : Measurable f) : StronglyMeasurable[sigmaGen X t] (fun ω => f (X t ω)) :=
  (measurable_comp_comap hf).stronglyMeasurable

/-- **Measurability of `f'' ∘ X`** (derived, not hypothesized):
continuity of `f''` (obtained from `ContDiff ℝ 2 f` via
`GyongyMimicry.continuous_f2_of_contDiff2`) composed with the measurability of `X` gives Borel
measurability of `f'' ∘ X`. -/
theorem measurable_f2_comp {X : Ω → ℝ} (hX : Measurable X) {f'' : ℝ → ℝ}
    (hf''cont : Continuous f'') : Measurable (fun ω => f'' (X ω)) :=
  hf''cont.measurable.comp hX

/-- Bounded measurable functions are integrable under a probability measure (the standing
hypothesis on `μ` in this section). -/
theorem integrable_of_bounded {g : Ω → ℝ} (hg : Measurable g) (C : ℝ) (hC : ∀ ω, |g ω| ≤ C) :
    Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable C
    (Eventually.of_forall fun ω => by simpa using hC ω)

/-- **The tower identity** — the engine of Gyöngy's proof (Bagaria ch. 9 / Thm 9.6, the
"condition on `X_t`" step): an `m`-measurable factor `h` crosses the conditional
expectation, `𝔼[h · g] = 𝔼[h · 𝔼[g | m]]`. -/
theorem tower_identity {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {h g : Ω → ℝ}
    (hh : StronglyMeasurable[m] h) (hgh : Integrable (h * g) μ) (hg : Integrable g μ) :
    ∫ ω, h ω * g ω ∂μ = ∫ ω, h ω * μ[g | m] ω ∂μ := by
  calc ∫ ω, h ω * g ω ∂μ
      = ∫ ω, μ[h * g | m] ω ∂μ := (integral_condExp hm).symm
    _ = ∫ ω, h ω * μ[g | m] ω ∂μ :=
        integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hh hgh hg)

end Setup

section Matching

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype J]

/-- **Generator matching, drift** (Bagaria ch. 9 / Thm 9.6, first tower step):
`𝔼[f'(X_t) · β_t] = 𝔼[f'(X_t) · a_t]` — `f'(X_t)` is a function of `X_t` alone, so it
passes through the conditional expectation as a constant. -/
theorem expectation_beta_eq_a {X β : ℝ → Ω → ℝ} (t : ℝ) (hX : Measurable (X t))
    (hβ : Integrable (β t) μ) {f' : ℝ → ℝ} (hf' : Measurable f') {C : ℝ} (hC : ∀ x, |f' x| ≤ C) :
    ∫ ω, f' (X t ω) * β t ω ∂μ = ∫ ω, f' (X t ω) * driftCoeff μ X β t ω ∂μ :=
  tower_identity (sigmaGen_le X t hX) (stronglyMeasurable_test X t hf')
    (hβ.bdd_mul (hf'.comp hX).aestronglyMeasurable (ae_of_all _ fun _ => hC _)) hβ

/-- **Generator matching, diffusion** (Bagaria ch. 9 / Thm 9.6, second tower step):
`𝔼[f''(X_t) · ∑ⱼ (δʲ_t)²] = 𝔼[f''(X_t) · b²_t]`. -/
theorem expectation_deltaSq_eq_b2 {X : ℝ → Ω → ℝ} {δ : J → ℝ → Ω → ℝ} (t : ℝ)
    (hX : Measurable (X t)) (hδ : Integrable (fun ω => ∑ j, δ j t ω * δ j t ω) μ) {f'' : ℝ → ℝ}
    (hf'' : Measurable f'') {C : ℝ} (hC : ∀ x, |f'' x| ≤ C) :
    ∫ ω, f'' (X t ω) * ∑ j, δ j t ω * δ j t ω ∂μ
      = ∫ ω, f'' (X t ω) * diffCoeffSq μ X δ t ω ∂μ :=
  tower_identity (sigmaGen_le X t hX) (stronglyMeasurable_test X t hf'')
    (hδ.bdd_mul (hf''.comp hX).aestronglyMeasurable (ae_of_all _ fun _ => hC _)) hδ

end Matching

section Process

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype J] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

/-- **An Itô process with bounded coefficients**: `dX = β dt + ∑ⱼ δʲ dBʲ` on `[0, T]`, with `β`
and the `δʲ` bounded, `X`, `β`, `δʲ` measurable at each time with continuous paths, and `X_0`
integrable. The filtration is any one for which `B` is a Brownian family. -/
structure IsBoundedCoeffItoProcess (hB : IsBrownianFamily B ℱ μ) (T : ℝ≥0) (X β : ℝ≥0 → Ω → ℝ)
    (δ : J → ℝ≥0 → Ω → ℝ) : Prop where
  ito : HasItoDifferential hB T X β δ
  continuous_noise : ∀ j ω, Continuous fun t => B j t ω
  measurable_state : ∀ t, Measurable (X t)
  continuous_state : ∀ ω, Continuous fun t => X t ω
  integrable_init : Integrable (X 0) μ
  measurable_drift : ∀ t, Measurable (β t)
  continuous_drift : ∀ ω, Continuous fun t => β t ω
  bdd_drift : ∃ C, ∀ t ω, |β t ω| ≤ C
  measurable_diffusion : ∀ j t, Measurable (δ j t)
  continuous_diffusion : ∀ j ω, Continuous fun t => δ j t ω
  bdd_diffusion : ∃ C, ∀ j t ω, |δ j t ω| ≤ C

/-- The drift of `f(X)`: `f'(X_s) β_s + ½ f''(X_s) ∑ⱼ (δʲ_s)²`. -/
noncomputable def generatorIntegrand (X β : ℝ≥0 → Ω → ℝ) (δ : J → ℝ≥0 → Ω → ℝ) (f' f'' : ℝ → ℝ)
    (s : ℝ≥0) (ω : Ω) : ℝ :=
  f' (X s ω) * β s ω + 1 / 2 * (f'' (X s ω) * ∑ j, δ j s ω * δ j s ω)

/-- The real-time reindexing of an `ℝ≥0`-indexed process: negative real times are
identified with `0` (`X_{t⁺} = X_{max t 0}`). -/
abbrev reindexed {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (s : ℝ) (ω : Ω) : ℝ := X (Real.toNNReal s) ω

namespace IsBoundedCoeffItoProcess

variable {hB : IsBrownianFamily B ℱ μ} {T : ℝ≥0} {X β : ℝ≥0 → Ω → ℝ} {δ : J → ℝ≥0 → Ω → ℝ}
  (h : IsBoundedCoeffItoProcess hB T X β δ) {f f' f'' : ℝ → ℝ} {C1 C2 : ℝ}
include h

/-- The squared diffusion coefficient is bounded. -/
theorem bdd_diffusionSq : ∃ C, ∀ t ω, |∑ j, δ j t ω * δ j t ω| ≤ C := by
  obtain ⟨C, hC⟩ := h.bdd_diffusion
  refine ⟨∑ _j : J, C * C, fun t ω => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => ?_)⟩
  rw [abs_mul]
  exact mul_self_le_mul_self (abs_nonneg _) (hC j t ω)

/-- The drift coefficient is integrable at each time. -/
theorem integrable_drift (t : ℝ≥0) : Integrable (β t) μ := by
  obtain ⟨C, hC⟩ := h.bdd_drift
  exact .of_bound (h.measurable_drift t).aestronglyMeasurable C (ae_of_all _ fun ω => hC t ω)

/-- The squared diffusion coefficient is integrable at each time. -/
theorem integrable_diffusionSq (t : ℝ≥0) :
    Integrable (fun ω => ∑ j, δ j t ω * δ j t ω) μ := by
  obtain ⟨C, hC⟩ := h.bdd_diffusionSq
  exact .of_bound (Finset.measurable_fun_sum _ fun j _ =>
    (h.measurable_diffusion j t).mul (h.measurable_diffusion j t)).aestronglyMeasurable C
    (ae_of_all _ fun ω => hC t ω)

theorem exists_abs_generatorIntegrand_le (hg1 : ∀ x, |f' x| ≤ C1) (hg2 : ∀ x, |f'' x| ≤ C2) :
    ∃ C, ∀ s ω, |generatorIntegrand X β δ f' f'' s ω| ≤ C := by
  obtain ⟨Cβ, hβ⟩ := h.bdd_drift
  obtain ⟨Cδ, hδ⟩ := h.bdd_diffusionSq
  refine ⟨C1 * Cβ + 1 / 2 * (C2 * Cδ), fun s ω => (abs_add_le _ _).trans (add_le_add ?_ ?_)⟩
  · rw [abs_mul]
    exact mul_le_mul (hg1 _) (hβ s ω) (abs_nonneg _) ((abs_nonneg _).trans (hg1 0))
  · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hg2 _) (hδ s ω) (abs_nonneg _) ((abs_nonneg _).trans (hg2 0))) (by norm_num)

theorem measurable_generatorIntegrand (hf' : Measurable f') (hf'' : Measurable f'') (s : ℝ≥0) :
    Measurable (generatorIntegrand X β δ f' f'' s) :=
  ((hf'.comp (h.measurable_state s)).mul (h.measurable_drift s)).add
    (((hf''.comp (h.measurable_state s)).mul (Finset.measurable_fun_sum _ fun j _ =>
      (h.measurable_diffusion j s).mul (h.measurable_diffusion j s))).const_mul _)

theorem continuous_generatorIntegrand (hf' : Continuous f') (hf'' : Continuous f'') (ω : Ω) :
    Continuous fun s => generatorIntegrand X β δ f' f'' s ω :=
  ((hf'.comp (h.continuous_state ω)).mul (h.continuous_drift ω)).add
    (((hf''.comp (h.continuous_state ω)).mul (continuous_finsetSum _ fun j _ =>
      (h.continuous_diffusion j ω).mul (h.continuous_diffusion j ω))).const_mul _)

/-- The expected drift of `f(X)` is continuous in time, by dominated convergence. -/
theorem continuous_integral_generatorIntegrand (hf' : Continuous f') (hf'' : Continuous f'')
    (hg1 : ∀ x, |f' x| ≤ C1) (hg2 : ∀ x, |f'' x| ≤ C2) :
    Continuous fun s => ∫ ω, generatorIntegrand X β δ f' f'' s ω ∂μ := by
  obtain ⟨C, hC⟩ := h.exists_abs_generatorIntegrand_le hg1 hg2
  exact continuous_of_dominated
    (fun s => (h.measurable_generatorIntegrand hf'.measurable hf''.measurable
      s).aestronglyMeasurable)
    (fun s => ae_of_all _ fun ω => hC s ω) (integrable_const C)
    (ae_of_all _ (h.continuous_generatorIntegrand hf' hf''))

/-- **The maximum of an Itô process with bounded coefficients is integrable**: each noise integral
has a maximum in `L²` (Doob), and the drift is bounded. -/
theorem lintegral_runningSup_ne_top : ∫⁻ ω, runningSup (fun s => X s ω) T ∂μ ≠ ∞ := by
  have hBc := h.continuous_noise
  obtain ⟨x, a', σ', hσ', -, -, -, hae, hσe, he⟩ := h.ito
  obtain ⟨Cβ, hβ⟩ := h.bdd_drift
  obtain ⟨Cδ, hδ⟩ := h.bdd_diffusion
  let N (j : J) (ω : Ω) : ℝ≥0∞ :=
    runningSup (fun s => localItoMod (hB.filtered j) (hσ' j) s ω) T
  have hNm (j : J) : AEMeasurable (N j) μ := aemeasurable_runningSup
    (fun s => ((localItoMod_isStronglyPredictable (hB.filtered j) (hBc j) (hσ' j)).stronglyAdapted
      s |>.mono (ℱ.le s)).aestronglyMeasurable)
    (localItoMod_continuousOn (hB.filtered j) (hBc j) (hσ' j))
  have hN (j : J) : ∫⁻ ω, N j ω ∂μ ≠ ∞ := by
    have h2 : ∫⁻ ω, N j ω ^ 2 ∂μ ≠ ∞ := by
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (a := 4) ENNReal.ofNat_ne_top ?_)
        (lintegral_iSup_localItoMod_sq_le (hB.filtered j) (hBc j) (hσ' j) le_rfl)
      refine ne_top_of_le_ne_top (b := ∫⁻ _ : Ω, ∫⁻ _ in Ioc 0 T, ‖Cδ‖ₑ ^ 2 ∂timeMeasure ∂μ)
        ?_ (lintegral_mono_ae ?_)
      · simp only [lintegral_const, measure_univ, mul_one, Measure.restrict_apply_univ]
        exact ENNReal.mul_ne_top (ENNReal.pow_ne_top eNorm_ne_top) measure_Ioc_lt_top.ne
      · filter_upwards [hσe j] with ω hω
        refine lintegral_mono_ae (hω.mono fun s hs => pow_le_pow_left₀ zero_le ?_ 2)
        rw [hs, ← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal ((hδ j s ω).trans (le_abs_self _))
    have h1 : AEMeasurable (fun _ : Ω => (1 : ℝ≥0∞)) μ := aemeasurable_const
    refine ne_top_of_le_ne_top (b := ∫⁻ ω, (1 + N j ω ^ 2) ∂μ) ?_ (lintegral_mono fun ω => ?_)
    · rw [lintegral_add_left' h1]
      simpa using h2
    · rcases le_total (N j ω) 1 with h | h
      · exact h.trans le_self_add
      · exact (le_self_pow₀ h two_ne_zero).trans le_add_self
  have hpath : ∀ᵐ ω ∂μ, runningSup (fun s => X s ω) T
      ≤ ‖X 0 ω‖ₑ + ‖Cβ‖ₑ * timeMeasure (Ioc 0 T) + ∑ j, N j ω := by
    filter_upwards [he, hae, ae_all_iff.2 fun j =>
      localItoMod_zero_ae (hB.filtered j) (hBc j) (hσ' j)] with ω h1 h2 h3
    have h0 : X 0 ω = x ω := by
      rw [h1 0 zero_le]
      simp only [h3, Pi.zero_apply, Finset.sum_const_zero, AdaptedDrift.driftPath, Ioc_self,
        setIntegral_empty, add_zero]
    refine runningSup_le fun t ht => ?_
    rw [h1 t ht, ← h0]
    refine (eNorm_add_le _ _).trans (add_le_add ((eNorm_add_le _ _).trans (add_le_add le_rfl ?_))
      ((eNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
        enorm_le_runningSup (fun s => localItoMod (hB.filtered j) (hσ' j) s ω) ht)))
    refine (eNorm_integral_le_lintegral_eNorm _).trans
      ((lintegral_mono_set (Ioc_subset_Ioc_right ht)).trans ?_)
    rw [← setLIntegral_const]
    refine lintegral_mono_ae (h2.mono fun s hs => ?_)
    rw [hs, ← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((hβ s ω).trans (le_abs_self _))
  have hs : AEMeasurable (fun ω => ∑ j, N j ω) μ :=
    Finset.aemeasurable_fun_sum _ fun j _ => hNm j
  refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae hpath)
  rw [lintegral_add_right' _ hs, lintegral_add_right' _ aemeasurable_const,
    lintegral_finsetSum' _ fun j _ => hNm j]
  refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨?_, ?_⟩, ENNReal.sum_ne_top.2 fun j _ => hN j⟩
  · exact (hasFiniteIntegral_iff_eNorm.1 h.integrable_init.2).ne
  · rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.mul_ne_top eNorm_ne_top measure_Ioc_lt_top.ne

/-- The process is integrable at each time of the horizon. -/
theorem integrable {s : ℝ≥0} (hs : s ≤ T) : Integrable (X s) μ :=
  ⟨(h.measurable_state s).aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_eNorm]
    exact (lintegral_mono fun ω => enorm_le_runningSup (fun s => X s ω) hs).trans_lt
      h.lintegral_runningSup_ne_top.lt_top⟩

/-- **The mean of `f(X_s)`** (Itô's formula in the mean): for `f` of class `C²` with bounded `f'`
and `f''`, and `s ≤ T`,
`𝔼[f(X_s)] = 𝔼[f(X_0)] + ∫₀ˢ 𝔼[f'(X_u) β_u + ½ f''(X_u) ∑ⱼ (δʲ_u)²] du`. -/
theorem integral_comp_eq (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (h2 : ContDiff ℝ 2 f) (hg1 : ∀ x, |f' x| ≤ C1) (hg2 : ∀ x, |f'' x| ≤ C2) {s : ℝ≥0}
    (hs : s ≤ T) :
    ∫ ω, f (X s ω) ∂μ = ∫ ω, f (X 0 ω) ∂μ
      + ∫ u in Ioc 0 s, ∫ ω, generatorIntegrand X β δ f' f'' u ω ∂μ ∂timeMeasure := by
  have hBc := h.continuous_noise
  have hd : deriv f = f' := funext fun x => (hf x).deriv
  have hd' : deriv f' = f'' := funext fun x => (hf' x).deriv
  have hf'c : Continuous f' := continuous_iff_continuousAt.2 fun x => (hf' x).continuousAt
  have hf''c : Continuous f'' := continuous_f2_of_contDiff2 h2 hf hf'
  have hY := (h.ito.nullAugmentation hBc).comp_scalar hBc le_sup_right isOpen_univ h2.contDiffOn
    (ae_of_all _ fun _ _ _ => mem_univ _)
  rw [hd, hd'] at hY
  -- `f` grows at most linearly, so the maximum of `f(X)` is integrable
  have hC0 : 0 ≤ C1 + ‖f 0‖ := add_nonneg ((abs_nonneg _).trans (hg1 0)) (norm_nonneg _)
  have hL (y : ℝ) : ‖f y‖ ≤ (C1 + ‖f 0‖) * (‖y‖ + 1) := by
    have h3 := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (hf x).hasDerivWithinAt) (fun x _ => (Real.norm_eq_abs _).trans_le (hg1 x))
      (mem_univ 0) (mem_univ y)
    rw [sub_zero] at h3
    nlinarith [norm_sub_norm_le (f y) (f 0), norm_nonneg y, norm_nonneg (f 0),
      (abs_nonneg _).trans (hg1 0)]
  have hfX : ∫⁻ ω, runningSup (fun s => f (X s ω)) T ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top
      (b := ∫⁻ ω, (C1 + ‖f 0‖).toNNReal * (runningSup (fun s => X s ω) T + (1 : ℝ≥0)) ∂μ) ?_
      (lintegral_mono fun ω => runningSup_le fun u hu => ?_)
    · rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_add_right _ measurable_const]
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top
        (ENNReal.add_ne_top.2 ⟨h.lintegral_runningSup_ne_top, by simp⟩)
    · refine (enorm_le_mul_runningSup_add_one (f := fun s => X s ω) (t := u)
        (C := (C1 + ‖f 0‖).toNNReal) ((hL _).trans_eq ?_)).trans
        (mul_le_mul_right (add_le_add (runningSup_mono _ hu) le_rfl) _)
      rw [Real.coe_toNNReal _ hC0]
  obtain ⟨C, hC⟩ := h.exists_abs_generatorIntegrand_le hg1 hg2
  have ha : ∫⁻ ω, ∫⁻ u in Ioc 0 T, ‖generatorIntegrand X β δ f' f'' u ω‖ₑ ∂timeMeasure ∂μ
      ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _ : Ω, ∫⁻ _ in Ioc 0 T, ‖C‖ₑ ∂timeMeasure ∂μ) ?_
      (lintegral_mono fun ω => lintegral_mono fun u => ?_)
    · simp only [lintegral_const, measure_univ, mul_one, Measure.restrict_apply_univ]
      exact ENNReal.mul_ne_top eNorm_ne_top measure_Ioc_lt_top.ne
    · rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((hC u ω).trans (le_abs_self C))
  have key : ∫ ω, f (X s ω) ∂μ = ∫ ω, f (X 0 ω) ∂μ
      + ∫ ω, ∫ u in Ioc 0 s, generatorIntegrand X β δ f' f'' u ω ∂timeMeasure ∂μ := by
    have h3 := (HasItoDifferential.setIntegral_eq (hB := hB) hBc hY (fun u =>
      (h2.continuous.measurable.comp (h.measurable_state u)).aestronglyMeasurable) hfX ha
      zero_le hs MeasurableSet.univ).2
    simp only [setIntegral_univ] at h3
    exact h3
  have : IsFiniteMeasure (timeMeasure.restrict (Ioc 0 s)) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  rw [key, integral_integral_swap]
  refine .of_bound ?_ C (ae_of_all _ fun z => hC z.2 z.1)
  exact ((stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (u := fun u ω => generatorIntegrand X β δ f' f'' u ω)
    (h.continuous_generatorIntegrand hf'c hf''c) fun u => (h.measurable_generatorIntegrand
      hf'c.measurable hf''c.measurable u).stronglyMeasurable).comp_measurable
    measurable_swap).aestronglyMeasurable

/-- `integral_comp_eq` with the time integral taken on the real line. -/
theorem integral_comp_eq_intervalIntegral (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (h2 : ContDiff ℝ 2 f) (hg1 : ∀ x, |f' x| ≤ C1)
    (hg2 : ∀ x, |f'' x| ≤ C2) {s : ℝ} (hs : s ∈ Icc 0 (T : ℝ)) :
    ∫ ω, f (X s.toNNReal ω) ∂μ = ∫ ω, f (X 0 ω) ∂μ
      + ∫ x in (0)..s, ∫ ω, generatorIntegrand X β δ f' f'' x.toNNReal ω ∂μ := by
  rw [h.integral_comp_eq hf hf' h2 hg1 hg2 (Real.toNNReal_le_iff_le_coe.2 hs.2),
    ItoIntegralProcessGeneral.timeMeasure_Ioc_eq_interval
      (g := fun u => ∫ ω, generatorIntegrand X β δ f' f'' u ω ∂μ),
    Real.coe_toNNReal s hs.1]

/-- **Generator matching for the expected drift of `f(X)`**: conditioning on `X_x` replaces the
coefficients by the Gyöngy coefficients. -/
theorem integral_generatorIntegrand (hf' : Measurable f') (hf'' : Measurable f'')
    (hg1 : ∀ x, |f' x| ≤ C1) (hg2 : ∀ x, |f'' x| ≤ C2) (x : ℝ) :
    ∫ ω, generatorIntegrand X β δ f' f'' x.toNNReal ω ∂μ
      = (∫ ω, f' (X x.toNNReal ω) * driftCoeff μ (reindexed X) (reindexed β) x ω ∂μ)
        + 1 / 2 * ∫ ω, f'' (X x.toNNReal ω)
          * diffCoeffSq μ (reindexed X) (fun j => reindexed (δ j)) x ω ∂μ := by
  have h1 : Integrable (fun ω => f' (X x.toNNReal ω) * β x.toNNReal ω) μ :=
    (h.integrable_drift _).bdd_mul (hf'.comp (h.measurable_state _)).aestronglyMeasurable
      (ae_of_all _ fun _ => hg1 _)
  have h2 : Integrable (fun ω => f'' (X x.toNNReal ω)
      * ∑ j, δ j x.toNNReal ω * δ j x.toNNReal ω) μ :=
    (h.integrable_diffusionSq _).bdd_mul (hf''.comp (h.measurable_state _)).aestronglyMeasurable
      (ae_of_all _ fun _ => hg2 _)
  simp only [generatorIntegrand]
  rw [integral_add h1 (h2.const_mul _), integral_const_mul]
  congr 1
  · exact expectation_beta_eq_a (X := reindexed X) (β := reindexed β) x (h.measurable_state _)
      (h.integrable_drift _) hf' hg1
  · congr 1
    exact expectation_deltaSq_eq_b2 (X := reindexed X) (δ := fun j => reindexed (δ j)) x
      (h.measurable_state _) (h.integrable_diffusionSq _) hf'' hg2

/-- The same with Borel coefficient functions of the state. -/
theorem integral_generatorIntegrand_fn {afn bfn : ℝ → ℝ → ℝ}
    (hafn : ∀ s ω, driftCoeff μ (reindexed X) (reindexed β) s ω = afn s (X s.toNNReal ω))
    (hbfn : ∀ s ω, diffCoeffSq μ (reindexed X) (fun j => reindexed (δ j)) s ω
      = bfn s (X s.toNNReal ω))
    (hf' : Measurable f') (hf'' : Measurable f'') (hg1 : ∀ x, |f' x| ≤ C1)
    (hg2 : ∀ x, |f'' x| ≤ C2) (x : ℝ) :
    ∫ ω, generatorIntegrand X β δ f' f'' x.toNNReal ω ∂μ
      = (∫ ω, f' (X x.toNNReal ω) * afn x (X x.toNNReal ω) ∂μ)
        + 1 / 2 * ∫ ω, f'' (X x.toNNReal ω) * bfn x (X x.toNNReal ω) ∂μ := by
  simp only [h.integral_generatorIntegrand hf' hf'' hg1 hg2, hafn, hbfn]

end IsBoundedCoeffItoProcess

variable {hB : IsBrownianFamily B ℱ μ} {T : ℝ≥0} {X β : ℝ≥0 → Ω → ℝ} {δ : J → ℝ≥0 → Ω → ℝ}

/-- **The weak forward equation — the generator-matching core of Bagaria ch. 9 / Thm 9.6**: for
`t ∈ (0, T)` the marginal flow `s ↦ 𝔼[f(X_{s⁺})]` is differentiable, with derivative the
`(a, b²)`-generator of the Gyöngy coefficients,

  `d/dt 𝔼[f(X_t)] = 𝔼[f'(X_t) · a] + ½·𝔼[f''(X_t) · b²]`,
  `a = 𝔼[β_t | σ(X_t)]`, `b² = 𝔼[∑ⱼ (δʲ_t)² | σ(X_t)]`,

for `f` of class `C²` with bounded `f'`, `f''`. This is the computation whose
uniqueness-up-to-marginals content is Gyöngy's theorem; the mimicking diffusion's
existence is not proved (see the module docstring). -/
theorem marginal_flow_weak_equation (h : IsBoundedCoeffItoProcess hB T X β δ) {f f' f'' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (h2 : ContDiff ℝ 2 f) {C1 C2 : ℝ} (hg1 : ∀ x, |f' x| ≤ C1) (hg2 : ∀ x, |f'' x| ≤ C2)
    (t : ℝ) (ht : 0 < t) (htT : Real.toNNReal t < T) :
    HasDerivAt (fun s : ℝ => ∫ ω, f (X (Real.toNNReal s) ω) ∂μ)
      (∫ ω, f' (X (Real.toNNReal t) ω) * driftCoeff μ (reindexed X) (reindexed β) t ω ∂μ
        + 1 / 2 * ∫ ω, f'' (X (Real.toNNReal t) ω)
            * diffCoeffSq μ (reindexed X) (fun j => reindexed (δ j)) t ω ∂μ) t := by
  have hf'c : Continuous f' := continuous_iff_continuousAt.2 fun x => (hf' x).continuousAt
  have hf''c : Continuous f'' := continuous_f2_of_contDiff2 h2 hf hf'
  let u (x : ℝ) : ℝ := ∫ ω, generatorIntegrand X β δ f' f'' x.toNNReal ω ∂μ
  have hu : Continuous u :=
    (h.continuous_integral_generatorIntegrand hf'c hf''c hg1 hg2).comp continuous_real_toNNReal
  have htlT : t < (T : ℝ) := (Real.toNNReal_lt_iff_lt_coe ht.le).1 htT
  have heq : (fun s : ℝ => ∫ ω, f (X s.toNNReal ω) ∂μ)
      =ᶠ[𝓝 t] fun s => ∫ ω, f (X 0 ω) ∂μ + ∫ x in (0)..s, u x := by
    filter_upwards [Ioo_mem_nhds ht htlT] with s hs
    exact h.integral_comp_eq_intervalIntegral hf hf' h2 hg1 hg2 ⟨hs.1.le, hs.2.le⟩
  have key := ((intervalIntegral.integral_hasDerivAt_right (hu.intervalIntegrable 0 t)
    (hu.stronglyMeasurableAtFilter volume (𝓝 t)) hu.continuousAt).const_add
      (∫ ω, f (X 0 ω) ∂μ)).congr_of_eventuallyEq heq
  exact key.congr_deriv
    (h.integral_generatorIntegrand hf'c.measurable hf''c.measurable hg1 hg2 t)

end Process

/-!
# The Doob–Dynkin coefficient functions and the mimicry statement (Thm 9.6's Y-side)

The conditional-expectation coefficients `driftCoeff`/`diffCoeffSq` are upgraded to Borel
coefficient *functions* `â, b̂² : ℝ → ℝ → ℝ` via the Doob–Dynkin lemma
(`MeasureTheory.StronglyMeasurable.exists_eq_measurable_comp`) — the coefficients of
Thm 9.6 in `(t, x)` form. On top of it, `gyongy_mimicry_gated` — one-time-marginal
mimicry of `X` by a given `Y`, under a *flow-uniqueness hypothesis*
(the test-function form of martingale-problem uniqueness); `Y`'s existence with
merely-measurable coefficients and that uniqueness are not proved.
-/

section Fn

/-- The general Doob–Dynkin factorization step: a
`σ(X_t)`-strongly-measurable random variable is a Borel function of `X_t` — *pointwise*, with
a measurable version. This is `MeasureTheory.StronglyMeasurable.exists_eq_measurable_comp`
(Doob–Dynkin, `FactorsThrough.lean`) read at `sigmaGen X t = Real.measurableSpace.comap (X t)`
(the fit is exact: `Z := ℝ` is nonempty and completely metrizable), with the strongly
measurable factorization function upgraded to `Measurable` through ℝ's standard-Borel
structure. -/
private theorem exists_coeffFn_comp {Ω : Type*}
    (X : ℝ → Ω → ℝ) (g : Ω → ℝ) (t : ℝ) (hg : StronglyMeasurable[sigmaGen X t] g) :
    ∃ a : ℝ → ℝ, Measurable a ∧ ∀ ω, g ω = a (X t ω) := by
  obtain ⟨a, ha, haeq⟩ := hg.exists_eq_measurable_comp
  exact ⟨a, ha.measurable, fun ω => congrFun haeq ω⟩

/-- **Drift coefficient function**: Gyöngy's drift coefficient `a_t = 𝔼[β_t | σ(X_t)]` is a
Borel function of the current state, pointwise — the `(t, ·)`-section of Thm 9.6's
`a(t, x) = 𝔼[β_t | X_t = x]`. No hypothesis on the dynamics is needed. The bound on `a` holds only
almost everywhere and is not part of the statement. -/
theorem exists_driftCoeff_fn
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} {β : ℝ≥0 → Ω → ℝ} (t : ℝ) :
    ∃ a : ℝ → ℝ, Measurable a ∧ ∀ ω, driftCoeff μ (reindexed X) (reindexed β) t ω
      = a (reindexed X t ω) :=
  exists_coeffFn_comp (reindexed X) (driftCoeff μ (reindexed X) (reindexed β) t) t
    stronglyMeasurable_condExp

/-- **Squared-diffusion coefficient function**: the twin
of `GyongyMimicry.exists_driftCoeff_fn` for `b²_t = 𝔼[∑ⱼ (δʲ_t)² | σ(X_t)]`,
the `(t, ·)`-section of Thm 9.6's `b²(t, x)`. Nonnegativity holds only almost everywhere and is not
part of the statement. -/
theorem exists_diffCoeffSq_fn
    {Ω J : Type*} [Fintype J] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} {δ : J → ℝ≥0 → Ω → ℝ} (t : ℝ) :
    ∃ b : ℝ → ℝ, Measurable b ∧ ∀ ω,
      diffCoeffSq μ (reindexed X) (fun j => reindexed (δ j)) t ω = b (reindexed X t ω) :=
  exists_coeffFn_comp (reindexed X)
    (diffCoeffSq μ (reindexed X) (fun j => reindexed (δ j)) t) t stronglyMeasurable_condExp

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype J] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ} {hB : IsBrownianFamily B ℱ μ}
  {T : ℝ≥0} {X β : ℝ≥0 → Ω → ℝ} {δ : J → ℝ≥0 → Ω → ℝ}

/-- **The weak forward equation in coefficient-function form**: for `t ∈ (0, T)`,

  `d/dt 𝔼[f(X_t)] = 𝔼[f'(X_t) · â(t, X_t)] + ½ · 𝔼[f''(X_t) · b̂²(t, X_t)]`,

where `â, b̂² : ℝ → ℝ → ℝ` are any Borel coefficient *functions* representing the Gyöngy
coefficients pointwise (provided at every time by `GyongyMimicry.exists_driftCoeff_fn` and
`GyongyMimicry.exists_diffCoeffSq_fn`). -/
theorem marginal_flow_weak_equation_fn (h : IsBoundedCoeffItoProcess hB T X β δ)
    {afn bfn : ℝ → ℝ → ℝ}
    (hafn : ∀ s, Measurable (afn s) ∧ ∀ ω, driftCoeff μ (reindexed X) (reindexed β) s ω
      = afn s (X (Real.toNNReal s) ω))
    (hbfn : ∀ s, Measurable (bfn s) ∧ ∀ ω,
      diffCoeffSq μ (reindexed X) (fun j => reindexed (δ j)) s ω = bfn s (X (Real.toNNReal s) ω))
    {f f' f'' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (h2 : ContDiff ℝ 2 f) {C1 C2 : ℝ} (hg1 : ∀ x, |f' x| ≤ C1) (hg2 : ∀ x, |f'' x| ≤ C2)
    (t : ℝ) (ht : 0 < t) (htT : Real.toNNReal t < T) :
    HasDerivAt (fun s : ℝ => ∫ ω, f (X (Real.toNNReal s) ω) ∂μ)
      (∫ ω, f' (X (Real.toNNReal t) ω) * afn t (X (Real.toNNReal t) ω) ∂μ
        + 1 / 2 * ∫ ω, f'' (X (Real.toNNReal t) ω) * bfn t (X (Real.toNNReal t) ω) ∂μ) t := by
  simpa only [(hafn t).2, (hbfn t).2] using
    marginal_flow_weak_equation h hf hf' h2 hg1 hg2 t ht htT

/-! ### Mimicry under a flow-uniqueness hypothesis (the Thm 9.6 conclusion)

The mimicking process `Y` is given on its own probability space (`ν`), *not* constructed
(weak existence for merely-measurable coefficients is not proved); its dynamics enter as the
integrated forward identity `hyflow`, which suffices because the conclusion is
distributional. Uniqueness of measure-flow solutions of the deterministic-coefficient weak
forward equation is the explicit hypothesis `hgate`.

After `marginal_flow_weak_equation_fn` the forward equation's right-hand side
depends on the process only through its current one-time marginal, so the law flows
`s ↦ ν.map (Y s)` and `s ↦ μ.map (X_{s⁺})` both solve the *same* measure-level equation from
the same initial law, and `hgate` turns the two solutions into equal one-time marginals. -/

/-- **Thm 9.6's one-time-marginal mimicry, under a flow-uniqueness hypothesis.** Given

* (i) the Itô process `X` (`IsBoundedCoeffItoProcess`) with coefficient functions `afn = â`,
  `bfn = b̂²` (Borel, representing the Gyöngy coefficients pointwise);
* (ii) `hyflow` — the Y-side integrated forward identity for the test class: for every
  `C²` test function with bounded first, second and third derivatives,
  `∫ f(Y_s) = ∫ f(Y_0) +
  ∫_{(0,s]} (𝔼[f'(Y_x)·â(x, Y_x)] + ½ 𝔼[f''(Y_x)·b̂²(x, Y_x)]) dx` on `s ∈ (0, ↑T]`, together
  with the interval-integrability of that integrand on `[0, s]` (so the interval integral is
  not a junk value) — the expectation characterization of `dY = â(t,Y) dt + b(t,Y) dW`;
* (iii) `hY0law` — `Y_0` has the same law as `X_0` (`HasLaw` form);
* (iv) `hgate` — flow uniqueness: two flows solving `MathFinLib.IsWeakForwardFlow afn bfn T` (the
  weak forward equation of `GyongyMimicry.marginal_flow_weak_equation_fn` in
  integrated form, every test function of the class, with integrable generator) from the
  same initial law coincide on `(0, ↑T]`. For constant coefficients this is
  `MathFinLib.weakForwardUniqueConst`;

then at every `t ∈ (0, ↑T]` and every `C²` test `f`, `∫ f(Y_t) ∂ν = ∫ f(X_{t⁺}) ∂μ` — the
one-time marginals of `Y` mimic those of `X`.

No nondegeneracy of `δ` is assumed. Without it (Gyöngy's theorem needs `∑ⱼ (δʲ)² ≥ λ > 0`) the
forward equation with the merely measurable coefficients `â, b̂²` can have several
measure-flow solutions from the same initial law, and then `hgate` is false.

The conclusion is *measure-level* (`ρ s = η s`), so of the test-function data only
`h2 : ContDiff ℝ 2 f` (through the measurability of `f` in the `integral_map` transports) is
used for `f`. -/
theorem gyongy_mimicry_gated (h : IsBoundedCoeffItoProcess hB T X β δ)
    {Ω' : Type*} [mΩ' : MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    (Y : ℝ → Ω' → ℝ) (hYmeas : ∀ s, Measurable (Y s))
    {afn bfn : ℝ → ℝ → ℝ}
    (hafn : ∀ s, Measurable (afn s)) (hbfn : ∀ s, Measurable (bfn s))
    (hafnRep : ∀ (s : ℝ) (ω : Ω), driftCoeff μ (reindexed X) (reindexed β) s ω
      = afn s (X (Real.toNNReal s) ω))
    (hbfnRep : ∀ (s : ℝ) (ω : Ω),
      diffCoeffSq μ (reindexed X) (fun j => reindexed (δ j)) s ω = bfn s (X (Real.toNNReal s) ω))
    (hY0law : HasLaw (Y 0) (μ.map fun ω => X 0 ω) ν)
    (hyflow : ∀ (f f' f'' f''' : ℝ → ℝ) (C1 C2 C3 : ℝ),
      (∀ x, HasDerivAt f (f' x) x) → (∀ x, HasDerivAt f' (f'' x) x) → ContDiff ℝ 2 f →
      (∀ x, HasDerivAt f'' (f''' x) x) →
      (∀ x, |f' x| ≤ C1) → (∀ x, |f'' x| ≤ C2) → (∀ x, |f''' x| ≤ C3) →
      ∀ s ∈ Set.Ioc (0 : ℝ) (T : ℝ),
      (∫ ω, f (Y s ω) ∂ν = ∫ ω, f (Y 0 ω) ∂ν
        + ∫ x in (0)..s, ((∫ ω, f' (Y x ω) * afn x (Y x ω) ∂ν)
          + 1 / 2 * (∫ ω, f'' (Y x ω) * bfn x (Y x ω) ∂ν))) ∧
      IntervalIntegrable
        (fun x => (∫ ω, f' (Y x ω) * afn x (Y x ω) ∂ν)
          + 1 / 2 * (∫ ω, f'' (Y x ω) * bfn x (Y x ω) ∂ν)) volume 0 s)
    (hgate : ∀ (ρ η : ℝ → Measure ℝ),
      IsWeakForwardFlow afn bfn (T : ℝ) ρ → IsWeakForwardFlow afn bfn (T : ℝ) η →
      ρ 0 = η 0 → ∀ s ∈ Set.Ioc (0 : ℝ) (T : ℝ), ρ s = η s)
    {f : ℝ → ℝ} (h2 : ContDiff ℝ 2 f)
    (t : ℝ) (ht : 0 < t) (htT : t ≤ (T : ℝ)) :
    ∫ ω, f (Y t ω) ∂ν = ∫ ω, f (X (Real.toNNReal t) ω) ∂μ := by
  have hXm : ∀ s : ℝ, Measurable fun ω => X (Real.toNNReal s) ω := fun s =>
    h.measurable_state _
  have hfmeas : Measurable f := h2.continuous.measurable
  -- both law flows are probability flows
  have hρprob : ∀ s, IsProbabilityMeasure (Measure.map (Y s) ν) :=
    fun s ↦ (Measure.isProbabilityMeasure_map_iff (hYmeas s).aemeasurable).2 inferInstance
  have hηprob : ∀ s, IsProbabilityMeasure (Measure.map (fun ω => X (Real.toNNReal s) ω) μ) :=
    fun s ↦ (Measure.isProbabilityMeasure_map_iff (hXm s).aemeasurable).2 inferInstance
  -- the Y-side law flow solves the weak forward equation (map form), from `hyflow`
  have hρflow : IsWeakForwardFlow afn bfn (T : ℝ) (fun s => Measure.map (Y s) ν) := by
    refine ⟨hρprob, fun g g' g'' g''' C1 C2 C3 hgd1 hgd2 hgd4 hgb1 hgb2 hgb3 s hs => ?_⟩
    beta_reduce
    have hgd3 : ContDiff ℝ 2 g := contDiff_two_of_hasDerivAt_chain hgd1 hgd2 hgd4
    have hy := hyflow g g' g'' g''' C1 C2 C3 hgd1 hgd2 hgd3 hgd4 hgb1 hgb2 hgb3 s hs
    have hgm : Measurable g := hgd3.continuous.measurable
    have hgd' : Differentiable ℝ g' := fun x => (hgd2 x).differentiableAt
    have hgm' : Measurable g' := hgd'.continuous.measurable
    have hgm'' : Measurable g'' := (continuous_f2_of_contDiff2 hgd3 hgd1 hgd2).measurable
    have t1 : ∫ y, g y ∂(Measure.map (Y s) ν) = ∫ ω, g (Y s ω) ∂ν :=
      integral_map (hYmeas s).aemeasurable hgm.stronglyMeasurable.aestronglyMeasurable
    have t0 : ∫ y, g y ∂(Measure.map (Y 0) ν) = ∫ ω, g (Y 0 ω) ∂ν :=
      integral_map (hYmeas 0).aemeasurable hgm.stronglyMeasurable.aestronglyMeasurable
    have t2 : ∀ x : ℝ, (∫ y, g' y * afn x y ∂(Measure.map (Y x) ν))
        = (∫ ω, g' (Y x ω) * afn x (Y x ω) ∂ν) := fun x =>
      integral_map (hYmeas x).aemeasurable
        ((hgm'.mul (hafn x)).stronglyMeasurable.aestronglyMeasurable)
    have t3 : ∀ x : ℝ, (∫ y, g'' y * bfn x y ∂(Measure.map (Y x) ν))
        = (∫ ω, g'' (Y x ω) * bfn x (Y x ω) ∂ν) := fun x =>
      integral_map (hYmeas x).aemeasurable
        ((hgm''.mul (hbfn x)).stronglyMeasurable.aestronglyMeasurable)
    simp only [t0, t1, t2, t3]
    exact hy
  -- the X-side law flow solves the same equation (map form), from Itô's formula in the mean
  have hηflow : IsWeakForwardFlow afn bfn (T : ℝ)
      (fun s => Measure.map (fun ω => X (Real.toNNReal s) ω) μ) := by
    refine ⟨hηprob, fun g g' g'' g''' C1 C2 C3 hgd1 hgd2 hgd4 hgb1 hgb2 _ s hs => ?_⟩
    beta_reduce
    have hgd3 : ContDiff ℝ 2 g := contDiff_two_of_hasDerivAt_chain hgd1 hgd2 hgd4
    have hgm : Measurable g := hgd3.continuous.measurable
    have hgc' : Continuous g' := continuous_iff_continuousAt.2 fun x => (hgd2 x).continuousAt
    have hgc'' : Continuous g'' := continuous_f2_of_contDiff2 hgd3 hgd1 hgd2
    have hfn := h.integral_generatorIntegrand_fn hafnRep hbfnRep hgc'.measurable
      hgc''.measurable hgb1 hgb2
    have hx := h.integral_comp_eq_intervalIntegral hgd1 hgd2 hgd3 hgb1 hgb2
      (Set.Ioc_subset_Icc_self hs)
    have hxi := ((h.continuous_integral_generatorIntegrand hgc' hgc'' hgb1 hgb2).comp
      continuous_real_toNNReal).intervalIntegrable (μ := volume) 0 s
    simp only [Function.comp_def, hfn] at hx hxi
    have t1 : ∀ r : ℝ, ∫ y, g y ∂(Measure.map (fun ω => X (Real.toNNReal r) ω) μ)
        = ∫ ω, g (X (Real.toNNReal r) ω) ∂μ := fun r =>
      integral_map (hXm r).aemeasurable hgm.stronglyMeasurable.aestronglyMeasurable
    have t2 : ∀ x : ℝ, (∫ y, g' y * afn x y
          ∂(Measure.map (fun ω => X (Real.toNNReal x) ω) μ))
        = (∫ ω, g' (X (Real.toNNReal x) ω) * afn x (X (Real.toNNReal x) ω) ∂μ) := fun x =>
      integral_map (hXm x).aemeasurable
        ((hgc'.measurable.mul (hafn x)).stronglyMeasurable.aestronglyMeasurable)
    have t3 : ∀ x : ℝ, (∫ y, g'' y * bfn x y
          ∂(Measure.map (fun ω => X (Real.toNNReal x) ω) μ))
        = (∫ ω, g'' (X (Real.toNNReal x) ω) * bfn x (X (Real.toNNReal x) ω) ∂μ) := fun x =>
      integral_map (hXm x).aemeasurable
        ((hgc''.measurable.mul (hbfn x)).stronglyMeasurable.aestronglyMeasurable)
    simp only [t1, t2, t3]
    rw [Real.toNNReal_zero]
    exact ⟨hx, hxi⟩
  -- the initial laws agree (`Y₀` has the law of `X₀`)
  have h0 : Measure.map (Y 0) ν = Measure.map (fun ω => X (Real.toNNReal 0) ω) μ := by
    rw [Real.toNNReal_zero]
    exact hY0law.map_eq
  -- flow uniqueness: two flows solving the same equation from the same initial law coincide
  have hfin := hgate (fun s => Measure.map (Y s) ν)
    (fun s => Measure.map (fun ω => X (Real.toNNReal s) ω) μ) hρflow hηflow h0
    t ⟨ht, htT⟩
  -- read the measure equality through `integral_map`
  calc ∫ ω, f (Y t ω) ∂ν = ∫ y, f y ∂(Measure.map (Y t) ν) :=
        (integral_map (hYmeas t).aemeasurable
          hfmeas.stronglyMeasurable.aestronglyMeasurable).symm
    _ = ∫ y, f y ∂(Measure.map (fun ω => X (Real.toNNReal t) ω) μ) := by rw [hfin]
    _ = ∫ ω, f (X (Real.toNNReal t) ω) ∂μ :=
        integral_map (hXm t).aemeasurable hfmeas.stronglyMeasurable.aestronglyMeasurable

/-- **Thm 9.6's one-time-marginal mimicry at constant coefficients, with no gate hypothesis.**
`gyongy_mimicry_gated` at `afn ≡ b`, `bfn ≡ v`: its flow-uniqueness hypothesis `hgate` is
supplied by `MathFinLib.weakForwardUniqueConst`. The hypotheses are those of
`gyongy_mimicry_gated` with the coefficient functions replaced by the constants: the
conditional expectations `driftCoeff`, `diffCoeffSq` of `X` equal `b`, `v`
pointwise (`hafnRep`, `hbfnRep`), and `hyflow` is the Y-side forward identity with the
constants `b`, `v` (with interval-integrable integrand). The conclusion is that of
`gyongy_mimicry_gated`: `∫ f(Y_t) ∂ν = ∫ f(X_{t⁺}) ∂μ` for every `C²` test `f` and
`t ∈ (0, ↑T]`. -/
theorem gyongy_mimicry_const (h : IsBoundedCoeffItoProcess hB T X β δ)
    {Ω' : Type*} [mΩ' : MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    (Y : ℝ → Ω' → ℝ) (hYmeas : ∀ s, Measurable (Y s))
    {b v : ℝ}
    (hafnRep : ∀ (s : ℝ) (ω : Ω), driftCoeff μ (reindexed X) (reindexed β) s ω = b)
    (hbfnRep : ∀ (s : ℝ) (ω : Ω),
      diffCoeffSq μ (reindexed X) (fun j => reindexed (δ j)) s ω = v)
    (hY0law : HasLaw (Y 0) (μ.map fun ω => X 0 ω) ν)
    (hyflow : ∀ (f f' f'' f''' : ℝ → ℝ) (C1 C2 C3 : ℝ),
      (∀ x, HasDerivAt f (f' x) x) → (∀ x, HasDerivAt f' (f'' x) x) → ContDiff ℝ 2 f →
      (∀ x, HasDerivAt f'' (f''' x) x) →
      (∀ x, |f' x| ≤ C1) → (∀ x, |f'' x| ≤ C2) → (∀ x, |f''' x| ≤ C3) →
      ∀ s ∈ Set.Ioc (0 : ℝ) (T : ℝ),
      (∫ ω, f (Y s ω) ∂ν = ∫ ω, f (Y 0 ω) ∂ν
        + ∫ x in (0)..s, ((∫ ω, f' (Y x ω) * b ∂ν)
          + 1 / 2 * (∫ ω, f'' (Y x ω) * v ∂ν))) ∧
      IntervalIntegrable
        (fun x => (∫ ω, f' (Y x ω) * b ∂ν)
          + 1 / 2 * (∫ ω, f'' (Y x ω) * v ∂ν)) volume 0 s)
    {f : ℝ → ℝ} (h2 : ContDiff ℝ 2 f)
    (t : ℝ) (ht : 0 < t) (htT : t ≤ (T : ℝ)) :
    ∫ ω, f (Y t ω) ∂ν = ∫ ω, f (X (Real.toNNReal t) ω) ∂μ :=
  gyongy_mimicry_gated (afn := fun _ _ ↦ b) (bfn := fun _ _ ↦ v) h Y hYmeas
    (fun _ ↦ measurable_const) (fun _ ↦ measurable_const) hafnRep hbfnRep hY0law hyflow
    (fun _ _ hρ hη h0 ↦ weakForwardUniqueConst hρ hη h0) h2 t ht htT

end Fn

end MathFinLib.GyongyMimicry
