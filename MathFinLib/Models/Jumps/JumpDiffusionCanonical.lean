/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Models.Jumps.JumpDiffusionMixing
public import Mathlib.Probability.Independence.InfinitePi

/-!
# The canonical jump-diffusion model

`JumpDiffusionHyp` lists what the jump-diffusion results assume of a probability space: a
standard normal diffusion sample `Z`, a jump count `N ∼ Poisson(Λ)` and i.i.d. log-jump sizes
`Jᵢ`, with the count independent of the diffusion sample and the sizes, and the diffusion sample
independent of the sizes. Here `Λ` is the expected number of jumps to maturity (`λT` for a jump
rate `λ`). This file shows that the assumptions can be met for every `Λ` and every jump law `ν`:
on `ℝ × ℕ × (ℕ → ℝ)` with the product of `N(0, 1)`, `Poisson(Λ)` and the infinite product `ν^ℕ`
(`jumpDiffusionMeasure`), the coordinates satisfy them (`jumpDiffusionHyp_canonical`). So the
`JumpDiffusionHyp` theorems are not vacuous; their remaining hypotheses on the model are
conditions on `Λ` and `ν`, such as `∫ eˣ dν < ∞` (`integrable_exp_canonical_jump`). With Gaussian
jumps the same model is Merton's (`JumpDiffusionHyp.call_eq_mertonCallFormula`).

It also shows that the call depends on the model only through `Λ` and the law of the jumps. On
any probability space satisfying `JumpDiffusionHyp`, the jump sizes are i.i.d., so their sequence
has law `ν^ℕ`, with `ν` the law of `J₀`, and for `𝔼[e^{J₀}] < ∞` and `S₀, K, σ, T > 0` the call
is

  `∫ n, ∫ x, C_BS(S₀e^{−κ + ∑_{i<n} xᵢ}) dν^ℕ(x) dPoisson(Λ)(n)`

(`JumpDiffusionHyp.call_eq_integral_infinitePi`), Merton's formula for a general jump law with
the expectation over the jump sizes written against their law.

## Main definitions

* `jumpDiffusionMeasure`: the canonical law on `ℝ × ℕ × (ℕ → ℝ)`, the product of `N(0, 1)`,
  `Poisson(Λ)` and the i.i.d. product `ν^ℕ`: a diffusion sample, a jump count and the log-jump
  sizes.

## Main results

* `jumpDiffusionHyp_and_hasLaw_iff`: `JumpDiffusionHyp` with jumps of law `ν` says that the joint
  law of the diffusion sample, the count and the log-jump sizes is `jumpDiffusionMeasure Λ ν`.
* `jumpDiffusionHyp_canonical`: the coordinates of `ℝ × ℕ × (ℕ → ℝ)` under
  `N(0, 1) ⊗ Poisson(Λ) ⊗ ν^ℕ` satisfy `JumpDiffusionHyp`, and each jump size has law `ν`.
* `JumpDiffusionHyp.call_eq_integral_infinitePi`: the call as an integral against `Poisson(Λ)`
  and `ν^ℕ`.

## References

* [Cont and Tankov, *Financial Modelling with Jump Processes*][ContTankov2004]
* [R. C. Merton, *Option pricing when underlying stock returns are discontinuous*][Merton1976]

## Tags

jump-diffusion model, Poisson jump count, compound Poisson, log-jump sizes, Merton model,
independence hypotheses, MSC 91G20, MSC 60G51, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

/-- The canonical jump-diffusion law on `ℝ × ℕ × (ℕ → ℝ)`: a standard normal diffusion sample,
a `Poisson(Λ)` jump count and a sequence of log-jump sizes, i.i.d. of law `ν`, all independent. -/
noncomputable def jumpDiffusionMeasure (Λ : ℝ≥0) (ν : Measure ℝ) : Measure (ℝ × ℕ × (ℕ → ℝ)) :=
  (gaussianReal 0 1).prod ((poissonMeasure Λ).prod (Measure.infinitePi fun _ : ℕ ↦ ν))

instance isProbabilityMeasure_jumpDiffusionMeasure (Λ : ℝ≥0) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (jumpDiffusionMeasure Λ ν) := by
  unfold jumpDiffusionMeasure
  infer_instance

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω} {Λ : ℝ≥0} {Z : Ω → ℝ}
  {N : Ω → ℕ} {J : ℕ → Ω → ℝ}

/-- The jump sizes of a jump-diffusion form an i.i.d. sequence: their joint law is `ν^ℕ`, with
`ν` the law of `J₀`. -/
lemma JumpDiffusionHyp.map_jumps (h : JumpDiffusionHyp Q Λ Z N J) :
    Q.map (fun ω i ↦ J i ω) = Measure.infinitePi fun _ : ℕ ↦ Q.map (J 0) := by
  rw [h.J_indep.map_fun_eq_infinitePi_map₀' h.aemeasurable_J]
  congr 1
  funext i
  exact (h.J_ident i).map_eq

/-- **The hypotheses on a jump-diffusion are a statement about one law.** Random variables `Z`, `N`
and `J` satisfy `JumpDiffusionHyp`, with log-jump sizes of law `ν`, if and only if the joint law of
`(Z, N, (J 0, J 1, …))` is the canonical one, `jumpDiffusionMeasure Λ ν`. -/
theorem jumpDiffusionHyp_and_hasLaw_iff [IsProbabilityMeasure Q] {ν : Measure ℝ}
    [IsProbabilityMeasure ν] : (JumpDiffusionHyp Q Λ Z N J ∧ HasLaw (J 0) ν Q) ↔
      HasLaw (fun ω ↦ (Z ω, N ω, fun i ↦ J i ω)) (jumpDiffusionMeasure Λ ν) Q := by
  constructor
  · rintro ⟨h, hν⟩
    have hJ : HasLaw (fun ω i ↦ J i ω) (Measure.infinitePi fun _ : ℕ ↦ ν) Q :=
      ⟨h.aemeasurable_jumps, by rw [h.map_jumps, hν.map_eq]⟩
    exact h.Z_indep_jumps.hasLaw_prod h.Z_law (h.N_indep_J.hasLaw_prod h.N_law hJ)
  · intro h
    have hZ : HasLaw Z (gaussianReal 0 1) Q := measurePreserving_fst.fun_comp_hasLaw h
    have hNJ : HasLaw (fun ω ↦ (N ω, fun i ↦ J i ω))
        ((poissonMeasure Λ).prod (Measure.infinitePi fun _ : ℕ ↦ ν)) Q :=
      measurePreserving_snd.fun_comp_hasLaw h
    have hN : HasLaw N (poissonMeasure Λ) Q := measurePreserving_fst.fun_comp_hasLaw hNJ
    have hJ : HasLaw (fun ω i ↦ J i ω) (Measure.infinitePi fun _ : ℕ ↦ ν) Q :=
      measurePreserving_snd.fun_comp_hasLaw hNJ
    have hJi (i : ℕ) : HasLaw (J i) ν Q :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) i).fun_comp_hasLaw hJ
    have h1 : IndepFun Z (fun ω ↦ (N ω, fun i ↦ J i ω)) Q :=
      (indepFun_iff_hasLaw_prodMk_prod hZ hNJ).2 h
    have h2 : IndepFun N (fun ω i ↦ J i ω) Q := (indepFun_iff_hasLaw_prodMk_prod hN hJ).2 hNJ
    refine ⟨⟨hZ, hN, ?_, fun i ↦ (hJi i).identDistrib (hJi 0), h1.comp measurable_id measurable_snd,
      indepFun_prodMk_of_indepFun_prodMk hZ.aemeasurable hN.aemeasurable hJ.aemeasurable h1 h2⟩,
      hJi 0⟩
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀' fun i ↦ (hJi i).aemeasurable, hJ.map_eq]
    exact congrArg _ (funext fun i ↦ (hJi i).map_eq.symm)

/-- **The jump-diffusion model exists**, for every expected jump count `Λ` and every jump law `ν`:
under `jumpDiffusionMeasure Λ ν` the coordinates (the diffusion sample, the jump count and the
log-jump sizes) satisfy `JumpDiffusionHyp`, and each jump size has law `ν`. -/
theorem jumpDiffusionHyp_canonical (Λ : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    JumpDiffusionHyp (jumpDiffusionMeasure Λ ν) Λ (fun ω ↦ ω.1) (fun ω ↦ ω.2.1)
        (fun i ω ↦ ω.2.2 i) ∧
      ∀ i, HasLaw (fun ω : ℝ × ℕ × (ℕ → ℝ) ↦ ω.2.2 i) ν (jumpDiffusionMeasure Λ ν) := by
  obtain ⟨h, h0⟩ := jumpDiffusionHyp_and_hasLaw_iff.2
    (MeasurePreserving.id (jumpDiffusionMeasure Λ ν)).hasLaw
  exact ⟨h, fun i ↦ ⟨h.aemeasurable_J i, (h.J_ident i).map_eq.trans h0.map_eq⟩⟩

/-- On the canonical model the first log-jump size has exponential moment `∫ e^{θx} dν` at every
`θ`: it has law `ν`. -/
lemma integral_exp_mul_canonical_jump (Λ : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (θ : ℝ) :
    ∫ ω, rexp (θ * ω.2.2 0) ∂(jumpDiffusionMeasure Λ ν) = ∫ x, rexp (θ * x) ∂ν :=
  ((jumpDiffusionHyp_canonical Λ ν).2 0).integral_comp
    (measurable_const_mul θ).exp.aestronglyMeasurable

/-- On the canonical model `e^{θJ₀}` is integrable when `e^{θx}` is integrable under the jump
law. -/
lemma integrable_exp_mul_canonical_jump {Λ : ℝ≥0} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {θ : ℝ} (hν : Integrable (fun x ↦ rexp (θ * x)) ν) :
    Integrable (fun ω : ℝ × ℕ × (ℕ → ℝ) ↦ rexp (θ * ω.2.2 0)) (jumpDiffusionMeasure Λ ν) := by
  have hJ := (jumpDiffusionHyp_canonical Λ ν).2 0
  rw [← hJ.map_eq] at hν
  exact (integrable_map_measure (measurable_const_mul θ).exp.aestronglyMeasurable
    hJ.aemeasurable).1 hν

/-- On the canonical model the first log-jump size has exponential moment `∫ eˣ dν`
(`integral_exp_mul_canonical_jump` at `θ = 1`). -/
lemma integral_exp_canonical_jump (Λ : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ∫ ω, rexp (ω.2.2 0) ∂(jumpDiffusionMeasure Λ ν) = ∫ x, rexp x ∂ν := by
  simpa only [one_mul] using integral_exp_mul_canonical_jump Λ ν 1

/-- On the canonical model `e^{J₀}` is integrable when `eˣ` is integrable under the jump law
(`integrable_exp_mul_canonical_jump` at `θ = 1`). -/
lemma integrable_exp_canonical_jump {Λ : ℝ≥0} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : Integrable rexp ν) :
    Integrable (fun ω : ℝ × ℕ × (ℕ → ℝ) ↦ rexp (ω.2.2 0)) (jumpDiffusionMeasure Λ ν) := by
  simpa only [one_mul] using
    integrable_exp_mul_canonical_jump (Λ := Λ) (ν := ν) (θ := 1) (by simpa only [one_mul] using hν)

namespace JumpDiffusionHyp

/-- **The call depends only on `Λ` and the jump law.** For a jump-diffusion whose jump
sizes have law `ν = Q.map (J 0)`, the discounted expected call payoff is the integral, against
`Poisson(Λ)` for the count and `ν^ℕ` for the jump sizes, of the Black–Scholes price at the spot
`S₀e^{−κ + ∑_{i<n} xᵢ}`: Merton's formula for a general jump law (`call_poisson_mixture`) with
the expectation over the jump sizes written against their law (`map_jumps`). -/
theorem call_eq_integral_infinitePi (h : JumpDiffusionHyp Q Λ Z N J)
    (hJ : Integrable (fun ω ↦ rexp (J 0 ω)) Q) {S_0 K r σ T : ℝ} (hS_0 : 0 < S_0) (hK : 0 < K)
    (hσ : 0 < σ) (hT : 0 < T) (κ : ℝ) :
    ∫ ω, rexp (-r * T)
        * max (jumpDiffusionTerminal S_0 r σ T κ (Z ω) (N ω) (fun i ↦ J i ω) - K) 0 ∂Q
      = ∫ n, ∫ x, bsCallFormula K r σ (S_0 * rexp (-κ + ∑ i ∈ Finset.range n, x i)) T
          ∂(Measure.infinitePi fun _ : ℕ ↦ Q.map (J 0)) ∂(poissonMeasure Λ) := by
  rw [h.call_poisson_mixture hJ hS_0 hK hσ hT κ, ← h.map_jumps]
  refine integral_congr_ae (ae_of_all _ fun n ↦ ?_)
  have hg : Measurable fun x : ℕ → ℝ ↦ bsCallFormula K r σ (S_0 * rexp (-κ + ∑ i ∈ Finset.range n, x
    i)) T :=
    (measurable_bsCallFormula_spot K r σ T).comp (by fun_prop)
  exact (integral_map h.aemeasurable_jumps
    hg.aestronglyMeasurable).symm

/-- The mixture against the Poisson count and product jump law, in canonical call values. -/
theorem call_eq_integral_infinitePi_bsCallPrice (h : JumpDiffusionHyp Q Λ Z N J)
    (hJ : Integrable (fun ω ↦ rexp (J 0 ω)) Q) {S_0 K r σ T : ℝ} (hS_0 : 0 < S_0) (hK : 0 < K)
    (hσ : 0 < σ) (hT : 0 < T) (κ : ℝ) :
    ∫ ω, rexp (-r * T)
        * max (jumpDiffusionTerminal S_0 r σ T κ (Z ω) (N ω) (fun i ↦ J i ω) - K) 0 ∂Q
      = ∫ n, ∫ x, bsCallPrice K r σ (S_0 * rexp (-κ + ∑ i ∈ Finset.range n, x i)) T
          ∂(Measure.infinitePi fun _ : ℕ ↦ Q.map (J 0)) ∂(poissonMeasure Λ) := by
  have he (y : ℝ) : bsCallPrice K r σ (S_0 * rexp y) T = bsCallFormula K r σ (S_0 * rexp y) T :=
    bsCallPrice_eq_formula (mul_pos hS_0 (Real.exp_pos _)) hK hσ hT
  simpa only [he] using h.call_eq_integral_infinitePi hJ hS_0 hK hσ hT κ

end JumpDiffusionHyp

end MathFinLib
