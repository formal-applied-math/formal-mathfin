/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import BrownianMotion.Gaussian.BrownianMotion
public import MathFinLib.Probability.Gaussian.GaussianMoments
public import MathFinLib.Probability.Jumps.ExpMartingaleIndepIncrements
public import MathFinLib.Probability.Martingales.MarkovMartingale

/-!
# Martingale properties of Brownian motion

For a filtered pre-Brownian motion `X`, the following are martingales w.r.t. the filtration `𝓕`:

* `X` itself (already provided as `IsPreBrownianReal.isMartingale` in
  `Gaussian/BrownianMotion.lean`)
* `t ↦ (X t)² − t`
* `t ↦ exp(α X_t − α² t / 2)` (Wald exponential), for any `α : ℝ`: the exponential martingale of
  the process `αX`, whose increments are independent of the past with Gaussian exponential
  moments (`MathFinLib.martingale_exp_sub_of_indep_increments`,
  `Probability/Jumps/ExpMartingaleIndepIncrements`)

`X` is also Markov for `𝓕`, so it is a Markov martingale
(`Probability/Martingales/MarkovMartingale`). The filtration is any one for which `X` is a filtered
pre-Brownian motion, the natural one in particular (`IsPreBrownianReal.isFilteredPreBrownian`).

## Main results

* `IsFilteredPreBrownian.congr`: an adapted modification of a filtered pre-Brownian motion is one
* `IsFilteredPreBrownian.isMarkovMartingale`: `X` is a Markov martingale for `𝓕`
* `IsFilteredPreBrownian.squareSubTime_isMartingale`
* `IsFilteredPreBrownian.waldExponential_isMartingale`

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  §2.5
* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], Lemma
  2.3.4
* [Y. F. Saporito, *Stochastic Processes*][Saporito], Proposition 4.3.6; Remark 5.1.6; Theorem 5.1.5

## Tags

Wald exponential, exponential martingale, Brownian motion, Doléans exponential, martingale,
Markov martingale, MSC 60J65, MSC 60G44
-/

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}

/-- **An adapted modification of a filtered pre-Brownian motion is one.** If `Y t = X t` almost
surely at each time and `Y` is adapted, then `Y` has the finite-dimensional laws of `X`
(`IsPreBrownianReal.congr`), and each increment `Y t − Y s` differs from `X t − X s` on a null set,
so it is independent of `𝓕 s` as well. -/
lemma IsFilteredPreBrownian.congr {Y : ℝ≥0 → Ω → ℝ} (hX : IsFilteredPreBrownian X 𝓕 P)
    (hY : StronglyAdapted 𝓕 Y) (h : ∀ t, X t =ᵐ[P] Y t) : IsFilteredPreBrownian Y 𝓕 P where
  toIsPreBrownianReal := hX.toIsPreBrownianReal.congr h
  stronglyAdapted := hY
  indep s t hst := by
    have hXi := hX.indep s t hst
    rw [Indep_iff] at hXi ⊢
    rintro _ C ⟨B, hB, rfl⟩ hC
    have he := ((h t).sub (h s)).symm.preimage B
    rw [measure_congr (he.inter (Filter.EventuallyEqSet.rfl (s := C))), measure_congr he]
    exact hXi _ _ ⟨B, hB, rfl⟩ hC

/-- **Brownian motion is a Markov martingale** for every filtration that makes it a filtered
pre-Brownian motion: its increments are independent of the past
(`MathFinLib.isMarkovProcess_of_indep_sub`). -/
theorem IsFilteredPreBrownian.isMarkovMartingale [IsProbabilityMeasure P]
    (hX : IsFilteredPreBrownian X 𝓕 P) : MathFinLib.IsMarkovMartingale X 𝓕 P where
  martingale := IsPreBrownianReal.isMartingale X 𝓕 P
  isMarkovProcess := MathFinLib.isMarkovProcess_of_indep_sub
    (fun t ↦ (hX.stronglyAdapted t).measurable) hX.indep

/-- The centred case of `MathFinLib.integral_exp_mul_gaussianReal`: for `α : ℝ` and `v : ℝ≥0`,
`∫ x, exp(α x) ∂(gaussianReal 0 v) = exp(α² v / 2)`; also consumed by `BrownianExpMoment`. -/
lemma integral_exp_mul_gaussianReal_zero (α : ℝ) (v : ℝ≥0) :
    ∫ x, Real.exp (α * x) ∂(gaussianReal 0 v) = Real.exp (α ^ 2 * (v : ℝ) / 2) := by
  rw [MathFinLib.integral_exp_mul_gaussianReal]
  ring_nf

/-- **Standard-normal MGF** via `HasLaw` transfer: `𝔼[exp(a·Z)] = exp(a²/2)` for
`Z ~ N(0,1)` — Mathlib's `mgf_gaussianReal` with `mgf` unfolded, kept as a rewrite handle. -/
lemma integral_exp_mul_stdNormal {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) (a : ℝ) :
    ∫ ω, Real.exp (a * Z ω) ∂P = Real.exp (a ^ 2 / 2) := by
  simpa using MathFinLib.integral_exp_mul_of_hasLaw_gaussianReal hZ a

/-- **The normalized exponential of a standard normal has mean one**: `𝔼[exp(a·Z − a²/2)] = 1`
for `Z ~ N(0,1)`, the mean-one density of an Esscher tilt (`integral_exp_mul_stdNormal`). -/
lemma integral_exp_mul_sub_sq_div_two_stdNormal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) (a : ℝ) :
    ∫ ω, Real.exp (a * Z ω - a ^ 2 / 2) ∂P = 1 := by
  have hpt : (fun ω ↦ Real.exp (a * Z ω - a ^ 2 / 2))
      = fun ω ↦ Real.exp (-(a ^ 2 / 2)) * Real.exp (a * Z ω) := by
    funext ω
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hpt, integral_const_mul, integral_exp_mul_stdNormal hZ, ← Real.exp_add]
  simp

/-- The MGF of an affine form in two independent standard normals:
`𝔼[exp(c + a Z₁ + b Z₂)] = exp(c + a²/2 + b²/2)`. -/
lemma integral_exp_affine_indep {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Z₁ Z₂ : Ω → ℝ}
    (h₁ : HasLaw Z₁ (gaussianReal 0 1) P) (h₂ : HasLaw Z₂ (gaussianReal 0 1) P)
    (hm₁ : Measurable Z₁) (hm₂ : Measurable Z₂) (hindep : IndepFun Z₁ Z₂ P) (c a b : ℝ) :
    ∫ ω, Real.exp (c + a * Z₁ ω + b * Z₂ ω) ∂P = Real.exp (c + a ^ 2 / 2 + b ^ 2 / 2) := by
  have hpt : (fun ω ↦ Real.exp (c + a * Z₁ ω + b * Z₂ ω))
      = fun ω ↦ Real.exp c * (Real.exp (a * Z₁ ω) * Real.exp (b * Z₂ ω)) := by
    funext ω; rw [← Real.exp_add, ← Real.exp_add, add_assoc]
  have hind : IndepFun (fun ω ↦ Real.exp (a * Z₁ ω)) (fun ω ↦ Real.exp (b * Z₂ ω)) P :=
    hindep.exp_mul a b
  have hprod : ∫ ω, Real.exp (a * Z₁ ω) * Real.exp (b * Z₂ ω) ∂P
      = Real.exp (a ^ 2 / 2) * Real.exp (b ^ 2 / 2) := by
    rw [← integral_exp_mul_stdNormal h₁ a, ← integral_exp_mul_stdNormal h₂ b]
    exact hind.integral_mul_eq_mul_integral (by fun_prop) (by fun_prop)
  rw [hpt, integral_const_mul, hprod, ← Real.exp_add, ← Real.exp_add, add_assoc]

namespace IsFilteredPreBrownian

variable [hX : IsFilteredPreBrownian X 𝓕 P] [IsFiniteMeasure P]

omit [IsFiniteMeasure P] in
/-- A measurable function of the increment `X_t − X_s` is independent of `𝓕_s`. The shared step
behind the Wald martingale (`α(X_t − X_s)`) and Brownian motion with drift as a jump-diffusion
(`IsFilteredPreBrownian.jumpDiffusionProcess`, increment `b(t − s) + σ(X_t − X_s)`). -/
lemma indep_comap_of_eq_comp_increment {s t : ℝ≥0} (hst : s ≤ t) {Z : Ω → ℝ} {f : ℝ → ℝ}
    (hf : Measurable f) (hZ : ∀ ω, Z ω = f (X t ω - X s ω)) :
    Indep (MeasurableSpace.comap Z inferInstance) (𝓕 s) P :=
  indep_of_indep_of_le_left (hX.indep s t hst)
    (MeasurableSpace.comap_le_comap_of_eq_comp f hf (funext hZ))

/-- For a Borel-measurable `φ : ℝ → ℝ` with `∫ φ (X_t ω − X_s ω) ∂P = c`, the
conditional expectation of `φ ∘ (X_t − X_s)` given `𝓕 s` is a.e. the constant
`c`. Captures the "increment is independent of the past, so functions of it
behave like deterministic constants under conditional expectation" pattern. -/
lemma condExp_comp_increment_eq_const {s t : ℝ≥0} (hst : s ≤ t)
    (h_meas_diff : Measurable (fun ω ↦ X t ω - X s ω))
    {φ : ℝ → ℝ} (hφ : Measurable φ) {c : ℝ}
    (h_int_eq : ∫ ω, φ (X t ω - X s ω) ∂P = c) :
    P[fun ω ↦ φ (X t ω - X s ω) | (𝓕 s : MeasurableSpace Ω)] =ᵐ[P] fun _ ↦ c := by
  have h_indep : Indep (MeasurableSpace.comap (fun ω ↦ X t ω - X s ω) (borel ℝ)) (𝓕 s) P :=
    hX.indep s t hst
  have hφ_comap :
      Measurable[MeasurableSpace.comap (fun ω ↦ X t ω - X s ω) (borel ℝ)]
        (fun ω ↦ φ (X t ω - X s ω)) :=
    hφ.comp (Measurable.of_comap_le le_rfl)
  have := condExp_indep_eq h_meas_diff.comap_le (𝓕.le s)
    hφ_comap.stronglyMeasurable h_indep
  rwa [h_int_eq] at this

/-- **Kernel 1**: the increment has zero conditional mean, `P[X_t − X_s | 𝓕_s] =ᵐ 0`. -/
lemma condExp_increment_eq_zero {s t : ℝ≥0} (hst : s ≤ t) :
    P[fun ω ↦ X t ω - X s ω | (𝓕 s : MeasurableSpace Ω)] =ᵐ[P] fun _ ↦ (0 : ℝ) := by
  have hL : HasLaw (X t - X s) (gaussianReal 0 (t - s)) P :=
    MathFinLib.hasLaw_increment hX.toIsPreBrownianReal hst
  have h : ∫ ω, (X t ω - X s ω) ∂P = 0 := by
    rw [show (fun ω ↦ X t ω - X s ω) = (X t - X s : Ω → ℝ) from rfl, hL.integral_eq,
      integral_id_gaussianReal]
  exact condExp_comp_increment_eq_const hst 
    ((((hX.stronglyAdapted t).mono (𝓕.le t)).measurable).sub
      ((hX.stronglyAdapted s).mono (𝓕.le s)).measurable)
    measurable_id h

/-- **Kernel 2**: the squared increment conditions on the elapsed time,
`P[(X_t − X_s)² | 𝓕_s] =ᵐ t − s`. -/
lemma condExp_increment_sq {s t : ℝ≥0} (hst : s ≤ t) :
    P[fun ω ↦ (X t ω - X s ω) ^ 2 | (𝓕 s : MeasurableSpace Ω)]
      =ᵐ[P] fun _ ↦ (t : ℝ) - s := by
  have hL : HasLaw (X t - X s) (gaussianReal 0 (t - s)) P :=
    MathFinLib.hasLaw_increment hX.toIsPreBrownianReal hst
  have h : ∫ ω, (X t ω - X s ω) ^ 2 ∂P = (t : ℝ) - s := by
    have h_change : ∫ ω, (X t ω - X s ω) ^ 2 ∂P = ∫ x, x ^ 2 ∂(gaussianReal 0 (t - s)) := by
      simpa [Function.comp] using hL.integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
    rw [h_change, MathFinLib.integral_sq_gaussianReal]
    exact NNReal.coe_sub hst
  exact condExp_comp_increment_eq_const hst 
    ((((hX.stronglyAdapted t).mono (𝓕.le t)).measurable).sub
      ((hX.stronglyAdapted s).mono (𝓕.le s)).measurable)
    (measurable_id.pow_const 2) h

/-- For a filtered pre-Brownian motion `X`, the process `t ↦ (X t)² − t` is a martingale
w.r.t. `𝓕`.

Decomposition: `(X_t)² = (X_s)² + 2 X_s (X_t − X_s) + (X_t − X_s)²`. The first summand is
`𝓕_s`-measurable; the cross term has zero conditional expectation by pull-out + independence;
the squared increment has conditional expectation `t − s` (its variance). -/
theorem squareSubTime_isMartingale :
    Martingale (fun t ω ↦ (X t ω) ^ 2 - (t : ℝ)) 𝓕 P := by
  refine ⟨fun u ↦ ?_, fun s t hst ↦ ?_⟩
  -- Adaptedness of `(X u)² − u`.
  · have hB : StronglyMeasurable[𝓕 u] (X u) := hX.stronglyAdapted u
    have hsq : StronglyMeasurable[𝓕 u] (fun ω ↦ (X u ω) ^ 2) := by
      simp only [pow_two]; exact hB.mul hB
    exact hsq.sub stronglyMeasurable_const
  -- Conditional-expectation step.
  have h_int_s : Integrable (X s) P := hX.integrable_eval s
  have h_int_t : Integrable (X t) P := hX.integrable_eval t
  have h_int_diff : Integrable (fun ω ↦ X t ω - X s ω) P := h_int_t.sub h_int_s
  have h_eq_diff : (fun ω ↦ X t ω - X s ω) = (X t - X s : Ω → ℝ) := rfl
  -- HasLaws from `IsPreBrownianReal`.
  have hL_diff : HasLaw (X t - X s) (gaussianReal 0 (t - s)) P :=
    MathFinLib.hasLaw_increment hX.toIsPreBrownianReal hst
  have hL_s : HasLaw (X s) (gaussianReal 0 s) P := hX.hasLaw_eval s
  -- L² membership transferred via HasLaw + `memLp_id_gaussianReal`.
  have h_Bs_memLp : MemLp (X s) 2 P := hL_s.memLp (memLp_id_gaussianReal 2)
  have h_diff_memLp : MemLp (fun ω ↦ X t ω - X s ω) 2 P := by
    rw [h_eq_diff]
    exact hL_diff.memLp (memLp_id_gaussianReal 2)
  -- Integrabilities.
  have h_int_Bs_sq : Integrable (fun ω ↦ (X s ω) ^ 2) P := h_Bs_memLp.integrable_sq
  have h_int_diff_sq : Integrable (fun ω ↦ (X t ω - X s ω) ^ 2) P := h_diff_memLp.integrable_sq
  have h_int_cross : Integrable (fun ω ↦ X s ω * (X t ω - X s ω)) P :=
    h_Bs_memLp.integrable_mul h_diff_memLp
  -- `𝓕_s`-measurability of `X_s` and `(X_s)²`.
  have h_smeas_s : StronglyMeasurable[𝓕 s] (X s) := hX.stronglyAdapted s
  have h_smeas_s_sq : StronglyMeasurable[𝓕 s] (fun ω ↦ (X s ω) ^ 2) := by
    simp only [pow_two]; exact h_smeas_s.mul h_smeas_s
  -- `E[(X_s)² | 𝓕_s] = (X_s)²`.
  have h_condBs_sq :
      P[fun ω ↦ (X s ω) ^ 2 | (𝓕 s : MeasurableSpace Ω)] = fun ω ↦ (X s ω) ^ 2 :=
    condExp_of_stronglyMeasurable (𝓕.le s) h_smeas_s_sq h_int_Bs_sq
  -- `E[X_t − X_s | 𝓕_s] =ᵐ 0` and `E[(X_t − X_s)² | 𝓕_s] =ᵐ (t − s)`
  -- (the increment is independent of `𝓕 s`).
  have h_condDiff := condExp_increment_eq_zero (X := X) (𝓕 := 𝓕) (P := P) hst
  have h_condDiffSq := condExp_increment_sq (X := X) (𝓕 := 𝓕) (P := P) hst
  -- Pull-out for the cross term.
  have h_cross_eq :
      (fun ω ↦ X s ω * (X t ω - X s ω)) = (X s) * (fun ω ↦ X t ω - X s ω) := rfl
  have h_pullout :
      P[fun ω ↦ X s ω * (X t ω - X s ω) | (𝓕 s : MeasurableSpace Ω)]
        =ᵐ[P] (X s) * (P[fun ω ↦ X t ω - X s ω | (𝓕 s : MeasurableSpace Ω)]) := by
    rw [h_cross_eq]
    exact condExp_mul_of_stronglyMeasurable_left h_smeas_s
      (by simpa [h_cross_eq] using h_int_cross) h_int_diff
  have h_cond_cross :
      P[fun ω ↦ X s ω * (X t ω - X s ω) | (𝓕 s : MeasurableSpace Ω)]
        =ᵐ[P] fun _ ↦ (0 : ℝ) := by
    refine h_pullout.trans ?_
    filter_upwards [h_condDiff] with ω hω
    change (X s) ω * (P[fun ω ↦ X t ω - X s ω | (𝓕 s : MeasurableSpace Ω)]) ω = (0 : ℝ)
    rw [hω]; simp
  -- Decomposition of the integrand.
  have h_decomp_ae :
      (fun ω ↦ (X t ω) ^ 2 - (t : ℝ)) =ᵐ[P] fun ω ↦
        ((X s ω) ^ 2 + 2 * (X s ω * (X t ω - X s ω))) +
          ((X t ω - X s ω) ^ 2 - (t : ℝ)) :=
    Filter.Eventually.of_forall fun ω ↦ by ring
  -- `condExp` respects ae-equality.
  have step1 :
      P[fun ω ↦ (X t ω) ^ 2 - (t : ℝ) | (𝓕 s : MeasurableSpace Ω)]
        =ᵐ[P] P[fun ω ↦
          ((X s ω) ^ 2 + 2 * (X s ω * (X t ω - X s ω))) +
            ((X t ω - X s ω) ^ 2 - (t : ℝ)) | (𝓕 s : MeasurableSpace Ω)] :=
    condExp_congr_ae h_decomp_ae
  -- Outer linearity.
  have h_int_inner_left :
      Integrable (fun ω ↦ (X s ω) ^ 2 + 2 * (X s ω * (X t ω - X s ω))) P :=
    h_int_Bs_sq.add (h_int_cross.const_mul 2)
  have h_int_inner_right :
      Integrable (fun ω ↦ (X t ω - X s ω) ^ 2 - (t : ℝ)) P :=
    h_int_diff_sq.sub (integrable_const _)
  have step2 :
      P[fun ω ↦
          ((X s ω) ^ 2 + 2 * (X s ω * (X t ω - X s ω))) +
            ((X t ω - X s ω) ^ 2 - (t : ℝ)) | (𝓕 s : MeasurableSpace Ω)]
        =ᵐ[P]
          (P[fun ω ↦ (X s ω) ^ 2 + 2 * (X s ω * (X t ω - X s ω))
              | (𝓕 s : MeasurableSpace Ω)]) +
            (P[fun ω ↦ (X t ω - X s ω) ^ 2 - (t : ℝ) | (𝓕 s : MeasurableSpace Ω)]) :=
    condExp_add h_int_inner_left h_int_inner_right _
  -- Inner linearity. Use `(2 : ℝ) •` so `condExp_smul` applies.
  have h_eq_smul : (fun ω ↦ 2 * (X s ω * (X t ω - X s ω)))
                 = (2 : ℝ) • (fun ω ↦ X s ω * (X t ω - X s ω)) := by
    funext ω; simp [Pi.smul_apply, smul_eq_mul]
  have h_int_2cross : Integrable (fun ω ↦ 2 * (X s ω * (X t ω - X s ω))) P :=
    h_int_cross.const_mul 2
  have step3a :
      P[fun ω ↦ (X s ω) ^ 2 + 2 * (X s ω * (X t ω - X s ω))
          | (𝓕 s : MeasurableSpace Ω)]
        =ᵐ[P]
          (P[fun ω ↦ (X s ω) ^ 2 | (𝓕 s : MeasurableSpace Ω)]) +
            (P[fun ω ↦ 2 * (X s ω * (X t ω - X s ω)) | (𝓕 s : MeasurableSpace Ω)]) :=
    condExp_add h_int_Bs_sq h_int_2cross _
  have step3b :
      P[fun ω ↦ 2 * (X s ω * (X t ω - X s ω)) | (𝓕 s : MeasurableSpace Ω)]
        =ᵐ[P] (2 : ℝ) • P[fun ω ↦ X s ω * (X t ω - X s ω) | (𝓕 s : MeasurableSpace Ω)] := by
    rw [h_eq_smul]; exact condExp_smul (2 : ℝ) _ _
  rw [h_condBs_sq] at step3a
  have step3 :
      P[fun ω ↦ (X s ω) ^ 2 + 2 * (X s ω * (X t ω - X s ω))
          | (𝓕 s : MeasurableSpace Ω)]
        =ᵐ[P]
          (fun ω ↦ (X s ω) ^ 2) +
            (2 : ℝ) • (P[fun ω ↦ X s ω * (X t ω - X s ω) | (𝓕 s : MeasurableSpace Ω)]) := by
    filter_upwards [step3a, step3b] with ω h3a h3b
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h3a h3b ⊢
    linarith
  -- Inner sub on the right.
  have step4 :
      P[fun ω ↦ (X t ω - X s ω) ^ 2 - (t : ℝ) | (𝓕 s : MeasurableSpace Ω)]
        =ᵐ[P]
          (P[fun ω ↦ (X t ω - X s ω) ^ 2 | (𝓕 s : MeasurableSpace Ω)]) -
            (fun _ ↦ (t : ℝ)) := by
    have h_const_int : Integrable (fun _ : Ω ↦ (t : ℝ)) P := integrable_const _
    have step4a :
        P[fun ω ↦ (X t ω - X s ω) ^ 2 - (t : ℝ) | (𝓕 s : MeasurableSpace Ω)]
          =ᵐ[P]
            (P[fun ω ↦ (X t ω - X s ω) ^ 2 | (𝓕 s : MeasurableSpace Ω)]) -
              P[fun _ : Ω ↦ (t : ℝ) | (𝓕 s : MeasurableSpace Ω)] :=
      condExp_sub h_int_diff_sq h_const_int _
    have step4b :
        P[fun _ : Ω ↦ (t : ℝ) | (𝓕 s : MeasurableSpace Ω)] = fun _ ↦ (t : ℝ) :=
      condExp_const (𝓕.le s) (t : ℝ)
    filter_upwards [step4a] with ω h4a
    rw [h4a, step4b]
  -- Combine via `linear_combination`.
  filter_upwards [step1, step2, step3, step4, h_cond_cross, h_condDiffSq]
    with ω hs1 hs2 hs3 hs4 hcross hdiffsq
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hs2 hs3 hs4
  linear_combination hs1 + hs2 + hs3 + hs4 + 2 * hcross + hdiffsq

/-- **Wald exponential martingale.** For a filtered pre-Brownian motion `X` and `α : ℝ`,
the process `t ↦ exp(α X_t − α² t / 2)` is a martingale w.r.t. `𝓕`. It is the exponential
martingale of the process `αX` (`MathFinLib.martingale_exp_sub_of_indep_increments`): the increment
`α(X_t − X_s)` is a function of `X_t − X_s`, so it is independent of `𝓕_s`, and since
`X_t − X_s ∼ N(0, t − s)` its exponential moment is `e^{α²(t − s)/2}` (the Gaussian MGF). -/
theorem waldExponential_isMartingale (α : ℝ) :
    Martingale (fun t ω ↦ Real.exp (α * X t ω - α ^ 2 * (t : ℝ) / 2)) 𝓕 P := by
  refine MathFinLib.martingale_exp_sub_of_indep_increments (X := fun t ω ↦ α * X t ω)
    (ψ := fun t : ℝ≥0 ↦ α ^ 2 * (t : ℝ) / 2) (fun t ↦ (hX.stronglyAdapted t).const_mul α)
    (fun s t hst ↦ ?_)
    (fun t ↦ (hX.hasLaw_eval t).integrable_fun_comp (integrable_exp_mul_gaussianReal α))
    (fun s t hst ↦ ?_)
  · -- `α(X_t − X_s)` is a function of the increment, which is independent of `𝓕_s`
    exact hX.indep_comap_of_eq_comp_increment hst (f := fun y ↦ α * y) (by fun_prop)
      fun ω ↦ (mul_sub α (X t ω) (X s ω)).symm
  · -- the increment is `N(0, t − s)`, whose exponential moment at `α` is `e^{α²(t − s)/2}`
    have hf : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (α * x)) (gaussianReal 0 (t - s)) := by
      fun_prop
    have h := (MathFinLib.hasLaw_increment hX.toIsPreBrownianReal hst).integral_comp hf
    rw [integral_exp_mul_gaussianReal_zero, NNReal.coe_sub hst] at h
    change ∫ ω, Real.exp (α * X t ω - α * X s ω) ∂P
      = Real.exp (α ^ 2 * (t : ℝ) / 2 - α ^ 2 * (s : ℝ) / 2)
    calc ∫ ω, Real.exp (α * X t ω - α * X s ω) ∂P
        = ∫ ω, Real.exp (α * (X t ω - X s ω)) ∂P := by simp_rw [mul_sub]
      _ = Real.exp (α ^ 2 * ((t : ℝ) - s) / 2) := h
      _ = Real.exp (α ^ 2 * (t : ℝ) / 2 - α ^ 2 * (s : ℝ) / 2) := by
        congr 1
        ring

end IsFilteredPreBrownian

end ProbabilityTheory
