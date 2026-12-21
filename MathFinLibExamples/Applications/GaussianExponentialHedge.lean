/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Entropy of a Gaussian futures market

The discounted futures marks start at zero and move by the real state at settlement.
The physical state has mean 1 and variance 1. With trivial initial information,
bounded predictable holdings earn constant multiples of the state. At unit risk aversion,
holding one contract produces a residual tilt with mean zero and unchanged variance.
The conditional discrete trading theorem gives the entropy-minimizing martingale law,
whose entropy relative to the physical law is 1/2.
-/

@[expose] public section

namespace MathFinLib.Examples.GaussianExponentialHedge

open MeasureTheory ProbabilityTheory InformationTheory Real

/-- A one-period futures mark, frozen at settlement. -/
noncomputable def futures (t : ℕ) (x : ℝ) : ℝ := if t = 0 then 0 else x

local notation "P" => gaussianReal 1 1
local notation "Q" => gaussianReal 0 1
local notation "𝒢" => tradedGainsSubmodule (Filtration.twoStep ℝ) futures 1

private theorem adapted : StronglyAdapted (Filtration.twoStep ℝ) futures := by
  intro t
  by_cases ht : t = 0
  · subst t
    change StronglyMeasurable[Filtration.twoStep ℝ 0] (fun _ : ℝ ↦ (0 : ℝ))
    exact stronglyMeasurable_const
  · have he : futures t = (id : ℝ → ℝ) := funext fun x ↦ by simp [futures, ht]
    rw [Filtration.twoStep_of_ne_zero ht, he]
    exact (continuous_id : Continuous (id : ℝ → ℝ)).stronglyMeasurable

private theorem gain_linear (g : ℝ → ℝ) (hg : g ∈ 𝒢) : ∃ a : ℝ, g = (a * ·) := by
  obtain ⟨φ, hφ, _, rfl⟩ := mem_tradedGainsSubmodule.mp hg
  have h₁ := hφ 0 zero_lt_one
  rw [Filtration.twoStep_zero] at h₁
  obtain ⟨a, ha⟩ := stronglyMeasurable_bot_iff.mp h₁
  exact ⟨a, funext fun x ↦ by simp [martingaleTransform_real, futures, ha]⟩

private theorem one_contract : (id : ℝ → ℝ) ∈ 𝒢 := by
  have hg : martingaleTransform (fun _ _ ↦ (1 : ℝ)) futures 1 ∈ 𝒢 :=
    martingaleTransform_mem_tradedGains (fun _ _ ↦ stronglyMeasurable_const)
      ⟨1, fun _ _ _ ↦ by simp⟩
  convert hg using 1
  funext x
  simp [martingaleTransform_real, futures]

private theorem tilt_eq :
    (Measure.tilted P fun x ↦ (1 : ℝ) * ((0 : ℝ → ℝ) - (id : ℝ → ℝ)) x) = Q := by
  convert gaussianReal_tilted_const_mul 1 1 (-1) using 1 <;> norm_num

private theorem gaussian_moments (a : ℝ) :
    integrableExpSet (a * ·) Q = Set.univ := by
  refine Set.eq_univ_of_forall fun t ↦ ?_
  change Integrable (fun x ↦ exp (t * (a * x))) Q
  simpa only [mul_assoc] using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (t * a)

private theorem id_integrable : Integrable (id : ℝ → ℝ) Q :=
  integrable_of_mem_interior_integrableExpSet (by simp [integrableExpSet_id_gaussianReal])

/-- For the nonfinite Gaussian state space, the baseline price law is the centered Gaussian.
It has the least entropy among finite-entropy equivalent martingale laws for the futures. -/
theorem gaussian_futures_minimum_entropy :
    IsEMM (Filtration.twoStep ℝ) P futures 1 Q ∧
      (klDiv Q P).toReal = 1 / 2 ∧
      IsLeast ((fun R ↦ (klDiv R P).toReal) ''
        {R | IsEMM (Filtration.twoStep ℝ) P futures 1 R ∧ klDiv R P ≠ ⊤}) (1 / 2) := by
  have hg : id ∈ entropicHedgeDomain P 𝒢 0 1 := by
    refine ⟨one_contract, ?_⟩
    simpa only [zero_sub, Pi.neg_apply, id_eq, one_mul, neg_one_mul] using
      integrable_exp_mul_gaussianReal (μ := 1) (v := 1) (-1)
  have hFair : ∀ k ∈ 𝒢, Integrable k Q ∧ (∫ x, k x ∂Q) = 0 := by
    intro k hk
    obtain ⟨a, rfl⟩ := gain_linear k hk
    refine ⟨id_integrable.const_mul a, ?_⟩
    rw [integral_const_mul, integral_id_gaussianReal, mul_zero]
  have hFair' : ∀ k ∈ 𝒢,
      Integrable k (Measure.tilted P fun x ↦ 1 * ((0 : ℝ → ℝ) - (id : ℝ → ℝ)) x) ∧
        (∫ x, k x ∂(Measure.tilted P fun y ↦ 1 * ((0 : ℝ → ℝ) - (id : ℝ → ℝ)) y)) = 0 := by
    rw [tilt_eq]
    exact hFair
  obtain ⟨_, _, hleast, _⟩ :=
    exponentialHedge_duality_of_tilt one_pos hg (integrable_const 0) hFair'
  have hmin : IsMinOn (fun k ↦ entropicRisk ((0 : ℝ → ℝ) - k) P 1)
      (entropicHedgeDomain P 𝒢 0 1) id :=
    fun k hk ↦ hleast.2 ⟨k, hk, rfl⟩
  have hI : ∀ t ≤ 1, Integrable (futures t) Q := by
    intro t _
    by_cases ht : t = 0
    · subst t
      change Integrable (fun _ : ℝ ↦ (0 : ℝ)) Q
      exact integrable_const 0
    · exact id_integrable.congr (ae_of_all _ fun x ↦ by simp [futures, ht])
  have hmom : ∀ k ∈ 𝒢, 0 ∈ interior (integrableExpSet k Q) := by
    intro k hk
    obtain ⟨a, rfl⟩ := gain_linear k hk
    simp [gaussian_moments]
  have hopt := exponentialHedge_duality_tradedGains_of_isMinOn one_pos
    (fun t _ ↦ adapted t) hg hmin
  rw [tilt_eq] at hopt
  obtain ⟨hEMM, hK, hval, hdual⟩ := hopt hI (integrable_const 0) hmom
  have hrisk : hedgedEntropicRisk P 𝒢 0 1 = -(1 / 2) := by
    rw [hedgedEntropicRisk, hleast.csInf_eq]
    change entropicRisk ((0 : ℝ → ℝ) - (id : ℝ → ℝ)) P 1 = _
    have hx (x : ℝ) : ((0 : ℝ → ℝ) - (id : ℝ → ℝ)) x = (-1) * x := by
      simp [Pi.sub_apply]
    simp only [entropicRisk, hx, inv_one, one_mul]
    change log (mgf id P (-1)) = _
    rw [mgf_id_gaussianReal, log_exp]
    norm_num
  have he : (klDiv Q P).toReal = 1 / 2 := by
    rw [hrisk] at hval
    simpa only [Pi.zero_apply, integral_const, smul_zero, inv_one, one_mul, zero_sub,
      neg_inj] using hval
  refine ⟨hEMM, he, ⟨Q, ⟨hEMM, hK⟩, he⟩, ?_⟩
  rintro _ ⟨R, ⟨hR, hRK⟩, rfl⟩
  have := hR.isProb
  have hb := hdual.2 ⟨R, ⟨hR, hRK, integrable_const 0⟩, rfl⟩
  rw [hrisk] at hb
  exact neg_le_neg_iff.1 (by simpa using hb)

end MathFinLib.Examples.GaussianExponentialHedge
