/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# Hedging when the price jumps: how much to hold, and what is left

The price of a stock is `D + J`. The part `D` carries the everyday moves, the part `J` the jumps,
and the two are orthogonal: their product is a local martingale. A claim has the exposure `α` to the
first source of risk and the exposure `β` to the second: its value is `c + ∫ α dD + ∫ β dJ`, where
the two integrals are martingales bounded in `L²`. With one stock both sources cannot be hedged at
the same time. If `α` shares are held, the everyday moves are covered and the jumps are not. What is
the best number of shares?

Let `p` be the share of `D` in the variance of the price, `d⟨D⟩ = p d⟨D + J⟩`. It is a predictable
process and exists for every such price (`exists_isVarianceShare`).

* **Hold `p α + (1 - p) β` shares**, the mean of the two exposures weighted by the variances. With
  the capital `c`, the mean of the claim, no other capital and no other strategy whose gain is a
  square-integrable martingale has a smaller mean square error
  (`exists_isVarianceOptimal_hedgeRatio`).
* **What is left is `E ∫₀ᵀ p (1 - p) (α - β)² d⟨D + J⟩`** (`remainingRisk_eq`).
* **The stock alone replicates the claim iff** at almost every time there is only one source of risk
  or the two exposures are equal (`exists_replication_iff`).

An example with numbers: a volatility of 20% and jumps of 10% twice a year have the variance rates
`0.04` and `2 · 0.01 = 0.02`, so `p = 2/3`. For an option with the delta `α = 0.5` whose value moves
by `β = 0.8` per unit of the price in a jump, the best hedge holds `0.6` shares.

**Inputs.** `α` is the delta of the value function. If all jumps have one size, `β` is the change of
the value in a jump, divided by the change of the price. The variances come from the volatility and
from the rate and size of the jumps, and may be random. That the value of an option has this form is
an assumption here, and it is not derived from a model.

**Limits.** The price is a local martingale under `P`, so `P` has to be a pricing law and all
amounts are discounted. With jumps there are in general many such laws, and the hedge depends on the
one that is chosen. The error counts gains and losses alike. With jumps of several sizes the value
is in general not of the form above, as each size is a source of its own. The proofs use only that
`D` and `J` are orthogonal, not that `D` is continuous.

## Main definitions

* `IsTwoSourcePrice`: the two orthogonal parts of a price, with their variances.
* `IsVarianceShare`: the share of the first part in the variance of the price.
* `hedgeRatio`: the mean of the exposures.

## Main results

* `exists_isVarianceShare`: the share exists.
* `exists_isVarianceOptimal_hedgeRatio`: the best hedge.
* `remainingRisk_eq`: its error.
* `exists_replication_iff`: when the error is `0`.

## References

* [H. Föllmer and D. Sondermann, *Hedging of non-redundant contingent
  claims*][FollmerSondermann1986]
* [H. Kunita and S. Watanabe, *On square integrable martingales*][KunitaWatanabe1967]

## Tags

jump risk, variance-optimal hedging, hedge ratio, delta hedging, incomplete market,
Galtchouk-Kunita-Watanabe decomposition, JEL G11, JEL G13, MSC 91G20, MSC 60G44
-/

@[expose] public section

namespace MathFinLib.Examples.JumpRiskHedge

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {D J A₁ A₂ U W : ℝ≥0 → Ω → ℝ} {p α β : ℝ≥0 × Ω → ℝ} {c : ℝ} {T : ℝ≥0}

/-- The two parts of the price `D + J`: `D` and `J` are locally square-integrable local martingales
with càdlàg paths, their product is a local martingale, and `A₁ = ⟨D⟩`, `A₂ = ⟨J⟩` are their
predictable brackets, the variances accumulated so far. -/
structure IsTwoSourcePrice (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (D J A₁ A₂ : ℝ≥0 → Ω → ℝ) :
    Prop where
  diffusion : IsLocallySquareIntegrable D 𝓕 P
  diffusion_adapted : StronglyAdapted 𝓕 D
  diffusion_cadlag : ∀ ω, IsCadlag (D · ω)
  jumps : IsLocallySquareIntegrable J 𝓕 P
  jumps_adapted : StronglyAdapted 𝓕 J
  jumps_cadlag : ∀ ω, IsCadlag (J · ω)
  orthogonal : IsLocalMartingale (fun t ω ↦ D t ω * J t ω) 𝓕 P
  variance_diffusion : IsCadlagIncreasing 𝓕 A₁
  variance_jumps : IsCadlagIncreasing 𝓕 A₂
  bracket_diffusion : IsPredictableBracket 𝓕 P D D A₁
  bracket_jumps : IsPredictableBracket 𝓕 P J J A₂

/-- `p` is the **share of `D` in the variance** of the price: it is predictable with values in
`[0, 1]`, and `d⟨D⟩ = p d(⟨D⟩ + ⟨J⟩)` along almost every path. -/
structure IsVarianceShare (h : IsTwoSourcePrice 𝓕 P D J A₁ A₂) (p : ℝ≥0 × Ω → ℝ) : Prop where
  predictable : StronglyMeasurable[𝓕.predictable] p
  nonneg : ∀ z, 0 ≤ p z
  le_one : ∀ z, p z ≤ 1
  pathMeasure_eq : ∀ᵐ ω ∂P, ∀ T, h.variance_diffusion.pathMeasure T ω =
    ((h.variance_diffusion.add h.variance_jumps).pathMeasure T ω).withDensity
      fun s ↦ ENNReal.ofReal (p (s, ω))

/-- The mean of the exposures `α` and `β` with the weights `p` and `1 - p`. -/
def hedgeRatio (p α β : ℝ≥0 × Ω → ℝ) (z : ℝ≥0 × Ω) : ℝ := p z * α z + (1 - p z) * β z

variable (h : IsTwoSourcePrice 𝓕 P D J A₁ A₂)

namespace IsTwoSourcePrice

include h

lemma isLocalMartingale_diffusion : IsLocalMartingale D 𝓕 P :=
  h.diffusion.mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩

lemma isLocalMartingale_jumps : IsLocalMartingale J 𝓕 P :=
  h.jumps.mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩

variable [IsFiniteMeasure P]

lemma isLocalMartingale_price : IsLocalMartingale (D + J) 𝓕 P :=
  isLocalMartingale_add h.isLocalMartingale_diffusion h.isLocalMartingale_jumps

/-- **The variance of the price is the sum of the two variances.** -/
lemma isPredictableBracket_price : IsPredictableBracket 𝓕 P (D + J) (D + J) (A₁ + A₂) := by
  have h1 : IsPredictableBracket 𝓕 P D J 0 := (isPredictableBracket_zero_iff
    ((h.diffusion_adapted 0).mul (h.jumps_adapted 0))).2 h.orthogonal
  have h2 := (h.bracket_diffusion.add_smul_right h1 1).add_smul_left
    (h1.swap.add_smul_right h.bracket_jumps 1) 1
  simpa using h2

lemma isIntegrator_price : IsIntegrator 𝓕 P (D + J) :=
  isIntegrator_of_isLocalMartingale h.isLocalMartingale_price
    (h.diffusion_adapted.add h.jumps_adapted)
    fun ω ↦ (h.diffusion_cadlag ω).add (h.jumps_cadlag ω)

variable [𝓕.IsComplete P] [𝓕.IsRightContinuous]

lemma isLocallySquareIntegrable_price : IsLocallySquareIntegrable (D + J) 𝓕 P :=
  (exists_isPredictableBracket_self_iff h.isLocalMartingale_price h.isIntegrator_price.adapted
    h.isIntegrator_price.cadlag).1 ⟨_, h.isPredictableBracket_price⟩

end IsTwoSourcePrice

/-- **The share of the variance exists** for every price with two orthogonal parts. -/
theorem exists_isVarianceShare [IsFiniteMeasure P] [𝓕.IsComplete P] [𝓕.IsRightContinuous] :
    ∃ p, IsVarianceShare h p := by
  have hA := h.variance_diffusion
  have hB := hA.add h.variance_jumps
  have hv := hA.pathMeasure_variation
  have hle (T : ℝ≥0) (ω : Ω) : hA.pathMeasure T ω ≤ hB.pathMeasure T ω := by
    rw [hA.pathMeasure_add h.variance_jumps]
    exact Measure.le_add_right le_rfl
  obtain ⟨H, hH, h1⟩ := (hA.isCadlagFiniteVariation.absolutelyContinuous_iff_exists_density (P := P)
    h.bracket_diffusion.predictable hB h.isPredictableBracket_price.predictable).1
      (.of_forall fun ω T ↦ hv T ω ▸ (hle T ω).absolutelyContinuous)
  refine ⟨fun z ↦ min ‖H z‖ 1,
    (continuous_norm.min continuous_const).comp_stronglyMeasurable hH,
    fun z ↦ le_min (norm_nonneg _) zero_le_one, fun z ↦ min_le_right _ _, ?_⟩
  filter_upwards [h1] with ω h2 T
  have h3 := (hv T ω).symm.trans (h2 T).1
  have hm : Measurable fun s ↦ ‖H (s, ω)‖ₑ :=
    ((hH.mono 𝓕.predictable_le_prod).measurable.comp measurable_prodMk_right).eNorm
  have h4 : ∀ᵐ s ∂hB.pathMeasure T ω, ‖H (s, ω)‖ₑ ≤ 1 := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hm fun s hs _ ↦ ?_
    rw [setLIntegral_one, ← withDensity_apply _ hs, ← h3]
    exact hle T ω s
  rw [h3]
  refine withDensity_congr_ae (h4.mono fun s h5 ↦ ?_)
  have h6 : ‖H (s, ω)‖ ≤ 1 := by
    rwa [← ofReal_norm, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at h5
  simp only [min_eq_left h6, ofReal_norm]

section Hedge

variable [IsProbabilityMeasure P] [𝓕.IsComplete P] [𝓕.IsRightContinuous]

variable (hp : IsVarianceShare h p)
  (hU : IsVectorIntegral 𝓕 P (fun _ : Unit ↦ D) (fun _ ↦ α) U) (hUs : IsSquareIntegrable U 𝓕 P)
  (hW : IsVectorIntegral 𝓕 P (fun _ : Unit ↦ J) (fun _ ↦ β) W) (hWs : IsSquareIntegrable W 𝓕 P)

omit [IsProbabilityMeasure P] [𝓕.IsComplete P] [𝓕.IsRightContinuous] in
include hp in
private lemma IsVarianceShare.pathMeasure_jumps_eq : ∀ᵐ ω ∂P, ∀ T,
    h.variance_jumps.pathMeasure T ω =
      ((h.variance_diffusion.add h.variance_jumps).pathMeasure T ω).withDensity
        fun s ↦ ENNReal.ofReal (1 - p (s, ω)) := by
  filter_upwards [hp.pathMeasure_eq] with ω h1 T
  have hm : Measurable fun s ↦ ENNReal.ofReal (p (s, ω)) :=
    ((hp.predictable.mono 𝓕.predictable_le_prod).measurable.comp measurable_prodMk_right)
      |>.ennreal_ofReal
  have h2 := h.variance_diffusion.pathMeasure_add h.variance_jumps T ω
  set μ := (h.variance_diffusion.add h.variance_jumps).pathMeasure T ω
  have h3 : μ = h.variance_diffusion.pathMeasure T ω
      + μ.withDensity fun s ↦ ENNReal.ofReal (1 - p (s, ω)) := by
    rw [h1 T, ← withDensity_add_left hm]
    refine (withDensity_one (μ := μ)).symm.trans (congrArg _ (funext fun s ↦ ?_))
    rw [Pi.add_apply, ← ENNReal.ofReal_add (hp.nonneg _) (sub_nonneg.2 (hp.le_one _)),
      add_sub_cancel, ENNReal.ofReal_one, Pi.one_apply]
  exact (Measure.add_right_inj _ _ _).1 (h2.symm.trans h3)

omit [IsProbabilityMeasure P] [𝓕.IsComplete P] [𝓕.IsRightContinuous] in
private lemma measurable_path {f : ℝ≥0 × Ω → ℝ} (hf : StronglyMeasurable[𝓕.predictable] f) (ω : Ω) :
    Measurable fun s ↦ f (s, ω) :=
  (hf.mono 𝓕.predictable_le_prod).measurable.comp measurable_prodMk_right

private lemma integral_withDensity {μ : Measure ℝ≥0} {q γ : ℝ≥0 → ℝ} (hq : Measurable q)
    (h0 : ∀ s, 0 ≤ q s) (hγ : Measurable γ)
    (h : ∫⁻ s, ‖γ s‖ₑ ∂μ.withDensity (fun s ↦ ENNReal.ofReal (q s)) ≠ ∞) :
    Integrable (fun s ↦ q s * γ s) μ ∧
      ∫ s, γ s ∂μ.withDensity (fun s ↦ ENNReal.ofReal (q s)) = ∫ s, q s * γ s ∂μ := by
  have h1 : ∀ᵐ s ∂μ, ENNReal.ofReal (q s) < ∞ := .of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have h2 : Integrable γ (μ.withDensity fun s ↦ ENNReal.ofReal (q s)) :=
    ⟨hγ.aestronglyMeasurable, h.lt_top⟩
  rw [integrable_withDensity_iff_integrable_smul' hq.ennreal_ofReal h1] at h2
  rw [integral_withDensity_eq_integral_toReal_smul hq.ennreal_ofReal h1]
  simp only [ENNReal.toReal_ofReal (h0 _), smul_eq_mul] at h2 ⊢
  exact ⟨h2, trivial⟩

/-- The bracket of the gain `∫ γ dM` with `M` is `∫ γ d⟨M⟩`. -/
private lemma exists_bracket_gain {M A V : ℝ≥0 → Ω → ℝ} {γ : ℝ≥0 × Ω → ℝ}
    (hM : IsLocallySquareIntegrable M 𝓕 P) (hMa : StronglyAdapted 𝓕 M)
    (hMc : ∀ ω, IsCadlag (M · ω)) (hA : IsCadlagIncreasing 𝓕 A)
    (hMA : IsPredictableBracket 𝓕 P M M A)
    (hV : IsVectorIntegral 𝓕 P (fun _ : Unit ↦ M) (fun _ ↦ γ) V) (hVs : IsSquareIntegrable V 𝓕 P) :
    ∃ C, IsPredictableBracket 𝓕 P V M C ∧ ∀ᵐ ω ∂P, ∀ T,
      ∫⁻ s, ‖γ (s, ω)‖ₑ ∂hA.pathMeasure T ω ≠ ∞ ∧ C T ω = ∫ s, γ (s, ω) ∂hA.pathMeasure T ω := by
  obtain ⟨C, hC⟩ := exists_isPredictableBracket hVs.isLocallySquareIntegrable hV.adapted hV.cadlag
    hM hMa hMc
  refine ⟨C, hC, (exists_isKunitaWatanabeDecomposition_iff hMA hA
    (hM.mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩) hMa hMc hVs hM hC (hV.predictable ())).1
      ⟨V, fun _ _ ↦ 0, hV, hVs, .const, fun _ ↦ ?_, ?_⟩⟩
  · simpa using Martingale.IsLocalMartingale (martingale_const 𝓕 P (0 : ℝ)) fun _ ↦ .const
  · filter_upwards [hV.zero_ae_eq] with ω h1 t
    simp [h1]

include h hU hUs hW hWs in
/-- The gain from each source is orthogonal to the other source and to its gain. -/
private lemma isLocalMartingale_mul_gains :
    IsLocalMartingale (fun t ω ↦ J t ω * U t ω) 𝓕 P ∧
      IsLocalMartingale (fun t ω ↦ D t ω * W t ω) 𝓕 P ∧
        IsLocalMartingale (fun t ω ↦ U t ω * W t ω) 𝓕 P := by
  have hJU := hU.isLocalMartingale_mul hUs.isLocallySquareIntegrable
    (fun _ ↦ h.isLocalMartingale_diffusion) (fun _ ↦ h.diffusion_adapted)
    (fun _ ↦ h.diffusion_cadlag) h.jumps h.jumps_adapted h.jumps_cadlag
    fun _ ↦ by simpa only [mul_comm] using h.orthogonal
  have hW' {L : ℝ≥0 → Ω → ℝ} := hW.isLocalMartingale_mul (L := L) hWs.isLocallySquareIntegrable
    (fun _ ↦ h.isLocalMartingale_jumps) (fun _ ↦ h.jumps_adapted) (fun _ ↦ h.jumps_cadlag)
  exact ⟨hJU, hW' h.diffusion h.diffusion_adapted h.diffusion_cadlag fun _ ↦ h.orthogonal,
    hW' hUs.isLocallySquareIntegrable hU.adapted hU.cadlag fun _ ↦ by
      simpa only [mul_comm] using hJU⟩

include hp hU hUs hW hWs in
/-- **The decomposition of the value of the claim**: the integrand against the price is the mean of
the exposures, weighted by the shares of the variance. -/
theorem exists_isKunitaWatanabeDecomposition_hedgeRatio (c : ℝ) :
    ∃ Y L, IsKunitaWatanabeDecomposition 𝓕 P (fun _ : Unit ↦ D + J)
      (fun t ω ↦ c + (U t ω + W t ω)) (fun _ ↦ hedgeRatio p α β) Y L := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_bracket_gain h.diffusion h.diffusion_adapted h.diffusion_cadlag
    h.variance_diffusion h.bracket_diffusion hU hUs
  obtain ⟨C₂, hC₂, h2⟩ := exists_bracket_gain h.jumps h.jumps_adapted h.jumps_cadlag
    h.variance_jumps h.bracket_jumps hW hWs
  obtain ⟨hJU, hDW, -⟩ := isLocalMartingale_mul_gains h hU hUs hW hWs
  have hUJ : IsPredictableBracket 𝓕 P U J 0 := ((isPredictableBracket_zero_iff
    ((h.jumps_adapted 0).mul (hU.adapted 0))).2 hJU).swap
  have hWD : IsPredictableBracket 𝓕 P W D 0 := ((isPredictableBracket_zero_iff
    ((h.diffusion_adapted 0).mul (hW.adapted 0))).2 hDW).swap
  have hcS : IsPredictableBracket 𝓕 P (fun _ _ ↦ c) (D + J) 0 := by
    refine (isPredictableBracket_zero_iff
      (stronglyMeasurable_const.mul (h.isIntegrator_price.adapted 0))).2 ?_
    exact h.isLocalMartingale_price.mul_of_measurable_bot (g := fun _ ↦ c) measurable_const
  have hVS : IsPredictableBracket 𝓕 P (fun t ω ↦ c + (U t ω + W t ω)) (D + J) (C₁ + C₂) := by
    have h3 := (hC₁.add_smul_right hUJ 1).add_smul_left (hWD.add_smul_right hC₂ 1) 1
    simp only [one_smul, zero_add, add_zero] at h3
    have h4 := hcS.add_smul_left h3 1
    simp only [one_smul, zero_add] at h4
    exact h4
  have hV : IsSquareIntegrable (fun t ω ↦ c + (U t ω + W t ω)) 𝓕 P :=
    IsSquareIntegrable.const.add (hUs.add hWs)
  refine (exists_isKunitaWatanabeDecomposition_iff h.isPredictableBracket_price
    (h.variance_diffusion.add h.variance_jumps) h.isLocalMartingale_price
    h.isIntegrator_price.adapted h.isIntegrator_price.cadlag hV h.isLocallySquareIntegrable_price
    hVS ((hp.predictable.mul (hU.predictable ())).add
      ((stronglyMeasurable_const.sub hp.predictable).mul (hW.predictable ())))).2 ?_
  filter_upwards [h1, h2, hp.pathMeasure_eq, hp.pathMeasure_jumps_eq] with ω h1 h2 h3 h4 T
  have hpm := measurable_path hp.predictable ω
  have h5 := integral_withDensity hpm (fun s ↦ hp.nonneg (s, ω))
    (measurable_path (hU.predictable ()) ω) (h3 T ▸ (h1 T).1)
  have h6 := integral_withDensity (q := fun s ↦ 1 - p (s, ω)) (measurable_const.sub hpm)
    (fun s ↦ sub_nonneg.2 (hp.le_one (s, ω))) (measurable_path (hW.predictable ()) ω)
    (h4 T ▸ (h2 T).1)
  refine ⟨(h5.1.add h6.1).2.ne, ?_⟩
  rw [Pi.add_apply, Pi.add_apply, (h1 T).2, (h2 T).2, h3 T, h4 T, h5.2, h6.2]
  exact (integral_add h5.1 h6.1).symm

private lemma enorm_sq_eq_ofReal (x : ℝ) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (x ^ 2) := by
  rw [← eNorm_pow, Real.eNorm_of_nonneg (sq_nonneg _)]

omit [IsProbabilityMeasure P] in
private lemma ofReal_integral_sq {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ENNReal.ofReal (∫ ω, f ω ^ 2 ∂P) = ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂P := by
  rw [ofReal_integral_eq_lintegral_ofReal hf.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)]
  exact lintegral_congr fun ω ↦ (enorm_sq_eq_ofReal _).symm

omit [𝓕.IsRightContinuous] in
include hU hUs hW hWs in
private lemma integral_claim (c : ℝ) (T : ℝ≥0) : ∫ ω, (c + (U T ω + W T ω)) ∂P = c := by
  have h1 {V M : ℝ≥0 → Ω → ℝ} {γ : ℝ≥0 × Ω → ℝ}
      (hV : IsVectorIntegral 𝓕 P (fun _ : Unit ↦ M) (fun _ ↦ γ) V)
      (hVs : IsSquareIntegrable V 𝓕 P) : ∫ ω, V T ω ∂P = 0 := by
    have h2 := hVs.martingale.setIntegral_eq (zero_le (a := T)) MeasurableSet.univ
    rw [setIntegral_univ, setIntegral_univ] at h2
    exact h2.symm.trans (integral_eq_zero_of_ae hV.zero_ae_eq)
  have hUi := (hUs.memLp_two T).integrable one_le_two
  have hWi := (hWs.memLp_two T).integrable one_le_two
  refine (integral_add (integrable_const c) (hUi.add hWi)).trans ?_
  have h2 : ∫ ω, (U T + W T) ω ∂P = 0 :=
    (integral_add hUi hWi).trans (by rw [h1 hU hUs, h1 hW hWs, add_zero])
  rw [h2]
  simp

include hp hU hUs hW hWs in
/-- **The best hedge holds `p α + (1 - p) β` shares**: for the claim `c + ∫₀ᵀ α dD + ∫₀ᵀ β dJ`,
where the two integrals are martingales bounded in `L²`, the capital `c` and the gain of this
strategy have the smallest mean square error, for every maturity `T`. -/
theorem exists_isVarianceOptimal_hedgeRatio (c : ℝ) :
    ∃ Z, IsVectorIntegral 𝓕 P (fun _ : Unit ↦ D + J) (fun _ ↦ hedgeRatio p α β) Z ∧
      ∀ T, IsVarianceOptimal P (squareIntegrableGains (fun _ : Unit ↦ h.isIntegrator_price) T)
        (fun ω ↦ c + (U T ω + W T ω)) c (Z T) := by
  obtain ⟨Y, L, hY⟩ := exists_isKunitaWatanabeDecomposition_hedgeRatio h hp hU hUs hW hWs c
  refine ⟨Y, hY.isVectorIntegral, fun T ↦ (hY.isVarianceOptimal_iff
    (IsSquareIntegrable.const.add (hUs.add hWs)) (fun _ ↦ h.isLocalMartingale_price)
    (fun _ ↦ h.isIntegrator_price.adapted) fun _ ↦ h.isIntegrator_price.cadlag).2
      ⟨⟨_, Y, hY.isVectorIntegral, hY.isSquareIntegrable_integral, rfl⟩,
        (integral_claim hU hUs hW hWs c T).symm, .rfl⟩⟩

include hp hU hUs hW hWs in
/-- **What the best hedge leaves**: the mean square error of an optimal hedge is
`E ∫₀ᵀ p (1 - p) (α - β)² d⟨D + J⟩`. -/
theorem remainingRisk_eq {c c' : ℝ} {g : Ω → ℝ}
    (hg : IsVarianceOptimal P (squareIntegrableGains (fun _ : Unit ↦ h.isIntegrator_price) T)
      (fun ω ↦ c + (U T ω + W T ω)) c' g) :
    ENNReal.ofReal (∫ ω, (c + (U T ω + W T ω) - (c' + g ω)) ^ 2 ∂P)
      = ∫⁻ ω, ∫⁻ s, ENNReal.ofReal (p (s, ω) * (1 - p (s, ω)) * (α (s, ω) - β (s, ω)) ^ 2)
        ∂(h.variance_diffusion.add h.variance_jumps).pathMeasure T ω ∂P := by
  obtain ⟨Y, L, hY⟩ := exists_isKunitaWatanabeDecomposition_hedgeRatio h hp hU hUs hW hWs c
  have hV : IsSquareIntegrable (fun t ω ↦ c + (U t ω + W t ω)) 𝓕 P :=
    IsSquareIntegrable.const.add (hUs.add hWs)
  have hSl := h.isLocalMartingale_price
  have hSa := h.isIntegrator_price.adapted
  have hSc := h.isIntegrator_price.cadlag
  obtain ⟨-, rfl, hgY⟩ := (hY.isVarianceOptimal_iff hV (fun _ ↦ hSl) (fun _ ↦ hSa)
    fun _ ↦ hSc).1 hg
  have hUL := hUs.memLp_two T
  have hWL := hWs.memLp_two T
  have hYL := hY.isSquareIntegrable_integral.memLp_two T
  have hLL := hY.isSquareIntegrable_orthogonal.memLp_two T
  have hsum : ∀ᵐ ω ∂P, U T ω + W T ω = Y T ω + L T ω := by
    filter_upwards [hY.ae_eq, hU.zero_ae_eq, hW.zero_ae_eq] with ω h1 h2 h3
    have h4 := h1 T
    simp only [h2, h3] at h4
    linarith
  -- the remaining risk is `E L_T²`
  have h1 : ∫ ω, (c + (U T ω + W T ω) - (∫ ω, (c + (U T ω + W T ω)) ∂P + g ω)) ^ 2 ∂P
      = ∫ ω, L T ω ^ 2 ∂P := by
    rw [integral_claim hU hUs hW hWs]
    refine integral_congr_ae ?_
    filter_upwards [hsum, hgY] with ω h2 h3
    simp only [h2, h3]
    ring
  -- two theorems of Pythagoras for `U_T + W_T = Y_T + L_T`
  have hUW : ∫ ω, U T ω * W T ω ∂P = 0 := by
    have h2 := martingale_mul_of_isLocalMartingale hUs hWs
      (isLocalMartingale_mul_gains h hU hUs hW hWs).2.2
    have h3 := h2.setIntegral_eq (zero_le (a := T)) MeasurableSet.univ
    rw [setIntegral_univ, setIntegral_univ] at h3
    exact h3.symm.trans (integral_eq_zero_of_ae (hU.zero_ae_eq.mono fun ω h4 ↦ by simp [h4]))
  have hYLo : ∫ ω, Y T ω * L T ω ∂P = 0 := by
    simpa only [mul_comm] using hY.integral_mul_eq_zero (fun _ ↦ hSl) (fun _ ↦ hSa)
      (fun _ ↦ hSc) hY.isVectorIntegral hY.isSquareIntegrable_integral T
  have h2 : ENNReal.ofReal (∫ ω, Y T ω ^ 2 ∂P) + ENNReal.ofReal (∫ ω, L T ω ^ 2 ∂P)
      = ENNReal.ofReal (∫ ω, U T ω ^ 2 ∂P) + ENNReal.ofReal (∫ ω, W T ω ^ 2 ∂P) := by
    have hn (f : Ω → ℝ) : 0 ≤ ∫ ω, f ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    rw [← ENNReal.ofReal_add (hn _) (hn _), ← ENNReal.ofReal_add (hn _) (hn _),
      ← integral_add_sq_of_integral_mul_eq_zero hYL hLL hYLo,
      ← integral_add_sq_of_integral_mul_eq_zero hUL hWL hUW,
      integral_congr_ae (hsum.mono fun ω h3 ↦ congrArg (· ^ 2) h3)]
  -- the isometries
  set hB := h.variance_diffusion.add h.variance_jumps
  have hpm := (hp.predictable.mono 𝓕.predictable_le_prod).measurable
  have hαm := ((hU.predictable ()).mono 𝓕.predictable_le_prod).measurable
  have hβm := ((hW.predictable ()).mono 𝓕.predictable_le_prod).measurable
  have hθm : Measurable (hedgeRatio p α β) :=
    (hpm.mul hαm).add ((measurable_const.sub hpm).mul hβm)
  have iY := h.isPredictableBracket_price.lintegral_sq_eq hB hSl hSa hSc hY.isVectorIntegral
    hY.isSquareIntegrable_integral.martingale T
  have iU := h.bracket_diffusion.lintegral_sq_eq h.variance_diffusion h.isLocalMartingale_diffusion
    h.diffusion_adapted h.diffusion_cadlag hU hUs.martingale T
  have iW := h.bracket_jumps.lintegral_sq_eq h.variance_jumps h.isLocalMartingale_jumps
    h.jumps_adapted h.jumps_cadlag hW hWs.martingale T
  rw [h1]
  refine (ENNReal.add_right_inj (ENNReal.ofReal_ne_top (r := ∫ ω, Y T ω ^ 2 ∂P))).1 (h2.trans ?_)
  rw [ofReal_integral_sq hUL, ofReal_integral_sq hWL, ofReal_integral_sq hYL, iU, iW, iY]
  have hr : Measurable fun z ↦ ENNReal.ofReal (p z * (1 - p z) * (α z - β z) ^ 2) :=
    ((hpm.mul (measurable_const.sub hpm)).mul ((hαm.sub hβm).pow_const 2)).ennreal_ofReal
  rw [← lintegral_add_left (h.variance_diffusion.measurable_lintegral_pathMeasure T
      (hαm.eNorm.pow_const 2)),
    ← lintegral_add_left (hB.measurable_lintegral_pathMeasure T (hθm.eNorm.pow_const 2))]
  refine lintegral_congr_ae ?_
  filter_upwards [hp.pathMeasure_eq, hp.pathMeasure_jumps_eq] with ω h3 h4
  have hx {f : ℝ≥0 × Ω → ℝ≥0∞} (hf : Measurable f) : Measurable fun s ↦ f (s, ω) :=
    hf.comp measurable_prodMk_right
  have m1 := hx hpm.ennreal_ofReal
  have m2 := hx (f := fun z ↦ ENNReal.ofReal (1 - p z))
    (measurable_const.sub hpm).ennreal_ofReal
  have m3 := hx (hαm.eNorm.pow_const 2)
  rw [h3 T, h4 T, lintegral_withDensity_eq_lintegral_mul _ m1 m3,
    lintegral_withDensity_eq_lintegral_mul _ m2 (hx (hβm.eNorm.pow_const 2)),
    ← lintegral_add_left (m1.mul m3), ← lintegral_add_left (hx (hθm.eNorm.pow_const 2))]
  refine lintegral_congr fun s ↦ ?_
  have h5 := hp.nonneg (s, ω)
  have h6 := sub_nonneg.2 (hp.le_one (s, ω))
  simp only [Pi.mul_apply, enorm_sq_eq_ofReal]
  rw [← ENNReal.ofReal_mul h5, ← ENNReal.ofReal_mul h6, ← ENNReal.ofReal_add
    (mul_nonneg h5 (sq_nonneg _)) (mul_nonneg h6 (sq_nonneg _)), ← ENNReal.ofReal_add
    (sq_nonneg _) (mul_nonneg (mul_nonneg h5 h6) (sq_nonneg _)), hedgeRatio]
  congr 1
  ring

include hp hU hUs hW hWs in
/-- **When the stock alone replicates the claim**: a square-integrable gain with some capital is
equal to the claim iff, at almost every time in `(0, T]` for `d⟨D + J⟩`, the price has only one
source of risk (`p = 0` or `p = 1`) or the claim has the same exposure to both. -/
theorem exists_replication_iff (c : ℝ) (T : ℝ≥0) :
    (∃ c', ∃ g ∈ squareIntegrableGains (fun _ : Unit ↦ h.isIntegrator_price) T,
      ∀ᵐ ω ∂P, c + (U T ω + W T ω) = c' + g ω) ↔
    ∀ᵐ ω ∂P, ∀ᵐ s ∂(h.variance_diffusion.add h.variance_jumps).pathMeasure T ω,
      p (s, ω) = 0 ∨ p (s, ω) = 1 ∨ α (s, ω) = β (s, ω) := by
  have hpm := (hp.predictable.mono 𝓕.predictable_le_prod).measurable
  have hαm := ((hU.predictable ()).mono 𝓕.predictable_le_prod).measurable
  have hβm := ((hW.predictable ()).mono 𝓕.predictable_le_prod).measurable
  have hr : Measurable fun z ↦ ENNReal.ofReal (p z * (1 - p z) * (α z - β z) ^ 2) :=
    ((hpm.mul (measurable_const.sub hpm)).mul ((hαm.sub hβm).pow_const 2)).ennreal_ofReal
  have h1 : (∀ᵐ ω ∂P, ∀ᵐ s ∂(h.variance_diffusion.add h.variance_jumps).pathMeasure T ω,
      p (s, ω) = 0 ∨ p (s, ω) = 1 ∨ α (s, ω) = β (s, ω)) ↔
      ∫⁻ ω, ∫⁻ s, ENNReal.ofReal (p (s, ω) * (1 - p (s, ω)) * (α (s, ω) - β (s, ω)) ^ 2)
        ∂(h.variance_diffusion.add h.variance_jumps).pathMeasure T ω ∂P = 0 := by
    rw [lintegral_eq_zero_iff
      ((h.variance_diffusion.add h.variance_jumps).measurable_lintegral_pathMeasure T hr)]
    refine eventually_congr (.of_forall fun ω ↦ ?_)
    refine Iff.trans (eventually_congr (.of_forall fun s ↦ ?_))
      (lintegral_eq_zero_iff (hr.comp measurable_prodMk_right)).symm
    have h2 : 0 ≤ p (s, ω) * (1 - p (s, ω)) * (α (s, ω) - β (s, ω)) ^ 2 :=
      mul_nonneg (mul_nonneg (hp.nonneg _) (sub_nonneg.2 (hp.le_one _))) (sq_nonneg _)
    rw [Pi.zero_apply, Function.comp_apply, ENNReal.ofReal_eq_zero, h2.ge_iff_eq', mul_eq_zero,
      mul_eq_zero,
      pow_eq_zero_iff two_ne_zero, sub_eq_zero, sub_eq_zero, or_assoc, eq_comm (a := (1 : ℝ))]
  rw [h1]
  refine ⟨fun ⟨c', g, hg, h2⟩ ↦ ?_, fun h2 ↦ ?_⟩
  · have h3 : ∫ ω, (c + (U T ω + W T ω) - (c' + g ω)) ^ 2 ∂P = 0 :=
      integral_eq_zero_of_ae (h2.mono fun ω h4 ↦ by simp [h4])
    rw [← remainingRisk_eq h hp hU hUs hW hWs ⟨hg, fun _ _ _ ↦
      h3.trans_le (integral_nonneg fun _ ↦ sq_nonneg _)⟩, h3, ENNReal.ofReal_zero]
  · obtain ⟨Z, -, hZ⟩ := exists_isVarianceOptimal_hedgeRatio h hp hU hUs hW hWs c
    have h3 := (remainingRisk_eq h hp hU hUs hW hWs (hZ T)).trans h2
    have h4 : MemLp (fun ω ↦ c + (U T ω + W T ω) - (c + Z T ω)) 2 P :=
      ((memLp_const c).add ((hUs.memLp_two T).add (hWs.memLp_two T))).sub
        ((memLp_const c).add (memLp_two_of_mem_squareIntegrableGains _ (hZ T).1))
    refine ⟨c, Z T, (hZ T).1, ?_⟩
    have h5 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) h4.integrable_sq).1
      (le_antisymm (ENNReal.ofReal_eq_zero.1 h3) (integral_nonneg fun _ ↦ sq_nonneg _))
    filter_upwards [h5] with ω h5
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h5)

end Hedge

end MathFinLib.Examples.JumpRiskHedge
