/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Insurance.CramerLundberg
public import MathFinLib.Probability.Jumps.PoissonCounting
public import Mathlib.Probability.Moments.MGFAnalytic

/-!
# Ruin of the Cramér–Lundberg surplus process

The surplus of an insurer who collects premium at rate `c` and pays claims `Xₖ` that arrive after
waiting times `Tₖ` is `U_t = u + c t − ∑_{i<N_t} Xᵢ`, with `N_t` the number of claims by time `t`.
It rises linearly between claims and falls at claim instants, so it is below zero at some time
iff it is negative initially or after a claim. The continuous ruin event is the ruin
event of the embedded random walk `Uₙ = u + ∑_{k<n}(c Tₖ − Xₖ)` (`exists_surplus_neg_iff`). So
Lundberg's inequality for the walk (`cramerLundberg_embedded_ruin_le`) is Lundberg's inequality
for the process itself, `ψ(u) ≤ e^{−R u}` (`cramerLundberg_ruin_le`).

The counting process is given by its arrival times: `N` counts the claims arrived by `t` when
`n ≤ N_t ↔ ∑_{k<n} Tₖ ≤ t` (`IsArrivalCount`, almost surely). Nothing here uses that the waiting
times are exponential except through the embedded theorem; claims and waiting times are nonnegative.
Nonnegative i.i.d. waiting times with a finite positive mean have such a count
(`isArrivalCount_arrivalCount_of_iid`).

Under the net-profit condition `c > λ𝔼[X]` and a claim law with a finite exponential moment
beyond a root's level, the adjustment equation has a positive root
(`exists_isLundbergAdjustmentCoefficient`): the function `R ↦ λ(M(R) − 1) − cR` is `0` at `0`, has
negative slope there, and is nonnegative where the claims' moment generating function is large.

## Main definitions

* `cramerLundbergSurplus u c N X t`: the surplus `u + c t − ∑_{i<N_t} Xᵢ`.

## Main results

* `exists_surplus_neg_iff`, `ruin_ae_eq_embedded`: ruin at some time is ruin of the embedded walk,
  on a path and up to a null set.
* `antitone_measureReal_ruin`: the ruin probability does not increase with the initial capital.
* `cramerLundberg_ruin_le`: `ℙ(∃ t, U_t < 0) ≤ e^{−R u}` at a positive root `R` of the
  Cramér–Lundberg equation.
* `exists_isLundbergAdjustmentCoefficient`: net profit gives a positive root if the MGF
  is finite near some `R₁ > 0` where `λ(M(R₁) − 1) ≥ cR₁`.

## References

* [S. Asmussen and H. Albrecher, *Ruin Probabilities*][AsmussenAlbrecher2010], Ch. IV

## Tags

Cramér–Lundberg model, ruin probability, Lundberg inequality, adjustment coefficient, surplus
process, net profit condition, MSC 91G05, MSC 60G50, JEL G22
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The **Cramér–Lundberg surplus** `u + c t − ∑_{i<N_t} Xᵢ`: initial capital `u`, premium at rate
`c` and the claims that arrived by time `t`. -/
def cramerLundbergSurplus (u c : ℝ) (N : ℝ≥0 → Ω → ℕ) (X : ℕ → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  u + c * t - compoundSum (N t) X ω

/-- The embedded walk's surplus after `n` claims is the premium collected by the `n`-th arrival
minus the first `n` claims. -/
lemma surplus_gap_eq (u c : ℝ) (T X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    surplus u (fun k ω ↦ c * T k ω - X k ω) n ω
      = u + c * arrivalTime T n ω - ∑ i ∈ Finset.range n, X i ω := by
  simp only [surplus, arrivalTime, Finset.sum_sub_distrib, Finset.mul_sum]
  ring

/-- **Ruin of the surplus process is ruin of the embedded walk.** For nonnegative waiting times,
nonnegative claims and a nonnegative premium rate, the surplus `u + c t − ∑_{i<N_t} Xᵢ` is negative
at some time iff `u + ∑_{k<n}(c Tₖ − Xₖ)` is negative for some `n`, including `n = 0`. A
negative surplus at `t` stays negative at the last arrival before `t`, where less premium has been
collected and the same claims paid; conversely at the `n`-th arrival at least `n` claims have been
paid. -/
theorem exists_surplus_neg_iff {T X : ℕ → Ω → ℝ} {N : ℝ≥0 → Ω → ℕ} {u c : ℝ} (hc : 0 ≤ c)
    (ω : Ω) (hN : ∀ t n, n ≤ N t ω ↔ arrivalTime T n ω ≤ t)
    (hT0 : ∀ k, 0 ≤ T k ω) (hX0 : ∀ k, 0 ≤ X k ω) :
    (∃ t : ℝ≥0, cramerLundbergSurplus u c N X t ω < 0)
      ↔ ∃ n, surplus u (fun k ω ↦ c * T k ω - X k ω) n ω < 0 := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨N t ω, ?_⟩
    rw [surplus_gap_eq]
    have harr : arrivalTime T (N t ω) ω ≤ t := (hN t _).1 le_rfl
    unfold cramerLundbergSurplus compoundSum at ht
    nlinarith
  · rintro ⟨n, hn⟩
    rw [surplus_gap_eq] at hn
    have harr : 0 ≤ arrivalTime T n ω := Finset.sum_nonneg fun k _ ↦ hT0 k
    let t₀ : ℝ≥0 := ⟨arrivalTime T n ω, harr⟩
    have ht₀ : (t₀ : ℝ) = arrivalTime T n ω := rfl
    refine ⟨t₀, ?_⟩
    have hle : n ≤ N t₀ ω := (hN t₀ n).2 ht₀.symm.le
    have hsum : ∑ i ∈ Finset.range n, X i ω ≤ ∑ i ∈ Finset.range (N t₀ ω), X i ω :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle) fun i _ _ ↦ hX0 i
    unfold cramerLundbergSurplus compoundSum
    rw [ht₀]
    linarith

/-- Ruin at some time and ruin of the embedded walk are the same event up to a null set, when `N`
counts the claims and the waiting times and claims are nonnegative. -/
theorem ruin_ae_eq_embedded {T X : ℕ → Ω → ℝ} {N : ℝ≥0 → Ω → ℕ} (u : ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hN : IsArrivalCount T N P) (hT0 : ∀ k, 0 ≤ᵐ[P] T k) (hX0 : ∀ k, 0 ≤ᵐ[P] X k) :
    {ω | ∃ t : ℝ≥0, cramerLundbergSurplus u c N X t ω < 0} =ᵐ[P]
      {ω | ∃ n, surplus u (fun k ω ↦ c * T k ω - X k ω) n ω < 0} := by
  filter_upwards [hN, ae_all_iff.2 hT0, ae_all_iff.2 hX0] with ω h h1 h2
  exact exists_surplus_neg_iff hc ω h h1 h2

/-- The probability of ruin does not increase with the initial capital. -/
lemma antitone_measureReal_ruin [IsFiniteMeasure P] (c : ℝ) (N : ℝ≥0 → Ω → ℕ) (X : ℕ → Ω → ℝ) :
    Antitone fun u ↦ P.real {ω | ∃ t : ℝ≥0, cramerLundbergSurplus u c N X t ω < 0} :=
  fun _ _ h ↦ measureReal_mono fun _ ⟨t, ht⟩ ↦
    ⟨t, lt_of_le_of_lt (by unfold cramerLundbergSurplus; gcongr) ht⟩

variable [IsProbabilityMeasure P]

/-- **Lundberg's inequality for the Cramér–Lundberg process.** Let the claims `Xₖ` and waiting times
`Tₖ` be nonnegative, let `N` count the arrivals of the `Tₖ` (`IsArrivalCount`), and let the gaps
`c Tₖ − Xₖ` be i.i.d. with `T₀ ∼ Exp(λ)` independent of `X₀`. If `R > 0` solves the
Cramér–Lundberg equation `λ(𝔼[e^{R X₀}] − 1) − c R = 0`, then the probability that the surplus
`u + c t − ∑_{i<N_t} Xᵢ` is ever negative is at most `e^{−R u}`. -/
theorem cramerLundberg_ruin_le {T X : ℕ → Ω → ℝ} {N : ℝ≥0 → Ω → ℕ} {lam c R : ℝ} (u : ℝ)
    (hlam : 0 < lam) (hc : 0 < c) (hR : 0 < R) (hN : IsArrivalCount T N P)
    (hT0 : ∀ k, 0 ≤ᵐ[P] T k) (hX0 : ∀ k, 0 ≤ᵐ[P] X k) (hTm : ∀ k, Measurable (T k))
    (hXm : ∀ k, Measurable (X k)) (hindep : iIndepFun (fun k ω ↦ c * T k ω - X k ω) P)
    (hident : ∀ k, IdentDistrib (fun ω ↦ c * T k ω - X k ω) (fun ω ↦ c * T 0 ω - X 0 ω) P P)
    (hpair : IndepFun (T 0) (X 0) P) (hT : HasLaw (T 0) (expMeasure lam) P)
    (hadj : IsLundbergAdjustmentCoefficient lam c R fun r ↦ mgf (X 0) P r) :
    P {ω | ∃ t : ℝ≥0, cramerLundbergSurplus u c N X t ω < 0}
      ≤ ENNReal.ofReal (Real.exp (-R * u)) := by
  rw [measure_congr (ruin_ae_eq_embedded u hc.le hN hT0 hX0)]
  exact cramerLundberg_embedded_ruin_le u hlam hc hR hTm hXm hindep hident hpair hT hadj

/-- **The net-profit condition gives an adjustment coefficient.** Let the claim `X ≥ 0` have a
moment-generating function finite on a neighbourhood of `R₁ > 0`, and let the premium rate exceed
the mean claim rate, `c > λ𝔼[X]`. If `λ(M(R₁) − 1) ≥ c R₁` (the claims' moment-generating
function is large enough somewhere), there is a root `R ∈ (0, R₁]` of the Cramér–Lundberg equation
`λ(M(R) − 1) − c R = 0`. The function `g(R) = λ(M(R) − 1) − c R` is continuous on the interval, is
`0` at `0` with slope `λ𝔼[X] − c < 0` there, and is `≥ 0` at `R₁`; the intermediate value theorem
finds the root. -/
theorem exists_isLundbergAdjustmentCoefficient {X : Ω → ℝ} {lam c R₁ : ℝ}
    (hXm : AEMeasurable X P) (hX0 : 0 ≤ᵐ[P] X) (hR₁ : R₁ ∈ interior (integrableExpSet X P))
    (hR₁0 : 0 < R₁) (hprofit : lam * ∫ ω, X ω ∂P < c)
    (hlarge : c * R₁ ≤ lam * (mgf X P R₁ - 1)) :
    ∃ R, 0 < R ∧ R ≤ R₁ ∧ IsLundbergAdjustmentCoefficient lam c R fun r ↦ mgf X P r := by
  -- the moment-generating function is finite on `(-∞, R₁]`, so `0` is an interior point
  have hIio : Set.Iio R₁ ⊆ integrableExpSet X P := fun θ hθ ↦ by
    refine (integrable_of_mem_integrableExpSet (interior_subset hR₁)).mono'
      (by fun_prop : AEStronglyMeasurable _ P) ?_
    filter_upwards [hX0] with ω hω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Set.mem_Iio.1 hθ).le hω)
  have hint : Set.Iic R₁ ⊆ interior (integrableExpSet X P) := fun θ hθ ↦ by
    rcases (Set.mem_Iic.1 hθ).lt_or_eq with h | rfl
    · exact interior_maximal hIio isOpen_Iio h
    · exact hR₁
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet X P) := hint (hR₁0.le)
  set g : ℝ → ℝ := fun r ↦ lam * (mgf X P r - 1) - c * r with hg
  have hg0 : g 0 = 0 := by simp [hg]
  have hd : HasDerivAt g (lam * ∫ ω, X ω ∂P - c) 0 := by
    have := ((((hasDerivAt_mgf h0).sub_const 1).const_mul lam).sub
      ((hasDerivAt_id (0 : ℝ)).const_mul c))
    convert this using 1 <;> first | (funext r; simp [hg]) | simp
  -- `g` is negative just to the right of `0`
  have hneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ • (g (0 + t) - g 0) < 0 :=
    hd.tendsto_slope_zero_right.eventually (gt_mem_nhds (by linarith))
  obtain ⟨δ, hδ, hδ0, hδR⟩ := (hneg.and (Ioc_mem_nhdsGT hR₁0)).exists
  have hgδ : g δ < 0 := by
    rw [zero_add, hg0, sub_zero, smul_eq_mul] at hδ
    exact neg_of_mul_neg_right hδ (inv_pos.2 hδ0).le
  have hcont : ContinuousOn g (Set.Icc δ R₁) := by
    have : ContinuousOn (mgf X P) (Set.Icc δ R₁) :=
      continuousOn_mgf.mono fun θ hθ ↦ hint hθ.2
    exact ((this.sub continuousOn_const).const_smul lam).sub
      (continuousOn_const.mul continuousOn_id)
  obtain ⟨R, hR, hgR⟩ := intermediate_value_Icc hδR hcont
    (show (0 : ℝ) ∈ Set.Icc (g δ) (g R₁) from ⟨hgδ.le, by simp only [hg]; linarith⟩)
  exact ⟨R, hδ0.trans_le hR.1, hR.2, hgR⟩

end MathFinLib
