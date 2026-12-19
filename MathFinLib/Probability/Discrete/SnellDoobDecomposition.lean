/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Discrete.SnellEnvelope
public import MathFinLib.Probability.Discrete.DoobDecomposition
public import BrownianMotion.StochasticIntegral.OptionalSampling

/-!
# Doob decomposition and optional sampling of the finite-horizon Snell envelope

`snellEnvelope P 𝓕 Set.univ Z N` (`Probability/Discrete/SnellEnvelope.lean`, every time an exercise
time)
is the backward recursion `U_i = max(Z_i, 𝔼[U_{i+1} | 𝓕_i])` for an adapted integrable reward `Z`
on an arbitrary filtered probability space, frozen at `Z_N` after the horizon `N`: the discrete
Snell envelope of `Z`. It is a supermartingale (`snellEnvelope_supermartingale`). This file applies
two results of `Probability/` to it.

* **Doob decomposition** (`Probability/Discrete/DoobDecomposition`). `U = M + A` with `M` a
  martingale and `A` predictable with `A₀ = 0`, unique up to a.e. equality at every time
  (`doob_decomposition`). For the Snell envelope the compensator `A` is a.e.
  nonincreasing, and it does not move on the continuation region: at a step `i < N` where
  `Z_i < U_i`, `A_{i+1} = A_i` almost surely, because there `U_i = 𝔼[U_{i+1} | 𝓕_i]`.
* **Optional sampling** (BrownianMotion's `Submartingale.stoppedValue_min_ae_le_condExp_nat`). For
  stopping times `σ ≤ τ ≤ N`, `𝔼[Z_τ | 𝓕_σ] ≤ U_σ` almost surely: at any stopping time the
  envelope dominates the conditional expected reward of every later bounded stopping rule. At
  `σ = 0` and in expectation this is `expected_discrete_payoff_le_snellEnvelope`
  (`Probability/Discrete/FiniteBellmanOptimality.lean`).

## Main results

* `snellEnvelope_doob_decomposition`
* `condExp_stoppedValue_le_snellEnvelope`

## References

* [D. Lamberton and B. Lapeyre, *Introduction to Stochastic Calculus Applied to
  Finance*][LambertonLapeyre2008], §2.2; §2.3

## Tags

Snell envelope, American option, Doob decomposition, optional sampling, optimal stopping,
early exercise, supermartingale compensator, MSC 60G40, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℕ ‹MeasurableSpace Ω›} {Z : ℕ → Ω → ℝ}

/-- The one-step conditional increments of the Snell envelope are almost surely nonpositive: it
is a supermartingale. -/
theorem condExp_snellEnvelope_succ_sub_le (ha : Adapted 𝓕 Z) (hi : ∀ i, Integrable (Z i) P)
    (N n : ℕ) : P[snellEnvelope P 𝓕 Set.univ Z N (n + 1) - snellEnvelope P 𝓕 Set.univ Z N n | 𝓕 n]
      ≤ᵐ[P] 0 := by
  set U := snellEnvelope P 𝓕 Set.univ Z N
  have hU : Supermartingale U 𝓕 P := snellEnvelope_supermartingale (X := Set.univ) ha hi N
  have hneg := hU.neg.condExp_sub_nonneg (Nat.le_add_right n 1)
  have heq : (-U) (n + 1) - (-U) n = -(U (n + 1) - U n) := by
    funext ω
    simp only [Pi.sub_apply, Pi.neg_apply]
    ring
  rw [heq] at hneg
  filter_upwards [hneg, condExp_neg (U (n + 1) - U n) (𝓕 n)] with ω h1 h2
  simp only [Pi.zero_apply, Pi.neg_apply] at h1 h2 ⊢
  linarith

/-- The compensator of the Snell envelope is almost surely nonincreasing. -/
theorem predictablePart_snellEnvelope_antitone (ha : Adapted 𝓕 Z) (hi : ∀ i, Integrable (Z i) P)
    (N : ℕ) :
    ∀ᵐ ω ∂P, Antitone fun n ↦ predictablePart (snellEnvelope P 𝓕 Set.univ Z N) 𝓕 P n ω := by
  filter_upwards [ae_all_iff.2 (condExp_snellEnvelope_succ_sub_le ha hi N)] with ω h
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have hn := h n
  simp only [Pi.zero_apply] at hn
  rw [predictablePart_add_one, Pi.add_apply]
  linarith

/-- The compensator of the Snell envelope does not move across a step `i < N` taken in the
continuation region `Z_i < U_i`, almost surely: there `U_i = 𝔼[U_{i+1} | 𝓕_i]`. -/
theorem predictablePart_snellEnvelope_succ_of_lt (ha : Adapted 𝓕 Z)
    (hi : ∀ i, Integrable (Z i) P) (N : ℕ) {i : ℕ} (hiN : i < N) :
    ∀ᵐ ω ∂P, Z i ω < snellEnvelope P 𝓕 Set.univ Z N i ω →
      predictablePart (snellEnvelope P 𝓕 Set.univ Z N) 𝓕 P (i + 1) ω =
        predictablePart (snellEnvelope P 𝓕 Set.univ Z N) 𝓕 P i ω := by
  set U := snellEnvelope P 𝓕 Set.univ Z N
  have hUa : StronglyAdapted 𝓕 U := snellEnvelope_stronglyAdapted ha N
  have hUi : ∀ i, Integrable (U i) P := snellEnvelope_integrable hi N
  have hrec : U i = fun ω ↦ max (Z i ω) (P[U (i + 1) | 𝓕 i] ω) :=
    snellEnvelope_succ_of_mem hiN (Set.mem_univ i)
  have hself : P[U i | 𝓕 i] = U i := condExp_of_stronglyMeasurable (𝓕.le i) (hUa i) (hUi i)
  filter_upwards [condExp_sub (hUi (i + 1)) (hUi i) (𝓕 i)] with ω hω hlt
  have hUω : U i ω = max (Z i ω) (P[U (i + 1) | 𝓕 i] ω) := congrFun hrec ω
  rw [hUω] at hlt
  have hstay : U i ω = P[U (i + 1) | 𝓕 i] ω := by
    rw [hUω, max_eq_right ((lt_max_iff.mp hlt).resolve_left (lt_irrefl _)).le]
  rw [predictablePart_add_one, Pi.add_apply, hω, Pi.sub_apply, hself, ← hstay, sub_self, add_zero]

/-- **Doob decomposition of the finite-horizon Snell envelope.** For an adapted integrable reward
`Z` and a horizon `N`, the Snell envelope `U = snellEnvelope P 𝓕 Set.univ Z N` is `M + A` with `M` a
martingale and `A` predictable (`A (n + 1)` is `𝓕 n`-measurable) with `A 0 = 0`, and:

* `A` is a.e. nonincreasing (`U` is a supermartingale);
* `A` is constant across every step `i < N` taken in the continuation region `Z_i < U_i`;
* the pair `(M, A)` is unique up to a.e. equality at every time
  (the uniqueness clause of `doob_decomposition`).

The witnesses are `martingalePart U 𝓕 P` and `predictablePart U 𝓕 P`
(`predictablePart_snellEnvelope_antitone`, `predictablePart_snellEnvelope_succ_of_lt`). -/
theorem snellEnvelope_doob_decomposition (ha : Adapted 𝓕 Z) (hi : ∀ i, Integrable (Z i) P)
    (N : ℕ) :
    ∃ M A : ℕ → Ω → ℝ,
      (Martingale M 𝓕 P ∧ (StronglyAdapted 𝓕 fun n ↦ A (n + 1)) ∧ A 0 = 0 ∧
        M + A = snellEnvelope P 𝓕 Set.univ Z N) ∧
      (∀ᵐ ω ∂P, Antitone fun n ↦ A n ω) ∧
      (∀ i < N, ∀ᵐ ω ∂P, Z i ω < snellEnvelope P 𝓕 Set.univ Z N i ω → A (i + 1) ω = A i ω) ∧
      ∀ M' A' : ℕ → Ω → ℝ, Martingale M' 𝓕 P → (StronglyAdapted 𝓕 fun n ↦ A' (n + 1)) →
        A' 0 = 0 → (∀ n, Integrable (A' n) P) → M' + A' = snellEnvelope P 𝓕 Set.univ Z N →
        ∀ n, M' n =ᵐ[P] M n ∧ A' n =ᵐ[P] A n := by
  set U := snellEnvelope P 𝓕 Set.univ Z N
  have hUa : StronglyAdapted 𝓕 U := snellEnvelope_stronglyAdapted ha N
  have hUi : ∀ i, Integrable (U i) P := snellEnvelope_integrable hi N
  refine ⟨martingalePart U 𝓕 P, predictablePart U 𝓕 P,
    ⟨martingale_martingalePart hUa hUi, stronglyAdapted_predictablePart, predictablePart_zero,
      martingalePart_add_predictablePart 𝓕 P U⟩, predictablePart_snellEnvelope_antitone ha hi N,
    fun i hiN ↦ predictablePart_snellEnvelope_succ_of_lt ha hi N hiN,
    fun M' A' hM' hA' hA'0 hA'i hM'A' n ↦ ?_⟩
  -- uniqueness: both `(M', A')` and the canonical parts are compared with the witnesses of
  -- `doob_decomposition`, whose uniqueness clause is the one cited
  obtain ⟨M₀, A₀, -, huniq⟩ := doob_decomposition hUa hUi
  have hMi := martingale_martingalePart hUa hUi
  have hAi (k : ℕ) : Integrable (predictablePart U 𝓕 P k) P := by
    have h := congrFun (martingalePart_add_predictablePart 𝓕 P U) k
    rw [Pi.add_apply] at h
    rw [eq_sub_of_add_eq' h]
    exact (hUi k).sub (hMi.integrable k)
  have h1 := huniq M' A' hM' hA' hA'0 hA'i hM'A' n
  have h2 := huniq _ _ hMi stronglyAdapted_predictablePart predictablePart_zero hAi
    (martingalePart_add_predictablePart 𝓕 P U) n
  exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩

/-- **Optional sampling for the Snell envelope.** For an adapted integrable reward `Z`, a
horizon `N` and stopping times `σ ≤ τ` with `τ ≤ N`, the conditional expected reward at `τ`
given `𝓕_σ` is at most the Snell envelope at `σ`:

  `𝔼[Z_τ | 𝓕_σ] ≤ U_σ`  almost surely, `U = snellEnvelope P 𝓕 Set.univ Z N`.

The optional sampling inequality `Submartingale.stoppedValue_min_ae_le_condExp_nat` for the
submartingale `−U`, at `τ ⊓ σ = σ`, gives `𝔼[U_τ | 𝓕_σ] ≤ U_σ`, and `Z_τ ≤ U_τ` pathwise
(`snellEnvelope_dominates`, `τ ≤ N`). -/
theorem condExp_stoppedValue_le_snellEnvelope (ha : Adapted 𝓕 Z) (hi : ∀ i, Integrable (Z i) P)
    {N : ℕ} {σ τ : Ω → ℕ∞} (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ) (hστ : σ ≤ τ)
    (hτN : ∀ ω, τ ω ≤ N) :
    P[stoppedValue Z τ | hσ.measurableSpace]
      ≤ᵐ[P] stoppedValue (snellEnvelope P 𝓕 Set.univ Z N) σ := by
  have hτk (ω : Ω) : (τ ω).untopA ≤ N := by
    have h := hτN ω
    have hne : τ ω ≠ ⊤ := fun htop ↦ by simp [htop] at h
    obtain ⟨a, ha'⟩ := WithTop.ne_top_iff_exists.1 hne
    rw [← ha'] at h ⊢
    simpa only [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe] using
      WithTop.coe_le_coe.1 h
  have hdom : stoppedValue Z τ ≤ᵐ[P] stoppedValue (snellEnvelope P 𝓕 Set.univ Z N) τ :=
    ae_of_all _ fun ω ↦ by
      have h := snellEnvelope_dominates (P := P) (𝓕 := 𝓕) (Z := Z) (N := N) (i := (τ ω).untopA)
        (Or.inl (Set.mem_univ _)) ω
      rw [min_eq_left (hτk ω)] at h
      exact h
  have hos := ((snellEnvelope_supermartingale (X := Set.univ) ha hi N).neg
    |>.stoppedValue_min_ae_le_condExp_nat 𝓕 (ae_of_all _ hτN) hσ hτ).congr
      (.of_eq (congrArg _ (inf_eq_right.2 hστ))) .rfl
  have hneg (ρ : Ω → ℕ∞) : stoppedValue (-snellEnvelope P 𝓕 Set.univ Z N) ρ
      = -stoppedValue (snellEnvelope P 𝓕 Set.univ Z N) ρ := rfl
  rw [hneg, hneg] at hos
  filter_upwards [condExp_mono (m := hσ.measurableSpace) (integrable_stoppedValue ℕ hτ hi hτN)
      (integrable_stoppedValue ℕ hτ (snellEnvelope_integrable hi N) hτN) hdom, hos,
    condExp_neg (stoppedValue (snellEnvelope P 𝓕 Set.univ Z N) τ) hσ.measurableSpace]
    with ω h1 h2 h3
  simp only [Pi.neg_apply] at h2 h3
  rw [h3] at h2
  linarith

end MathFinLib
