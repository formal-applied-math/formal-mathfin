/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Discrete.FiniteMarkovPoisson
public import MathFinLib.Probability.Discrete.FiniteMarkovErgodicity
public import MathFinLib.Probability.Martingales.BoundedIncrementsLLN
public import Mathlib.Probability.Process.Filtration

/-!
# The almost-sure ergodic theorem for finite irreducible chains

For a Markov chain on a finite state space whose transition matrix `P` is irreducible, with
stationary distribution `π`, the time averages `(1/n) ∑_{k<n} f(X_k)` converge to `π f` almost
surely, under the law of the chain with **any** initial distribution (Saporito Theorem 1.4.32).
Neither aperiodicity nor the strong Markov property is used.

The proof goes through the Poisson equation instead of the excursions between returns. Solve
`(I - P) g = f - π f` (`exists_poisson_solution`). Then
`∑_{k<n} (f(X_k) - π f) = M_n + g(X_0) - g(X_n)`, where
`M_n = ∑_{k<n} (g(X_{k+1}) - (P g)(X_k))` is a martingale of the natural filtration
(`martingale_poissonMartingale`, from the Markov property at a fixed time, `setIntegral_step`) with
bounded increments. The strong law for such martingales
(`MathFinLib.martingale_ae_tendsto_div`) gives `M_n / n → 0` almost surely, and `g` is bounded.

## Main definitions

* `MathFinLib.FiniteMarkov.poissonMartingale`: the martingale `∑_{k<n} (g(X_{k+1}) - (P g)(X_k))`.

## Main results

* `MathFinLib.FiniteMarkov.setIntegral_step`: the Markov property in expectation,
  `E[1_A φ(X_{n+1})] = E[1_A (P φ)(X_n)]` for `A` in the history up to `n`.
* `MathFinLib.FiniteMarkov.martingale_poissonMartingale`: it is a martingale of the natural
  filtration.
* `MathFinLib.FiniteMarkov.ae_tendsto_timeAverage`: the almost-sure ergodic theorem.
* `MathFinLib.FiniteMarkov.finite_chain_ergodicity`: the ergodic package of a finite irreducible
  chain (stationary law positive and unique, recurrence, almost-sure ergodic theorem).

## References

* [Y. F. Saporito, *Stochastic Processes*][Saporito], Theorem 1.4.32
* [D. Williams, *Probability with Martingales*][Williams1991], §12.1

## Tags

Markov chain, ergodic theorem, almost sure convergence, Poisson equation, martingale,
stationary distribution, MSC 60J10, MSC 37A25, MSC 60F15
-/

@[expose] public section

namespace MathFinLib.FiniteMarkov

open MeasureTheory Filter Topology Finset Matrix Preorder

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  (K : S → PMF S) (init : PMF S)

omit [DecidableEq S] in
/-- A function of one coordinate of a path integrates as a finite sum over the values of the
coordinate. -/
lemma setIntegral_apply_eq_sum (A : Set (ℕ → S)) (ψ : S → ℝ) (t : ℕ) :
    ∫ ω in A, ψ (ω t) ∂markovPathMeasure init K =
      ∑ y, (markovPathMeasure init K).real ({ω | ω t = y} ∩ A) * ψ y := by
  have hmeas : Measurable fun ω : ℕ → S ↦ ω t := measurable_pi_apply t
  rw [← integral_map (μ := (markovPathMeasure init K).restrict A) hmeas.aemeasurable
      (measurable_of_finite ψ).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [smul_eq_mul, map_measureReal_apply hmeas (measurableSet_singleton y),
    measureReal_restrict_apply (hmeas (measurableSet_singleton y))]
  rfl

/-- **The Markov property at a fixed time, in expectation**: for `A` an event of the history up to
time `n`, `E[1_A φ(X_{n+1})] = E[1_A (P φ)(X_n)]`. -/
theorem setIntegral_step (n : ℕ) (B : Set (Π _ : Finset.Iic n, S)) (φ : S → ℝ) :
    ∫ ω in frestrictLe (π := fun _ : ℕ ↦ S) n ⁻¹' B, φ (ω (n + 1)) ∂markovPathMeasure init K =
      ∫ ω in frestrictLe (π := fun _ : ℕ ↦ S) n ⁻¹' B,
        (transitionMatrix K *ᵥ φ) (ω n) ∂markovPathMeasure init K := by
  set μ := markovPathMeasure init K
  set A : Set (ℕ → S) := frestrictLe (π := fun _ : ℕ ↦ S) n ⁻¹' B with hAdef
  rw [setIntegral_apply_eq_sum K init A φ (n + 1),
    setIntegral_apply_eq_sum K init A (transitionMatrix K *ᵥ φ) n]
  show ∑ y, μ.real ({ω | ω (n + 1) = y} ∩ A) * φ y =
    ∑ j, μ.real ({ω | ω n = j} ∩ A) * (transitionMatrix K *ᵥ φ) j
  have hkey (y : S) : μ.real ({ω | ω (n + 1) = y} ∩ A) =
      ∑ j, μ.real ({ω | ω n = j} ∩ A) * transitionMatrix K j y := by
    have hmeas : Measurable fun ω : ℕ → S ↦ ω n := measurable_pi_apply n
    have hpart := sum_measureReal_preimage_singleton (μ := μ.restrict
      ({ω : ℕ → S | ω (n + 1) = y} ∩ A)) Finset.univ (f := fun ω : ℕ → S ↦ ω n)
      (fun j _ ↦ measurableSet_visit j n)
    simp only [Finset.coe_univ, Set.preimage_univ, measureReal_restrict_apply_univ,
      measureReal_restrict_apply (hmeas (measurableSet_singleton _))] at hpart
    rw [← hpart]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    show μ.real ({ω | ω n = j} ∩ ({ω | ω (n + 1) = y} ∩ A)) = _
    have h := markovPathMeasure_inter_shift init K n (j := j)
      ({h | h ⟨n, Finset.mem_Iic.2 le_rfl⟩ = j} ∩ B) (fun h hh ↦ hh.1)
      (A := {ω : ℕ → S | ω 1 = y}) (measurableSet_visit y 1)
    have e1 : frestrictLe (π := fun _ : ℕ ↦ S) n ⁻¹'
        ({h | h ⟨n, Finset.mem_Iic.2 le_rfl⟩ = j} ∩ B) = {ω | ω n = j} ∩ A := by
      ext ω; simp [hAdef]
    have e2 : frestrictLe (π := fun _ : ℕ ↦ S) n ⁻¹'
        ({h | h ⟨n, Finset.mem_Iic.2 le_rfl⟩ = j} ∩ B) ∩ shiftBy n ⁻¹' {ω : ℕ → S | ω 1 = y}
        = {ω | ω n = j} ∩ ({ω | ω (n + 1) = y} ∩ A) := by
      ext ω; simp [hAdef, shiftBy]; tauto
    rw [e2, e1] at h
    have hν := chainLaw_visit_toReal_eq_pow K j 1 y
    rw [pow_one] at hν
    rw [measureReal_def, h, ENNReal.toReal_mul, measureReal_def]
    exact congrArg _ hν
  simp_rw [hkey, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-! ### The Poisson martingale -/

omit [DecidableEq S] in
/-- A real function of a path that depends only on the coordinates `0, …, n` is measurable for the
natural filtration at time `n`. -/
lemma stronglyMeasurable_piLE_of_prefix [Nonempty S] (n : ℕ) {Z : (ℕ → S) → ℝ}
    (h : ∀ ω ω' : ℕ → S, (∀ k ≤ n, ω k = ω' k) → Z ω = Z ω') :
    StronglyMeasurable[Filtration.piLE (X := fun _ : ℕ ↦ S) n] Z := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  let ext : (Π _ : Finset.Iic n, S) → ℕ → S :=
    fun h m ↦ if hm : m ≤ n then h ⟨m, Finset.mem_Iic.2 hm⟩ else s₀
  have hZ : Z = (fun h ↦ Z (ext h)) ∘ frestrictLe (π := fun _ : ℕ ↦ S) n := by
    funext ω
    refine h _ _ fun k hk ↦ ?_
    simp [ext, hk, frestrictLe]
  rw [hZ, Filtration.piLE_eq_comap_frestrictLe]
  exact ((measurable_of_finite _).comp (comap_measurable _)).stronglyMeasurable

/-- The martingale `M_n = ∑_{k<n} (g(X_{k+1}) - (P g)(X_k))` attached to a function `g` of the
state. -/
noncomputable def poissonMartingale (g : S → ℝ) (n : ℕ) (ω : ℕ → S) : ℝ :=
  ∑ k ∈ range n, (g (ω (k + 1)) - (transitionMatrix K *ᵥ g) (ω k))

omit [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] in
lemma poissonMartingale_succ_sub (g : S → ℝ) (n : ℕ) (ω : ℕ → S) :
    poissonMartingale K g (n + 1) ω - poissonMartingale K g n ω =
      g (ω (n + 1)) - (transitionMatrix K *ᵥ g) (ω n) := by
  rw [poissonMartingale, poissonMartingale, Finset.sum_range_succ]
  ring

omit [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- The increments of the Poisson martingale are bounded. -/
lemma abs_poissonMartingale_succ_sub_le (g : S → ℝ) (n : ℕ) (ω : ℕ → S) :
    |poissonMartingale K g (n + 1) ω - poissonMartingale K g n ω| ≤
      ∑ y, |g y| + ∑ y, |(transitionMatrix K *ᵥ g) y| := by
  rw [poissonMartingale_succ_sub]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · exact Finset.single_le_sum (f := fun y ↦ |g y|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)
  · exact Finset.single_le_sum (f := fun y ↦ |(transitionMatrix K *ᵥ g) y|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)

omit [DecidableEq S] in
lemma measurable_poissonMartingale (g : S → ℝ) (n : ℕ) :
    Measurable (poissonMartingale K g n) :=
  Finset.measurable_sum _ fun k _ ↦
    ((measurable_of_finite g).comp (measurable_pi_apply (k + 1))).sub
      ((measurable_of_finite (transitionMatrix K *ᵥ g)).comp (measurable_pi_apply k))

/-- **The Poisson martingale is a martingale** of the natural filtration under the law of the chain
with any initial distribution. -/
theorem martingale_poissonMartingale [Nonempty S] (g : S → ℝ) :
    Martingale (poissonMartingale K g) (Filtration.piLE (X := fun _ : ℕ ↦ S))
      (markovPathMeasure init K) := by
  set μ := markovPathMeasure init K
  set c := ∑ y, |g y| + ∑ y, |(transitionMatrix K *ᵥ g) y|
  have hc0 : 0 ≤ c :=
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hint (n : ℕ) : Integrable (poissonMartingale K g n) μ := by
    refine Integrable.of_bound (measurable_poissonMartingale K g n).aestronglyMeasurable (n * c)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_le_mul_of_abs_sub_le (fun _ ↦ by simp [poissonMartingale])
      (abs_poissonMartingale_succ_sub_le K g) n ω
  have hψ (ψ : S → ℝ) (t : ℕ) : Integrable (fun ω : ℕ → S ↦ ψ (ω t)) μ :=
    Integrable.of_bound ((measurable_of_finite ψ).comp (measurable_pi_apply t)).aestronglyMeasurable
      (∑ y, |ψ y|) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact Finset.single_le_sum (f := fun y ↦ |ψ y|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ _))
  refine martingale_nat (fun n ↦ stronglyMeasurable_piLE_of_prefix n fun ω ω' h ↦ ?_) hint
    fun n ↦ ?_
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have := Finset.mem_range.1 hk
    rw [h k (by omega), h (k + 1) (by omega)]
  · refine ae_eq_condExp_of_forall_setIntegral_eq
      (Filtration.le (Filtration.piLE (X := fun _ : ℕ ↦ S)) n)
      (hint (n + 1)) (fun s _ _ ↦ (hint n).integrableOn) (fun s hs _ ↦ ?_)
      (stronglyMeasurable_piLE_of_prefix n fun ω ω' h ↦ ?_).aestronglyMeasurable
    · rw [Filtration.piLE_eq_comap_frestrictLe] at hs
      obtain ⟨B, -, rfl⟩ := hs
      have hsucc : poissonMartingale K g (n + 1) = fun ω ↦ poissonMartingale K g n ω
          + (g (ω (n + 1)) - (transitionMatrix K *ᵥ g) (ω n)) := by
        funext ω; rw [← poissonMartingale_succ_sub]; ring
      have e1 := integral_add (μ := μ.restrict (frestrictLe (π := fun _ : ℕ ↦ S) n ⁻¹' B))
        (f := fun ω ↦ poissonMartingale K g n ω)
        (g := fun ω ↦ g (ω (n + 1)) - (transitionMatrix K *ᵥ g) (ω n))
        (hint n).integrableOn ((hψ g (n + 1)).sub (hψ _ n)).integrableOn
      have e2 := integral_sub (μ := μ.restrict (frestrictLe (π := fun _ : ℕ ↦ S) n ⁻¹' B))
        (f := fun ω ↦ g (ω (n + 1))) (g := fun ω ↦ (transitionMatrix K *ᵥ g) (ω n))
        (hψ g (n + 1)).integrableOn (hψ _ n).integrableOn
      rw [hsucc]
      show _ = ∫ x in frestrictLe (π := fun _ : ℕ ↦ S) n ⁻¹' B,
        (poissonMartingale K g n x + (g (x (n + 1)) - (transitionMatrix K *ᵥ g) (x n))) ∂μ
      rw [e1, e2, setIntegral_step K init n B g]
      try ring
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have := Finset.mem_range.1 hk
      rw [h k (by omega), h (k + 1) (by omega)]

/-! ### The almost-sure ergodic theorem -/

/-- **The almost-sure ergodic theorem for a finite irreducible chain** (Saporito Theorem 1.4.32):
under the law of the chain with any initial distribution, the time averages of any `f` converge
almost surely to its stationary mean, `(1/n) ∑_{k<n} f(X_k) → ∑ⱼ πⱼ f(j)`. Neither aperiodicity nor
the strong Markov property is needed. -/
theorem ae_tendsto_timeAverage [Nonempty S] (hirr : IsIrreducible (transitionMatrix K))
    {π : Convexity.StdSimplex ℝ S} (hπ : IsStationary (transitionMatrix K) π) (f : S → ℝ) :
    ∀ᵐ ω ∂markovPathMeasure init K, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ range n, f (ω k)) atTop (𝓝 (∑ j, π.weights j * f j)) := by
  obtain ⟨g, hg⟩ := exists_poisson_solution (transitionMatrix_mem_rowStochastic K) hirr hπ f
  have hgx (x : S) : g x - (transitionMatrix K *ᵥ g) x = f x - ∑ j, π.weights j * f j :=
    congrFun hg x
  set c := ∑ y, |g y| + ∑ y, |(transitionMatrix K *ᵥ g) y|
  have hc0 : 0 ≤ c :=
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  filter_upwards [martingale_ae_tendsto_div (martingale_poissonMartingale K init g)
    (fun ω ↦ by simp [poissonMartingale]) hc0 (abs_poissonMartingale_succ_sub_le K g)] with ω hω
  have hid (n : ℕ) : ∑ k ∈ range n, f (ω k) = n * ∑ j, π.weights j * f j
      + (poissonMartingale K g n ω + g (ω 0) - g (ω n)) := by
    induction n with
    | zero => simp [poissonMartingale]
    | succ n ih =>
      have := poissonMartingale_succ_sub K g n ω
      have := hgx (ω n)
      rw [Finset.sum_range_succ, ih]
      push_cast
      linarith
  set G := ∑ y, |g y|
  have hbdd : Tendsto (fun n : ℕ ↦ (g (ω 0) - g (ω n)) / n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) (tendsto_const_div_atTop_nhds_zero_nat (2 * G))
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    have h0 : |g (ω 0)| ≤ G :=
      Finset.single_le_sum (f := fun y ↦ |g y|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)
    have hn : |g (ω n)| ≤ G :=
      Finset.single_le_sum (f := fun y ↦ |g y|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)
    linarith [abs_sub (g (ω 0)) (g (ω n))]
  have hlim := (tendsto_const_nhds (x := ∑ j, π.weights j * f j)).add (hω.add hbdd)
  rw [add_zero, add_zero] at hlim
  refine hlim.congr' (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩)
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  dsimp only
  rw [hid n]
  field_simp
  ring

/-- **The ergodic package for a finite irreducible chain**: the chain has a stationary
distribution, strictly positive and the only one; every state is recurrent; the time averages of
every function converge almost surely to its stationary mean, from every initial distribution; and
if the chain is aperiodic, the law of `X_n` converges to the stationary distribution from every
starting state. -/
theorem finite_chain_ergodicity [Nonempty S] (hirr : IsIrreducible (transitionMatrix K)) :
    ∃ π : Convexity.StdSimplex ℝ S, IsStationary (transitionMatrix K) π ∧
      (∀ j, 0 < π.weights j) ∧
      (∀ ν, IsStationary (transitionMatrix K) ν → ν = π) ∧
      (∀ i, chainLaw K i {ω | ∃ n, 0 < n ∧ ω n = i} = 1) ∧
      (∀ (init : PMF S) (f : S → ℝ), ∀ᵐ ω ∂markovPathMeasure init K, Tendsto
        (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ range n, f (ω k)) atTop (𝓝 (∑ j, π.weights j * f j))) ∧
      (IsAperiodic (transitionMatrix K) → ∀ i j, Tendsto
        (fun n : ℕ ↦ (chainLaw K i {ω | ω n = j}).toReal) atTop (𝓝 (π.weights j))) := by
  have hP := transitionMatrix_mem_rowStochastic K
  obtain ⟨π, hπ⟩ := exists_isStationary_of_isIrreducible hP hirr
  exact ⟨π, hπ, hπ.weights_pos hP hirr, fun ν hν ↦ hπ.eq_of_isIrreducible hP hirr hν,
    chainLaw_return_eq_one_of_isIrreducible K hirr,
    fun init f ↦ ae_tendsto_timeAverage K init hirr hπ f,
    fun hap ↦ tendsto_chainLaw_visit K hirr hap hπ⟩

end MathFinLib.FiniteMarkov
