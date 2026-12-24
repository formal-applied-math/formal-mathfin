/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Martingales.ClassD
public import MathFinLib.Probability.Martingales.LowerBoundedLimit
public import MathFinLib.Probability.Martingales.Semimartingale.PredictableBracket
public import MathFinLib.Probability.Martingales.Semimartingale.StochasticExponential

/-!
# Continuous martingales of bounded mean oscillation

A continuous local martingale `M` with bracket `⟨M⟩` has **bounded mean oscillation** on `[0, T]` if
`E[⟨M⟩_T - ⟨M⟩_t | 𝓕_t] ≤ K < ∞` for all `t ≤ T`. The condition concerns the process
`R_t = ⟨M⟩_T - ⟨M⟩_t` of what is still to come. It is stated here for any process with values in
`[0, ∞]`, through integrals over the events known at `t`, so that no integrability has to be
assumed first. The equivalence with the conditional expectation and with the same bound at all
stopping times `τ ≤ T` is proved.

Two consequences are drawn from the bound. The first is the energy inequality
`E[(A_T - A_t)ⁿ | 𝓕_t] ≤ n! Kⁿ`, for every adapted process `A` whose paths are almost surely
continuous and increasing on `[0, T]`, and with it the exponential moments
`E[exp (l (A_T - A_t)) | 𝓕_t] ≤ 1 / (1 - l K)`. The second is Kazamaki's theorem: the stochastic
exponential `exp (M - ⟨M⟩ / 2)` is a martingale of class D on `[0, T]`, closed by its value at `T`,
so it is the density process of a probability measure. `K` need not be small, and Novikov's
condition is not assumed. The horizon `T` is finite. Kazamaki's theorem is for an infinite horizon;
that case is not proved.

Kazamaki's theorem is proved without the reverse Hölder inequality. Let `N = exp (M - ⟨M⟩ / 2)`, and
let `σ` be the first time that `N` reaches the level `n + 2`. The increment of `log N` after `σ` has
a conditional mean of at least `-K / 2`, and Jensen's inequality, in the form `eˣ ≥ 1 + x`, gives
`E[N_σ; σ ≤ T] ≤ e^{K / 2} E[N_T; σ ≤ T]`. The right side tends to `0` as `n → ∞`, so `N` loses no
mass on `[0, T]`.

## Main definitions

* `CondMeanLE 𝓕 P T R K`: `E[R_t | 𝓕_t] ≤ K` for all `t ≤ T`.

## Main results

* `condMeanLE_iff_condExp_le`: the bound in terms of Mathlib's conditional expectation.
* `condMeanLE_iff_stoppingTime`: the bound at all times is the bound at all stopping times.
* `pow_succ_le_sum_of_antitone`: a power as a lower Riemann sum, with the error.
* `condMeanLE_pow`: the energy inequalities.
* `condMeanLE_exp`: exponential moments.
* `IsLocalBracket.isLocalMartingale_exp`: `exp (M - ⟨M⟩ / 2)` is a local martingale.
* `IsLocalBracket.martingale_exp_of_condMeanLE`: Kazamaki's theorem on a complete filtration.
* `IsLocalBracket.martingale_exp_of_isLocalMartingale`: the same on any filtration, given that
  `exp (M - ⟨M⟩ / 2)` is a local martingale.

## References

* [Kazamaki, *Continuous Exponential Martingales and BMO*][Kazamaki1994], Chapter 2

## Tags

BMO martingale, energy inequality, stochastic exponential, uniform integrability, Kazamaki,
MSC 60G44, MSC 60H05
-/

@[expose] public section

noncomputable section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
  {R R' : ℝ≥0 → Ω → ℝ≥0∞} {K K' : ℝ≥0∞}

/-! ### Conditional means of the remainder -/

/-- **`E[R_t | 𝓕_t] ≤ K` for all `t ≤ T`**, for a process `R` with values in `[0, ∞]`: on every
event `F` known at `t`, `∫_F R_t dP ≤ K P(F)`. -/
def CondMeanLE (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) (R : ℝ≥0 → Ω → ℝ≥0∞)
    (K : ℝ≥0∞) : Prop :=
  ∀ t ≤ T, ∀ F, MeasurableSet[𝓕 t] F → ∫⁻ ω in F, R t ω ∂P ≤ K * P F

namespace CondMeanLE

theorem mono (h : CondMeanLE 𝓕 P T R K) (hR : ∀ t ≤ T, ∀ᵐ ω ∂P, R' t ω ≤ R t ω) (hK : K ≤ K') :
    CondMeanLE 𝓕 P T R' K' := fun t ht F hF ↦
  (lintegral_mono_ae (ae_restrict_of_ae (hR t ht))).trans ((h t ht F hF).trans (by gcongr))

/-- The bound with a weight that is known at the time. -/
theorem lintegral_mul_le (h : CondMeanLE 𝓕 P T R K) {t : ℝ≥0} (ht : t ≤ T) (hR : Measurable (R t))
    {g : Ω → ℝ≥0∞} (hg : Measurable[𝓕 t] g) :
    ∫⁻ ω, g ω * R t ω ∂P ≤ K * ∫⁻ ω, g ω ∂P := by
  have h1 : (P.withDensity (R t)).trim (𝓕.le t) ≤ K • P.trim (𝓕.le t) := by
    refine Measure.le_iff.2 fun F hF ↦ ?_
    rw [trim_measurableSet_eq _ hF, withDensity_apply _ (𝓕.le t F hF), smul_apply,
      trim_measurableSet_eq _ hF, smul_eq_mul]
    exact h t ht F hF
  calc ∫⁻ ω, g ω * R t ω ∂P = ∫⁻ ω, g ω ∂(P.withDensity (R t)) := by
        rw [lintegral_withDensity_eq_lintegral_mul _ hR (hg.mono (𝓕.le t) le_rfl)]
        exact lintegral_congr fun ω ↦ mul_comm _ _
    _ = ∫⁻ ω, g ω ∂(P.withDensity (R t)).trim (𝓕.le t) := (lintegral_trim _ hg).symm
    _ ≤ ∫⁻ ω, g ω ∂(K • P.trim (𝓕.le t)) := lintegral_mono' h1 le_rfl
    _ = _ := by rw [lintegral_smul_measure, lintegral_trim _ hg, smul_eq_mul]

/-- **From fixed times to stopping times.** If the paths of `R` are right-continuous, then
`E[R_τ | 𝓕_τ] ≤ K` on `{τ ≤ T}` for every stopping time `τ`. -/
theorem lintegral_stoppingTime_le (h : CondMeanLE 𝓕 P T R K) (hR : ∀ t, Measurable (R t))
    (hRc : ∀ ω t, ContinuousWithinAt (fun s ↦ R s ω) (Ici t) t) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) {F : Set Ω} (hF : MeasurableSet[hτ.measurableSpace] F) :
    ∫⁻ ω in F ∩ {ω | τ ω ≤ T}, R (τ ω).untopA ω ∂P ≤ K * P (F ∩ {ω | τ ω ≤ T}) := by
  -- the grid of mesh `2⁻ⁿ`, cut off at `T`
  let d (n k : ℕ) : ℝ≥0 := min (k / 2 ^ n) T
  have hd (n k : ℕ) : d n k ≤ T := min_le_right _ _
  let G (ω : Ω) (n : ℕ) : ℕ := ⌈(τ ω).untopA * 2 ^ n⌉₊
  let E (n k : ℕ) : Set Ω := {ω | τ ω ≤ T ∧ G ω n = k}
  have hE (n k : ℕ) : E n k = {ω | τ ω ≤ (d n k : ℝ≥0)}
      \ ⋃ j < k, {ω | τ ω ≤ (d n j : ℝ≥0)} := by
    ext ω
    have hp : (0 : ℝ≥0) < 2 ^ n := by positivity
    by_cases hω : τ ω ≤ T
    · obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top hω)
      rw [← hs, WithTop.coe_le_coe] at hω
      have h1 (j : ℕ) : s ≤ d n j ↔ ⌈s * 2 ^ n⌉₊ ≤ j := by
        rw [Nat.ceil_le, ← le_div_iff₀ hp]
        simp [d, hω]
      simp only [E, G, mem_ofPred_eq, Set.mem_sdiff, mem_iUnion, ← hs, WithTop.untopA_coe,
        WithTop.coe_le_coe, h1, hω, true_and, exists_prop, not_exists, not_and, not_le]
      constructor
      · rintro rfl
        exact ⟨le_rfl, fun _ h ↦ h⟩
      · rintro ⟨h2, h3⟩
        by_contra h4
        exact (h3 _ (lt_of_le_of_ne h2 h4)).false
    · have h1 (j : ℕ) : ¬ τ ω ≤ (d n j : ℝ≥0) := fun h ↦
        hω (h.trans (WithTop.coe_le_coe.2 (hd n j)))
      exact ⟨fun h ↦ absurd h.1 hω, fun h ↦ absurd h.1 (h1 k)⟩
  have hEm (n k : ℕ) : MeasurableSet[𝓕 (d n k)] (F ∩ E n k) := by
    rw [hE, ← inter_sdiff_assoc]
    refine (hF.2 (d n k)).diff (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun hj ↦
      𝓕.mono ?_ _ (hτ.measurableSet_le (d n j)))
    simp only [d]
    gcongr
  have hEu (n : ℕ) : F ∩ {ω | τ ω ≤ T} = ⋃ k, F ∩ E n k := by
    ext ω
    simp [E]
  have hEd (n : ℕ) : Pairwise (Function.onFun Disjoint fun k ↦ F ∩ E n k) := fun i j hij ↦
    Set.disjoint_left.2 fun ω h1 h2 ↦ hij (h1.2.2.symm.trans h2.2.2)
  -- the bound at the grid point after `τ`
  have h1 (n : ℕ) : ∫⁻ ω in F ∩ {ω | τ ω ≤ T}, R (d n (G ω n)) ω ∂P
      ≤ K * P (F ∩ {ω | τ ω ≤ T}) := by
    have hm (k : ℕ) := 𝓕.le _ _ (hEm n k)
    rw [hEu n, lintegral_iUnion hm (hEd n), measure_iUnion (hEd n) hm, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun k ↦ le_trans (le_of_eq ?_) (h (d n k) (hd n k) _ (hEm n k))
    exact setLIntegral_congr_fun (hm k) fun ω hω ↦ by simp only [hω.2.2]
  have hFm : MeasurableSet (F ∩ {ω | τ ω ≤ T}) := 𝓕.le T _ (hF.2 T)
  have hGm (n : ℕ) : AEMeasurable (fun ω ↦ R (d n (G ω n)) ω) (P.restrict (F ∩ {ω | τ ω ≤ T})) := by
    rw [hEu n]
    refine (aemeasurable_iUnion_iff (μ := P)).2 fun k ↦ ?_
    refine (hR (d n k)).aemeasurable.congr ?_
    filter_upwards [ae_restrict_mem (𝓕.le _ _ (hEm n k))] with ω hω
    simp only [hω.2.2]
  calc ∫⁻ ω in F ∩ {ω | τ ω ≤ T}, R (τ ω).untopA ω ∂P
    _ ≤ ∫⁻ ω in F ∩ {ω | τ ω ≤ T}, liminf (fun n ↦ R (d n (G ω n)) ω) atTop ∂P := by
      refine setLIntegral_mono' hFm fun ω hω ↦ le_of_eq (Tendsto.liminf_eq ?_).symm
      have hω2 : τ ω ≤ (T : WithTop ℝ≥0) := hω.2
      obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top hω2)
      have hsT : s ≤ T := by rwa [← hs, WithTop.coe_le_coe] at hω2
      simp only [G, ← hs, WithTop.untopA_coe]
      have hle (n : ℕ) : s ≤ d n ⌈s * 2 ^ n⌉₊ := by
        refine le_min ?_ hsT
        rw [le_div_iff₀ (by positivity)]
        exact Nat.le_ceil _
      have hge (n : ℕ) : d n ⌈s * 2 ^ n⌉₊ ≤ s + (1 / 2) ^ n := by
        refine (min_le_left _ _).trans ?_
        rw [div_le_iff₀ (by positivity), add_mul, ← mul_pow]
        simpa using (Nat.ceil_lt_add_one (zero_le (a := s * 2 ^ n))).le
      refine (hRc ω s).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall hle⟩)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hle hge
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ≥0)) zero_le
        (by rw [← NNReal.coe_lt_coe]; norm_num)).const_add s
    _ ≤ liminf (fun n ↦ ∫⁻ ω in F ∩ {ω | τ ω ≤ T}, R (d n (G ω n)) ω ∂P) atTop :=
      lintegral_liminf_le' hGm
    _ ≤ _ := (liminf_le_liminf (.of_forall h1)).trans_eq (liminf_const _)

/-- **Fixed times and stopping times give the same bound.** For a process with right-continuous
paths, `E[R_t | 𝓕_t] ≤ K` for all `t ≤ T` if and only if `E[R_τ | 𝓕_τ] ≤ K` on `{τ ≤ T}` for all
stopping times `τ`. -/
theorem _root_.MathFinLib.condMeanLE_iff_stoppingTime (hR : ∀ t, Measurable (R t))
    (hRc : ∀ ω t, ContinuousWithinAt (fun s ↦ R s ω) (Ici t) t) :
    CondMeanLE 𝓕 P T R K ↔ ∀ (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime 𝓕 τ) (F : Set Ω),
      MeasurableSet[hτ.measurableSpace] F →
        ∫⁻ ω in F ∩ {ω | τ ω ≤ T}, R (τ ω).untopA ω ∂P ≤ K * P (F ∩ {ω | τ ω ≤ T}) := by
  refine ⟨fun h τ hτ F hF ↦ h.lintegral_stoppingTime_le hR hRc hτ hF, fun h t ht F hF ↦ ?_⟩
  have hc := isStoppingTime_const 𝓕 t
  have h1 := h _ hc F (by rwa [IsStoppingTime.measurableSpace_const])
  have h2 : F ∩ {_ω : Ω | (t : WithTop ℝ≥0) ≤ T} = F :=
    inter_eq_left.2 fun _ _ ↦ WithTop.coe_le_coe.2 ht
  rw [h2] at h1
  simpa only [WithTop.untopA_coe] using h1

/-- **The bound as a conditional expectation**: for a nonnegative process `X` with integrable
values, `E[X_t | 𝓕_t] ≤ K` almost surely for all `t ≤ T`. -/
theorem _root_.MathFinLib.condMeanLE_iff_condExp_le [IsFiniteMeasure P] {X : ℝ≥0 → Ω → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hX : ∀ t ≤ T, Integrable (X t) P) (hX0 : ∀ t ≤ T, 0 ≤ᵐ[P] X t) :
    CondMeanLE 𝓕 P T (fun t ω ↦ ENNReal.ofReal (X t ω)) (ENNReal.ofReal K) ↔
      ∀ t ≤ T, P[X t | 𝓕 t] ≤ᵐ[P] fun _ ↦ K := by
  refine forall₂_congr fun t ht ↦ ?_
  have h1 (F : Set Ω) (hF : MeasurableSet[𝓕 t] F) : ∫⁻ ω in F, ENNReal.ofReal (X t ω) ∂P
      = ENNReal.ofReal (∫ ω in F, (P[X t | 𝓕 t]) ω ∂P) := by
    rw [setIntegral_condExp (𝓕.le t) (hX t ht) hF, ofReal_integral_eq_lintegral_ofReal
      (hX t ht).restrict (ae_restrict_of_ae (hX0 t ht))]
  have h2 (F : Set Ω) : ENNReal.ofReal K * P F = ENNReal.ofReal (∫ _ in F, K ∂P) := by
    rw [setIntegral_const, smul_eq_mul, mul_comm (P.real F), ENNReal.ofReal_mul hK,
      ofReal_measureReal]
  constructor
  · intro h
    refine ae_le_of_ae_le_trim (hm := 𝓕.le t) (ae_le_of_forall_setIntegral_le
      (integrable_condExp.trim (𝓕.le t) stronglyMeasurable_condExp) (integrable_const K)
      fun F hF _ ↦ ?_)
    rw [← setIntegral_trim (𝓕.le t) stronglyMeasurable_condExp hF,
      ← setIntegral_trim (𝓕.le t) stronglyMeasurable_const hF]
    have h3 := h F hF
    rw [h1 F hF, h2] at h3
    exact (ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg (𝓕.le t F hF) fun _ _ ↦ hK)).1 h3
  · intro h F hF
    rw [h1 F hF, h2]
    exact ENNReal.ofReal_le_ofReal (setIntegral_mono_ae integrable_condExp.restrict
      (integrable_const K).restrict h)

end CondMeanLE

/-! ### Energy inequalities -/

section Energy

variable {A : ℝ≥0 → Ω → ℝ}

/-- **A power as a lower Riemann sum.** Let the sequence `r` decrease to `r N = 0` in steps of at
most `δ`. Then `r₀ⁿ⁺¹ / (n + 1)`, the integral of `xⁿ` over `[0, r₀]`, exceeds the lower Riemann sum
over the points `r i` by at most `δ r₀ⁿ`. -/
theorem pow_succ_le_sum_of_antitone {r : ℕ → ℝ} (hr : Antitone r) {N : ℕ} (h0 : r N = 0) {δ : ℝ}
    (hδ : ∀ i, r i - r (i + 1) ≤ δ) (n : ℕ) :
    r 0 ^ (n + 1) ≤ (n + 1) * (∑ i ∈ Finset.range N, r (i + 1) ^ n * (r i - r (i + 1))
      + δ * r 0 ^ n) := by
  have hr0 {i : ℕ} (hi : i ≤ N) : 0 ≤ r i := h0 ▸ hr hi
  have hs (i : ℕ) : 0 ≤ r i - r (i + 1) := sub_nonneg.2 (hr (Nat.le_succ i))
  have hδ0 : 0 ≤ δ := (hs 0).trans (hδ 0)
  have hpow {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) :
      x ^ (n + 1) - y ^ (n + 1) ≤ (n + 1) * (x ^ n * (x - y)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hx := hy.trans hxy
      have h1 : y ^ (n + 1) * (x - y) ≤ x ^ (n + 1) * (x - y) := by gcongr
      have h2 := mul_le_mul_of_nonneg_left ih hx
      push_cast
      calc x ^ (n + 1 + 1) - y ^ (n + 1 + 1)
        _ = x * (x ^ (n + 1) - y ^ (n + 1)) + y ^ (n + 1) * (x - y) := by ring
        _ ≤ x * ((n + 1) * (x ^ n * (x - y))) + x ^ (n + 1) * (x - y) := add_le_add h2 h1
        _ = _ := by ring
  calc r 0 ^ (n + 1) = ∑ i ∈ Finset.range N, (r i ^ (n + 1) - r (i + 1) ^ (n + 1)) := by
        rw [Finset.sum_range_sub', h0]
        simp
    _ ≤ ∑ i ∈ Finset.range N, (n + 1) * (r (i + 1) ^ n * (r i - r (i + 1))
          + δ * (r i ^ n - r (i + 1) ^ n)) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi' : i + 1 ≤ N := Finset.mem_range.1 hi
        refine (hpow (hr0 hi') (hr (Nat.le_succ i))).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 : 0 ≤ r i ^ n - r (i + 1) ^ n :=
          sub_nonneg.2 (pow_le_pow_left₀ (hr0 hi') (hr (Nat.le_succ i)) n)
        nlinarith [mul_le_mul_of_nonneg_right (hδ i) h1]
    _ = (n + 1) * (∑ i ∈ Finset.range N, r (i + 1) ^ n * (r i - r (i + 1))
          + δ * (r 0 ^ n - r N ^ n)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_sub']
    _ ≤ _ := by
        gcongr
        exact sub_le_self _ (pow_nonneg (hr0 le_rfl) n)

/-- **The energy inequalities.** Let `A` be adapted, with paths that are almost surely increasing
and continuous on `[0, T]`, and let `E[A_T - A_t | 𝓕_t] ≤ K` for `t ≤ T`. Then
`E[(A_T - A_t)ⁿ | 𝓕_t] ≤ n! Kⁿ` for all `n`. -/
theorem condMeanLE_pow (hA : StronglyAdapted 𝓕 A) (hm : ∀ᵐ ω ∂P, MonotoneOn (A · ω) (Iic T))
    (hc : ∀ᵐ ω ∂P, ContinuousOn (A · ω) (Iic T))
    (h : CondMeanLE 𝓕 P T (fun t ω ↦ ENNReal.ofReal (A T ω - A t ω)) K) (n : ℕ) :
    CondMeanLE 𝓕 P T (fun t ω ↦ ENNReal.ofReal (A T ω - A t ω) ^ n) (n.factorial * K ^ n) := by
  have hAm (t : ℝ≥0) : Measurable (A t) := ((hA t).mono (𝓕.le t)).measurable
  induction n with
  | zero => exact fun t _ F _ ↦ by simp
  | succ n ih =>
    intro t ht F hF
    have hFm := 𝓕.le t F hF
    -- the grid on `[t, T]`
    let d (N i : ℕ) : ℝ≥0 := min (t + i * ((T - t) / (N + 1))) T
    have hdm (N : ℕ) : Monotone (d N) := fun i j hij ↦ by
      simp only [d]
      gcongr
    have hd0 (N : ℕ) : d N 0 = t := by simp [d, ht]
    have hdN (N : ℕ) : d N (N + 1) = T := by
      have h1 : ((N : ℝ≥0) + 1) * ((T - t) / (N + 1)) = T - t := mul_div_cancel₀ _ (by positivity)
      simp only [d, Nat.cast_add, Nat.cast_one, h1, add_tsub_cancel_of_le ht, min_self]
    have hdt (N i : ℕ) : t ≤ d N i := (hd0 N).ge.trans (hdm N (Nat.zero_le i))
    have hdT (N i : ℕ) : d N i ≤ T := min_le_right _ _
    let S (N : ℕ) (ω : Ω) : ℝ≥0∞ := ∑ i ∈ Finset.range (N + 1),
      ENNReal.ofReal (A T ω - A (d N (i + 1)) ω) ^ n
        * ENNReal.ofReal (A (d N (i + 1)) ω - A (d N i) ω)
    have hSm (N : ℕ) : Measurable (S N) := Finset.measurable_fun_sum _ fun i _ ↦
      ((((hAm _).sub (hAm _)).ennreal_ofReal.pow_const n).mul
        ((hAm _).sub (hAm _)).ennreal_ofReal)
    -- the mean of the lower sums
    have h1 (N : ℕ) : ∫⁻ ω in F, S N ω ∂P ≤ n.factorial * K ^ n * (K * P F) := by
      have h2 (i : ℕ) : ∫⁻ ω in F, ENNReal.ofReal (A T ω - A (d N (i + 1)) ω) ^ n
          * ENNReal.ofReal (A (d N (i + 1)) ω - A (d N i) ω) ∂P
          ≤ n.factorial * K ^ n
            * ∫⁻ ω in F, ENNReal.ofReal (A (d N (i + 1)) ω - A (d N i) ω) ∂P := by
        have h3 : Measurable[𝓕 (d N (i + 1))]
            (F.indicator fun ω ↦ ENNReal.ofReal (A (d N (i + 1)) ω - A (d N i) ω)) :=
          ((hA _).measurable.sub (((hA _).mono
            (𝓕.mono (hdm N (Nat.le_succ i)))).measurable)).ennreal_ofReal.indicator
            (𝓕.mono (hdt N _) _ hF)
        have h4 := ih.lintegral_mul_le (hdT N (i + 1))
          (((hAm T).sub (hAm _)).ennreal_ofReal.pow_const n) h3
        rw [← lintegral_indicator hFm, ← lintegral_indicator hFm]
        refine le_trans (lintegral_mono fun ω ↦ ?_) h4
        by_cases hω : ω ∈ F
        · simp only [indicator_of_mem hω, mul_comm, le_refl]
        · simp only [indicator_of_notMem hω, zero_mul, le_refl]
      calc ∫⁻ ω in F, S N ω ∂P = ∑ i ∈ Finset.range (N + 1),
            ∫⁻ ω in F, ENNReal.ofReal (A T ω - A (d N (i + 1)) ω) ^ n
              * ENNReal.ofReal (A (d N (i + 1)) ω - A (d N i) ω) ∂P :=
            lintegral_finsetSum _ fun i _ ↦ (((hAm _).sub (hAm _)).ennreal_ofReal.pow_const n).mul
              ((hAm _).sub (hAm _)).ennreal_ofReal
        _ ≤ ∑ i ∈ Finset.range (N + 1), n.factorial * K ^ n
              * ∫⁻ ω in F, ENNReal.ofReal (A (d N (i + 1)) ω - A (d N i) ω) ∂P :=
            Finset.sum_le_sum fun i _ ↦ h2 i
        _ = n.factorial * K ^ n * ∫⁻ ω in F, ENNReal.ofReal (A T ω - A t ω) ∂P := by
            have h5 (i : ℕ) : Measurable fun ω ↦
                ENNReal.ofReal (A (d N (i + 1)) ω - A (d N i) ω) :=
              ((hAm _).sub (hAm _)).ennreal_ofReal
            rw [← Finset.mul_sum, ← lintegral_finsetSum _ fun i _ ↦ h5 i]
            congr 1
            refine lintegral_congr_ae (ae_restrict_of_ae ?_)
            filter_upwards [hm] with ω hmω
            rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
              sub_nonneg.2 (hmω (hdT N _) (hdT N _) (hdm N (Nat.le_succ i))),
              Finset.sum_range_sub (fun i ↦ A (d N i) ω), hdN, hd0]
        _ ≤ _ := by
            gcongr
            exact h t ht F hF
    -- the power is at most the limit of the lower sums
    have h2 : ∀ᵐ ω ∂P, ENNReal.ofReal (A T ω - A t ω) ^ (n + 1)
        ≤ (n + 1 : ℝ≥0∞) * liminf (fun N ↦ S N ω) atTop := by
      filter_upwards [hm, hc] with ω hmω hcω
      set a := A T ω - A t ω with ha
      have hdmω (N : ℕ) : Monotone fun i ↦ A (d N i) ω := fun i j hij ↦
        hmω (hdT N i) (hdT N j) (hdm N hij)
      have ha0 : 0 ≤ a := sub_nonneg.2 (hmω ht self_mem_Iic ht)
      let r (N i : ℕ) : ℝ := A T ω - A (d N i) ω
      have hr (N : ℕ) : Antitone (r N) := fun i j hij ↦
        sub_le_sub_left (hdmω N hij) _
      have hS (N : ℕ) : S N ω = ENNReal.ofReal
          (∑ i ∈ Finset.range (N + 1), r N (i + 1) ^ n * (r N i - r N (i + 1))) := by
        have hr0 (i : ℕ) : 0 ≤ r N i := sub_nonneg.2 (hmω (hdT N i) self_mem_Iic (hdT N i))
        have hrs (i : ℕ) : 0 ≤ r N i - r N (i + 1) := sub_nonneg.2 (hr N (Nat.le_succ i))
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (pow_nonneg (hr0 _) n) (hrs i)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ENNReal.ofReal_mul (pow_nonneg (hr0 _) n), ENNReal.ofReal_pow (hr0 _)]
        simp only [r, sub_sub_sub_cancel_left]
      -- the mesh in the values of `A` tends to zero
      have hu := (isCompact_Icc (a := t) (b := T)).uniformContinuousOn_of_continuous
        (hcω.mono Icc_subset_Iic_self)
      have h3 (δ : ℝ) (hδ : 0 < δ) :
          ENNReal.ofReal (a ^ (n + 1) / (n + 1) - δ * a ^ n) ≤ liminf (fun N ↦ S N ω) atTop := by
        obtain ⟨η, hη, h4⟩ := Metric.uniformContinuousOn_iff.1 hu δ hδ
        have h5 : Tendsto (fun N : ℕ ↦ ((T - t : ℝ≥0) : ℝ) / (N + 1)) atTop (𝓝 0) := by
          have h6 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
            ((T - t : ℝ≥0) : ℝ)
          simpa only [mul_one_div, mul_zero] using h6
        refine le_liminf_of_le (by isBoundedDefault) ?_
        filter_upwards [h5.eventually_lt_const hη] with N hN
        rw [hS]
        refine ENNReal.ofReal_le_ofReal ?_
        have h6 (i : ℕ) : r N i - r N (i + 1) ≤ δ := by
          have h7 : dist (d N (i + 1)) (d N i) < η := by
            refine lt_of_le_of_lt ?_ hN
            rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2
              (hdm N (Nat.le_succ i)))), sub_le_iff_le_add']
            have h9 : d N (i + 1) ≤ d N i + (T - t) / (N + 1) := by
              simp only [d, ← min_add_add_right]
              refine min_le_min (le_of_eq ?_) le_self_add
              push_cast
              ring
            exact_mod_cast h9
          have h8 := h4 _ ⟨hdt N _, hdT N _⟩ _ ⟨hdt N _, hdT N _⟩ h7
          rw [Real.dist_eq] at h8
          simp only [r, sub_sub_sub_cancel_left]
          exact (le_abs_self _).trans h8.le
        have h7 := pow_succ_le_sum_of_antitone (hr N) (N := N + 1) (by simp [r, hdN]) h6 n
        have h8 : r N 0 = a := by simp [r, hd0, ha]
        rw [h8] at h7
        rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
        linarith
      have h4 : ENNReal.ofReal (a ^ (n + 1) / (n + 1)) ≤ liminf (fun N ↦ S N ω) atTop := by
        have h5 : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (a ^ (n + 1) / (n + 1) - δ * a ^ n))
            (𝓝[>] 0) (𝓝 (ENNReal.ofReal (a ^ (n + 1) / (n + 1)))) := by
          refine ENNReal.tendsto_ofReal (Tendsto.mono_left ?_ nhdsWithin_le_nhds)
          exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
        exact le_of_tendsto h5 (eventually_mem_nhdsWithin.mono h3)
      calc ENNReal.ofReal a ^ (n + 1)
        _ = (n + 1 : ℝ≥0∞) * ENNReal.ofReal (a ^ (n + 1) / (n + 1)) := by
          rw [← ENNReal.ofReal_pow ha0, show (n + 1 : ℝ≥0∞) = ENNReal.ofReal (n + 1) by
            rw [ENNReal.ofReal_add (by positivity) zero_le_one]; simp, ← ENNReal.ofReal_mul
            (by positivity)]
          congr 1
          field_simp
        _ ≤ _ := by gcongr
    calc ∫⁻ ω in F, ENNReal.ofReal (A T ω - A t ω) ^ (n + 1) ∂P
      _ ≤ ∫⁻ ω in F, (n + 1 : ℝ≥0∞) * liminf (fun N ↦ S N ω) atTop ∂P :=
        lintegral_mono_ae (ae_restrict_of_ae h2)
      _ = (n + 1 : ℝ≥0∞) * ∫⁻ ω in F, liminf (fun N ↦ S N ω) atTop ∂P :=
        lintegral_const_mul' _ _ (by finiteness)
      _ ≤ (n + 1 : ℝ≥0∞) * (n.factorial * K ^ n * (K * P F)) := by
        gcongr
        exact (lintegral_liminf_le hSm).trans
          ((liminf_le_liminf (.of_forall h1)).trans_eq (liminf_const _))
      _ = _ := by
        rw [Nat.factorial_succ]
        push_cast
        ring

/-- **Exponential moments.** Let `A` be adapted, with paths that are almost surely increasing and
continuous on `[0, T]`, and let `E[A_T - A_t | 𝓕_t] ≤ K` for `t ≤ T`. Then
`E[exp (l (A_T - A_t)) | 𝓕_t] ≤ 1 / (1 - l K)` for `l ≥ 0`, a finite bound if `l K < 1`. -/
theorem condMeanLE_exp (hA : StronglyAdapted 𝓕 A) (hm : ∀ᵐ ω ∂P, MonotoneOn (A · ω) (Iic T))
    (hc : ∀ᵐ ω ∂P, ContinuousOn (A · ω) (Iic T))
    (h : CondMeanLE 𝓕 P T (fun t ω ↦ ENNReal.ofReal (A T ω - A t ω)) K) (l : ℝ≥0) :
    CondMeanLE 𝓕 P T (fun t ω ↦ ENNReal.ofReal (Real.exp (l * (A T ω - A t ω))))
      (1 - l * K)⁻¹ := by
  have hAm (t : ℝ≥0) : Measurable (A t) := ((hA t).mono (𝓕.le t)).measurable
  intro t ht F hF
  have h1 : ∀ᵐ ω ∂P, ENNReal.ofReal (Real.exp (l * (A T ω - A t ω)))
      = ∑' n : ℕ, (l : ℝ≥0∞) ^ n / n.factorial * ENNReal.ofReal (A T ω - A t ω) ^ n := by
    filter_upwards [hm] with ω hmω
    have h0 : 0 ≤ A T ω - A t ω := sub_nonneg.2 (hmω ht self_mem_Iic ht)
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div,
      ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)
      (Real.summable_pow_div_factorial _)]
    refine tsum_congr fun n ↦ ?_
    rw [ENNReal.ofReal_div_of_pos (by positivity), mul_pow, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow l.coe_nonneg, ENNReal.ofReal_pow h0, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_natCast, ENNReal.mul_div_right_comm]
  calc ∫⁻ ω in F, ENNReal.ofReal (Real.exp (l * (A T ω - A t ω))) ∂P
    _ = ∑' n : ℕ, (l : ℝ≥0∞) ^ n / n.factorial
          * ∫⁻ ω in F, ENNReal.ofReal (A T ω - A t ω) ^ n ∂P := by
      have h2 (n : ℕ) : Measurable fun ω ↦ ENNReal.ofReal (A T ω - A t ω) ^ n :=
        ((hAm T).sub (hAm t)).ennreal_ofReal.pow_const n
      rw [lintegral_congr_ae (ae_restrict_of_ae h1),
        lintegral_tsum fun n ↦ ((h2 n).const_mul _).aemeasurable]
      exact tsum_congr fun n ↦ lintegral_const_mul _ (h2 n)
    _ ≤ ∑' n : ℕ, (l * K) ^ n * P F := by
      refine tsum_le_tsum fun n ↦ ?_
      have h3 : (n.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
      calc (l : ℝ≥0∞) ^ n / n.factorial * ∫⁻ ω in F, ENNReal.ofReal (A T ω - A t ω) ^ n ∂P
        _ ≤ (l : ℝ≥0∞) ^ n / n.factorial * (n.factorial * K ^ n * P F) := by
          gcongr
          exact condMeanLE_pow hA hm hc h n t ht F hF
        _ = (l : ℝ≥0∞) ^ n / n.factorial * n.factorial * (K ^ n * P F) := by ring
        _ = _ := by
          rw [ENNReal.div_mul_cancel h3 (ENNReal.natCast_ne_top _)]
          ring
    _ = _ := by rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]

end Energy

/-! ### The stochastic exponential -/

section Kazamaki

variable [IsProbabilityMeasure P] {M A : ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure P] in
private lemma stronglyAdapted_exp (hA : IsLocalBracket 𝓕 P M A) (had : StronglyAdapted 𝓕 M) :
    StronglyAdapted 𝓕 fun t ω ↦ Real.exp (M t ω - A t ω / 2) := fun t ↦
  Real.continuous_exp.comp_stronglyMeasurable
    ((had t).sub ((hA.adapted t).mul_const 2⁻¹) : StronglyMeasurable[𝓕 t] fun ω ↦ M t ω - A t ω / 2)

/-- `exp (M - ⟨M⟩ / 2)` is a local martingale. -/
theorem IsLocalBracket.isLocalMartingale_exp [𝓕.IsComplete P] (hA : IsLocalBracket 𝓕 P M A)
    (hM : IsLocalMartingale M 𝓕 P) (had : StronglyAdapted 𝓕 M) (hc : ∀ ω, Continuous (M · ω))
    (h0 : ∀ ω, M 0 ω = 0) :
    IsLocalMartingale (fun t ω ↦ Real.exp (M t ω - A t ω / 2)) 𝓕 P := by
  have hI := (isIntegrator_of_isLocalMartingale hM had
    fun ω ↦ (hc ω).isCadlag).isIntegralOperator_stochInt
  refine isLocalMartingale_of_eq_mul_stochasticExp hI had (fun ω ↦ (hc ω).isCadlag) hM
    (stronglyAdapted_exp hA had)
    (fun ω ↦ (Real.continuous_exp.comp
      ((hc ω).sub ((hA.continuous ω).div_const 2))).isCadlag) ?_
  filter_upwards [hA.stochasticExp_ae_eq hM had hc h0 hI] with ω h t
  simp [h t, h0, hA.zero]

/-- The bound behind `martingale_exp_of_condMeanLE`. If `N = exp (M - ⟨M⟩ / 2)` has the value `b` at
the stopping time `σ` whenever `σ ≤ T`, then `b P(σ ≤ T) ≤ e^{K / 2} E[N_T; σ ≤ T]`. -/
private lemma setIntegral_exp_le (hA : IsLocalBracket 𝓕 P M A)
    (hM : IsLocalMartingale M 𝓕 P) (had : StronglyAdapted 𝓕 M) (hc : ∀ ω, Continuous (M · ω))
    (h0 : ∀ ω, M 0 ω = 0) (hK : K ≠ ∞)
    (h : CondMeanLE 𝓕 P T (fun t ω ↦ ENNReal.ofReal (A T ω - A t ω)) K)
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) {b : ℝ} (hb : 0 ≤ b)
    (hσb : ∀ ω, σ ω ≤ T → Real.exp (M (σ ω).untopA ω - A (σ ω).untopA ω / 2) = b)
    (hi : Integrable (fun ω ↦ Real.exp (M T ω - A T ω / 2)) P) :
    b * P.real {ω | σ ω ≤ T}
      ≤ Real.exp (K.toReal / 2) * ∫ ω in {ω | σ ω ≤ T}, Real.exp (M T ω - A T ω / 2) ∂P := by
  set k := K.toReal with hk
  have hTm : MeasurableSet {ω | σ ω ≤ T} := 𝓕.le T _ (hσ.measurableSet_le T)
  -- the bracket has a finite mean at `T`
  have hAm (t : ℝ≥0) : Measurable (A t) := ((hA.adapted t).mono (𝓕.le t)).measurable
  have hAT : ∫⁻ ω, ENNReal.ofReal (A T ω) ∂P ≠ ∞ := by
    have h1 := h 0 zero_le univ MeasurableSet.univ
    simp only [hA.zero, sub_zero, Measure.restrict_univ, measure_univ, mul_one] at h1
    exact ne_top_of_le_ne_top hK h1
  -- `M` up to `T` is a martingale
  have hYm : Martingale (fun t ↦ M (min t T)) 𝓕 P := by
    have hmT : Continuous fun t : ℝ≥0 ↦ min t T := continuous_id.min continuous_const
    have h1 : IsCadlagIncreasing 𝓕 fun t ↦ A (min t T) :=
      ⟨fun t ↦ (hA.adapted _).mono (𝓕.mono (min_le_left _ _)),
        fun ω ↦ ((hA.continuous ω).comp hmT).isRightContinuous,
        fun ω ↦ by simp [hA.zero],
        fun ω ↦ (hA.mono ω).comp fun _ _ hst ↦ min_le_min_right T hst⟩
    refine (martingale_of_lintegral_ne_top (A := fun t ↦ A (min t T))
      (isLocalMartingale_min_const hM hc T) (.of_forall fun ω ↦ by simp [h0]) h1
      (isLocalMartingale_min_const hA.localMartingale (fun ω ↦ ((hc ω).pow 2).sub
        (hA.continuous ω)) T) (fun t ↦ (had _).mono (𝓕.mono (min_le_left _ _)))
      (fun ω ↦ ((hc ω).comp hmT).isCadlag) fun t ↦ ne_top_of_le_ne_top hAT
        (lintegral_mono fun ω ↦ ?_)).1
    exact ENNReal.ofReal_le_ofReal (hA.mono ω (min_le_right _ _))
  -- the time `σ ∧ T`
  let s (ω : Ω) : ℝ≥0 := (min (T : WithTop ℝ≥0) (σ ω)).untopA
  have hsT (ω : Ω) : s ω ≤ T :=
    WithTop.coe_le_coe.1 ((coe_untopA_min _ _).trans_le (min_le_left _ _))
  have hs1 (ω : Ω) (hω : σ ω ≤ T) : s ω = (σ ω).untopA := by simp only [s, min_eq_right hω]
  have hs2 (ω : Ω) (hω : ¬ σ ω ≤ T) : s ω = T := by
    simp only [s, min_eq_left (not_le.1 hω).le, WithTop.untopA_coe]
  have hYs := martingale_stoppedProcess_of_zero hYm
    (fun ω ↦ (hc ω).comp (continuous_id.min continuous_const)) (fun ω ↦ by simp [h0]) hσ
  have hYs' : stoppedProcess (fun t ↦ M (min t T)) σ T = fun ω ↦ M (s ω) ω := by
    funext ω
    simp only [stoppedProcess]
    rw [min_eq_left (hsT ω)]
  have hMT : Integrable (M T) P := by simpa using hYm.integrable T
  have hMs : Integrable (fun ω ↦ M (s ω) ω) P := hYs' ▸ hYs.integrable T
  have hm0 : ∫ ω in {ω | σ ω ≤ T}, (M T ω - M (s ω) ω) ∂P = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun ω hω ↦ by simp [hs2 ω hω],
      integral_sub hMT hMs]
    have h1 := hYm.setIntegral_eq (zero_le (a := T)) MeasurableSet.univ
    have h2 := hYs.setIntegral_eq (zero_le (a := T)) MeasurableSet.univ
    simp only [setIntegral_univ, hYs'] at h1 h2
    simp only [stoppedProcess, untopA_min_zero, min_self, zero_le, min_eq_left, h0] at h1 h2
    rw [← h1, ← h2, sub_self]
  -- the increment of the bracket after `σ`
  have hAs : Measurable fun ω ↦ A (s ω) ω := by
    have h1 := (hA.toIsIncreasingProcess.stoppedProcess hσ).adapted T
    exact (h1.mono (𝓕.le T)).measurable
  have ha0 (ω : Ω) : 0 ≤ A T ω - A (s ω) ω := sub_nonneg.2 (hA.mono ω (hsT ω))
  have ha : ∫⁻ ω in {ω | σ ω ≤ T}, ENNReal.ofReal (A T ω - A (s ω) ω) ∂P
      ≤ K * P {ω | σ ω ≤ T} := by
    have h1 := h.lintegral_stoppingTime_le (fun t ↦ ((hAm T).sub (hAm t)).ennreal_ofReal)
      (fun ω t ↦ (ENNReal.continuous_ofReal.comp (continuous_const.sub
        (hA.continuous ω))).continuousWithinAt) hσ MeasurableSet.univ
    rw [univ_inter] at h1
    refine (setLIntegral_congr_fun hTm fun ω hω ↦ ?_).trans_le h1
    simp only [hs1 ω hω]
  have hai : IntegrableOn (fun ω ↦ A T ω - A (s ω) ω) {ω | σ ω ≤ T} P :=
    ⟨((hAm T).sub hAs).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (.of_forall ha0)).2 (ha.trans_lt (by finiteness))⟩
  have ha2 : ∫ ω in {ω | σ ω ≤ T}, (A T ω - A (s ω) ω) ∂P ≤ k * P.real {ω | σ ω ≤ T} := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall ha0)
      ((hAm T).sub hAs).aestronglyMeasurable, hk, measureReal_def, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (by finiteness) ha
  -- the exponential is above its tangent
  have h1 : ∫ ω in {ω | σ ω ≤ T}, b * (1 + k / 2 + (M T ω - M (s ω) ω)
        - (A T ω - A (s ω) ω) / 2) ∂P
      ≤ ∫ ω in {ω | σ ω ≤ T}, Real.exp (k / 2) * Real.exp (M T ω - A T ω / 2) ∂P := by
    refine setIntegral_mono_on (((integrable_const _).add (hMT.sub hMs).integrableOn).sub
      (hai.div_const 2) |>.const_mul b) (hi.integrableOn.const_mul _) hTm fun ω hω ↦ ?_
    have h2 : Real.exp (k / 2) * Real.exp (M T ω - A T ω / 2)
        = b * Real.exp (k / 2 + (M T ω - M (s ω) ω) - (A T ω - A (s ω) ω) / 2) := by
      rw [← hσb ω hω, ← hs1 ω hω, ← Real.exp_add, ← Real.exp_add]
      ring_nf
    rw [h2]
    refine mul_le_mul_of_nonneg_left ?_ hb
    linarith [Real.add_one_le_exp (k / 2 + (M T ω - M (s ω) ω) - (A T ω - A (s ω) ω) / 2)]
  rw [integral_const_mul, integral_const_mul, integral_sub, integral_add, hm0, integral_div,
    setIntegral_const, smul_eq_mul] at h1
  · refine le_trans ?_ h1
    have h3 := mul_le_mul_of_nonneg_left ha2 hb
    linarith
  · exact integrable_const _
  · exact (hMT.sub hMs).integrableOn
  · exact (integrable_const _).add (hMT.sub hMs).integrableOn
  · exact hai.div_const 2

/-- **Kazamaki's theorem on a filtration that need not be complete.** Let `M` be a continuous local
martingale from `0` with bracket `⟨M⟩` and suppose that `E[⟨M⟩_T - ⟨M⟩_t | 𝓕_t] ≤ K < ∞` for
`t ≤ T`. If `exp (M - ⟨M⟩ / 2)` is a local martingale, it is a martingale of class D on
`[0, T]`. -/
theorem IsLocalBracket.martingale_exp_of_isLocalMartingale
    (hA : IsLocalBracket 𝓕 P M A) (hM : IsLocalMartingale M 𝓕 P) (had : StronglyAdapted 𝓕 M)
    (hc : ∀ ω, Continuous (M · ω)) (h0 : ∀ ω, M 0 ω = 0)
    (hE : IsLocalMartingale (fun t ω ↦ Real.exp (M t ω - A t ω / 2)) 𝓕 P) (hK : K ≠ ∞)
    (h : CondMeanLE 𝓕 P T (fun t ω ↦ ENNReal.ofReal (A T ω - A t ω)) K) :
    Martingale (fun t ω ↦ Real.exp (M (min t T) ω - A (min t T) ω / 2)) 𝓕 P ∧
      ClassD (fun t ω ↦ Real.exp (M (min t T) ω - A (min t T) ω / 2)) 𝓕 P := by
  set N : ℝ≥0 → Ω → ℝ := fun t ω ↦ Real.exp (M t ω - A t ω / 2) with hN
  have hNad : StronglyAdapted 𝓕 N := stronglyAdapted_exp hA had
  have hNc (ω : Ω) : Continuous (N · ω) :=
    Real.continuous_exp.comp ((hc ω).sub ((hA.continuous ω).div_const 2))
  have hN0 (ω : Ω) : N 0 ω = 1 := by simp [hN, h0, hA.zero]
  have hNpos (t : ℝ≥0) (ω : Ω) : 0 < N t ω := Real.exp_pos _
  -- the exponential minus its start
  let D : ℝ≥0 → Ω → ℝ := fun t ω ↦ N t ω - 1
  have hDad : StronglyAdapted 𝓕 D := fun t ↦ (hNad t).sub stronglyMeasurable_const
  have hDc (ω : Ω) : Continuous (D · ω) := (hNc ω).sub continuous_const
  have hD0 (ω : Ω) : D 0 ω = 0 := by simp [D, hN0]
  have hDloc : IsLocalMartingale D 𝓕 P :=
    isLocalMartingale_sub hE
      (Locally.of_prop ⟨martingale_const 𝓕 P (1 : ℝ), fun _ ↦ continuous_const.isCadlag⟩)
  have hDs : Supermartingale D 𝓕 P := supermartingale_of_isLocalMartingale_of_le hDloc hDad
    (.of_forall hD0) (b := -1) (.of_forall fun ω t ↦ by simp [D, (hNpos t ω).le])
  have hNs : Supermartingale N 𝓕 P := by
    have h1 := hDs.add (martingale_const 𝓕 P (1 : ℝ)).supermartingale
    convert h1 using 1
    funext t ω
    simp [D]
  suffices hNm : Martingale (fun t ω ↦ N (min t T) ω) 𝓕 P from
    ⟨hNm, hNm.classD_of_frozen (T := T) (fun ω ↦ ((hNc ω).comp
      (continuous_id.min continuous_const)).isRightContinuous) (by simp)⟩
  refine hNs.martingale_min_of_integral_le ?_
  rw [bot_eq_zero', integral_congr_ae (.of_forall hN0), integral_const, probReal_univ, one_smul]
  -- the exit times of the exponential
  let σ (n : ℕ) : Ω → WithTop ℝ≥0 := exitTime D (n + 1)
  have hσ (n : ℕ) : IsStoppingTime 𝓕 (σ n) :=
    isStoppingTime_exitTime_of_measurable (fun t ↦ (hDad t).measurable) hDc (n + 1)
  let F (n : ℕ) : Set Ω := {ω | σ n ω ≤ T}
  have hFm (n : ℕ) : MeasurableSet (F n) := 𝓕.le T _ ((hσ n).measurableSet_le T)
  have hNT := hNs.integrable T
  have hσN (n : ℕ) (ω : Ω) (hω : σ n ω ≤ T) : N (σ n ω).untopA ω = n + 2 := by
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top hω)
    have hsT : s ≤ T := by rwa [← hs, WithTop.coe_le_coe] at hω
    obtain ⟨u, hu, h1⟩ := (exitTime_le_iff hDc (n + 1) s ω).1 hs.ge
    have h2 : s ≤ u := WithTop.coe_le_coe.1 (hs.trans_le
      ((exitTime_le_iff hDc (n + 1) u ω).2 ⟨u, ⟨zero_le, le_rfl⟩, h1⟩))
    obtain rfl : s = u := le_antisymm h2 hu.2
    have h3 := abs_stoppedProcess_exitTime_le hDc hD0 n T ω
    simp only [stoppedProcess] at h3
    rw [← show σ n ω = exitTime D (n + 1) ω from rfl, ← hs, ← WithTop.coe_min,
      min_eq_right hsT, WithTop.untopA_coe] at h3
    rw [← hs, WithTop.untopA_coe]
    have h4 := le_antisymm h3 h1
    have h5 : -1 < D s ω := by simp [D, hNpos s ω]
    push_cast at h4
    have h6 : 0 ≤ D s ω := by
      by_contra h7
      rw [abs_of_neg (not_le.1 h7)] at h4
      have h8 : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith
    rw [abs_of_nonneg h6] at h4
    simp only [D] at h4
    linarith
  have h1 (n : ℕ) : (n + 2) * P.real (F n) + ∫ ω in (F n)ᶜ, N T ω ∂P = 1 := by
    have h2 := martingale_stoppedProcess_exitTime hDloc hDad hDc hD0 n
    have h3 := h2.setIntegral_eq (zero_le (a := T)) MeasurableSet.univ
    simp only [setIntegral_univ] at h3
    rw [← integral_add_compl (hFm n) (h2.integrable T)] at h3
    have h4 : ∫ ω in F n, stoppedProcess D (exitTime D (n + 1)) T ω ∂P
        = (n + 1) * P.real (F n) := by
      rw [setIntegral_congr_fun (g := fun _ ↦ (n + 1 : ℝ)) (hFm n) fun ω hω ↦ ?_,
        setIntegral_const, smul_eq_mul, mul_comm]
      have h5 : σ n ω ≤ T := hω
      simp only [stoppedProcess]
      rw [← show σ n ω = exitTime D (n + 1) ω from rfl, min_eq_right h5]
      simp only [D, hσN n ω h5]
      ring
    have h5 : ∫ ω in (F n)ᶜ, stoppedProcess D (exitTime D (n + 1)) T ω ∂P
        = ∫ ω in (F n)ᶜ, N T ω ∂P - P.real (F n)ᶜ := by
      rw [setIntegral_congr_fun (g := fun ω ↦ N T ω - 1) (hFm n).compl fun ω hω ↦ ?_,
        integral_sub hNT.integrableOn (integrable_const _), setIntegral_const, smul_eq_mul,
        mul_one]
      have h5 : ¬ σ n ω ≤ T := hω
      simp only [stoppedProcess]
      rw [← show σ n ω = exitTime D (n + 1) ω from rfl, min_eq_left (not_le.1 h5).le,
        WithTop.untopA_coe]
    simp only [stoppedProcess, untopA_min_zero, hD0, integral_zero] at h3
    simp only [stoppedProcess] at h4 h5
    rw [h4, h5, probReal_compl_eq_one_sub (hFm n)] at h3
    linarith
  have h2 (n : ℕ) := setIntegral_exp_le hA hM had hc h0 hK h (hσ n) (b := n + 2)
    (by positivity) (hσN n) hNT
  have h3 : Tendsto (fun n ↦ P (F n)) atTop (𝓝 0) := by
    have h4 (n : ℕ) : P.real (F n) ≤ 1 / ((n : ℝ) + 1) := by
      rw [le_div_iff₀ (by positivity)]
      have h5 : 0 ≤ ∫ ω in (F n)ᶜ, N T ω ∂P := integral_nonneg fun ω ↦ (hNpos T ω).le
      nlinarith [h1 n, measureReal_nonneg (μ := P) (s := F n)]
    refine (ENNReal.tendsto_toReal_iff (fun n ↦ measure_ne_top _ _) ENNReal.zero_ne_top).1 ?_
    exact squeeze_zero (fun _ ↦ measureReal_nonneg) h4 tendsto_one_div_add_atTop_nhds_zero_nat
  have h4 : Tendsto (fun n ↦ ∫ ω, N T ω ∂P
      + (Real.exp (K.toReal / 2) - 1) * ∫ ω in F n, N T ω ∂P) atTop (𝓝 (∫ ω, N T ω ∂P)) := by
    simpa using ((hNT.tendsto_setIntegral_nhds_zero h3).const_mul
      (Real.exp (K.toReal / 2) - 1)).const_add (∫ ω, N T ω ∂P)
  refine ge_of_tendsto' h4 fun n ↦ ?_
  have h5 := integral_add_compl (hFm n) hNT
  have h6 := h2 n
  have h7 := h1 n
  linarith

/-- **Kazamaki's theorem.** Let `M` be a continuous local martingale from `0` with bracket `⟨M⟩`
and suppose that `E[⟨M⟩_T - ⟨M⟩_t | 𝓕_t] ≤ K < ∞` for `t ≤ T`. Then the stochastic exponential
`exp (M - ⟨M⟩ / 2)` is a martingale on `[0, T]`, of class D: its values at the finite stopping times
are uniformly integrable. -/
theorem IsLocalBracket.martingale_exp_of_condMeanLE [𝓕.IsComplete P]
    (hA : IsLocalBracket 𝓕 P M A) (hM : IsLocalMartingale M 𝓕 P) (had : StronglyAdapted 𝓕 M)
    (hc : ∀ ω, Continuous (M · ω)) (h0 : ∀ ω, M 0 ω = 0) (hK : K ≠ ∞)
    (h : CondMeanLE 𝓕 P T (fun t ω ↦ ENNReal.ofReal (A T ω - A t ω)) K) :
    Martingale (fun t ω ↦ Real.exp (M (min t T) ω - A (min t T) ω / 2)) 𝓕 P ∧
      ClassD (fun t ω ↦ Real.exp (M (min t T) ω - A (min t T) ω / 2)) 𝓕 P :=
  hA.martingale_exp_of_isLocalMartingale hM had hc h0 (hA.isLocalMartingale_exp hM had hc h0) hK h

end Kazamaki

end MathFinLib
