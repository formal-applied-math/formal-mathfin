/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.EveryLp
public import MathFinLib.Probability.Brownian.SDE.LipschitzSolution
public import MathFinLib.Probability.Brownian.SDE.LpEstimate

/-!
# The solution of a Lipschitz equation as a continuous function of its start

Let `X x` be the solution of `dX = b(t, X) dt + σ(t, X) dB` from the point `x`. For each pair of
points `sup_{t ≤ T} ‖X x t - X y t‖` is small in every `Lᵖ` when `x` and `y` are close. This does
not say that `x ↦ X x ω` is continuous for a fixed `ω`: the exceptional event may depend on the
points, and there are uncountably many. Kolmogorov's criterion chooses versions for which it is
true.

The criterion is proved here for random fields on a finite-dimensional space `V` whose values are
paths, elements of `C(ℝ≥0, F)`. If

`E sup_{t ≤ N} ‖X x t - X y t‖^p ≤ M ‖x - y‖^q` with `q > dim V`

for every `N`, where `p`, `q` and `M` may depend on `N`, there is a version for which `x ↦ Y x ω`
is continuous into `C(ℝ≥0, F)` for every `ω`. In particular `(x, t) ↦ Y x ω t` is continuous.

For a Lipschitz equation the estimate holds with `q = p`, for every `p ≥ 2`. On one event of
probability zero the version is replaced by the constant path `X x ω t = x`. So `X x ω 0 = x` holds
for every `ω`, and the filtration must contain the null sets at time zero for `X x` to solve the
equation still. Every solution starts at time zero; the composition property of a flow in two times
is not stated.

The same is done for derivatives. A field is differentiable in `Lᵖ` at `x`, uniformly on `[0, T]`,
if `E sup_{t ≤ T} ‖X (x + h) t - X x t - Y t h‖^p = o(‖h‖^p)` for a random path `Y` of linear maps.
This is a statement about each point, and it does not make a single path differentiable. But if it
holds at every point for `p = 1`, if the field and its derivative are continuous in the point, and
if the derivative has bounded first moments, then almost surely `X` is the integral of its
derivative along every segment, and so `x ↦ X x ω t` is continuously differentiable.

## Main definitions

* `HasLpFDerivAt`: differentiability in `Lᵖ` of a field of paths.

## Main results

* `exists_continuous_modification_of_lintegral_runningSup_rpow_le`: Kolmogorov's criterion for
  fields of paths.
* `forall_hasLpFDerivAt_iff`: differentiability in every `Lᵖ` in terms of `IsLpNull`.
* `HasLpFDerivAt.ae_forall_hasFDerivAt`: if the field and its derivative in `L¹` are continuous in
  the point, and the derivative has bounded first moments, then `x ↦ X x ω t` is differentiable
  everywhere for almost every `ω`.
* `SolvesSDE.congr_ae`: a random path that agrees almost surely with a solution is a solution.
* `SolvesSDE.lintegral_runningSup_sub_rpow_le`,
  `IsLipschitzCoeff.exists_forall_lintegral_runningSup_rpow_le`: the distance of two solutions from
  points, and the moments of a solution from a point.
* `IsLipschitzCoeff.exists_continuous_solutions`: the solutions of a Lipschitz equation from all
  points, continuous in the point on every path.

## References

* [D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*][RevuzYor], Theorem I.2.1 and
  Theorem IX.2.4
* [P. E. Protter, *Stochastic Integration and Differential Equations*][Protter2005], §V.7

## Tags

stochastic differential equation, stochastic flow, Kolmogorov continuity theorem,
differentiability in mean, dependence on the initial condition, MSC 60H10, MSC 60G17
-/

@[expose] public section

noncomputable section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

/-! ### Kolmogorov's criterion for fields of paths -/

section Criterion

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

variable {F Ω : Type*} [NormedAddCommGroup F] [CompleteSpace F] [SecondCountableTopology F]
  {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]

/-- **Kolmogorov's criterion for a field of paths.** Let `X x`, for `x` in a finite-dimensional
space, be random continuous paths in a complete separable normed space, on a space with a finite
measure, with `E sup_{t ≤ N} ‖X x t - X y t‖^p ≤ M ‖x - y‖^q` for every `N`, where `p > 0`, `q` and
`M` may depend on `N` and `q` is larger than the dimension. Then there are versions `Y x` such that
`x ↦ Y x ω` is continuous for every `ω`, for the uniform convergence on bounded intervals. -/
theorem exists_continuous_modification_of_lintegral_runningSup_rpow_le
    {X : V → Ω → C(ℝ≥0, F)} (hX : ∀ x, Measurable (X x))
    (h : ∀ N : ℕ, ∃ (p q : ℝ) (M : ℝ≥0), 0 < p ∧ (Module.finrank ℝ V : ℝ) < q ∧ ∀ x y,
      ∫⁻ ω, runningSup (fun t ↦ X x ω t - X y ω t) N ^ p ∂μ ≤ M * ‖x - y‖ₑ ^ q) :
    ∃ Y : V → Ω → C(ℝ≥0, F), (∀ x, Measurable (Y x)) ∧ (∀ x, ∀ᵐ ω ∂μ, Y x ω = X x ω) ∧
      ∀ ω, Continuous fun x ↦ Y x ω := by
  classical
  borelize F
  -- the criterion on each `[0, N]`
  have hN (N : ℕ) : ∃ Z : V → Ω → C(Icc (0 : ℝ≥0) N, F),
      (∀ x, ∀ᵐ ω ∂μ, Z x ω = (X x ω).restrict (Icc 0 (N : ℝ≥0))) ∧
        ∀ ω, Continuous fun x ↦ Z x ω := by
    obtain ⟨p, q, M, hp, hq, hM⟩ := h N
    obtain ⟨d, hd, hdq⟩ := exists_between hq
    have hd0 : 0 < d := (Nat.cast_nonneg _).trans_lt hd
    obtain ⟨c, hc⟩ := exists_isCoverWithBoundedCoveringNumber_ball hd
    have hK : IsKolmogorovProcess (fun x ω ↦ (X x ω).restrict (Icc 0 (N : ℝ≥0))) μ p q M := by
      refine .mk_of_secondCountableTopology
        (fun x ↦ (ContinuousMap.continuous_restrict _).measurable.comp (hX x)) (fun x y ↦ ?_) hp
        (hd0.trans hdq)
      rw [eDist_eq_eNorm_sub]
      refine (lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow ?_ hp.le).trans (hM x y)
      rw [ContinuousMap.edist_eq_iSup]
      refine iSup_le fun t ↦ ?_
      rw [eDist_eq_eNorm_sub]
      exact enorm_le_runningSup (fun t ↦ X x ω t - X y ω t) t.2.2
    obtain ⟨Z, -, hZX, hZ⟩ := exists_modification_holder' hc hK.IsAEKolmogorovProcess hc.c_ne_top
      hd0 hdq
    refine ⟨Z, hZX, fun ω ↦ continuous_iff_continuousAt.2 fun x ↦ ?_⟩
    obtain ⟨U, hU, hUβ⟩ := hZ ω x
    have hr : 0 < (q - d) / p := div_pos (sub_pos.2 hdq) hp
    obtain ⟨C, hC⟩ := hUβ ((q - d) / p / 2).toNNReal (by simpa using hr)
      (by rw [Real.coe_toNNReal _ (half_pos hr).le]; exact half_lt_self hr)
    exact (hC.continuousOn (by simpa using hr)).continuousAt hU
  choose Z hZX hZc using hN
  -- a dense sequence, and the event on which nothing goes wrong along it
  have hD := TopologicalSpace.denseRange_denseSeq V
  set D : Set V := range (TopologicalSpace.denseSeq V)
  have hD' (x : V) : (𝓝[D] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hD x)
  have hgood : ∀ᵐ ω ∂μ, ∀ (n N : ℕ), Z N (TopologicalSpace.denseSeq V n) ω
      = (X (TopologicalSpace.denseSeq V n) ω).restrict (Icc 0 (N : ℝ≥0)) :=
    ae_all_iff.2 fun n ↦ ae_all_iff.2 fun N ↦ hZX N _
  have hlim (ω : Ω) (hω : ∀ (n N : ℕ), Z N (TopologicalSpace.denseSeq V n) ω
      = (X (TopologicalSpace.denseSeq V n) ω).restrict (Icc 0 (N : ℝ≥0))) (N : ℕ) (x : V) :
      Tendsto (fun y ↦ (X y ω).restrict (Icc 0 (N : ℝ≥0))) (𝓝[D] x) (𝓝 (Z N x ω)) := by
    refine (((hZc N ω).tendsto x).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    obtain ⟨n, rfl⟩ := hy
    exact hω n N
  have hex (ω : Ω) (hω : ∀ (n N : ℕ), Z N (TopologicalSpace.denseSeq V n) ω
      = (X (TopologicalSpace.denseSeq V n) ω).restrict (Icc 0 (N : ℝ≥0))) (x : V) :
      ∃ f, Tendsto (fun y ↦ X y ω) (𝓝[D] x) (𝓝 f) := by
    have := hD' x
    refine (ContinuousMap.exists_tendsto_compactOpen_iff_forall _).2 fun S hS ↦ ?_
    obtain ⟨M, hM⟩ := hS.bddAbove
    obtain ⟨N, hN⟩ := exists_nat_ge M
    have hSN : S ⊆ Icc 0 (N : ℝ≥0) := fun s hs ↦ ⟨zero_le, (hM hs).trans hN⟩
    let j : C(S, Icc (0 : ℝ≥0) N) := ⟨inclusion hSN, continuous_inclusion hSN⟩
    exact ⟨(Z N x ω).comp j, ((ContinuousMap.continuous_precomp j).tendsto _).comp (hlim ω hω N x)⟩
  obtain ⟨S, hS, hSc, hSω⟩ : ∃ S : Set Ω, MeasurableSet S ∧ μ Sᶜ = 0 ∧ ∀ ω ∈ S, ∀ (n N : ℕ),
      Z N (TopologicalSpace.denseSeq V n) ω
        = (X (TopologicalSpace.denseSeq V n) ω).restrict (Icc 0 (N : ℝ≥0)) := by
    obtain ⟨S, h1, h2, h3⟩ := exists_measurable_superset_of_null (ae_iff.1 hgood)
    exact ⟨Sᶜ, h2.compl, by rwa [compl_compl], fun ω hω ↦ not_not.1 fun hn ↦ hω (h1 hn)⟩
  refine ⟨fun x ω ↦ if ω ∈ S then extendFrom D (fun y ↦ X y ω) x else 0, fun x ↦ ?_, fun x ↦ ?_,
    fun ω ↦ ?_⟩
  · obtain ⟨u, hu⟩ := exists_seq_tendsto (𝓝[D] x)
    refine ContinuousMap.measurable_iff_eval.2 fun t ↦ measurable_of_tendsto_metrizable
      (f := fun n ω ↦ if ω ∈ S then X (u n) ω t else 0)
      (fun n ↦ .ite hS ((ContinuousMap.measurable_eval t).comp (hX _)) measurable_const)
      (tendsto_pi_nhds.2 fun ω ↦ ?_)
    by_cases hω : ω ∈ S
    · simp only [ite_eq_left hω]
      exact ((continuous_eval_const t).tendsto _).comp
        ((tendsto_extendFrom (hex ω (hSω ω hω) x)).comp hu)
    · simp only [ite_eq_right hω]
      exact tendsto_const_nhds
  · filter_upwards [mem_ae_iff.2 hSc, ae_all_iff.2 fun N ↦ hZX N x] with ω hω hx
    rw [ite_eq_left hω]
    refine ContinuousMap.ext fun t ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_ge t
    have h2 := tendsto_nhds_unique (((ContinuousMap.continuous_restrict (Icc 0 (N : ℝ≥0))).tendsto
      _).comp (tendsto_extendFrom (hex ω (hSω ω hω) x))) (hlim ω (hSω ω hω) N x)
    rw [hx N] at h2
    exact DFunLike.congr_fun h2 ⟨t, zero_le, hN⟩
  · by_cases hω : ω ∈ S
    · simp only [ite_eq_left hω]
      exact continuous_extendFrom hD (hex ω (hSω ω hω))
    · simp only [ite_eq_right hω]
      exact continuous_const

end Criterion

/-! ### Differentiable versions -/

/-- **Differentiability in `Lᵖ` of a field of random paths** at the point `x`, uniformly on
`[0, T]`, with the derivative `Y`, a random path of linear maps:
`E sup_{t ≤ T} ‖X (x + h) t - X x t - Y t h‖^p` is `o(‖h‖^p)` as `h → 0`. The definition is meant
for `p > 0`; for `p = 0` it never holds, except for the measure zero. That `Y` is almost surely
unique is not stated. -/
def HasLpFDerivAt {V F Ω : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {mΩ : MeasurableSpace Ω} (μ : Measure Ω) (p : ℝ) (T : ℝ≥0)
    (X : V → Ω → C(ℝ≥0, F)) (Y : Ω → C(ℝ≥0, V →L[ℝ] F)) (x : V) : Prop :=
  ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ h in 𝓝 0,
    ∫⁻ ω, runningSup (fun t ↦ X (x + h) ω t - X x ω t - Y ω t h) T ^ p ∂μ ≤ ε * ‖h‖ₑ ^ p

/-- A field of random paths is differentiable at a point in every `Lᵖ`, with the derivative `Y`,
exactly if the ratio of the error to the increment is null in every `Lᵖ`. -/
theorem forall_hasLpFDerivAt_iff {V F Ω : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {T : ℝ≥0}
    {X : V → Ω → C(ℝ≥0, F)} {Y : Ω → C(ℝ≥0, V →L[ℝ] F)} {x : V}
    (hm : ∀ h, AEMeasurable (fun ω ↦ runningSup (fun t ↦ X (x + h) ω t - X x ω t - Y ω t h) T) μ) :
    (∀ p : ℝ, 0 < p → HasLpFDerivAt μ p T X Y x) ↔ IsLpNull μ (𝓝 0) fun h ω ↦
      runningSup (fun t ↦ X (x + h) ω t - X x ω t - Y ω t h) T / ‖h‖ₑ := by
  have h0 (ω : Ω) : runningSup (fun t ↦ X (x + 0) ω t - X x ω t - Y ω t 0) T = 0 := by
    simp [runningSup]
  have key (p : ℝ) (hp : 0 < p) (h : V) (hh : h ≠ 0) :
      ∫⁻ ω, (runningSup (fun t ↦ X (x + h) ω t - X x ω t - Y ω t h) T / ‖h‖ₑ) ^ p ∂μ
        = (∫⁻ ω, runningSup (fun t ↦ X (x + h) ω t - X x ω t - Y ω t h) T ^ p ∂μ) / ‖h‖ₑ ^ p := by
    simp only [ENNReal.div_rpow_of_nonneg _ _ hp.le]
    simp only [div_eq_mul_inv]
    exact lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2
      (ENNReal.rpow_pos (eNorm_pos.2 hh) eNorm_ne_top).ne')
  constructor
  · refine fun H ↦ ⟨fun h ↦ (hm h).div_const _,
      fun p hp ↦ ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hδε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
    filter_upwards [H p hp δ (by simpa using hδ)] with h h1
    rcases eq_or_ne h 0 with rfl | hh
    · simp only [h0, eNorm_zero, ENNReal.zero_div, ENNReal.zero_rpow_of_pos hp, lintegral_zero]
      exact zero_le
    · rw [key p hp h hh]
      exact (ENNReal.div_le_of_le_mul h1).trans hδε.le
  · intro H p hp ε hε
    filter_upwards [(H.tendsto p hp).eventually_le_const (show (0 : ℝ≥0∞) < ε by simpa using hε)]
      with h h1
    rcases eq_or_ne h 0 with rfl | hh
    · simp only [h0, ENNReal.zero_rpow_of_pos hp, lintegral_zero]
      exact zero_le
    · rw [key p hp h hh] at h1
      exact (ENNReal.div_le_iff (ENNReal.rpow_pos (eNorm_pos.2 hh) eNorm_ne_top).ne'
        (by finiteness)).1 h1

/-- **A field that is differentiable in `L¹` at every point is the integral of its derivative along
each segment**, almost surely, at a time `t ≤ T`: for a finite measure and integrable values in a
Banach space, if the derivative is continuous in the point and its first moment in the direction of
the segment is bounded in the point. -/
theorem HasLpFDerivAt.ae_sub_eq_integral {V F Ω : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {T t : ℝ≥0} (ht : t ≤ T) {X : V → Ω → C(ℝ≥0, F)}
    {Y : V → Ω → C(ℝ≥0, V →L[ℝ] F)} (h : ∀ x, HasLpFDerivAt μ 1 T X (Y x) x)
    (hX : ∀ x, Integrable (fun ω ↦ X x ω t) μ) (v : V)
    (hY : ∀ x, StronglyMeasurable fun ω ↦ Y x ω t v) (hYc : ∀ ω, Continuous fun x ↦ Y x ω)
    {C : ℝ≥0} (hYC : ∀ x, ∫⁻ ω, ‖Y x ω t v‖ₑ ∂μ ≤ C) (x : V) :
    ∀ᵐ ω ∂μ, X (x + v) ω t - X x ω t = ∫ r in (0 : ℝ)..1, Y (x + r • v) ω t v := by
  have h1 := ae_sub_eq_intervalIntegral_of_lintegral_le (μ := μ)
    (ξ := fun r ω ↦ X (x + r • v) ω t) (η := fun r ω ↦ Y (x + r • v) ω t v)
    (fun r ↦ hX _) (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (fun ω ↦ ?_)
      fun r ↦ hY _) (fun r ↦ hYC _) (fun r ε hε ↦ ?_) 0 1
  · simpa using h1
  · have h2 : Continuous fun r : ℝ ↦ Y (x + r • v) ω t :=
      (continuous_eval_const t).comp ((hYc ω).comp (by fun_prop))
    exact h2.clm_apply continuous_const
  · have h2 : Tendsto (fun δ : ℝ ↦ δ • v) (𝓝 0) (𝓝 0) := by
      have : Continuous fun δ : ℝ ↦ δ • v := by fun_prop
      simpa using this.tendsto 0
    have hv : (0 : ℝ≥0) < ‖v‖₊ + 1 := by positivity
    filter_upwards [h2.eventually (h (x + r • v) (ε / (‖v‖₊ + 1)) (by positivity))] with δ hδ
    have h3 : ∫⁻ ω, ‖X (x + (r + δ) • v) ω t - X (x + r • v) ω t - δ • Y (x + r • v) ω t v‖ₑ ∂μ
        ≤ (ε / (‖v‖₊ + 1) : ℝ≥0) * ‖δ • v‖ₑ := by
      rw [← ENNReal.rpow_one ‖δ • v‖ₑ]
      refine (lintegral_mono fun ω ↦ ?_).trans hδ
      rw [ENNReal.rpow_one, ← map_smul, add_smul, ← add_assoc]
      exact enorm_le_runningSup (fun t ↦ X (x + r • v + δ • v) ω t - X (x + r • v) ω t
        - Y (x + r • v) ω t (δ • v)) ht
    refine h3.trans ?_
    rw [eNorm_smul, mul_comm ‖δ‖ₑ, ← mul_assoc]
    refine mul_le_mul_left ?_ _
    rw [← ofReal_norm v, ← coe_nnNorm, ENNReal.ofReal_coe_nnreal, ← ENNReal.coe_mul]
    refine ENNReal.coe_le_coe.2 ?_
    rw [div_mul_eq_mul_div]
    exact div_le_of_le_mul₀ hv.le (by positivity) (by gcongr; exact le_self_add)

/-- **`L¹` differentiability and continuity of the derivative give differentiability of the
paths.** Let a field `X` of random paths in a Banach space, over a separable normed space of points
and for a finite measure, have integrable values, be continuous in the point and be differentiable
in `L¹` at every point, uniformly on each `[0, T]`. Let the derivative `Y` be measurable, continuous
in the point and with first moments, in each direction, that are bounded in the point. Then, almost
surely, `X · ω t` is differentiable at every point and for all times, with the derivative
`Y x ω t`. -/
theorem HasLpFDerivAt.ae_forall_hasFDerivAt {V F Ω : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [SecondCountableTopology V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : V → Ω → C(ℝ≥0, F)} {Y : V → Ω → C(ℝ≥0, V →L[ℝ] F)}
    (h : ∀ T x, HasLpFDerivAt μ 1 T X (Y x) x) (hX : ∀ x t, Integrable (fun ω ↦ X x ω t) μ)
    (hXc : ∀ ω, Continuous fun x ↦ X x ω) (hY : ∀ x t v, StronglyMeasurable fun ω ↦ Y x ω t v)
    (hYc : ∀ ω, Continuous fun x ↦ Y x ω)
    (hYC : ∀ t v, ∃ C : ℝ≥0, ∀ x, ∫⁻ ω, ‖Y x ω t v‖ₑ ∂μ ≤ C) :
    ∀ᵐ ω ∂μ, ∀ x t, HasFDerivAt (fun y ↦ X y ω t) (Y x ω t) x := by
  have hD := TopologicalSpace.denseRange_denseSeq (V × V × ℝ≥0)
  have h1 : ∀ᵐ ω ∂μ, ∀ n, let q := TopologicalSpace.denseSeq (V × V × ℝ≥0) n
      X (q.1 + q.2.1) ω q.2.2 - X q.1 ω q.2.2
        = ∫ r in (0 : ℝ)..1, Y (q.1 + r • q.2.1) ω q.2.2 q.2.1 :=
    ae_all_iff.2 fun n ↦ by
      obtain ⟨C, hC⟩ := hYC (TopologicalSpace.denseSeq (V × V × ℝ≥0) n).2.2
        (TopologicalSpace.denseSeq (V × V × ℝ≥0) n).2.1
      exact HasLpFDerivAt.ae_sub_eq_integral le_rfl (h _) (fun x ↦ hX x _) _ (fun x ↦ hY x _ _)
        hYc hC _
  filter_upwards [h1] with ω hω x t
  have hXj : Continuous fun q : V × ℝ≥0 ↦ X q.1 ω q.2 :=
    continuous_eval.comp ((hXc ω).prodMap continuous_id)
  have hYj : Continuous fun q : V × ℝ≥0 ↦ Y q.1 ω q.2 :=
    continuous_eval.comp ((hYc ω).prodMap continuous_id)
  have h2 (q : V × V × ℝ≥0) : X (q.1 + q.2.1) ω q.2.2 - X q.1 ω q.2.2
      = ∫ r in (0 : ℝ)..1, Y (q.1 + r • q.2.1) ω q.2.2 q.2.1 := by
    refine hD.induction_on q (isClosed_eq ?_ ?_) hω
    · exact (hXj.comp (by fun_prop : Continuous fun q : V × V × ℝ≥0 ↦ (q.1 + q.2.1, q.2.2))).sub
        (hXj.comp (by fun_prop : Continuous fun q : V × V × ℝ≥0 ↦ (q.1, q.2.2)))
    · refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
      exact (hYj.comp (by fun_prop : Continuous fun q : (V × V × ℝ≥0) × ℝ ↦
        (q.1.1 + q.2 • q.1.2.1, q.1.2.2))).clm_apply (by fun_prop)
  exact hasFDerivAt_of_forall_sub_eq_integral
    (hYj.comp (by fun_prop : Continuous fun y : V ↦ (y, t))) fun v ↦ h2 (x, v, t)

/-! ### Lipschitz equations -/

namespace FilteredIto

open MathFinLib.ItoLocalMartingale (nullsAlg nullsAlg_le exists_nullsAlg_of_ae)
open MathFinLib.FilteredIto.CommonNoise

variable {ι J Ω : Type*} [Fintype J] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianFamily B ℱ μ} {b : ℝ≥0 → (ι → ℝ) → ι → ℝ} {σ : ℝ≥0 → (ι → ℝ) → ι → J → ℝ}

omit [IsProbabilityMeasure μ] in
/-- A measurable process that agrees almost surely at each time with an adapted one is adapted, if
the filtration contains the null sets at time zero. -/
theorem stronglyAdapted_of_ae_eq {E : Type*} [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] (h0 : nullsAlg mΩ μ ≤ ℱ 0) {X Y : ℝ≥0 → Ω → E} (hX : StronglyAdapted ℱ X)
    (hY : ∀ t, Measurable (Y t)) (h : ∀ t, Y t =ᵐ[μ] X t) : StronglyAdapted ℱ Y := fun t ↦ by
  refine Measurable.stronglyMeasurable fun A hA ↦ ?_
  have h1 := measurableSet_sup_nullsAlg_of_ae_eq (ℱ.le t) (hY t hA) ((hX t).measurable hA)
    ((h t).mono fun ω hω ↦ iff_of_eq (congrArg (· ∈ A) hω))
  exact sup_le le_rfl (h0.trans (ℱ.mono zero_le)) _ h1

/-- A random path that agrees almost surely with a solution is a solution, if the filtration
contains the null sets at time zero and the coefficients are integrable along continuous paths. -/
theorem SolvesSDE.congr_ae [Finite ι] (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hc : IsPathIntegrableCoeff b σ) {X Y : Ω → C(ℝ≥0, ι → ℝ)}
    (hX : SolvesSDE hB b σ X) (hY : Measurable Y) (h : ∀ᵐ ω ∂μ, Y ω = X ω) :
    SolvesSDE hB b σ Y := fun T ↦ by
  have h1 : StronglyAdapted ℱ fun t ω ↦ Y ω t := stronglyAdapted_of_ae_eq h0 (hX T).adapted
    (fun t ↦ (ContinuousMap.measurable_eval t).comp hY) fun t ↦ h.mono fun ω hω ↦ by simp only [hω]
  exact ((hX T).congr hBc (hc T) h1 (fun ω ↦ (Y ω).continuous)
    (h.mono fun ω hω t _ ↦ by rw [hω])).congr_start (h.mono fun ω hω ↦ by simp only [hω])

/-- **Two solutions from points** `x` and `x'` of a Lipschitz equation are at a distance of at most
`C ‖x - x'‖` in every `Lᵖ`, `p ≥ 2`, uniformly on `[0, T]`. -/
theorem SolvesSDE.lintegral_runningSup_sub_rpow_le [Fintype ι] {T K : ℝ≥0} {p : ℝ}
    {X X' : Ω → C(ℝ≥0, ι → ℝ)} (hX : SolvesSDE hB b σ X) (hX' : SolvesSDE hB b σ X')
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hK : LipschitzCoeff b σ T K) (hp : 2 ≤ p)
    {x x' : ι → ℝ} (h0 : ∀ᵐ ω ∂μ, X ω 0 = x) (h0' : ∀ᵐ ω ∂μ, X' ω 0 = x') :
    ∫⁻ ω, runningSup (fun t ↦ X ω t - X' ω t) T ^ p ∂μ ≤ lpConst ι J T K p * ‖x - x'‖ₑ ^ p := by
  have h1 := (hX T).lintegral_runningSup_sub_rpow_le (G := fun _ _ ↦ 0) hBc hp
    hK.measurable_drift hK.measurable_drift hK.lipschitz_drift hK.lipschitz_diffusion (hX' T)
    (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ by simp)
    (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ by simp)
  have h2 : ∫⁻ ω, ‖X ω 0 - X' ω 0‖ₑ ^ p ∂μ = ‖x - x'‖ₑ ^ p := by
    rw [lintegral_congr_ae (g := fun _ ↦ ‖x - x'‖ₑ ^ p) (by
      filter_upwards [h0, h0'] with ω h h' using by rw [h, h']), lintegral_const, measure_univ,
      mul_one]
  simpa only [h2, lintegral_const, measure_univ, mul_one, zero_mul, add_zero,
    ENNReal.zero_rpow_of_pos (zero_lt_two.trans_le hp)] using h1

/-- **The moments of the solutions from points**, of every order `p > 0`: one bound for all points
of a ball. -/
theorem IsLipschitzCoeff.exists_forall_lintegral_runningSup_rpow_le [Fintype ι]
    (hc : IsLipschitzCoeff b σ) (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {p : ℝ} (hp : 0 < p) (T R : ℝ≥0) :
    ∃ M : ℝ≥0, ∀ x : ι → ℝ, ‖x‖ₑ ≤ R → ∀ X : Ω → C(ℝ≥0, ι → ℝ), SolvesSDE hB b σ X →
      (∀ᵐ ω ∂μ, X ω 0 = x) → ∫⁻ ω, runningSup (fun t ↦ X ω t) T ^ p ∂μ ≤ M := by
  obtain ⟨K, hK⟩ := hc T
  set q : ℝ := max 2 p
  refine ⟨1 + lpConst ι J T K q * (R ^ q + K ^ q * T), fun x hx X hX h0 ↦ ?_⟩
  have hq : 0 < q := hp.trans_le (le_max_right _ _)
  have h1 := (hX T).lintegral_runningSup_rpow_le hBc (le_max_left 2 p) hK
  have h2 : ∫⁻ ω, ‖X ω 0‖ₑ ^ q ∂μ = ‖x‖ₑ ^ q := by
    rw [lintegral_congr_ae (g := fun _ ↦ ‖x‖ₑ ^ q) (h0.mono fun ω h ↦ by simp only [h]),
      lintegral_const, measure_univ, mul_one]
  rw [h2] at h1
  refine (lintegral_rpow_le_one_add μ _ hp.le (le_max_right 2 p)).trans ?_
  rw [ENNReal.coe_add, ENNReal.coe_one]
  refine add_le_add_right (h1.trans ?_) _
  push_cast [ENNReal.coe_rpow_of_nonneg _ hq.le]
  gcongr

/-- **The solutions of a Lipschitz equation, continuous in the start.** Let the coefficients be
jointly measurable and, on each `[0, T]`, Lipschitz in the state and bounded at the origin, and let
the filtration contain the null sets at time zero. Then, for a finite Brownian family with
continuous paths, there are solutions `X x` with `X x ω 0 = x`, one for each point `x`, such that
`x ↦ X x ω` is continuous for every `ω`, for the uniform convergence of paths on bounded
intervals. -/
theorem IsLipschitzCoeff.exists_continuous_solutions [Fintype ι] (hc : IsLipschitzCoeff b σ)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) :
    ∃ X : (ι → ℝ) → Ω → C(ℝ≥0, ι → ℝ), (∀ x, SolvesSDE hB b σ (X x)) ∧ (∀ x ω, X x ω 0 = x) ∧
      ∀ ω, Continuous fun x ↦ X x ω := by
  classical
  choose Z hZ hZ0 using hc.exists_solvesSDE_forall_start h0 hB hBc
  have hZ0' (x : ι → ℝ) : ∀ᵐ ω ∂μ, Z x ω 0 = x := ae_of_all _ fun ω ↦ by rw [hZ0]
  set p : ℝ := max 2 (Fintype.card ι + 1)
  have hp : 2 ≤ p := le_max_left _ _
  obtain ⟨Y, hYm, hYZ, hYc⟩ := exists_continuous_modification_of_lintegral_runningSup_rpow_le
    (μ := μ) (fun x ↦ (hZ x).measurable) fun N ↦ by
      obtain ⟨K, hK⟩ := hc N
      refine ⟨p, p, lpConst ι J N K p, by linarith, ?_, fun x y ↦
        (hZ x).lintegral_runningSup_sub_rpow_le (hZ y) hBc hK hp (hZ0' x) (hZ0' y)⟩
      rw [Module.finrank_fintype_fun_eq_card]
      exact (lt_add_one _).trans_le (le_max_right _ _)
  obtain ⟨S, hS, hSc, hSY⟩ := exists_nullsAlg_of_ae (μ := μ)
    (p := fun ω ↦ ∀ n, Y (TopologicalSpace.denseSeq (ι → ℝ) n) ω 0
      = TopologicalSpace.denseSeq (ι → ℝ) n)
    (ae_all_iff.2 fun n ↦ (hYZ _).mono fun ω hω ↦ by rw [hω, hZ0])
  have hSm : MeasurableSet S := nullsAlg_le _ hS
  refine ⟨fun x ω ↦ if ω ∈ S then Y x ω else .const _ x, fun x ↦ (hZ x).congr_ae hBc h0
    hc.isPathIntegrableCoeff (.ite hSm (hYm x) measurable_const) ?_, fun x ω ↦ ?_, fun ω ↦ ?_⟩
  · filter_upwards [mem_ae_iff.2 hSc, hYZ x] with ω hω hx
    rw [ite_eq_left hω, hx]
  · by_cases hω : ω ∈ S
    · simp only [ite_eq_left hω]
      exact (TopologicalSpace.denseRange_denseSeq (ι → ℝ)).induction_on x
        (isClosed_eq ((continuous_eval_const 0).comp (hYc ω)) continuous_id)
        (hSY ω hω)
    · simp only [ite_eq_right hω, ContinuousMap.const_apply]
  · by_cases hω : ω ∈ S
    · simp only [ite_eq_left hω, hYc ω]
    · simp only [ite_eq_right hω]
      exact ContinuousMap.continuous_const'

end FilteredIto

end MathFinLib
