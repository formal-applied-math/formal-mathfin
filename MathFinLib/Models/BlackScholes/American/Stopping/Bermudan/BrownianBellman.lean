/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin, axknxla
-/
module

public import MathFinLib.Models.BlackScholes.American.Stopping.Brownian.Transition
public import MathFinLib.Models.BlackScholes.American.Stopping.Bermudan.GridBellman
public import MathFinLib.Probability.Discrete.WalkStopping

/-! # Markov representation of the physical-grid Snell envelope (the Bellman recursion)

The recursion is deterministic Gaussian integration in the current log spot, along any monotone
schedule. Its identification with conditional expectation is stated once, for any filtration and
measure in which the log state is `IsGaussianMarkov`; the raw and usual Brownian filtrations and the
delayed grid are instances. No classical pricing solution is assumed.

## Main definitions

* `brownianGridMarkovAux`: the backward recursion in the log-spot variable `x` along a schedule `s`:
  stage `0` at index `i` is `Z i`, and each further stage takes the maximum of `Z i x` with the
  Gaussian integral of the previous stage: the case of `walkStoppingValue` with Gaussian increments.
* `discountedLogPayoff`: the put payoff at log spot `x`, discounted to time zero:
  `exp (-r*t) * max (K - exp x) 0`.
* `brownianGridPrice`: the deterministic Gaussian recursion for the capped-grid put value.

## Main results

* `brownianGridMarkovAux_bound`, `brownianGridMarkovAux_continuous`: if the rewards `Z i` are
  bounded by `C` (resp. continuous), so is every stage of the recursion.
* `brownianGridMarkovAux_eq_walkStoppingValue`: for measurable rewards the recursion is the value of
  stopping a walk whose increments over the schedule are Gaussian.
* `brownianGridMarkovAux_add_left`: delaying the schedule by a constant does not change the
  recursion.
* `snellEnvelopeAux_eq_brownianGridMarkovAux`: for a monotone schedule, a log state that is
  `IsGaussianMarkov` and bounded continuous rewards, the Snell recursion on the sampled
  filtration equals the Gaussian recursion at the log state, almost surely.
* `discountedLogPayoff_continuous`, `discountedLogPayoff_bound`: the discounted put payoff is
  continuous in the log spot and, for `0 ≤ K` and `0 ≤ r`, bounded in norm by `K`.
* `putRewardAt_eq_discountedLogPayoff`, `gridReward_eq_discountedLogPayoff`: the put reward at a
  time, and at the capped grid times, is `discountedLogPayoff` at the log state.
* `brownianGridPrice_eq_gridAmericanPutValue`: for `0 ≤ K`, `0 ≤ r`, `0 < δ` and any filtration
  and probability measure in which the log state is `IsGaussianMarkov`, `brownianGridPrice` is
  `gridAmericanPutValue`.
* `brownianGridPrice_eq_gridValue`, `brownianGridPrice_tendsto`: the raw-filtration instance, and
  convergence of `brownianGridPrice K r q σ T (gridStep n) x` to `brownianAmericanPut` for
  `0 ≤ K`, `0 ≤ r`.

## Tags

Bellman recursion, Snell envelope, Gaussian Markov, Gaussian integration, American put grid,
MSC 60G40, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Stopping

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

/-- Backward recursion in the log-spot variable `x` along a schedule `s`: stage `0` at index `i` is
`Z i`, and stage `n+1` is the max of `Z i x` with the `brownianHeatFlow` of stage `n` at index
`i+1`, run over the step from `s i` to `s (i+1)`. It is `walkStoppingValue` with the increments
`N(β (s (i+1) - s i), σ² (s (i+1) - s i))` (`brownianGridMarkovAux_eq_walkStoppingValue`). -/
noncomputable def brownianGridMarkovAux (Z : ℕ → ℝ → ℝ) (s : ℕ → ℝ≥0) (β σ : ℝ) :
    ℕ → ℕ → ℝ → ℝ
  | 0, i => Z i
  | n+1, i => fun x => max (Z i x)
      (brownianHeatFlow (brownianGridMarkovAux Z s β σ n (i+1))
        (σ^2*((s (i+1) : ℝ)-(s i : ℝ))).toNNReal
        (x+β*((s (i+1) : ℝ)-(s i : ℝ))))

/-- **The Gaussian recursion is the recursion of a walk.** For measurable rewards,
`brownianGridMarkovAux` along the schedule `s` is the value `walkStoppingValue` of stopping a walk
whose increment over the step from `s i` to `s (i+1)` has the law
`N(β (s (i+1) - s i), σ² (s (i+1) - s i))`. -/
theorem brownianGridMarkovAux_eq_walkStoppingValue {Z : ℕ → ℝ → ℝ} (hZ : ∀ i, Measurable (Z i))
    (s : ℕ → ℝ≥0) (β σ : ℝ) (n i : ℕ) (x : ℝ) :
    brownianGridMarkovAux Z s β σ n i x = walkStoppingValue (fun i ↦ gaussianReal
      (β * ((s (i + 1) : ℝ) - s i)) (σ ^ 2 * ((s (i + 1) : ℝ) - s i)).toNNReal) Z n i x := by
  induction n generalizing i x with
  | zero => rfl
  | succ n ih =>
    have hf : brownianGridMarkovAux Z s β σ n (i + 1) = walkStoppingValue (fun i ↦ gaussianReal
      (β * ((s (i + 1) : ℝ) - s i)) (σ ^ 2 * ((s (i + 1) : ℝ) - s i)).toNNReal) Z n (i + 1) :=
      funext fun x ↦ ih (i + 1) x
    have hm := measurable_walkStoppingValue (κ := fun i ↦ gaussianReal
      (β * ((s (i + 1) : ℝ) - s i)) (σ ^ 2 * ((s (i + 1) : ℝ) - s i)).toNNReal) hZ n (i + 1)
    simp only [brownianGridMarkovAux, walkStoppingValue, hf, brownianHeatFlow]
    congr 1
    set v := (σ ^ 2 * ((s (i + 1) : ℝ) - s i)).toNNReal
    set b := β * ((s (i + 1) : ℝ) - s i)
    have hl : Measure.map (fun ω ↦ b + brownian v ω) gaussianLimit = gaussianReal b v := by
      have h := gaussianReal_const_add (isBrownianReal_brownian.toIsPreBrownianReal.hasLaw_eval v) b
      simpa using h.map_eq
    have hmap := integral_map (μ := gaussianLimit) (φ := fun ω ↦ b + brownian v ω) (by fun_prop)
      (hm.comp (measurable_const_add x)).aestronglyMeasurable
    rw [← hl]
    simpa only [Function.comp_def, add_assoc] using hmap.symm

theorem brownianGridMarkovAux_bound {Z : ℕ → ℝ → ℝ} {C : ℝ}
    (hb : ∀ i x, ‖Z i x‖ ≤ C) (s : ℕ → ℝ≥0) (β σ : ℝ) (n i : ℕ) (x : ℝ) :
    ‖brownianGridMarkovAux Z s β σ n i x‖ ≤ C := by
  induction n generalizing i x with
  | zero => exact hb i x
  | succ n ih =>
    have hheat := brownianHeatFlow_bound (ih (i+1))
      (σ^2*((s (i+1) : ℝ)-(s i : ℝ))).toNNReal (x+β*((s (i+1) : ℝ)-(s i : ℝ)))
    rw [Real.norm_eq_abs,abs_le] at hheat ⊢
    have hz := hb i x
    rw [Real.norm_eq_abs,abs_le] at hz
    exact ⟨hz.1.trans (le_max_left _ _),max_le hz.2 hheat.2⟩

theorem brownianGridMarkovAux_continuous {Z : ℕ → ℝ → ℝ} {C : ℝ}
    (hc : ∀ i, Continuous (Z i)) (hb : ∀ i x, ‖Z i x‖ ≤ C)
    (s : ℕ → ℝ≥0) (β σ : ℝ) (n i : ℕ) :
    Continuous (brownianGridMarkovAux Z s β σ n i) := by
  rw [funext (brownianGridMarkovAux_eq_walkStoppingValue (fun i => (hc i).measurable) s β σ n i)]
  exact continuous_walkStoppingValue hc hb n i

/-- The recursion only sees the increments of its schedule, so a delay does not change it. -/
theorem brownianGridMarkovAux_add_left (Z : ℕ → ℝ → ℝ) (u : ℝ≥0) {s' s : ℕ → ℝ≥0}
    (hs : ∀ j, s' j = u + s j) (β σ : ℝ) (n i : ℕ) :
    brownianGridMarkovAux Z s' β σ n i = brownianGridMarkovAux Z s β σ n i := by
  obtain rfl : s' = fun j => u+s j := funext hs
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [brownianGridMarkovAux,ih,NNReal.coe_add,add_sub_add_left_eq_sub]

/-- **The Snell recursion on a sampled filtration is Gaussian integration in the log state.**
For any monotone schedule `s` and any log state `L` that is `IsGaussianMarkov` in `𝓕` under `P`,
the American Snell recursion `snellEnvelopeAux P 𝓕 Set.univ` of the rewards `Z j (L (s j))` on
the sampled filtration `𝓕 (s j)` is `brownianGridMarkovAux Z s β σ n i` evaluated at
`L (s i)`. -/
theorem snellEnvelopeAux_eq_brownianGridMarkovAux {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {s : ℕ → ℝ≥0} (hs : Monotone s) {β σ : ℝ}
    {L : ℝ≥0 → Ω → ℝ} (hL : IsGaussianMarkov P 𝓕 β σ L) {Z : ℕ → ℝ → ℝ} {C : ℝ}
    (hc : ∀ i, Continuous (Z i)) (hb : ∀ i x, ‖Z i x‖ ≤ C) (n i : ℕ) :
    snellEnvelopeAux P (ContinuousMarket.sampledFiltration 𝓕 hs) Set.univ
      (fun j ω => Z j (L (s j) ω)) n i
      =ᵐ[P] fun ω => brownianGridMarkovAux Z s β σ n i (L (s i) ω) := by
  induction n generalizing i with
  | zero => exact Eventually.of_forall (fun _ => rfl)
  | succ n ih =>
    rw [snellEnvelopeAux_succ_of_mem (Set.mem_univ i)]
    have hcond := condExp_congr_ae (m := ContinuousMarket.sampledFiltration 𝓕 hs i) (ih (i+1))
    have ht := hL (brownianGridMarkovAux_continuous hc hb s β σ n (i+1))
      (brownianGridMarkovAux_bound hb s β σ n (i+1)) (hs (Nat.le_succ i))
    filter_upwards [hcond,ht] with ω hω htω
    change max _ _ = max _ _
    rw [hω]
    exact congrArg (max _) htω

/-- The put payoff at log spot `x`, discounted to time zero: `exp (-r*t)*max (K-exp x) 0`. -/
noncomputable def discountedLogPayoff (K r : ℝ) (t : ℝ≥0) (x : ℝ) : ℝ :=
  Real.exp (-r*(t : ℝ))*max (K-Real.exp x) 0

theorem discountedLogPayoff_continuous (K r : ℝ) (t : ℝ≥0) :
    Continuous (discountedLogPayoff K r t) := by
  unfold discountedLogPayoff
  fun_prop

theorem discountedLogPayoff_bound {K r : ℝ} (hK : 0 ≤ K) (hr : 0 ≤ r)
    (t : ℝ≥0) (x : ℝ) : ‖discountedLogPayoff K r t x‖ ≤ K := by
  have he : Real.exp (-r*(t : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg])
  have hp : 0 ≤ max (K-Real.exp x) 0 := le_max_right _ _
  have hpK : max (K-Real.exp x) 0 ≤ K := max_le (sub_le_self _ (Real.exp_pos x).le) hK
  rw [discountedLogPayoff,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hp)]
  exact (mul_le_mul_of_nonneg_right he hp).trans (by simpa using hpK)

/-- The put reward at spot `exp x` is the discounted put payoff at the log state started at `x`. -/
theorem putRewardAt_eq_discountedLogPayoff {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (K r q σ x : ℝ)
    (t : ℝ≥0) :
    putRewardAt W K r q σ (Real.exp x) t =
      fun ω => discountedLogPayoff K r t (logState W (r-q-σ^2/2) σ x t ω) := by
  funext ω
  simp only [putRewardAt,putReward,MathFinLib.gbmValue,discountedLogPayoff,logState,Real.exp_add,
    mul_assoc]

theorem gridReward_eq_discountedLogPayoff {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (K r q σ x : ℝ)
    (T δ : ℝ≥0) :
    gridReward W K r q σ (Real.exp x) T δ =
      fun i ω => discountedLogPayoff K r (cappedGridTime T δ i)
        (logState W (r-q-σ^2/2) σ x (cappedGridTime T δ i) ω) :=
  funext fun _ => putRewardAt_eq_discountedLogPayoff W K r q σ x _

/-- Deterministic Gaussian recursion for the canonical capped-grid put value. -/
noncomputable def brownianGridPrice (K r q σ : ℝ) (T δ : ℝ≥0) (x : ℝ) : ℝ :=
  brownianGridMarkovAux (fun i => discountedLogPayoff K r (cappedGridTime T δ i))
    (cappedGridTime T δ) (r-q-σ^2/2) σ ⌈T/δ⌉₊ 0 x

theorem brownianGridPrice_continuous {K r : ℝ} (hK : 0 ≤ K) (hr : 0 ≤ r)
    (q σ : ℝ) (T δ : ℝ≥0) : Continuous (brownianGridPrice K r q σ T δ) :=
  brownianGridMarkovAux_continuous (fun _ => discountedLogPayoff_continuous K r _)
    (fun _ x => discountedLogPayoff_bound hK hr _ x) _ (r-q-σ^2/2) σ _ _

/-- **The Gaussian recursion prices the grid put in any filtration where the log state is Gaussian
Markov.** `P`, `𝓕` and the process `W` are free: the raw and usual Brownian filtrations and every
filtered pre-Brownian motion (`logState_isGaussianMarkov`) are instances. -/
theorem brownianGridPrice_eq_gridAmericanPutValue {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {W : ℝ≥0 → Ω → ℝ} (hW : Measurable W.uncurry) (ha : Adapted 𝓕 W)
    (hz : ∀ᵐ ω ∂P, W 0 ω = 0)
    (hL : ∀ β σ x, IsGaussianMarkov P 𝓕 β σ (logState W β σ x))
    {K r q σ : ℝ} (hK : 0 ≤ K) (hr : 0 ≤ r) (T : ℝ≥0) {δ : ℝ≥0} (hδ : 0 < δ) (x : ℝ) :
    brownianGridPrice K r q σ T δ x =
      gridAmericanPutValue P 𝓕 W K r q σ (Real.exp x) T δ := by
  rw [gridValue_eq_integral_snellEnvelope hW ha hK hr (Real.exp_pos x).le hδ]
  have he : snellEnvelopeAux P (cappedGridFiltration 𝓕 T δ) Set.univ
      (fun j ω => discountedLogPayoff K r (cappedGridTime T δ j)
        (logState W (r-q-σ^2/2) σ x (cappedGridTime T δ j) ω)) ⌈T/δ⌉₊ 0 =ᵐ[P]
      fun ω => brownianGridMarkovAux (fun i => discountedLogPayoff K r (cappedGridTime T δ i))
        (cappedGridTime T δ) (r-q-σ^2/2) σ ⌈T/δ⌉₊ 0
        (logState W (r-q-σ^2/2) σ x (cappedGridTime T δ 0) ω) :=
    snellEnvelopeAux_eq_brownianGridMarkovAux (cappedGridTime_mono T δ) (hL (r-q-σ^2/2) σ x)
      (fun i => discountedLogPayoff_continuous K r (cappedGridTime T δ i))
      (fun i y => discountedLogPayoff_bound hK hr (cappedGridTime T δ i) y) ⌈T/δ⌉₊ 0
  rw [gridReward_eq_discountedLogPayoff]
  simp only [snellEnvelope,Nat.sub_zero,min_eq_left (Nat.zero_le _)]
  rw [integral_congr_ae he]
  have he0 : (fun ω => brownianGridMarkovAux
      (fun i => discountedLogPayoff K r (cappedGridTime T δ i))
      (cappedGridTime T δ) (r-q-σ^2/2) σ ⌈T/δ⌉₊ 0
      (logState W (r-q-σ^2/2) σ x (cappedGridTime T δ 0) ω)) =ᵐ[P]
      fun _ => brownianGridPrice K r q σ T δ x := by
    filter_upwards [hz] with ω hω
    simp [cappedGridTime,logState,hω,brownianGridPrice]
  rw [integral_congr_ae he0]
  simp

theorem brownianGridPrice_eq_gridValue {K r q σ : ℝ} (hK : 0 ≤ K) (hr : 0 ≤ r)
    (T : ℝ≥0) {δ : ℝ≥0} (hδ : 0 < δ) (x : ℝ) :
    brownianGridPrice K r q σ T δ x =
      gridAmericanPutValue gaussianLimit brownianFiltration brownian K r q σ (Real.exp x) T δ :=
  brownianGridPrice_eq_gridAmericanPutValue measurable_brownian_uncurry brownian_adapted
    isBrownianReal_brownian.eval_zero_ae_eq_zero (logState_isGaussianMarkov brownian_filtered)
    hK hr T hδ x

theorem brownianGridPrice_tendsto {K r q σ : ℝ} (hK : 0 ≤ K) (hr : 0 ≤ r)
    (T : ℝ≥0) (x : ℝ) :
    Tendsto (fun n => brownianGridPrice K r q σ T (gridStep n) x) atTop
      (𝓝 (brownianAmericanPut K r q σ (Real.exp x) T)) := by
  have he : (fun n => brownianGridPrice K r q σ T (gridStep n) x) =
      fun n => gridAmericanPutValue gaussianLimit brownianFiltration brownian
        K r q σ (Real.exp x) T (gridStep n) :=
    funext (fun n => brownianGridPrice_eq_gridValue hK hr T (gridStep_pos n) x)
  rw [he]
  exact gridValue_tendsto_americanValue measurable_brownian_uncurry continuous_brownian hK hr
    (Real.exp_pos x).le gridStep_pos gridStep_tendsto_zero

end MathFinLib.BlackScholes.AmericanPut.Stopping
