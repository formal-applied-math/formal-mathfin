/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Martingales.Semimartingale.CadlagGrid
public import MathFinLib.Probability.Martingales.Semimartingale.IntegralOperator

/-!
# Rules of the stochastic integral

Let `I` be an integral operator for `X`: a map `H ↦ ∫ H dX` on the locally bounded predictable
processes which is linear, equals the elementary integral on simple processes and is continuous
under dominated convergence (`IsIntegralOperator`). The rules here follow from these properties
alone. Nothing more is assumed about `X`, and the filtration need not be right-continuous. Sums of
integrators, associativity and equivalent measures are in `Semimartingale.IntegralOperator`.

* **Jumps.** The jump of `∫ H dX` at the time `t` is `H t` times the jump of `X` at `t`. For a
  simple integrand this is read off the elementary sum. A limit of paths which is uniform on bounded
  intervals carries left limits to left limits, so the monotone class theorem gives the general
  case.
* **Locality.** Integrands which agree on `(0, τ]` have integrals which agree on `[0, τ]`.
* **Stopping.** Stopping the integrator, stopping the integral and cutting the integrand to `(0, τ]`
  are the same.
* **Smaller filtrations.** The integral of a process which is predictable for a smaller filtration
  is the same for both filtrations. The measure may be replaced by an absolutely continuous one.

**The convention at the time `0`.** The integral is over `(0, t]`. It is `0` at the time `0`, and
the values `H 0` do not matter.

## Main results

* `IsIntegralOperator.jump_ae_eq`: the jumps of `∫ H dX` are `H ΔX`.
* `IsIntegralOperator.ae_continuous`: if `X` has continuous paths, so has `∫ H dX`.
* `IsIntegralOperator.ae_isCadlag`: a process with an integral operator has càdlàg paths almost
  surely.
* `IsIntegralOperator.const_smul`: multiples of the integrator.
* `IsIntegralOperator.ae_eq_of_eqOn`, `IsIntegralOperator.ae_eq_of_ae_eqOn`: locality.
* `IsIntegralOperator.zero_integrand_ae_eq`, `IsIntegralOperator.smul_ae_eq`,
  `IsIntegralOperator.add_ae_eq`, `IsIntegralOperator.sub_ae_eq`, `IsIntegralOperator.sum_ae_eq`:
  the integrals of `0`, of multiples, sums, differences and finite sums.
* `IsIntegralOperator.zero_ae_eq`, `IsIntegralOperator.one_ae_eq`: the integral at the time `0`, and
  the integral of `1`.
* `IsIntegralOperator.stopped`, `IsIntegralOperator.ae_eq_cutIoc_of_stopped`: stopping the
  integrator.
* `IsIntegralOperator.ae_eq_of_le`, `IsIntegralOperator.ae_eq_of_le_of_absolutelyContinuous`:
  smaller filtrations and absolutely continuous measures.
* `IsIntegralOperator.tendstoUcp_of_ae_tendsto`: bounded convergence almost everywhere for a control
  measure.

## References

* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapter II

## Tags

stochastic integral, jump, locality, stopping time, filtration shrinkage, absolute continuity,
MSC 60H05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal Topology
open FilteredIto.CommonLift (predictable_le simpleLift)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P Q : Measure Ω} {𝓕 𝓖 : Filtration ℝ≥0 mΩ}
  {X Y : ℝ≥0 → Ω → ℝ} {H G : ℝ≥0 × Ω → ℝ} {I J : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ}
  {τ : Ω → WithTop ℝ≥0} {T t : ℝ≥0} {ω : Ω}

/-! ### Jumps -/

/-- If càdlàg paths converge uniformly on `[0, T]`, so do their left limits at each `t ≤ T`. -/
theorem tendsto_leftLim_of_supUpTo {κ : Type*} {l : Filter κ} {Yn : κ → ℝ≥0 → Ω → ℝ}
    (hn : ∀ k, IsCadlag (Yn k · ω)) (hY : IsCadlag (Y · ω)) (ht : t ≤ T)
    (h : Tendsto (fun k ↦ supUpTo T (Yn k - Y) ω) l (𝓝 0)) :
    Tendsto (fun k ↦ leftLim (Yn k · ω) t) l (𝓝 (leftLim (Y · ω) t)) := by
  rcases eq_or_neBot (𝓝[<] t) with h0 | h0
  · simp only [leftLim_eq_of_eq_bot _ h0]
    exact tendsto_of_supUpTo ht h
  refine tendsto_iff_edist_tendsto_0.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds h (fun _ ↦ zero_le) fun k ↦ ?_)
  refine le_of_tendsto (((hn k).tendsto_nhdsLT_leftLim t).edist (hY.tendsto_nhdsLT_leftLim t)) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [eDist_eq_eNorm_sub]
  exact enorm_le_supUpTo (Yn k - Y) ((le_of_lt hs).trans ht) ω

/-- The left limits of a path which stops at the time `a`. -/
theorem tendsto_nhdsLT_comp_min {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (a t : ℝ≥0) :
    Tendsto (fun s ↦ f (min a s)) (𝓝[<] t) (𝓝 (if t ≤ a then leftLim f t else f a)) := by
  split_ifs with h
  · refine (hf.tendsto_nhdsLT_leftLim t).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [min_eq_right ((mem_Iio.1 hs).le.trans h)]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (not_le.1 h))] with s hs
    rw [min_eq_left (mem_Ioi.1 hs).le]

/-- **The jumps of an elementary integral** are the integrand times the jumps of the path. -/
theorem simpleInt_sub_leftLim (V : SimpleProcess ℝ 𝓕) (hX : IsCadlag (X · ω)) (t : ℝ≥0) :
    simpleInt V X t ω - leftLim (simpleInt V X · ω) t
      = V t ω * (X t ω - leftLim (X · ω) t) := by
  rcases eq_or_neBot (𝓝[<] t) with h0 | h0
  · simp only [leftLim_eq_of_eq_bot _ h0, sub_self, mul_zero]
  have ht : t ≠ 0 := by
    rintro rfl
    exact h0.ne (by simp)
  have h1 : Tendsto (simpleInt V X · ω) (𝓝[<] t) (𝓝 (∑ p ∈ V.value.support, V.value p ω *
      ((if t ≤ p.2 then leftLim (X · ω) t else X p.2 ω)
        - if t ≤ p.1 then leftLim (X · ω) t else X p.1 ω))) := by
    simp only [simpleInt, simpleIntegral_apply]
    exact tendsto_finsetSum _ fun p _ ↦ ((tendsto_nhdsLT_comp_min hX p.2 t).sub
      (tendsto_nhdsLT_comp_min hX p.1 t)).const_mul _
  rw [leftLim_eq_of_tendsto h1, simpleInt, simpleIntegral_apply, ← Finset.sum_sub_distrib,
    SimpleProcess.apply_eq, indicator_of_notMem (by simpa using ht), zero_add, Finsupp.sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have h2 := V.le_of_mem_support_value p hp
  by_cases ha : t ≤ p.1
  · rw [indicator_of_notMem (show t ∉ Ioc p.1 p.2 from fun h ↦ ha.not_gt h.1), ite_eq_left ha,
      ite_eq_left (ha.trans h2), min_eq_right ha, min_eq_right (ha.trans h2)]
    ring
  · by_cases hb : t ≤ p.2
    · rw [indicator_of_mem (show t ∈ Ioc p.1 p.2 from ⟨not_le.1 ha, hb⟩), ite_eq_right ha,
        ite_eq_left hb, min_eq_left (not_le.1 ha).le, min_eq_right hb]
      ring
    · rw [indicator_of_notMem (show t ∉ Ioc p.1 p.2 from fun h ↦ hb h.2), ite_eq_right ha,
        ite_eq_right hb, min_eq_left (not_le.1 ha).le, min_eq_left (not_le.1 hb).le]
      ring

/-- A path is càdlàg if it is so when stopped at the times `n = 0, 1, 2, …`. -/
theorem isCadlag_of_forall_comp_min {f : ℝ≥0 → ℝ} (h : ∀ n : ℕ, IsCadlag fun t ↦ f (min n t)) :
    IsCadlag f := by
  have key (x : ℝ≥0) : ∃ n : ℕ, (fun t ↦ f (min n t)) =ᶠ[𝓝 x] f ∧ f (min n x) = f x := by
    obtain ⟨n, hn⟩ := exists_nat_gt x
    refine ⟨n, ?_, by rw [min_eq_right hn.le]⟩
    filter_upwards [Iio_mem_nhds hn] with s hs
    rw [min_eq_right (mem_Iio.1 hs).le]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨n, hn, hx⟩ := key x
    exact ((h n).isRightContinuous x).congr_of_eventuallyEq
      (hn.symm.filter_mono nhdsWithin_le_nhds) hx.symm
  · obtain ⟨n, hn, -⟩ := key x
    exact ((h n).tendsto_nhdsLT x).imp fun _ hl ↦ hl.congr' (hn.filter_mono nhdsWithin_le_nhds)

namespace IsIntegralOperator

/-- **A process with an integral operator has càdlàg paths**, almost surely. -/
theorem ae_isCadlag (hI : IsIntegralOperator 𝓕 P X I) : ∀ᵐ ω ∂P, IsCadlag (X · ω) := by
  choose V _ hV using fun n : ℕ ↦ exists_simpleProcess_Ioc_zero 𝓕 (n : ℝ≥0)
  filter_upwards [ae_all_iff.2 fun n ↦ hI.simple (V n)] with ω hω
  refine isCadlag_of_forall_comp_min fun n ↦ ?_
  have e : (fun t ↦ X (min n t) ω)
      = fun t ↦ I (Function.uncurry ⇑(V n)) t ω + X 0 ω := funext fun t ↦ by
    rw [hω n t, hV n X t ω, sub_add_cancel]
  rw [e]
  exact (hI.cadlag _ (V n).isStronglyPredictable (isLocallyBounded_simpleProcess _) ω).add .const

/-- **The jumps of the integral**: almost surely `Δ(∫ H dX) = H ΔX` at all times. At the time `0`
both sides are `0`. -/
theorem jump_ae_eq (hI : IsIntegralOperator 𝓕 P X I) (hH : StronglyMeasurable[𝓕.predictable] H)
    (hb : IsLocallyBounded 𝓕 P H) : ∀ᵐ ω ∂P, ∀ t,
      I H t ω - leftLim (I H · ω) t = H (t, ω) * (X t ω - leftLim (X · ω) t) := by
  refine predictable_induction (P := P) (C := fun H ↦ ∀ᵐ ω ∂P, ∀ t,
    I H t ω - leftLim (I H · ω) t = H (t, ω) * (X t ω - leftLim (X · ω) t))
    (fun V ↦ ?_) (fun a H G hH hHb hG hGb h h' ↦ ?_) (fun Hn H K hHn hH hK hle hlim h ↦ ?_) hH hb
  · filter_upwards [hI.simple V, hI.ae_isCadlag] with ω h1 h2 t
    simp only [h1]
    exact simpleInt_sub_leftLim V h2 t
  · filter_upwards [hI.add_smul a H G hH hHb hG hGb, h, h'] with ω h1 h2 h3 t
    simp only [h1, leftLim_add_mul (hI.cadlag H hH hHb ω) (hI.cadlag G hG hGb ω), Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    linear_combination h2 t + a * h3 t
  · obtain ⟨φ, hφ, h1⟩ := (hI.tendsto Hn H K hHn hH hK hle hlim).exists_subseq
    filter_upwards [h1, ae_all_iff.2 h] with ω h1 h2 t
    refine tendsto_nhds_unique (((tendsto_of_supUpTo le_rfl (h1 t)).sub (tendsto_leftLim_of_supUpTo
      (fun k ↦ hI.cadlag _ (hHn _) (hK.of_abs_le fun z ↦ (hle _ z).trans (le_abs_self _)) ω)
      (hI.cadlag H hH (hK.of_tendsto hle hlim) ω) le_rfl (h1 t))).congr fun k ↦ h2 (φ k) t) ?_
    exact ((hlim (t, ω)).comp hφ.tendsto_atTop).mul_const _

/-- If almost every path of `X` is continuous, so is almost every path of `∫ H dX`, for a
predictable and locally bounded `H`. -/
theorem ae_continuous (hI : IsIntegralOperator 𝓕 P X I) (hX : ∀ᵐ ω ∂P, Continuous (X · ω))
    (hH : StronglyMeasurable[𝓕.predictable] H) (hb : IsLocallyBounded 𝓕 P H) :
    ∀ᵐ ω ∂P, Continuous (I H · ω) := by
  filter_upwards [hI.jump_ae_eq hH hb, hX] with ω h1 h2
  refine continuous_iff_continuousAt.2 fun t ↦ ?_
  have h3 := h1 t
  rw [h2.continuousAt.continuousWithinAt.leftLim_eq, sub_self, mul_zero] at h3
  have h4 := (hI.cadlag H hH hb ω).tendsto_nhdsLT_leftLim t
  rw [← sub_eq_zero.1 h3] at h4
  exact continuousAt_iff_continuous_left'_right'.2 ⟨h4, (hI.cadlag H hH hb ω).isRightContinuous t⟩

/-! ### Multiples of the integrator -/

/-- **Scalar multiples of integrators**: `∫ H d(c X) = c ∫ H dX`. -/
theorem const_smul (hI : IsIntegralOperator 𝓕 P X I) (c : ℝ) :
    IsIntegralOperator 𝓕 P (c • X) fun H ↦ c • I H where
  adapted H hH hb t := (hI.adapted H hH hb t).const_smul c
  cadlag H hH hb ω := (hI.cadlag H hH hb ω).const_smul c
  simple V := by
    filter_upwards [hI.simple V] with ω h1 t
    simp only [simpleInt, SimpleProcess.integral_smul_right, Pi.smul_apply, h1]
  add_smul a H G hH hHb hG hGb := by
    filter_upwards [hI.add_smul a H G hH hHb hG hGb] with ω h1 t
    simp only [Pi.smul_apply, smul_eq_mul, h1]
    ring
  tendsto Hn H K hHn hH hK hle hlim := (hI.tendsto Hn H K hHn hH hK hle hlim).const_smul c

/-! ### Locality, and the convention at the time `0` -/

/-- **Locality**: integrands which agree on `(0, τ]` have integrals which agree on `[0, τ]`. -/
theorem ae_eq_of_eqOn (hI : IsIntegralOperator 𝓕 P X I) (hτ : IsStoppingTime 𝓕 τ)
    (hH : StronglyMeasurable[𝓕.predictable] H) (hHb : IsLocallyBounded 𝓕 P H)
    (hG : StronglyMeasurable[𝓕.predictable] G) (hGb : IsLocallyBounded 𝓕 P G)
    (h : ∀ ω (t : ℝ≥0), 0 < t → (t : WithTop ℝ≥0) ≤ τ ω → H (t, ω) = G (t, ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → I H t ω = I G t ω := by
  filter_upwards [hI.stoppedProcess_ae_eq hτ hH hHb, hI.stoppedProcess_ae_eq hτ hG hGb]
    with ω h1 h2 t ht
  have h3 := (h1 t).symm.trans ((congrFun₂ (congrArg I (cutIoc_congr h)) t ω).trans (h2 t))
  rwa [stoppedProcess_eq_of_le ht, stoppedProcess_eq_of_le ht] at h3

/-- **Locality for a complete filtration**: it is enough that the integrands agree on `(0, τ]`
almost surely. The case `τ = ⊤` is `ae_eq_of_indistinguishable`, applied here to the integrands
cut off after `τ`. -/
theorem ae_eq_of_ae_eqOn [𝓕.IsComplete P] (hI : IsIntegralOperator 𝓕 P X I)
    (hτ : IsStoppingTime 𝓕 τ)
    (hH : StronglyMeasurable[𝓕.predictable] H) (hHb : IsLocallyBounded 𝓕 P H)
    (hG : StronglyMeasurable[𝓕.predictable] G) (hGb : IsLocallyBounded 𝓕 P G)
    (h : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → (t : WithTop ℝ≥0) ≤ τ ω → H (t, ω) = G (t, ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → I H t ω = I G t ω := by
  have hcut : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → cutIoc τ H (t, ω) = cutIoc τ G (t, ω) := by
    classical
    filter_upwards [h] with ω hω t _
    simp only [cutIoc, indicator_apply]
    exact if_ctx_congr Iff.rfl (fun hz ↦ have hz' := mem_stochIoc_zero.1 hz
      hω t hz'.1 hz'.2) fun _ ↦ rfl
  have hb {K : ℝ≥0 × Ω → ℝ} (hK : IsLocallyBounded 𝓕 P K) : IsLocallyBounded 𝓕 P (cutIoc τ K) :=
    have ⟨ρ, c, hρ, hc⟩ := hK
    ⟨ρ, c, hρ, fun n ω t h0 ht ↦ (abs_cutIoc_le τ K _).trans (hc n ω t h0 ht)⟩
  filter_upwards [hI.stoppedProcess_ae_eq hτ hH hHb, hI.stoppedProcess_ae_eq hτ hG hGb,
    hI.ae_eq_of_indistinguishable (stronglyMeasurable_cutIoc hτ hH) (hb hHb)
      (stronglyMeasurable_cutIoc hτ hG) (hb hGb) hcut] with ω h1 h2 h3 t ht
  have h4 := (h1 t).symm.trans ((h3 t).trans (h2 t))
  rwa [stoppedProcess_eq_of_le ht, stoppedProcess_eq_of_le ht] at h4

/-- **The values of the integrand at the time `0` do not matter.** -/
theorem ae_eq_of_eq_of_pos (hI : IsIntegralOperator 𝓕 P X I)
    (hH : StronglyMeasurable[𝓕.predictable] H) (hHb : IsLocallyBounded 𝓕 P H)
    (hG : StronglyMeasurable[𝓕.predictable] G) (hGb : IsLocallyBounded 𝓕 P G)
    (h : ∀ ω (t : ℝ≥0), 0 < t → H (t, ω) = G (t, ω)) : ∀ᵐ ω ∂P, ∀ t, I H t ω = I G t ω :=
  (hI.ae_eq_of_eqOn ((isLocalizingSequence_const_top 𝓕 P).isStoppingTime 0) hH hHb hG hGb
    fun ω t h0 _ ↦ h ω t h0).mono fun _ h t ↦ h t le_top

/-- The integral of `0` is `0`. -/
theorem zero_integrand_ae_eq (hI : IsIntegralOperator 𝓕 P X I) :
    ∀ᵐ ω ∂P, ∀ t, I 0 t ω = 0 := by
  have h0 : IsLocallyBounded 𝓕 P 0 := isLocallyBounded_of_bounded (c := 0) fun _ ↦ by simp
  filter_upwards [hI.add_smul 1 0 0 stronglyMeasurable_zero h0 stronglyMeasurable_zero h0]
    with ω h t
  have := h t
  rw [smul_zero, add_zero] at this
  linarith

/-- The integral of a multiple. -/
theorem smul_ae_eq (hI : IsIntegralOperator 𝓕 P X I) (r : ℝ)
    (hH : StronglyMeasurable[𝓕.predictable] H) (hb : IsLocallyBounded 𝓕 P H) :
    ∀ᵐ ω ∂P, ∀ t, I (r • H) t ω = r * I H t ω := by
  filter_upwards [hI.zero_integrand_ae_eq, hI.add_smul r 0 H stronglyMeasurable_zero
    (isLocallyBounded_of_bounded (c := 0) fun _ ↦ by simp) hH hb] with ω h1 h2 t
  rw [← zero_add (r • H), h2, h1, zero_add]

/-- The integral of a sum. -/
theorem add_ae_eq (hI : IsIntegralOperator 𝓕 P X I) (hH : StronglyMeasurable[𝓕.predictable] H)
    (hHb : IsLocallyBounded 𝓕 P H) (hG : StronglyMeasurable[𝓕.predictable] G)
    (hGb : IsLocallyBounded 𝓕 P G) : ∀ᵐ ω ∂P, ∀ t, I (H + G) t ω = I H t ω + I G t ω := by
  filter_upwards [hI.add_smul 1 H G hH hHb hG hGb] with ω h t
  rw [← one_smul ℝ G, h, one_smul, one_mul]

/-- The integral of a difference. -/
theorem sub_ae_eq (hI : IsIntegralOperator 𝓕 P X I) (hH : StronglyMeasurable[𝓕.predictable] H)
    (hHb : IsLocallyBounded 𝓕 P H) (hG : StronglyMeasurable[𝓕.predictable] G)
    (hGb : IsLocallyBounded 𝓕 P G) : ∀ᵐ ω ∂P, ∀ t, I (H - G) t ω = I H t ω - I G t ω := by
  filter_upwards [hI.add_smul (-1) H G hH hHb hG hGb] with ω h t
  rw [sub_eq_add_neg, ← neg_one_smul ℝ G, h, neg_one_mul, sub_eq_add_neg]

/-- The integral of a finite sum. -/
theorem sum_ae_eq {κ : Type*} (hI : IsIntegralOperator 𝓕 P X I) (s : Finset κ)
    {G : κ → ℝ≥0 × Ω → ℝ} (hG : ∀ k ∈ s, StronglyMeasurable[𝓕.predictable] (G k))
    (hb : ∀ k ∈ s, IsLocallyBounded 𝓕 P (G k)) :
    StronglyMeasurable[𝓕.predictable] (∑ k ∈ s, G k) ∧ IsLocallyBounded 𝓕 P (∑ k ∈ s, G k) ∧
      ∀ᵐ ω ∂P, ∀ t, I (∑ k ∈ s, G k) t ω = ∑ k ∈ s, I (G k) t ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨stronglyMeasurable_zero, isLocallyBounded_of_bounded (c := 0) fun _ ↦ by simp, ?_⟩
    simpa using hI.zero_integrand_ae_eq
  | insert k s hk ih =>
    obtain ⟨h1, h2, h3⟩ := ih (fun j hj ↦ hG j (Finset.mem_insert_of_mem hj))
      fun j hj ↦ hb j (Finset.mem_insert_of_mem hj)
    have hk1 := hG k (Finset.mem_insert_self k s)
    have hk2 := hb k (Finset.mem_insert_self k s)
    simp only [Finset.sum_insert hk]
    refine ⟨hk1.add h1, hk2.add h2, ?_⟩
    filter_upwards [h3, hI.add_ae_eq hk1 hk2 h1 h2] with ω h3 h4 t
    rw [h4, h3]

/-- **The integral is `0` at the time `0`.** -/
theorem zero_ae_eq (hI : IsIntegralOperator 𝓕 P X I) (hH : StronglyMeasurable[𝓕.predictable] H)
    (hb : IsLocallyBounded 𝓕 P H) : ∀ᵐ ω ∂P, I H 0 ω = 0 := by
  filter_upwards [hI.simple 0, hI.ae_eq_of_eqOn (isStoppingTime_const 𝓕 0) hH hb
    (0 : SimpleProcess ℝ 𝓕).isStronglyPredictable (isLocallyBounded_simpleProcess 0)
    fun ω t h0 ht ↦ absurd h0 (WithTop.coe_le_coe.1 ht).not_gt] with ω h1 h2
  rw [h2 0 le_rfl]
  refine (h1 0).trans ?_
  rw [simpleInt, SimpleProcess.integral_zero_left]
  rfl

/-- The integral of `1` is the increment from the time `0`. -/
theorem one_ae_eq (hI : IsIntegralOperator 𝓕 P X I) :
    ∀ᵐ ω ∂P, ∀ t, I 1 t ω = X t ω - X 0 ω := by
  choose V hV hVi using fun n : ℕ ↦ exists_simpleProcess_Ioc_zero 𝓕 (n : ℝ≥0)
  have h (n : ℕ) := hI.ae_eq_of_eqOn (isStoppingTime_const 𝓕 (n : ℝ≥0)) (H := 1)
    stronglyMeasurable_const (isLocallyBounded_of_bounded (c := 1) fun _ ↦ by simp)
    (V n).isStronglyPredictable (isLocallyBounded_simpleProcess _) fun ω t h0 ht ↦ by
      rw [uncurry, hV, indicator_of_mem (show t ∈ Ioc 0 _ from ⟨h0, WithTop.coe_le_coe.1 ht⟩),
        Pi.one_apply]
  filter_upwards [ae_all_iff.2 h, ae_all_iff.2 fun n ↦ hI.simple (V n)] with ω h1 h2 t
  obtain ⟨n, hn⟩ := exists_nat_ge t
  rw [h1 n t (WithTop.coe_le_coe.2 hn), h2, hVi, min_eq_right hn]

/-! ### Stopping -/

/-- **The integral against the stopped process is the stopped integral.** -/
theorem stopped (hI : IsIntegralOperator 𝓕 P X I) (hτ : IsStoppingTime 𝓕 τ) :
    IsIntegralOperator 𝓕 P (stoppedProcess X τ) fun H ↦ stoppedProcess (I H) τ where
  adapted H hH hb := stronglyAdapted_stoppedProcess (hI.adapted H hH hb)
    (fun ω ↦ (hI.cadlag H hH hb ω).isRightContinuous) hτ
  cadlag H hH hb ω := (hI.cadlag H hH hb ω).stoppedProcess τ
  simple V := by
    filter_upwards [hI.simple V] with ω h1 t
    rw [simpleInt, ← SimpleProcess.stoppedProcess_integral]
    exact h1 _
  add_smul a H G hH hHb hG hGb := by
    filter_upwards [hI.add_smul a H G hH hHb hG hGb] with ω h1 t
    exact h1 _
  tendsto Hn H K hHn hH hK hle hlim := (hI.tendsto Hn H K hHn hH hK hle hlim).stoppedProcess τ

/-- **Stopping the integrator cuts the integrand**: for an integral operator `J` of the stopped
process, `∫ H dX^τ = ∫ H 1_{(0, τ]} dX`. -/
theorem ae_eq_cutIoc_of_stopped (hI : IsIntegralOperator 𝓕 P X I)
    (hJ : IsIntegralOperator 𝓕 P (stoppedProcess X τ) J) (hτ : IsStoppingTime 𝓕 τ)
    (hH : StronglyMeasurable[𝓕.predictable] H) (hb : IsLocallyBounded 𝓕 P H) :
    ∀ᵐ ω ∂P, ∀ t, J H t ω = I (cutIoc τ H) t ω := by
  filter_upwards [hJ.ae_eq (hI.stopped hτ) hH hb, hI.stoppedProcess_ae_eq hτ hH hb] with ω h1 h2 t
  rw [h1, h2]

/-! ### Convergence almost everywhere -/

/-- **Bounded convergence almost everywhere for a control measure.** Let predictable integrands with
a common bound converge `ν`-almost everywhere, where `ν` is a control measure of `X` for each
horizon. Then the integrals converge uniformly on bounded time intervals in probability. -/
theorem tendstoUcp_of_ae_tendsto (hI : IsIntegralOperator 𝓕 P X I)
    {ν : @Measure (ℝ≥0 × Ω) 𝓕.predictable} (hν : ∀ T, IsControlMeasure 𝓕 P X T ν)
    {Hn : ℕ → ℝ≥0 × Ω → ℝ} {c : ℝ} (hHn : ∀ n, StronglyMeasurable[𝓕.predictable] (Hn n))
    (hH : StronglyMeasurable[𝓕.predictable] H) (hc : ∀ n z, |Hn n z| ≤ c) (hc' : ∀ z, |H z| ≤ c)
    (hlim : ∀ᵐ z ∂ν, Tendsto (fun n ↦ Hn n z) atTop (𝓝 (H z))) :
    TendstoUcp P (fun n ↦ I (Hn n)) atTop (I H) := by
  have := (hν 0).finite
  have hD (n : ℕ) : StronglyMeasurable[𝓕.predictable] (Hn n - H) := (hHn n).sub hH
  have hDc (n : ℕ) (z : ℝ≥0 × Ω) : |(Hn n - H) z| ≤ c + c :=
    (abs_sub _ _).trans (add_le_add (hc n z) (hc' z))
  have h0 : Tendsto (fun n ↦ ∫⁻ z, ‖(Hn n - H) z‖ₑ ∂ν) atTop (𝓝 0) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
    have h := tendsto_lintegral_of_dominated_convergence (μ := ν)
      (F := fun n z ↦ ‖(Hn n - H) z‖ₑ) (f := fun _ ↦ 0)
      (fun _ ↦ ENNReal.ofReal (c + c)) (fun n ↦ (hD n).measurable.eNorm)
      (fun n ↦ .of_forall fun z ↦ by
        beta_reduce
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (hDc n z))
      (by rw [lintegral_const]; finiteness)
      (hlim.mono fun z hz ↦ by
        simpa only [Pi.sub_apply, sub_self, eNorm_zero] using (hz.sub_const (H z)).eNorm)
    simpa only [lintegral_zero] using h
  refine tendstoUcp_of_eventually_le fun T ε hε ↦ ?_
  obtain ⟨δ, hδ, h1⟩ := hI.isBoundedIntegralOperator.exists_forall_measure_le hν T (c + c) hε
  filter_upwards [ENNReal.tendsto_nhds_zero.1 h0 δ hδ] with n hn
  refine (measure_mono_ae ?_).trans (h1 _ (hD n) (hDc n) hn)
  filter_upwards [hI.sub_ae_eq (hHn n) (isLocallyBounded_of_bounded (hc n)) hH
    (isLocallyBounded_of_bounded hc')] with ω h3 h4
  refine (show ε ≤ _ from h4).trans_eq ?_
  simp only [supUpTo, h3, Pi.sub_apply]

end IsIntegralOperator

/-! ### Smaller filtrations and other measures -/

/-- Let `Q ≪ P`, let `Yn n` tend to `Y` for `P` and `Zn n` to `Z` for `Q`, uniformly on bounded
intervals in probability. If `Zn n` and `Yn n` agree `Q`-almost surely for every `n`, then so do `Z`
and `Y`. The measures need not be finite. -/
theorem TendstoUcp.ae_eq_of_absolutelyContinuous {Yn Zn : ℕ → ℝ≥0 → Ω → ℝ} {Z : ℝ≥0 → Ω → ℝ}
    (hY : TendstoUcp P Yn atTop Y) (hZ : TendstoUcp Q Zn atTop Z) (hQ : Q ≪ P)
    (h : ∀ n, ∀ᵐ ω ∂Q, ∀ t, Zn n t ω = Yn n t ω) : ∀ᵐ ω ∂Q, ∀ t, Z t ω = Y t ω := by
  obtain ⟨φ, hφ, h1⟩ := hY.exists_subseq
  have h2 : TendstoUcp Q (fun k ↦ Zn (φ k)) atTop Z :=
    fun T ε hε ↦ (hZ T ε hε).comp hφ.tendsto_atTop
  refine h2.ae_eq_of_tendsto ?_
  filter_upwards [hQ.ae_le h1, ae_all_iff.2 h] with ω h3 h4 t
  simpa only [h4] using tendsto_of_supUpTo le_rfl (h3 t)

/-- Local boundedness for a filtration passes to every larger one. -/
theorem IsLocallyBounded.of_filtration_le (hb : IsLocallyBounded 𝓖 P H) (h : 𝓖 ≤ 𝓕) :
    IsLocallyBounded 𝓕 P H :=
  have ⟨ρ, c, hρ, hc⟩ := hb
  ⟨ρ, c, ⟨⟨fun n t ↦ h t _ (hρ.isStoppingTime n t), hρ.tendsto_top⟩, hρ.mono⟩, hc⟩

namespace IsIntegralOperator

/-- **The integral depends neither on the filtration nor on the measure**: for `𝓖 ≤ 𝓕` and `Q ≪ P`,
integral operators of `X` for `(𝓕, P)` and for `(𝓖, Q)` agree `Q`-almost surely on the integrands of
both. The measures need not be finite. -/
theorem ae_eq_of_le_of_absolutelyContinuous (hI : IsIntegralOperator 𝓕 P X I)
    (hJ : IsIntegralOperator 𝓖 Q X J) (hle : 𝓖 ≤ 𝓕) (hQ : Q ≪ P)
    (hH : StronglyMeasurable[𝓖.predictable] H) (hb : IsLocallyBounded 𝓕 P H)
    (hb' : IsLocallyBounded 𝓖 Q H) : ∀ᵐ ω ∂Q, ∀ t, J H t ω = I H t ω := by
  have hm := predictable_le hle
  -- first for bounded integrands
  have key {H : ℝ≥0 × Ω → ℝ} (hH : StronglyMeasurable[𝓖.predictable] H)
      (hb : ∃ c, ∀ z, |H z| ≤ c) : ∀ᵐ ω ∂Q, ∀ t, J H t ω = I H t ω := by
    have hI' := hI.isBoundedIntegralOperator
    have hJ' := hJ.isBoundedIntegralOperator
    refine predictable_induction_of_bounded (C := fun H ↦ ∀ᵐ ω ∂Q, ∀ t, J H t ω = I H t ω)
      (fun V ↦ ?_) (fun a H G hH hHb hG hGb h1 h2 ↦ ?_) (fun Hn H c hHn hH hc hlim h ↦ ?_) hH hb
    · filter_upwards [hJ.simple V, hQ.ae_le (hI.simple (simpleLift hle V))] with ω h1 h2 t
      exact (h1 t).trans (h2 t).symm
    · filter_upwards [hJ'.add_smul a H G hH hHb hG hGb,
        hQ.ae_le (hI'.add_smul a H G (hH.mono hm) hHb (hG.mono hm) hGb), h1, h2]
        with ω h3 h4 h5 h6 t
      rw [h3, h4, h5, h6]
    · exact (hI'.tendsto Hn H c (fun n ↦ (hHn n).mono hm) (hH.mono hm) hc
        hlim).ae_eq_of_absolutelyContinuous (hJ'.tendsto Hn H c hHn hH hc hlim) hQ h
  exact (hI.tendstoUcp_clampM (hH.mono hm) hb).ae_eq_of_absolutelyContinuous
    (hJ.tendstoUcp_clampM hH hb') hQ fun n ↦ key
      ((continuous_clampM n).comp_stronglyMeasurable hH) ⟨n, fun z ↦ clampM_abs_le n.cast_nonneg _⟩

/-- **Smaller filtrations**: for the integrands of a filtration `𝓖 ≤ 𝓕` the integral for `𝓖` is
the integral for `𝓕`. -/
theorem ae_eq_of_le (hI : IsIntegralOperator 𝓕 P X I) (hJ : IsIntegralOperator 𝓖 P X J)
    (hle : 𝓖 ≤ 𝓕) (hH : StronglyMeasurable[𝓖.predictable] H) (hb : IsLocallyBounded 𝓖 P H) :
    ∀ᵐ ω ∂P, ∀ t, J H t ω = I H t ω :=
  hI.ae_eq_of_le_of_absolutelyContinuous hJ hle .rfl hH (hb.of_filtration_le hle) hb

end IsIntegralOperator

end MathFinLib
