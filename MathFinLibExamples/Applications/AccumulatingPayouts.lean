/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# Using the library: what a lender knows about a firm that keeps paying out

A lender does not see the cash of a firm. It has one estimate of the cash at the start, with a
normal error, and perhaps a stream of noisy reports. It does see the payouts to the owners. The
firm pays at half of the year, at two thirds, at three quarters, and so on, each time half of what
is left of an amount `D`. The payout dates pile up at the end of the year.

What is the lender's view of the cash at the end of the year? A view is an unnormalised law of the
cash, and its updating rule is the Zakai equation, with the payouts as control. Two questions
matter before anyone relies on such a view.

* Two desks compute the view with different schemes, and both results satisfy the equation. Do they
  agree? Yes, at all times up to and including the end of the year, although the payout dates have
  no last one (`views_agree`).
* What is the view when the cash moves only through the payouts and no report comes in? It is the
  first estimate moved down by what has been paid. This solves the equation
  (`isZakaiSolution_view`), and nothing else does (`view_eq`).

In numbers: an estimate of 100 with a standard deviation of 20 and payouts of 10 in total. At the
end of the year the cash exceeds 70 with probability `Φ(1)`, about 84 percent
(`prob_covered`).

## What the library supplies

* `MathFinLib.IsZakaiSolution`: the Zakai equation of a system with a singular control.
* `MathFinLib.ae_forall_eq_of_isZakaiSolution`: uniqueness, with no condition on the jump times.
* `MathFinLib.integral_shift_eq_add_zakaiControl`: a law moved by a path of finite variation solves
  the equation in which only the control terms are left.
* `MathFinLib.memLp_heatKernel`: a normal density is square integrable.

## Limits

In `views_agree` the drift, the volatility and the noise of the reports are constant, and the
content of a report is bounded. That each desk's result satisfies the equation is a hypothesis. The
explicit view has no business risk and no reports, so the lender learns nothing after the start; it
shows that the equation has solutions when the payout dates accumulate. The payouts are fixed in
advance. The normal law gives the cash some probability of being negative, and nothing happens at
zero.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set Filter Topology MathFinLib
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.LocalIto
open MathFinLib.FilteredIto.CommonIto (localItoMod_eq_zero)
open scoped NNReal BoundedContinuousFunction

namespace MathFinLib.Examples.AccumulatingPayouts

/-! ### The payouts -/

/-- Payout date `n`: half of the year, two thirds, three quarters, and so on up to `T`. -/
noncomputable def payoutDate (T : ℝ≥0) (n : ℕ) : ℝ≥0 := T * ((n + 1) / (n + 2))

/-- The total paid up to time `t`. Payout `n` is `D / 2 ^ (n + 1)`, so the payouts add up to `D`. -/
noncomputable def paid (T : ℝ≥0) (D : ℝ) (t : ℝ≥0) : ℝ :=
  ∑' n, if payoutDate T n ≤ t then D / 2 / 2 ^ n else 0

variable {T : ℝ≥0} {D : ℝ}

/-- Payout dates are positive. -/
lemma payoutDate_pos (hT : 0 < T) (n : ℕ) : 0 < payoutDate T n := by unfold payoutDate; positivity

/-- Every payout date is before `T`. -/
lemma payoutDate_lt (hT : 0 < T) (n : ℕ) : payoutDate T n < T := by
  refine mul_lt_of_lt_one_right hT ((div_lt_one (by positivity)).2 ?_)
  gcongr; norm_num

/-- The payout dates come one after the other. -/
lemma payoutDate_mono (T : ℝ≥0) : Monotone (payoutDate T) := monotone_nat_of_le_succ fun n ↦ by
  refine mul_le_mul_of_nonneg_left ((div_le_div_iff₀ (by positivity) (by positivity)).2 ?_) zero_le
  norm_cast; nlinarith

/-- The payout dates pile up at `T`. -/
lemma tendsto_payoutDate (T : ℝ≥0) : Tendsto (payoutDate T) atTop (𝓝 T) := by
  have h : Tendsto (fun n : ℕ ↦ T * (((n + 1 : ℕ) : ℝ≥0) / ((n + 1 : ℕ) + 1))) atTop (𝓝 (T * 1)) :=
    ((tendsto_natCast_div_add_atTop (1 : ℝ≥0)).comp (tendsto_add_atTop_nat 1)).const_mul T
  rw [mul_one] at h
  refine h.congr fun n ↦ ?_
  rw [payoutDate]; push_cast; ring_nf

private lemma summable_paid (hD : 0 ≤ D) (t : ℝ≥0) :
    Summable fun n ↦ if payoutDate T n ≤ t then D / 2 / 2 ^ n else 0 :=
  (hasSum_geometric_two' D).summable.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity)
    fun n ↦ by split_ifs <;> [exact le_rfl; positivity]

/-- The amount paid does not decrease. -/
lemma paid_mono (hD : 0 ≤ D) : Monotone (paid T D) := fun s t hst ↦
  (summable_paid hD s).tsum_le_tsum (fun n ↦ by
    by_cases h : payoutDate T n ≤ s
    · simp [h, h.trans hst]
    · rw [ite_eq_right h]; split_ifs <;> positivity) (summable_paid hD t)

/-- At the horizon the whole amount `D` is paid. -/
lemma paid_horizon (hT : 0 < T) : paid T D T = D := by
  simp only [paid, (payoutDate_lt hT _).le, ite_true]
  exact (hasSum_geometric_two' D).tsum_eq

/-- At most `D` is paid. -/
lemma abs_paid_le (hD : 0 ≤ D) (t : ℝ≥0) : |paid T D t| ≤ D := by
  rw [abs_of_nonneg (tsum_nonneg fun n ↦ by split_ifs <;> positivity)]
  exact ((summable_paid hD t).tsum_le_tsum (fun n ↦ by split_ifs <;> [exact le_rfl; positivity])
    (hasSum_geometric_two' D).summable).trans_eq (hasSum_geometric_two' D).tsum_eq

/-- A payout counts from its date on. -/
lemma paid_rightContinuous (T : ℝ≥0) (D : ℝ) (t : ℝ≥0) :
    ContinuousWithinAt (paid T D) (Ici t) t := by
  -- the amount paid is constant up to the next date
  refine tendsto_const_nhds.congr' ?_
  have hd : ∀ᶠ s in 𝓝[≥] t, ∀ n, payoutDate T n ≤ s → payoutDate T n ≤ t := by
    by_cases h : ∃ n, t < payoutDate T n
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (Nat.find_spec h))] with s hs n hn
      exact not_lt.1 (Nat.find_min h ((payoutDate_mono T).reflect_lt (hn.trans_lt hs)))
    · exact .of_forall fun s n _ ↦ not_lt.1 fun hn ↦ h ⟨n, hn⟩
  filter_upwards [hd, self_mem_nhdsWithin] with s hs hts
  have h (n : ℕ) : payoutDate T n ≤ t ↔ payoutDate T n ≤ s := ⟨fun h ↦ h.trans hts, hs n⟩
  simp only [paid, h]

/-- The control `-paid` has finite variation. -/
lemma boundedVariationOn_neg_paid (T : ℝ≥0) (hD : 0 ≤ D) :
    BoundedVariationOn (fun t ↦ -paid T D t) univ :=
  ((LipschitzWith.id (α := ℝ)).neg).comp_boundedVariationOn
    ((paid_mono hD).monotoneOn univ |>.boundedVariationOn fun t _ ↦ abs_paid_le hD t)

/-- After any time before `T` there are infinitely many jump times of the control. -/
theorem infinite_jumpTimes_after (hT : 0 < T) (hD : 0 < D) {s : ℝ≥0} (hs : s < T) :
    (leftJumpSet (fun t ↦ -paid T D t) ∩ Ioo s T).Infinite := by
  have hjump (n : ℕ) : Function.jump (fun t ↦ -paid T D t) (payoutDate T n) ≠ 0 := by
    have hlim := (boundedVariationOn_neg_paid T hD.le).tendsto_leftLim (payoutDate T n)
    have : (𝓝[<] payoutDate T n).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, payoutDate_pos hT n⟩
    have h : -paid T D (payoutDate T n) + D / 2 / 2 ^ n
        ≤ (fun t ↦ -paid T D t).leftLim (payoutDate T n) := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      have h1 := (summable_paid (T := T) hD.le r).add (hasSum_ite_eq n (D / 2 / 2 ^ n)).summable
      have h2 := h1.tsum_le_tsum (fun k ↦ ?_) (summable_paid (T := T) hD.le (payoutDate T n))
      · rw [(summable_paid (T := T) hD.le r).tsum_add (hasSum_ite_eq n _).summable,
          tsum_ite_eq] at h2
        simp only [paid]; linarith
      · rcases eq_or_ne k n with rfl | hk
        · simp [(mem_Iio.1 hr).not_ge]
        · rw [ite_eq_right hk, add_zero]
          by_cases h3 : payoutDate T k ≤ r
          · simp [h3, h3.trans (mem_Iio.1 hr).le]
          · rw [ite_eq_right h3]; split_ifs <;> positivity
    have h0 : 0 < D / 2 / 2 ^ n := by positivity
    rw [jump_eq_sub_leftLim]; linarith
  have hinj : Function.Injective (payoutDate T) := fun m n h ↦ by
    have h1 := mul_left_cancel₀ hT.ne' h
    rw [div_eq_div_iff (by positivity) (by positivity)] at h1
    have h2 : (m + 1) * (n + 2) = (n + 1) * (m + 2) := by exact_mod_cast h1
    nlinarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_payoutDate T).eventually (lt_mem_nhds hs))
  refine (infinite_range_of_injective (hinj.comp (add_left_injective N))).mono ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨mem_leftJumpSet_iff.2 (hjump _), hN _ (Nat.le_add_left N n), payoutDate_lt hT _⟩

/-! ### The lender's view -/

variable {ι : Type*} [Fintype ι] {J : Type*} [Fintype J] {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

/-- The standing assumptions of the equation hold for this firm. -/
lemma setting (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (μ : ℝ)
    (c : PiLp 2 fun _ : ι ↦ ℝ) {g : ℝ → EuclideanSpace ℝ J} (hg : Measurable g) {Cg : ℝ}
    (hC : ∀ x, ‖g x‖ ≤ Cg) :
    ZakaiSetting B ℱ (fun _ _ _ ↦ μ) (fun _ _ _ ↦ c) (fun _ _ ↦ g) (fun t _ ↦ -paid T D t)
      0 0 ‖μ‖ ‖c‖ Cg where
  brownian_continuous := hBc
  measurable_drift := measurable_const
  measurable_diffusion := measurable_const
  measurable_observation := hg.comp measurable_snd
  adapted_drift _ := measurable_const
  adapted_diffusion _ := measurable_const
  adapted_observation _ := hg.comp measurable_snd
  bounds _ _ := ⟨LipschitzWith.const _, fun _ ↦ le_rfl, LipschitzWith.const _, fun _ ↦ le_rfl, hg,
    hC⟩
  adapted_control _ := measurable_const
  right_continuous_control _ t := (paid_rightContinuous T D t).neg

/-- **Two desks agree.** The cash has a constant drift `μ` and constant volatilities `c`, falls by
the payouts, and is seen through reports with a bounded content `g`. The first estimate is normal
with mean `m` and variance `v`. If the views of two desks both solve the equation, then they are
almost surely the same at every time up to `T`, although the payout dates pile up at `T`. -/
theorem views_agree (hB : IsBrownianFamily B ℱ P) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hD : 0 ≤ D) (μ : ℝ) (c : PiLp 2 fun _ : ι ↦ ℝ) {g : ℝ → EuclideanSpace ℝ J}
    (hg : Measurable g) {Cg : ℝ} (hC : ∀ x, ‖g x‖ ≤ Cg) (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {ζ₁ ζm₁ ζ₂ ζm₂ : ℝ≥0 → Ω → Measure ℝ} [∀ t ω, IsFiniteMeasure (ζ₁ t ω)]
    [∀ t ω, IsFiniteMeasure (ζm₁ t ω)] [∀ t ω, IsFiniteMeasure (ζ₂ t ω)]
    [∀ t ω, IsFiniteMeasure (ζm₂ t ω)]
    (h₁ : IsZakaiSolution hB T (fun _ _ _ ↦ μ) (fun _ _ _ ↦ c) (fun _ _ ↦ g)
      (fun _ ↦ boundedVariationOn_neg_paid T hD) (gaussianReal m v) ζ₁ ζm₁)
    (h₂ : IsZakaiSolution hB T (fun _ _ _ ↦ μ) (fun _ _ _ ↦ c) (fun _ _ ↦ g)
      (fun _ ↦ boundedVariationOn_neg_paid T hD) (gaussianReal m v) ζ₂ ζm₂) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, ζ₁ t ω = ζ₂ t ω :=
  ae_forall_eq_of_isZakaiSolution (setting hBc μ c hg hC) (measurable_gaussianPDFReal m v)
    (gaussianPDFReal_nonneg m v) (memLp_gaussianPDFReal m hv)
    (gaussianReal_of_var_ne_zero m hv) h₁ h₂

/-- **An explicit view.** Without business risk and without reports, the first estimate moved down
by the amount paid solves the equation. -/
theorem isZakaiSolution_view (hB : IsBrownianFamily B ℱ P)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hD : 0 ≤ D) (m : ℝ) (v : ℝ≥0) :
    IsZakaiSolution hB T (fun _ _ _ ↦ 0) (fun _ _ _ ↦ (0 : PiLp 2 fun _ : ι ↦ ℝ))
      (fun _ _ _ ↦ 0) (fun _ ↦ boundedVariationOn_neg_paid T hD) (gaussianReal m v)
      (fun t _ ↦ gaussianReal (m - paid T D t) v)
      fun t _ ↦ (gaussianReal m v).map (· + (fun t ↦ -paid T D t).leftLim t) := by
  have hmap (y : ℝ) (f : ℝ → ℝ) (hf : Continuous f) :
      ∫ x, f x ∂(gaussianReal m v).map (· + y) = ∫ x, f (x + y) ∂gaussianReal m v :=
    integral_map (by fun_prop) hf.aestronglyMeasurable
  have hlaw (t : ℝ≥0) : gaussianReal (m - paid T D t) v
      = (gaussianReal m v).map (· + -paid T D t) := by
    rw [gaussianReal_map_add_const, sub_eq_add_neg]
  have hcont (f : ℝ →ᵇ ℝ) : Continuous fun y ↦ ∫ x, f (x + y) ∂gaussianReal m v :=
    continuous_of_dominated (bound := fun _ ↦ ‖f‖) (fun y ↦ by fun_prop)
      (fun y ↦ ae_of_all _ fun x ↦ f.norm_coe_le_norm _) (integrable_const _)
      (ae_of_all _ fun x ↦ by fun_prop)
  have hz : PathwiseSquareIntegrable ℱ T fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ) :=
    ⟨stronglyMeasurable_const, fun ω ↦ by simp⟩
  refine ⟨fun t ↦ measurable_const, fun ω f t ↦ ?_, fun ω f t _ ↦ ?_, ?_, fun φ _ j ↦ ?_,
    fun φ hφ ↦ ?_⟩
  · simp only [hlaw, hmap _ f f.continuous]
    exact (hcont f).continuousAt.comp_continuousWithinAt (paid_rightContinuous T D t).neg
  · simp only [hlaw, hmap _ f f.continuous]
    exact ((hcont f).tendsto _).comp ((boundedVariationOn_neg_paid T hD).tendsto_leftLim t)
  · exact ae_of_all _ fun ω ↦ hlaw 0
  · simpa using hz
  · filter_upwards [ae_all_iff.2 fun j ↦ localItoMod_eq_zero (hB.filtered j) (hBc j) hz]
      with ω hω t ht
    have h0 (j : J) : localItoMod (hB.filtered j) hz t ω = 0 := hω j t ht
    have h := integral_shift_eq_add_zakaiControl (gaussianReal m v)
      (boundedVariationOn_neg_paid T hD) (fun t ↦ (paid_rightContinuous T D t).neg) hφ t
    simp only [hlaw, hmap _ φ hφ.contDiff.continuous, zakaiGenerator]
    simpa [h0] using h

/-- **The only view.** Without business risk and without reports, every solution is the first
estimate moved down by the amount paid, almost surely at all times up to `T`. -/
theorem view_eq (hB : IsBrownianFamily B ℱ P) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hD : 0 ≤ D) (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {ζ ζm : ℝ≥0 → Ω → Measure ℝ}
    [∀ t ω, IsFiniteMeasure (ζ t ω)] [∀ t ω, IsFiniteMeasure (ζm t ω)]
    (h : IsZakaiSolution hB T (fun _ _ _ ↦ 0) (fun _ _ _ ↦ (0 : PiLp 2 fun _ : ι ↦ ℝ))
      (fun _ _ _ ↦ 0) (fun _ ↦ boundedVariationOn_neg_paid T hD) (gaussianReal m v) ζ ζm) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, ζ t ω = gaussianReal (m - paid T D t) v := by
  have (t : ℝ≥0) (ω : Ω) : IsFiniteMeasure
      ((gaussianReal m v).map (· + (fun t ↦ -paid T D t).leftLim t)) := inferInstance
  exact views_agree hB hBc hD 0 0 measurable_const (Cg := 0) (fun _ ↦ norm_zero.le) m hv h
    (isZakaiSolution_view hB hBc hD m v)

/-- **The numbers.** The estimate is 100 with standard deviation 20 and the payouts add up to 10. At
the end of the year the cash exceeds 70 with probability `Φ(1)`. -/
theorem prob_covered (hB : IsBrownianFamily B ℱ P) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hT : 0 < T) {ζ ζm : ℝ≥0 → Ω → Measure ℝ} [∀ t ω, IsFiniteMeasure (ζ t ω)]
    [∀ t ω, IsFiniteMeasure (ζm t ω)]
    (h : IsZakaiSolution hB T (fun _ _ _ ↦ 0) (fun _ _ _ ↦ (0 : PiLp 2 fun _ : ι ↦ ℝ))
      (fun _ _ _ ↦ 0) (fun _ ↦ boundedVariationOn_neg_paid T (D := 10) (by norm_num))
      (gaussianReal 100 400) ζ ζm) :
    ∀ᵐ ω ∂P, ζ T ω (Ioi 70) = ENNReal.ofReal (Phi 1) := by
  filter_upwards [view_eq hB hBc (by norm_num) 100 (by norm_num) h] with ω hω
  rw [hω T le_rfl, paid_horizon hT, gaussianReal_Ioi_eq_ofReal_Phi (by norm_num)]
  have h20 : √((400 : ℝ≥0) : ℝ) = 20 := by
    rw [show (((400 : ℝ≥0) : ℝ)) = 20 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  rw [h20]; norm_num

end MathFinLib.Examples.AccumulatingPayouts
