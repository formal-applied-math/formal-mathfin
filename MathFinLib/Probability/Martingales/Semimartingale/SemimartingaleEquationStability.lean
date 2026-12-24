/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Martingales.Semimartingale.SemimartingaleEquation

/-!
# Stability of stochastic differential equations driven by semimartingales

Consider `X i = J i + ∑ k, ∫ F(X) i k₋ dZ k` with integrators `Z k`, for finitely many components
and drivers, and approximations `Xₙ` which solve the equation with `Jₙ`, `Fₙ` and `Zₙ` in the place
of `J`, `F` and `Z`. Suppose that all `Fₙ` are Lipschitz with one constant `Kₜ`, which may be random
and may grow with the time. Let `Jₙ → J` and `Fₙ(X) → F(X)`, the second only along the solution `X`,
uniformly on bounded intervals in probability, and let `Zₙ → Z` in the sense of Émery. Then
`Xₙ → X` uniformly on bounded intervals in probability, and in the sense of Émery if `Jₙ → J` in
that sense.

So the solution is a continuous function of the data. For the drivers uniform convergence would not
be enough. If adapted `Zₙ` with smooth paths tend to a Brownian motion `B` with `B₀ = 0`, uniformly
on bounded intervals, then the solutions of `X = 1 + ∫ X₋ dZₙ` are `exp (Zₙ - Zₙ 0)` and tend to
`exp B`, but the solution for `B` is `exp (B - t / 2)`.

Stability is due to Émery (1978) and Protter (1978), in the spaces `H^p`; the semimartingale
topology is Émery's (1979). Protter's book treats both in chapter V. The measure is finite and the
filtration complete. The limit is along an arbitrary filter of the index set, so parameters which
vary continuously are included.

## Proof

The difference `U = Xₙ - X` solves `U = N + ∑ k, ∫ H₋ dZ k` with `H = Fₙ(Xₙ) - Fₙ(X)`, which is at
most `K sup |U|`. The process `N` contains `∑ k, ∫ H₋ d(Zₙ k - Z k)`. This is small if `H` is
bounded, so the difference is stopped when `H` reaches a high level. The Gronwall lemma of
`SemimartingaleGronwall`, whose constants do not depend on `n`, shows that the stopped difference is
small. But then `H` has not reached the level, except on an event of small probability.

## Main results

* `IsSemimartingaleEquationSolution.tendstoUcp`: stability uniformly on bounded intervals in
  probability.
* `IsSemimartingaleEquationSolution.tendstoEmery`: stability in the sense of Émery.
* `TendstoEmery.stochInt_leftProcess`: `∫ Yₙ₋ dZₙ → ∫ Y₋ dZ` in the sense of Émery if `Yₙ → Y`
  uniformly on bounded intervals in probability and `Zₙ → Z` in the sense of Émery.
* `tendstoEmery_sumInt_leftProcess`: the same for finite sums of such integrals.
* `IsIntegralOperator.emerySup_le_of_abs_le`: the integral of a predictable `G` with `|G| ≤ c` is
  small in the sense of Émery if `c X` is.

## References

* [M. Émery, *Stabilité des solutions des équations différentielles stochastiques; application aux
  intégrales multiplicatives stochastiques*][Emery1978]
* [P. Protter, *H^p stability of solutions of stochastic differential equations*][Protter1978]
* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapter V

## Tags

stochastic differential equation, semimartingale, stability, semimartingale topology, Émery
convergence, Lipschitz coefficient, model error, MSC 60H10, MSC 60H05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology MeasureTheory.Filtration

variable {Ω ι κ α : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {l : Filter α}

/-! ### Convergence of integrands and integrators at once -/

/-- The integral of a predictable `G` with `|G| ≤ c` is small in the sense of Émery if `c X` is. -/
theorem IsIntegralOperator.emerySup_le_of_abs_le {I : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    {X : ℝ≥0 → Ω → ℝ} (hI : IsIntegralOperator 𝓕 P X I) {G : ℝ≥0 × Ω → ℝ}
    (hG : StronglyMeasurable[𝓕.predictable] G) {c : ℝ} (hc : 0 < c) (hGc : ∀ z, |G z| ≤ c)
    (T : ℝ≥0) {δ ε : ℝ≥0∞} (hδ : δ < ε) :
    emerySup 𝓕 P T ε (I G) ≤ emerySup 𝓕 P T δ (c • X) := by
  rw [emerySup_smul T δ hc.ne', Real.eNorm_of_nonneg hc.le]
  refine emerySup_le_iff.2 fun V hV ↦ ?_
  have hVm : StronglyMeasurable[𝓕.predictable] (Function.uncurry ⇑V) := V.isStronglyPredictable
  refine le_trans (measure_mono_ae ?_)
    (hI.measure_le_emerySup_of_abs_le (hVm.mul hG) hc (fun z ↦ ?_) T hδ)
  · filter_upwards [hI.simpleInt_ae_eq V hG (isLocallyBounded_of_bounded hGc)] with ω h hω
    exact (show ε ≤ _ from hω).trans_eq (iSup_congr fun t ↦ by rw [h])
  · rw [Pi.mul_apply, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hV z.1 z.2)).trans (hGc z)

/-- Up to the time at which `|S|` reaches `c`, the left limits of a càdlàg `Y` with `|Y| ≤ |S|` are
at most `c`. -/
private lemma abs_cutIoc_supReachTime_le {Y S : ℝ≥0 → Ω → ℝ} (hYc : ∀ ω, IsCadlag (Y · ω))
    (hSc : ∀ ω, IsRightContinuous (S · ω)) (hle : ∀ t ω, |Y t ω| ≤ |S t ω|) {c : ℝ} (hc : 0 ≤ c)
    (z : ℝ≥0 × Ω) : |cutIoc (supReachTime S (ENNReal.ofReal c)) (leftProcess Y) z| ≤ c := by
  refine (abs_cutIoc_le_max (fun ω t h0 ht ↦ ?_) z).trans_eq (max_eq_left hc)
  have := neBot_nhdsLT_of_pos h0
  refine le_of_tendsto (tendsto_leftProcess ((hYc ω).tendsto_nhdsLT t)).abs ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
  have h1 := mt (supReachTime_le_iff (t := s) (hSc ω)).2
    (not_le.2 ((WithTop.coe_lt_coe.2 hs).trans_le ht))
  have h2 := (enorm_le_supUpTo S le_rfl ω).trans_lt (not_le.1 h1)
  rw [Real.eNorm_eq_ofReal_abs] at h2
  exact (hle s ω).trans (ENNReal.ofReal_lt_ofReal_iff'.1 h2).1.le

section Joint

variable [IsFiniteMeasure P] [𝓕.IsComplete P]

/-- The integrals of the left limits of processes which tend to `0`, against integrators which
converge in the sense of Émery. -/
private lemma tendstoEmery_stochInt_leftProcess_zero {Z : ℝ≥0 → Ω → ℝ} {Zn Yn : α → ℝ≥0 → Ω → ℝ}
    (hZn : ∀ a, IsIntegrator 𝓕 P (Zn a)) (hZ : IsIntegrator 𝓕 P Z)
    (h : TendstoEmery 𝓕 P Zn l Z) (hYn : ∀ a, StronglyAdapted 𝓕 (Yn a))
    (hYnc : ∀ a ω, IsCadlag (Yn a · ω)) (hy : TendstoUcp P Yn l 0) :
    TendstoEmery 𝓕 P (fun a ↦ stochInt 𝓕 P (Zn a) (leftProcess (Yn a))) l 0 := by
  have hH (a : α) := stronglyMeasurable_leftProcess (hYn a) (hYnc a)
  have hHb (a : α) : IsLocallyBounded 𝓕 P _ := isLocallyBounded_leftProcess (hYn a) (hYnc a)
  refine tendstoEmery_of_eventually_le (fun T ε hε ↦ ?_) fun ε hε ↦ .of_forall fun a ↦ ?_
  · have hε3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by finiteness)
    obtain ⟨δ, hδ, hδε⟩ := exists_between hε
    have hδ2 := ENNReal.half_pos hδ.ne'
    -- a small multiple of the limit is small
    have h1 := hZ.tendstoEmery_smul (l := atTop) (b := 0) tendsto_one_div_add_atTop_nhds_zero_nat
    simp only [zero_smul] at h1
    have h2 := (h1 T (δ / 2) hδ2).1
    simp only [sub_zero] at h2
    obtain ⟨n, hn⟩ := (ENNReal.tendsto_nhds_zero.1 h2 _ hε3).exists
    set c : ℝ := 1 / ((n : ℝ) + 1) with hc
    have hc0 : 0 < c := by positivity
    have h3 := ((h.const_smul c) T (δ / 2) hδ2).1
    filter_upwards [ENNReal.tendsto_nhds_zero.1 h3 _ hε3,
      hy.eventually_le T (ENNReal.ofReal_pos.2 hc0) hε3] with a ha1 ha2
    have hr ω := (hYnc a ω).isRightContinuous
    have hσ := isStoppingTime_supReachTime (hYn a) hr (ENNReal.ofReal c)
    set σ := supReachTime (Yn a) (ENNReal.ofReal c)
    rw [sub_zero]
    calc emerySup 𝓕 P T ε (stochInt 𝓕 P (Zn a) (leftProcess (Yn a)))
        ≤ P {ω | σ ω ≤ T}
          + emerySup 𝓕 P T ε (stochInt 𝓕 P (Zn a) (cutIoc σ (leftProcess (Yn a)))) := by
          refine emerySup_le_add_of_agree ?_ T ε
          filter_upwards [(hZn a).isIntegralOperator_stochInt.stoppedProcess_ae_eq hσ (hH a)
            (hHb a)] with ω h4 t ht
          rw [h4, stoppedProcess_eq_of_le ht]
      _ ≤ ε / 3 + emerySup 𝓕 P T δ (c • Zn a) := by
          refine add_le_add (le_trans (measure_mono fun ω hω ↦ ?_) ha2)
            ((hZn a).isIntegralOperator_stochInt.emerySup_le_of_abs_le
              (stronglyMeasurable_cutIoc hσ (hH a)) hc0 (fun z ↦ ?_) T hδε)
          · rw [mem_ofPred_eq, sub_zero]
            exact (supReachTime_le_iff (hr ω)).1 hω
          · exact abs_cutIoc_supReachTime_le (hYnc a) hr (fun _ _ ↦ le_rfl) hc0.le z
      _ ≤ ε / 3 + (ε / 3 + ε / 3) := by
          gcongr
          have e : c • Zn a = (c • Zn a - c • Z) + c • Z := by abel
          rw [e]
          exact (emerySup_add_le T δ _ _).trans (add_le_add ha1 hn)
      _ = ε := by rw [← add_assoc, ENNReal.add_thirds]
  · refine (measure_eq_zero_iff_ae_notMem.2 ?_).trans_le zero_le
    filter_upwards [(hZn a).isIntegralOperator_stochInt.zero_ae_eq (hH a) (hHb a)] with ω h1
    simp [h1, hε.ne']

/-- **Joint convergence without a dominating process.** Let the measure be finite and the filtration
complete. If integrators `Zₙ` tend to an integrator `Z` in the sense of Émery, and adapted càdlàg
`Yₙ` tend to an adapted càdlàg `Y` uniformly on bounded intervals in probability, then
`∫ Yₙ₋ dZₙ → ∫ Y₋ dZ` in the sense of Émery. -/
theorem TendstoEmery.stochInt_leftProcess {Z Y : ℝ≥0 → Ω → ℝ} {Zn Yn : α → ℝ≥0 → Ω → ℝ}
    (hZn : ∀ a, IsIntegrator 𝓕 P (Zn a)) (hZ : IsIntegrator 𝓕 P Z)
    (h : TendstoEmery 𝓕 P Zn l Z) (hYn : ∀ a, StronglyAdapted 𝓕 (Yn a))
    (hYnc : ∀ a ω, IsCadlag (Yn a · ω)) (hY : StronglyAdapted 𝓕 Y) (hYc : ∀ ω, IsCadlag (Y · ω))
    (hy : TendstoUcp P Yn l Y) :
    TendstoEmery 𝓕 P (fun a ↦ stochInt 𝓕 P (Zn a) (leftProcess (Yn a))) l
      (stochInt 𝓕 P Z (leftProcess Y)) := by
  have hm := stronglyMeasurable_leftProcess hY hYc
  have hb : IsLocallyBounded 𝓕 P _ := isLocallyBounded_leftProcess hY hYc
  have h1 := tendstoEmery_stochInt_leftProcess_zero hZn hZ h (fun a ↦ (hYn a).sub hY)
    (fun a ω ↦ (hYnc a ω).sub (hYc ω)) (Yn := fun a ↦ Yn a - Y) (by simpa [TendstoUcp] using hy)
  refine ((h.stochInt_integrator hZn hZ hm hb).add h1).congr (fun a ↦ ?_) (.of_forall fun ω t ↦ ?_)
  · filter_upwards [(hZn a).isIntegralOperator_stochInt.add_smul 1 _ _ hm hb
      (stronglyMeasurable_leftProcess ((hYn a).sub hY) fun ω ↦ (hYnc a ω).sub (hYc ω))
      (isLocallyBounded_leftProcess ((hYn a).sub hY) fun ω ↦ (hYnc a ω).sub (hYc ω))] with ω h2 t
    rw [Pi.add_apply, Pi.add_apply, ← one_mul (stochInt 𝓕 P (Zn a) (leftProcess (Yn a - Y)) t ω),
      ← h2, one_smul, leftProcess_sub (hYnc a) hYc, add_sub_cancel]
  · simp

/-- The same for finitely many integrators. -/
theorem tendstoEmery_sumInt_leftProcess [Fintype κ] {Z Y : κ → ℝ≥0 → Ω → ℝ}
    {Zn Yn : α → κ → ℝ≥0 → Ω → ℝ} (hZn : ∀ a k, IsIntegrator 𝓕 P (Zn a k))
    (hZ : ∀ k, IsIntegrator 𝓕 P (Z k)) (h : ∀ k, TendstoEmery 𝓕 P (fun a ↦ Zn a k) l (Z k))
    (hYn : ∀ a k, StronglyAdapted 𝓕 (Yn a k)) (hYnc : ∀ a k ω, IsCadlag (Yn a k · ω))
    (hY : ∀ k, StronglyAdapted 𝓕 (Y k)) (hYc : ∀ k ω, IsCadlag (Y k · ω))
    (hy : ∀ k, TendstoUcp P (fun a ↦ Yn a k) l (Y k)) :
    TendstoEmery 𝓕 P (fun a ↦ sumInt 𝓕 P (Zn a) fun k ↦ leftProcess (Yn a k)) l
      (sumInt 𝓕 P Z fun k ↦ leftProcess (Y k)) :=
  tendstoEmery_finsetSum Finset.univ fun k _ ↦ (h k).stochInt_leftProcess (fun a ↦ hZn a k) (hZ k)
    (fun a ↦ hYn a k) (fun a ↦ hYnc a k) (hY k) (hYc k) (hy k)

end Joint

/-! ### Stability of the solution -/

section Stability

variable [Finite ι] [Fintype κ] [IsFiniteMeasure P] [𝓕.IsComplete P] {Z : κ → ℝ≥0 → Ω → ℝ}
  {Zn : α → κ → ℝ≥0 → Ω → ℝ} {J X : ι → ℝ≥0 → Ω → ℝ} {Jn Xn : α → ι → ℝ≥0 → Ω → ℝ}
  {F : (ι → ℝ≥0 → Ω → ℝ) → ι → κ → ℝ≥0 → Ω → ℝ}
  {Fn : α → (ι → ℝ≥0 → Ω → ℝ) → ι → κ → ℝ≥0 → Ω → ℝ} {K : ℝ≥0 → Ω → ℝ≥0}

/-- **Stability of the solution**, uniformly on bounded intervals in probability. Let the measure be
finite and the filtration complete, and let there be finitely many components and drivers.
* `X` solves the equation with integrators `Z k`, a family `J` and coefficients `F X i k` which are
  adapted and càdlàg along `X`. Nothing else is asked of `F`.
* `Xn a` solves the equation with integrators `Zn a k`, a family `Jn a` and a Lipschitz coefficient
  `Fn a`. All `Fn a` have the same Lipschitz constant `K`.
* Along the filter `l`, `Jn a i → J i` and `Fn a X i k → F X i k` uniformly on bounded intervals in
  probability, and `Zn a k → Z k` in the sense of Émery.
Then `Xn a i → X i` uniformly on bounded intervals in probability. -/
theorem IsSemimartingaleEquationSolution.tendstoUcp (hZ : ∀ k, IsIntegrator 𝓕 P (Z k))
    (hZn : ∀ a k, IsIntegrator 𝓕 P (Zn a k)) (hF : ∀ a, IsFunctionalLipschitz 𝓕 P K (Fn a))
    (hX : IsSemimartingaleEquationSolution 𝓕 P Z J F X)
    (hXn : ∀ a, IsSemimartingaleEquationSolution 𝓕 P (Zn a) (Jn a) (Fn a) (Xn a))
    (hFX : ∀ i k, StronglyAdapted 𝓕 (F X i k)) (hFXc : ∀ i k ω, IsCadlag (F X i k · ω))
    (hJl : ∀ i, TendstoUcp P (fun a ↦ Jn a i) l (J i))
    (hZl : ∀ k, TendstoEmery 𝓕 P (fun a ↦ Zn a k) l (Z k))
    (hFl : ∀ i k, TendstoUcp P (fun a ↦ Fn a X i k) l (F X i k)) (i : ι) :
    TendstoUcp P (fun a ↦ Xn a i) l (X i) := by
  classical
  have := Fintype.ofFinite ι
  rcases l.eq_or_neBot with rfl | hl
  · exact fun _ _ _ ↦ tendsto_bot
  obtain ⟨a₀, -⟩ := hl.nonempty_of_mem univ_mem
  -- the difference of the solutions and of the coefficients
  let U (a : α) (i : ι) : ℝ≥0 → Ω → ℝ := Xn a i - X i
  let H (a : α) (i : ι) (k : κ) : ℝ≥0 → Ω → ℝ := Fn a (Xn a) i k - Fn a X i k
  let A (a : α) (i : ι) : ℝ≥0 → Ω → ℝ :=
    U a i - sumInt 𝓕 P (Zn a) fun k ↦ leftProcess (H a i k)
  have hU a i : StronglyAdapted 𝓕 (U a i) := ((hXn a).adapted i).sub (hX.adapted i)
  have hUc a i ω : IsCadlag (U a i · ω) := ((hXn a).cadlag i ω).sub (hX.cadlag i ω)
  have hG1 a i k := (hF a).adapted (Xn a) (hXn a).adapted (hXn a).cadlag i k
  have hG1c a i k ω := (hF a).cadlag (Xn a) (hXn a).adapted (hXn a).cadlag i k ω
  have hG2 a i k := (hF a).adapted X hX.adapted hX.cadlag i k
  have hG2c a i k ω := (hF a).cadlag X hX.adapted hX.cadlag i k ω
  have hH a i k : StronglyAdapted 𝓕 (H a i k) := (hG1 a i k).sub (hG2 a i k)
  have hHc a i k ω : IsCadlag (H a i k · ω) := (hG1c a i k ω).sub (hG2c a i k ω)
  have hHp a i k := stronglyMeasurable_leftProcess (hH a i k) (hHc a i k)
  have hHb a i k : IsLocallyBounded 𝓕 P (leftProcess (H a i k)) :=
    isLocallyBounded_leftProcess (hH a i k) (hHc a i k)
  -- the sum of the differences of the coefficients
  let S (a : α) : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∑ p : ι × κ, |H a p.1 p.2 t ω|
  have hS a : StronglyAdapted 𝓕 (S a) := fun t ↦
    Finset.stronglyMeasurable_fun_sum _ fun p _ ↦ (hH a p.1 p.2 t).norm
  have hSc a ω : IsCadlag (S a · ω) := by
    have hs (s : Finset (ι × κ)) : IsCadlag fun t ↦ ∑ p ∈ s, |H a p.1 p.2 t ω| := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert p s hp ih =>
        simp only [Finset.sum_insert hp]
        exact ((hHc a p.1 p.2 ω).continuous_comp continuous_abs).add ih
    exact hs Finset.univ
  have hHS a i k t ω : |H a i k t ω| ≤ |S a t ω| :=
    (Finset.single_le_sum (f := fun p : ι × κ ↦ |H a p.1 p.2 t ω|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ (i, k))).trans (le_abs_self _)
  have hA i : TendstoUcp P (fun a ↦ A a i) l 0 := by
    refine (((hJl i).add (tendstoEmery_sumInt_leftProcess hZn hZ hZl (fun a ↦ hG2 a i)
      (fun a ↦ hG2c a i) (hFX i) (hFXc i) (hFl i)).tendstoUcp).add
      (tendstoUcp_const (-X i))).congr (fun a ↦ ?_) ?_
    · filter_upwards [(hXn a).eq i, sumInt_leftProcess_sub_ae_eq (hZn a) (hG1 a i) (hG1c a i)
        (hG2 a i) (hG2c a i)] with ω h1 h2 t
      simp only [U, A, H, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, h1 t, h2 t]
      ring
    · filter_upwards [hX.eq i] with ω h1 t
      simp [h1 t]
  have hI a i := isIntegrator_sumInt (hZn a) (hHp a i) (hHb a i)
  have hAa a i : StronglyAdapted 𝓕 (A a i) := (hU a i).sub (hI a i).adapted
  have hAc a i ω : IsCadlag (A a i · ω) := (hUc a i ω).sub ((hI a i).cadlag ω)
  have hD a k : IsIntegrator 𝓕 P (Zn a k - Z k) := by
    simpa [sub_eq_add_neg] using (hZn a k).add ((hZ k).const_smul (-1))
  refine tendstoUcp_of_eventually_le fun T ε hε ↦ ?_
  obtain ⟨ρ, hρ, hρK⟩ := exists_isPreLocalizingSequence_forall_le P (hF a₀).measurable_const
    (hF a₀).monotone_const
  have hε2 := ENNReal.half_pos hε.ne'
  obtain ⟨n, hn⟩ := exists_nat_forall_measure_le (P := P)
    (f := fun ω ↦ (Fintype.card (ι × κ) : ℝ≥0∞) * K T ω)
    ((((hF a₀).measurable_const T).mono (𝓕.le T) le_rfl).coe_nnreal_ennreal.const_mul _)
    (fun _ ↦ by finiteness) hε2
  set c : ℝ := n + 1
  have hc : 0 < c := by positivity
  have hcn : (n : ℝ≥0∞) ≤ ENNReal.ofReal c := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by simp [c])
  set ε' : ℝ≥0∞ := min 1 (ε / 2 / (Fintype.card ι + 1)) with hε'
  have hε'0 : 0 < ε' := lt_min one_pos (ENNReal.div_pos hε2.ne' (by finiteness))
  obtain ⟨δ, hδ, hgr⟩ := exists_forall_measure_supUpTo_le_of_eq_add (ι := ι) hZ hρ (fun n ↦ n) T
    hε'0
  -- stop when the difference of the coefficients reaches `c`
  let σ (a : α) : Ω → WithTop ℝ≥0 := supReachTime (S a) (ENNReal.ofReal c)
  have hσ a : IsStoppingTime 𝓕 (σ a) :=
    isStoppingTime_supReachTime (hS a) (fun ω ↦ (hSc a ω).isRightContinuous) _
  let G (a : α) (i : ι) (k : κ) : ℝ≥0 × Ω → ℝ := cutIoc (σ a) (leftProcess (H a i k))
  have hGp a i k : StronglyMeasurable[𝓕.predictable] (G a i k) :=
    stronglyMeasurable_cutIoc (hσ a) (hHp a i k)
  have hGc a i k z : |G a i k z| ≤ c := abs_cutIoc_supReachTime_le (hHc a i k)
    (fun ω ↦ (hSc a ω).isRightContinuous) (hHS a i k) hc.le z
  have hGb a i k : IsLocallyBounded 𝓕 P (G a i k) := isLocallyBounded_of_bounded (hGc a i k)
  let N (a : α) (i : ι) : ℝ≥0 → Ω → ℝ :=
    stoppedProcess (A a i) (σ a) + sumInt 𝓕 P (fun k ↦ Zn a k - Z k) (G a i)
  have hN i : TendstoUcp P (fun a ↦ N a i) l 0 := by
    have h1 : TendstoUcp P (fun a ↦ stoppedProcess (A a i) (σ a)) l 0 :=
      (hA i).of_le fun T a ↦ .of_forall fun ω ↦ by
        simpa only [sub_zero] using supUpTo_stoppedProcess_le T (A a i) (σ a) ω
    have h2 : TendstoEmery 𝓕 P (fun a ↦ sumInt 𝓕 P (fun k ↦ Zn a k - Z k) (G a i)) l
        (∑ _ : κ, 0) := tendstoEmery_finsetSum Finset.univ fun k _ ↦
      (tendstoEmery_iff_sub.1 (hZl k)).stochInt_zero (fun a ↦ hD a k) (fun a ↦ hGp a i k)
        (isLocallyBounded_of_bounded (c := c) (H := fun _ ↦ c) fun _ ↦ (abs_of_pos hc).le)
        fun a ↦ hGc a i k
    simpa using h1.add h2.tendstoUcp
  filter_upwards [eventually_all.2 fun i ↦ (hN i).eventually_le T hδ hδ] with a ha
  have hI' i := isIntegrator_sumInt (hD a) (hGp a i) (hGb a i)
  have key (i : ι) : P {ω | ε' ≤ supUpTo T (stoppedProcess (U a i) (σ a)) ω} ≤ ε' := by
    refine hgr (fun i ↦ stoppedProcess (U a i) (σ a)) (N a) (G a) (fun i ↦ ?_) (fun i ω ↦ ?_)
      (fun i ↦ ?_) (fun i ω ↦ ?_) (hGp a) (hGb a) (fun i k ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) i
    · exact stronglyAdapted_stoppedProcess (hU a i) (fun ω ↦ (hUc a i ω).isRightContinuous) (hσ a)
    · exact (hUc a i ω).stoppedProcess _
    · exact (stronglyAdapted_stoppedProcess (hAa a i) (fun ω ↦ (hAc a i ω).isRightContinuous)
        (hσ a)).add (hI' i).adapted
    · exact ((hAc a i ω).stoppedProcess _).add ((hI' i).cadlag ω)
    · filter_upwards [(hF a).enorm_leftProcess_sub_le (hXn a).adapted (hXn a).cadlag hX.adapted
        hX.cadlag i k] with ω h n t h0 ht
      rcases le_or_gt (t : WithTop ℝ≥0) (σ a ω) with h1 | h1
      · rw [show G a i k (t, ω) = leftProcess (H a i k) (t, ω) from cutIoc_of_le h0 h1]
        refine (h n t h0 fun s hs ↦ hρK n ω s ((WithTop.coe_lt_coe.2 hs).trans_le ht)).trans ?_
        gcongr
        refine supBefore_le_iff.2 fun j s hs ↦ ?_
        rw [← stoppedProcess_eq_of_le (u := Xn a j - X j) (hs.le.trans h1)]
        exact enorm_le_supBefore (fun i ↦ stoppedProcess (U a i) (σ a)) j hs
      · rw [show G a i k (t, ω) = 0 from cutIoc_of_lt h1, eNorm_zero]
        exact zero_le
    · have hop k := (hZn a k).isIntegralOperator_stochInt
      filter_upwards [ae_all_iff.2 fun k ↦ (hop k).stoppedProcess_ae_eq (hσ a) (hHp a i k)
        (hHb a i k), ae_all_iff.2 fun k ↦ (hZn a k).stochInt_sub_ae_eq (hZ k) (hGp a i k)
          (hGb a i k)] with ω h1 h2 t
      have h3 : sumInt 𝓕 P (fun k ↦ Zn a k - Z k) (G a i) t ω + sumInt 𝓕 P Z (G a i) t ω
          = stoppedProcess (sumInt 𝓕 P (Zn a) fun k ↦ leftProcess (H a i k)) (σ a) t ω := by
        simp only [sumInt, Finset.sum_apply, stoppedProcess, ← Finset.sum_add_distrib, h2,
          sub_add_cancel]
        exact Finset.sum_congr rfl fun k _ ↦ h1 k t
      simp only [N, Pi.add_apply]
      rw [add_assoc, h3]
      simp only [stoppedProcess, A, Pi.sub_apply, sub_add_cancel]
    · simpa only [sub_zero] using ha i
  have hsub : {ω | ε ≤ supUpTo T (U a i) ω} ≤ᵐ[P]
      ({ω | ENNReal.ofReal c ≤ Fintype.card (ι × κ) * (K T ω : ℝ≥0∞)} ∪
        ⋃ j, {ω | ε' ≤ supUpTo T (stoppedProcess (U a j) (σ a)) ω} : Set Ω) := by
    filter_upwards [(hF a).le (Xn a) X (hXn a).adapted (hXn a).cadlag hX.adapted hX.cadlag]
      with ω h1 (h2 : ε ≤ _)
    by_contra h3
    obtain ⟨h4, h5⟩ := not_or.1 h3
    have h5' (j : ι) : supUpTo T (stoppedProcess (U a j) (σ a)) ω < ε' :=
      not_le.1 fun h ↦ h5 (mem_iUnion.2 ⟨j, h⟩)
    -- up to `σ` the process is not stopped
    have h6 (j : ι) (s : ℝ≥0) (hs : s ≤ T) (hs' : (s : WithTop ℝ≥0) ≤ σ a ω) :
        supUpTo s (U a j) ω < ε' := by
      refine (supUpTo_le_iff.2 fun t ht ↦ ?_).trans_lt (h5' j)
      rw [← stoppedProcess_eq_of_le (u := U a j) ((WithTop.coe_le_coe.2 ht).trans hs')]
      exact enorm_le_supUpTo _ (ht.trans hs) ω
    rcases le_or_gt (σ a ω) T with h7 | h7
    · obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 (h7.trans_lt (WithTop.coe_lt_top T)).ne
      have hsT : s ≤ T := WithTop.coe_le_coe.1 (hs.trans_le h7)
      have h8 := (supReachTime_le_iff (hSc a ω).isRightContinuous).1 hs.symm.le
      refine h4 (h8.trans (supUpTo_le_iff.2 fun t ht ↦ ?_))
      calc ‖S a t ω‖ₑ ≤ ∑ p : ι × κ, ‖|H a p.1 p.2 t ω|‖ₑ := eNorm_sum_le _ _
        _ ≤ ∑ _ : ι × κ, (K T ω : ℝ≥0∞) := Finset.sum_le_sum fun p _ ↦ by
            rw [← Real.norm_eq_abs, eNorm_norm]
            refine (h1 t p.1 p.2).trans ((mul_le_mul' (ENNReal.coe_le_coe.2
              ((hF a₀).monotone_const ω (ht.trans hsT))) (iSup_le fun j ↦ ?_)).trans_eq
                (mul_one _))
            exact (supUpTo_mono ht _ ω).trans ((h6 j s hsT hs.le).le.trans (min_le_left _ _))
        _ = Fintype.card (ι × κ) * (K T ω : ℝ≥0∞) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    · refine (h2.trans_lt (h6 i T le_rfl h7.le)).not_ge ((min_le_right _ _).trans ?_)
      exact (ENNReal.div_le_of_le_mul (le_mul_of_one_le_right zero_le le_add_self)).trans
        ENNReal.half_le_self
  refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add (hn _ hcn) ((measure_iUnion_fintype_le _ _).trans
    ((Finset.sum_le_sum fun j _ ↦ key j).trans (?_ : _ ≤ ε / 2)))).trans_eq (ENNReal.add_halves ε)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact (mul_le_mul' le_self_add (min_le_right _ _)).trans ENNReal.mul_div_le

/-- **Stability of the solution in the sense of Émery.** Under the hypotheses of
`IsSemimartingaleEquationSolution.tendstoUcp`, if `Jn a i → J i` in the sense of Émery, then also
`Xn a i → X i` in the sense of Émery. Neither `J i` nor `X i` has to be an integrator. -/
theorem IsSemimartingaleEquationSolution.tendstoEmery (hZ : ∀ k, IsIntegrator 𝓕 P (Z k))
    (hZn : ∀ a k, IsIntegrator 𝓕 P (Zn a k)) (hF : ∀ a, IsFunctionalLipschitz 𝓕 P K (Fn a))
    (hX : IsSemimartingaleEquationSolution 𝓕 P Z J F X)
    (hXn : ∀ a, IsSemimartingaleEquationSolution 𝓕 P (Zn a) (Jn a) (Fn a) (Xn a))
    (hFX : ∀ i k, StronglyAdapted 𝓕 (F X i k)) (hFXc : ∀ i k ω, IsCadlag (F X i k · ω))
    (hJl : ∀ i, TendstoEmery 𝓕 P (fun a ↦ Jn a i) l (J i))
    (hZl : ∀ k, TendstoEmery 𝓕 P (fun a ↦ Zn a k) l (Z k))
    (hFl : ∀ i k, TendstoUcp P (fun a ↦ Fn a X i k) l (F X i k)) (i : ι) :
    TendstoEmery 𝓕 P (fun a ↦ Xn a i) l (X i) := by
  have hU := hX.tendstoUcp hZ hZn hF hXn hFX hFXc (fun i ↦ (hJl i).tendstoUcp) hZl hFl
  have h1 k : TendstoUcp P (fun a ↦ Fn a (Xn a) i k) l (F X i k) := by
    simpa using (tendstoUcp_sub_of_isFunctionalLipschitz hF (fun a ↦ (hXn a).adapted)
      (fun a ↦ (hXn a).cadlag) hX.adapted hX.cadlag hU i k).add (hFl i k)
  refine ((hJl i).add (tendstoEmery_sumInt_leftProcess hZn hZ hZl
    (fun a ↦ (hF a).adapted _ (hXn a).adapted (hXn a).cadlag i)
    (fun a ↦ (hF a).cadlag _ (hXn a).adapted (hXn a).cadlag i) (hFX i) (hFXc i) h1)).congr
      (fun a ↦ ?_) ?_
  · exact ((hXn a).eq i).mono fun _ h t ↦ (h t).symm
  · exact (hX.eq i).mono fun _ h t ↦ (h t).symm

end Stability

end MathFinLib
