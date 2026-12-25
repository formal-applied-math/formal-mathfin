/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.ConvexCombinationLimit
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Moments.Basic

/-!
# Maximal limits in probability of convex sets

Let `𝒞` be a convex set of random variables with a common lower bound, bounded in probability. In
the proof of the fundamental theorem of asset pricing `𝒞` is the set of final values of the
strategies whose losses are at most `1`, and one looks for a sequence in `𝒞` whose limit `ξ` cannot
be improved and is above a given random variable `f`. Such a limit exists, in a strong sense: a
sequence `g k` of elements of `𝒞` which is asymptotically above `ξ` has to converge to `ξ`.

**The proof.** Among the sequences in `𝒞` whose elements are asymptotically above `f`, take one for
which `∫ exp (-g)` is asymptotically least. This functional is strictly convex, so the sequence is
Cauchy in probability, and its limit is `ξ`. A sequence which is asymptotically above `ξ` is also
one above `f`, so its functional is asymptotically at least that of `ξ`, and this leaves no room for
a gain over `ξ`. No subsequence principle for convex combinations is used.

## Main definitions

* `IsAsymptoticallyMaximal`: sequences in `𝒞` asymptotically above `ξ` tend to `ξ`.

## Main results

* `exists_isAsymptoticallyMaximal`: maximal limits above a given limit exist.
* `IsAsymptoticallyMaximal.ae_eq_of_le`: no limit in probability of elements of `𝒞` improves an
  asymptotically maximal `ξ`.
* `isAsymptoticallyMaximal_iff`: conversely, a `ξ` which no limit improves is asymptotically
  maximal.
* `exists_seq_le_add_of_forall_exists_le`: minimising sequences under an asymptotic constraint.
* `tendstoInMeasure_min_of_eventually_measure_le`: `min f (c n) → f` in measure if `c n` is
  asymptotically at least `f`.

## References

* [C. Cuchiero and J. Teichmann, *A convergence result for the Emery topology and a variant of
  the proof of the fundamental theorem of asset pricing*][CuchieroTeichmann2015], Section 3 (maximal
  elements)
* [F. Delbaen and W. Schachermayer, *A general version of the fundamental theorem of asset
  pricing*][DelbaenSchachermayer1994], Section 4

## Tags

maximal element, convergence in probability, bounded in probability, convex set, JEL G13,
MSC 46E30, MSC 60A10
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝒞 : Set (Ω → ℝ)} {ξ f : Ω → ℝ}

/-- `ξ` is **asymptotically maximal** for `𝒞`: a sequence in `𝒞` with minorants which tend to `ξ` in
probability tends to `ξ` in probability itself. -/
def IsAsymptoticallyMaximal (P : Measure Ω) (𝒞 : Set (Ω → ℝ)) (ξ : Ω → ℝ) : Prop :=
  ∀ g q : ℕ → Ω → ℝ, (∀ k, g k ∈ 𝒞) → (∀ k, q k ≤ᵐ[P] g k) →
    TendstoInMeasure P q atTop ξ → TendstoInMeasure P g atTop ξ

/-! ### Two functionals on random variables -/

/-- How far `g` falls short of `f`, cut off at `1`. -/
private noncomputable def gap (f g : Ω → ℝ) (ω : Ω) : ℝ := min (max (f ω - g ω) 0) 1

private lemma gap_nonneg (f g : Ω → ℝ) (ω : Ω) : 0 ≤ gap f g ω :=
  le_min (le_max_right _ _) zero_le_one

private lemma gap_le_one (f g : Ω → ℝ) (ω : Ω) : gap f g ω ≤ 1 := min_le_right _ _

private lemma aestronglyMeasurable_gap {f g : Ω → ℝ} (hf : AEStronglyMeasurable f P)
    (hg : AEStronglyMeasurable g P) : AEStronglyMeasurable (gap f g) P :=
  (((hf.aemeasurable.sub hg.aemeasurable).max aemeasurable_const).min
    aemeasurable_const).aestronglyMeasurable

private lemma integrable_gap [IsFiniteMeasure P] {f g : Ω → ℝ} (hf : AEStronglyMeasurable f P)
    (hg : AEStronglyMeasurable g P) : Integrable (gap f g) P :=
  .of_bound (aestronglyMeasurable_gap hf hg) 1 (.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (gap_nonneg f g ω)]
    exact gap_le_one f g ω)

private lemma tendsto_integral_gap [IsFiniteMeasure P] {f ξ : Ω → ℝ} {X : ℕ → Ω → ℝ}
    (hf : AEStronglyMeasurable f P) (hX : ∀ n, AEStronglyMeasurable (X n) P)
    (h : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 (ξ ω))) :
    Tendsto (fun n ↦ ∫ ω, gap f (X n) ω ∂P) atTop (𝓝 (∫ ω, gap f ξ ω ∂P)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
    (fun n ↦ aestronglyMeasurable_gap hf (hX n)) (integrable_const _)
    (fun n ↦ .of_forall fun ω ↦ ?_) ?_
  · rw [Real.norm_of_nonneg (gap_nonneg _ _ _)]
    exact gap_le_one _ _ _
  · filter_upwards [h] with ω hω
    exact ((tendsto_const_nhds.sub hω).max tendsto_const_nhds).min tendsto_const_nhds

/-! ### A minimising sequence under an asymptotic constraint -/

/-- **Minimising sequences under an asymptotic constraint.** Let `J` be bounded on `𝒞`, and let `d`
have elements of `𝒞` at which it is at most `δ`, for each `δ > 0`. For positive numbers `ε n` there
are a number `M` and elements `X n` of `𝒞` with `d (X n) ≤ ε n` and `J (X n) ≤ M + ε n`, while `J`
is asymptotically at least `M` where `d` is small. So if `ε n → 0`, then `X` has asymptotically the
least values of `J` among the sequences in `𝒞` along which `d` tends to `0`. -/
theorem exists_seq_le_add_of_forall_exists_le {α : Type*} {𝒞 : Set α} {d J : α → ℝ}
    (hJ : BddBelow (J '' 𝒞)) (hJ' : BddAbove (J '' 𝒞)) (hne : ∀ δ > 0, ∃ h ∈ 𝒞, d h ≤ δ)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) :
    ∃ (X : ℕ → α) (M : ℝ), (∀ n, X n ∈ 𝒞 ∧ d (X n) ≤ ε n) ∧ (∀ n, J (X n) ≤ M + ε n) ∧
      ∀ η > 0, ∃ δ > 0, ∀ h ∈ 𝒞, d h ≤ δ → M - η ≤ J h := by
  set A : ℕ → Set α := fun n ↦ {h | h ∈ 𝒞 ∧ d h ≤ ε n} with hA
  have hne' (n : ℕ) : (J '' A n).Nonempty :=
    let ⟨h, h1, h2⟩ := hne (ε n) (hε n)
    ⟨J h, h, ⟨h1, h2⟩, rfl⟩
  have hsub (n : ℕ) : J '' A n ⊆ J '' 𝒞 := image_mono fun _ h ↦ h.1
  have hle (n : ℕ) {h : α} (hh : h ∈ A n) : sInf (J '' A n) ≤ J h :=
    csInf_le (hJ.mono (hsub n)) ⟨h, hh, rfl⟩
  obtain ⟨B, hB⟩ := hJ'
  have hbdd : BddAbove (range fun n ↦ sInf (J '' A n)) := ⟨B, by
    rintro _ ⟨n, rfl⟩
    obtain ⟨y, hy⟩ := hne' n
    exact (csInf_le (hJ.mono (hsub n)) hy).trans (hB (hsub n hy))⟩
  have hX (n : ℕ) : ∃ h ∈ A n, J h ≤ sInf (J '' A n) + ε n := by
    obtain ⟨_, ⟨h, hh, rfl⟩, h1⟩ := exists_lt_of_csInf_lt (hne' n)
      (lt_add_of_pos_right (sInf (J '' A n)) (hε n))
    exact ⟨h, hh, h1.le⟩
  choose X hXA hXJ using hX
  refine ⟨X, ⨆ n, sInf (J '' A n), hXA, fun n ↦ (hXJ n).trans (by
    gcongr
    exact le_ciSup hbdd n), fun η hη ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ n, sInf (J '' A n)) hη)
  exact ⟨ε n, hε n, fun h h1 h2 ↦ hn.le.trans (hle n ⟨h1, h2⟩)⟩

/-! ### Minima with the limit -/

/-- If `c n` is asymptotically at least `f` in measure, then `min f (c n) → f` in measure. -/
theorem tendstoInMeasure_min_of_eventually_measure_le {κ : Type*} {l : Filter κ} {c : κ → Ω → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l, P {ω | ε ≤ f ω - c n ω} ≤ ENNReal.ofReal ε) :
    TendstoInMeasure P (fun n ω ↦ min (f ω) (c n ω)) l f := by
  refine tendstoInMeasure_iff_dist.2 fun ε hε ↦ ENNReal.tendsto_nhds_zero.2 fun δ hδ ↦ ?_
  obtain ⟨r, hr, hr0, hrδ⟩ := ENNReal.lt_iff_exists_real_btwn.1 hδ
  have hr' : 0 < min ε r := lt_min hε (ENNReal.ofReal_pos.1 hr0)
  filter_upwards [h _ hr'] with n hn
  refine (measure_mono fun ω hω ↦ ?_).trans
    (hn.trans ((ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans hrδ.le))
  simp only [mem_ofPred_eq, Real.dist_eq] at hω ⊢
  rcases le_total (f ω) (c n ω) with h1 | h1
  · rw [min_eq_left h1, sub_self, abs_zero] at hω
    exact absurd hω hε.not_ge
  · rw [min_eq_right h1, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h1)] at hω
    exact (min_le_left _ _).trans hω

/-! ### Maximal limits -/

/-- An asymptotically maximal `ξ` is **not improved by a limit**: a limit in probability of elements
of `𝒞` which is above `ξ` is `ξ`. -/
theorem IsAsymptoticallyMaximal.ae_eq_of_le (h : IsAsymptoticallyMaximal P 𝒞 ξ) {g : ℕ → Ω → ℝ}
    {η : Ω → ℝ} (hg : ∀ n, g n ∈ 𝒞) (hlim : TendstoInMeasure P g atTop η) (hle : ξ ≤ᵐ[P] η) :
    η =ᵐ[P] ξ := by
  refine tendstoInMeasure_ae_unique hlim (h g (fun n ω ↦ g n ω - (η ω - ξ ω)) hg (fun n ↦ ?_) ?_)
  · filter_upwards [hle] with ω hω using sub_le_self _ (sub_nonneg.2 hω)
  · refine tendstoInMeasure_iff_dist.2 fun ε hε ↦ ?_
    refine (tendstoInMeasure_iff_dist.1 hlim ε hε).congr fun n ↦ ?_
    simp only [Real.dist_eq, sub_sub, sub_add_cancel]

/-- **Existence of a maximal limit.** Let `𝒞` be a convex set of random variables with a common
lower bound, bounded in probability, for a finite measure. If `𝒞` has an element above `u n` for
each `n`, and `u n → f` in probability, then some sequence in `𝒞` tends in probability to a random
variable `ξ ≥ f` which is asymptotically maximal for `𝒞`. -/
theorem exists_isAsymptoticallyMaximal [IsFiniteMeasure P] (hconv : Convex ℝ 𝒞)
    (hm : ∀ g ∈ 𝒞, AEStronglyMeasurable g P) {c : ℝ} (hc : ∀ g ∈ 𝒞, ∀ᵐ ω ∂P, c ≤ g ω)
    (hb : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ, ∀ g ∈ 𝒞, P {ω | R ≤ g ω} ≤ ε)
    {u g : ℕ → Ω → ℝ} (hum : ∀ n, AEStronglyMeasurable (u n) P) (hg : ∀ n, g n ∈ 𝒞)
    (hu : ∀ n, u n ≤ᵐ[P] g n) (hlim : TendstoInMeasure P u atTop f) :
    ∃ (X : ℕ → Ω → ℝ) (ξ : Ω → ℝ), (∀ n, X n ∈ 𝒞) ∧ TendstoInMeasure P X atTop ξ ∧ f ≤ᵐ[P] ξ ∧
      IsAsymptoticallyMaximal P 𝒞 ξ := by
  have hf : AEStronglyMeasurable f P := hlim.aestronglyMeasurable hum
  -- the functional is finite, and continuous along sequences which converge almost surely
  have hexp {h : Ω → ℝ} (hh : AEStronglyMeasurable h P) (hch : ∀ᵐ ω ∂P, c ≤ h ω) :
      Integrable (fun ω ↦ Real.exp (-h ω)) P := by
    simpa only [Pi.neg_apply, one_mul] using
      ProbabilityTheory.integrable_exp_mul_of_le (μ := P) (X := -h) 1 (-c) zero_le_one
        hh.aemeasurable.neg (hch.mono fun ω h1 ↦ neg_le_neg h1)
  have hexplim {X : ℕ → Ω → ℝ} {ξ : Ω → ℝ} (hX : ∀ n, AEStronglyMeasurable (X n) P)
      (hcX : ∀ n, ∀ᵐ ω ∂P, c ≤ X n ω) (h : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 (ξ ω))) :
      Tendsto (fun n ↦ ∫ ω, Real.exp (-X n ω) ∂P) atTop (𝓝 (∫ ω, Real.exp (-ξ ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Real.exp (-c))
      (fun n ↦ (hexp (hX n) (hcX n)).1) (integrable_const _) (fun n ↦ ?_) ?_
    · filter_upwards [hcX n] with ω hω
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.2 (neg_le_neg hω)
    · filter_upwards [h] with ω hω using (Real.continuous_exp.tendsto _).comp hω.neg
  have hI {h : Ω → ℝ} (hh : h ∈ 𝒞) : Integrable (fun ω ↦ Real.exp (-h ω)) P :=
    hexp (hm h hh) (hc h hh)
  -- the constraint can be met
  have hne : ∀ δ > 0, ∃ h ∈ 𝒞, ∫ ω, gap f h ω ∂P ≤ δ := by
    intro δ hδ
    obtain ⟨φ, -, hφ⟩ := hlim.exists_seq_tendsto_ae
    have h1 := tendsto_integral_gap hf (fun n ↦ hum (φ n)) hφ
    have h0 : ∫ ω, gap f f ω ∂P = 0 := by simp [gap]
    rw [h0] at h1
    obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds hδ)).exists
    refine ⟨g (φ n), hg _, (integral_mono_ae (integrable_gap hf (hm _ (hg _)))
      (integrable_gap hf (hum _)) ?_).trans hn.le⟩
    filter_upwards [hu (φ n)] with ω hω
    exact min_le_min (max_le_max (sub_le_sub_left hω _) le_rfl) le_rfl
  obtain ⟨X, M, hX, hXJ, hM⟩ := exists_seq_le_add_of_forall_exists_le (𝒞 := 𝒞)
    (d := fun h ↦ ∫ ω, gap f h ω ∂P) (J := fun h ↦ ∫ ω, Real.exp (-h ω) ∂P)
    ⟨0, forall_mem_image.2 fun h _ ↦ integral_nonneg fun ω ↦ (Real.exp_pos _).le⟩
    ⟨∫ _, Real.exp (-c) ∂P, forall_mem_image.2 fun h hh ↦
      integral_mono_ae (hI hh) (integrable_const _) (by
        filter_upwards [hc h hh] with ω hω
        exact Real.exp_le_exp.2 (neg_le_neg hω))⟩ hne
    (ε := fun n ↦ (1 / 2) ^ n) fun n ↦ by positivity
  -- strict convexity: `exp (-X n / 2)` is a Cauchy sequence in `L²`
  set a : ℕ → Ω → ℝ := fun n ω ↦ Real.exp (-X n ω / 2) with ha
  have haa (k : ℕ) (ω : Ω) : a k ω ^ 2 = Real.exp (-X k ω) := by
    rw [ha, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have ham (n : ℕ) : AEStronglyMeasurable (a n) P :=
    Real.continuous_exp.comp_aestronglyMeasurable ((hm _ (hX n).1).neg.mul_const _)
  have haL (n : ℕ) : MemLp (a n) 2 P :=
    (memLp_two_iff_integrable_sq (ham n)).2
      ((hI (hX n).1).congr (.of_forall fun ω ↦ (haa n ω).symm))
  have hpow : Tendsto (fun n : ℕ ↦ ((1 : ℝ) / 2) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hcau : CauchySeq fun n ↦ (haL n).toLp (a n) := by
    refine Metric.cauchySeq_iff.2 fun ρ hρ ↦ ?_
    set ε := (ρ / 2) ^ 2 with hεdef
    have hε : 0 < ε := by positivity
    obtain ⟨δ, hδ, hδM⟩ := hM (ε / 4) (by positivity)
    obtain ⟨N, hN⟩ := (hpow.eventually (gt_mem_nhds (lt_min (half_pos hδ)
      (by positivity : 0 < ε / 4)))).exists_forall_of_atTop
    refine ⟨N, fun k hk l hl ↦ ?_⟩
    have hn : ‖(haL k).toLp (a k) - (haL l).toLp (a l)‖ ^ 2 = ∫ ω, (a k ω - a l ω) ^ 2 ∂P := by
      rw [← MemLp.toLp_sub, ← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp ((haL k).sub (haL l))] with ω hω
      rw [hω]
      simp [sq]
    rw [dist_eq_norm]
    refine ((pow_le_pow_iff_left₀ (norm_nonneg _) (half_pos hρ).le two_ne_zero).1
      (hn.trans_le ?_)).trans_lt (half_lt_self hρ)
    set mid : Ω → ℝ := (1 / 2 : ℝ) • X k + (1 / 2 : ℝ) • X l with hmid
    have hmem : mid ∈ 𝒞 := hconv (hX k).1 (hX l).1 (by norm_num) (by norm_num) (by norm_num)
    have hg' (n : ℕ) : Integrable (gap f (X n)) P := integrable_gap hf (hm _ (hX n).1)
    have hgap : ∫ ω, gap f mid ω ∂P ≤ δ := by
      have h1 : ∫ ω, gap f mid ω ∂P ≤ ∫ ω, gap f (X k) ω + gap f (X l) ω ∂P := by
        refine integral_mono (integrable_gap hf (hm _ hmem)) ((hg' k).add (hg' l)) fun ω ↦ ?_
        simp only [gap, hmid, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rcases le_total 1 (max (f ω - X k ω) 0) with h2 | h2
        · rw [min_eq_right h2]
          exact (min_le_right _ _).trans (le_add_of_nonneg_right
            (le_min (le_max_right _ _) zero_le_one))
        rcases le_total 1 (max (f ω - X l ω) 0) with h3 | h3
        · rw [min_eq_right h3]
          exact (min_le_right _ _).trans (le_add_of_nonneg_left
            (le_min (le_max_right _ _) zero_le_one))
        rw [min_eq_left h2, min_eq_left h3]
        refine (min_le_left _ _).trans (max_le ?_ (by positivity))
        linarith [le_max_left (f ω - X k ω) 0, le_max_left (f ω - X l ω) 0,
          le_max_right (f ω - X k ω) 0, le_max_right (f ω - X l ω) 0]
      rw [integral_add (hg' k) (hg' l)] at h1
      have h2 := (hN k hk).le.trans (min_le_left _ _)
      have h3 := (hN l hl).le.trans (min_le_left _ _)
      linarith [(hX k).2, (hX l).2]
    have e := integral_sq_exp_neg_half_sub (hI (hX k).1) (hI (hX l).1)
    have hmid' : (fun ω ↦ (X k ω + X l ω) / 2) = mid := by
      funext ω
      simp only [hmid, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have e' : ∫ ω, Real.exp (-((X k ω + X l ω) / 2)) ∂P = ∫ ω, Real.exp (-mid ω) ∂P := by
      rw [← hmid']
    rw [e'] at e
    rw [e]
    have h2 := (hN k hk).le.trans (min_le_right _ _)
    have h3 := (hN l hl).le.trans (min_le_right _ _)
    linarith [hXJ k, hXJ l, hδM mid hmem hgap]
  obtain ⟨b, hb'⟩ := cauchySeq_tendsto_of_complete hcau
  have hab : TendstoInMeasure P a atTop b :=
    (tendstoInMeasure_of_tendsto_Lp hb').congr_left fun n ↦ (haL n).coeFn_toLp
  -- the limit is positive, by boundedness in probability
  have hbpos : ∀ᵐ ω ∂P, 0 < b ω := by
    refine measure_mono_null (t := {ω | b ω ≤ 0})
      (fun ω (hω : ¬ 0 < b ω) ↦ show b ω ≤ 0 from not_lt.1 hω)
      (nonpos_iff_eq_zero.1 (le_of_forall_gt_imp_ge_of_dense fun ε hε ↦ ?_))
    obtain ⟨R, hR⟩ := hb (ε / 2) (ENNReal.half_pos hε.ne')
    have h1 := tendstoInMeasure_iff_dist.1 hab (Real.exp (-R / 2)) (Real.exp_pos _)
    obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds (ENNReal.half_pos hε.ne'))).exists
    calc P {ω | b ω ≤ 0} ≤ P ({ω | R ≤ X n ω} ∪ {ω | Real.exp (-R / 2) ≤ dist (a n ω) (b ω)}) := by
          refine measure_mono fun ω hω ↦ ?_
          by_cases h2 : R ≤ X n ω
          · exact .inl h2
          have h3 : Real.exp (-R / 2) ≤ a n ω := Real.exp_le_exp.2 (by linarith [not_le.1 h2])
          refine .inr (show _ ≤ _ from ?_)
          rw [Real.dist_eq]
          exact (h3.trans (by linarith [show b ω ≤ 0 from hω])).trans (le_abs_self _)
      _ ≤ ε / 2 + ε / 2 := (measure_union_le _ _).trans (add_le_add (hR _ (hX n).1) hn.le)
      _ = ε := ENNReal.add_halves ε
  obtain ⟨φ, hφ, hφlim⟩ := hab.exists_seq_tendsto_ae
  set ξ : Ω → ℝ := fun ω ↦ -2 * Real.log (b ω) with hξ
  have hXξ : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X (φ n) ω) atTop (𝓝 (ξ ω)) := by
    filter_upwards [hφlim, hbpos] with ω h1 h2
    refine (((Real.continuousAt_log h2.ne').tendsto.comp h1).const_mul (-2)).congr fun n ↦ ?_
    simp only [Function.comp_apply, ha, Real.log_exp]
    ring
  have hXm (n : ℕ) : AEStronglyMeasurable (X (φ n)) P := hm _ (hX _).1
  have hξm : AEStronglyMeasurable ξ P := aestronglyMeasurable_of_tendsto_ae atTop hXm hXξ
  have hξc : ∀ᵐ ω ∂P, c ≤ ξ ω := by
    filter_upwards [hXξ, ae_all_iff.2 fun n ↦ hc _ (hX (φ n)).1] with ω h1 h2
    exact ge_of_tendsto' h1 h2
  have hfξ : f ≤ᵐ[P] ξ := by
    have h1 := tendsto_integral_gap hf hXm hXξ
    have h2 : Tendsto (fun n ↦ ∫ ω, gap f (X (φ n)) ω ∂P) atTop (𝓝 0) :=
      squeeze_zero (fun n ↦ integral_nonneg fun ω ↦ gap_nonneg _ _ _) (fun n ↦ (hX (φ n)).2)
        (hpow.comp hφ.tendsto_atTop)
    have h3 := (integral_eq_zero_iff_of_nonneg (fun ω ↦ gap_nonneg f ξ ω)
      (integrable_gap hf hξm)).1 (tendsto_nhds_unique h1 h2)
    filter_upwards [h3] with ω hω
    by_contra hcon
    have h4 : 0 < gap f ξ ω := lt_min (lt_max_of_lt_left (sub_pos.2 (not_le.1 hcon))) one_pos
    exact h4.ne' hω
  have hJξ : ∫ ω, Real.exp (-ξ ω) ∂P ≤ M := by
    refine le_of_tendsto_of_tendsto' (hexplim hXm (fun n ↦ hc _ (hX _).1) hXξ)
      (by simpa using (hpow.comp hφ.tendsto_atTop).const_add M) fun n ↦ hXJ (φ n)
  refine ⟨fun n ↦ X (φ n), ξ, fun n ↦ (hX _).1, tendstoInMeasure_of_tendsto_ae hXm hXξ, hfξ, ?_⟩
  -- a sequence in `𝒞` which is asymptotically above `ξ` has no smaller functional than `ξ`
  intro G q hG hq hqξ
  refine (exists_seq_tendstoInMeasure_atTop_iff fun n ↦ hm _ (hG n)).2 fun ns hns ↦ ?_
  obtain ⟨φ₁, hφ₁, hq₁⟩ := (hqξ.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  set Y : ℕ → Ω → ℝ := fun n ↦ G (ns (φ₁ n)) with hY
  have hYm (n : ℕ) : AEStronglyMeasurable (Y n) P := hm _ (hG _)
  have hmin : ∀ᵐ ω ∂P, Tendsto (fun n ↦ min (Y n ω) (ξ ω)) atTop (𝓝 (ξ ω)) := by
    filter_upwards [hq₁, ae_all_iff.2 fun n ↦ hq (ns (φ₁ n))] with ω h1 h2
    have h3 := h1.min (tendsto_const_nhds (x := ξ ω))
    rw [min_self] at h3
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h3 tendsto_const_nhds
      (fun n ↦ min_le_min_right _ (h2 n)) fun n ↦ min_le_right _ _
  have hminm (n : ℕ) : AEStronglyMeasurable (fun ω ↦ min (Y n ω) (ξ ω)) P :=
    ((hYm n).aemeasurable.min hξm.aemeasurable).aestronglyMeasurable
  have hminc (n : ℕ) : ∀ᵐ ω ∂P, c ≤ min (Y n ω) (ξ ω) := by
    filter_upwards [hc _ (hG (ns (φ₁ n))), hξc] with ω h1 h2 using le_min h1 h2
  have hgapY : Tendsto (fun n ↦ ∫ ω, gap f (Y n) ω ∂P) atTop (𝓝 0) := by
    have h1 := tendsto_integral_gap hξm hminm hmin
    have h0 : ∫ ω, gap ξ ξ ω ∂P = 0 := by simp [gap]
    rw [h0] at h1
    refine squeeze_zero (fun n ↦ integral_nonneg fun ω ↦ gap_nonneg _ _ _) (fun n ↦ ?_) h1
    refine integral_mono_ae (integrable_gap hf (hYm n)) (integrable_gap hξm (hminm n)) ?_
    filter_upwards [hfξ] with ω hω
    refine min_le_min (max_le ?_ (le_max_right _ _)) le_rfl
    exact (sub_le_sub hω (min_le_left _ _)).trans (le_max_left _ _)
  have hξI : Integrable (fun ω ↦ Real.exp (-ξ ω)) P := hexp hξm hξc
  have hmI (n : ℕ) : Integrable (fun ω ↦ Real.exp (-min (Y n ω) (ξ ω))) P :=
    hexp (hminm n) (hminc n)
  have hYI (n : ℕ) : Integrable (fun ω ↦ Real.exp (-Y n ω)) P := hI (hG _)
  have e (n : ℕ) : ∫ ω, |Real.exp (-Y n ω) - Real.exp (-ξ ω)| ∂P
      = 2 * (∫ ω, Real.exp (-min (Y n ω) (ξ ω)) ∂P - ∫ ω, Real.exp (-ξ ω) ∂P)
        - (∫ ω, Real.exp (-Y n ω) ∂P - ∫ ω, Real.exp (-ξ ω) ∂P) := by
    have h2 : Integrable (fun ω ↦ 2 * (Real.exp (-min (Y n ω) (ξ ω)) - Real.exp (-ξ ω))) P :=
      ((hmI n).sub hξI).const_mul 2
    have h3 : Integrable (fun ω ↦ Real.exp (-Y n ω) - Real.exp (-ξ ω)) P := (hYI n).sub hξI
    rw [← integral_sub (hmI n) hξI, ← integral_sub (hYI n) hξI, ← integral_const_mul,
      ← integral_sub h2 h3]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    rcases le_total (Y n ω) (ξ ω) with h1 | h1
    · simp only [min_eq_left h1]
      rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 (neg_le_neg h1)))]
      ring
    · simp only [min_eq_right h1]
      rw [abs_of_nonpos (sub_nonpos.2 (Real.exp_le_exp.2 (neg_le_neg h1)))]
      ring
  have hL1 : Tendsto (fun n ↦ ∫ ω, |Real.exp (-Y n ω) - Real.exp (-ξ ω)| ∂P) atTop (𝓝 0) := by
    have h1 := (hexplim hminm hminc hmin).sub_const (∫ ω, Real.exp (-ξ ω) ∂P)
    rw [sub_self] at h1
    refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hδM⟩ := hM (ε / 4) (by positivity)
    obtain ⟨N, hN⟩ := ((h1.eventually (gt_mem_nhds (by positivity : 0 < ε / 4))).and
      (hgapY.eventually (gt_mem_nhds hδ))).exists_forall_of_atTop
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨h2, h3⟩ := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun ω ↦ abs_nonneg _), e]
    linarith [hδM _ (hG _) h3.le]
  -- so the exponentials converge in mean, and a further subsequence almost surely
  have hprob : TendstoInMeasure P (fun n ω ↦ Real.exp (-Y n ω)) atTop fun ω ↦ Real.exp (-ξ ω) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_
    have h1 := (ENNReal.continuous_ofReal.tendsto 0).comp hL1
    rw [ENNReal.ofReal_zero] at h1
    refine h1.congr fun n ↦ ?_
    have h2 : Integrable (fun ω ↦ |Real.exp (-Y n ω) - Real.exp (-ξ ω)|) P :=
      ((hYI n).sub hξI).abs
    rw [eLpNorm_one_eq_lintegral_eNorm, Function.comp_apply,
      ofReal_integral_eq_lintegral_ofReal h2 (.of_forall fun ω ↦ abs_nonneg _)]
    · exact lintegral_congr fun ω ↦ (Real.eNorm_eq_ofReal_abs _).symm
    · exact ((hYI n).sub hξI).1
  obtain ⟨φ₂, hφ₂, hY₂⟩ := hprob.exists_seq_tendsto_ae
  refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, ?_⟩
  filter_upwards [hY₂] with ω hω
  have h1 := ((Real.continuousAt_log (Real.exp_pos (-ξ ω)).ne').tendsto.comp hω).neg
  rw [Real.log_exp, neg_neg] at h1
  exact h1.congr fun n ↦ by simp [hY]

/-- **Maximal limits are asymptotically maximal.** Let `𝒞` be a convex set of random variables with
a common lower bound, bounded in probability, for a finite measure. Then a measurable `ξ` is
asymptotically maximal for `𝒞` if and only if every limit in probability of elements of `𝒞` which is
above `ξ` is equal to `ξ`. -/
theorem isAsymptoticallyMaximal_iff [IsFiniteMeasure P] (hconv : Convex ℝ 𝒞)
    (hm : ∀ g ∈ 𝒞, AEStronglyMeasurable g P) {c : ℝ} (hc : ∀ g ∈ 𝒞, ∀ᵐ ω ∂P, c ≤ g ω)
    (hb : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ, ∀ g ∈ 𝒞, P {ω | R ≤ g ω} ≤ ε)
    (hξ : AEStronglyMeasurable ξ P) :
    IsAsymptoticallyMaximal P 𝒞 ξ ↔ ∀ (g : ℕ → Ω → ℝ) (η : Ω → ℝ), (∀ n, g n ∈ 𝒞) →
      TendstoInMeasure P g atTop η → ξ ≤ᵐ[P] η → η =ᵐ[P] ξ := by
  refine ⟨fun h g η hg hlim hle ↦ h.ae_eq_of_le hg hlim hle, fun h g q hg hq hqξ ↦ ?_⟩
  -- the maximal limit above `ξ` is `ξ`
  have hmin : TendstoInMeasure P (fun n ω ↦ min (ξ ω) (g n ω)) atTop ξ := by
    refine tendstoInMeasure_min_of_eventually_measure_le fun ε hε ↦ ?_
    filter_upwards [(tendstoInMeasure_iff_dist.1 hqξ ε hε).eventually_le_const
      (ENNReal.ofReal_pos.2 hε)] with n hn
    refine (measure_mono_ae ?_).trans hn
    filter_upwards [hq n] with ω h1 (h2 : ε ≤ ξ ω - g n ω)
    change ε ≤ dist (q n ω) (ξ ω)
    rw [dist_comm, Real.dist_eq]
    exact (h2.trans (sub_le_sub_left h1 _)).trans (le_abs_self _)
  obtain ⟨X, η, hX, hlim, hle, hη⟩ := exists_isAsymptoticallyMaximal hconv hm hc hb
    (fun n ↦ (hξ.aemeasurable.min (hm _ (hg n)).aemeasurable).aestronglyMeasurable) hg
    (fun n ↦ .of_forall fun ω ↦ min_le_right _ _) hmin
  have e := h X η hX hlim hle
  exact (hη g q hg hq (hqξ.congr_right e.symm)).congr_right e

end MathFinLib
