/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Brownian.ExitTime
public import MathFinLib.Probability.Brownian.SDE.VolterraPath

/-!
# A path with drift `-q / x`, absorbed at zero

For continuous `p` with `p_0 > 0` and continuous `q ≥ 0` there is a continuous path `x ≥ 0` that
solves `x_t = p_t - ∫₀ᵗ q_s / x_s ds` as long as it is positive, and stays at zero from the first
time it is there. The drift is singular at zero, so it is cut off at the level `1 / (n + 1)`; the
solutions `x n` of the cut-off equations agree until they reach their levels (`IsCutoffFamily`),
and `absorbedPath x` is their common value, continued by zero.

The path is continuous at the time it dies: before that time `x + ∫ q / x = p` is bounded and the
integral is increasing, so `x` has a limit there; a positive limit would keep the path above some
level `1 / (n + 1)`, and it would not die.

## Main definitions

* `cutLevel`, `cutDrift`: the level `1 / (n + 1)` and the drift cut off at a level.
* `IsCutoffFamily`: the solutions of the cut-off equations.
* `Alive`: the path has not reached its level up to `t`.
* `absorbedPath`: the common value, continued by zero.

## Main results

* `continuous_absorbedPath`
* `IsCutoffFamily.absorbedPath_eq`: up to a time at which the path is alive, it is `x n`.
* `eq_of_cutDrift`: uniqueness before a level is reached.
* `eq_of_pos_of_agree`: two paths that agree while both are positive reach zero together.
* `stronglyAdapted_absorbedPath`: the absorbed path is adapted when `p` and `q` are.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  §3.3.C for the Bessel process, whose drift has this form

## Tags

singular drift, Bessel process, absorption, explosion, MSC 60H10
-/

@[expose] public section

noncomputable section
namespace MathFinLib.AbsorbedPath

open MeasureTheory Filter Topology
open MathFinLib.Volterra
open MathFinLib.ItoIntegralL2 (timeMeasure integrableOn_Ioc_of_continuousOn)
open scoped NNReal ENNReal

variable {p q : ℝ≥0 → ℝ} {x : ℕ → ℝ≥0 → ℝ} {y z : ℝ≥0 → ℝ} {n k : ℕ} {s t R : ℝ≥0} {ε : ℝ}

/-- The level at which the `n`-th equation is cut off. -/
def cutLevel (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem cutLevel_pos (n : ℕ) : 0 < cutLevel n := by unfold cutLevel; positivity

theorem cutLevel_anti : Antitone cutLevel := fun m n h ↦ by
  unfold cutLevel
  have : (m : ℝ) ≤ n := Nat.cast_le.2 h
  gcongr

theorem cutLevel_succ_lt (n : ℕ) : cutLevel (n + 1) < cutLevel n := by
  unfold cutLevel
  refine one_div_lt_one_div_of_lt (by positivity) ?_
  push_cast
  linarith

theorem exists_cutLevel_lt (hε : 0 < ε) : ∃ n, cutLevel n < ε := exists_nat_one_div_lt hε

/-- The drift `-q / x` with `x` replaced by `max x ε`. -/
def cutDrift (q : ℝ≥0 → ℝ) (ε : ℝ) (s : ℝ≥0) (a : ℝ) : ℝ := -(q s / max a ε)

theorem continuous_cutDrift (hq : Continuous q) (hε : 0 < ε) :
    Continuous (Function.uncurry (cutDrift q ε)) := by
  have h0 (a : ℝ≥0 × ℝ) : max a.2 ε ≠ 0 := (hε.trans_le (le_max_right _ _)).ne'
  exact ((hq.comp continuous_fst).div (continuous_snd.max continuous_const) h0).neg

theorem cutDrift_lipschitz (hq : Continuous q) (hε : 0 < ε) (R : ℝ≥0) :
    ∃ K, 0 ≤ K ∧ ∀ s ≤ R, ∀ a b, |cutDrift q ε s a - cutDrift q ε s b| ≤ K * |a - b| := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := R)).exists_bound_of_continuousOn
    hq.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le⟩)
  refine ⟨C / ε ^ 2, by positivity, fun s hs a b ↦ ?_⟩
  have ha : ε ≤ max a ε := le_max_right _ _
  have hb : ε ≤ max b ε := le_max_right _ _
  have ha0 := hε.trans_le ha
  have hb0 := hε.trans_le hb
  have h1 : cutDrift q ε s a - cutDrift q ε s b
      = q s * (max a ε - max b ε) / (max a ε * max b ε) := by
    unfold cutDrift; field_simp; ring
  have h2 : |max a ε - max b ε| ≤ |a - b| := by
    simpa using abs_max_sub_max_le_abs a b ε
  rw [h1, abs_div, abs_mul, abs_of_pos (mul_pos ha0 hb0), div_mul_eq_mul_div]
  have hqs : |q s| ≤ C := hC s ⟨zero_le, hs⟩
  gcongr
  nlinarith

/-- The constant kernel `1` is integrable on every `(0, T]`. -/
private lemma integrableOn_one (T : ℝ≥0) :
    MeasureTheory.IntegrableOn (1 : ℝ≥0 → ℝ) (Set.Ioc 0 T) timeMeasure :=
  MathFinLib.ItoIntegralL2.integrableOn_Ioc_of_continuousOn continuousOn_const

/-- Two solutions of equations cut off at possibly different levels `ε` and `δ` agree on `[0, R]`
if the first stays above both levels. -/
theorem eq_of_cutDrift {δ : ℝ} (hq : Continuous q) (hδ : 0 < δ) (hy : Continuous y)
    (hz : Continuous z)
    (h1 : ∀ t ≤ R, y t = p t + ∫ s in Set.Ioc 0 t, cutDrift q ε s (y s) ∂timeMeasure)
    (h2 : ∀ t ≤ R, z t = p t + ∫ s in Set.Ioc 0 t, cutDrift q δ s (z s) ∂timeMeasure)
    (hyε : ∀ t ≤ R, ε ≤ y t) (hyδ : ∀ t ≤ R, δ ≤ y t) : ∀ t ≤ R, y t = z t := by
  obtain ⟨K, hK, hKL⟩ := cutDrift_lipschitz hq hδ R
  refine eq_of_volterra (k := 1) measurable_one integrableOn_one (continuous_cutDrift hq hδ) hK hKL
    hy hz (fun t ht ↦ ?_) fun t ht ↦ by simpa only [Pi.one_apply, one_mul] using h2 t ht
  simp only [Pi.one_apply, one_mul]
  rw [h1 t ht]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  simp only [cutDrift, max_eq_left (hyε s (hs.2.trans ht)), max_eq_left (hyδ s (hs.2.trans ht))]

/-- The path `x n` is continuous and solves the equation with drift cut off at `cutLevel n`. -/
structure IsCutoffFamily (p q : ℝ≥0 → ℝ) (x : ℕ → ℝ≥0 → ℝ) : Prop where
  continuous : ∀ n, Continuous (x n)
  equation : ∀ n t, x n t = p t + ∫ s in Set.Ioc 0 t, cutDrift q (cutLevel n) s (x n s) ∂timeMeasure

/-- The path `x n` has stayed above its level up to and including the time `t`. -/
def Alive (x : ℕ → ℝ≥0 → ℝ) (n : ℕ) (t : ℝ≥0) : Prop := ∀ s ≤ t, cutLevel n < x n s

theorem Alive.mono (h : Alive x n t) (hst : s ≤ t) : Alive x n s := fun r hr ↦ h r (hr.trans hst)

open Classical in
/-- The common value of the paths `x n` before they reach their levels, and zero afterwards. -/
def absorbedPath (x : ℕ → ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  if h : ∃ n, Alive x n t then x h.choose t else 0

theorem absorbedPath_of_dead (h : ¬∃ n, Alive x n t) : absorbedPath x t = 0 := dite_eq_right h

namespace IsCutoffFamily

/-- A path that is alive at a level agrees with the path of every finer level. -/
theorem agree (hx : IsCutoffFamily p q x) (hq : Continuous q) (h : Alive x n t) (hnk : n ≤ k) :
    ∀ s ≤ t, x n s = x k s :=
  eq_of_cutDrift hq (cutLevel_pos k) (hx.continuous n) (hx.continuous k)
    (fun s _ ↦ hx.equation n s) (fun s _ ↦ hx.equation k s) (fun s hs ↦ (h s hs).le)
    fun s hs ↦ (cutLevel_anti hnk).trans (h s hs).le

theorem alive_mono (hx : IsCutoffFamily p q x) (hq : Continuous q) (h : Alive x n t)
    (hnk : n ≤ k) : Alive x k t := fun s hs ↦
  (cutLevel_anti hnk).trans_lt ((h s hs).trans_eq (hx.agree hq h hnk s hs))

theorem absorbedPath_eq (hx : IsCutoffFamily p q x) (hq : Continuous q) (h : Alive x n t) :
    ∀ s ≤ t, absorbedPath x s = x n s := by
  intro s hs
  have he : ∃ n, Alive x n s := ⟨n, h.mono hs⟩
  rw [absorbedPath, dite_eq_left he]
  rcases le_total he.choose n with hle | hle
  · exact hx.agree hq he.choose_spec hle s le_rfl
  · exact (hx.agree hq h hle s hs).symm

theorem absorbedPath_pos (hx : IsCutoffFamily p q x) (hq : Continuous q) (h : Alive x n t) :
    0 < absorbedPath x t := by
  rw [hx.absorbedPath_eq hq h t le_rfl]
  exact (cutLevel_pos n).trans (h t le_rfl)

/-- The path is positive exactly while it is alive at some level. -/
theorem absorbedPath_pos_iff (hx : IsCutoffFamily p q x) (hq : Continuous q) :
    0 < absorbedPath x t ↔ ∃ n, Alive x n t := by
  refine ⟨fun h ↦ ?_, fun ⟨n, h⟩ ↦ hx.absorbedPath_pos hq h⟩
  by_contra hd
  exact h.ne' (absorbedPath_of_dead hd)

theorem absorbedPath_nonneg (hx : IsCutoffFamily p q x) (hq : Continuous q) (t : ℝ≥0) :
    0 ≤ absorbedPath x t := by
  by_cases h : ∃ n, Alive x n t
  · exact ((hx.absorbedPath_pos_iff hq).2 h).le
  · exact (absorbedPath_of_dead h).ge

/-- Once at zero, the path stays there. -/
theorem absorbedPath_absorbed (hx : IsCutoffFamily p q x) (hq : Continuous q) (hst : s ≤ t)
    (h : absorbedPath x s = 0) : absorbedPath x t = 0 := by
  refine absorbedPath_of_dead fun ⟨n, hn⟩ ↦ ?_
  exact (hx.absorbedPath_pos hq (hn.mono hst)).ne' h

/-- Being alive is an open condition in time. -/
theorem alive_nhds (hx : IsCutoffFamily p q x) (h : Alive x n t) : ∀ᶠ s in 𝓝 t, Alive x n s := by
  have h1 : ∀ᶠ s in 𝓝 t, cutLevel n < x n s :=
    (hx.continuous n).continuousAt.eventually (lt_mem_nhds (h t le_rfl))
  obtain ⟨u, hu, hut⟩ := exists_Ico_subset_of_mem_nhds h1 ⟨t + 1, lt_add_one t⟩
  filter_upwards [Iio_mem_nhds hu] with s hs r hr
  rcases le_or_gt t r with h2 | h2
  · exact hut ⟨h2, hr.trans_lt hs⟩
  · exact h r h2.le

/-- If the path is alive before `t` and dead at `t`, it tends to zero there. -/
theorem tendsto_death (hx : IsCutoffFamily p q x) (hp : Continuous p) (hq : Continuous q)
    (hq0 : ∀ s, 0 ≤ q s) (ht : t ≠ 0) (hlt : ∀ s < t, ∃ n, Alive x n s) (hd : ¬∃ n, Alive x n t) :
    Tendsto (absorbedPath x) (𝓝[<] t) (𝓝 0) := by
  have ht0 : 0 < t := pos_iff_ne_zero.2 ht
  have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht0⟩
  -- the integral `∫ q / x = p - x` is increasing and bounded
  set J : ℝ≥0 → ℝ := fun s ↦ p s - absorbedPath x s with hJ
  have hJm : MonotoneOn J (Set.Ioo 0 t) := by
    intro r _ s hs hrs
    obtain ⟨n, hn⟩ := hlt s hs.2
    have hJn (u : ℝ≥0) (hu : u ≤ s) :
        J u = ∫ s in Set.Ioc 0 u, q s / max (x n s) (cutLevel n) ∂timeMeasure := by
      rw [hJ]
      dsimp only
      rw [hx.absorbedPath_eq hq hn u hu, hx.equation n u, sub_add_cancel_left, ← integral_neg]
      simp only [cutDrift, neg_neg]
    have hc : Continuous fun s ↦ q s / max (x n s) (cutLevel n) :=
      hq.div ((hx.continuous n).max continuous_const) fun s ↦
        ((cutLevel_pos n).trans_le (le_max_right _ _)).ne'
    rw [hJn r hrs, hJn s le_rfl]
    exact setIntegral_mono_set (integrableOn_Ioc_of_continuousOn hc.continuousOn)
      (ae_of_all _ fun u ↦ div_nonneg (hq0 u) ((cutLevel_pos n).le.trans (le_max_right _ _)))
      (ae_of_all _ (Set.Ioc_subset_Ioc_right hrs))
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
    hp.continuousOn
  have hJb : BddAbove (J '' Set.Ioo 0 t) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact (sub_le_self _ (hx.absorbedPath_nonneg hq s)).trans
      ((le_abs_self _).trans (hC s ⟨zero_le, hs.2.le⟩))
  have hJl := hJm.tendsto_nhdsWithin_Ioo_left
    ⟨t / 2, by simpa using ht0, NNReal.half_lt_self ht⟩ hJb
  set l := p t - sSup (J '' Set.Ioo 0 t)
  have hl : Tendsto (absorbedPath x) (𝓝[<] t) (𝓝 l) := by
    have := (hp.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio t))).sub hJl
    simpa only [hJ, sub_sub_cancel] using this
  have hl0 : 0 ≤ l := ge_of_tendsto' hl fun s ↦ hx.absorbedPath_nonneg hq s
  -- a positive limit would keep the path alive at `t`
  rcases hl0.eq_or_lt with h0 | h0
  · rwa [← h0] at hl
  exfalso
  obtain ⟨u, hut, hu⟩ : ∃ u < t, ∀ s ∈ Set.Ioo u t, l / 2 < absorbedPath x s := by
    have h1 := hl.eventually (lt_mem_nhds (half_lt_self h0))
    obtain ⟨u, hu, h⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' ht0).1 h1
    exact ⟨u, hu, h⟩
  obtain ⟨n, hn⟩ := hlt u hut
  obtain ⟨m, hm⟩ := exists_cutLevel_lt (half_pos h0)
  set N := max n m
  set c := min (cutLevel n) (l / 2)
  have hNc : cutLevel (N + 1) < c :=
    (cutLevel_succ_lt N).trans_le (le_min (cutLevel_anti (le_max_left n m))
      ((cutLevel_anti (le_max_right n m)).trans hm.le))
  have hlow (s : ℝ≥0) (hs : s < t) : c ≤ absorbedPath x s := by
    rcases le_or_gt s u with h | h
    · rw [hx.absorbedPath_eq hq hn s h]
      exact (min_le_left _ _).trans (hn s h).le
    · exact (min_le_right _ _).trans (hu s ⟨h, hs⟩).le
  have hxN (s : ℝ≥0) (hs : s < t) : absorbedPath x s = x (N + 1) s := by
    obtain ⟨k, hk⟩ := hlt s hs
    have h1 := hx.absorbedPath_eq hq hk
    rw [h1 s le_rfl]
    exact eq_of_cutDrift hq (cutLevel_pos (N + 1)) (hx.continuous k) (hx.continuous (N + 1))
      (fun r _ ↦ hx.equation k r) (fun r _ ↦ hx.equation (N + 1) r) (fun r hr ↦ (hk r hr).le)
      (fun r hr ↦ hNc.le.trans ((hlow r (hr.trans_lt hs)).trans_eq (h1 r hr))) s le_rfl
  refine hd ⟨N + 1, fun s hs ↦ ?_⟩
  rcases hs.lt_or_eq with h | rfl
  · exact hNc.trans_le ((hlow s h).trans_eq (hxN s h))
  · refine hNc.trans_le (ge_of_tendsto (((hx.continuous (N + 1)).continuousAt.tendsto).mono_left
      (nhdsWithin_le_nhds (s := Set.Iio s))) ?_)
    exact eventually_nhdsWithin_of_forall fun r hr ↦ (hlow r hr).trans_eq (hxN r hr)

/-- The absorbed path is continuous. -/
theorem continuous_absorbedPath (hx : IsCutoffFamily p q x) (hp : Continuous p) (hq : Continuous q)
    (hq0 : ∀ s, 0 ≤ q s) (h0 : 0 < p 0) : Continuous (absorbedPath x) := by
  refine continuous_iff_continuousAt.2 fun t ↦ ?_
  by_cases h : ∃ n, Alive x n t
  · obtain ⟨n, hn⟩ := h
    refine (hx.continuous n).continuousAt.congr ?_
    filter_upwards [hx.alive_nhds hn] with s hs
    exact (hx.absorbedPath_eq hq hs s le_rfl).symm
  have hd0 := absorbedPath_of_dead h
  have hright (s : ℝ≥0) (hs : t ≤ s) : absorbedPath x s = 0 := hx.absorbedPath_absorbed hq hs hd0
  by_cases hs : ∃ s < t, ¬∃ n, Alive x n s
  · obtain ⟨s, hst, hs⟩ := hs
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Ioi_mem_nhds hst] with r hr
    exact (hx.absorbedPath_absorbed hq (le_of_lt hr) (absorbedPath_of_dead hs)).symm
  push Not at hs
  have ht : t ≠ 0 := by
    rintro rfl
    refine h ?_
    obtain ⟨n, hn⟩ := exists_cutLevel_lt h0
    refine ⟨n, fun s hs ↦ ?_⟩
    rw [nonpos_iff_eq_zero.1 hs, hx.equation n 0]
    simpa using hn
  rw [continuousAt_iff_continuous_left'_right']
  refine ⟨?_, ?_⟩
  · rw [ContinuousWithinAt, hd0]
    exact hx.tendsto_death hp hq hq0 ht hs h
  · rw [ContinuousWithinAt, hd0]
    exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs ↦
      (hright s (le_of_lt hs)).symm)

/-- The path starts at `p 0`. -/
theorem absorbedPath_zero (hx : IsCutoffFamily p q x) (hq : Continuous q) (h0 : 0 < p 0) :
    absorbedPath x 0 = p 0 := by
  obtain ⟨n, hn⟩ := exists_cutLevel_lt h0
  have h1 : x n 0 = p 0 := by rw [hx.equation n 0]; simp
  have h : Alive x n 0 := fun s hs ↦ by rwa [nonpos_iff_eq_zero.1 hs, h1]
  rw [hx.absorbedPath_eq hq h 0 le_rfl, h1]

open Classical in
/-- The absorbed path as a limit, for measurability. -/
theorem tendsto_absorbedPath (hx : IsCutoffFamily p q x) (hq : Continuous q) (t : ℝ≥0) :
    Tendsto (fun n ↦ if Alive x n t then x n t else 0) atTop (𝓝 (absorbedPath x t)) := by
  refine tendsto_const_nhds.congr' ?_
  by_cases h : ∃ n, Alive x n t
  · obtain ⟨n, hn⟩ := h
    filter_upwards [eventually_ge_atTop n] with k hk
    have := hx.alive_mono hq hn hk
    rw [ite_eq_left this, hx.absorbedPath_eq hq this t le_rfl]
  · refine Eventually.of_forall fun k ↦ ?_
    dsimp only
    rw [ite_eq_right fun hk ↦ h ⟨k, hk⟩, absorbedPath_of_dead h]

end IsCutoffFamily

/-- The cut-off equations have solutions, each the limit of its Picard iterates. -/
theorem exists_isCutoffFamily (hp : Continuous p) (hq : Continuous q) :
    ∃ x, IsCutoffFamily p q x ∧ ∀ n t,
      Tendsto (fun k ↦ picardIter 1 p (cutDrift q (cutLevel n)) k t) atTop (𝓝 (x n t)) := by
  choose x h1 h2 h3 using fun n ↦ exists_volterra (k := 1) measurable_one integrableOn_one hp
    (continuous_cutDrift hq (cutLevel_pos n)) (cutDrift_lipschitz hq (cutLevel_pos n))
  exact ⟨x, ⟨h1, fun n t ↦ by simpa only [Pi.one_apply, one_mul] using h2 n t⟩, h3⟩

/-- If two paths agree as long as both are positive, the second cannot reach zero before the
first. -/
theorem eq_of_pos_of_agree {f g : ℝ≥0 → ℝ} {T : ℝ≥0} (hf : Continuous f) (hg : Continuous g)
    (hg0 : ∀ t, 0 ≤ g t) (hgi : 0 < g 0) (hfa : ∀ s t, s ≤ t → f s = 0 → f t = 0)
    (hf0 : ∀ t, 0 ≤ f t)
    (hA : ∀ t ≤ T, (∀ s ≤ t, 0 < f s) → (∀ s ≤ t, 0 < g s) → f t = g t) :
    ∀ t ≤ T, 0 < f t → f t = g t := by
  intro t ht hft
  have hfp (s : ℝ≥0) (hs : s ≤ t) : 0 < f s :=
    (hf0 s).lt_of_ne' fun h ↦ hft.ne' (hfa s t hs h)
  refine hA t ht hfp fun s hs ↦ ?_
  by_contra hn
  have hS : IsClosed (g ⁻¹' {0}) := isClosed_singleton.preimage hg
  have hne : (g ⁻¹' {0}).Nonempty := ⟨s, le_antisymm (not_lt.1 hn) (hg0 s)⟩
  set u := sInf (g ⁻¹' {0})
  have hu : g u = 0 := hS.csInf_mem hne (OrderBot.bddBelow _)
  have hus : u ≤ s := csInf_le (OrderBot.bddBelow _) (le_antisymm (not_lt.1 hn) (hg0 s))
  have hlt (r : ℝ≥0) (hr : r < u) : 0 < g r :=
    (hg0 r).lt_of_ne' fun h ↦ (notMem_of_lt_csInf hr (OrderBot.bddBelow _)) h
  have hu0 : u ≠ 0 := by
    intro h
    rw [h] at hu
    exact hgi.ne' hu
  have : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 hu0⟩
  have h1 : f u = g u := tendsto_nhds_unique_of_eventuallyEq
    (hf.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio u)))
    (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun r (hr : r < u) ↦
      hA r ((hr.le.trans (hus.trans hs)).trans ht)
        (fun v hv ↦ hfp v (hv.trans (hr.le.trans (hus.trans hs))))
        fun v hv ↦ hlt v (hv.trans_lt hr))
  exact (hfp u (hus.trans hs)).ne' (h1.trans hu)

/-! ### Adaptedness -/

section Adapted
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {p q : ℝ≥0 → Ω → ℝ}
  {x : Ω → ℕ → ℝ≥0 → ℝ}

/-- The cut-off drift is measurable in the state and in what is known at the time. -/
theorem measurable_cutDrift (hq : StronglyAdapted ℱ q) (ε : ℝ) (s : ℝ≥0) :
    Measurable[(ℱ s).prod inferInstance] fun z : Ω × ℝ ↦ cutDrift (q · z.1) ε s z.2 := by
  let : MeasurableSpace Ω := ℱ s
  exact (((hq s).measurable.comp measurable_fst).div (measurable_snd.max measurable_const)).neg

/-- The absorbed path of an adapted equation is adapted. -/
theorem stronglyAdapted_absorbedPath (hp : StronglyAdapted ℱ p) (hpc : ∀ ω, Continuous (p · ω))
    (hq : StronglyAdapted ℱ q) (hqc : ∀ ω, Continuous (q · ω))
    (hx : ∀ ω, IsCutoffFamily (p · ω) (q · ω) (x ω))
    (hlim : ∀ ω n t, Tendsto
      (fun k ↦ picardIter 1 (p · ω) (cutDrift (q · ω) (cutLevel n)) k t) atTop (𝓝 (x ω n t))) :
    (∀ n, StronglyAdapted ℱ fun t ω ↦ x ω n t) ∧
      StronglyAdapted ℱ fun t ω ↦ absorbedPath (x ω) t := by
  classical
  have hX (n : ℕ) : StronglyAdapted ℱ fun t ω ↦ x ω n t := fun t ↦
    stronglyMeasurable_of_tendsto atTop
      (fun k ↦ stronglyAdapted_picardIter (k := 1) measurable_one integrableOn_one hp hpc
        (fun ω ↦ continuous_cutDrift (hqc ω) (cutLevel_pos n)) (measurable_cutDrift hq _) k t)
      (tendsto_pi_nhds.2 fun ω ↦ hlim ω n t)
  refine ⟨hX, fun t ↦ ?_⟩
  have hA (n : ℕ) : MeasurableSet[ℱ t] {ω | Alive (x ω) n t} :=
    MathFinLib.measurableSet_forall_mem_of_isOpen (fun t ↦ (hX n t).measurable)
      (fun ω ↦ (hx ω).continuous n) isOpen_Ioi t
  exact stronglyMeasurable_of_tendsto atTop
    (fun n ↦ StronglyMeasurable.ite (hA n) (hX n t) stronglyMeasurable_const)
    (tendsto_pi_nhds.2 fun ω ↦ (hx ω).tendsto_absorbedPath (hqc ω) t)

end Adapted

end MathFinLib.AbsorbedPath
