/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Probability.Analysis.Bisection
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# The straddle form of the bisection method

A bracket `(a, b)` **straddles** the level `C` for `f` when `f a < C ≤ f b`. One
bisection step (`bisectStep` of `Probability/Analysis/Bisection.lean`) maps a
straddling bracket to a straddling bracket, whatever `f` is: at the midpoint `m`,
`f m < C` selects the right half `(m, b)`, whose endpoints still straddle; the
other case selects the left half `(a, m)`.

With `f` continuous on the bracket and `a ≤ b`, the two endpoint sequences are
monotone and nested, so both converge, and the halving of the width
(`bisect_snd_sub_fst`) forces the limits to coincide. Continuity then makes the
common limit `r` a root, `f r = C`, and puts the midpoints within
`(b − a)/2ⁿ⁺¹` of it. This is the textbook bisection theorem: a sign change and
continuity suffice, no monotonicity. (`tendsto_bisectMid` needs neither
continuity nor a sign change, but converges to the *threshold*, which in general
is not a root; continuity makes the limit an actual solution.)

At a *threshold* `σ` of `f` against `C` on the bracket (`f x < C ↔ x < σ`, the
setting `Bisection.lean` analyses) with `lo < σ ≤ hi`, the initial bracket
straddles, so the general theorem applies: the limit is the threshold and
`f σ = C`.

## Main definitions

* `splitStep`: split a bracket at a chosen point, keeping the half that still straddles; the
  midpoint gives `bisectStep` (`bisectStep_eq_splitStep`).

## Main results

* `mapsTo_splitStep_straddle`: splitting at any point preserves the straddle.
* `existsUnique_root_Ioo_of_strictMonoOn`: for `f` continuous and strictly increasing on `[a, b]`,
  a level strictly between `f a` and `f b` is attained at a unique point of `(a, b)`.
* `mapsTo_bisectStep_straddle`: a step preserves the straddle
  `{I | f I.1 < C ∧ C ≤ f I.2}`.
* `iterate_straddle_invariant`, `monotone_iterate_fst`, `antitone_iterate_snd`: the invariant and
  the monotone endpoints of any iterated bracket step that preserves the straddle and shrinks an
  ordered bracket.
* `monotone_bisect_fst_of_straddle`, `antitone_bisect_snd_of_straddle`: the bisection instances,
  under a straddled ordered starting bracket the endpoint sequences are monotone.
* `exists_root_of_nested_straddle`: the nested endpoints of any sequence of straddling brackets
  whose widths vanish converge to a root of a continuous `f`.
* `bisect_tendsto_root`: continuity plus an initial straddle converge the
  nested endpoints and midpoints to a root `r` with `f r = C`, the midpoints
  within `(b − a)/2ⁿ⁺¹` after `n` steps.
* `bisect_threshold_root`: at an interior threshold with continuity, the limit
  is the threshold and the threshold is a root.

## References

* [R. L. Burden and J. D. Faires, *Numerical Analysis*][BurdenFaires2011], §2.1
* [W. H. Press and others, *Numerical Recipes*][PressEtAlNumericalRecipes],
  3rd ed. (Cambridge University Press, 2007), §9.1
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], §15.11 (11th ed.)

## Tags

bisection method, root finding, straddle, bracketing, intermediate value,
implied volatility solver, MSC 65H05, JEL C63
-/

@[expose] public section

namespace MathFin

open Filter Set Topology

/-- Split the bracket `I = (a, b)` at the point `t`: keep `(t, b)` if `f t < C` and `(a, t)`
otherwise. The midpoint gives `bisectStep`. -/
noncomputable def splitStep (f : ℝ → ℝ) (C t : ℝ) (I : ℝ × ℝ) : ℝ × ℝ :=
  if f t < C then (t, I.2) else (I.1, t)

/-- Bisection is splitting at the midpoint. -/
lemma bisectStep_eq_splitStep (f : ℝ → ℝ) (C : ℝ) (I : ℝ × ℝ) :
    bisectStep f C I = splitStep f C ((I.1 + I.2) / 2) I := rfl

/-- Splitting keeps a straddling bracket straddling, at any point and for any `f`. -/
theorem mapsTo_splitStep_straddle (f : ℝ → ℝ) (C t : ℝ) :
    MapsTo (splitStep f C t) {I | f I.1 < C ∧ C ≤ f I.2} {I | f I.1 < C ∧ C ≤ f I.2} := by
  intro I hI
  simp only [splitStep]
  split_ifs with h
  · exact ⟨h, hI.2⟩
  · exact ⟨hI.1, not_lt.1 h⟩

/-- Splitting an ordered bracket at a point of it gives an ordered sub-bracket. -/
lemma splitStep_mem_Icc (f : ℝ → ℝ) (C : ℝ) {I : ℝ × ℝ} {t : ℝ} (ht : t ∈ Icc I.1 I.2) :
    (splitStep f C t I).1 ∈ Icc I.1 I.2 ∧ (splitStep f C t I).2 ∈ Icc I.1 I.2 ∧
      (splitStep f C t I).1 ≤ (splitStep f C t I).2 := by
  simp only [splitStep]
  split_ifs
  · exact ⟨ht, ⟨ht.1.trans ht.2, le_rfl⟩, ht.2⟩
  · exact ⟨⟨le_rfl, ht.1.trans ht.2⟩, ht, ht.1⟩

/-- One bisection step keeps a straddling bracket straddling, whatever `f` and `C` are. -/
theorem mapsTo_bisectStep_straddle (f : ℝ → ℝ) (C : ℝ) :
    MapsTo (bisectStep f C) {I | f I.1 < C ∧ C ≤ f I.2} {I | f I.1 < C ∧ C ≤ f I.2} := by
  intro I hI
  rw [bisectStep_eq_splitStep]
  exact mapsTo_splitStep_straddle f C _ hI

/-- One bisection step keeps both endpoints of an ordered bracket inside it, and keeps the
new endpoints ordered. -/
private lemma bisectStep_mem_Icc_of_le (f : ℝ → ℝ) (C : ℝ) {I : ℝ × ℝ} (hI : I.1 ≤ I.2) :
    (bisectStep f C I).1 ∈ Icc I.1 I.2 ∧ (bisectStep f C I).2 ∈ Icc I.1 I.2 ∧
      (bisectStep f C I).1 ≤ (bisectStep f C I).2 := by
  rw [bisectStep_eq_splitStep]
  exact splitStep_mem_Icc f C ⟨by linarith, by linarith⟩

/-- **Bracket existence and uniqueness**: for `f` continuous and strictly increasing on `[a, b]`,
a level `c` strictly between `f a` and `f b` is attained at a unique `x ∈ (a, b)`. The
intermediate value theorem gives a root strictly inside the bracket; strict monotonicity makes
it unique. -/
lemma existsUnique_root_Ioo_of_strictMonoOn {f : ℝ → ℝ} {a b c : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (hmono : StrictMonoOn f (Icc a b))
    (hc : f a < c ∧ c < f b) : ∃! x : ℝ, x ∈ Ioo a b ∧ f x = c := by
  obtain ⟨x, hx, rfl⟩ := intermediate_value_Ioo hab.le hcont hc
  exact ⟨x, ⟨hx, rfl⟩, fun y ⟨hy, h⟩ ↦
    hmono.injOn (Ioo_subset_Icc_self hy) (Ioo_subset_Icc_self hx) h⟩

/-- **The invariant of an iterated bracket step.** Let `s` map straddling brackets to straddling
brackets and, from an ordered bracket, give an ordered bracket whose endpoints lie in it. Then
from a straddled ordered bracket `(a, b)` every `s^[n] (a, b)` has both endpoints in `[a, b]`,
straddles, and is ordered. Bisection (`bisectStep`) and the safeguarded step
(`safeguardedStep`) are two such steps. -/
theorem iterate_straddle_invariant (f : ℝ → ℝ) (C : ℝ) {s : ℝ × ℝ → ℝ × ℝ}
    (hs : MapsTo s {I | f I.1 < C ∧ C ≤ f I.2} {I | f I.1 < C ∧ C ≤ f I.2})
    (hord : ∀ I : ℝ × ℝ, I.1 ≤ I.2 → (s I).1 ∈ Icc I.1 I.2 ∧ (s I).2 ∈ Icc I.1 I.2 ∧
      (s I).1 ≤ (s I).2)
    (a b : ℝ) (hab : a ≤ b) (hstr : f a < C ∧ C ≤ f b) (n : ℕ) :
    (s^[n] (a, b)).1 ∈ Icc a b ∧ (s^[n] (a, b)).2 ∈ Icc a b ∧ f (s^[n] (a, b)).1 < C ∧
      C ≤ f (s^[n] (a, b)).2 ∧ (s^[n] (a, b)).1 ≤ (s^[n] (a, b)).2 := by
  induction n with
  | zero => exact ⟨⟨le_rfl, hab⟩, ⟨hab, le_rfl⟩, hstr.1, hstr.2, hab⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    obtain ⟨m1, m2, m3⟩ := hord _ h5
    have hstr' := hs ⟨h3, h4⟩
    rw [Function.iterate_succ_apply']
    exact ⟨⟨le_trans h1.1 m1.1, le_trans m1.2 h2.2⟩, ⟨le_trans h1.1 m2.1, le_trans m2.2 h2.2⟩,
      hstr'.1, hstr'.2, m3⟩

/-- Under the hypotheses of `iterate_straddle_invariant` the left endpoints increase. -/
theorem monotone_iterate_fst (f : ℝ → ℝ) (C : ℝ) {s : ℝ × ℝ → ℝ × ℝ}
    (hs : MapsTo s {I | f I.1 < C ∧ C ≤ f I.2} {I | f I.1 < C ∧ C ≤ f I.2})
    (hord : ∀ I : ℝ × ℝ, I.1 ≤ I.2 → (s I).1 ∈ Icc I.1 I.2 ∧ (s I).2 ∈ Icc I.1 I.2 ∧
      (s I).1 ≤ (s I).2)
    (a b : ℝ) (hab : a ≤ b) (hstr : f a < C ∧ C ≤ f b) :
    Monotone fun n ↦ (s^[n] (a, b)).1 :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [Function.iterate_succ_apply']
    exact (hord _ (iterate_straddle_invariant f C hs hord a b hab hstr n).2.2.2.2).1.1

/-- Under the hypotheses of `iterate_straddle_invariant` the right endpoints decrease. -/
theorem antitone_iterate_snd (f : ℝ → ℝ) (C : ℝ) {s : ℝ × ℝ → ℝ × ℝ}
    (hs : MapsTo s {I | f I.1 < C ∧ C ≤ f I.2} {I | f I.1 < C ∧ C ≤ f I.2})
    (hord : ∀ I : ℝ × ℝ, I.1 ≤ I.2 → (s I).1 ∈ Icc I.1 I.2 ∧ (s I).2 ∈ Icc I.1 I.2 ∧
      (s I).1 ≤ (s I).2)
    (a b : ℝ) (hab : a ≤ b) (hstr : f a < C ∧ C ≤ f b) :
    Antitone fun n ↦ (s^[n] (a, b)).2 :=
  antitone_nat_of_succ_le fun n ↦ by
    rw [Function.iterate_succ_apply']
    exact (hord _ (iterate_straddle_invariant f C hs hord a b hab hstr n).2.2.2.2).2.1.2

/-- Under a straddled ordered starting bracket the left bisection endpoints increase. -/
theorem monotone_bisect_fst_of_straddle (f : ℝ → ℝ) (C a b : ℝ) (hab : a ≤ b)
    (hstr : f a < C ∧ C ≤ f b) :
    Monotone fun n ↦ (bisect f C a b n).1 :=
  monotone_iterate_fst f C (mapsTo_bisectStep_straddle f C)
    (fun _ hI ↦ bisectStep_mem_Icc_of_le f C hI) a b hab hstr

/-- Under a straddled ordered starting bracket the right bisection endpoints decrease. -/
theorem antitone_bisect_snd_of_straddle (f : ℝ → ℝ) (C a b : ℝ) (hab : a ≤ b)
    (hstr : f a < C ∧ C ≤ f b) :
    Antitone fun n ↦ (bisect f C a b n).2 :=
  antitone_iterate_snd f C (mapsTo_bisectStep_straddle f C)
    (fun _ hI ↦ bisectStep_mem_Icc_of_le f C hI) a b hab hstr

/-- **A nested sequence of straddling brackets converges to a root.** Let `f` be continuous on
`[a, b]` and `(Lₙ, Rₙ)` brackets in `[a, b]` with `f Lₙ < C ≤ f Rₙ`, the left endpoints
increasing, the right endpoints decreasing and the widths tending to `0`. Then both endpoint
sequences converge to a root `r ∈ [a, b]` of `f`, and `Lₙ ≤ r ≤ Rₙ` for every `n`. The bisection
brackets (`bisect_tendsto_root`) and the safeguarded brackets
(`safeguarded_tendsto_root`) are two such sequences. -/
theorem exists_root_of_nested_straddle {f : ℝ → ℝ} {C a b : ℝ} (hcont : ContinuousOn f (Icc a b))
    {L R : ℕ → ℝ} (hL : ∀ n, L n ∈ Icc a b) (hR : ∀ n, R n ∈ Icc a b)
    (hlo : ∀ n, f (L n) < C) (hhi : ∀ n, C ≤ f (R n))
    (hLm : Monotone L) (hRm : Antitone R) (hw : Tendsto (fun n ↦ R n - L n) atTop (𝓝 0)) :
    ∃ r ∈ Icc a b, f r = C ∧ Tendsto L atTop (𝓝 r) ∧ Tendsto R atTop (𝓝 r) ∧
      ∀ n, L n ≤ r ∧ r ≤ R n := by
  have hbd_a : BddAbove (range L) :=
    ⟨b, fun x hx ↦ by obtain ⟨n, rfl⟩ := mem_range.1 hx; exact (hL n).2⟩
  have hbd_b : BddBelow (range R) :=
    ⟨a, fun x hx ↦ by obtain ⟨n, rfl⟩ := mem_range.1 hx; exact (hR n).1⟩
  have ha_lim : Tendsto L atTop (𝓝 (⨆ n, L n)) := tendsto_atTop_ciSup hLm hbd_a
  have hb_lim : Tendsto R atTop (𝓝 (⨅ n, R n)) := tendsto_atTop_ciInf hRm hbd_b
  have hr_eq : ⨅ n, R n = ⨆ n, L n := by
    have h1 : Tendsto (fun n ↦ R n - L n) atTop (𝓝 ((⨅ n, R n) - ⨆ n, L n)) :=
      hb_lim.sub ha_lim
    exact eq_of_sub_eq_zero (tendsto_nhds_unique h1 hw)
  have hr_ab : ⨆ n, L n ∈ Icc a b :=
    ⟨le_trans (hL 0).1 (le_ciSup hbd_a 0), le_trans (hr_eq ▸ ciInf_le hbd_b 0) (hR 0).2⟩
  have hcw : ContinuousWithinAt f (Icc a b) (⨆ n, L n) := hcont _ hr_ab
  have hain : Tendsto L atTop (𝓝[Icc a b] (⨆ n, L n)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha_lim
      (Eventually.of_forall hL)
  have hbin : Tendsto R atTop (𝓝[Icc a b] (⨆ n, L n)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hr_eq ▸ hb_lim)
      (Eventually.of_forall hR)
  have hfa_lim : Tendsto (fun n ↦ f (L n)) atTop (𝓝 (f (⨆ n, L n))) :=
    Filter.Tendsto.comp hcw.tendsto hain
  have hfb_lim : Tendsto (fun n ↦ f (R n)) atTop (𝓝 (f (⨆ n, L n))) :=
    Filter.Tendsto.comp hcw.tendsto hbin
  have hC1 : C ≤ f (⨆ n, L n) := le_of_tendsto_of_tendsto' tendsto_const_nhds hfb_lim hhi
  have hC2 : f (⨆ n, L n) ≤ C :=
    le_of_tendsto_of_tendsto' hfa_lim tendsto_const_nhds fun n ↦ (hlo n).le
  exact ⟨⨆ n, L n, hr_ab, le_antisymm hC2 hC1, ha_lim, hr_eq ▸ hb_lim,
    fun n ↦ ⟨le_ciSup hbd_a n, hr_eq ▸ ciInf_le hbd_b n⟩⟩

/-- **The textbook bisection theorem**: if `a ≤ b`, the bracket `(a, b)` straddles `C`
(`f a < C ≤ f b`) and `f` is continuous on `[a, b]`, the endpoint sequences and the
midpoint estimates of the bisection all converge to a root: there is `r ∈ [a, b]` with
`f r = C`, and the midpoints are within `(b − a)/2ⁿ⁺¹` of `r` after `n` steps. No
monotonicity of `f` is assumed. -/
theorem bisect_tendsto_root {f : ℝ → ℝ} {C a b : ℝ} (hab : a ≤ b) (hlo : f a < C)
    (hhi : C ≤ f b) (hcont : ContinuousOn f (Icc a b)) :
    ∃ r ∈ Icc a b, f r = C ∧
      Tendsto (fun n ↦ (bisect f C a b n).1) atTop (𝓝 r) ∧
      Tendsto (fun n ↦ (bisect f C a b n).2) atTop (𝓝 r) ∧
      Tendsto (bisectMid f C a b) atTop (𝓝 r) ∧
      ∀ n, |bisectMid f C a b n - r| ≤ (b - a) / 2 ^ (n + 1) := by
  have hstr : f a < C ∧ C ≤ f b := ⟨hlo, hhi⟩
  have hinv := iterate_straddle_invariant f C (mapsTo_bisectStep_straddle f C)
    (fun _ hI ↦ bisectStep_mem_Icc_of_le f C hI) a b hab hstr
  have hwid : Tendsto (fun n ↦ (bisect f C a b n).2 - (bisect f C a b n).1) atTop (𝓝 0) := by
    refine (tendsto_const_div_atTop_nhds_zero_nat (b - a)).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two) |>.congr' ?_
    filter_upwards with n
    rw [bisect_snd_sub_fst f C a b n]
    simp
  obtain ⟨r, hr, hfr, hL, hR, hLR⟩ := exists_root_of_nested_straddle hcont
    (fun n ↦ (hinv n).1) (fun n ↦ (hinv n).2.1) (fun n ↦ (hinv n).2.2.1)
    (fun n ↦ (hinv n).2.2.2.1) (monotone_bisect_fst_of_straddle f C a b hab hstr)
    (antitone_bisect_snd_of_straddle f C a b hab hstr) hwid
  have hLR' : ∀ n, (bisect f C a b n).1 ≤ r ∧ r ≤ (bisect f C a b n).2 := hLR
  have hrate : ∀ n, |bisectMid f C a b n - r| ≤ (b - a) / 2 ^ (n + 1) := by
    intro n
    rw [bisectMid, abs_sub_le_iff, pow_succ, ← div_div, ← bisect_snd_sub_fst f C a b n]
    constructor <;> linarith [(hLR' n).1, (hLR' n).2]
  exact ⟨r, hr, hfr, hL, hR,
    tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg) hrate <|
      tendsto_const_nhds.div_atTop <| (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp
        (tendsto_add_atTop_nat 1),
    hrate⟩

/-- **The threshold theorem, from the straddle form.** At a threshold `σ` of `f` against
`C` on `[lo, hi]` with `lo < σ ≤ hi` (`f x < C ↔ x < σ`, the setting of
`tendsto_bisectMid`) and `f` continuous on the bracket, the bisection estimates converge
to the threshold and the threshold is a root: `f σ = C`. The plain threshold theorem
needs no continuity; continuity is what makes the limit an actual solution. -/
theorem bisect_threshold_root {f : ℝ → ℝ} {C lo hi σ : ℝ} (hloσ : lo < σ) (hσhi : σ ≤ hi)
    (hC : ∀ x ∈ Icc lo hi, f x < C ↔ x < σ) (hcont : ContinuousOn f (Icc lo hi)) :
    f σ = C ∧ Tendsto (bisectMid f C lo hi) atTop (𝓝 σ) := by
  have hmemσ : σ ∈ Icc lo hi := ⟨le_of_lt hloσ, hσhi⟩
  have hmemhi : hi ∈ Icc lo hi := ⟨le_trans (le_of_lt hloσ) hσhi, le_rfl⟩
  have hstr : f lo < C ∧ C ≤ f hi :=
    ⟨(hC lo ⟨le_refl _, le_trans (le_of_lt hloσ) hσhi⟩).2 hloσ,
      not_lt.1 fun hlt ↦ absurd ((hC hi hmemhi).1 hlt) (not_lt.2 hσhi)⟩
  obtain ⟨r, hr_ab, hr_eq, -, -, hmids, -⟩ :=
    bisect_tendsto_root (le_trans (le_of_lt hloσ) hσhi) hstr.1 hstr.2 hcont
  have hσlim : Tendsto (bisectMid f C lo hi) atTop (𝓝 σ) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (abs_bisectMid_sub_le hC hmemσ) ?_
    exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp
      (tendsto_add_atTop_nat 1))
  rw [← tendsto_nhds_unique hmids hσlim]
  exact ⟨hr_eq, hmids⟩

end MathFin
