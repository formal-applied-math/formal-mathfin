/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Probability.Analysis.BisectionStraddle

/-!
# Safeguarded bisection: any proposal point, the enclosure kept

The bisection method (`Probability/Analysis/Bisection.lean`) splits a bracket at its midpoint.
Any other interior point splits it just as well: a bracket `(a, b)` that straddles the level `C`
for `f` (`f a < C ≤ f b`) is replaced by `(t, b)` when `f t < C` and by `(a, t)` otherwise, and the
new bracket straddles again, for every `t` and every `f` (`splitStep` in
`BisectionStraddle.lean`). Root finders with a fast local rate (Newton's method, the secant
method) are such proposals. They carry no global guarantee, but a *safeguard* gives them one: a
proposal outside the open bracket is replaced by the midpoint (`safeguarded`), and every step
then ends with one bisection step (`safeguardedStep`). The proposal can be any function of the
bracket, including a wrong one.

The bracket stays inside the starting bracket and straddling, the iterate stays in the bracket,
and the width at least halves per step, the rate of bisection itself. With `f` continuous the
brackets converge to a root of `f` at the bisection rate, and the iterates with them. The
proposal's own local rate is not part of these statements. The guaranteed rate is one halving
per step; a step evaluates `f` at the safeguarded point and at the midpoint, plus whatever the
proposal itself evaluates (for Newton's method, `f` at the midpoint), so per evaluation the
guarantee is weaker than bisection's.

## Main definitions

* `safeguarded`: a proposal if it lies strictly inside the bracket, else the midpoint.
* `safeguardedStep`: split at the safeguarded proposal, then take one bisection step.
* `safeguardedBracket`, `safeguardedPoint`: the `n`-th bracket and the `n`-th iterate.
* `safeguardedMid`: the `n`-th estimate, the midpoint of the `n`-th bracket.

`splitStep`, which splits a bracket at a chosen point, is in `BisectionStraddle.lean`.

## Main results

* `mapsTo_safeguardedStep_straddle`: a step preserves the straddle.
* `safeguardedBracket_mem`, `safeguardedPoint_mem`, `safeguardedPoint_mem_Icc`: brackets and
  iterates stay in the starting bracket, and each iterate in its bracket.
* `safeguardedBracket_snd_sub_fst_le`: the `n`-th bracket has width at most `(b − a)/2ⁿ`, and one
  step at least halves it (`safeguardedStep_snd_sub_fst_le`).
* `abs_safeguardedMid_sub_le`, `abs_safeguardedPoint_sub_le`: a posteriori bounds. A root `r`
  inside the `n`-th bracket `[Lₙ, Rₙ]` is within `(Rₙ − Lₙ)/2` of the estimate and within
  `Rₙ − Lₙ` of the iterate.
* `safeguarded_tendsto_root`: with `f` continuous, brackets, iterates and midpoints converge to a
  root of `f`, the midpoints within `(b − a)/2ⁿ⁺¹` after `n` steps.

## References

* [R. L. Burden and J. D. Faires, *Numerical Analysis*][BurdenFaires2011], §2.1
* [W. H. Press and others, *Numerical Recipes*][PressEtAlNumericalRecipes],
  3rd ed. (Cambridge University Press, 2007), §9.4 (`rtsafe`): the safeguard idea follows
  `rtsafe`; the implemented scheme differs (its Newton step is always taken from the bracket
  midpoint), so the local quadratic rate is not available for it

## Tags

bisection method, safeguarded Newton, bracketing, root finding, enclosure, MSC 65H05, JEL C63
-/

@[expose] public section

namespace MathFin

open Filter Set Topology

/-- The **safeguarded** point: the proposal `t` when it lies strictly inside the bracket, the
midpoint otherwise. -/
noncomputable def safeguarded (I : ℝ × ℝ) (t : ℝ) : ℝ :=
  if I.1 < t ∧ t < I.2 then t else (I.1 + I.2) / 2

/-- One **safeguarded step** with the proposal `g`: split the bracket at the safeguarded proposal
`g I`, then take one bisection step. -/
noncomputable def safeguardedStep (f : ℝ → ℝ) (C : ℝ) (g : ℝ × ℝ → ℝ) (I : ℝ × ℝ) : ℝ × ℝ :=
  bisectStep f C (splitStep f C (safeguarded I (g I)) I)

/-- The `n`-th **safeguarded bracket** from `(a, b)`. -/
noncomputable def safeguardedBracket (f : ℝ → ℝ) (C : ℝ) (g : ℝ × ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    ℝ × ℝ :=
  (safeguardedStep f C g)^[n] (a, b)

/-- The `n`-th **iterate**: the safeguarded proposal for the `n`-th bracket. -/
noncomputable def safeguardedPoint (f : ℝ → ℝ) (C : ℝ) (g : ℝ × ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ :=
  safeguarded (safeguardedBracket f C g a b n) (g (safeguardedBracket f C g a b n))

/-- The `n`-th **estimate**: the midpoint of the `n`-th safeguarded bracket. -/
noncomputable def safeguardedMid (f : ℝ → ℝ) (C : ℝ) (g : ℝ × ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ :=
  ((safeguardedBracket f C g a b n).1 + (safeguardedBracket f C g a b n).2) / 2

/-- The zeroth safeguarded bracket is the starting bracket. -/
@[simp] lemma safeguardedBracket_zero (f : ℝ → ℝ) (C : ℝ) (g : ℝ × ℝ → ℝ) (a b : ℝ) :
    safeguardedBracket f C g a b 0 = (a, b) := rfl

/-- The `(n + 1)`-th safeguarded bracket is one safeguarded step from the `n`-th. -/
lemma safeguardedBracket_succ (f : ℝ → ℝ) (C : ℝ) (g : ℝ × ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    safeguardedBracket f C g a b (n + 1) =
      safeguardedStep f C g (safeguardedBracket f C g a b n) :=
  Function.iterate_succ_apply' _ _ _

/-- A proposal strictly inside the bracket is kept. -/
lemma safeguarded_of_mem {I : ℝ × ℝ} {t : ℝ} (h : I.1 < t ∧ t < I.2) : safeguarded I t = t := by
  unfold safeguarded
  simp [h]

/-- A proposal not strictly inside the bracket is replaced by the midpoint. -/
lemma safeguarded_of_not_mem {I : ℝ × ℝ} {t : ℝ} (h : ¬(I.1 < t ∧ t < I.2)) :
    safeguarded I t = (I.1 + I.2) / 2 := by
  unfold safeguarded
  simp [h]

/-- The safeguarded point lies in an ordered bracket. -/
lemma safeguarded_mem_Icc {I : ℝ × ℝ} (hI : I.1 ≤ I.2) (t : ℝ) :
    safeguarded I t ∈ Icc I.1 I.2 := by
  unfold safeguarded
  split_ifs with h
  · exact ⟨h.1.le, h.2.le⟩
  · exact ⟨by linarith, by linarith⟩

/-- A safeguarded step keeps a straddling bracket straddling. -/
theorem mapsTo_safeguardedStep_straddle (f : ℝ → ℝ) (C : ℝ) (g : ℝ × ℝ → ℝ) :
    MapsTo (safeguardedStep f C g) {I | f I.1 < C ∧ C ≤ f I.2} {I | f I.1 < C ∧ C ≤ f I.2} :=
  fun _ hI ↦ mapsTo_bisectStep_straddle f C (mapsTo_splitStep_straddle f C _ hI)

/-- A safeguarded step of an ordered bracket gives an ordered sub-bracket. -/
lemma safeguardedStep_mem_Icc (f : ℝ → ℝ) (C : ℝ) (g : ℝ × ℝ → ℝ) {I : ℝ × ℝ}
    (hI : I.1 ≤ I.2) :
    (safeguardedStep f C g I).1 ∈ Icc I.1 I.2 ∧ (safeguardedStep f C g I).2 ∈ Icc I.1 I.2 ∧
      (safeguardedStep f C g I).1 ≤ (safeguardedStep f C g I).2 := by
  obtain ⟨h1, h2, h3⟩ := splitStep_mem_Icc f C (safeguarded_mem_Icc hI (g I))
  set J := splitStep f C (safeguarded I (g I)) I with hJ
  have hm : (J.1 + J.2) / 2 ∈ Icc J.1 J.2 := ⟨by linarith, by linarith⟩
  obtain ⟨k1, k2, k3⟩ := splitStep_mem_Icc f C hm
  rw [safeguardedStep, bisectStep_eq_splitStep, ← hJ]
  exact ⟨⟨h1.1.trans k1.1, k1.2.trans h2.2⟩, ⟨h1.1.trans k2.1, k2.2.trans h2.2⟩, k3⟩

/-- A safeguarded step at least halves an ordered bracket, whatever the proposal. -/
theorem safeguardedStep_snd_sub_fst_le (f : ℝ → ℝ) (C : ℝ) (g : ℝ × ℝ → ℝ) {I : ℝ × ℝ}
    (hI : I.1 ≤ I.2) :
    (safeguardedStep f C g I).2 - (safeguardedStep f C g I).1 ≤ (I.2 - I.1) / 2 := by
  obtain ⟨h1, h2, -⟩ := splitStep_mem_Icc f C (safeguarded_mem_Icc hI (g I))
  rw [safeguardedStep, bisectStep_snd_sub_fst]
  linarith [h1.1, h2.2]

/-- Under a straddled ordered starting bracket, every safeguarded bracket stays inside it,
straddles and is ordered, and its width is at most `(b − a)/2ⁿ`. -/
private lemma safeguardedBracket_invariant (f : ℝ → ℝ) (C : ℝ) (g : ℝ × ℝ → ℝ) (a b : ℝ)
    (hab : a ≤ b) (hstr : f a < C ∧ C ≤ f b) (n : ℕ) :
    (safeguardedBracket f C g a b n).1 ∈ Icc a b ∧ (safeguardedBracket f C g a b n).2 ∈ Icc a b ∧
      f (safeguardedBracket f C g a b n).1 < C ∧ C ≤ f (safeguardedBracket f C g a b n).2 ∧
      (safeguardedBracket f C g a b n).1 ≤ (safeguardedBracket f C g a b n).2 ∧
      (safeguardedBracket f C g a b n).2 - (safeguardedBracket f C g a b n).1 ≤
        (b - a) / 2 ^ n := by
  induction n with
  | zero =>
    rw [safeguardedBracket_zero]
    exact ⟨⟨le_rfl, hab⟩, ⟨hab, le_rfl⟩, hstr.1, hstr.2, hab, by simp⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
    obtain ⟨m1, m2, m3⟩ := safeguardedStep_mem_Icc f C g h5
    have hstr' := mapsTo_safeguardedStep_straddle f C g ⟨h3, h4⟩
    have hw := safeguardedStep_snd_sub_fst_le f C g h5
    rw [safeguardedBracket_succ]
    refine ⟨⟨h1.1.trans m1.1, m1.2.trans h2.2⟩, ⟨h1.1.trans m2.1, m2.2.trans h2.2⟩,
      hstr'.1, hstr'.2, m3, ?_⟩
    rw [pow_succ, ← div_div]
    linarith

/-- Every safeguarded bracket lies inside the starting bracket. -/
theorem safeguardedBracket_mem {f : ℝ → ℝ} {C : ℝ} {g : ℝ × ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hstr : f a < C ∧ C ≤ f b) (n : ℕ) :
    (safeguardedBracket f C g a b n).1 ∈ Icc a b ∧ (safeguardedBracket f C g a b n).2 ∈ Icc a b :=
  ⟨(safeguardedBracket_invariant f C g a b hab hstr n).1,
    (safeguardedBracket_invariant f C g a b hab hstr n).2.1⟩

/-- Every safeguarded bracket straddles the level. -/
theorem safeguardedBracket_straddle {f : ℝ → ℝ} {C : ℝ} {g : ℝ × ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hstr : f a < C ∧ C ≤ f b) (n : ℕ) :
    f (safeguardedBracket f C g a b n).1 < C ∧ C ≤ f (safeguardedBracket f C g a b n).2 :=
  ⟨(safeguardedBracket_invariant f C g a b hab hstr n).2.2.1,
    (safeguardedBracket_invariant f C g a b hab hstr n).2.2.2.1⟩

/-- **The width bound**: the `n`-th safeguarded bracket has width at most `(b − a)/2ⁿ`, the
width of the bisection bracket, whatever the proposal. -/
theorem safeguardedBracket_snd_sub_fst_le {f : ℝ → ℝ} {C : ℝ} {g : ℝ × ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hstr : f a < C ∧ C ≤ f b) (n : ℕ) :
    (safeguardedBracket f C g a b n).2 - (safeguardedBracket f C g a b n).1 ≤ (b - a) / 2 ^ n :=
  (safeguardedBracket_invariant f C g a b hab hstr n).2.2.2.2.2

/-- **The iterate stays in its bracket**, hence in the starting bracket. -/
theorem safeguardedPoint_mem {f : ℝ → ℝ} {C : ℝ} {g : ℝ × ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hstr : f a < C ∧ C ≤ f b) (n : ℕ) :
    safeguardedPoint f C g a b n ∈ Icc (safeguardedBracket f C g a b n).1
      (safeguardedBracket f C g a b n).2 :=
  safeguarded_mem_Icc (safeguardedBracket_invariant f C g a b hab hstr n).2.2.2.2.1 _

/-- **Each step at least halves the bracket**, for every proposal: the bisection rate holds step
by step, not only after `n` steps. -/
theorem safeguardedBracket_succ_snd_sub_fst_le {f : ℝ → ℝ} {C : ℝ} {g : ℝ × ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hstr : f a < C ∧ C ≤ f b) (n : ℕ) :
    (safeguardedBracket f C g a b (n + 1)).2 - (safeguardedBracket f C g a b (n + 1)).1 ≤
      ((safeguardedBracket f C g a b n).2 - (safeguardedBracket f C g a b n).1) / 2 := by
  rw [safeguardedBracket_succ]
  exact safeguardedStep_snd_sub_fst_le f C g
    (safeguardedBracket_invariant f C g a b hab hstr n).2.2.2.2.1

/-- The iterate lies in the starting bracket. -/
theorem safeguardedPoint_mem_Icc {f : ℝ → ℝ} {C : ℝ} {g : ℝ × ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hstr : f a < C ∧ C ≤ f b) (n : ℕ) : safeguardedPoint f C g a b n ∈ Icc a b := by
  have hp := safeguardedPoint_mem (g := g) hab hstr n
  have hm := safeguardedBracket_mem (g := g) hab hstr n
  exact ⟨hm.1.1.trans hp.1, hp.2.trans hm.2.2⟩

/-- The left endpoints of the safeguarded brackets increase. -/
theorem monotone_safeguardedBracket_fst {f : ℝ → ℝ} {C : ℝ} {g : ℝ × ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hstr : f a < C ∧ C ≤ f b) :
    Monotone fun n ↦ (safeguardedBracket f C g a b n).1 :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [safeguardedBracket_succ]
    exact (safeguardedStep_mem_Icc f C g
      (safeguardedBracket_invariant f C g a b hab hstr n).2.2.2.2.1).1.1

/-- The right endpoints of the safeguarded brackets decrease. -/
theorem antitone_safeguardedBracket_snd {f : ℝ → ℝ} {C : ℝ} {g : ℝ × ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hstr : f a < C ∧ C ≤ f b) :
    Antitone fun n ↦ (safeguardedBracket f C g a b n).2 :=
  antitone_nat_of_succ_le fun n ↦ by
    rw [safeguardedBracket_succ]
    exact (safeguardedStep_mem_Icc f C g
      (safeguardedBracket_invariant f C g a b hab hstr n).2.2.2.2.1).2.1.2

/-- **A posteriori bound for the estimate.** A root `r` inside the `n`-th bracket `[Lₙ, Rₙ]` is
within `(Rₙ − Lₙ)/2` of the midpoint estimate. -/
theorem abs_safeguardedMid_sub_le {f : ℝ → ℝ} {C : ℝ} {g : ℝ × ℝ → ℝ} {a b r : ℝ} {n : ℕ}
    (hr : (safeguardedBracket f C g a b n).1 ≤ r ∧ r ≤ (safeguardedBracket f C g a b n).2) :
    |safeguardedMid f C g a b n - r| ≤
      ((safeguardedBracket f C g a b n).2 - (safeguardedBracket f C g a b n).1) / 2 := by
  rw [safeguardedMid, abs_sub_le_iff]
  constructor <;> linarith [hr.1, hr.2]

/-- **A posteriori bound for the iterate.** A root `r` inside the `n`-th bracket `[Lₙ, Rₙ]` is
within `Rₙ − Lₙ` of the iterate, which lies in the bracket. -/
theorem abs_safeguardedPoint_sub_le {f : ℝ → ℝ} {C : ℝ} {g : ℝ × ℝ → ℝ} {a b r : ℝ}
    (hab : a ≤ b) (hstr : f a < C ∧ C ≤ f b) {n : ℕ}
    (hr : (safeguardedBracket f C g a b n).1 ≤ r ∧ r ≤ (safeguardedBracket f C g a b n).2) :
    |safeguardedPoint f C g a b n - r| ≤
      (safeguardedBracket f C g a b n).2 - (safeguardedBracket f C g a b n).1 := by
  have hp := safeguardedPoint_mem (g := g) hab hstr n
  rw [abs_sub_le_iff]
  constructor <;> linarith [hp.1, hp.2, hr.1, hr.2]

/-- **Safeguarded convergence.** If `a ≤ b`, the bracket `(a, b)` straddles `C` and `f` is
continuous on `[a, b]`, then for any proposal `g` the safeguarded brackets, iterates and
estimates converge to a root `r ∈ [a, b]` of `f`, enclosed by every bracket: the estimates within
`(b − a)/2ⁿ⁺¹` and the iterates within `(b − a)/2ⁿ` of `r` after `n` steps. -/
theorem safeguarded_tendsto_root {f : ℝ → ℝ} {C : ℝ} {g : ℝ × ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hlo : f a < C) (hhi : C ≤ f b) (hcont : ContinuousOn f (Icc a b)) :
    ∃ r ∈ Icc a b, f r = C ∧
      Tendsto (fun n ↦ (safeguardedBracket f C g a b n).1) atTop (𝓝 r) ∧
      Tendsto (fun n ↦ (safeguardedBracket f C g a b n).2) atTop (𝓝 r) ∧
      Tendsto (safeguardedPoint f C g a b) atTop (𝓝 r) ∧
      Tendsto (safeguardedMid f C g a b) atTop (𝓝 r) ∧
      (∀ n, (safeguardedBracket f C g a b n).1 ≤ r ∧ r ≤ (safeguardedBracket f C g a b n).2) ∧
      (∀ n, |safeguardedPoint f C g a b n - r| ≤ (b - a) / 2 ^ n) ∧
      ∀ n, |safeguardedMid f C g a b n - r| ≤ (b - a) / 2 ^ (n + 1) := by
  have hstr : f a < C ∧ C ≤ f b := ⟨hlo, hhi⟩
  have hw : Tendsto (fun n ↦ (safeguardedBracket f C g a b n).2 -
      (safeguardedBracket f C g a b n).1) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ ?_) (fun n ↦ safeguardedBracket_snd_sub_fst_le hab hstr n) ?_
    · have h := (safeguardedBracket_invariant f C g a b hab hstr n).2.2.2.2.1
      linarith
    · exact (tendsto_const_div_atTop_nhds_zero_nat (b - a)).comp
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two) |>.congr fun n ↦ by simp
  obtain ⟨r, hr, hfr, hL, hR, hLR⟩ := exists_root_of_nested_straddle hcont
    (fun n ↦ (safeguardedBracket_mem hab hstr n).1) (fun n ↦ (safeguardedBracket_mem hab hstr n).2)
    (fun n ↦ (safeguardedBracket_straddle hab hstr n).1)
    (fun n ↦ (safeguardedBracket_straddle hab hstr n).2)
    (monotone_safeguardedBracket_fst hab hstr) (antitone_safeguardedBracket_snd hab hstr) hw
  have hbd : ∀ n, (safeguardedBracket f C g a b n).2 - (safeguardedBracket f C g a b n).1 ≤
      (b - a) / 2 ^ n := fun n ↦ safeguardedBracket_snd_sub_fst_le hab hstr n
  have hpt : ∀ n, |safeguardedPoint f C g a b n - r| ≤ (b - a) / 2 ^ n := fun n ↦
    (abs_safeguardedPoint_sub_le hab hstr (hLR n)).trans (hbd n)
  have hmid : ∀ n, |safeguardedMid f C g a b n - r| ≤ (b - a) / 2 ^ (n + 1) := fun n ↦
    (abs_safeguardedMid_sub_le (hLR n)).trans (by rw [pow_succ, ← div_div]; linarith [hbd n])
  have hzero : Tendsto (fun n : ℕ ↦ (b - a) / 2 ^ n) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (b - a)).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two) |>.congr fun n ↦ by simp
  refine ⟨r, hr, hfr, hL, hR, ?_, ?_, hLR, hpt, hmid⟩
  · exact tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg) hpt hzero
  · refine tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg) hmid ?_
    exact tendsto_const_nhds.div_atTop <| (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp
      (tendsto_add_atTop_nat 1)

end MathFin
