/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon, Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.ContinuousMap.Ordered

/-!
# The Skorokhod map on continuous paths

For a continuous path `f` on a compact horizon `[0, H]`, the Skorokhod problem at the zero floor
asks for a nondecreasing continuous `k`, the regulator, with `k 0 = 0`, such that `f + k` stays
nonnegative and `k` grows only while `f + k` is at the floor. Its solution is the running
negative part of `f`,

  `k t = sup_{s ≤ t} max (-f s) 0`,

and the reflected path is `Γ f = f + k`. This file proves, for every continuous `f`, with no
probability in sight, the facts every reflected process rests on:

* the regulator is continuous, nondecreasing, causal, attained at a time `s ≤ t`, and flat where the
  reflected path is positive;
* the Skorokhod problem has exactly one solution (`IsRegulator.eq_regulatorCM`): any regulator
  of `f` is this running maximum;
* the map is `2`-Lipschitz in the supremum norm, on the vector paths of any finite coordinate set
  with any subset of coordinates reflected (`productReflection_lipschitz`), with a constant that
  does not grow with the number of coordinates.

## Main definitions

* `MathFinLib.Skorokhod.HorizonTime`: the compact time interval `[0, H]`.
* `MathFinLib.Skorokhod.regulator`, `MathFinLib.Skorokhod.regulatorCM`: the running negative-part
  maximum, as a function and as a continuous map.
* `MathFinLib.Skorokhod.reflection`: the Skorokhod map `Γ f = f + regulator f`.
* `MathFinLib.Skorokhod.IsRegulator`: the Skorokhod problem for `f` with regulator `k`.
* `MathFinLib.Skorokhod.productReflection`: the map on vector paths, reflecting a chosen set of
  coordinates.

## Main results

* `MathFinLib.Skorokhod.reflection_nonneg`: `Γ f ≥ 0` and `regulator f ≥ 0`.
* `MathFinLib.Skorokhod.regulator_monotone`, `MathFinLib.Skorokhod.regulator_flat`: the regulator
  increases only where the reflected path is at the floor.
* `MathFinLib.Skorokhod.IsRegulator.eq_regulatorCM`, `MathFinLib.Skorokhod.isRegulator_regulatorCM`,
  `MathFinLib.Skorokhod.existsUnique_isRegulator`: the Skorokhod problem has a unique solution.
* `MathFinLib.Skorokhod.reflection_error`: `|Γ f t - Γ g t| ≤ 2 δ` when `|f - g| ≤ δ` up to `t`.
* `MathFinLib.Skorokhod.reflection_comp`: the reflection at the end of a path read through a
  change of
  time is the reflection of the original path at its own end.
* `MathFinLib.Skorokhod.lipschitzWith_reflection_apply`: `f ↦ Γ f t` is `2`-Lipschitz.
* `MathFinLib.Skorokhod.productReflection_lipschitz`: the product map is `2`-Lipschitz in the
  supremum norm.

## Source

The definitions, the running-maximum estimates and the Lipschitz bounds are Anoop R. Menon's, from
MindFormal (commit `f21542b`, `MindFormal/Tools/Skorokhod.lean`, Apache-2.0). Changes in this port:
the names live in `MathFinLib.Skorokhod` and drop the word `floor`; the last-contact lemma
`exists_last_contact` is his `scalar_last_contact`; the uniqueness of the regulator
(`IsRegulator.eq_regulatorCM`) is new, proved by the last-contact argument from the explicit
formula, where MindFormal compares two solutions of the reflected integral equation; the restart at
a nonzero time (`SkorokhodShift`) and the zero-path identity are not ported.

## References

* [A. V. Skorokhod, *Stochastic equations for diffusion processes in a bounded
  region*][Skorokhod1961]
* [P.-L. Lions, A.-S. Sznitman, *Stochastic differential equations with reflecting boundary
  conditions*][LionsSznitman1984]
* [A. R. Menon, *MindFormal*][MenonMindFormal], `MindFormal/Tools/Skorokhod.lean`

## Tags

Skorokhod problem, Skorokhod map, reflected path, regulator, running maximum, Lipschitz map,
MSC 60J65, MSC 60H10
-/

@[expose] public section

noncomputable section

namespace MathFinLib.Skorokhod

open Set

/-- The compact time interval on a finite real horizon. -/
abbrev HorizonTime (H : ℝ) := Set.Icc (0 : ℝ) H

/-- The running negative-part maximum of a continuous path, written on a fixed compact domain by
stopping every time argument at `t`. For `H ≥ 0` this is the supremum of `max (-f s) 0` over
`0 ≤ s ≤ t`. -/
def regulator {H : ℝ} (f : C(HorizonTime H, ℝ)) (t : HorizonTime H) : ℝ :=
  sSup ((fun s : HorizonTime H ↦ max (-(f (min s t))) 0) '' Set.univ)

/-- The regulator of a continuous path is continuous in time. -/
theorem regulator_continuous {H : ℝ} (f : C(HorizonTime H, ℝ)) :
    Continuous (regulator f) := by
  apply isCompact_univ.continuous_sSup
  fun_prop

/-- The minimal floor correction as a continuous map. -/
def regulatorCM {H : ℝ} (f : C(HorizonTime H, ℝ)) : C(HorizonTime H, ℝ) :=
  ⟨regulator f, regulator_continuous f⟩

/-- The scalar Skorokhod map `Γ` at the zero floor: the path plus its regulator. -/
def reflection {H : ℝ} (f : C(HorizonTime H, ℝ)) : C(HorizonTime H, ℝ) :=
  f + regulatorCM f

/-- The regulator at `t` dominates `max (-f s) 0` at every time `s ≤ t`. -/
theorem le_regulator {H : ℝ} (f : C(HorizonTime H, ℝ))
    (s t : HorizonTime H) (hst : s ≤ t) :
    max (-(f s)) 0 ≤ regulator f t := by
  apply le_csSup (isCompact_univ.bddAbove_image (by fun_prop))
  exact ⟨s, Set.mem_univ s, by simp [min_eq_left hst]⟩

/-- A nonnegative bound `A` on `-f` up to `t` bounds the regulator at `t`: the upper half of the
running-maximum formula. -/
theorem regulator_le {H : ℝ} (f : C(HorizonTime H, ℝ))
    (t : HorizonTime H) {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ s, s ≤ t → -(f s) ≤ A) : regulator f t ≤ A := by
  unfold regulator
  refine csSup_le ?_ ?_
  · exact ⟨max (-(f t)) 0, t, Set.mem_univ t, by simp⟩
  · rintro _ ⟨s, _, rfl⟩
    exact max_le (hf _ (min_le_right _ _)) hA

/-- For every continuous path and every time, the regulator and the reflected path are
nonnegative. The path is not assumed to stay above the floor. -/
theorem reflection_nonneg {H : ℝ} (f : C(HorizonTime H, ℝ))
    (t : HorizonTime H) : 0 ≤ regulator f t ∧ 0 ≤ reflection f t := by
  have h := le_regulator f t t le_rfl
  have h0 := le_max_right (-(f t)) 0
  have hf := le_max_left (-(f t)) 0
  change 0 ≤ regulator f t ∧ 0 ≤ f t + regulator f t
  constructor <;> linarith

/-- The regulator of a continuous path is nondecreasing: its sign is derived from its formula,
not supplied as a hypothesis. -/
theorem regulator_monotone {H : ℝ} (f : C(HorizonTime H, ℝ)) :
    Monotone (regulator f) := by
  intro s t hst
  apply regulator_le f s (reflection_nonneg f t).1
  intro u hus
  exact (le_max_left _ _).trans (le_regulator f u t (hus.trans hst))

/-- If `H ≥ 0` and the path starts at `f 0 ≥ 0`, its regulator starts at zero and reflection
preserves the initial value. -/
theorem reflection_initial {H : ℝ} (hH : 0 ≤ H)
    (f : C(HorizonTime H, ℝ)) (hf : 0 ≤ f ⟨0, le_rfl, hH⟩) :
    regulator f ⟨0, le_rfl, hH⟩ = 0 ∧
      reflection f ⟨0, le_rfl, hH⟩ = f ⟨0, le_rfl, hH⟩ := by
  have he : regulator f ⟨0, le_rfl, hH⟩ = 0 := by
    apply le_antisymm
    · apply regulator_le f _ le_rfl
      intro s hs
      have hs0 : s = ⟨0, le_rfl, hH⟩ := Subtype.ext (le_antisymm hs s.property.1)
      simpa [hs0] using neg_nonpos.mpr hf
    · exact (reflection_nonneg f _).1
  refine ⟨he, ?_⟩
  change f _ + regulator f _ = f _
  rw [he, add_zero]

/-- At any time `t` the regulator is attained, as `max (-f s) 0` at some `s ≤ t`: compactness,
not differentiability. -/
theorem regulator_attained {H : ℝ} (f : C(HorizonTime H, ℝ))
    (t : HorizonTime H) :
    ∃ s, s ≤ t ∧ regulator f t = max (-(f s)) 0 := by
  obtain ⟨s, _, hs⟩ := isCompact_univ.exists_sSup_image_eq
    (show (Set.univ : Set (HorizonTime H)).Nonempty from ⟨t, Set.mem_univ t⟩)
    (show ContinuousOn (fun s : HorizonTime H ↦ max (-(f (min s t))) 0) Set.univ
      from by fun_prop)
  exact ⟨min s t, min_le_right _ _, hs⟩

/-- **The regulator is flat where the reflected path is positive.** If `Γ f > 0` on `[a, b]` the
regulator has the same value at `a` and `b`; contacts elsewhere may occur infinitely often. -/
theorem regulator_flat {H : ℝ} (f : C(HorizonTime H, ℝ))
    (a b : HorizonTime H) (hab : a ≤ b)
    (hpos : ∀ t ∈ Set.Icc a b, 0 < reflection f t) :
    regulator f a = regulator f b := by
  apply le_antisymm (regulator_monotone f hab)
  obtain ⟨s, hsb, hs⟩ := regulator_attained f b
  by_cases hsa : s ≤ a
  · rw [hs]
    exact le_regulator f s a hsa
  · have has : a ≤ s := (lt_of_not_ge hsa).le
    by_cases hz : regulator f b = 0
    · rw [hz]
      exact (reflection_nonneg f a).1
    · have hp : 0 < regulator f b :=
        lt_of_le_of_ne (reflection_nonneg f b).1 (Ne.symm hz)
      have hsneg : 0 < -(f s) := by
        rw [hs] at hp
        exact (lt_max_iff.mp hp).resolve_right (lt_irrefl _)
      rw [max_eq_left hsneg.le] at hs
      have hmono := regulator_monotone f hsb
      have hpositive := hpos s ⟨has, hsb⟩
      change 0 < f s + regulator f s at hpositive
      linarith

/-- **Causality and the one-Lipschitz bound of the regulator.** If `|f s - g s| ≤ δ` for all
`s ≤ t`, the regulators at `t` differ by at most `δ`. -/
theorem regulator_error {H : ℝ} (f g : C(HorizonTime H, ℝ))
    (t : HorizonTime H) {δ : ℝ} (hd : 0 ≤ δ)
    (hfg : ∀ s, s ≤ t → |f s - g s| ≤ δ) :
    |regulator f t - regulator g t| ≤ δ := by
  have bound (f g : C(HorizonTime H, ℝ))
      (hfg : ∀ s, s ≤ t → |f s - g s| ≤ δ) :
      regulator f t ≤ regulator g t + δ := by
    apply regulator_le f t (add_nonneg (reflection_nonneg g t).1 hd)
    intro s hs
    have hg := (le_max_left _ _).trans (le_regulator g s t hs)
    have hf := (abs_le.mp (hfg s hs)).1
    linarith
  have h1 := bound f g hfg
  have h2 := bound g f (fun s hs ↦ by simpa [abs_sub_comm] using hfg s hs)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **The pathwise Lipschitz bound of the Skorokhod map.** A uniform input difference at most
`δ` through `t` gives a reflected difference at most `2 δ` at `t`. -/
theorem reflection_error {H : ℝ} (f g : C(HorizonTime H, ℝ))
    (t : HorizonTime H) {δ : ℝ} (hd : 0 ≤ δ)
    (hfg : ∀ s, s ≤ t → |f s - g s| ≤ δ) :
    |reflection f t - reflection g t| ≤ 2 * δ := by
  have h1 := hfg t le_rfl
  have h2 := regulator_error f g t hd hfg
  change |(f t + regulator f t) - (g t + regulator g t)| ≤ 2 * δ
  rw [show (f t + regulator f t) - (g t + regulator g t) =
      (f t - g t) + (regulator f t - regulator g t) by ring]
  exact (abs_add_le _ _).trans (by linarith)

/-- Evaluation of the Skorokhod map at a fixed time is `2`-Lipschitz for the uniform norm. -/
theorem lipschitzWith_reflection_apply {H : ℝ} (t : HorizonTime H) :
    LipschitzWith 2 fun f : C(HorizonTime H, ℝ) ↦ reflection f t := by
  refine LipschitzWith.of_dist_le_mul fun f g ↦ ?_
  rw [Real.dist_eq]
  simpa using reflection_error f g t dist_nonneg fun s _ ↦ by
    simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := f) (g := g) s

/-! ### Last contact, and uniqueness of the regulator -/

/-- **Last contact.** A continuous path on `[0, H]` that starts at or below a level `c` and ends
above it at `t` has a last contact with `c` before `t`, and stays at or above `c` from then to
`t`. -/
theorem exists_last_contact {H c : ℝ} (hH : 0 ≤ H)
    (d : C(HorizonTime H, ℝ)) (t : HorizonTime H)
    (h0 : d ⟨0, le_rfl, hH⟩ ≤ c) (ht : c < d t) :
    ∃ s : HorizonTime H, s ≤ t ∧ d s = c ∧ ∀ u ∈ Icc s t, c ≤ d u := by
  let g := d.IccExtend hH
  have hg : Continuous g := g.continuous
  have he (u : HorizonTime H) : g u = d u := Set.IccExtend_val hH d u
  have hn : ({s : HorizonTime H | s ≤ t ∧ d s = c} : Set _).Nonempty := by
    obtain ⟨r, hr, heq⟩ := intermediate_value_Icc t.property.1 hg.continuousOn
      (show c ∈ Icc (g 0) (g t) from ⟨by rw [he ⟨0, le_rfl, hH⟩]; exact h0,
        by rw [he]; exact ht.le⟩)
    let s : HorizonTime H := ⟨r, hr.1, hr.2.trans t.property.2⟩
    exact ⟨s, hr.2, (he s).symm.trans heq⟩
  have hc : IsCompact {s : HorizonTime H | s ≤ t ∧ d s = c} :=
    (isClosed_Iic.inter (isClosed_eq d.continuous continuous_const)).isCompact
  obtain ⟨s, hs, hmax⟩ := hc.exists_isMaxOn hn continuous_subtype_val.continuousOn
  refine ⟨s, hs.1, hs.2, fun u hu ↦ ?_⟩
  by_contra hh
  have hul : d u < c := lt_of_not_ge hh
  obtain ⟨r, hr, heq⟩ := intermediate_value_Icc hu.2 hg.continuousOn
    (show c ∈ Icc (g u) (g t) from ⟨by rw [he]; exact hul.le,
      by rw [he]; exact ht.le⟩)
  let v : HorizonTime H := ⟨r, u.property.1.trans hr.1, hr.2.trans t.property.2⟩
  have hv : d v = c := (he v).symm.trans heq
  have huv : (u : ℝ) < v := lt_of_le_of_ne hr.1 (by
    intro heq'
    have huv' : u = v := Subtype.ext heq'
    rw [huv', hv] at hul
    exact (lt_irrefl c) hul)
  have hvs : (v : ℝ) ≤ s := hmax ⟨hr.2, hv⟩
  exact (not_lt_of_ge hvs) (lt_of_le_of_lt hu.1 huv)

/-- **The Skorokhod problem at the zero floor.** A path `k` is a regulator of `f` on `[0, H]` if it
starts at `0`, is nondecreasing, keeps `f + k` nonnegative, and is constant on every interval where
`f + k` is positive. -/
structure IsRegulator {H : ℝ} (hH : 0 ≤ H) (f k : C(HorizonTime H, ℝ)) : Prop where
  /-- The regulator starts at zero. -/
  initial : k ⟨0, le_rfl, hH⟩ = 0
  /-- The regulator is nondecreasing. -/
  monotone : Monotone k
  /-- The corrected path stays nonnegative. -/
  nonneg : ∀ t, 0 ≤ f t + k t
  /-- The regulator is flat on any interval where the corrected path is positive. -/
  flat : ∀ a b, a ≤ b → (∀ t ∈ Set.Icc a b, 0 < f t + k t) → k a = k b

/-- **The running maximum solves the Skorokhod problem**, for a path starting at or above the
floor. -/
theorem isRegulator_regulatorCM {H : ℝ} (hH : 0 ≤ H) (f : C(HorizonTime H, ℝ))
    (hf : 0 ≤ f ⟨0, le_rfl, hH⟩) : IsRegulator hH f (regulatorCM f) where
  initial := (reflection_initial hH f hf).1
  monotone := regulator_monotone f
  nonneg t := (reflection_nonneg f t).2
  flat a b hab hpos := regulator_flat f a b hab hpos

/-- **Uniqueness for the Skorokhod problem.** Every regulator of `f` is the running maximum
`regulatorCM f`. -/
theorem IsRegulator.eq_regulatorCM {H : ℝ} {hH : 0 ≤ H} {f k : C(HorizonTime H, ℝ)}
    (hk : IsRegulator hH f k) : k = regulatorCM f := by
  have hf : 0 ≤ f ⟨0, le_rfl, hH⟩ := by simpa [hk.initial] using hk.nonneg ⟨0, le_rfl, hH⟩
  have hr0 := (reflection_initial hH f hf).1
  ext t
  apply le_antisymm
  · by_contra hlt
    have hlt : regulator f t < k t := lt_of_not_ge hlt
    have hcpos : 0 < k t - regulator f t := sub_pos.mpr hlt
    have h0 : (k - regulatorCM f) ⟨0, le_rfl, hH⟩ ≤ (k t - regulator f t) / 2 := by
      change k ⟨0, le_rfl, hH⟩ - regulator f ⟨0, le_rfl, hH⟩ ≤ _
      rw [hk.initial, hr0]
      linarith
    obtain ⟨s, hst, hs, hafter⟩ := exists_last_contact hH (k - regulatorCM f) t h0
      (by change (k t - regulator f t) / 2 < k t - regulator f t; linarith)
    have hxs : ∀ u ∈ Icc s t, 0 < f u + k u := by
      intro u hu
      have h1 := hafter u hu
      have h2 := (reflection_nonneg f u).2
      change (k t - regulator f t) / 2 ≤ k u - regulator f u at h1
      change 0 ≤ f u + regulator f u at h2
      linarith
    have hks := hk.flat s t hst hxs
    have hmono := regulator_monotone f hst
    change k s - regulator f s = (k t - regulator f t) / 2 at hs
    linarith
  · have hk0 : 0 ≤ k t := by
      have := hk.monotone (show (⟨0, le_rfl, hH⟩ : HorizonTime H) ≤ t from t.2.1)
      rwa [hk.initial] at this
    change regulator f t ≤ k t
    refine regulator_le f t hk0 fun s hs ↦ ?_
    have h := hk.nonneg s
    have := hk.monotone hs
    linarith

/-- **The Skorokhod problem has exactly one solution**, for a path starting at or above the
floor: its regulator is the running maximum. -/
theorem existsUnique_isRegulator {H : ℝ} (hH : 0 ≤ H) (f : C(HorizonTime H, ℝ))
    (hf : 0 ≤ f ⟨0, le_rfl, hH⟩) : ∃! k, IsRegulator hH f k :=
  ⟨regulatorCM f, isRegulator_regulatorCM hH f hf, fun _ hk ↦ hk.eq_regulatorCM⟩

/-! ### Reflection along a change of time -/

/-- **Reflection depends on the past through a change of time.** If a path `f` up to `t₀` is a path
`g` read through a map `c` sending `[0, t₀]` onto `[0, t₁]` (and `t₀` to `t₁`), then the reflections
agree: `Γ f t₀ = Γ g t₁`. The regulator is a running maximum, so only the set of values met up to
the end matters. -/
theorem reflection_comp {H K : ℝ} (f : C(HorizonTime H, ℝ)) (g : C(HorizonTime K, ℝ))
    (t₀ : HorizonTime H) (t₁ : HorizonTime K) (c : HorizonTime H → HorizonTime K)
    (hf : ∀ s ≤ t₀, f s = g (c s)) (hle : ∀ s ≤ t₀, c s ≤ t₁)
    (hsurj : ∀ r ≤ t₁, ∃ s ≤ t₀, c s = r) (he : c t₀ = t₁) :
    reflection f t₀ = reflection g t₁ := by
  have hr : regulator f t₀ = regulator g t₁ := by
    refine le_antisymm (regulator_le f t₀ (reflection_nonneg g t₁).1 fun s hs ↦ ?_)
      (regulator_le g t₁ (reflection_nonneg f t₀).1 fun r hr ↦ ?_)
    · rw [hf s hs]
      exact (le_max_left _ _).trans (le_regulator g (c s) t₁ (hle s hs))
    · obtain ⟨s, hs, rfl⟩ := hsurj r hr
      rw [← hf s hs]
      exact (le_max_left _ _).trans (le_regulator f s t₀ hs)
  change f t₀ + regulator f t₀ = g t₁ + regulator g t₁
  rw [hr, hf t₀ le_rfl, he]

/-! ### Product reflection of vector paths -/

/-- A continuous coordinate read of a vector-valued path. -/
def pathCoordinate {H : ℝ} {I : Type*} (f : C(HorizonTime H, I → ℝ))
    (i : I) : C(HorizonTime H, ℝ) := ⟨fun t ↦ f t i, by fun_prop⟩

/-- Product reflection applies the zero-floor map exactly to the coordinates marked by `reflect`
and the identity to every other coordinate. -/
def productReflection {H : ℝ} {I : Type*} (reflect : I → Bool)
    (f : C(HorizonTime H, I → ℝ)) : C(HorizonTime H, I → ℝ) :=
  ContinuousMap.pi (fun i ↦ if reflect i then reflection (pathCoordinate f i)
    else pathCoordinate f i)

/-- For a finite coordinate set, any subset of reflected coordinates, and an input sup-norm
difference at most `δ` through `t`, the product-reflected paths differ by at most `2 δ` at `t`.
Unreflected coordinates are kept. -/
theorem productReflection_error {H : ℝ} {I : Type*} [Fintype I]
    (reflect : I → Bool) (f g : C(HorizonTime H, I → ℝ))
    (t : HorizonTime H) {δ : ℝ} (hd : 0 ≤ δ)
    (hfg : ∀ s, s ≤ t → ‖f s - g s‖ ≤ δ) :
    ‖productReflection reflect f t - productReflection reflect g t‖ ≤ 2 * δ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hb (s : HorizonTime H) (hs : s ≤ t) : |f s i - g s i| ≤ δ :=
    (pi_norm_le_iff_of_nonneg hd).mp (hfg s hs) i
  cases hi : reflect i
  · have he : |f t i - g t i| ≤ 2 * δ := (hb t le_rfl).trans (by linarith)
    simpa [productReflection, hi, pathCoordinate, Real.norm_eq_abs] using he
  · simpa [productReflection, hi, Real.norm_eq_abs] using
      (reflection_error (pathCoordinate f i) (pathCoordinate g i) t hd hb)

/-- **The product Skorokhod map is two-Lipschitz** in the uniform metric on continuous vector
paths, on a finite coordinate set and any finite horizon. The constant does not grow with the
number of coordinates. -/
theorem productReflection_lipschitz {H : ℝ} {I : Type*} [Fintype I]
    (reflect : I → Bool) : LipschitzWith 2 (@productReflection H I reflect) := by
  refine LipschitzWith.of_dist_le_mul fun f g ↦ ?_
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro t
  rw [dist_eq_norm]
  apply productReflection_error reflect f g t (dist_nonneg (x := f) (y := g))
  intro s _
  simpa only [dist_eq_norm] using (ContinuousMap.dist_apply_le_dist (f := f) (g := g) s)

/-- Every coordinate selected for reflection is nonnegative at every time; the others are the
original coordinates. -/
theorem productReflection_coordinates {H : ℝ} {I : Type*}
    (reflect : I → Bool) (f : C(HorizonTime H, I → ℝ)) (t : HorizonTime H) (i : I) :
    (reflect i = true → 0 ≤ productReflection reflect f t i) ∧
    (reflect i = false → productReflection reflect f t i = f t i) := by
  constructor
  · intro hi
    simpa [productReflection, hi] using (reflection_nonneg (pathCoordinate f i) t).2
  · intro hi
    simp [productReflection, hi, pathCoordinate]

/-- If every coordinate marked for reflection starts nonnegative, product reflection preserves
the whole starting vector. Unreflected coordinates carry no sign condition. -/
theorem productReflection_initial {H : ℝ} {I : Type*} (hH : 0 ≤ H)
    (reflect : I → Bool) (f : C(HorizonTime H, I → ℝ))
    (hf : ∀ i, reflect i = true → 0 ≤ f ⟨0, le_rfl, hH⟩ i) :
    productReflection reflect f ⟨0, le_rfl, hH⟩ = f ⟨0, le_rfl, hH⟩ := by
  funext i
  cases hi : reflect i
  · exact (productReflection_coordinates reflect f _ i).2 hi
  · have he := (reflection_initial hH (pathCoordinate f i) (hf i hi)).2
    simpa [productReflection, hi, pathCoordinate] using he

end MathFinLib.Skorokhod
