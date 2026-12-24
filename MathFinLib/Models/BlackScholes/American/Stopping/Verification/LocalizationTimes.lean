/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin, Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.ExitTime

/-!
# Interior stopping-time approximations to first contact

Stop before the price/payoff gap `Z` becomes small, before the driver `W` leaves a bounded
interval, or before the remaining maturity becomes small: the exit of `(Z, W)` from an open set,
capped a little before the horizon. The first contact of `Z` with `0` is the exit of `Z` from
`{0}ᶜ`, also capped (`exitCap`), and these times converge to it.

## Main definitions

* `localizationEps`: the margin `(n+1)⁻¹` of the `n`-th localization.
* `interiorSet`: the pairs `(z, w)` with `z` above `localizationEps n` and `|w|` below `n+1`.
* `interiorRule`: the exit of `(Z, W)` from `interiorSet n`, capped at `T - localizationEps n`.

## Main results

* `localizationEps_pos`, `localizationEps_tendsto`: the margins are positive and tend to `0`.
* `interiorRule_before`: strictly before the interior rule, the three margins hold strictly.
* `interiorRule_at_positive_exit`: at a positive exit time the three margins hold in the closed
  (non-strict) sense.
* `interiorRule_le_contact`: if `Z T = 0`, the interior rule is at most the first contact of `Z`
  with `0`.
* `interiorRule_eventually_after`: for nonnegative `Z`, the interior rules pass each time before the
  first contact.
* `interiorRule_tendsto_contact`: if also `Z T = 0`, they converge to the first contact as `n → ∞`.

## Tags

interior stopping times, localization, first contact approximation, margin, stopping rule,
MSC 60G40, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Stopping

open MeasureTheory Set Filter
open scoped NNReal Topology

/-- The margin `((n : ℝ)+1)⁻¹` of the `n`-th localization. -/
noncomputable def localizationEps (n : ℕ) : ℝ := ((n : ℝ)+1)⁻¹

theorem localizationEps_pos (n : ℕ) : 0 < localizationEps n := by
  unfold localizationEps
  positivity

theorem localizationEps_tendsto : Tendsto localizationEps atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)

variable {Ω : Type*} [MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {Z W : ℝ≥0 → Ω → ℝ}

/-- The open region of the `n`-th localization: `Z` above `localizationEps n` and `|W|` below
`n + 1`. -/
noncomputable def interiorSet (n : ℕ) : Set (ℝ × ℝ) :=
  Ioi (localizationEps n) ×ˢ Metric.ball 0 ((n : ℝ)+1)

theorem isOpen_interiorSet (n : ℕ) : IsOpen (interiorSet n) := isOpen_Ioi.prod Metric.isOpen_ball

theorem mem_interiorSet {n : ℕ} {z w : ℝ} :
    (z, w) ∈ interiorSet n ↔ localizationEps n < z ∧ |w| < (n : ℝ)+1 := by
  rw [interiorSet, prodMk_mem_set_prod_eq, mem_Ioi, mem_ball_zero_iff, Real.norm_eq_abs]

/-- The rule stopping when `(Z, W)` leaves `interiorSet n`, or when the remaining maturity has
fallen to `localizationEps n`. -/
noncomputable def interiorRule (hZ : Adapted 𝓕 Z) (hW : Adapted 𝓕 W)
    (hcZ : ∀ ω, Continuous (fun t => Z t ω)) (hcW : ∀ ω, Continuous (fun t => W t ω))
    (T : ℝ≥0) (n : ℕ) : StoppingRule 𝓕 T :=
  (exitRule (X := fun t ω => (Z t ω, W t ω)) (isOpen_interiorSet n)
    (fun t => (hZ t).prodMk (hW t)) (fun ω => (hcZ ω).prodMk (hcW ω))
    (T-(localizationEps n).toNNReal)).extend tsub_le_self

theorem interiorRule_before (hZ : Adapted 𝓕 Z) (hW : Adapted 𝓕 W)
    (hcZ : ∀ ω, Continuous (fun t => Z t ω)) (hcW : ∀ ω, Continuous (fun t => W t ω))
    {T t : ℝ≥0} {n : ℕ} (ω : Ω) (ht : t < (interiorRule hZ hW hcZ hcW T n).time ω) :
    localizationEps n < Z t ω ∧ |W t ω| < (n : ℝ)+1 ∧
      (t : ℝ)+localizationEps n < T := by
  have hm := mem_interiorSet.1 (mem_of_lt_exitCap (T := T-(localizationEps n).toNNReal)
    (X := fun t ω => (Z t ω, W t ω)) (V := interiorSet n) ht)
  have hT : t < T-(localizationEps n).toNNReal := ht.trans_le (exitCap_le _ _ ω)
  have hT' := NNReal.coe_lt_coe.2 (lt_tsub_iff_right.1 hT)
  rw [NNReal.coe_add, Real.coe_toNNReal _ (localizationEps_pos n).le] at hT'
  exact ⟨hm.1,hm.2,hT'⟩

/-- At a positive exit time the closed margins still hold. The positivity
condition is essential: an initially violated margin causes immediate stopping. -/
theorem interiorRule_at_positive_exit (hZ : Adapted 𝓕 Z) (hW : Adapted 𝓕 W)
    (hcZ : ∀ ω, Continuous (fun t => Z t ω)) (hcW : ∀ ω, Continuous (fun t => W t ω))
    {T : ℝ≥0} {n : ℕ} (ω : Ω)
    (hτ : 0 < (interiorRule hZ hW hcZ hcW T n).time ω) :
    let τ := (interiorRule hZ hW hcZ hcW T n).time ω
    localizationEps n ≤ Z τ ω ∧ |W τ ω| ≤ (n : ℝ)+1 ∧
      (τ : ℝ)+localizationEps n ≤ T := by
  intro τ
  have hsub : interiorSet n ⊆ Ici (localizationEps n) ×ˢ Metric.closedBall 0 ((n : ℝ)+1) :=
    prod_mono Ioi_subset_Ici_self Metric.ball_subset_closedBall
  have hm := mem_of_le_exitCap (T := T-(localizationEps n).toNNReal)
    (X := fun t ω => (Z t ω, W t ω)) (V := interiorSet n) ((hcZ ω).prodMk (hcW ω))
    (isClosed_Ici.prod Metric.isClosed_closedBall) hsub (hsub (mem_of_lt_exitCap hτ)) le_rfl
  rw [prodMk_mem_set_prod_eq, mem_Ici, mem_closedBall_zero_iff, Real.norm_eq_abs] at hm
  have hT : τ ≤ T-(localizationEps n).toNNReal := exitCap_le _ _ ω
  have hle : (localizationEps n).toNNReal ≤ T := (tsub_pos_iff_lt.1 (hτ.trans_le hT)).le
  have hT' := NNReal.coe_le_coe.2 ((le_tsub_iff_right hle).1 hT)
  rw [NNReal.coe_add, Real.coe_toNNReal _ (localizationEps_pos n).le] at hT'
  exact ⟨hm.1,hm.2,hT'⟩

/-- The interior rules stop before the first contact of `Z` with `0`. -/
theorem interiorRule_le_contact (hZ : Adapted 𝓕 Z) (hW : Adapted 𝓕 W)
    (hcZ : ∀ ω, Continuous (fun t => Z t ω)) (hcW : ∀ ω, Continuous (fun t => W t ω))
    {T : ℝ≥0} (hterminal : ∀ ω, Z T ω = 0) (n : ℕ) (ω : Ω) :
    (interiorRule hZ hW hcZ hcW T n).time ω ≤ exitCap T Z {0}ᶜ ω := by
  by_contra! hlt
  have hzero := notMem_compl_iff.1 (notMem_exitCap (T := T) (X := Z) (V := {0}ᶜ)
    isOpen_compl_singleton (hcZ ω) (notMem_compl_iff.2 (hterminal ω)))
  have h := (interiorRule_before hZ hW hcZ hcW ω hlt).1
  rw [mem_singleton_iff.1 hzero] at h
  exact (localizationEps_pos n).not_gt h

/-- If `Z` is nonnegative, then for each time `u` before its first contact with `0` the interior
rules stop after `u` from some `n` on. -/
theorem interiorRule_eventually_after (hZ : Adapted 𝓕 Z) (hW : Adapted 𝓕 W)
    (hcZ : ∀ ω, Continuous (fun t => Z t ω)) (hcW : ∀ ω, Continuous (fun t => W t ω))
    (hnonneg : ∀ t ω, 0 ≤ Z t ω) {T : ℝ≥0} (ω : Ω) {u : ℝ≥0} (hu : u < exitCap T Z {0}ᶜ ω) :
    ∀ᶠ n in atTop, u < (interiorRule hZ hW hcZ hcW T n).time ω := by
  have huT : u < T := hu.trans_le (exitCap_le Z _ ω)
  obtain ⟨a,ha,hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (show (0 : ℝ≥0) ≤ u from zero_le)) (hcZ ω).continuousOn
  have hpos : 0 < Z a ω := (hnonneg a ω).lt_of_ne' <| mem_compl_singleton_iff.1 <|
    mem_of_lt_exitCap (T := T) (X := Z) (V := {0}ᶜ) (ha.2.trans_lt hu)
  obtain ⟨d,hd,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show (0 : ℝ≥0) ≤ u from zero_le)) (hcW ω).abs.continuousOn
  have heps : ∀ᶠ n in atTop, localizationEps n < Z a ω :=
    localizationEps_tendsto.eventually (Iio_mem_nhds hpos)
  have htime : ∀ᶠ n in atTop, localizationEps n < (T : ℝ)-(u : ℝ) :=
    localizationEps_tendsto.eventually (Iio_mem_nhds (sub_pos.mpr (by exact_mod_cast huT)))
  have hradius : ∀ᶠ n : ℕ in atTop, |W d ω| < (n : ℝ)+1 :=
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop |W d ω|)
  filter_upwards [heps,htime,hradius] with n hn ht hnR
  have hT : u < T-(localizationEps n).toNNReal := by
    rw [lt_tsub_iff_right, ← NNReal.coe_lt_coe, NNReal.coe_add,
      Real.coe_toNNReal _ (localizationEps_pos n).le]
    linarith
  refine lt_exitCap (X := fun t ω => (Z t ω, W t ω)) (isOpen_interiorSet n)
    ((hcZ ω).prodMk (hcW ω)) hT fun s hs => mem_interiorSet.2 ⟨?_,?_⟩
  · exact hn.trans_le (hmin (show s ∈ Icc 0 u from ⟨zero_le,hs⟩))
  · exact (hmax (show s ∈ Icc 0 u from ⟨zero_le,hs⟩)).trans_lt hnR

/-- If `Z` is nonnegative and `Z T = 0`, then the interior rules converge to its first contact with
`0`. -/
theorem interiorRule_tendsto_contact (hZ : Adapted 𝓕 Z) (hW : Adapted 𝓕 W)
    (hcZ : ∀ ω, Continuous (fun t => Z t ω)) (hcW : ∀ ω, Continuous (fun t => W t ω))
    (hnonneg : ∀ t ω, 0 ≤ Z t ω) {T : ℝ≥0} (hterminal : ∀ ω, Z T ω = 0) (ω : Ω) :
    Tendsto (fun n => (interiorRule hZ hW hcZ hcW T n).time ω) atTop
      (𝓝 (exitCap T Z {0}ᶜ ω)) := by
  apply tendsto_order.mpr
  constructor
  · intro u hu
    exact interiorRule_eventually_after hZ hW hcZ hcW hnonneg ω hu
  · intro u hu
    exact Eventually.of_forall
        (fun n => (interiorRule_le_contact hZ hW hcZ hcW hterminal n ω).trans_lt hu)

end MathFinLib.BlackScholes.AmericanPut.Stopping
