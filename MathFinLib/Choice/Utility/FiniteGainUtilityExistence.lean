/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Choice.Utility.FiniteGainUtility
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Existence of positive optimal wealth in a finite market

A strictly positive pricing probability bounds the nonnegative wealths attainable at a
fixed initial capital. The budget set is closed, so its nonnegative part is compact.
Positive initial capital supplies a cash position with strictly positive wealth.

For a utility going to minus infinity at zero, use the continuous product of the
exponentiated state utilities, extended by zero at zero wealth. For a continuous concave
utility with infinite right derivative at zero, mix a boundary wealth with cash. The gain
at any zero coordinate then exceeds the combined possible loss at the other coordinates.

## Main results

* `isCompact_nonneg_wealthsFromGains`: the nonnegative attainable wealths are compact.
* `exists_isMaxOn_expectedUtility_of_tendsto_atBot`: existence with utility tending to
  minus infinity at zero.
* `exists_isMaxOn_expectedUtility_of_infinite_slope`: existence with a finite continuous
  boundary value and infinite right derivative there.
* `exists_isMaxOn_expectedUtility_of_inada`: the same under the Inada limit of the
  marginal utility.
* `exists_isMaxOn_sqrtUtility`: application to square-root utility.

## References

* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  §3.1 and §3.3.

## Tags

portfolio optimization, incomplete markets, Inada condition, positive terminal wealth,
MSC 91B16, MSC 91G10, JEL D81, JEL G11
-/

@[expose] public section

namespace MathFinLib

open Filter Set
open scoped Topology

variable {Ω : Type*} [Fintype Ω] {G : Submodule ℝ (Ω → ℝ)} {w : ℝ}
  {p q : Ω → ℝ} {u : ℝ → ℝ}

/-- Every nonnegative attainable wealth lies in a compact budget set when a strictly
positive pricing vector exists. The bound at state `ω` is `w / q ω`. -/
theorem isCompact_nonneg_wealthsFromGains (hq : q ∈ pricingProbVectorsForGains G)
    (hqpos : ∀ ω, 0 < q ω) :
    IsCompact (wealthsFromGains G w ∩ {X | ∀ ω, 0 ≤ X ω}) := by
  refine (isCompact_Icc (a := (0 : Ω → ℝ)) (b := fun ω ↦ w / q ω)).of_isClosed_subset ?_ ?_
  · refine (G.isClosed_of_finiteDimensional.preimage
        (continuous_id.sub continuous_const)).inter ?_
    rw [show {X : Ω → ℝ | ∀ ω, 0 ≤ X ω} = ⋂ ω, (fun X : Ω → ℝ ↦ X ω) ⁻¹' Ici 0 by
      ext X
      simp]
    exact isClosed_iInter fun ω ↦ isClosed_Ici.preimage (continuous_apply ω)
  · intro X hX
    refine ⟨hX.2, fun ω ↦ (le_div_iff₀ (hqpos ω)).2 ?_⟩
    rw [mul_comm, ← sum_mul_eq_capital_of_mem_wealthsFromGains hq hX.1]
    exact Finset.single_le_sum (fun i _ ↦ mul_nonneg (hq.1 i) (hX.2 i)) (Finset.mem_univ ω)

private theorem continuousOn_expectedUtility (hu : ContinuousOn u (Ici 0)) :
    ContinuousOn (fun X : Ω → ℝ ↦ expectedUtility Finset.univ (u ∘ X) p)
      {X | ∀ ω, 0 ≤ X ω} := by
  unfold expectedUtility
  exact continuousOn_finsetSum _ fun ω _ ↦
    continuousOn_const.mul (hu.comp (continuous_apply ω).continuousOn fun X hX ↦ hX ω)

/-- If utility is continuous on positive wealth and tends to minus infinity at zero, a
positive maximizer exists at every positive capital in a finite arbitrage-free gains
market. The maximization only compares strictly positive wealths. -/
theorem exists_isMaxOn_expectedUtility_of_tendsto_atBot
    (hp : ∀ ω, 0 < p ω) (hu : ContinuousOn u (Ioi 0))
    (hbot : Tendsto u (𝓝[>] (0 : ℝ)) atBot)
    (hq : q ∈ pricingProbVectorsForGains G) (hqpos : ∀ ω, 0 < q ω) (hw : 0 < w) :
    ∃ X ∈ wealthsFromGains G w ∩ {Y | ∀ ω, 0 < Y ω},
      IsMaxOn (fun Y ↦ expectedUtility Finset.univ (u ∘ Y) p)
        (wealthsFromGains G w ∩ {Y | ∀ ω, 0 < Y ω}) X := by
  classical
  let v (x : ℝ) := if 0 < x then Real.exp (u x) else 0
  let objective (X : Ω → ℝ) := ∏ ω, v (X ω) ^ p ω
  have hvcont : ContinuousOn v (Ici 0) := by
    intro x hx
    rcases eq_or_lt_of_le (show 0 ≤ x from hx) with rfl | hpos
    · rw [← insert_Ioi, continuousWithinAt_insert_self]
      change Tendsto v (𝓝[>] 0) (𝓝 (v 0))
      rw [show v 0 = 0 by simp [v]]
      refine (Real.tendsto_exp_atBot.comp hbot).congr' ?_
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with x hx
      exact (ite_eq_left (show 0 < x from hx)).symm
    · have he : ContinuousAt (fun x ↦ Real.exp (u x)) x :=
        Real.continuous_exp.continuousAt.comp ((hu x hpos).continuousAt (Ioi_mem_nhds hpos))
      have hev : (fun x ↦ Real.exp (u x)) =ᶠ[𝓝 x] v := by
        filter_upwards [Ioi_mem_nhds hpos] with t ht
        exact (ite_eq_left (show 0 < t from ht)).symm
      exact (he.congr hev).continuousWithinAt
  let K := wealthsFromGains G w ∩ {Y | ∀ ω, 0 ≤ Y ω}
  have hcash : (fun _ ↦ w) ∈ K := ⟨const_mem_wealthsFromGains G w, fun _ ↦ hw.le⟩
  have hcont : ContinuousOn objective K := by
    refine continuousOn_finsetProd _ fun ω _ ↦ ?_
    exact (Real.continuous_rpow_const (hp ω).le).comp_continuousOn
      (hvcont.comp (continuous_apply ω).continuousOn fun Y hY ↦ hY.2 ω)
  obtain ⟨X, hX, hmax⟩ := (isCompact_nonneg_wealthsFromGains (w := w) hq hqpos).exists_isMaxOn
    ⟨_, hcash⟩ hcont
  have hveq {x : ℝ} (hx : 0 < x) : v x = Real.exp (u x) := ite_eq_left hx
  have hprodpos (Y : Ω → ℝ) (hY : ∀ ω, 0 < Y ω) : 0 < objective Y :=
    Finset.prod_pos fun ω _ ↦
      Real.rpow_pos_of_pos (by rw [hveq (hY ω)]; exact Real.exp_pos _) _
  have hXpos (ω : Ω) : 0 < X ω := by
    by_contra! h
    have hzero : objective X = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ ω) ?_
      rw [show v (X ω) = 0 by simp [v, not_lt.mpr h], Real.zero_rpow (hp ω).ne']
    exact (hprodpos (fun _ ↦ w) (fun _ ↦ hw)).not_ge ((hmax hcash).trans_eq hzero)
  have hlog (Y : Ω → ℝ) (hY : ∀ ω, 0 < Y ω) :
      Real.log (objective Y) = expectedUtility Finset.univ (u ∘ Y) p := by
    change Real.log (∏ ω, v (Y ω) ^ p ω) = ∑ ω, p ω * u (Y ω)
    rw [Real.log_prod]
    · exact Finset.sum_congr rfl fun ω _ ↦ by
        rw [hveq (hY ω), Real.log_rpow (Real.exp_pos _), Real.log_exp]
    · intro ω _
      rw [hveq (hY ω)]
      exact (Real.rpow_pos_of_pos (Real.exp_pos _) _).ne'
  refine ⟨X, ⟨hX.1, hXpos⟩, fun Y hY ↦ ?_⟩
  change expectedUtility Finset.univ (u ∘ Y) p ≤ expectedUtility Finset.univ (u ∘ X) p
  rw [← hlog Y hY.2, ← hlog X hXpos]
  exact Real.log_le_log (hprodpos Y hY.2) (hmax ⟨hY.1, fun ω ↦ (hY.2 ω).le⟩)

/-- If a concave utility is continuous on nonnegative wealth and has infinite right
derivative at zero, a positive initial capital admits an optimum with positive
terminal wealth in every state. The derivative assumption is stated as a limit of
secant slopes at zero. The optimum also maximizes utility over the closed budget set. -/
theorem exists_isMaxOn_expectedUtility_of_infinite_slope
    (hp : ∀ ω, 0 < p ω) (hcu : ConcaveOn ℝ (Ici 0) u) (hu : ContinuousOn u (Ici 0))
    (hboundary : Tendsto (fun x ↦ (u x - u 0) / x) (𝓝[>] (0 : ℝ)) atTop)
    (hq : q ∈ pricingProbVectorsForGains G) (hqpos : ∀ ω, 0 < q ω) (hw : 0 < w) :
    ∃ X ∈ wealthsFromGains G w ∩ {Y | ∀ ω, 0 < Y ω},
      IsMaxOn (fun Y ↦ expectedUtility Finset.univ (u ∘ Y) p)
        (wealthsFromGains G w ∩ {Y | ∀ ω, 0 ≤ Y ω}) X := by
  classical
  let K := wealthsFromGains G w ∩ {Y | ∀ ω, 0 ≤ Y ω}
  have hcash : (fun _ ↦ w) ∈ K := ⟨const_mem_wealthsFromGains G w, fun _ ↦ hw.le⟩
  obtain ⟨X, hX, hmax⟩ := (isCompact_nonneg_wealthsFromGains (w := w) hq hqpos).exists_isMaxOn
    ⟨_, hcash⟩ ((continuousOn_expectedUtility (p := p) hu).mono inter_subset_right)
  refine ⟨X, ⟨hX.1, fun ω₀ ↦ ?_⟩, hmax⟩
  by_contra! hnonpos
  have hzero : X ω₀ = 0 := le_antisymm hnonpos (hX.2 ω₀)
  let other := (Finset.univ : Finset Ω).erase ω₀
  let L := ∑ ω ∈ other, p ω * (u w - u (X ω))
  let m := -L / p ω₀ / w
  have hsmall : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < w :=
    nhdsWithin_le_nhds (Iio_mem_nhds hw)
  have hevent : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x ∧ x < w ∧ m < (u x - u 0) / x := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), hsmall,
      hboundary.eventually (eventually_gt_atTop m)] with x hx hw hmargin
    exact ⟨hx, hw, hmargin⟩
  obtain ⟨x, hx, hxw, hmargin⟩ := hevent.exists
  let t := x / w
  have ht : 0 < t := div_pos hx hw
  have ht1 : t < 1 := (div_lt_one₀ hw).2 hxw
  have htw : t * w = x := div_mul_cancel₀ x hw.ne'
  let Y (ω : Ω) := (1 - t) * X ω + t * w
  have hY : Y ∈ K := by
    refine ⟨?_, fun ω ↦ add_nonneg (mul_nonneg (sub_nonneg.2 ht1.le) (hX.2 ω))
      (mul_nonneg ht.le hw.le)⟩
    change Y - (fun _ ↦ w) ∈ G
    convert G.smul_mem (1 - t) (show X - (fun _ ↦ w) ∈ G from hX.1) using 1
    ext ω
    simp only [Y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hpoint (ω : Ω) :
      t * (p ω * (u w - u (X ω))) ≤ p ω * (u (Y ω) - u (X ω)) := by
    have h := hcu.2 (hX.2 ω) hw.le (sub_nonneg.2 ht1.le) ht.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at h
    have h' := mul_le_mul_of_nonneg_left h (hp ω).le
    dsimp only [Y]
    linarith
  have hother : t * L ≤ ∑ ω ∈ other, p ω * (u (Y ω) - u (X ω)) := by
    dsimp only [L]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun ω _ ↦ hpoint ω
  have hY₀ : Y ω₀ = x := by simp [Y, hzero, htw]
  have hlarge : -(t * L) < p ω₀ * (u (Y ω₀) - u (X ω₀)) := by
    have hh := mul_lt_mul_of_pos_left ((lt_div_iff₀ hx).1 hmargin) (hp ω₀)
    rw [hY₀, hzero]
    convert hh using 1
    dsimp only [m, t]
    field_simp [hw.ne', (hp ω₀).ne']
  have hpref : 0 < ∑ ω, p ω * (u (Y ω) - u (X ω)) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ ω₀)]
    change 0 < (∑ ω ∈ other, p ω * (u (Y ω) - u (X ω))) + _
    linarith
  have hvalue : ∑ ω, p ω * u (Y ω) ≤ ∑ ω, p ω * u (X ω) := hmax hY
  simp only [mul_sub, Finset.sum_sub_distrib] at hpref
  linarith

/-- The Inada limit of the marginal utility at zero gives infinite right secant
slope by concavity. Hence a continuous utility with that limit admits a strictly
positive optimum at every positive initial capital. -/
theorem exists_isMaxOn_expectedUtility_of_inada
    (hp : ∀ ω, 0 < p ω) (hcu : ConcaveOn ℝ (Ici 0) u) (hu : ContinuousOn u (Ici 0))
    (hd : ∀ x > 0, DifferentiableAt ℝ u x) (hinada : Tendsto (deriv u) (𝓝[>] (0 : ℝ)) atTop)
    (hq : q ∈ pricingProbVectorsForGains G) (hqpos : ∀ ω, 0 < q ω) (hw : 0 < w) :
    ∃ X ∈ wealthsFromGains G w ∩ {Y | ∀ ω, 0 < Y ω},
      IsMaxOn (fun Y ↦ expectedUtility Finset.univ (u ∘ Y) p)
        (wealthsFromGains G w ∩ {Y | ∀ ω, 0 ≤ Y ω}) X := by
  refine exists_isMaxOn_expectedUtility_of_infinite_slope hp hcu hu (tendsto_atTop.2 fun c ↦ ?_)
    hq hqpos hw
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    hinada.eventually (eventually_ge_atTop c)] with x hx hcx
  have hx' : 0 < x := hx
  have h := hcu.le_slope_of_hasDerivAt (mem_Ici.mpr le_rfl) hx'.le hx' (hd x hx').hasDerivAt
  simpa only [slope_def_field, sub_zero] using hcx.trans h

/-- Square-root utility attains its maximum over nonnegative attainable wealth at a
strictly positive wealth when initial capital and the pricing vector are positive. -/
theorem exists_isMaxOn_sqrtUtility (hp : ∀ ω, 0 < p ω)
    (hq : q ∈ pricingProbVectorsForGains G) (hqpos : ∀ ω, 0 < q ω) (hw : 0 < w) :
    ∃ X ∈ wealthsFromGains G w ∩ {Y | ∀ ω, 0 < Y ω},
      IsMaxOn (fun Y ↦ expectedUtility Finset.univ (Real.sqrt ∘ Y) p)
        (wealthsFromGains G w ∩ {Y | ∀ ω, 0 ≤ Y ω}) X := by
  refine exists_isMaxOn_expectedUtility_of_inada hp (StrictConcaveOn.concaveOn
    Real.strictConcaveOn_sqrt) Real.continuous_sqrt.continuousOn
    (fun x hx ↦ (Real.hasDerivAt_sqrt hx.ne').differentiableAt) ?_ hq hqpos hw
  let d (x : ℝ) := 2 * Real.sqrt x
  have hd : Continuous d := continuous_const.mul Real.continuous_sqrt
  have hd₀ : Tendsto d (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [d, Real.sqrt_zero, mul_zero] using
      (hd.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hright : Tendsto d (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_inf.2 ⟨hd₀, tendsto_principal.2 ?_⟩
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with x hx
    exact mul_pos two_pos (Real.sqrt_pos.2 hx)
  refine (tendsto_inv_nhdsGT_zero.comp hright).congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with x hx
  rw [(Real.hasDerivAt_sqrt (show 0 < x from hx).ne').deriv]
  exact (one_div _).symm

end MathFinLib
