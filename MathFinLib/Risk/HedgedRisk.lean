/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Risk.WorstCaseRisk
public import MathFinLib.Pricing.FTAP.PricingProbVectorsForGains

/-!
# Coherent risk after hedging

A desk that owes a loss `H` may first trade: it chooses a zero-cost gain `g` in a subspace `G` and
is left with the loss `H - g`. For a coherent risk measure `ρ` of losses on a finite state space,
the capital it must hold at best is `hedgedRisk ρ G H = inf_{g ∈ G} ρ (H - g)`.

The **duality** (`hedgedRisk_isLUB`, `isGreatest_hedgedRisk`) identifies this capital with the
largest expected loss `∑ q_ω H_ω` over the probability vectors `q` that are both scenarios of the
risk measure (`representingSet ρ`) and prices for the market (`pricingProbVectorsForGains G`,
every gain has mean zero). The maximum is attained on that side; nothing here says that some gain
attains the infimum. When no such vector exists, the capital is not bounded below
(`exists_gain_lt_of_not_nonempty`), and this happens exactly when some gain `g` has `ρ (-g) < 0`
(`nonempty_representingSet_inter_iff`).

The proof adds no separation argument to the representation theorem `coherentRisk_isLUB`: when the
capital is bounded below, `hedgedRisk ρ G` is itself a coherent risk measure whose representing set
is the intersection (`isCoherentRiskMeasure_hedgedRisk`, `representingSet_hedgedRisk`).

No probability on the states is used beyond the almost-sure order in the axioms of `ρ`; the vectors
`q` are pricing weights, not a physical law.

## Main definitions

* `hedgedRisk`: the least risk of `H - g` over the gains `g ∈ G`.

## Main results

* `MathFinLib.isCoherentRiskMeasure_hedgedRisk`, `MathFinLib.representingSet_hedgedRisk`:
  the hedged risk is coherent, represented by the scenarios that price the gains at zero.
* `MathFinLib.hedgedRisk_isLUB`, `MathFinLib.isGreatest_hedgedRisk`: the duality.
* `MathFinLib.nonempty_representingSet_inter_iff`, `MathFinLib.exists_gain_lt_of_not_nonempty`:
  the dichotomy.
* `MathFinLib.hedgedRisk_bot`: without trading the hedged risk is `ρ`.
* `MathFinLib.hedgedRisk_worstCase_isLUB`, `MathFinLib.sInf_capital_eq_hedgedRisk_worstCase`:
  for the worst-case loss the hedged risk is the superhedging capital.

## References

* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  §4.8 and Chapter 8
* [P. Artzner et al., *Coherent measures of risk*][ArtznerDelbaenEberHeath1999]

## Tags

coherent risk measure, hedging, pricing measure, good-deal bound, superhedging, dual
representation, MSC 91G70, MSC 91G20, JEL G32, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory

variable {Ω : Type*}

/-- The **hedged risk** of a loss `H`: the least risk `ρ (H - g)` over the gains `g ∈ G`. When the
values are not bounded below the real `sInf` returns the junk value `0`; the results below carry
the condition that excludes this. -/
noncomputable def hedgedRisk (ρ : (Ω → ℝ) → ℝ) (G : Submodule ℝ (Ω → ℝ)) (H : Ω → ℝ) : ℝ :=
  sInf ((fun g ↦ ρ (H - g)) '' G)

section Finite

variable [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {P : Measure Ω} [IsFiniteMeasure P] {ρ : (Ω → ℝ) → ℝ} {G : Submodule ℝ (Ω → ℝ)}
  {H q g : Ω → ℝ}

/-- A scenario of `ρ` under which `g` has mean zero bounds the risk left after the gain `g`. -/
theorem sum_mul_le_risk_sub (hρ : IsCoherentRiskMeasure P ρ) (hq : q ∈ representingSet ρ)
    (hqG : q ∈ pricingProbVectorsForGains G) (H : Ω → ℝ) (hg : g ∈ G) :
    ∑ ω, q ω * H ω ≤ ρ (H - g) := by
  refine le_of_eq_of_le ?_ ((coherentRisk_isLUB hρ (H - g)).1 ⟨q, hq, rfl⟩)
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hqG.2.2 g hg, sub_zero]

/-- A common scenario and pricing vector leaves no gain with strictly acceptable loss. -/
theorem risk_neg_nonneg_of_mem (hρ : IsCoherentRiskMeasure P ρ) (hq : q ∈ representingSet ρ)
    (hqG : q ∈ pricingProbVectorsForGains G) : ∀ g ∈ G, 0 ≤ ρ (-g) := fun g hg ↦ by
  simpa using sum_mul_le_risk_sub hρ hq hqG 0 hg

omit [Fintype Ω] in
/-- When no gain has `ρ (-g) < 0`, the risks left after trading are bounded below. -/
theorem bddBelow_risk_sub [Finite Ω] (hρ : IsCoherentRiskMeasure P ρ) (h : ∀ g ∈ G, 0 ≤ ρ (-g))
    (H : Ω → ℝ) : BddBelow ((fun g ↦ ρ (H - g)) '' G) := by
  refine ⟨-ρ (-H), ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  have hadd := hρ.add_le (X := H - g) (Y := -H) .of_finite .of_finite
  rw [show (fun ω ↦ (H - g) ω + (-H) ω) = -g from
    funext fun ω ↦ by simp only [Pi.sub_apply, Pi.neg_apply]; ring] at hadd
  linarith [h g hg]

omit [Fintype Ω] in
/-- The hedged risk is at most the risk left after any one gain. -/
theorem hedgedRisk_le [Finite Ω] (hρ : IsCoherentRiskMeasure P ρ) (h : ∀ g ∈ G, 0 ≤ ρ (-g))
    (H : Ω → ℝ) (hg : g ∈ G) : hedgedRisk ρ G H ≤ ρ (H - g) :=
  csInf_le (bddBelow_risk_sub hρ h H) ⟨g, hg, rfl⟩

omit [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
/-- A lower bound of the risk left after every gain is a lower bound of the hedged risk. -/
theorem le_hedgedRisk {a : ℝ} (h : ∀ g ∈ G, a ≤ ρ (H - g)) : a ≤ hedgedRisk ρ G H :=
  le_csInf ⟨_, 0, G.zero_mem, rfl⟩ <| by rintro _ ⟨g, hg, rfl⟩; exact h g hg

omit [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
/-- With no traded gains the hedged risk is the risk itself. -/
@[simp] theorem hedgedRisk_bot (ρ : (Ω → ℝ) → ℝ) (H : Ω → ℝ) : hedgedRisk ρ ⊥ H = ρ H := by
  simp [hedgedRisk]

omit [Fintype Ω] in
/-- **The hedged risk is a coherent risk measure** when no gain has `ρ (-g) < 0`. -/
theorem isCoherentRiskMeasure_hedgedRisk [Finite Ω] (hρ : IsCoherentRiskMeasure P ρ)
    (h : ∀ g ∈ G, 0 ≤ ρ (-g)) : IsCoherentRiskMeasure P (hedgedRisk ρ G) := by
  refine { mono := ?_, add_const := ?_, const_mul := ?_, add_le := ?_ }
  · intro X Y _ _ hXY
    exact le_hedgedRisk fun g hg ↦ (hedgedRisk_le hρ h X hg).trans <|
      hρ.mono .of_finite .of_finite (hXY.mono fun ω hω ↦ sub_le_sub_right hω (g ω))
  · intro X _ m
    have hm (g : Ω → ℝ) : ρ ((fun ω ↦ X ω + m) - g) = ρ (X - g) + m := by
      rw [← hρ.add_const .of_finite]
      exact congrArg ρ (funext fun ω ↦ add_sub_right_comm _ _ _)
    refine le_antisymm ?_ (le_hedgedRisk fun g hg ↦ ?_)
    · exact sub_le_iff_le_add.1 <| le_hedgedRisk fun g hg ↦
        sub_le_iff_le_add.2 ((hedgedRisk_le hρ h _ hg).trans_eq (hm g))
    · rw [hm]
      exact add_le_add_left (hedgedRisk_le hρ h X hg) m
  · intro X _ c hc
    rcases hc.eq_or_lt with rfl | hc
    · rw [zero_mul, show (fun ω ↦ 0 * X ω) = 0 from funext fun ω ↦ zero_mul _]
      refine le_antisymm ?_ (le_hedgedRisk fun g hg ↦ by simpa using h g hg)
      simpa [hρ.rho_zero] using hedgedRisk_le hρ h 0 G.zero_mem
    have hs (g : Ω → ℝ) : ρ ((fun ω ↦ c * X ω) - c • g) = c * ρ (X - g) := by
      rw [← hρ.const_mul .of_finite hc.le]
      exact congrArg ρ (funext fun ω ↦ (mul_sub _ _ _).symm)
    have himage : (fun g ↦ ρ ((fun ω ↦ c * X ω) - g)) '' G =
        OrderIso.mulLeft₀ c hc '' ((fun g ↦ ρ (X - g)) '' G) := by
      rw [Set.image_image]
      refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨g, hg, rfl⟩
        refine ⟨c⁻¹ • g, G.smul_mem _ hg, ?_⟩
        change c * ρ (X - c⁻¹ • g) = _
        rw [← hs, smul_inv_smul₀ hc.ne']
      · rintro _ ⟨g, hg, rfl⟩
        exact ⟨c • g, G.smul_mem _ hg, hs g⟩
    rw [hedgedRisk, himage]
    exact ((OrderIso.mulLeft₀ c hc).map_csInf' (Set.Nonempty.image _ ⟨0, G.zero_mem⟩)
      (bddBelow_risk_sub hρ h X)).symm
  · intro X Y _ _
    have hadd {g g' : Ω → ℝ} (hg : g ∈ G) (hg' : g' ∈ G) :
        hedgedRisk ρ G (fun ω ↦ X ω + Y ω) ≤ ρ (X - g) + ρ (Y - g') := by
      refine (hedgedRisk_le hρ h _ (G.add_mem hg hg')).trans ?_
      refine le_of_eq_of_le (congrArg ρ (funext fun ω ↦ ?_))
        (hρ.add_le (X := X - g) (Y := Y - g') .of_finite .of_finite)
      exact add_sub_add_comm _ _ _ _
    exact sub_le_iff_le_add.1 <| le_hedgedRisk fun g' hg' ↦ sub_le_comm.1 <|
      le_hedgedRisk fun g hg ↦ sub_le_iff_le_add.2 ((hadd hg' hg).trans_eq (add_comm _ _))

/-- **The representing set of the hedged risk** consists of the scenarios of `ρ` under which every
gain has mean zero. -/
theorem representingSet_hedgedRisk (hρ : IsCoherentRiskMeasure P ρ) (h : ∀ g ∈ G, 0 ≤ ρ (-g)) :
    representingSet (hedgedRisk ρ G) = representingSet ρ ∩ pricingProbVectorsForGains G := by
  ext q
  constructor
  · rintro ⟨h0, h1, hq⟩
    have hle {g : Ω → ℝ} (hg : g ∈ G) : ∑ ω, q ω * g ω ≤ 0 :=
      hq g <| (hedgedRisk_le hρ h g hg).trans_eq <| by rw [sub_self, hρ.rho_zero]
    refine ⟨⟨h0, h1, fun Z hZ ↦ hq Z ?_⟩, h0, h1, fun g hg ↦ (hle hg).antisymm ?_⟩
    · exact (hedgedRisk_le hρ h Z G.zero_mem).trans (by rwa [sub_zero])
    · simpa using hle (G.neg_mem hg)
  · rintro ⟨hq, hqG⟩
    exact ⟨hq.1, hq.2.1, fun Z hZ ↦
      (le_hedgedRisk fun g hg ↦ sum_mul_le_risk_sub hρ hq hqG Z hg).trans hZ⟩

/-- **A scenario that is also a price exists exactly when no gain is strictly acceptable**, that
is, when `0 ≤ ρ (-g)` for every gain `g`. -/
theorem nonempty_representingSet_inter_iff (hρ : IsCoherentRiskMeasure P ρ) :
    (representingSet ρ ∩ pricingProbVectorsForGains G).Nonempty ↔ ∀ g ∈ G, 0 ≤ ρ (-g) := by
  refine ⟨fun ⟨q, hq, hqG⟩ ↦ risk_neg_nonneg_of_mem hρ hq hqG, fun h ↦ ?_⟩
  have hlub := coherentRisk_isLUB (isCoherentRiskMeasure_hedgedRisk hρ h) 0
  rw [representingSet_hedgedRisk hρ h] at hlub
  exact hlub.nonempty.of_image

/-- **Duality for coherent risk in a market.** The least risk left after trading is the least upper
bound of the expected losses over the scenarios of `ρ` that price every gain at zero. -/
theorem hedgedRisk_isLUB (hρ : IsCoherentRiskMeasure P ρ)
    (hN : (representingSet ρ ∩ pricingProbVectorsForGains G).Nonempty) (H : Ω → ℝ) :
    IsLUB ((fun q ↦ ∑ ω, q ω * H ω) '' (representingSet ρ ∩ pricingProbVectorsForGains G))
      (hedgedRisk ρ G H) := by
  have h := (nonempty_representingSet_inter_iff hρ).1 hN
  rw [← representingSet_hedgedRisk hρ h]
  exact coherentRisk_isLUB (isCoherentRiskMeasure_hedgedRisk hρ h) H

/-- **The supremum in the duality is attained**: some scenario of `ρ` that prices every gain at
zero has expected loss equal to the hedged risk. -/
theorem isGreatest_hedgedRisk (hρ : IsCoherentRiskMeasure P ρ)
    (hN : (representingSet ρ ∩ pricingProbVectorsForGains G).Nonempty) (H : Ω → ℝ) :
    IsGreatest ((fun q ↦ ∑ ω, q ω * H ω) '' (representingSet ρ ∩ pricingProbVectorsForGains G))
      (hedgedRisk ρ G H) := by
  have hc (f : Ω → ℝ) : Continuous fun q : Ω → ℝ ↦ ∑ ω, q ω * f ω := by fun_prop
  have hclosed : IsClosed (representingSet ρ ∩ pricingProbVectorsForGains G) := by
    have heq : representingSet ρ ∩ pricingProbVectorsForGains G =
        (⋂ ω, {q : Ω → ℝ | 0 ≤ q ω}) ∩ {q : Ω → ℝ | ∑ ω, q ω = 1} ∩
        ((⋂ Z ∈ {Y : Ω → ℝ | ρ Y ≤ 0}, {q : Ω → ℝ | ∑ ω, q ω * Z ω ≤ 0}) ∩
          ⋂ g ∈ G, {q : Ω → ℝ | ∑ ω, q ω * g ω = 0}) := by
      refine Set.ext fun q ↦ ?_
      simp only [Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun ⟨⟨h0, h1, hZ⟩, _, _, hg⟩ ↦ ⟨⟨h0, h1⟩, hZ, hg⟩,
        fun ⟨⟨h0, h1⟩, hZ, hg⟩ ↦ ⟨⟨h0, h1, hZ⟩, h0, h1, hg⟩⟩
    rw [heq]
    exact ((isClosed_iInter fun ω ↦ isClosed_le continuous_const (continuous_apply ω)).inter
        (isClosed_eq (by fun_prop) continuous_const)).inter
      ((isClosed_biInter fun Z _ ↦ isClosed_le (hc Z) continuous_const).inter
        (isClosed_biInter fun g _ ↦ isClosed_eq (hc g) continuous_const))
  have hcompact : IsCompact (representingSet ρ ∩ pricingProbVectorsForGains G) :=
    (isCompact_Icc (a := (0 : Ω → ℝ)) (b := 1)).of_isClosed_subset hclosed fun q hq ↦
      ⟨hq.1.1, fun ω ↦
        (Finset.single_le_sum (fun i _ ↦ hq.1.1 i) (Finset.mem_univ ω)).trans_eq hq.1.2.1⟩
  have hlub := hedgedRisk_isLUB hρ hN H
  exact ⟨(hcompact.image (hc H)).isClosed.isLUB_mem hlub (hN.image _), hlub.1⟩

/-- **Without a common scenario and price the capital is not bounded below**: for every level `b`
some gain leaves a risk below `b`. -/
theorem exists_gain_lt_of_not_nonempty (hρ : IsCoherentRiskMeasure P ρ)
    (hN : ¬ (representingSet ρ ∩ pricingProbVectorsForGains G).Nonempty) (H : Ω → ℝ) (b : ℝ) :
    ∃ g ∈ G, ρ (H - g) < b := by
  obtain ⟨g, hg, hneg⟩ : ∃ g ∈ G, ρ (-g) < 0 := by
    simpa [nonempty_representingSet_inter_iff hρ] using hN
  obtain ⟨n, hn⟩ := exists_nat_gt ((ρ H - b) / -ρ (-g))
  rw [div_lt_iff₀ (neg_pos.2 hneg)] at hn
  refine ⟨(n : ℝ) • g, G.smul_mem _ hg, ?_⟩
  have hadd := hρ.add_le (X := H) (Y := fun ω ↦ (n : ℝ) * (-g) ω) .of_finite .of_finite
  rw [hρ.const_mul .of_finite n.cast_nonneg,
    show (fun ω ↦ H ω + (n : ℝ) * (-g) ω) = H - (n : ℝ) • g by
      ext; simp [sub_eq_add_neg]] at hadd
  linarith

end Finite

/-! ### The worst-case loss: superhedging -/

section WorstCase

variable [Fintype Ω] [Nonempty Ω] {G : Submodule ℝ (Ω → ℝ)}

/-- Every pricing vector is a scenario of the worst-case loss. -/
theorem representingSet_worstCase_inter (G : Submodule ℝ (Ω → ℝ)) :
    representingSet worstCase ∩ pricingProbVectorsForGains G = pricingProbVectorsForGains G :=
  Set.inter_eq_right.2 fun q hq ↦ by
    rw [representingSet_worstCase, Convexity.StdSimplex.range_toFun_comp_weights]
    exact ⟨Set.mem_iInter.2 hq.1, hq.2.1⟩

/-- **Superhedging duality as hedged risk.** For the worst-case loss the hedged risk is the least
upper bound of the expected losses over all pricing vectors of the gains. -/
theorem hedgedRisk_worstCase_isLUB (hG : (pricingProbVectorsForGains G).Nonempty) (H : Ω → ℝ) :
    IsLUB ((fun q ↦ ∑ ω, q ω * H ω) '' pricingProbVectorsForGains G)
      (hedgedRisk worstCase G H) := by
  let : MeasurableSpace Ω := ⊤
  have : MeasurableSingletonClass Ω := ⟨fun _ ↦ trivial⟩
  have h := hedgedRisk_isLUB (G := G) (worstCase_isCoherent (P := Measure.count) fun ω ↦ by simp)
    (by rwa [representingSet_worstCase_inter]) H
  rwa [representingSet_worstCase_inter] at h

/-- **The superhedging capital is the hedged worst-case loss**: the least cash `x` with
`H ≤ x + g` for some gain `g` equals `inf_g max_ω (H ω - g ω)`. -/
theorem sInf_capital_eq_hedgedRisk_worstCase (hG : (pricingProbVectorsForGains G).Nonempty)
    (H : Ω → ℝ) :
    sInf {x | ∃ g ∈ G, ∀ ω, H ω ≤ x + g ω} = hedgedRisk worstCase G H := by
  let : MeasurableSpace Ω := ⊤
  have : MeasurableSingletonClass Ω := ⟨fun _ ↦ trivial⟩
  have hρ := worstCase_isCoherent (ι := Ω) (P := Measure.count) fun ω ↦ by simp
  obtain ⟨q, hq⟩ := hG
  have hq' := (representingSet_worstCase_inter G).ge hq
  have h := risk_neg_nonneg_of_mem hρ hq'.1 hq'.2
  have hcap {x : ℝ} {g : Ω → ℝ} (hx : ∀ ω, H ω ≤ x + g ω) : worstCase (H - g) ≤ x :=
    worstCase_le fun ω ↦ sub_le_iff_le_add.2 (hx ω)
  have hmem {g : Ω → ℝ} (hg : g ∈ G) :
      worstCase (H - g) ∈ {x | ∃ g ∈ G, ∀ ω, H ω ≤ x + g ω} :=
    ⟨g, hg, fun ω ↦ sub_le_iff_le_add.1 (le_worstCase (H - g) ω)⟩
  have hlow : hedgedRisk worstCase G H ∈ lowerBounds {x | ∃ g ∈ G, ∀ ω, H ω ≤ x + g ω} :=
    fun x ⟨g, hg, hx⟩ ↦ (hedgedRisk_le hρ h H hg).trans (hcap hx)
  exact le_antisymm (le_hedgedRisk fun g hg ↦ csInf_le ⟨_, hlow⟩ (hmem hg))
    (le_csInf ⟨_, hmem G.zero_mem⟩ hlow)

end WorstCase

end MathFinLib
