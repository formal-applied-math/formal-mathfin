/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFinLib.Models.Forwards.TheoryOfStorage
public import MathFinLib.Pricing.Parity
public import MathFinLib.Probability.Analysis.AffineMinorant

/-!
# Two-date competitive storage

The theory of storage of `TheoryOfStorage.lean` takes the convenience yield as a function of
availability. Here its stockout component is derived, from an inventory that cannot be negative.
This is the stockout component only: the yield is zero whenever something is stored. The
Kaldor–Working yield at positive stocks, from the service value of inventory, is not modelled.

There are two dates, no interest and no spoilage. Today's supply is `z`. The next harvest `H` is
random, with a law under a pricing measure `μ`, and storers are risk-neutral under `μ`. An inventory
`I` is carried at the cost `k ≥ 0` per unit. The market clears at an inverse demand `D`, so the
spot is `P₀ = D (z - I)` and the next price is `D (H + I)`. The forward is `F(I) = E[D(H + I)]`. In
equilibrium storing a unit cannot earn a profit, and it breaks even when something is stored:

  `F(I) ≤ P₀ + k`, with equality if `0 < I`.

**The convenience yield.** The equilibrium exists and is unique. With `Sbar = F(0) - k`, its
convenience yield `P₀ + k - F(I)` is `convenienceYield Sbar D z`, that is `max (D z - Sbar) 0`. It
is positive only if nothing is stored, and nothing is stored exactly when `Sbar ≤ D z`.

**The spot and the forward.** The functions of `TheoryOfStorage.lean` keep the floor `Sbar` fixed,
and then the forward is `Sbar + k` at every availability (`storageForward_at_availability`). In
equilibrium that holds at a stockout only. With positive inventory the forward is strictly below
`Sbar + k` and falls strictly as supply rises. The spot is `storageSpotPrice` with the floor
`F(I) - k` at the inventory held. That floor is below `Sbar` when `0 < I` and equals `Sbar` at a
stockout.

**All of the supply is never stored.** At `I = z` a storer who wants to store more cannot, so the
condition there would be `P₀ + k ≤ F(z)`. Let `z > 0`. On `C = (0, ∞)` the case is ruled out because
it leaves zero consumption, which is not a consumption level. On `C = [0, ∞)` it does not arise,
because the harvest is nonnegative and `k ≥ 0`. A strict inequality is excluded by
`IsInverseDemand.forward_le_spot` at `J = z`, which gives `F(z) ≤ P₀`. With equality `z` would be an
equilibrium inventory, and an equilibrium stores at most half the supply (`IsEquilibrium.le_half`).

**The domain of the demand.** `D` is used on a set `C` of consumption levels that is `(0, ∞)` or
`[0, ∞)`. The first covers a demand that blows up at zero, such as the isoelastic one; the harvest
is then positive almost surely and `z > 0`. The second covers a finite price at zero consumption,
and allows a zero harvest and zero supply. The next price must be integrable at every inventory in
`[0, z]`. A demand that blows up at zero with so much mass near a zero harvest that `E[D(H)]` is
infinite is not covered. `D` may take negative values.

The model has two dates. The stationary equilibrium of the infinite-horizon model, with interest
and spoilage, is not treated.

## Main definitions

* `CompetitiveStorage.IsInverseDemand`: `D` is strictly decreasing on `C`, which is `(0, ∞)` or
  `[0, ∞)`.
* `CompetitiveStorage.forward`: the forward `E[D(H + I)]`.
* `CompetitiveStorage.IsEquilibrium`: the storage equilibrium.

## Main results

* `IsInverseDemand.forward_strictAntiOn`: the forward falls strictly in inventory.
* `IsInverseDemand.forward_le_spot`: with at least half the supply stored, the forward is at most
  the spot.
* `value_forward_eq_zero_iff`: `CompetitiveStorage.forward` is the strike at which the forward
  contract is worth zero.
* `existsUnique_isEquilibrium`: the equilibrium exists and is unique, for a continuous `D`.
* `IsEquilibrium.eq_zero_of_yield_pos`: a positive convenience yield means a stockout.
* `IsEquilibrium.eq_zero_iff`: nothing is stored exactly when `F(0) - k ≤ D z`.
* `IsEquilibrium.yield_eq`: the convenience yield is `convenienceYield (F(0) - k) D z`.
* `IsEquilibrium.spot_eq`: the spot is `storageSpotPrice (F(I) - k) D z`.
* `IsEquilibrium.value_forward_spot_add_cost`: the forward contract struck at the spot plus the
  storage cost is worth minus the convenience yield.
* `IsEquilibrium.forward_lt_forward_zero`: with inventory, `F(I) < F(0)`.
* `IsEquilibrium.inventory_lt`, `IsEquilibrium.forward_lt`, `IsEquilibrium.forward_anti`: inventory
  and the forward as supply rises.
* `IsEquilibrium.mem_Icc`, `IsEquilibrium.le_half`: `0 ≤ I ≤ z`, and `I ≤ z / 2`.
* `isInverseDemand_isoelastic`, `existsUnique_isEquilibrium_isoelastic`: the isoelastic demand of
  `TheoryOfStorage.lean` is an instance.

## References

* [A. Deaton and G. Laroque, *Competitive storage and commodity price
  dynamics*][DeatonLaroque1996], §II, eq. (5): the price is the larger of the discounted expected
  price, net of spoilage, and the price of selling everything. `IsEquilibrium.spot_eq` is its form
  for two dates, no interest, no spoilage and the cost `k`.
* [A. Deaton and G. Laroque, *On the behaviour of commodity prices*][DeatonLaroque1992], §1.1,
  eqs. (1) and (3), Theorem 1: the storage condition, the price it implies, and the unique
  stationary equilibrium of the infinite-horizon model with independent harvests. The paper also
  leaves out a convenience yield to holding stocks
* [B. R. Routledge, D. J. Seppi and C. S. Spatt, *Equilibrium forward curves for
  commodities*][RoutledgeSeppiSpatt2000], §I.B, eqs. (3a)–(3b), and §II.F, Proposition 7: the
  storage condition, and a convenience yield that is positive only through stockouts, in an
  infinite-horizon model with proportional storage costs

## Tags

competitive storage, theory of storage, convenience yield, stockout, inventory, commodity forward,
inverse demand, MSC 91G20, MSC 91B24, JEL Q02, JEL G13
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace MathFinLib.CompetitiveStorage

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {C : Set ℝ} {D : ℝ → ℝ} {H : Ω → ℝ}
  {k z z' I I' J : ℝ}

/-- **An inverse demand** `D` on a set `C` of consumption levels: `C` is `(0, ∞)` or `[0, ∞)`, and
`D` is strictly decreasing on it. With `C = (0, ∞)` nothing is said about `D 0`, so a demand that
blows up at zero consumption is covered. -/
structure IsInverseDemand (C : Set ℝ) (D : ℝ → ℝ) : Prop where
  /-- Every positive consumption is allowed. -/
  Ioi_subset : Ioi 0 ⊆ C
  /-- No negative consumption is allowed. -/
  subset_Ici : C ⊆ Ici 0
  /-- The market-clearing price falls strictly in consumption. -/
  strictAntiOn : StrictAntiOn D C

/-- **The forward at inventory `I`**: the mean `E[D(H + I)]` of the price that clears the market at
the next harvest, where the harvest `H` and the inventory `I` are consumed. It is the strike at
which the forward contract is worth zero (`value_forward_eq_zero_iff`); it is junk (`0`) when the
price is not integrable. -/
noncomputable def forward (μ : Measure Ω) (D : ℝ → ℝ) (H : Ω → ℝ) (I : ℝ) : ℝ :=
  ∫ ω, D (H ω + I) ∂μ

/-- **Competitive storage equilibrium** at supply `z`, storage cost `k` and inventory `I`. The spot
is `D (z - I)`. Storing a unit earns nothing in the mean if some is stored, and does not earn a
profit if none is: `F ≤ P₀ + k`, with equality when `0 < I`. -/
structure IsEquilibrium (μ : Measure Ω) (C : Set ℝ) (D : ℝ → ℝ) (H : Ω → ℝ) (k z I : ℝ) :
    Prop where
  /-- Inventory cannot be borrowed from the next harvest. -/
  nonneg : 0 ≤ I
  /-- What is left for consumption today is a consumption level. -/
  consumption_mem : z - I ∈ C
  /-- No storage arbitrage: the forward is at most the spot plus the storage cost. -/
  forward_le : forward μ D H I ≤ D (z - I) + k
  /-- Stores that are held break even. -/
  forward_eq : 0 < I → forward μ D H I = D (z - I) + k

namespace IsInverseDemand

/-- Adding a nonnegative amount to a consumption level gives a consumption level. -/
private lemma add_mem (hD : IsInverseDemand C D) {x : ℝ} (hx : x ∈ C) (hJ : 0 ≤ J) :
    x + J ∈ C := by
  rcases hJ.eq_or_lt with rfl | hJ
  · rwa [add_zero]
  · exact hD.Ioi_subset (add_pos_of_nonneg_of_pos (hD.subset_Ici hx) hJ)

/-- Storing at most half the supply leaves a consumption level. -/
private lemma sub_mem (hD : IsInverseDemand C D) (hz : z ∈ C) (hJ : J ∈ Icc 0 (z / 2)) :
    z - J ∈ C := by
  rcases hJ.1.eq_or_lt with rfl | hJ'
  · rwa [sub_zero]
  · exact hD.Ioi_subset (mem_Ioi.2 (by linarith [hJ.2]))

/-- **The forward falls strictly in inventory**, where the next price is integrable. -/
theorem forward_strictAntiOn [IsProbabilityMeasure μ] (hD : IsInverseDemand C D)
    (hH : ∀ᵐ ω ∂μ, H ω ∈ C) (hint : ∀ J ∈ Icc 0 z, Integrable (fun ω ↦ D (H ω + J)) μ) :
    StrictAntiOn (forward μ D H) (Icc 0 z) := fun J hJ J' hJ' hJJ' ↦ by
  have hlt : ∀ᵐ ω ∂μ, D (H ω + J') < D (H ω + J) := hH.mono fun ω hω ↦
    hD.strictAntiOn (hD.add_mem hω hJ.1) (hD.add_mem hω hJ'.1) (by linarith)
  refine integral_lt_integral_of_ae_le_of_not_ae_eq (hint J' hJ') (hint J hJ)
    (hlt.mono fun ω h ↦ h.le) fun h_eq ↦ ?_
  obtain ⟨ω, h, h'⟩ := (hlt.and h_eq).exists
  exact h.ne h'

/-- **With at least half the supply stored, the forward is at most the spot.** The next harvest is
nonnegative, so the next date consumes at least as much as today. -/
theorem forward_le_spot [IsProbabilityMeasure μ] (hD : IsInverseDemand C D)
    (hH : ∀ᵐ ω ∂μ, H ω ∈ C) (hint : Integrable (fun ω ↦ D (H ω + J)) μ) (hJ : 0 ≤ J)
    (hzJ : z - J ∈ C) (hhalf : z ≤ 2 * J) : forward μ D H J ≤ D (z - J) := by
  have := integral_mono_ae hint (integrable_const (D (z - J))) (hH.mono fun ω hω ↦
    hD.strictAntiOn.antitoneOn hzJ (hD.add_mem hω hJ)
      (by linarith [mem_Ici.1 (hD.subset_Ici hω)]))
  simpa [forward] using this

end IsInverseDemand

/-- **The forward is the strike of zero value.** Under `μ`, with no discounting, the contract
paying the next price less `F` is worth zero exactly at `F = forward μ D H I`. -/
theorem value_forward_eq_zero_iff [IsProbabilityMeasure μ]
    (hint : Integrable (fun ω ↦ D (H ω + I)) μ) (F : ℝ) (T : ℝ≥0) :
    (Contracts.forward F T).value μ (fun _ _ ↦ 1) (fun _ _ ω ↦ D (H ω + I)) = 0 ↔
      F = forward μ D H I := by
  rw [Contracts.value_forward_of_integral (D := fun _ ↦ 1) (S₀ := forward μ D H I)
    (by simpa using hint) (by simp [forward]), mul_one, sub_eq_zero, eq_comm]

/-- The net gain from *not* storing a further unit rises strictly in inventory. -/
private lemma gap_strictMono [IsProbabilityMeasure μ] (hD : IsInverseDemand C D)
    (hH : ∀ᵐ ω ∂μ, H ω ∈ C) (hint : ∀ J ∈ Icc 0 z, Integrable (fun ω ↦ D (H ω + J)) μ)
    (hJ : 0 ≤ J) (hJI : J < I) (hI : z - I ∈ C) (hJC : z - J ∈ C) :
    D (z - J) + k - forward μ D H J < D (z - I) + k - forward μ D H I := by
  have hIz : I ≤ z := by linarith [mem_Ici.1 (hD.subset_Ici hI)]
  linarith [hD.strictAntiOn hI hJC (by linarith),
    hD.forward_strictAntiOn hH hint ⟨hJ, by linarith⟩ ⟨by linarith, hIz⟩ hJI]

/-- **The storage equilibrium exists and is unique.** -/
theorem existsUnique_isEquilibrium [IsProbabilityMeasure μ] (hD : IsInverseDemand C D)
    (hcont : ContinuousOn D C) (hH : ∀ᵐ ω ∂μ, H ω ∈ C)
    (hint : ∀ J ∈ Icc 0 z, Integrable (fun ω ↦ D (H ω + J)) μ) (hz : z ∈ C) (hk : 0 ≤ k) :
    ∃! I, IsEquilibrium μ C D H k z I := by
  have hz0 : 0 ≤ z := hD.subset_Ici hz
  have h0 : (0 : ℝ) ∈ Icc 0 (z / 2) := ⟨le_rfl, by linarith⟩
  have hsub : Icc 0 (z / 2) ⊆ Icc 0 z := Icc_subset_Icc_right (by linarith)
  refine existsUnique_of_exists_of_unique ?_ fun I I' h h' ↦ ?_
  · by_cases hg : forward μ D H 0 ≤ D (z - 0) + k
    · exact ⟨0, le_rfl, by simpa using hz, hg, fun h ↦ absurd h (lt_irrefl 0)⟩
    have hF : ContinuousOn (forward μ D H) (Icc 0 (z / 2)) := by
      refine continuousOn_of_dominated (bound := fun ω ↦ |D (H ω + 0)| + |D (H ω + z)|)
        (fun J hJ ↦ (hint J (hsub hJ)).aestronglyMeasurable) (fun J hJ ↦ hH.mono fun ω hω ↦ ?_)
        ((hint 0 ⟨le_rfl, hz0⟩).abs.add (hint z ⟨hz0, le_rfl⟩).abs)
        (hH.mono fun ω hω ↦ hcont.comp (by fun_prop) fun J hJ ↦ hD.add_mem hω hJ.1)
      have hanti := hD.strictAntiOn.antitoneOn
      have h1 := hanti (hD.add_mem hω le_rfl) (hD.add_mem hω hJ.1) (by linarith [hJ.1])
      have h2 := hanti (hD.add_mem hω hJ.1) (hD.add_mem hω hz0) (by linarith [(hsub hJ).2])
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [neg_abs_le (D (H ω + z)), le_abs_self (D (H ω + 0)),
        abs_nonneg (D (H ω + 0)), abs_nonneg (D (H ω + z))]
    have hP : ContinuousOn (fun J ↦ D (z - J)) (Icc 0 (z / 2)) :=
      hcont.comp (by fun_prop) fun J hJ ↦ hD.sub_mem hz hJ
    have hhalf : z / 2 ∈ Icc 0 (z / 2) := ⟨h0.2, le_rfl⟩
    have hend := hD.forward_le_spot hH (hint _ (hsub hhalf)) h0.2 (hD.sub_mem hz hhalf)
      (by linarith)
    obtain ⟨I, hI, hI0⟩ := intermediate_value_Icc h0.2 ((hP.add_const k).sub hF)
      (show (0 : ℝ) ∈ Icc _ _ from ⟨by dsimp only [Pi.sub_apply]; linarith,
        by dsimp only [Pi.sub_apply]; linarith⟩)
    have hEq : forward μ D H I = D (z - I) + k := by
      dsimp only [Pi.sub_apply] at hI0; linarith
    exact ⟨I, hI.1, hD.sub_mem hz hI, hEq.le, fun _ ↦ hEq⟩
  · have key : ∀ {A B}, IsEquilibrium μ C D H k z A → IsEquilibrium μ C D H k z B → ¬A < B :=
      fun hA hB hAB ↦ by
        linarith [gap_strictMono (k := k) hD hH hint hA.nonneg hAB hB.consumption_mem
          hA.consumption_mem, hA.forward_le, hB.forward_eq (hA.nonneg.trans_lt hAB)]
    exact le_antisymm (not_lt.1 (key h' h)) (not_lt.1 (key h h'))

namespace IsEquilibrium

/-- The inventory is part of the supply. -/
theorem mem_Icc (h : IsEquilibrium μ C D H k z I) (hD : IsInverseDemand C D) : I ∈ Icc 0 z :=
  ⟨h.nonneg, by linarith [mem_Ici.1 (hD.subset_Ici h.consumption_mem)]⟩

/-- **A positive convenience yield means a stockout**: if the spot plus the storage cost exceeds
the forward, nothing is stored. -/
theorem eq_zero_of_yield_pos (h : IsEquilibrium μ C D H k z I)
    (hy : 0 < D (z - I) + k - forward μ D H I) : I = 0 :=
  h.nonneg.eq_or_lt.elim Eq.symm fun hI ↦ by linarith [h.forward_eq hI]

/-- **The spot is the canonical-storage price with the floor read at the inventory held.** -/
theorem spot_eq (h : IsEquilibrium μ C D H k z I) (hD : IsInverseDemand C D) (hz : z ∈ C) :
    D (z - I) = storageSpotPrice (forward μ D H I - k) D z := by
  rcases h.nonneg.eq_or_lt with rfl | hI
  · rw [storageSpotPrice, max_eq_right (by linarith [sub_zero z ▸ h.forward_le]), sub_zero]
  · rw [storageSpotPrice, h.forward_eq hI, add_sub_cancel_right, max_eq_left
      (hD.strictAntiOn h.consumption_mem hz (by linarith)).le]

variable [IsProbabilityMeasure μ]

/-- **At most half the supply is stored.** -/
theorem le_half (h : IsEquilibrium μ C D H k z I) (hD : IsInverseDemand C D)
    (hH : ∀ᵐ ω ∂μ, H ω ∈ C) (hint : ∀ J ∈ Icc 0 z, Integrable (fun ω ↦ D (H ω + J)) μ)
    (hk : 0 ≤ k) : I ≤ z / 2 := by
  by_contra! hI
  have hz : 0 ≤ z := h.nonneg.trans (h.mem_Icc hD).2
  have hm : z / 2 ∈ Icc 0 (z / 2) := ⟨by linarith, le_rfl⟩
  have hmC : z - z / 2 ∈ C := hD.Ioi_subset (mem_Ioi.2 (by
    linarith [(h.mem_Icc hD).2]))
  linarith [gap_strictMono (k := k) hD hH hint hm.1 hI h.consumption_mem hmC,
    hD.forward_le_spot hH (hint _ ⟨hm.1, by linarith⟩) hm.1 hmC (by linarith),
    h.forward_eq (hm.1.trans_lt hI)]

/-- **Stockout criterion.** -/
theorem eq_zero_iff (h : IsEquilibrium μ C D H k z I) (hD : IsInverseDemand C D)
    (hH : ∀ᵐ ω ∂μ, H ω ∈ C) (hint : ∀ J ∈ Icc 0 z, Integrable (fun ω ↦ D (H ω + J)) μ)
    (hz : z ∈ C) : I = 0 ↔ forward μ D H 0 - k ≤ D z := by
  constructor
  · rintro rfl
    linarith [sub_zero z ▸ h.forward_le]
  · refine fun hS ↦ h.nonneg.eq_or_lt.elim Eq.symm fun hI ↦ ?_
    have := gap_strictMono (k := k) hD hH hint le_rfl hI h.consumption_mem (by simpa using hz)
    rw [sub_zero] at this
    linarith [h.forward_eq hI]

/-- **The convenience yield of the equilibrium is the library's `convenienceYield`.** -/
theorem yield_eq (h : IsEquilibrium μ C D H k z I) (hD : IsInverseDemand C D)
    (hH : ∀ᵐ ω ∂μ, H ω ∈ C) (hint : ∀ J ∈ Icc 0 z, Integrable (fun ω ↦ D (H ω + J)) μ)
    (hz : z ∈ C) :
    D (z - I) + k - forward μ D H I = convenienceYield (forward μ D H 0 - k) D z := by
  rcases h.nonneg.eq_or_lt with rfl | hI
  · rw [convenienceYield, max_eq_left (sub_nonneg.2 ((h.eq_zero_iff hD hH hint hz).1 rfl)),
      sub_zero]
    ring
  · rw [convenienceYield, max_eq_right (sub_nonpos.2 (le_of_not_ge fun hS ↦
      hI.ne' ((h.eq_zero_iff hD hH hint hz).2 hS))), h.forward_eq hI, sub_self]

/-- **Cash and carry in equilibrium.** Under `μ`, with no discounting, the forward contract struck
at the spot plus the storage cost is worth minus the convenience yield. So to store a unit and sell
it forward at that strike breaks even when something is stored, and the contract is worth less than
zero to its buyer at a stockout with a positive yield. -/
theorem value_forward_spot_add_cost (h : IsEquilibrium μ C D H k z I) (hD : IsInverseDemand C D)
    (hH : ∀ᵐ ω ∂μ, H ω ∈ C) (hint : ∀ J ∈ Icc 0 z, Integrable (fun ω ↦ D (H ω + J)) μ)
    (hz : z ∈ C) (T : ℝ≥0) :
    (Contracts.forward (D (z - I) + k) T).value μ (fun _ _ ↦ 1) (fun _ _ ω ↦ D (H ω + I)) =
      -convenienceYield (forward μ D H 0 - k) D z := by
  rw [Contracts.value_forward_of_integral (D := fun _ ↦ 1) (S₀ := forward μ D H I)
    (by simpa using hint I (h.mem_Icc hD)) (by simp [forward]), mul_one,
    ← h.yield_eq hD hH hint hz, neg_sub]

/-- **With inventory the forward is below its stockout level.** -/
theorem forward_lt_forward_zero (h : IsEquilibrium μ C D H k z I) (hD : IsInverseDemand C D)
    (hH : ∀ᵐ ω ∂μ, H ω ∈ C) (hint : ∀ J ∈ Icc 0 z, Integrable (fun ω ↦ D (H ω + J)) μ)
    (hI : 0 < I) : forward μ D H I < forward μ D H 0 :=
  have hIz := h.mem_Icc hD
  hD.forward_strictAntiOn hH hint ⟨le_rfl, hIz.1.trans hIz.2⟩ hIz hI

/-- **Inventory rises strictly with supply** unless there is a stockout at both supplies. -/
theorem inventory_lt (h : IsEquilibrium μ C D H k z I) (h' : IsEquilibrium μ C D H k z' I')
    (hD : IsInverseDemand C D) (hH : ∀ᵐ ω ∂μ, H ω ∈ C)
    (hint : ∀ J ∈ Icc 0 z, Integrable (fun ω ↦ D (H ω + J)) μ) (hzz' : z < z')
    (hpos : 0 < I ∨ 0 < I') : I < I' := by
  by_contra! hle
  have hI : 0 < I := hpos.elim id fun hI' ↦ hI'.trans_le hle
  have hIz := h.mem_Icc hD
  linarith [h.forward_eq hI, h'.forward_le,
    hD.strictAntiOn h.consumption_mem h'.consumption_mem (by linarith),
    (hD.forward_strictAntiOn hH hint).antitoneOn ⟨h'.nonneg, hle.trans hIz.2⟩ hIz hle]

/-- **The forward falls strictly with supply** once there is inventory at the larger supply. -/
theorem forward_lt (h : IsEquilibrium μ C D H k z I) (h' : IsEquilibrium μ C D H k z' I')
    (hD : IsInverseDemand C D) (hH : ∀ᵐ ω ∂μ, H ω ∈ C)
    (hint : ∀ J ∈ Icc 0 z', Integrable (fun ω ↦ D (H ω + J)) μ) (hzz' : z < z')
    (hI' : 0 < I') : forward μ D H I' < forward μ D H I :=
  have hlt := h.inventory_lt h' hD hH (fun J hJ ↦ hint J ⟨hJ.1, hJ.2.trans hzz'.le⟩) hzz' (.inr hI')
  hD.forward_strictAntiOn hH hint ⟨h.nonneg, hlt.le.trans (h'.mem_Icc hD).2⟩ (h'.mem_Icc hD) hlt

/-- **The forward never rises with supply.** -/
theorem forward_anti (h : IsEquilibrium μ C D H k z I) (h' : IsEquilibrium μ C D H k z' I')
    (hD : IsInverseDemand C D) (hH : ∀ᵐ ω ∂μ, H ω ∈ C)
    (hint : ∀ J ∈ Icc 0 z', Integrable (fun ω ↦ D (H ω + J)) μ) (hzz' : z < z') :
    forward μ D H I' ≤ forward μ D H I := by
  rcases h'.nonneg.eq_or_lt with rfl | hI'
  · rcases h.nonneg.eq_or_lt with rfl | hI
    · exact le_rfl
    · exact absurd (h.inventory_lt h' hD hH (fun J hJ ↦ hint J ⟨hJ.1, hJ.2.trans hzz'.le⟩) hzz'
        (.inl hI)) hI.not_gt
  · exact (h.forward_lt h' hD hH hint hzz' hI').le

end IsEquilibrium

/-- **The isoelastic curve is an inverse demand** on `(0, ∞)`, where it blows up at `0`. -/
theorem isInverseDemand_isoelastic {a p ε : ℝ} (ha : 0 < a) (hp : 0 < p) (hε : 0 < ε) :
    IsInverseDemand (Ioi 0) (invDemandIsoelastic a p ε) where
  Ioi_subset := le_rfl
  subset_Ici := Ioi_subset_Ici_self
  strictAntiOn _ hx _ hy hxy := mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow (div_pos ha hy).le (div_lt_div_of_pos_left ha hx hxy) hε) hp

/-- **The isoelastic storage equilibrium exists and is unique.** -/
theorem existsUnique_isEquilibrium_isoelastic [IsProbabilityMeasure μ] {a p ε : ℝ} (ha : 0 < a)
    (hp : 0 < p) (hε : 0 < ε) (hHm : AEMeasurable H μ) (hH : ∀ᵐ ω ∂μ, 0 < H ω)
    (hint : Integrable (fun ω ↦ invDemandIsoelastic a p ε (H ω)) μ) (hz : 0 < z) (hk : 0 ≤ k) :
    ∃! I, IsEquilibrium μ (Ioi 0) (invDemandIsoelastic a p ε) H k z I := by
  have hD := isInverseDemand_isoelastic ha hp hε
  refine existsUnique_isEquilibrium hD (fun x hx ↦ ?_) hH (fun J hJ ↦ ?_) hz hk
  · exact (continuousAt_const.mul ((continuousAt_const.div continuousAt_id
      (ne_of_gt hx)).rpow_const (.inr hε.le))).continuousWithinAt
  · refine hint.mono' ?_ (hH.mono fun ω hω ↦ ?_)
    · unfold invDemandIsoelastic
      exact (((hHm.add_const J).const_div a).pow_const ε |>.const_mul p).aestronglyMeasurable
    · have hω' : 0 < H ω + J := add_pos_of_pos_of_nonneg hω hJ.1
      rw [invDemandIsoelastic, Real.norm_of_nonneg
        (mul_nonneg hp.le (Real.rpow_nonneg (div_pos ha hω').le ε))]
      exact hD.strictAntiOn.antitoneOn hω hω' (by linarith [hJ.1])

end MathFinLib.CompetitiveStorage
