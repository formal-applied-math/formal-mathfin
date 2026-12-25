/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.Market
public import MathFinLib.Probability.Analysis.CadlagStieltjes
public import BrownianMotion.StochasticIntegral.LocalMartingale
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.Probability.Process.Predictable
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo
public import Mathlib.Topology.Order.Cadlag

/-!
# Markets with proportional transaction costs

A market with one risky asset whose ask price is `S` and whose bid price is `(1 − λ) S`, and a bank
account that is the numéraire of the underlying `Market`: shares are bought at the ask and sold at
the bid. The setting is Jouini–Kallal's, in the form of Czichowsky, Schachermayer and Yang.

A strategy is a pair of predictable processes `(φ⁰, φ¹)` of finite variation, the holdings in the
bank account and in shares. Its paths have left and right limits but are continuous from neither
side, and the two jumps at a date are two trades: the jump `φ u − φ (u−)` is made at the price
`S (u−)`, the jump `φ (u+) − φ u` at the price `S u`. `costIntegral S g s t` is the resulting
`∫ₛᵗ S dg` for a nondecreasing `g`, and `IsSelfFinancing` asks that the change of the bank account
is at most `−∫ S dφ¹↑ + ∫ (1 − λ) S dφ¹↓`.

`IsConsistentPriceSystem` is stated for any bid and ask processes over any time index, so that the
finite discrete markets of `Choice/Utility/ShadowPrice.lean` use the same notion.

## Main definitions

* `MathFinLib.IsConsistentPriceSystem`: a martingale `Z⁰ > 0` and a local martingale `Z¹` with
  `Z¹ / Z⁰` between bid and ask.
* `MathFinLib.ProportionalCostMarket`: a `Market` with one positive càdlàg asset and a cost rate
  `0 < λ < 1`; `ask` and `bid`.
* `MathFinLib.upVariation`, `MathFinLib.downVariation`: the Jordan decomposition of a path.
* `MathFinLib.costIntegral`: `∫ₛᵗ X dg` with each jump of `g` priced on its own side.
* `ProportionalCostMarket.IsSelfFinancing`, `ProportionalCostMarket.liquidation`,
  `ProportionalCostMarket.IsAdmissible`.

## Main results

* `MathFinLib.upVariation_of_monotone`: a nondecreasing path is its own increasing part.
* `MathFinLib.costIntegral_const`: at a constant price the integral is the price times the
  increment.
* `MathFinLib.costIntegral_indicator_Ici`, `MathFinLib.costIntegral_indicator_Ioi`: a jump from
  the left is priced at `X (τ−)`, a jump to the right at `X τ`.
* `MathFinLib.costIntegral_mono`: a higher càdlàg price gives a larger integral.
* `ProportionalCostMarket.IsSelfFinancing.budget_of_mem_spread`: a strategy that is self-financing
  with costs satisfies the budget without spread at every càdlàg price between bid and ask.
* `ProportionalCostMarket.liquidation_le`: the liquidation value is at most the value at such a
  price.

## References

* [C. Czichowsky, W. Schachermayer and J. Yang, *Shadow prices for continuous
  processes*][CzichowskySchachermayerYang2017], §2 (self-financing strategies, the liquidation value
  and consistent price systems, there for a continuous price).
* [J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*][JacodShiryaev2003],
  §I.1 (local martingales) and §I.3 (processes of finite variation).

## Tags

transaction costs, bid-ask spread, consistent price system, self-financing, liquidation value,
admissible strategy, finite variation, MSC 91G10, MSC 60G44, JEL G11, JEL G12
-/

@[expose] public section

open MeasureTheory Set Function Filter ProbabilityTheory
open scoped NNReal Topology

namespace MathFinLib

section ConsistentPrices

variable {ι Ω : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  {mΩ : MeasurableSpace Ω}

/-- **A consistent price system** up to `T` for the bid and ask processes: a positive process `Z⁰`
that is a martingale up to `T`, and a process `Z¹` that is a local martingale when frozen at `T`,
whose ratio `Z¹ / Z⁰` lies between bid and ask at every date up to `T`, almost surely. -/
structure IsConsistentPriceSystem (P : Measure Ω) (𝓕 : Filtration ι mΩ) (T : ι)
    (bid ask Z₀ Z₁ : ι → Ω → ℝ) : Prop where
  pos : ∀ t ω, 0 < Z₀ t ω
  martingale : Martingale (fun t ↦ Z₀ (min t T)) 𝓕 P
  localMartingale : IsLocalMartingale (fun t ↦ Z₁ (min t T)) 𝓕 P
  mem_spread : ∀ᵐ ω ∂P, ∀ t ≤ T, Z₁ t ω / Z₀ t ω ∈ Icc (bid t ω) (ask t ω)

end ConsistentPrices

/-! ### The integral against the holdings -/

/-- The increasing part of a path of locally bounded variation, null at `0`. -/
noncomputable def upVariation (ψ : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  (variationOnFromTo ψ univ 0 t + (ψ t - ψ 0)) / 2

/-- The decreasing part of a path of locally bounded variation, null at `0`. -/
noncomputable def downVariation (ψ : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  (variationOnFromTo ψ univ 0 t - (ψ t - ψ 0)) / 2

theorem upVariation_sub_downVariation (ψ : ℝ≥0 → ℝ) (t : ℝ≥0) :
    upVariation ψ t - downVariation ψ t = ψ t - ψ 0 := by
  unfold upVariation downVariation
  ring

theorem monotone_upVariation {ψ : ℝ≥0 → ℝ} (hψ : LocallyBoundedVariationOn ψ univ) :
    Monotone (upVariation ψ) := fun a b hab ↦ by
  have h := variationOnFromTo.add_self_monotoneOn hψ (mem_univ 0) (mem_univ a) (mem_univ b) hab
  simp only [Pi.add_apply] at h
  unfold upVariation
  linarith

theorem monotone_downVariation {ψ : ℝ≥0 → ℝ} (hψ : LocallyBoundedVariationOn ψ univ) :
    Monotone (downVariation ψ) := fun a b hab ↦ by
  have h := variationOnFromTo.sub_self_monotoneOn hψ (mem_univ 0) (mem_univ a) (mem_univ b) hab
  simp only [Pi.sub_apply] at h
  unfold downVariation
  linarith

/-- A nondecreasing path is its own increasing part. -/
theorem upVariation_of_monotone {ψ : ℝ≥0 → ℝ} (hψ : Monotone ψ) :
    upVariation ψ = fun t ↦ ψ t - ψ 0 := by
  funext t
  rw [upVariation, variationOnFromTo.eq_of_le _ _ (zero_le : 0 ≤ t),
    (hψ.monotoneOn univ).eVariationOn_eq (mem_univ 0) (mem_univ t),
    ENNReal.toReal_ofReal (sub_nonneg.2 (hψ zero_le))]
  ring

/-- A nondecreasing path has no decreasing part. -/
theorem downVariation_of_monotone {ψ : ℝ≥0 → ℝ} (hψ : Monotone ψ) : downVariation ψ = 0 := by
  funext t
  have h := upVariation_sub_downVariation ψ t
  rw [upVariation_of_monotone hψ] at h
  simpa using h

open scoped Classical in
/-- **`∫ₛᵗ X dg`** for a price `X` and a nondecreasing `g`, for `s < t`: the Stieltjes integral of
`X (u−)` over `(s, t)`, corrected so that each right jump `g (u+) − g u` is priced at `X u`, plus
the right jump at `s` and the left jump `g t − g (t−)` at `t`. A left jump at `u` is thus priced
at `X (u−)` and a right jump at `X u`. It is `0` when `g` is not monotone. -/
noncomputable def costIntegral (X g : ℝ≥0 → ℝ) (s t : ℝ≥0) : ℝ :=
  if hg : Monotone g then
    (∫ u in Ioo s t, leftLim X u ∂hg.stieltjesFunction.measure)
      + (∑' u : Ioo s t, (X u - leftLim X u) * (rightLim g u - g u))
      + X s * (rightLim g s - g s) + leftLim X t * (g t - leftLim g t)
  else 0

/-- **At a constant price the integral is the price times the increment**: all jumps of `g` are
counted once. -/
theorem costIntegral_const {g : ℝ≥0 → ℝ} (hg : Monotone g) (c : ℝ) {s t : ℝ≥0} (hst : s < t) :
    costIntegral (fun _ ↦ c) g s t = c * (g t - g s) := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨s, hst⟩
  have hc (u : ℝ≥0) : leftLim (fun _ : ℝ≥0 ↦ c) u = c := by
    rcases (𝓝[<] u).eq_or_neBot with h | h
    · exact leftLim_eq_of_eq_bot _ h
    · exact leftLim_eq_of_tendsto tendsto_const_nhds
  have hle : rightLim g s ≤ leftLim g t := by
    obtain ⟨m, hsm, hmt⟩ := exists_between hst
    exact (hg.rightLim_le hsm).trans (hg.le_leftLim hmt)
  simp only [costIntegral, dite_eq_left hg, hc, sub_self, zero_mul, tsum_zero, add_zero]
  rw [setIntegral_const, measureReal_def, measure_stieltjesFunction_Ioo hg,
    ENNReal.toReal_ofReal (sub_nonneg.2 hle), smul_eq_mul]
  ring

/-- **A trade made by a jump from the left is priced at `X (τ−)`**: one unit held from `τ` on. -/
theorem costIntegral_indicator_Ici (X : ℝ≥0 → ℝ) {s τ t : ℝ≥0} (hτ : τ ∈ Ioo s t) :
    costIntegral X ((Ici τ).indicator 1) s t = leftLim X τ := by
  have hτ0 : 0 < τ := pos_of_gt hτ.1
  have ht0 : 0 < t := pos_of_gt hτ.2
  have hg := monotone_indicator_one_of_isUpperSet ((IsUpperSet.Ici τ))
  have hr := rightLim_indicator_unitStep (τ := τ) (A := Ici τ)
    Ioi_subset_Ici_self subset_rfl
  have hl {u : ℝ≥0} (hu : 0 < u) := leftLim_indicator_unitStep (τ := τ) (A := Ici τ)
    Ioi_subset_Ici_self subset_rfl hu
  have h0 (u : Ioo s t) : (X u - leftLim X u)
      * (rightLim ((Ici τ).indicator (1 : ℝ≥0 → ℝ)) u - (Ici τ).indicator 1 u.1) = 0 := by
    classical
    rw [hr, indicator_apply]
    simp
  rw [costIntegral, dite_eq_left hg, setIntegral_stieltjes_of_unit_jump hg hτ
    (by simp [hr, hl hτ0])
    (by simp [hr, hl ht0, hτ.2, not_le.2 hτ.1]),
    tsum_congr h0, tsum_zero]
  simp [hr, hl ht0, hτ.2, not_le.2 hτ.1,
    indicator_of_mem (show t ∈ Ici τ from hτ.2.le)]

/-- **A trade made by a jump to the right is priced at `X τ`**: one unit held after `τ`. -/
theorem costIntegral_indicator_Ioi (X : ℝ≥0 → ℝ) {s τ t : ℝ≥0} (hτ : τ ∈ Ioo s t) :
    costIntegral X ((Ioi τ).indicator 1) s t = X τ := by
  classical
  have hτ0 : 0 < τ := pos_of_gt hτ.1
  have ht0 : 0 < t := pos_of_gt hτ.2
  have hg := monotone_indicator_one_of_isUpperSet ((IsUpperSet.Ioi τ))
  have hr := rightLim_indicator_unitStep (τ := τ) (A := Ioi τ)
    subset_rfl Ioi_subset_Ici_self
  have hl {u : ℝ≥0} (hu : 0 < u) := leftLim_indicator_unitStep (τ := τ) (A := Ioi τ)
    subset_rfl Ioi_subset_Ici_self hu
  have h0 (u : Ioo s t) (hu : u ≠ ⟨τ, hτ⟩) : (X u - leftLim X u)
      * (rightLim ((Ioi τ).indicator (1 : ℝ≥0 → ℝ)) u - (Ioi τ).indicator 1 u.1) = 0 := by
    have hne : u.1 ≠ τ := fun h ↦ hu (Subtype.ext h)
    rw [hr, indicator_apply]
    simp only [mem_Ioi, hne.symm.le_iff_lt, Pi.one_apply, sub_self, mul_zero]
  rw [costIntegral, dite_eq_left hg, setIntegral_stieltjes_of_unit_jump hg hτ
    (by simp [hr, hl hτ0])
    (by simp [hr, hl ht0, hτ.2, not_le.2 hτ.1]),
    tsum_eq_single _ h0]
  simp [hr, hl ht0, hτ.2, not_le.2 hτ.1,
    not_lt.2 hτ.1.le]

/-! ### A higher price gives a larger integral -/

/-- **The integral is monotone in a càdlàg price**: each jump of `g` is a trade in one direction, so
it costs more at a higher price. -/
theorem costIntegral_mono {X Y g : ℝ≥0 → ℝ} (hX : IsCadlag X) (hY : IsCadlag Y)
    (hXY : ∀ u, X u ≤ Y u) (s t : ℝ≥0) :
    costIntegral X g s t ≤ costIntegral Y g s t := by
  by_cases hg : Monotone g
  swap
  · simp [costIntegral, hg]
  have hleft (u : ℝ≥0) : leftLim X u ≤ leftLim Y u := by
    rcases (𝓝[<] u).eq_or_neBot with h | h
    · rw [leftLim_eq_of_eq_bot _ h, leftLim_eq_of_eq_bot _ h]
      exact hXY u
    exact le_of_tendsto_of_tendsto' (hX.tendsto_nhdsLT_leftLim u) (hY.tendsto_nhdsLT_leftLim u) hXY
  have hjump (u : ℝ≥0) : 0 ≤ rightLim g u - g u := sub_nonneg.2 (hg.le_rightLim le_rfl)
  have hiX := integrableOn_leftLim_of_isCadlag hX hg s t
  have hiY := integrableOn_leftLim_of_isCadlag hY hg s t
  set a : ℝ≥0 → ℝ := fun u ↦ leftLim Y u - leftLim X u with ha
  have ha0 (u : ℝ≥0) : 0 ≤ a u := sub_nonneg.2 (hleft u)
  have hia : IntegrableOn a (Ioo s t) hg.stieltjesFunction.measure := hiY.sub hiX
  -- the left limits at the right jumps are part of the integral
  have hsum : Summable fun u : Ioo s t ↦ a u * (rightLim g u - g u) := by
    obtain ⟨CX, hCX⟩ := exists_abs_le_of_isCadlag hX t
    obtain ⟨CY, hCY⟩ := exists_abs_le_of_isCadlag hY t
    refine Summable.of_nonneg_of_le (fun u ↦ mul_nonneg (ha0 u) (hjump u)) (fun u ↦ ?_)
      ((summable_rightJump hg s t).mul_left (CY + CX))
    refine mul_le_mul_of_nonneg_right ((le_abs_self _).trans ((abs_sub _ _).trans ?_)) (hjump u)
    exact add_le_add (hCY u u.2.2.le).2 (hCX u u.2.2.le).2
  have hle : ∑' u : Ioo s t, a u * (rightLim g u - g u)
      ≤ ∫ u in Ioo s t, a u ∂hg.stieltjesFunction.measure := by
    refine hsum.tsum_le_of_sum_le fun F ↦ ?_
    have hsub : ((F.map (Embedding.subtype _) : Finset ℝ≥0) : Set ℝ≥0) ⊆ Ioo s t := fun u hu ↦ by
      obtain ⟨v, -, rfl⟩ := Finset.mem_map.1 hu
      exact v.2
    refine le_trans ?_ (setIntegral_mono_set hia (.of_forall ha0) (.of_forall hsub))
    rw [setIntegral_finset _ (hia.mono_set hsub), Finset.sum_map]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    have : (𝓝[<] (u : ℝ≥0)).NeBot := nhdsLT_neBot_of_exists_lt ⟨s, u.2.1⟩
    rw [Embedding.coe_subtype, measureReal_def, measure_stieltjesFunction_singleton hg,
      ENNReal.toReal_ofReal (sub_nonneg.2 ((hg.leftLim_le le_rfl).trans (hg.le_rightLim le_rfl))),
      smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left (hg.leftLim_le le_rfl) _) (ha0 _)
  have hsX := summable_rightJump_mul hX hg s t
  have hsY := summable_rightJump_mul hY hg s t
  have htsum : 0 ≤ (∑' u : Ioo s t, (Y u - leftLim Y u) * (rightLim g u - g u))
      - (∑' u : Ioo s t, (X u - leftLim X u) * (rightLim g u - g u))
      + ∑' u : Ioo s t, a u * (rightLim g u - g u) := by
    rw [← hsY.tsum_sub hsX, ← (hsY.sub hsX).tsum_add hsum]
    refine tsum_nonneg fun u ↦ ?_
    have h := mul_nonneg (sub_nonneg.2 (hXY u)) (hjump u)
    simp only [ha]
    linear_combination h
  have hint : ∫ u in Ioo s t, a u ∂hg.stieltjesFunction.measure
      = (∫ u in Ioo s t, leftLim Y u ∂hg.stieltjesFunction.measure)
        - ∫ u in Ioo s t, leftLim X u ∂hg.stieltjesFunction.measure := integral_sub hiY hiX
  have hfirst := mul_le_mul_of_nonneg_right (hXY s) (hjump s)
  have hlast := mul_le_mul_of_nonneg_right (hleft t) (sub_nonneg.2 (hg.leftLim_le le_rfl) :
    0 ≤ g t - leftLim g t)
  simp only [costIntegral, dite_eq_left hg]
  linarith

/-! ### The market -/

/-- **A market with proportional transaction costs**: a market with one asset, whose price in units
of the numéraire is the ask price, positive with càdlàg paths, and a cost rate `0 < λ < 1`. -/
structure ProportionalCostMarket (Ω : Type*) [MeasurableSpace Ω] extends Market Unit Ω where
  /-- The proportional cost `λ`. -/
  cost : ℝ
  cost_pos : 0 < cost
  cost_lt_one : cost < 1
  asset_pos : ∀ t ω, 0 < asset () t ω
  isCadlag_ask : ∀ ω, IsCadlag fun t ↦ toMarket.deflated () t ω

namespace ProportionalCostMarket

variable {Ω : Type*} [MeasurableSpace Ω] (M : ProportionalCostMarket Ω)

/-- The ask price `S`, in units of the numéraire. -/
noncomputable def ask (t : ℝ≥0) (ω : Ω) : ℝ := M.deflated () t ω

/-- The bid price `(1 − λ) S`. -/
noncomputable def bid (t : ℝ≥0) (ω : Ω) : ℝ := (1 - M.cost) * M.ask t ω

theorem ask_pos (t : ℝ≥0) (ω : Ω) : 0 < M.ask t ω :=
  div_pos (M.asset_pos t ω) (M.numeraire_pos t ω)

theorem bid_pos (t : ℝ≥0) (ω : Ω) : 0 < M.bid t ω :=
  mul_pos (sub_pos.2 M.cost_lt_one) (M.ask_pos t ω)

theorem bid_lt_ask (t : ℝ≥0) (ω : Ω) : M.bid t ω < M.ask t ω :=
  mul_lt_of_lt_one_left (M.ask_pos t ω) (sub_lt_self 1 M.cost_pos)

/-- **A self-financing strategy** up to `T`: predictable holdings `φ₀` in the bank account and `φ₁`
in shares, with paths of locally bounded variation, such that over every interval the bank account
pays for the shares bought at the ask and receives at most the bid for the shares sold. -/
structure IsSelfFinancing (T : ℝ≥0) (φ₀ φ₁ : ℝ≥0 → Ω → ℝ) : Prop where
  predictable_bank : IsStronglyPredictable M.𝓕 φ₀
  predictable_shares : IsStronglyPredictable M.𝓕 φ₁
  variation_bank : ∀ ω, LocallyBoundedVariationOn (fun t ↦ φ₀ t ω) univ
  variation_shares : ∀ ω, LocallyBoundedVariationOn (fun t ↦ φ₁ t ω) univ
  budget : ∀ᵐ ω ∂M.P, ∀ s t, s < t → t ≤ T → φ₀ t ω - φ₀ s ω ≤
    -costIntegral (M.ask · ω) (upVariation (φ₁ · ω)) s t
      + costIntegral (M.bid · ω) (downVariation (φ₁ · ω)) s t

/-- **The liquidation value** of the holdings at `t`: a long position is sold at the bid, a short
position bought back at the ask. -/
noncomputable def liquidation (φ₀ φ₁ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  φ₀ t ω + max (φ₁ t ω) 0 * M.bid t ω - max (-φ₁ t ω) 0 * M.ask t ω

/-- **An admissible strategy**: self-financing, with a nonnegative liquidation value at all dates
up to `T`, almost surely. -/
structure IsAdmissible (T : ℝ≥0) (φ₀ φ₁ : ℝ≥0 → Ω → ℝ) : Prop
    extends M.IsSelfFinancing T φ₀ φ₁ where
  liquidation_nonneg : ∀ᵐ ω ∂M.P, ∀ t ≤ T, 0 ≤ M.liquidation φ₀ φ₁ t ω

theorem isCadlag_bid (ω : Ω) : IsCadlag fun t ↦ M.bid t ω where
  isRightContinuous x := ((M.isCadlag_ask ω).isRightContinuous x).const_mul _
  tendsto_nhdsLT x :=
    let ⟨l, hl⟩ := (M.isCadlag_ask ω).tendsto_nhdsLT x
    ⟨(1 - M.cost) * l, hl.const_mul (1 - M.cost)⟩

/-- **The liquidation value is at most the value at any price in the spread.** -/
theorem liquidation_le {φ₀ φ₁ : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {ω : Ω} {x : ℝ}
    (hx : x ∈ Icc (M.bid t ω) (M.ask t ω)) :
    M.liquidation φ₀ φ₁ t ω ≤ φ₀ t ω + φ₁ t ω * x := by
  have h₁ := mul_le_mul_of_nonneg_left hx.1 (le_max_right (φ₁ t ω) 0)
  have h₂ := mul_le_mul_of_nonneg_left hx.2 (le_max_right (-φ₁ t ω) 0)
  have h₃ : max (φ₁ t ω) 0 * x - max (-φ₁ t ω) 0 * x = φ₁ t ω * x := by
    rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]
  unfold liquidation
  linarith

/-- **Costs only restrict**: a strategy that is self-financing with transaction costs satisfies the
budget of the market without spread at every càdlàg price between bid and ask. -/
theorem IsSelfFinancing.budget_of_mem_spread {M : ProportionalCostMarket Ω} {T : ℝ≥0}
    {φ₀ φ₁ X : ℝ≥0 → Ω → ℝ} (h : M.IsSelfFinancing T φ₀ φ₁) (hX : ∀ ω, IsCadlag fun t ↦ X t ω)
    (hmem : ∀ t ω, X t ω ∈ Icc (M.bid t ω) (M.ask t ω)) :
    ∀ᵐ ω ∂M.P, ∀ s t, s < t → t ≤ T → φ₀ t ω - φ₀ s ω ≤
      -costIntegral (X · ω) (upVariation (φ₁ · ω)) s t
        + costIntegral (X · ω) (downVariation (φ₁ · ω)) s t := by
  filter_upwards [h.budget] with ω hω s t hst ht
  have hup := costIntegral_mono (g := upVariation (φ₁ · ω)) (hX ω) (M.isCadlag_ask ω)
    (fun u ↦ (hmem u ω).2) s t
  have hdown := costIntegral_mono (g := downVariation (φ₁ · ω)) (M.isCadlag_bid ω) (hX ω)
    (fun u ↦ (hmem u ω).1) s t
  exact (hω s t hst ht).trans (add_le_add (neg_le_neg hup) hdown)

end ProportionalCostMarket

end MathFinLib
