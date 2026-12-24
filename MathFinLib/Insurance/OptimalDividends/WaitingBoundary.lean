/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Insurance.OptimalDividends.HoldingGain
public import Mathlib.Analysis.Convex.Deriv

/-!
# A piece of the free boundary at which waiting is optimal

In the optimal dividend problem of two companies (`DividendModel`), the free boundary separates the
surpluses at which a company pays a lump at once from those at which both wait. One might expect
that at each of its points an optimal strategy pays: a lump, or at a rate that keeps the surplus on
the boundary. This file gives a criterion for a whole piece of the boundary at which this is false.
Every optimal strategy pays nothing there for a positive time, and the premiums carry the surplus
off the boundary into the waiting region (`IsWaitingBoundaryPoint`).

The companies are numbered as in the text: company 1 has the index `0` and company 2 the index `1`.
Every claim costs company 1 the same amount `m`. So with less than `m` company 1 is ruined by the
next claim, and its surplus is worth keeping only if it reaches `m` before that claim. When it does,
the best surplus of company 2 is the `y` at which the gain from surviving the next claim is
largest. A surplus of company 2 a little below `y` is worth more than its weight at that later
time, but the time before is discounted. The boundary is where the two effects balance: there the
marginal worth of the surplus of company 2 is its weight, and it is larger at every later time on
the way to `m`. So the boundary is touched only once.

The largest value is found exactly. By `Strategy.value_le_of_holdGain` a strategy earns at most the
mean of its gain at the next claim, the gain is concave, and `IsThreshold` is the condition under
which it is enough to bring company 1 to one level `m`.

## Main definitions

* `DividendModel.IsWaitingBoundaryPoint`: a point on the free boundary from which every optimal
  strategy waits, for any number of companies.
* `DividendModel.IsThreshold`: more than one survived claim ahead is not worth a wait.
* `DividendModel.IsWaitingArc`: the gain of company 2 near its best level, with its slope.
* `DividendModel.waitTime`, `DividendModel.approach`: the parametrization of the boundary.
* `DividendModel.arcGain`, `DividendModel.arcSlope`: the mean gain on the way from such a surplus,
  and its slope in the surplus of company 2.

## Main results

* `DividendModel.IsWaitingBoundaryPoint.not_lump_not_slide`: from such a point no optimal strategy
  pays a lump at once, and none keeps the surplus in the closed payment regions.
* `DividendModel.IsWaitingBoundaryPoint.surplus_mem_interior`: instead the surplus moves into the
  interior of the waiting region.
* `DividendModel.IsWaitingArc.value_eq_arcGain`: the optimal value near the points of an arc.
* `DividendModel.IsWaitingArc.isWaitingBoundaryPoint`: the points `approach m y (waitTime σ T) T`
  for `0 < T < T₁` are such points.
* `DividendModel.exists_isWaitingArc`: an arc exists if `IsThreshold` holds and the gain at the
  level `m` is concave, with a positive largest value at some `y > 0`, and is continuously
  differentiable and strictly smaller just below `y`.

## References

* [P. Azcue and N. Muler, *A multidimensional problem of optimal dividends with irreversible
  switching: a convergent numerical scheme*][AzcueMuler2018], Sections 2 and 6

## Tags

optimal dividends, singular control, free boundary, compound Poisson, ruin, MSC 91G05, MSC 93E20,
JEL G22
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Function
open scoped ENNReal

namespace MathFinLib

namespace DividendModel

/-! ### Boundary points at which every optimal strategy waits -/

section Boundary

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : DividendModel ι}

/-- `P > 0` is on the free boundary between the payment region of company `i` and the waiting
region, and in no payment region. An optimal strategy from `P` exists, and every one pays nothing
before the time `t > 0` and before the first claim. Meanwhile the premiums carry the surplus through
the interior of the waiting region and outside the closed payment regions. -/
structure IsWaitingBoundaryPoint (M : DividendModel ι) (i : ι) (P : ι → ℝ) (t : ℝ) : Prop where
  pos : ∀ j, 0 < P j
  time_pos : 0 < t
  mem_closure_payRegion : P ∈ closure (interior (M.payRegion i))
  mem_closure_waitRegion : P ∈ closure (interior M.waitRegion)
  notMem_payRegion : ∀ j, P ∉ M.payRegion j
  exists_isOptimal : ∃ L : M.Strategy P, L.IsOptimal
  paysNothingBefore : ∀ L : M.Strategy P, L.IsOptimal → L.PaysNothingBefore t
  drift : ∀ s, 0 < s → s < t → P + s • M.premium ∈ interior M.waitRegion ∧
    ∀ j, P + s • M.premium ∉ closure (M.payRegion j)

namespace IsWaitingBoundaryPoint

variable {i : ι} {P : ι → ℝ} {t : ℝ}

lemma mem_frontier (h : M.IsWaitingBoundaryPoint i P t) : P ∈ frontier (M.payRegion i) :=
  ⟨closure_mono interior_subset h.mem_closure_payRegion,
    fun h' ↦ h.notMem_payRegion i (interior_subset h')⟩

/-- Before `t` and the first claim an optimal strategy only collects the premiums. -/
private lemma surplus_eq (h : M.IsWaitingBoundaryPoint i P t) (L : M.Strategy P) (hL : L.IsOptimal)
    {ω : Scenario ι} (hω : IsRegularScenario ω) {s : ℝ} (hst : s < t) (hs1 : s < claimTime ω 1) :
    (M.reserve P ω 0 s - fun j ↦ L.pay ω j s) = P + s • M.premium := by
  ext j
  simp [reserve, h.paysNothingBefore L hL ω hω s hst hs1 j]

/-- **From such a point the surplus moves into the waiting region.** In every regular scenario, and
at every time in `(0, t)` before the first claim, the surplus of an optimal strategy is in the
interior of the waiting region. -/
theorem surplus_mem_interior (h : M.IsWaitingBoundaryPoint i P t) (L : M.Strategy P)
    (hL : L.IsOptimal) {ω : Scenario ι} (hω : IsRegularScenario ω) {s : ℝ} (hs0 : 0 < s)
    (hst : s < t) (hs1 : s < claimTime ω 1) :
    (M.reserve P ω 0 s - fun j ↦ L.pay ω j s) ∈ interior M.waitRegion :=
  h.surplus_eq L hL hω hst hs1 ▸ (h.drift s hs0 hst).1

/-- **At such a point the dichotomy "slide or lump" fails.** No optimal strategy pays a lump at
once, and none keeps the surplus in the closed payment regions for a positive time. In particular
none keeps it on their boundaries. -/
theorem not_lump_not_slide (h : M.IsWaitingBoundaryPoint i P t) (L : M.Strategy P)
    (hL : L.IsOptimal) :
    ¬ L.LumpAtStart ∧ ¬ L.StaysIn (⋃ j, closure (M.payRegion j)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨ω, hω, j, hj⟩
    exact hj.ne' (h.paysNothingBefore L hL ω hω 0 h.time_pos (hω.claimTime_pos 0) j)
  · rintro ⟨ε, hε, ω, hω, hs⟩
    obtain ⟨s, hs0, hs'⟩ := exists_between (lt_min hε (lt_min h.time_pos (hω.claimTime_pos 0)))
    obtain ⟨hs1, hs2, hs3⟩ : s < ε ∧ s < t ∧ s < claimTime ω 1 := by simpa [lt_min_iff] using hs'
    obtain ⟨j, hj⟩ := mem_iUnion.1 (h.surplus_eq L hL hω hs2 hs3 ▸ hs s hs0.le hs1 hs3)
    exact (h.drift s hs0 hs2).2 j hj

end IsWaitingBoundaryPoint

end Boundary

/-! ### Two companies: the first loses `m` at each claim -/

variable {M : DividendModel (Fin 2)} {m : ℝ} {x : Fin 2 → ℝ}

private lemma dot_eq (d : Fin 2 → ℝ) : M.weight ⬝ᵥ d = M.weight 0 * d 0 + M.weight 1 * d 1 := by
  simp [dotProduct, Fin.sum_univ_two]

/-- The gain from holding the surplus `(m, y)` until the next claim. -/
noncomputable def levelGain (M : DividendModel (Fin 2)) (m y : ℝ) : ℝ := M.holdGain 0 ![m, y]

/-- Below the level `m` of company 1 the next claim is ruin, so nothing is gained by holding. -/
lemma holdGain_of_lt (hm : ∀ᵐ α ∂M.claimLaw, α 0 = m) (b : ℝ) {X : Fin 2 → ℝ} (hX : X 0 < m) :
    M.holdGain b X = -(M.weight ⬝ᵥ X) := by
  have h : M.claimLaw (Iic X) = 0 := by
    refine measure_mono_null (t := {α | ¬ α 0 = m}) (fun α hα h ↦ ?_) (ae_iff.1 hm)
    exact absurd (hα.out 0) (not_le.2 (hX.trans_eq h.symm))
  rw [holdGain, Measure.restrict_eq_zero.2 h, integral_zero_measure, mul_zero, zero_sub]

/-- Above the level `m`, the excess of company 1 only loses by waiting. -/
lemma holdGain_le (hm : ∀ᵐ α ∂M.claimLaw, α 0 = m) {b : ℝ} (hb : 0 ≤ b) {X : Fin 2 → ℝ}
    (hX : m ≤ X 0) :
    (M.discount + M.intensity) * M.holdGain b X
      ≤ (M.discount + M.intensity) * M.levelGain m (X 1)
        - M.discount * (M.weight 0 * (X 0 - m)) + M.intensity * b := by
  have hβ := M.clock_rate_pos
  set X' : Fin 2 → ℝ := ![m, X 1] with hX'
  have hset : Iic X =ᵐ[M.claimLaw] Iic X' := by
    filter_upwards [hm] with α hα
    simp [mem_Iic, Pi.le_def, Fin.forall_fin_two, hX', hα, hX]
  set e := M.weight 0 * (X 0 - m) + b with he
  have he0 : 0 ≤ e := by
    have := mul_nonneg (M.weight_pos 0).le (sub_nonneg.2 hX)
    positivity
  have h1 : ∫ α in Iic X, (M.weight ⬝ᵥ (X - α) + M.premiumWorth + b) ∂M.claimLaw
      ≤ ∫ α in Iic X', (M.weight ⬝ᵥ (X' - α) + M.premiumWorth + 0) ∂M.claimLaw + e := by
    rw [Measure.restrict_congr_set hset]
    have h2 : (fun α ↦ M.weight ⬝ᵥ (X - α) + M.premiumWorth + b)
        = fun α ↦ (M.weight ⬝ᵥ (X' - α) + M.premiumWorth + 0) + e := by
      ext α
      simp only [dot_eq, Pi.sub_apply, hX', Matrix.cons_val_zero, Matrix.cons_val_one, he]
      ring
    rw [h2, integral_add (M.integrableOn_left 0 X') (integrable_const _), setIntegral_const,
      smul_eq_mul]
    have := mul_le_mul_of_nonneg_right (measureReal_le_one (μ := M.claimLaw) (s := Iic X')) he0
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 M.intensity_pos.le
  have h3 (I : ℝ) : (M.discount + M.intensity) * (M.intensity / (M.discount + M.intensity) * I)
      = M.intensity * I := by field_simp
  rw [levelGain, holdGain, holdGain, mul_sub, mul_sub, h3, h3, ← hX']
  rw [mul_add] at h2
  simp only [dot_eq, hX', Matrix.cons_val_zero, Matrix.cons_val_one] at h2 ⊢
  rw [he] at h2
  linarith

/-- **When company 1 only waits for the level `m`.** Every claim costs company 1 the amount `m`,
and the gain at this level is at most `γ`. There is a surplus `h` of company 1 such that

* with more than `h` above `m`, the excess is better paid at once: the gain that a second survived
  claim could bring is at most what the discounting takes from `h`;
* with at most `h`, all is better paid at once: until the level `m` is reached, the discounting
  takes more than the gain from then on. -/
structure IsThreshold (M : DividendModel (Fin 2)) (m γ : ℝ) : Prop where
  pos : 0 < m
  claim_eq : ∀ᵐ α ∂M.claimLaw, α 0 = m
  gain_nonneg : 0 ≤ γ
  levelGain_le : ∀ y ≥ 0, M.levelGain m y ≤ γ
  exists_level : ∃ h, 0 ≤ h ∧ h ≤ m ∧ M.intensity * γ ≤ M.discount * (M.weight 0 * h) ∧
    (M.discount + M.intensity) * γ ≤ M.discount * (M.weight 0 *
      ((h + M.premium 0 / (M.discount + M.intensity)) *
          Real.exp ((M.discount + M.intensity) * ((m - h) / M.premium 0))
        - (m + M.premium 0 / (M.discount + M.intensity))))

lemma Strategy.le_surplus {ι : Type*} {M : DividendModel ι} {x : ι → ℝ} (L : M.Strategy x) (i : ι)
    {u v : ℝ} (h : u ≤ v) : L.surplus v i - M.premium i * (v - u) ≤ L.surplus u i := by
  have := (L.pre i).mono h
  simp only [Strategy.surplus]
  linarith

lemma Strategy.surplus_le {ι : Type*} {M : DividendModel ι} {x : ι → ℝ} (L : M.Strategy x) (i : ι)
    (u : ℝ) : L.surplus u i ≤ x i + M.premium i * u := by
  have := L.pre_nonneg i u
  simp only [Strategy.surplus]
  linarith

/-- Either the surplus of company `i` stays below `m`, or there is a first time `θ` at which it
reaches `m`. Before `θ` it is at least `m - pᵢ (θ - u)`, since it grows at most at the rate of the
premium. -/
lemma Strategy.exists_hit {ι : Type*} {M : DividendModel ι} {x : ι → ℝ} (L : M.Strategy x) (i : ι)
    (m : ℝ) :
    (∀ u, 0 ≤ u → L.surplus u i < m) ∨ ∃ θ, m ≤ x i + M.premium i * θ ∧ 0 ≤ θ ∧
      ∀ u, 0 ≤ u → u < θ → L.surplus u i < m ∧ m - M.premium i * (θ - u) ≤ L.surplus u i := by
  have hp := M.premium_pos i
  set S : Set ℝ := {u | 0 ≤ u ∧ m ≤ L.surplus u i}
  have hbdd : BddBelow S := ⟨0, fun u hu ↦ hu.1⟩
  refine or_iff_not_imp_left.2 fun hne ↦ ?_
  push Not at hne
  obtain ⟨u₀, hu₀⟩ : S.Nonempty := hne
  -- a lower bound for the times in `S` gives a lower bound for `θ`
  have hlow (r : ℝ) (h : ∀ v ∈ S, m ≤ r + M.premium i * v) : m ≤ r + M.premium i * sInf S := by
    have : (m - r) / M.premium i ≤ sInf S := le_csInf ⟨u₀, hu₀⟩ fun v hv ↦ by
      rw [div_le_iff₀ hp]
      linarith [h v hv]
    rw [div_le_iff₀ hp] at this
    linarith
  refine ⟨sInf S, hlow _ fun v hv ↦ hv.2.trans (L.surplus_le i v),
    le_csInf ⟨u₀, hu₀⟩ fun u hu ↦ hu.1, fun u hu hlt ↦ ⟨?_, ?_⟩⟩
  · by_contra h
    exact (csInf_le hbdd (show u ∈ S from ⟨hu, not_lt.1 h⟩)).not_gt hlt
  · have := hlow (L.surplus u i - M.premium i * u) fun v hv ↦ by
      linarith [hv.2, L.le_surplus i (hlt.le.trans (csInf_le hbdd hv))]
    linarith

private lemma dot_surplus_nonneg (L : M.Strategy x) {u : ℝ} (hu : 0 < u) :
    0 ≤ M.weight ⬝ᵥ L.surplus u :=
  M.dotProduct_weight_nonneg (L.surplus_nonneg hu.le)

namespace IsThreshold

variable {γ : ℝ}

/-- One step for a bound `b` that holds from every surplus. -/
private lemma value_le_step (hγ : M.IsThreshold m γ) {b : ℝ} (hb : 0 ≤ b)
    (hv : ∀ y, 0 ≤ y → M.value y ≤ ENNReal.ofReal (M.weight ⬝ᵥ y + M.premiumWorth + b))
    (L : M.Strategy x) {h : ℝ → ℝ} (hh : Integrable h M.clock)
    (h1 : ∀ u > 0, L.surplus u 0 < m → -(M.weight ⬝ᵥ L.surplus u) ≤ h u)
    (h2 : ∀ u > 0, m ≤ L.surplus u 0 →
      M.levelGain m (L.surplus u 1) + M.intensity / (M.discount + M.intensity) * b ≤ h u) :
    L.value ≤ ENNReal.ofReal (M.weight ⬝ᵥ x + M.premiumWorth + ∫ u, h u ∂M.clock) := by
  refine L.value_le_of_holdGain hh fun u hu ↦ ⟨b, hb, .of_forall fun α hα ↦ hv _ (sub_nonneg.2 hα),
    ?_⟩
  rcases lt_or_ge (L.surplus u 0) m with h | h
  · exact (holdGain_of_lt hγ.claim_eq b h).trans_le (h1 u hu h)
  · refine le_trans ?_ (h2 u hu h)
    have h3 := holdGain_le hγ.claim_eq hb h
    have h4 := mul_nonneg M.discount_pos.le (mul_nonneg (M.weight_pos 0).le (sub_nonneg.2 h))
    rw [← mul_le_mul_iff_right₀ M.clock_rate_pos, mul_add, ← mul_assoc,
      mul_div_cancel₀ _ M.clock_rate_pos.ne']
    linarith

/-- With at most the surplus `h` in company 1, the best is to pay out everything at once. -/
private lemma value_le_of_le (hγ : M.IsThreshold m γ) {b h : ℝ} (hb : 0 ≤ b)
    (hv : ∀ y, 0 ≤ y → M.value y ≤ ENNReal.ofReal (M.weight ⬝ᵥ y + M.premiumWorth + b))
    (hbγ : M.discount * b ≤ (M.discount + M.intensity) * γ) (hhm : h ≤ m)
    (hh : (M.discount + M.intensity) * γ ≤ M.discount * (M.weight 0 *
      ((h + M.premium 0 / (M.discount + M.intensity)) *
          Real.exp ((M.discount + M.intensity) * ((m - h) / M.premium 0))
        - (m + M.premium 0 / (M.discount + M.intensity)))))
    (hx : x 0 ≤ h) (L : M.Strategy x) :
    L.value ≤ ENNReal.ofReal (M.weight ⬝ᵥ x + M.premiumWorth) := by
  have hβ := M.clock_rate_pos
  have hc := M.discount_pos
  have hp := M.premium_pos 0
  have ha := M.weight_pos 0
  have hle0 (u : ℝ) (hu : 0 < u) : -(M.weight ⬝ᵥ L.surplus u) ≤ 0 :=
    neg_nonpos.2 (dot_surplus_nonneg L hu)
  rcases L.exists_hit 0 m with hit | ⟨θ, hθ, hθ0, hlt⟩
  · refine (hγ.value_le_step hb hv L (integrable_const 0) (fun u hu _ ↦ hle0 u hu)
      fun u hu h ↦ absurd (hit u hu.le) (not_lt.2 h)).trans_eq (by simp)
  -- the gain after the level is reached, and before that the loss from the discounting
  set β := M.discount + M.intensity
  set θ₀ := (m - h) / M.premium 0 with hθ₀
  have hpθ₀ : M.premium 0 * θ₀ = m - h := mul_div_cancel₀ _ hp.ne'
  have hθ₀0 : 0 ≤ θ₀ := div_nonneg (sub_nonneg.2 hhm) hp.le
  have hθθ₀ : θ₀ ≤ θ := by
    rw [hθ₀, div_le_iff₀ hp]
    linarith
  set g := β * γ / M.discount with hg
  have hg0 : 0 ≤ g := div_nonneg (mul_nonneg hβ.le hγ.gain_nonneg) hc.le
  obtain ⟨i1, e1⟩ := integral_affine_expMeasure hβ (-(M.weight 0 * h))
    (-(M.weight 0 * M.premium 0))
  obtain ⟨i2, e2⟩ := integral_affine_expMeasure hβ (g + M.weight 0 * m)
    (M.weight 0 * M.premium 0)
  obtain ⟨i3, e3⟩ := integral_expMeasure_delay hβ hθ₀0 i2
  obtain ⟨i4, e4⟩ := integral_expMeasure_delay hβ (sub_nonneg.2 hθθ₀) (i1.add i3)
  refine (hγ.value_le_step hb hv L i4 (fun u hu h1 ↦ ?_) fun u hu h1 ↦ ?_).trans
    (ENNReal.ofReal_le_ofReal ?_)
  · split_ifs with h2
    · simp only [Pi.add_apply]
      rcases lt_or_ge u θ with h3 | h3
      · rw [ite_eq_right (by linarith), dot_eq]
        have h4 := mul_le_mul_of_nonneg_left (hlt u hu.le h3).2 ha.le
        have h5 := mul_nonneg (M.weight_pos 1).le (L.surplus_nonneg hu.le 1)
        have h6 : M.weight 0 * M.premium 0 * θ₀ = M.weight 0 * (m - h) := by rw [mul_assoc, hpθ₀]
        linarith
      · rw [ite_eq_left (by linarith)]
        have h6 : M.weight 0 * M.premium 0 * θ₀ = M.weight 0 * (m - h) := by rw [mul_assoc, hpθ₀]
        linarith [hle0 u hu]
    · exact hle0 u hu
  · have h3 : θ ≤ u := not_lt.1 fun h ↦ absurd (hlt u hu.le h).1 (not_lt.2 h1)
    rw [ite_eq_left (by linarith), Pi.add_apply, ite_eq_left (by linarith)]
    have h6 : M.weight 0 * M.premium 0 * θ₀ = M.weight 0 * (m - h) := by rw [mul_assoc, hpθ₀]
    have h7 : M.levelGain m (L.surplus u 1) + M.intensity / β * b ≤ g := by
      have h8 := hγ.levelGain_le _ (L.surplus_nonneg hu.le 1)
      have h9 : M.discount * (M.intensity / β * b) ≤ M.intensity * γ := by
        rw [show M.discount * (M.intensity / β * b) = M.intensity / β * (M.discount * b) by ring,
          div_mul_eq_mul_div, div_le_iff₀ hβ]
        linarith [mul_le_mul_of_nonneg_left hbγ M.intensity_pos.le]
      rw [hg, le_div_iff₀ hc]
      have := mul_le_mul_of_nonneg_left h8 hc.le
      have hβ' : β * γ = M.discount * γ + M.intensity * γ := add_mul ..
      linarith
    linarith
  · rw [e4]
    refine add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_)
    have h1 := integral_add i1 i3
    simp only [Pi.add_apply] at h1 ⊢
    rw [h1, e1, e3, e2]
    have h2 : g ≤ M.weight 0 * ((h + M.premium 0 / β) * Real.exp (β * θ₀)
        - (m + M.premium 0 / β)) := by
      rw [hg, div_le_iff₀ hc]
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-(β * θ₀))).le
    have h4 : Real.exp (-(β * θ₀)) * Real.exp (β * θ₀) = 1 := by rw [← Real.exp_add]; simp
    have h5 : Real.exp (-(β * θ₀)) * (M.weight 0 * ((h + M.premium 0 / β) * Real.exp (β * θ₀)
        - (m + M.premium 0 / β))) = M.weight 0 * (h + M.premium 0 / β)
          - Real.exp (-(β * θ₀)) * (M.weight 0 * (m + M.premium 0 / β)) := by
      linear_combination M.weight 0 * (h + M.premium 0 / β) * h4
    have h6 : M.weight 0 * M.premium 0 / β = M.weight 0 * (M.premium 0 / β) := mul_div_assoc ..
    rw [h5] at h3
    rw [neg_div, h6]
    linarith

/-- **Reduction to one level.** For every strategy the gain from holding is at most `levelGain m` of
the surplus of company 2 while company 1 has at least `m`, and before that the surplus only loses by
waiting. -/
theorem value_le (hγ : M.IsThreshold m γ) (L : M.Strategy x) {h : ℝ → ℝ}
    (hh : Integrable h M.clock)
    (h1 : ∀ u > 0, L.surplus u 0 < m → -(M.weight ⬝ᵥ L.surplus u) ≤ h u)
    (h2 : ∀ u > 0, m ≤ L.surplus u 0 → M.levelGain m (L.surplus u 1) ≤ h u) :
    L.value ≤ ENNReal.ofReal (M.weight ⬝ᵥ x + M.premiumWorth + ∫ u, h u ∂M.clock) := by
  have hβ := M.clock_rate_pos
  have hc := M.discount_pos
  have hl := M.intensity_pos
  have hq (r : ℝ) : (M.discount + M.intensity) * (M.intensity / (M.discount + M.intensity) * r)
      = M.intensity * r := by field_simp
  obtain ⟨l, hl0, hlm, hK1, hK2⟩ := hγ.exists_level
  -- the least constant `b` with `V(y) ≤ a · y + C + b`
  set S : Set ℝ := {b | 0 ≤ b ∧ ∀ y, 0 ≤ y →
    M.value y ≤ ENNReal.ofReal (M.weight ⬝ᵥ y + M.premiumWorth + b)} with hS
  have hbdd : BddBelow S := ⟨0, fun b hb ↦ hb.1⟩
  have hne : S.Nonempty := by
    have h0 := M.dotProduct_weight_nonneg fun i ↦ (M.premium_pos i).le
    refine ⟨M.weight ⬝ᵥ M.premium / M.discount, div_nonneg h0 hc.le, fun y hy ↦
      iSup_le fun L' ↦ (L'.value_le_ofReal hy).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    linarith [M.premiumWorth_nonneg]
  have hclosed : IsClosed S := by
    simp only [hS, ofPred_and, ofPred_forall]
    refine (isClosed_le continuous_const continuous_id).inter (isClosed_iInter fun y ↦
      isClosed_iInter fun _ ↦ isClosed_le continuous_const ?_)
    exact ENNReal.continuous_ofReal.comp (by fun_prop)
  obtain ⟨hb0, hb⟩ := hclosed.csInf_mem hne hbdd
  set b := sInf S
  have hstep {r : ℝ} (hr : 0 ≤ r) (h : ∀ y, 0 ≤ y → ∀ L' : M.Strategy y,
      L'.value ≤ ENNReal.ofReal (M.weight ⬝ᵥ y + M.premiumWorth + r)) : b ≤ r :=
    csInf_le hbdd ⟨hr, fun y hy ↦ iSup_le (h y hy)⟩
  have hneg {y : Fin 2 → ℝ} (L' : M.Strategy y) {r u : ℝ} (hr : 0 ≤ r) (hu : 0 < u) :
      -(M.weight ⬝ᵥ L'.surplus u) ≤ r := by linarith [dot_surplus_nonneg L' hu]
  -- a first bound for `b`
  have hbγ : M.discount * b ≤ (M.discount + M.intensity) * γ := by
    have h3 : 0 ≤ γ + M.intensity / (M.discount + M.intensity) * b :=
      add_nonneg hγ.gain_nonneg (mul_nonneg (div_nonneg hl.le hβ.le) hb0)
    have h4 := hstep h3 fun y hy L' ↦ (hγ.value_le_step hb0 hb L' (integrable_const _)
      (fun u hu _ ↦ hneg L' h3 hu) fun u hu _ ↦
        add_le_add_left (hγ.levelGain_le _ (L'.surplus_nonneg hu.le 1)) _).trans_eq (by simp)
    have h5 := mul_le_mul_of_nonneg_left h4 hβ.le
    rw [mul_add, hq] at h5
    linarith
  have hlow {y : Fin 2 → ℝ} (hy : y 0 ≤ l) :
      M.value y ≤ ENNReal.ofReal (M.weight ⬝ᵥ y + M.premiumWorth) :=
    iSup_le fun L' ↦ hγ.value_le_of_le hb0 hb hbγ hlm hK2 hy L'
  -- the gain above the level `m`, with the bound `0` after a claim if company 1 is left with little
  have hgain (X : Fin 2 → ℝ) (hX : m ≤ X 0) {r : ℝ} (hr1 : M.levelGain m (X 1) ≤ r)
      (hr2 : M.discount * (M.weight 0 * l) ≥ M.intensity * b ∨
        (M.discount + M.intensity) * M.levelGain m (X 1) - M.discount * (M.weight 0 * l)
          + M.intensity * b ≤ (M.discount + M.intensity) * r) :
      ∃ b' ≥ 0, (∀ᵐ α ∂M.claimLaw, α ≤ X → M.value (X - α)
        ≤ ENNReal.ofReal (M.weight ⬝ᵥ (X - α) + M.premiumWorth + b')) ∧ M.holdGain b' X ≤ r := by
    have hr3 := mul_le_mul_of_nonneg_left hr1 hβ.le
    rcases le_or_gt (X 0 - m) l with h3 | h3
    · refine ⟨0, le_rfl, ?_, ?_⟩
      · filter_upwards [hγ.claim_eq] with α hα _
        rw [add_zero]
        exact hlow (by rwa [Pi.sub_apply, hα])
      · rw [← mul_le_mul_iff_right₀ hβ]
        have := holdGain_le hγ.claim_eq le_rfl hX
        have := mul_nonneg hc.le (mul_nonneg (M.weight_pos 0).le (sub_nonneg.2 hX))
        linarith
    · refine ⟨b, hb0, .of_forall fun α hα ↦ hb _ (sub_nonneg.2 hα), ?_⟩
      rw [← mul_le_mul_iff_right₀ hβ]
      have h4 := holdGain_le hγ.claim_eq hb0 hX
      have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3.le (M.weight_pos 0).le)
        hc.le
      rcases hr2 with hr2 | hr2 <;> linarith
  -- so `b ≤ γ`
  have hb1 : b ≤ γ := by
    by_contra! hlt
    set r := max γ (γ - M.discount * (M.weight 0 * l) / (M.discount + M.intensity)
      + M.intensity / (M.discount + M.intensity) * b) with hr
    have hr0 : 0 ≤ r := hγ.gain_nonneg.trans (le_max_left _ _)
    have h3 : b ≤ r := hstep hr0 fun y hy L' ↦ by
      refine (L'.value_le_of_holdGain (integrable_const r) fun u hu ↦ ?_).trans_eq (by simp)
      rcases lt_or_ge (L'.surplus u 0) m with h | h
      · exact ⟨b, hb0, .of_forall fun α hα ↦ hb _ (sub_nonneg.2 hα),
          (holdGain_of_lt hγ.claim_eq b h).trans_le (hneg L' hr0 hu)⟩
      · have h4 := hγ.levelGain_le _ (L'.surplus_nonneg hu.le 1)
        refine hgain _ h (h4.trans (le_max_left _ _)) (Or.inr ?_)
        have h5 := mul_le_mul_of_nonneg_left (le_max_right γ (γ - M.discount * (M.weight 0 * l) /
          (M.discount + M.intensity) + M.intensity / (M.discount + M.intensity) * b)) hβ.le
        rw [← hr, mul_add, mul_sub, hq, mul_div_cancel₀ _ hβ.ne'] at h5
        have h6 := mul_le_mul_of_nonneg_left h4 hβ.le
        linarith
    rcases le_max_iff.1 h3 with h4 | h4
    · exact absurd h4 (not_le.2 hlt)
    · have h5 := mul_le_mul_of_nonneg_left h4 hβ.le
      rw [mul_add, mul_sub, hq, mul_div_cancel₀ _ hβ.ne'] at h5
      have h6 := mul_lt_mul_of_pos_left hlt hc
      linarith
  refine L.value_le_of_holdGain hh fun u hu ↦ ?_
  rcases lt_or_ge (L.surplus u 0) m with h | h
  · exact ⟨b, hb0, .of_forall fun α hα ↦ hb _ (sub_nonneg.2 hα),
      (holdGain_of_lt hγ.claim_eq b h).trans_le (h1 u hu h)⟩
  · exact hgain _ h (h2 u hu h) (Or.inl (by linarith [mul_le_mul_of_nonneg_left hb1 hl.le]))

end IsThreshold

/-! ### Waiting for the level, and then for the best level of company 2 -/

/-- The mean of the slope `σ (T - τ)` at the time `τ ∼ Exp(c + λ)` of the next claim or the end of
the discounting. -/
noncomputable def meanSlope (M : DividendModel (Fin 2)) (σ : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ u, σ (T - u) ∂M.clock

/-- The time that company 1 waits for the level `m` on the free boundary, if company 2 then needs
the premiums of the time `T` to reach its best level. -/
noncomputable def waitTime (M : DividendModel (Fin 2)) (σ : ℝ → ℝ) (T : ℝ) : ℝ :=
  Real.log (1 + M.meanSlope σ T / M.weight 1) / (M.discount + M.intensity)

/-- The surplus from which the premiums lead to the level `m` of company 1 in the time `t`, and then
to the level `y` of company 2 in the time `T`. -/
def approach (M : DividendModel (Fin 2)) (m y t T : ℝ) : Fin 2 → ℝ :=
  ![m - M.premium 0 * t, y - M.premium 1 * (T + t)]

/-- **A piece of the free boundary at which waiting is optimal.** The gain at the level `m` of
company 1 is largest when company 2 has `y`, and `σ w` is the slope of this gain at the surplus
`y - p₂ w` of company 2, that is, `w` time units of premium below the best level. The lines with
these slopes lie above the gain (`tangent`) and above `0` (`tangent_nonneg`) for `w ≤ T₁`. The last
three fields say that `T₁` is small. -/
structure IsWaitingArc (M : DividendModel (Fin 2)) (m y T₁ : ℝ) (σ : ℝ → ℝ) : Prop where
  threshold : M.IsThreshold m (M.levelGain m y)
  end_pos : 0 < T₁
  continuous : Continuous σ
  monotone : Monotone σ
  slope_of_nonpos : ∀ w ≤ 0, σ w = 0
  slope_pos : ∀ w > 0, 0 < σ w
  tangent : ∀ w, 0 ≤ w → w ≤ T₁ → ∀ z ≥ 0,
    M.levelGain m z ≤ M.levelGain m (y - M.premium 1 * w) + σ w * (z - (y - M.premium 1 * w))
  tangent_nonneg : ∀ w, 0 ≤ w → w ≤ T₁ →
    0 ≤ M.levelGain m (y - M.premium 1 * w) - σ w * (y - M.premium 1 * w)
  gain_large : M.premium 1 * M.meanSlope σ T₁ * (M.meanSlope σ T₁ + M.weight 1)
      + (M.discount + M.intensity) * M.meanSlope σ T₁ * (M.weight 0 * m + M.weight 1 * y)
    ≤ (M.discount + M.intensity) * M.weight 1 * M.levelGain m (y - M.premium 1 * T₁)
  level_large : M.premium 0 * M.meanSlope σ T₁ < (M.discount + M.intensity) * M.weight 1 * m
  best_large : M.premium 1 * ((M.discount + M.intensity) * M.weight 1 * T₁ + M.meanSlope σ T₁)
    < (M.discount + M.intensity) * M.weight 1 * y

/-- The marginal worth of the surplus of company 2 at `approach m y t T`, less its weight. For an
`IsWaitingArc` it is `0` on the free boundary, `t = waitTime σ T`, and positive for smaller `t`. -/
noncomputable def arcSlope (M : DividendModel (Fin 2)) (σ : ℝ → ℝ) (t T : ℝ) : ℝ :=
  Real.exp (-((M.discount + M.intensity) * t)) * (M.meanSlope σ T + M.weight 1) - M.weight 1

/-- The gain at time `v` on the way from `approach m y t T`: `levelGain` from the time `t` on, when
company 1 has `m`. Before that company 1 is ruined by the next claim, and the surplus is lost. -/
noncomputable def runGain (M : DividendModel (Fin 2)) (m y t T v : ℝ) : ℝ :=
  if t ≤ v then M.levelGain m (y - M.premium 1 * max (T - (v - t)) 0)
  else -(M.weight 0 * (m - M.premium 0 * (t - v))
    + M.weight 1 * (y - M.premium 1 * T - M.premium 1 * (t - v)))

/-- The slope of the gain in the surplus of company 2 on that way. -/
private noncomputable def runSlope (M : DividendModel (Fin 2)) (σ : ℝ → ℝ) (t T v : ℝ) : ℝ :=
  if t ≤ v then σ (T - (v - t)) else -M.weight 1

/-- The mean of `runGain` at the time of the next claim or the end of the discounting: what the way
from `approach m y t T` earns more than paying the surplus at once and each premium as it comes. -/
noncomputable def arcGain (M : DividendModel (Fin 2)) (m y t T : ℝ) : ℝ :=
  ∫ v, M.runGain m y t T v ∂M.clock

/-- What is left of a gain after the delay `s`, if during the delay it grows at most at the rate of
the clock. -/
private noncomputable def delay (s : ℝ) : ℝ := (1 + s) * Real.exp (-s)

private lemma delay_zero : delay 0 = 1 := by simp [delay]

private lemma delay_antitone {r s : ℝ} (hr : 0 ≤ r) (h : r ≤ s) : delay s ≤ delay r := by
  have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (s - r)) (show 0 ≤ 1 + r by linarith)
  have h2 : (1 + s) ≤ (1 + r) * Real.exp (s - r) := by nlinarith
  calc (1 + s) * Real.exp (-s) ≤ (1 + r) * Real.exp (s - r) * Real.exp (-s) := by gcongr
    _ = delay r := by rw [delay, mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma delay_lt_one {s : ℝ} (hs : 0 < s) : delay s < 1 := by
  have h1 := mul_lt_mul_of_pos_right (Real.add_one_lt_exp hs.ne') (Real.exp_pos (-s))
  rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero, add_comm s] at h1

private lemma continuous_meanSlope_of_monotone {σ : ℝ → ℝ} (hc : Continuous σ) (hm : Monotone σ)
    (h0 : ∀ w, 0 ≤ σ w) : Continuous (M.meanSlope σ) := by
  refine continuous_iff_continuousAt.2 fun T ↦ continuousAt_of_dominated
    (bound := fun _ ↦ σ (T + 1))
    (.of_forall fun T' ↦ (by fun_prop : Continuous fun u ↦ σ (T' - u)).aestronglyMeasurable)
    ?_ (integrable_const _) (.of_forall fun u ↦ by fun_prop)
  filter_upwards [Iio_mem_nhds (lt_add_one T)] with T' hT'
  filter_upwards [ae_expMeasure_pos M.clock_rate_pos] with u hu
  rw [Real.norm_of_nonneg (h0 _)]
  exact hm (by linarith [hT'.out])

namespace IsWaitingArc

variable {y T₁ : ℝ} {σ : ℝ → ℝ}

/-! #### The mean slope -/

private lemma slope_nonneg (h : M.IsWaitingArc m y T₁ σ) (w : ℝ) : 0 ≤ σ w :=
  (le_or_gt w 0).elim (fun hw ↦ (h.slope_of_nonpos w hw).ge) fun hw ↦ (h.slope_pos w hw).le

private lemma integrable_slope (h : M.IsWaitingArc m y T₁ σ) (T : ℝ) :
    Integrable (fun u ↦ σ (T - u)) M.clock := by
  have := h.continuous
  refine Integrable.of_mem_Icc 0 (σ T) (by fun_prop : Continuous _).aemeasurable ?_
  filter_upwards [ae_expMeasure_pos M.clock_rate_pos] with u hu
  exact ⟨h.slope_nonneg _, h.monotone (by linarith)⟩

private lemma meanSlope_of_nonpos (h : M.IsWaitingArc m y T₁ σ) {T : ℝ} (hT : T ≤ 0) :
    M.meanSlope σ T = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_expMeasure_pos M.clock_rate_pos] with u hu
  exact h.slope_of_nonpos _ (by linarith)

private lemma meanSlope_mono (h : M.IsWaitingArc m y T₁ σ) : Monotone (M.meanSlope σ) :=
  fun _ _ hT ↦ integral_mono (h.integrable_slope _) (h.integrable_slope _)
    fun _ ↦ h.monotone (by linarith)

private lemma meanSlope_nonneg (h : M.IsWaitingArc m y T₁ σ) (T : ℝ) : 0 ≤ M.meanSlope σ T :=
  integral_nonneg fun _ ↦ h.slope_nonneg _

private lemma meanSlope_lt (h : M.IsWaitingArc m y T₁ σ) {T T' : ℝ} (hT : 0 ≤ T) (hT' : T < T') :
    M.meanSlope σ T < M.meanSlope σ T' := by
  rw [← sub_pos, meanSlope, meanSlope, ← integral_sub (h.integrable_slope _) (h.integrable_slope _),
    integral_pos_iff_support_of_nonneg_ae (.of_forall fun u ↦ sub_nonneg.2 (h.monotone
      (by linarith))) ((h.integrable_slope _).sub (h.integrable_slope _))]
  refine lt_of_lt_of_le ?_ (measure_mono (s := Ioc T ((T + T') / 2)) fun u hu ↦ ?_)
  · rw [expMeasure_Ioc M.clock_rate_pos hT, ENNReal.ofReal_pos, sub_pos, Real.exp_lt_exp,
      neg_lt_neg_iff]
    exact mul_lt_mul_of_pos_left (by linarith) M.clock_rate_pos
  · rw [mem_support, h.slope_of_nonpos (T - u) (by linarith [hu.1]), sub_zero]
    exact (h.slope_pos _ (by linarith [hu.2])).ne'

private lemma continuous_meanSlope (h : M.IsWaitingArc m y T₁ σ) : Continuous (M.meanSlope σ) :=
  continuous_meanSlope_of_monotone h.continuous h.monotone h.slope_nonneg

private lemma continuous_arcSlope (h : M.IsWaitingArc m y T₁ σ) :
    Continuous fun q : ℝ × ℝ ↦ M.arcSlope σ q.1 q.2 := by
  have := h.continuous_meanSlope
  unfold arcSlope
  fun_prop

private lemma arcSlope_mono (h : M.IsWaitingArc m y T₁ σ) (t : ℝ) : Monotone (M.arcSlope σ t) :=
  fun _ _ hT ↦ sub_le_sub_right (mul_le_mul_of_nonneg_left
    (add_le_add_left (h.meanSlope_mono hT) _) (Real.exp_pos _).le) _

private lemma arcSlope_lt (h : M.IsWaitingArc m y T₁ σ) (t : ℝ) {T T' : ℝ} (hT : 0 ≤ T)
    (hT' : T < T') : M.arcSlope σ t T < M.arcSlope σ t T' :=
  sub_lt_sub_right (mul_lt_mul_of_pos_left (add_lt_add_left (h.meanSlope_lt hT hT') _)
    (Real.exp_pos _)) _

/-! #### The mean gain -/

private lemma measurable_levelGain (M : DividendModel (Fin 2)) (m : ℝ) :
    Measurable (M.levelGain m) := by
  have h1 : Monotone fun z ↦ M.levelGain m z + M.weight ⬝ᵥ ![m, z] := fun z z' hz ↦
    M.monotone_holdGain_add le_rfl (by simpa [Pi.le_def, Fin.forall_fin_two] using hz)
  have h2 : Measurable fun z ↦ M.weight ⬝ᵥ ![m, z] := by
    simp only [dot_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
    fun_prop
  convert h1.measurable.sub h2 using 1
  ext z
  simp

/-- What `T₁` small means for the levels. -/
private lemma end_lt (h : M.IsWaitingArc m y T₁ σ) : M.premium 1 * T₁ < y := by
  have h1 := h.best_large
  have h2 := mul_nonneg (M.premium_pos 1).le (h.meanSlope_nonneg T₁)
  have h3 := mul_pos M.clock_rate_pos (M.weight_pos 1)
  refine lt_of_mul_lt_mul_left (a := (M.discount + M.intensity) * M.weight 1) ?_ h3.le
  linarith

private lemma levelGain_mem (h : M.IsWaitingArc m y T₁ σ) {w : ℝ} (hw : 0 ≤ w) (hw1 : w ≤ T₁) :
    M.levelGain m (y - M.premium 1 * T₁) ≤ M.levelGain m (y - M.premium 1 * w) ∧
      M.levelGain m (y - M.premium 1 * w) ≤ M.levelGain m y := by
  have h1 := h.end_lt
  have h2 := mul_le_mul_of_nonneg_left hw1 (M.premium_pos 1).le
  refine ⟨?_, h.threshold.levelGain_le _ (by linarith)⟩
  have h3 := h.tangent w hw hw1 (y - M.premium 1 * T₁) (by linarith)
  have h4 := mul_nonneg (h.slope_nonneg w)
    (show 0 ≤ M.premium 1 * T₁ - M.premium 1 * w by linarith)
  linarith

private lemma integrable_runGain (h : M.IsWaitingArc m y T₁ σ) {t T : ℝ} (ht : 0 ≤ t)
    (hT1 : T ≤ T₁) : Integrable (M.runGain m y t T) M.clock := by
  have i1 := (integral_affine_expMeasure M.clock_rate_pos
    (-(M.weight 0 * (m - M.premium 0 * t) + M.weight 1 * (y - M.premium 1 * (T + t))))
    (-(M.weight 0 * M.premium 0 + M.weight 1 * M.premium 1))).1
  have i2 := (integral_affine_expMeasure M.clock_rate_pos
    (-(M.weight 0 * m + M.weight 1 * (y - M.premium 1 * T)))
    (-(M.weight 0 * M.premium 0 + M.weight 1 * M.premium 1))).1
  have i3 : Integrable (fun r ↦ M.levelGain m (y - M.premium 1 * max (T - r) 0)) M.clock := by
    refine Integrable.of_mem_Icc (M.levelGain m (y - M.premium 1 * T₁)) (M.levelGain m y)
      ((measurable_levelGain M m).comp (by fun_prop)).aemeasurable ?_
    filter_upwards [ae_expMeasure_pos M.clock_rate_pos] with r hr
    exact h.levelGain_mem (le_max_right _ _) (max_le (by linarith) h.end_pos.le)
  refine (i1.add (integral_expMeasure_delay M.clock_rate_pos ht (i3.sub i2)).1).congr
    (.of_forall fun v ↦ ?_)
  simp only [Pi.add_apply, Pi.sub_apply, runGain]
  split_ifs <;> ring

private lemma integral_runSlope (h : M.IsWaitingArc m y T₁ σ) {t : ℝ} (ht : 0 ≤ t) (T : ℝ) :
    Integrable (runSlope M σ t T) M.clock ∧
      ∫ v, runSlope M σ t T v ∂M.clock = M.arcSlope σ t T := by
  have i0 : Integrable (fun u ↦ σ (T - u) + M.weight 1) M.clock :=
    (h.integrable_slope T).add (integrable_const _)
  obtain ⟨i1, e1⟩ := integral_expMeasure_delay M.clock_rate_pos ht i0
  have h1 : runSlope M σ t T
      = fun v ↦ (if t ≤ v then σ (T - (v - t)) + M.weight 1 else 0) + -M.weight 1 := by
    ext v
    simp only [runSlope]
    split_ifs <;> ring
  rw [h1]
  refine ⟨i1.add (integrable_const _), ?_⟩
  rw [integral_add i1 (integrable_const _), e1, integral_add (h.integrable_slope T)
    (integrable_const _), arcSlope, meanSlope]
  simp
  ring

/-- **What the way is worth.** If the marginal worth is not negative on the way, then the mean gain
is positive, and large against the marginal worth of the premiums of company 2. Also the way starts
at positive surpluses. -/
private lemma arcGain_large (h : M.IsWaitingArc m y T₁ σ) {t T : ℝ} (ht : 0 ≤ t) (hT : 0 ≤ T)
    (hT1 : T ≤ T₁) (hS : 0 ≤ M.arcSlope σ t T) :
    0 < M.arcGain m y t T ∧
      M.premium 1 * M.arcSlope σ t T ≤ (M.discount + M.intensity) * M.arcGain m y t T ∧
      0 < m - M.premium 0 * t ∧ 0 < y - M.premium 1 * (T + t) := by
  have hβ := M.clock_rate_pos
  have ha0 := M.weight_pos 0
  have ha := M.weight_pos 1
  have hp0 := M.premium_pos 0
  have hp := M.premium_pos 1
  have hy := h.end_lt
  have hμ := h.meanSlope_mono hT1
  have hμ0 : 0 < M.meanSlope σ T₁ :=
    (h.meanSlope_of_nonpos le_rfl).symm.trans_lt (h.meanSlope_lt le_rfl h.end_pos)
  have hμT := h.meanSlope_nonneg T
  set β := M.discount + M.intensity
  set μ := M.meanSlope σ T₁
  set E := Real.exp (-(β * t)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.2 (by linarith [mul_nonneg hβ.le ht])
  rw [arcSlope, ← hE] at hS
  have hEμ : M.weight 1 ≤ E * (μ + M.weight 1) := by
    have := mul_le_mul_of_nonneg_left (add_le_add_left hμ (M.weight 1)) hE0.le
    linarith
  -- the time `t` is small
  have ht1 : β * M.weight 1 * t ≤ μ := by
    have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (β * t))
      (show 0 ≤ E * (μ + M.weight 1) by positivity)
    have h2 : E * Real.exp (β * t) = 1 := by rw [hE, ← Real.exp_add]; simp
    have h3 : E * (μ + M.weight 1) * Real.exp (β * t) = μ + M.weight 1 := by
      linear_combination (μ + M.weight 1) * h2
    have h4 := mul_le_mul_of_nonneg_right hEμ (show 0 ≤ β * t + 1 by positivity)
    linarith
  -- a lower bound for the gain at each time
  set P := M.levelGain m (y - M.premium 1 * T₁) with hP
  set K := M.weight 0 * m + M.weight 1 * y with hK
  have hP0 : 0 ≤ P := by
    have h1 := h.tangent_nonneg T₁ h.end_pos.le le_rfl
    linarith [mul_nonneg (h.slope_nonneg T₁) (show 0 ≤ y - M.premium 1 * T₁ by linarith)]
  have hK0 : 0 < K := by
    have := h.threshold.pos
    have : 0 < y := (mul_pos hp h.end_pos).trans hy
    positivity
  obtain ⟨i1, e1⟩ := integral_expMeasure_delay hβ ht (integrable_const (P + K))
  have h1 : E * (P + K) - K ≤ M.arcGain m y t T := by
    have h2 : ∫ v, ((if t ≤ v then P + K else 0) + -K) ∂M.clock = E * (P + K) - K := by
      rw [integral_add i1 (integrable_const _), e1]
      simp
      ring
    rw [← h2]
    refine integral_mono_ae (i1.add (integrable_const _)) (h.integrable_runGain ht hT1) ?_
    filter_upwards [ae_expMeasure_pos hβ] with v hv
    rw [runGain]
    split_ifs with h3
    · linarith [(h.levelGain_mem (le_max_right (T - (v - t)) 0)
        (max_le (by linarith) h.end_pos.le)).1]
    · have h4 := mul_nonneg ha0.le (mul_nonneg hp0.le (sub_nonneg.2 (not_le.1 h3).le))
      have h5 := mul_nonneg ha.le (mul_nonneg hp.le (sub_nonneg.2 (not_le.1 h3).le))
      have h6 := mul_nonneg ha.le (mul_nonneg hp.le hT)
      linarith
  have h2 : M.premium 1 * μ ≤ β * M.arcGain m y t T := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 hβ.le)
    refine le_of_mul_le_mul_right ?_ (show 0 < μ + M.weight 1 by positivity)
    have h3 := mul_le_mul_of_nonneg_left hEμ (show 0 ≤ β * (P + K) by positivity)
    have h4 := h.gain_large
    linarith
  have h3 : 0 < M.premium 1 * μ := mul_pos hp hμ0
  refine ⟨pos_of_mul_pos_right (h3.trans_le h2) hβ.le, le_trans ?_ h2, ?_, ?_⟩
  · refine mul_le_mul_of_nonneg_left ?_ hp.le
    have := mul_le_mul_of_nonneg_right hE1 (show 0 ≤ M.meanSlope σ T + M.weight 1 by positivity)
    rw [arcSlope, ← hE]
    linarith
  · have h4 := h.level_large
    have h5 := mul_le_mul_of_nonneg_left ht1 hp0.le
    refine pos_of_mul_pos_right (a := β * M.weight 1) ?_ (by positivity)
    linarith
  · have h4 := h.best_large
    have h5 := mul_le_mul_of_nonneg_left ht1 hp.le
    have h6 := mul_le_mul_of_nonneg_left hT1 (show 0 ≤ β * M.weight 1 * M.premium 1 by positivity)
    refine pos_of_mul_pos_right (a := β * M.weight 1) ?_ (by positivity)
    linarith

/-- A way that ends lower gains less, by the line with the marginal worth. -/
private lemma arcGain_le (h : M.IsWaitingArc m y T₁ σ) {t T T' : ℝ} (ht : 0 ≤ t) (hT1 : T ≤ T₁)
    (hT1' : T' ≤ T₁) :
    M.arcGain m y t T' ≤ M.arcGain m y t T + M.premium 1 * (T - T') * M.arcSlope σ t T := by
  obtain ⟨i2, e2⟩ := h.integral_runSlope ht T
  have i1 := h.integrable_runGain ht hT1
  rw [← e2, arcGain, arcGain, ← integral_const_mul, ← integral_add i1 (i2.const_mul _)]
  refine integral_mono_ae (h.integrable_runGain ht hT1') (i1.add (i2.const_mul _)) ?_
  filter_upwards [ae_expMeasure_pos M.clock_rate_pos] with v hv
  simp only [runGain, runSlope]
  split_ifs with h1
  · have h2 := mul_le_mul_of_nonneg_left
      (show max (T' - (v - t)) 0 ≤ T₁ from max_le (by linarith) h.end_pos.le) (M.premium_pos 1).le
    refine (h.tangent (max (T - (v - t)) 0) (le_max_right _ _) (max_le (by linarith) h.end_pos.le)
      _ (by linarith [h.end_lt])).trans ?_
    rcases le_total (T - (v - t)) 0 with h3 | h3
    · rw [max_eq_right h3, h.slope_of_nonpos _ h3, h.slope_of_nonpos _ le_rfl]
      linarith
    · rw [max_eq_left h3]
      have h4 := mul_le_mul_of_nonneg_left (le_max_left (T' - (v - t)) 0) (M.premium_pos 1).le
      have h5 := mul_le_mul_of_nonneg_left (show M.premium 1 * (T - (v - t))
        - M.premium 1 * max (T' - (v - t)) 0 ≤ M.premium 1 * (T - T') by linarith)
        (h.slope_nonneg (T - (v - t)))
      linarith
  · linarith

private lemma arcGain_lt (h : M.IsWaitingArc m y T₁ σ) {t T T' : ℝ} (ht : 0 ≤ t) (hT : 0 ≤ T)
    (hTT : T < T') (hT1' : T' ≤ T₁) (hS : 0 ≤ M.arcSlope σ t T) :
    M.arcGain m y t T' < M.arcGain m y t T := by
  obtain ⟨R, h1, h2⟩ := exists_between hTT
  have h3 := h.arcGain_le ht (h2.le.trans hT1') hT1'
  have h4 := h.arcGain_le ht (hTT.le.trans hT1') (h2.le.trans hT1')
  have h5 := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (M.premium_pos 1) (sub_neg.2 h2))
    (hS.trans_lt (h.arcSlope_lt t hT h1))
  have h6 := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (M.premium_pos 1).le (sub_neg.2 h1).le) hS
  linarith

/-! #### Every strategy against the waiting path -/

/-- If company 1 never reaches the level `m`, nothing is better than to pay out everything. -/
private lemma value_le_of_not_hit (h : M.IsWaitingArc m y T₁ σ) (L : M.Strategy x)
    (hit : ∀ u, 0 ≤ u → L.surplus u 0 < m) :
    L.value ≤ ENNReal.ofReal (M.weight ⬝ᵥ x + M.premiumWorth) :=
  (h.threshold.value_le L (integrable_const 0)
    (fun _ hu _ ↦ neg_nonpos.2 (dot_surplus_nonneg L hu))
    fun u hu h ↦ absurd (hit u hu.le) (not_lt.2 h)).trans_eq (by simp)

/-- Let company 1 reach the level `m` first at time `θ`. The value is at most that of paying out
everything, waiting from time `θ - t` on, and arriving with the surplus of company 2 at time `θ`
instead of `y - p₂ T`. -/
private lemma value_le_of_hit (h : M.IsWaitingArc m y T₁ σ) (L : M.Strategy x) {t T θ : ℝ}
    (ht : 0 ≤ t) (hT1 : T ≤ T₁) (hθ : t ≤ θ)
    (hlt : ∀ u, 0 ≤ u → u < θ → L.surplus u 0 < m ∧ m - M.premium 0 * (θ - u) ≤ L.surplus u 0) :
    L.value ≤ ENNReal.ofReal (M.weight ⬝ᵥ x + M.premiumWorth
      + Real.exp (-((M.discount + M.intensity) * (θ - t))) * (M.arcGain m y t T
        + (L.surplus θ 1 - (y - M.premium 1 * T)) * M.arcSlope σ t T)) := by
  have ha0 := M.weight_pos 0
  have ha := M.weight_pos 1
  have hp := M.premium_pos 1
  set y' := L.surplus θ 1
  have i1 := h.integrable_runGain ht hT1
  obtain ⟨i2, e2⟩ := h.integral_runSlope ht T
  have i3 : Integrable (fun v ↦ M.runGain m y t T v
      + (y' - (y - M.premium 1 * T)) * runSlope M σ t T v) M.clock := i1.add (i2.const_mul _)
  obtain ⟨i4, e4⟩ := integral_expMeasure_delay M.clock_rate_pos (sub_nonneg.2 hθ) i3
  refine (h.threshold.value_le L i4 (fun u hu h1 ↦ ?_) fun u hu h1 ↦ ?_).trans_eq ?_
  · -- before company 1 has `m`
    have h0 : 0 ≤ M.weight ⬝ᵥ L.surplus u := dot_surplus_nonneg L hu
    split_ifs with h2
    · rcases lt_or_ge u θ with h3 | h3
      · have h4 : ¬ t ≤ u - (θ - t) := by linarith
        rw [runGain, runSlope, ite_eq_right h4, ite_eq_right h4, dot_eq]
        have h5 := mul_le_mul_of_nonneg_left (hlt u hu.le h3).2 ha0.le
        have h6 := mul_le_mul_of_nonneg_left (L.le_surplus 1 h3.le) ha.le
        rw [show t - (u - (θ - t)) = θ - u by ring]
        linarith
      · -- company 1 has paid again
        have h4 : t ≤ u - (θ - t) := by linarith
        rw [runGain, runSlope, ite_eq_left h4, ite_eq_left h4,
          show u - (θ - t) - t = u - θ by ring]
        have h5 := L.le_surplus 1 h3
        have h6 := L.surplus_nonneg hu.le 1
        simp only [Pi.zero_apply] at h6
        refine (neg_nonpos.2 h0).trans ?_
        rcases le_total (T - (u - θ)) 0 with h7 | h7
        · have h8 := h.tangent_nonneg 0 le_rfl h.end_pos.le
          rw [h.slope_of_nonpos _ le_rfl] at h8
          rw [max_eq_right h7, h.slope_of_nonpos _ h7]
          linarith
        · rw [max_eq_left h7]
          have h8 := h.tangent_nonneg _ h7 (by linarith)
          have h9 := mul_le_mul_of_nonneg_left (show -(y - M.premium 1 * (T - (u - θ)))
            ≤ y' - (y - M.premium 1 * T) by linarith) (h.slope_nonneg (T - (u - θ)))
          linarith
    · linarith
  · -- while company 1 has `m`
    have h3 : θ ≤ u := not_lt.1 fun h ↦ absurd (hlt u hu.le h).1 (not_lt.2 h1)
    have h4 : t ≤ u - (θ - t) := by linarith
    rw [ite_eq_left (by linarith), runGain, runSlope, ite_eq_left h4, ite_eq_left h4,
      show u - (θ - t) - t = u - θ by ring]
    have h5 := L.le_surplus 1 h3
    have h6 := h.tangent (max (T - (u - θ)) 0) (le_max_right _ _)
      (max_le (by linarith) h.end_pos.le) _ (L.surplus_nonneg hu.le 1)
    refine h6.trans ?_
    rcases le_total (T - (u - θ)) 0 with h7 | h7
    · rw [max_eq_right h7, h.slope_of_nonpos _ h7, h.slope_of_nonpos _ le_rfl]
      linarith
    · rw [max_eq_left h7]
      have h9 := mul_le_mul_of_nonneg_left (show L.surplus u 1 - (y - M.premium 1 * (T - (u - θ)))
        ≤ y' - (y - M.premium 1 * T) by linarith) (h.slope_nonneg (T - (u - θ)))
      linarith
  · rw [e4, integral_add i1 (i2.const_mul _), integral_const_mul, e2, arcGain]

/-- A delay of the waiting path by `d` costs more than the additional premiums of company 2 are
worth. -/
private lemma delay_mul_le (h : M.IsWaitingArc m y T₁ σ) {t T d r : ℝ} (ht : 0 ≤ t) (hT : 0 ≤ T)
    (hT1 : T ≤ T₁) (hS : 0 ≤ M.arcSlope σ t T) (hd : 0 ≤ d)
    (hr : r * M.arcSlope σ t T ≤ M.premium 1 * d * M.arcSlope σ t T) :
    Real.exp (-((M.discount + M.intensity) * d)) * (M.arcGain m y t T + r * M.arcSlope σ t T)
      ≤ M.arcGain m y t T * delay ((M.discount + M.intensity) * d) := by
  have h2 := mul_le_mul_of_nonneg_right (h.arcGain_large ht hT hT1 hS).2.1 hd
  calc _ ≤ Real.exp (-((M.discount + M.intensity) * d)) * (M.arcGain m y t T
        + (M.discount + M.intensity) * M.arcGain m y t T * d) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    _ = _ := by rw [delay]; ring

/-- **The bound for all strategies.** If company 1 needs at least the time `t + d` to reach the
level `m`, then the value is at most that of the waiting path, with the gain reduced by a factor
that is below `1` for `d > 0`. -/
private lemma value_le (h : M.IsWaitingArc m y T₁ σ) (L : M.Strategy x) {t T d : ℝ} (ht : 0 ≤ t)
    (hT : 0 ≤ T) (hT1 : T ≤ T₁) (hd : 0 ≤ d) (hx0 : x 0 ≤ m - M.premium 0 * (t + d))
    (hS : M.arcSlope σ t T = 0 ∨
      0 ≤ M.arcSlope σ t T ∧ x 1 ≤ y - M.premium 1 * (T + t)) :
    L.value ≤ ENNReal.ofReal (M.weight ⬝ᵥ x + M.premiumWorth
      + M.arcGain m y t T * delay ((M.discount + M.intensity) * d)) := by
  have hβ := M.clock_rate_pos
  have hS0 : 0 ≤ M.arcSlope σ t T := hS.elim (fun h ↦ h.ge) fun h ↦ h.1
  have hA := (h.arcGain_large ht hT hT1 hS0).1
  rcases L.exists_hit 0 m with hit | ⟨θ, hθ, -, hlt⟩
  · refine (h.value_le_of_not_hit L hit).trans (ENNReal.ofReal_le_ofReal ?_)
    have : 0 ≤ delay ((M.discount + M.intensity) * d) := by unfold delay; positivity
    linarith [mul_nonneg hA.le this]
  · have hθd : t + d ≤ θ := le_of_mul_le_mul_left (by linarith) (M.premium_pos 0)
    refine (h.value_le_of_hit L ht hT1 (by linarith) hlt).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 := h.delay_mul_le (d := θ - t) (r := L.surplus θ 1 - (y - M.premium 1 * T)) ht hT hT1
      hS0 (by linarith) (by
        rcases hS with hS | ⟨-, hx1⟩
        · simp [hS]
        · refine mul_le_mul_of_nonneg_right ?_ hS0
          linarith [L.surplus_le 1 θ])
    have h2 := mul_le_mul_of_nonneg_left (delay_antitone (mul_nonneg hβ.le hd)
      (mul_le_mul_of_nonneg_left (show d ≤ θ - t by linarith) hβ.le)) hA.le
    linarith

/-! #### The waiting path is optimal -/

/-- The waiting path: company 1 grows to `m`, and company 2 to `y`. -/
private lemma isTarget (h : M.IsWaitingArc m y T₁ σ) {t T : ℝ} (ht : 0 ≤ t) (hT : 0 ≤ T)
    (hT1 : T ≤ T₁) (hS : 0 ≤ M.arcSlope σ t T) (hx0 : x 0 = m - M.premium 0 * t)
    (hx1 : y - M.premium 1 * (T + t) ≤ x 1) :
    M.IsTarget x fun u ↦ ![min (m - M.premium 0 * t + M.premium 0 * u) m,
      min (y - M.premium 1 * (T + t) + M.premium 1 * u) y] := by
  have hp0 := M.premium_pos 0
  have hp := M.premium_pos 1
  obtain ⟨-, -, h1, h2⟩ := h.arcGain_large ht hT hT1 hS
  have hm := h.threshold.pos
  have hy : 0 < y := (mul_pos hp h.end_pos).trans h.end_lt
  have hmin {r s c : ℝ} (hrs : r ≤ s) : min s c ≤ min r c + (s - r) := by
    rw [← min_add_add_right]
    exact le_min (by linarith [min_le_left s c]) (by linarith [min_le_right s c])
  constructor
  · refine continuous_pi (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop
  · intro u v huv
    have h3 := hmin (c := m)
      (add_le_add_right (mul_le_mul_of_nonneg_left huv hp0.le) (m - M.premium 0 * t))
    have h4 := hmin (c := y)
      (add_le_add_right (mul_le_mul_of_nonneg_left huv hp.le) (y - M.premium 1 * (T + t)))
    refine Pi.le_def.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;> linarith
  · refine Pi.le_def.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · simp [hx0]
    · simp [hx1]
  · intro u hu
    have h3 := mul_nonneg hp0.le hu
    have h4 := mul_nonneg hp.le hu
    exact Pi.le_def.2 (Fin.forall_fin_two.2
      ⟨le_min (add_nonneg h1.le h3) hm.le, le_min (add_nonneg h2.le h4) hy.le⟩)

/-- What the waiting path is worth. -/
private lemma follow_value_eq (h : M.IsWaitingArc m y T₁ σ) {t T : ℝ} (ht : 0 ≤ t) (hT : 0 ≤ T)
    (hT1 : T ≤ T₁) (hS : 0 ≤ M.arcSlope σ t T) (hx0 : x 0 = m - M.premium 0 * t)
    (hx1 : y - M.premium 1 * (T + t) ≤ x 1) :
    (follow (h.isTarget ht hT hT1 hS hx0 hx1)).value
      = ENNReal.ofReal (M.weight ⬝ᵥ x + M.premiumWorth + M.arcGain m y t T) := by
  refine follow_value _ (h.integrable_runGain ht hT1) fun u hu ↦ ?_
  have hp0 := M.premium_pos 0
  rw [runGain]
  split_ifs with h2
  · have h3 := mul_le_mul_of_nonneg_left h2 hp0.le
    have e : min (y - M.premium 1 * (T + t) + M.premium 1 * u) y
        = y - M.premium 1 * max (T - (u - t)) 0 := by
      rcases le_total (T - (u - t)) 0 with h4 | h4
      · rw [max_eq_right h4, mul_zero, sub_zero]
        exact min_eq_right (by linarith [mul_nonpos_of_nonneg_of_nonpos (M.premium_pos 1).le h4])
      · rw [max_eq_left h4,
          min_eq_left (by linarith [mul_nonneg (M.premium_pos 1).le h4])]
        ring
    rw [min_eq_right (by linarith), e, levelGain]
  · have h3 := mul_lt_mul_of_pos_left (not_le.1 h2) hp0
    have h4 := mul_nonneg (M.premium_pos 1).le (show 0 ≤ T + t - u by linarith)
    rw [min_eq_left (by linarith), min_eq_left (by linarith),
      holdGain_of_lt h.threshold.claim_eq _ (by simpa using by linarith), dot_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

/-- **The optimal value near the boundary points.** Let company 1 be the time `t` below the level
`m`, and let the marginal worth `arcSlope σ t T` be nonnegative, with `T ≤ T₁`. From
`approach m y t T` the optimal value is the sum of `a · x`, the worth `premiumWorth` of all premiums
until the next claim, and the mean gain `arcGain m y t T`. If the marginal worth is `0`, that is on
the free boundary, this holds also for every larger surplus of company 2, which then pays the rest
at once. -/
theorem value_eq_arcGain (h : M.IsWaitingArc m y T₁ σ) {t T : ℝ} (ht : 0 ≤ t) (hT : 0 ≤ T)
    (hT1 : T ≤ T₁) (hx0 : x 0 = m - M.premium 0 * t) (hx1 : y - M.premium 1 * (T + t) ≤ x 1)
    (hS : M.arcSlope σ t T = 0 ∨ 0 ≤ M.arcSlope σ t T ∧ x 1 = y - M.premium 1 * (T + t)) :
    M.value x = ENNReal.ofReal (M.weight ⬝ᵥ x + M.premiumWorth + M.arcGain m y t T) := by
  have hS0 : 0 ≤ M.arcSlope σ t T := hS.elim (fun h ↦ h.ge) fun h ↦ h.1
  refine le_antisymm (iSup_le fun L ↦ ?_)
    ((h.follow_value_eq ht hT hT1 hS0 hx0 hx1).symm.trans_le (Strategy.value_le_value _))
  refine (h.value_le L (d := 0) ht hT hT1 le_rfl (by rw [add_zero, hx0])
    (hS.imp_right fun hS ↦ ⟨hS.1, hS.2.le⟩)).trans_eq ?_
  rw [mul_zero, delay_zero, mul_one]

/-- From these surpluses the waiting path is optimal. -/
private lemma exists_isOptimal (h : M.IsWaitingArc m y T₁ σ) {t T : ℝ} (ht : 0 ≤ t) (hT : 0 ≤ T)
    (hT1 : T ≤ T₁) (hS : 0 ≤ M.arcSlope σ t T) :
    ∃ L : M.Strategy (M.approach m y t T), L.IsOptimal :=
  ⟨follow (h.isTarget ht hT hT1 hS rfl le_rfl), (h.follow_value_eq ht hT hT1 hS rfl le_rfl).trans
    (h.value_eq_arcGain ht hT hT1 rfl le_rfl (.inr ⟨hS, rfl⟩)).symm⟩

private lemma approach_pos (h : M.IsWaitingArc m y T₁ σ) {t T : ℝ} (ht : 0 ≤ t) (hT : 0 ≤ T)
    (hT1 : T ≤ T₁) (hS : 0 ≤ M.arcSlope σ t T) (i : Fin 2) : 0 < M.approach m y t T i := by
  obtain ⟨-, -, h0, h1⟩ := h.arcGain_large ht hT hT1 hS
  exact (Fin.forall_fin_two (p := fun i ↦ 0 < M.approach m y t T i)).2 ⟨h0, h1⟩ i

/-- **Waiting is the only optimal control.** On the waiting path every optimal strategy pays nothing
before company 1 has `m` and before the first claim. -/
private lemma paysNothingBefore (h : M.IsWaitingArc m y T₁ σ) {t T : ℝ} (ht : 0 ≤ t) (hT : 0 ≤ T)
    (hT1 : T < T₁) (hS : 0 ≤ M.arcSlope σ t T) (L : M.Strategy (M.approach m y t T))
    (hL : L.IsOptimal) : L.PaysNothingBefore t := by
  have hp0 := M.premium_pos 0
  have hp := M.premium_pos 1
  have hA := (h.arcGain_large ht hT hT1.le hS).1
  have hx := M.dotProduct_weight_nonneg fun i ↦ (h.approach_pos ht hT hT1.le hS i).le
  have hC := M.premiumWorth_nonneg
  have hmain (r : ℝ) (hr : L.value ≤ ENNReal.ofReal
      (M.weight ⬝ᵥ M.approach m y t T + M.premiumWorth + r)) : M.arcGain m y t T ≤ r := by
    rw [hL, h.value_eq_arcGain ht hT hT1.le rfl le_rfl (Or.inr ⟨hS, rfl⟩)] at hr
    have := (ENNReal.ofReal_le_ofReal_iff'.1 hr).resolve_right (by linarith)
    linarith
  rw [L.paysNothingBefore_iff]
  rcases L.exists_hit 0 m with hit | ⟨θ, hθ, -, hlt⟩
  · exact absurd (hmain 0 (by rw [add_zero]; exact h.value_le_of_not_hit L hit)) (not_le.2 hA)
  have hθt : t ≤ θ := le_of_mul_le_mul_left (by
    linarith [show M.approach m y t T 0 = m - M.premium 0 * t from rfl]) hp0
  have hy := L.surplus_le 1 θ
  rw [show M.approach m y t T 1 = y - M.premium 1 * (T + t) from rfl] at hy
  have key {T' : ℝ} (hT1' : T' ≤ T₁) := hmain _ (h.value_le_of_hit L ht hT1' hθt hlt)
  -- company 1 reaches the level `m` as early as it can
  obtain rfl : θ = t := by
    by_contra hne
    have hδ : 0 < θ - t := sub_pos.2 (lt_of_le_of_ne hθt (Ne.symm hne))
    have h1 := h.delay_mul_le (d := θ - t) (r := L.surplus θ 1 - (y - M.premium 1 * T)) ht hT hT1.le
      hS hδ.le (mul_le_mul_of_nonneg_right (by linarith) hS)
    have h2 := mul_lt_mul_of_pos_left (delay_lt_one (mul_pos M.clock_rate_pos hδ)) hA
    linarith [key hT1.le]
  -- and company 2 has then the most that it can have
  have hy' : L.surplus θ 1 = y - M.premium 1 * T := by
    refine le_antisymm (by linarith) (not_lt.1 fun hlow ↦ ?_)
    obtain ⟨T', h1, h2⟩ := exists_between (lt_min hT1 (show T < (y - L.surplus θ 1) / M.premium 1 by
      rw [lt_div_iff₀ hp]; linarith))
    obtain ⟨h2, h3⟩ := lt_min_iff.1 h2
    rw [lt_div_iff₀ hp] at h3
    have h4 := key h2.le
    simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, one_mul] at h4
    have h5 := h.arcGain_lt ht hT h1 h2.le hS
    have h6 := mul_neg_of_neg_of_pos (show L.surplus θ 1 - (y - M.premium 1 * T') < 0 by linarith)
      (hS.trans_lt (h.arcSlope_lt θ hT h1))
    linarith
  intro s hs i
  rcases lt_or_ge s 0 with hs0 | hs0
  · exact L.pre_of_neg i hs0
  refine le_antisymm ?_ (L.pre_nonneg i s)
  have h1 := (hlt s hs0 hs).2
  have h2 := L.le_surplus 1 hs.le
  rw [hy'] at h2
  simp only [Strategy.surplus] at h1 h2
  rw [show M.approach m y θ T 0 = m - M.premium 0 * θ from rfl] at h1
  rw [show M.approach m y θ T 1 = y - M.premium 1 * (T + θ) from rfl] at h2
  exact (Fin.forall_fin_two (p := fun i ↦ L.pre i s ≤ 0)).2 ⟨by linarith, by linarith⟩ i

/-! #### The regions near the boundary -/

private lemma approach_mem_waitRegion (h : M.IsWaitingArc m y T₁ σ) {t T : ℝ} (ht : 0 < t)
    (hT : 0 ≤ T) (hT1 : T < T₁) (hS : 0 ≤ M.arcSlope σ t T) :
    M.approach m y t T ∈ M.waitRegion :=
  ⟨h.exists_isOptimal ht.le hT hT1.le hS, t, ht,
    h.paysNothingBefore ht.le hT hT1 hS⟩

/-- On the waiting path no lump is free of loss, for either company. -/
private lemma approach_notMem_payRegion (h : M.IsWaitingArc m y T₁ σ) {t T : ℝ} (ht : 0 ≤ t)
    (hT : 0 ≤ T) (hT1 : T < T₁) (hS : 0 ≤ M.arcSlope σ t T) (i : Fin 2) :
    M.approach m y t T ∉ M.payRegion i := by
  have hA := (h.arcGain_large ht hT hT1.le hS).1
  have hC := M.premiumWorth_nonneg
  set P := M.approach m y t T with hP
  rintro ⟨hP0, l, hl, hli, heq⟩
  have hx := M.dotProduct_weight_nonneg hP0
  have hl0 : 0 ≤ P - Pi.single i l := by
    refine sub_nonneg.2 fun j ↦ ?_
    rcases eq_or_ne j i with rfl | hj
    · simpa using hli
    · simpa [Pi.single_eq_of_ne hj] using hP0 j
  suffices hr : ∃ r < M.arcGain m y t T, 0 ≤ r ∧ M.value (P - Pi.single i l)
      ≤ ENNReal.ofReal (M.weight ⬝ᵥ (P - Pi.single i l) + M.premiumWorth + r) by
    obtain ⟨r, hr, hr0, hle⟩ := hr
    have h1 := M.dotProduct_weight_nonneg hl0
    have h2 : M.value P ≤ ENNReal.ofReal (M.weight ⬝ᵥ P + M.premiumWorth + r) := by
      rw [heq]
      refine (add_le_add_left hle _).trans_eq ?_
      rw [← ENNReal.ofReal_add (by linarith) (mul_nonneg (M.weight_pos i).le hl.le), dotProduct_sub,
        dotProduct_single]
      congr 1
      ring
    rw [h.value_eq_arcGain ht hT hT1.le rfl le_rfl (Or.inr ⟨hS, rfl⟩)] at h2
    have := (ENNReal.ofReal_le_ofReal_iff'.1 h2).resolve_right (by linarith)
    linarith
  have hP00 : P 0 = m - M.premium 0 * t := rfl
  have hP01 : P 1 = y - M.premium 1 * (T + t) := rfl
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · -- a lump of company 1 delays the level `m`
    have hd : 0 < l / M.premium 0 := div_pos hl (M.premium_pos 0)
    refine ⟨M.arcGain m y t T * delay ((M.discount + M.intensity) * (l / M.premium 0)),
      mul_lt_of_lt_one_right hA (delay_lt_one (mul_pos M.clock_rate_pos hd)), ?_,
      iSup_le fun L ↦ h.value_le L ht hT hT1.le hd.le ?_ (Or.inr ⟨hS, ?_⟩)⟩
    · have := mul_pos M.clock_rate_pos hd
      unfold delay
      positivity
    · rw [mul_add, mul_div_cancel₀ _ (M.premium_pos 0).ne']
      simp only [Pi.sub_apply, Pi.single_eq_same, hP00]
      linarith
    · simp [hP01]
  · -- a lump of company 2 leads to a lower waiting path
    have hd : 0 < l / M.premium 1 := div_pos hl (M.premium_pos 1)
    obtain ⟨T', h1, h2⟩ := exists_between (lt_min hT1 (lt_add_of_pos_right T hd))
    obtain ⟨h2, h3⟩ := lt_min_iff.1 h2
    have hS' := hS.trans (h.arcSlope_lt t hT h1).le
    refine ⟨M.arcGain m y t T', h.arcGain_lt ht hT h1 h2.le hS,
      (h.arcGain_large ht (hT.trans h1.le) h2.le hS').1.le, iSup_le fun L ↦ ?_⟩
    refine (h.value_le L (d := 0) ht (hT.trans h1.le) h2.le le_rfl (by simp [hP00])
      (Or.inr ⟨hS', ?_⟩)).trans_eq (by rw [mul_zero, delay_zero, mul_one])
    have h4 := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 h3.le) (M.premium_pos 1).le
    rw [mul_div_cancel₀ _ (M.premium_pos 1).ne'] at h4
    simp only [Pi.sub_apply, Pi.single_eq_same, hP01]
    linarith

/-- Where the marginal worth of the surplus of company 2 is negative, a lump of company 2 loses
nothing: it leads to the point where the marginal worth is `0`. -/
private lemma approach_mem_payRegion (h : M.IsWaitingArc m y T₁ σ) {t T : ℝ} (ht : 0 < t)
    (hS : M.arcSlope σ t T < 0) (hS1 : 0 < M.arcSlope σ t T₁) :
    M.approach m y t T ∈ M.payRegion 1 := by
  have hTT : T < T₁ := not_le.1 fun hT ↦ (hS1.trans_le (h.arcSlope_mono t hT)).not_gt hS
  obtain ⟨T', ⟨h1, h2⟩, h3⟩ := intermediate_value_Ioo hTT.le
    (h.continuous_arcSlope.comp (Continuous.prodMk_right t)).continuousOn
    (show (0 : ℝ) ∈ Ioo _ _ from ⟨hS, hS1⟩)
  simp only [comp_apply] at h3
  have hT' : 0 ≤ T' := by
    by_contra! hneg
    have h4 := mul_lt_mul_of_pos_right (Real.exp_lt_one_iff.2 (neg_neg_of_pos
      (mul_pos M.clock_rate_pos ht))) (M.weight_pos 1)
    rw [arcSlope, h.meanSlope_of_nonpos hneg.le, zero_add] at h3
    linarith
  have hpos := h.approach_pos ht.le hT' h2.le h3.ge
  set l := M.premium 1 * (T' - T) with hl
  have hl0 : 0 < l := mul_pos (M.premium_pos 1) (sub_pos.2 h1)
  have hP0 : M.approach m y t T - Pi.single 1 l = M.approach m y t T' := by
    ext i
    refine (Fin.forall_fin_two (p := fun i ↦ (M.approach m y t T - Pi.single 1 l : Fin 2 → ℝ) i
      = M.approach m y t T' i)).2 ⟨by simp [approach], ?_⟩ i
    simp only [approach, Pi.sub_apply, Pi.single_eq_same, Matrix.cons_val_one,
      Matrix.cons_val_zero, hl]
    ring
  have hP : M.approach m y t T = M.approach m y t T' + Pi.single 1 l := by rw [← hP0]; simp
  have hx := M.dotProduct_weight_nonneg fun i ↦ (hpos i).le
  have hA := (h.arcGain_large ht.le hT' h2.le h3.ge).1
  have h5 : M.approach m y t T 1 = M.approach m y t T' 1 + l := by rw [hP]; simp
  refine ⟨?_, l, hl0, by linarith [hpos 1], ?_⟩
  · rw [hP]
    exact add_nonneg (fun i ↦ (hpos i).le) (Pi.single_nonneg.2 hl0.le)
  · have e1 := h.value_eq_arcGain (x := M.approach m y t T') ht.le hT' h2.le rfl le_rfl (.inl h3)
    have e2 := h.value_eq_arcGain (x := M.approach m y t T) ht.le hT' h2.le rfl
      (by rw [h5]; exact le_add_of_nonneg_right hl0.le) (.inl h3)
    rw [hP0, e1, e2, ← ENNReal.ofReal_add (by linarith [M.premiumWorth_nonneg])
        (mul_nonneg (M.weight_pos 1).le hl0.le), hP, dotProduct_add, dotProduct_single]
    congr 1
    ring

/-- The time that company 1 needs to reach the level `m`. -/
private noncomputable def timeOf (M : DividendModel (Fin 2)) (m : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  (m - x 0) / M.premium 0

/-- The time that company 2 needs after that to reach the level `y`. -/
private noncomputable def restOf (M : DividendModel (Fin 2)) (m y : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  (y - x 1) / M.premium 1 - timeOf M m x

private lemma approach_timeOf (m y : ℝ) (x : Fin 2 → ℝ) :
    M.approach m y (timeOf M m x) (restOf M m y x) = x := by
  have hp0 := (M.premium_pos 0).ne'
  have hp := (M.premium_pos 1).ne'
  ext i
  refine (Fin.forall_fin_two (p := fun i ↦ M.approach m y (timeOf M m x) (restOf M m y x) i
    = x i)).2 ⟨?_, ?_⟩ i
  · simp only [approach, timeOf, Matrix.cons_val_zero]
    field_simp
    ring
  · simp only [approach, restOf, Matrix.cons_val_one, Matrix.cons_val_zero, sub_add_cancel]
    field_simp
    ring

private lemma timeOf_approach (m y t T : ℝ) : timeOf M m (M.approach m y t T) = t := by
  have hp0 := (M.premium_pos 0).ne'
  simp only [approach, timeOf, Matrix.cons_val_zero]
  field_simp
  ring

private lemma restOf_approach (m y t T : ℝ) : restOf M m y (M.approach m y t T) = T := by
  have hp := (M.premium_pos 1).ne'
  rw [restOf, timeOf_approach]
  simp only [approach, Matrix.cons_val_one, Matrix.cons_val_zero]
  field_simp
  ring

/-- **Waiting on a piece of the free boundary.** For each `T` between `0` and `T₁` the surplus
`(m - p₁ t, y - p₂ (T + t))`, with `t = waitTime σ T`, is on the boundary between the payment region
of company 2 and the waiting region. From there every optimal strategy pays nothing before `t` and
before the first claim. -/
theorem isWaitingBoundaryPoint (h : M.IsWaitingArc m y T₁ σ) {T : ℝ} (hT : 0 < T) (hT1 : T < T₁) :
    M.IsWaitingBoundaryPoint 1 (M.approach m y (M.waitTime σ T) T) (M.waitTime σ T) := by
  have hβ := M.clock_rate_pos
  have ha := M.weight_pos 1
  have hμ : 0 < M.meanSlope σ T :=
    (h.meanSlope_of_nonpos le_rfl).symm.trans_lt (h.meanSlope_lt le_rfl hT)
  set t := M.waitTime σ T with ht'
  have ht : 0 < t := div_pos (Real.log_pos (by linarith [div_pos hμ ha])) hβ
  have hS : M.arcSlope σ t T = 0 := by
    have h1 : 0 < 1 + M.meanSlope σ T / M.weight 1 := by positivity
    rw [arcSlope, ht', waitTime, mul_div_cancel₀ _ hβ.ne', Real.exp_neg, Real.exp_log h1]
    field_simp
    ring
  -- open sets on both sides of the boundary
  have hc1 : Continuous (timeOf M m) := by unfold timeOf; fun_prop
  have hc2 : Continuous (restOf M m y) := by unfold restOf; fun_prop
  have hc3 := h.continuous_arcSlope.comp (hc1.prodMk hc2)
  have hc4 := h.continuous_arcSlope.comp (hc1.prodMk (continuous_const (y := T₁)))
  set W : Set (Fin 2 → ℝ) := {x | 0 < timeOf M m x ∧ 0 < restOf M m y x ∧ restOf M m y x < T₁ ∧
    0 < M.arcSlope σ (timeOf M m x) (restOf M m y x)}
  have hW : IsOpen W := (isOpen_lt continuous_const hc1).inter ((isOpen_lt continuous_const
    hc2).inter ((isOpen_lt hc2 continuous_const).inter (isOpen_lt continuous_const hc3)))
  have hWw : W ⊆ M.waitRegion := fun x hx ↦ by
    rw [← approach_timeOf (M := M) m y x]
    exact h.approach_mem_waitRegion hx.1 hx.2.1.le hx.2.2.1 hx.2.2.2.le
  have hWp (j : Fin 2) : Disjoint W (M.payRegion j) := disjoint_left.2 fun x hx ↦ by
    rw [← approach_timeOf (M := M) m y x]
    exact h.approach_notMem_payRegion hx.1.le hx.2.1.le hx.2.2.1 hx.2.2.2.le j
  set D : Set (Fin 2 → ℝ) := {x | 0 < timeOf M m x ∧
    M.arcSlope σ (timeOf M m x) (restOf M m y x) < 0 ∧ 0 < M.arcSlope σ (timeOf M m x) T₁}
  have hD : IsOpen D := (isOpen_lt continuous_const hc1).inter ((isOpen_lt hc3
    continuous_const).inter (isOpen_lt continuous_const hc4))
  have hDp : D ⊆ M.payRegion 1 := fun x hx ↦ by
    rw [← approach_timeOf (M := M) m y x]
    exact h.approach_mem_payRegion hx.1 hx.2.1 hx.2.2
  have hca : Continuous fun q : ℝ × ℝ ↦ M.approach m y q.1 q.2 := by
    refine continuous_pi (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
      simp only [approach, Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop
  -- with less time to wait, the marginal worth is positive
  have hwait {s : ℝ} (hs : 0 < s) (hst : s < t) : M.approach m y (t - s) T ∈ W := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [timeOf_approach, restOf_approach]
    · linarith
    · exact hT
    · exact hT1
    · rw [← hS, arcSlope, arcSlope, sub_lt_sub_iff_right]
      refine mul_lt_mul_of_pos_right (Real.exp_lt_exp.2 (neg_lt_neg ?_)) (by linarith)
      exact mul_lt_mul_of_pos_left (by linarith) hβ
  have hmove (s : ℝ) : M.approach m y t T + s • M.premium = M.approach m y (t - s) T := by
    ext i
    refine (Fin.forall_fin_two (p := fun i ↦ (M.approach m y t T + s • M.premium) i
      = M.approach m y (t - s) T i)).2 ⟨?_, ?_⟩ i <;>
      simp only [approach, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;> ring
  refine ⟨h.approach_pos ht.le hT.le hT1.le hS.ge, ht, ?_, ?_,
    h.approach_notMem_payRegion ht.le hT.le hT1 hS.ge,
    h.exists_isOptimal ht.le hT.le hT1.le hS.ge,
    h.paysNothingBefore ht.le hT.le hT1 hS.ge, fun s hs hst ↦ ?_⟩
  · have hlim : Tendsto (fun s ↦ M.approach m y t (T - s)) (𝓝[>] 0) (𝓝 (M.approach m y t T)) := by
      have : Continuous fun s : ℝ ↦ M.approach m y t (T - s) :=
        hca.comp (continuous_const.prodMk (continuous_const.sub continuous_id))
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hT] with s hs
    refine interior_maximal hDp hD ⟨?_, ?_, ?_⟩ <;> simp only [timeOf_approach, restOf_approach]
    · exact ht
    · rw [← hS]
      exact h.arcSlope_lt t (by linarith [hs.2]) (by linarith [hs.1])
    · rw [← hS]
      exact h.arcSlope_lt t hT.le hT1
  · have hlim : Tendsto (fun s ↦ M.approach m y (t - s) T) (𝓝[>] 0) (𝓝 (M.approach m y t T)) := by
      have : Continuous fun s : ℝ ↦ M.approach m y (t - s) T :=
        hca.comp ((continuous_const.sub continuous_id).prodMk continuous_const)
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT ht] with s hs
    exact interior_maximal hWw hW (hwait hs.1 hs.2)
  · rw [hmove]
    exact ⟨interior_maximal hWw hW (hwait hs hst), fun j ↦
      ((hWp j).closure_right hW).notMem_of_mem_left (hwait hs hst)⟩

end IsWaitingArc

/-- The arc of a concave gain with the slope `σ`. The tangents of a concave function are above
it. -/
theorem isWaitingArc_of_concaveOn {y T₁ : ℝ} {σ : ℝ → ℝ} (hγ : M.IsThreshold m (M.levelGain m y))
    (hconc : ConcaveOn ℝ (Ici 0) (M.levelGain m)) (hT₁ : 0 < T₁) (hσc : Continuous σ)
    (hσm : Monotone σ) (hσ0 : ∀ w ≤ 0, σ w = 0) (hσp : ∀ w > 0, 0 < σ w)
    (hd : ∀ w, 0 ≤ w → w ≤ T₁ → HasDerivAt (M.levelGain m) (σ w) (y - M.premium 1 * w))
    (h0 : ∀ w, 0 ≤ w → w ≤ T₁ →
      0 ≤ M.levelGain m (y - M.premium 1 * w) - σ w * (y - M.premium 1 * w))
    (h1 : M.premium 1 * M.meanSlope σ T₁ * (M.meanSlope σ T₁ + M.weight 1)
        + (M.discount + M.intensity) * M.meanSlope σ T₁ * (M.weight 0 * m + M.weight 1 * y)
      ≤ (M.discount + M.intensity) * M.weight 1 * M.levelGain m (y - M.premium 1 * T₁))
    (h2 : M.premium 0 * M.meanSlope σ T₁ < (M.discount + M.intensity) * M.weight 1 * m)
    (h3 : M.premium 1 * ((M.discount + M.intensity) * M.weight 1 * T₁ + M.meanSlope σ T₁)
      < (M.discount + M.intensity) * M.weight 1 * y) :
    M.IsWaitingArc m y T₁ σ := by
  refine ⟨hγ, hT₁, hσc, hσm, hσ0, hσp, fun w hw hw1 z hz ↦ ?_, h0, h1, h2, h3⟩
  have hβ := M.clock_rate_pos
  have ha := M.weight_pos 1
  have hp := M.premium_pos 1
  have hμ : 0 ≤ M.meanSlope σ T₁ := integral_nonneg fun u ↦
    (le_or_gt (T₁ - u) 0).elim (fun h ↦ (hσ0 _ h).ge) fun h ↦ (hσp _ h).le
  have hv : 0 ≤ y - M.premium 1 * w := by
    refine sub_nonneg.2 ((mul_le_mul_of_nonneg_left hw1 hp.le).trans ?_)
    refine le_of_mul_le_mul_left ?_ (mul_pos hβ ha)
    linarith [mul_nonneg hp.le hμ]
  have hd := hd w hw hw1
  rcases lt_trichotomy z (y - M.premium 1 * w) with h5 | h5 | h5
  · have h6 := hconc.le_slope_of_hasDerivAt hz hv h5 hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 h5)] at h6
    linarith
  · rw [h5, sub_self, mul_zero, add_zero]
  · have h6 := hconc.slope_le_of_hasDerivAt hv hz h5 hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 h5)] at h6
    linarith

/-- For a concave gain with the slope `σ` near a positive largest value, short arcs exist. -/
theorem exists_isWaitingArc_of_hasDerivAt {y d : ℝ} {σ : ℝ → ℝ}
    (hγ : M.IsThreshold m (M.levelGain m y)) (hpos : 0 < M.levelGain m y)
    (hconc : ConcaveOn ℝ (Ici 0) (M.levelGain m)) (hy : 0 < y) (hd0 : 0 < d) (hσc : Continuous σ)
    (hσm : Monotone σ) (hσ0 : ∀ w ≤ 0, σ w = 0) (hσp : ∀ w > 0, 0 < σ w)
    (hd : ∀ w, 0 ≤ w → w ≤ d → HasDerivAt (M.levelGain m) (σ w) (y - M.premium 1 * w)) :
    ∃ T₁ ≤ d, M.IsWaitingArc m y T₁ σ := by
  have hβ := M.clock_rate_pos
  have ha := M.weight_pos 1
  have hσn (w : ℝ) : 0 ≤ σ w :=
    (le_or_gt w 0).elim (fun h ↦ (hσ0 w h).ge) fun h ↦ (hσp w h).le
  have hμc : Continuous (M.meanSlope σ) := continuous_meanSlope_of_monotone hσc hσm hσn
  have hμ0 : M.meanSlope σ 0 = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_expMeasure_pos hβ] with u hu
    exact hσ0 _ (by linarith)
  have hGc : ContinuousAt (fun w ↦ M.levelGain m (y - M.premium 1 * w)) 0 := by
    refine ContinuousAt.comp (g := M.levelGain m) ?_ (by fun_prop)
    exact (hd 0 le_rfl hd0.le).continuousAt
  have h1 : ∀ᶠ w in 𝓝 (0 : ℝ),
      0 < M.levelGain m (y - M.premium 1 * w) - σ w * (y - M.premium 1 * w) := by
    refine ((hGc.sub (hσc.continuousAt.mul (by fun_prop))).eventually_const_lt ?_)
    simpa [hσ0 0 le_rfl] using hpos
  have h2 : ∀ᶠ w in 𝓝 (0 : ℝ), M.premium 1 * M.meanSlope σ w * (M.meanSlope σ w + M.weight 1)
      + (M.discount + M.intensity) * M.meanSlope σ w * (M.weight 0 * m + M.weight 1 * y)
      < (M.discount + M.intensity) * M.weight 1 * M.levelGain m (y - M.premium 1 * w) := by
    refine ContinuousAt.eventually_lt (by fun_prop) (hGc.const_mul _) ?_
    simp only [hμ0, mul_zero, zero_mul, add_zero, sub_zero]
    positivity
  have h3 : ∀ᶠ w in 𝓝 (0 : ℝ), M.premium 0 * M.meanSlope σ w
      < (M.discount + M.intensity) * M.weight 1 * m := by
    refine ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_
    have := hγ.pos
    rw [hμ0, mul_zero]
    positivity
  have h4 : ∀ᶠ w in 𝓝 (0 : ℝ), M.premium 1 * ((M.discount + M.intensity) * M.weight 1 * w
      + M.meanSlope σ w) < (M.discount + M.intensity) * M.weight 1 * y := by
    refine ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_
    simp only [hμ0, mul_zero, add_zero]
    positivity
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (h1.and (h2.and (h3.and h4)))
  set T₁ := min (ε / 2) d with hT₁
  have hT0 : 0 < T₁ := lt_min (half_pos hε) hd0
  have hT (w : ℝ) (h0 : 0 ≤ w) (hw : w ≤ T₁) := hball (y := w) (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
    linarith [hw.trans (min_le_left (ε / 2) d)])
  obtain ⟨-, h2, h3, h4⟩ := hT T₁ hT0.le le_rfl
  exact ⟨T₁, min_le_right _ _, isWaitingArc_of_concaveOn hγ hconc hT0 hσc hσm hσ0 hσp
    (fun w h0 hw ↦ hd w h0 (hw.trans (min_le_right _ _))) (fun w h0 hw ↦ (hT w h0 hw).1.le)
    h2.le h3 h4⟩

/-- **Any smooth concave gain has such a piece of the boundary.** Let the gain at the level `m` of
company 1 be concave in the surplus of company 2, with a positive largest value at `y` and smaller
values just below `y`, and continuously differentiable there. Then an arc exists. Its slope is the
derivative of the gain. -/
theorem exists_isWaitingArc {y z₀ : ℝ} (hγ : M.IsThreshold m (M.levelGain m y))
    (hpos : 0 < M.levelGain m y) (hconc : ConcaveOn ℝ (Ici 0) (M.levelGain m)) (hz₀ : 0 ≤ z₀)
    (hz : z₀ < y) (hd : ∀ z ∈ Icc z₀ y, DifferentiableAt ℝ (M.levelGain m) z)
    (hc : ContinuousOn (deriv (M.levelGain m)) (Icc z₀ y))
    (hlt : ∀ z ∈ Ico z₀ y, M.levelGain m z < M.levelGain m y) :
    ∃ T₁ σ, M.IsWaitingArc m y T₁ σ ∧
      ∀ w ∈ Icc 0 T₁, σ w = deriv (M.levelGain m) (y - M.premium 1 * w) := by
  set G := M.levelGain m with hG
  have hp := M.premium_pos 1
  have hy : 0 < y := hz₀.trans_lt hz
  have hsub : Icc z₀ y ⊆ Ici 0 := fun z hz ↦ hz₀.trans hz.1
  have hanti := (hconc.subset hsub (convex_Icc _ _)).antitoneOn_deriv hd
  have hmax : deriv G y = 0 := by
    refine IsLocalMax.deriv_eq_zero ?_
    filter_upwards [Ioi_mem_nhds hy] with z hz using hγ.levelGain_le z hz.out.le
  have hdpos {z : ℝ} (hz : z ∈ Ico z₀ y) : 0 < deriv G z := by
    refine lt_of_lt_of_le ?_ (hconc.slope_le_deriv (hz₀.trans hz.1) hy.le hz.2
      (hd z (Ico_subset_Icc_self hz)))
    rw [slope_def_field]
    exact div_pos (sub_pos.2 (hlt z hz)) (sub_pos.2 hz.2)
  set d := (y - z₀) / M.premium 1 with hdd
  have hd0 : 0 < d := div_pos (sub_pos.2 hz) hp
  have hpd : M.premium 1 * d = y - z₀ := mul_div_cancel₀ _ hp.ne'
  -- the slope, continued by constants
  set c : ℝ → ℝ := fun w ↦ y - M.premium 1 * min (max w 0) d with hcd
  have hcm (w : ℝ) : c w ∈ Icc z₀ y := by
    have h1 := mul_le_mul_of_nonneg_left (min_le_right (max w 0) d) hp.le
    have h2 := mul_nonneg hp.le (le_min (le_max_right w 0) hd0.le)
    constructor <;> simp only [hcd] <;> linarith
  have hceq {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ d) : c w = y - M.premium 1 * w := by
    simp only [hcd, max_eq_left h0, min_eq_left h1]
  obtain ⟨T₁, hT₁, h⟩ := exists_isWaitingArc_of_hasDerivAt (σ := fun w ↦ deriv G (c w)) hγ hpos
    hconc hy hd0 (hc.comp_continuous (by fun_prop) hcm)
    (fun v w hvw ↦ hanti (hcm w) (hcm v) (sub_le_sub_left (mul_le_mul_of_nonneg_left
      (min_le_min_right _ (max_le_max_right _ hvw)) hp.le) _))
    (fun w hw ↦ by simp only [hcd, max_eq_right hw, min_eq_left hd0.le, mul_zero, sub_zero, hmax])
    (fun w hw ↦ hdpos ⟨(hcm w).1, sub_lt_self _
      (mul_pos hp (lt_min (lt_max_of_lt_left hw) hd0))⟩)
    (fun w h0 hw ↦ hceq h0 hw ▸ (hd _ (hcm w)).hasDerivAt)
  exact ⟨T₁, _, h, fun w hw ↦ by rw [hceq hw.1 (hw.2.trans hT₁)]⟩

end DividendModel

end MathFinLib
