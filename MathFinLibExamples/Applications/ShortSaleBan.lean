/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# Using the library: what a ban on short sales costs

A fund trades one stock with the drift `b` and the volatility `s`, at the interest rate `0`, and has
an exponential utility with the risk aversion `α`. Its mandate restricts the amount of money in the
stock to a closed set `A`: every amount, no short position, or a long position of at most `c`. Two
questions come up when the mandate is written.

**How much does a rule cost?** Without a claim on its books, the fund does as well as with a certain
gain of `max_{a ∈ A} (a b - α/2 a² s²)` per year (`isGreatest_utilities`). So the cost of a rule is
a sum of money, the same for a rich fund and a poor one:

* without a rule, `b² / (2 α s²)` per year, with the amount `b / (α s²)` in the stock;
* under the ban, the same if `b ≥ 0`, and nothing if `b < 0` (`ban`);
* under the cap `c`, the fund holds the smaller one of `c` and the amount under the ban (`cap`).

The best strategy holds a constant amount (`isBestAmount`), and it is the only one (`optimal_iff`).

**How does a rule change the price of a claim?** The fund sells a bounded claim `F`, for example a
put, whose hedge is a short position. The seller's price is the payment for which the sale leaves
the largest expected utility as it was. There is exactly one, whatever the wealth and the rule are
(`existsUnique_price`). A fund that may not trade at all asks for the entropic risk
`(1/α) log E e^{αF}` of the claim (`price_without_trading`). A ban on short sales does not cost a
fund without claims anything if `b ≥ 0`, but it can take away a part of the hedge: the price under
the ban is at least the price without it (`price_le_price_ban`). The same is true for every stricter
rule that still admits the amount the fund would like to hold without the claim (`price_le_price`).

**In numbers** (`five_percent`, `falling_stock`, `amounts_in_numbers`). For the drift `5%`, the
volatility `20%`, the risk aversion `0.01` and one year, the fund holds `125` and gains `3.125`. The
ban costs nothing. Under a cap of `50` it holds `50` and gains `2`, so the cap costs `1.125`. For
the drift `-5%` the fund would gain `3.125`; under the ban it holds nothing and gains nothing.

## What the library supplies

* `IsEllipticMarket.isGreatest_integral_caraUtility_of_deterministic`: Merton's problem with trading
  constraints.
* `IsEllipticMarket.exists_isConstrainedInvestment_of_norm_le`: bounded amounts are admissible, so
  the constant amounts are.
* `IsEllipticMarket.exists_isGreatest_integral_caraUtility`: the theorem of Hu, Imkeller and Müller,
  which gives the largest expected utility with a claim through a backward equation with quadratic
  growth.
* `entropicRisk`: the entropic risk of a loss.

## Limits

The numbers are illustrative. The drift and the volatility are constant, there are no trading costs,
and the interest rate is `0`. The price of a claim is not computed here: it is a difference of the
starting values of two backward equations. The comparison of prices is weak, it does not say when
the ban makes a claim strictly dearer. It says nothing if the fund would like to be short without
the claim: then the ban lowers the utility before the sale as well as after it.
-/

@[expose] public section

noncomputable section

namespace MathFinLib.Examples.ShortSaleBan

open MeasureTheory ProbabilityTheory Filter Set
open MathFinLib.FilteredIto.CommonNoise
open MathFinLib.FilteredIto.CommonPredictable (timeMeasureT)
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open MathFinLib.ItoLocalMartingale (nullsAlg nullAugmentation)
open scoped NNReal RealInnerProductSpace

/-- The amounts in the stock that the rule `A` admits, as vectors with one entry. -/
def holdings (A : Set ℝ) : Set (EuclideanSpace ℝ Unit) := {a | a () ∈ A}

lemma isClosed_holdings {A : Set ℝ} (hA : IsClosed A) : IsClosed (holdings A) :=
  hA.preimage (EuclideanSpace.proj (𝕜 := ℝ) ()).continuous

/-- The drift of the stock. -/
def drift (b : ℝ) : EuclideanSpace ℝ Unit := WithLp.toLp 2 fun _ ↦ b

/-- The volatility of the stock. -/
def vol (s : ℝ) : Matrix Unit Unit ℝ := fun _ _ ↦ s

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Unit → ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {b s α c x v q q' : ℝ} {A A' : Set ℝ}
  {F : Ω → ℝ}

lemma norm_noiseExposure (hs : 0 < s) (a : EuclideanSpace ℝ Unit) :
    ‖noiseExposure (vol s) a‖ = s * |a ()| := by
  rw [EuclideanSpace.norm_eq]
  simp [noiseExposure_apply, vol, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos hs, mul_comm]

lemma isEllipticMarket (hs : 0 < s) :
    IsEllipticMarket ℱ (fun _ _ ↦ drift b) (fun _ _ ↦ vol s) s (max |b| s) where
  drift := stronglyMeasurable_const
  volatility _ _ := stronglyMeasurable_const
  norm_drift_le t ω := by simp [EuclideanSpace.norm_eq, drift, Real.sqrt_sq_eq_abs]
  norm_exposure_le t ω a := by
    rw [norm_noiseExposure hs, show ‖a‖ = |a ()| by simp [EuclideanSpace.norm_eq,
      Real.sqrt_sq_eq_abs]]
    gcongr
    exact le_max_right _ _
  pos := hs
  le_norm_exposure t ω a := by
    rw [norm_noiseExposure hs, show ‖a‖ = |a ()| by simp [EuclideanSpace.norm_eq,
      Real.sqrt_sq_eq_abs]]

/-- The expected utilities that the fund reaches from the wealth `x` with amounts in `A`, if it owes
the claim `F` at `T`. -/
def utilities (hB : IsBrownianFamily B ℱ μ) (T : ℝ≥0) (b s α : ℝ) (A : Set ℝ) (F : Ω → ℝ) (x : ℝ) :
    Set ℝ :=
  {u | ∃ π X, IsConstrainedInvestment hB T (fun _ _ ↦ drift b) (fun _ _ ↦ vol s) (holdings A) α x π
    X ∧ ∫ ω, caraUtility α (X T ω - F ω) ∂μ = u}

/-- The certain yearly gain that is worth as much as the constant amount `a` in the stock. -/
def gain (b s α a : ℝ) : ℝ := a * b - α / 2 * (s * a) ^ 2

lemma gain_eq (b s α a a₀ : ℝ) : gain b s α a₀ - gain b s α a
    = (a₀ - a) * (b - α * s ^ 2 * a₀) + α / 2 * (s * (a₀ - a)) ^ 2 := by
  rw [gain, gain]
  ring

/-- An amount has the largest gain among those on one side of it, if the slope points there. -/
lemma gain_le_gain (hα : 0 < α) {a a₀ : ℝ} (h : 0 ≤ (a₀ - a) * (b - α * s ^ 2 * a₀)) :
    gain b s α a ≤ gain b s α a₀ := by
  have h1 := gain_eq b s α a a₀
  have h2 : 0 ≤ α / 2 * (s * (a₀ - a)) ^ 2 := by positivity
  linarith

/-- **The value of a rule without a claim**: if `a₀` has the largest gain among the admitted
amounts, trading is worth as much as the certain gain of `a₀` in every year, and a strategy reaches
this if and only if its amounts have the same gain at almost all times. -/
theorem merton {hB : IsBrownianFamily B ℱ μ} (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hs : 0 < s) (hα : 0 < α) (hA : IsClosed A) {a₀ : ℝ}
    (ha₀ : a₀ ∈ A) (hmax : ∀ a ∈ A, gain b s α a ≤ gain b s α a₀) (x : ℝ) :
    IsGreatest (utilities hB T b s α A 0 x) (caraUtility α (x + gain b s α a₀ * T)) ∧
    ∀ π X, IsConstrainedInvestment hB T (fun _ _ ↦ drift b) (fun _ _ ↦ vol s) (holdings A) α x π X →
      (∫ ω, caraUtility α (X T ω) ∂μ = caraUtility α (x + gain b s α a₀ * T) ↔
        ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasureT T, gain b s α (π t ω ()) = gain b s α a₀) := by
  have h1 (a : EuclideanSpace ℝ Unit) :
      ⟪a, drift b⟫ - α / 2 * ‖noiseExposure (vol s) a‖ ^ 2 = gain b s α (a ()) := by
    rw [norm_noiseExposure hs, gain, mul_pow, sq_abs, mul_pow]
    simp [drift, PiLp.inner_apply, mul_comm]
  have hM : IsEllipticMarket ℱ (fun _ _ ↦ drift b) (fun _ _ ↦ vol s) s (max |b| s) :=
    isEllipticMarket hs
  have h2 := hM.isGreatest_integral_caraUtility_of_deterministic (hB := hB) (T := T) h0 hBc
    (isClosed_holdings hA) hα (g := fun _ ↦ gain b s α a₀) (fun t _ ω ↦ ?_) x
  · simpa [utilities, h1, timeMeasure_Ioc, Measure.real, mul_comm] using
      And.intro h2.1 h2.2.2
  · simp only [h1]
    refine ⟨⟨WithLp.toLp 2 fun _ ↦ a₀, ha₀, rfl⟩, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact hmax _ ha

/-- The largest expected utility without a claim is that of the certain gain of `a₀`. -/
theorem isGreatest_utilities {hB : IsBrownianFamily B ℱ μ} (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hs : 0 < s) (hα : 0 < α) (hA : IsClosed A) {a₀ : ℝ}
    (ha₀ : a₀ ∈ A) (hmax : ∀ a ∈ A, gain b s α a ≤ gain b s α a₀) (x : ℝ) :
    IsGreatest (utilities hB T b s α A 0 x) (caraUtility α (x + gain b s α a₀ * T)) :=
  (merton h0 hBc hs hα hA ha₀ hmax x).1

/-- **The best strategy holds a constant amount.** If the slope of the gain at `a₀ ∈ A` points out
of `A`, a strategy without a claim is optimal if and only if it holds `a₀` at almost all times. -/
theorem optimal_iff {hB : IsBrownianFamily B ℱ μ} (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hs : 0 < s) (hα : 0 < α) (hA : IsClosed A) {a₀ : ℝ}
    (ha₀ : a₀ ∈ A) (hslope : ∀ a ∈ A, 0 ≤ (a₀ - a) * (b - α * s ^ 2 * a₀))
    {π : ℝ≥0 → Ω → EuclideanSpace ℝ Unit} {X : ℝ≥0 → Ω → ℝ} (hX : IsConstrainedInvestment hB T
      (fun _ _ ↦ drift b) (fun _ _ ↦ vol s) (holdings A) α x π X) :
    IsGreatest (utilities hB T b s α A 0 x) (∫ ω, caraUtility α (X T ω) ∂μ) ↔
      ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasureT T, π t ω () = a₀ := by
  obtain ⟨h1, h2⟩ := merton (hB := hB) (T := T) h0 hBc hs hα hA ha₀
    (fun a ha ↦ gain_le_gain hα (hslope a ha)) x
  have h3 : IsGreatest (utilities hB T b s α A 0 x) (∫ ω, caraUtility α (X T ω) ∂μ) ↔
      ∫ ω, caraUtility α (X T ω) ∂μ = caraUtility α (x + gain b s α a₀ * T) :=
    ⟨fun h ↦ h.unique h1, fun h ↦ h ▸ h1⟩
  rw [h3, h2 π X hX]
  refine eventually_congr (hX.mem.mono fun ω h4 ↦ eventually_congr (h4.mono fun t h5 ↦
    ⟨fun h6 ↦ ?_, fun h6 ↦ by rw [h6]⟩))
  have h7 := gain_eq b s α (π t ω ()) a₀
  have h8 := hslope _ h5
  have h9 : 0 ≤ α / 2 * (s * (a₀ - π t ω ())) ^ 2 := by positivity
  have h10 : α / 2 * (s * (a₀ - π t ω ())) ^ 2 = 0 := by linarith
  have h11 : a₀ - π t ω () = 0 := by simpa [hα.ne', hs.ne'] using h10
  linarith

/-- **To hold the constant amount `a` is admissible under the rule `A`, and nothing is better**, for
a fund with the wealth `x` and without a claim. -/
def IsBestAmount (hB : IsBrownianFamily B ℱ μ) (T : ℝ≥0) (b s α : ℝ) (A : Set ℝ) (x a : ℝ) : Prop :=
  ∃ X, IsConstrainedInvestment hB T (fun _ _ ↦ drift b) (fun _ _ ↦ vol s) (holdings A) α x
    (fun _ _ ↦ WithLp.toLp 2 fun _ ↦ a) X ∧
      IsGreatest (utilities hB T b s α A 0 x) (∫ ω, caraUtility α (X T ω) ∂μ)

/-- If the slope of the gain at `a₀ ∈ A` points out of `A`, the constant amount `a₀` is best. -/
theorem isBestAmount {hB : IsBrownianFamily B ℱ μ} (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hs : 0 < s) (hα : 0 < α) (hA : IsClosed A) {a₀ : ℝ}
    (ha₀ : a₀ ∈ A) (hslope : ∀ a ∈ A, 0 ≤ (a₀ - a) * (b - α * s ^ 2 * a₀)) (x : ℝ) :
    IsBestAmount hB T b s α A x a₀ := by
  obtain ⟨X, hX⟩ := (isEllipticMarket hs).exists_isConstrainedInvestment_of_norm_le (hB := hB)
    (T := T) (b := fun _ _ ↦ drift b) (A := holdings A) h0 hBc hα
    (π := fun _ _ ↦ WithLp.toLp 2 fun _ ↦ a₀) stronglyMeasurable_const
    (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ ha₀) (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ le_rfl) x
  exact ⟨X, hX, (optimal_iff h0 hBc hs hα hA ha₀ hslope hX).2
    (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl)⟩

/-- The amount `b / (α s²)` has the largest gain of all. -/
lemma gain_le_gain_div (hs : 0 < s) (hα : 0 < α) (a : ℝ) :
    gain b s α a ≤ gain b s α (b / (α * s ^ 2)) :=
  gain_le_gain hα (by rw [mul_div_cancel₀ _ (by positivity)]; simp)

section Rules

variable {hB : IsBrownianFamily B ℱ μ}

/-- **No rule**: trading is worth `b² / (2 α s²)` per year. -/
theorem free (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hs : 0 < s)
    (hα : 0 < α) (x : ℝ) : IsGreatest (utilities hB T b s α univ 0 x)
      (caraUtility α (x + b ^ 2 / (2 * α * s ^ 2) * T)) := by
  convert isGreatest_utilities h0 hBc hs hα isClosed_univ (mem_univ (b / (α * s ^ 2)))
    (fun a _ ↦ gain_le_gain_div hs hα a) x using 4
  rw [gain]
  field_simp
  ring

/-- **A ban on short sales**: trading is worth `max(b, 0)² / (2 α s²)` per year. -/
theorem ban (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hs : 0 < s)
    (hα : 0 < α) (x : ℝ) : IsGreatest (utilities hB T b s α (Ici 0) 0 x)
      (caraUtility α (x + max b 0 ^ 2 / (2 * α * s ^ 2) * T)) := by
  convert isGreatest_utilities h0 hBc hs hα isClosed_Ici (a₀ := max b 0 / (α * s ^ 2))
    (mem_Ici.2 (by positivity)) (fun a ha ↦ gain_le_gain hα ?_) x using 4
  · rw [gain]
    rcases le_total 0 b with hb | hb
    · rw [max_eq_left hb]
      field_simp
      ring
    · simp [max_eq_right hb]
  · rw [mul_div_cancel₀ _ (by positivity)]
    rcases le_total 0 b with hb | hb
    · simp [max_eq_left hb]
    · simp only [max_eq_right hb, zero_div, zero_sub, sub_zero]
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 ha) hb

/-- **A cap**: no short sales and at most the amount `c` in the stock. The fund holds the amount it
would hold under the ban, if this is allowed, and `c` otherwise. -/
theorem cap (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hs : 0 < s)
    (hα : 0 < α) (hc : 0 ≤ c) (x : ℝ) : IsGreatest (utilities hB T b s α (Icc 0 c) 0 x)
      (caraUtility α (x + gain b s α (min (max b 0 / (α * s ^ 2)) c) * T)) := by
  have hp : 0 < α * s ^ 2 := by positivity
  refine isGreatest_utilities h0 hBc hs hα isClosed_Icc
    ⟨le_min (by positivity) hc, min_le_right _ _⟩ (fun a ha ↦ gain_le_gain hα ?_) x
  rcases le_total 0 b with hb | hb
  · rw [max_eq_left hb]
    rcases le_total (b / (α * s ^ 2)) c with h | h
    · rw [min_eq_left h, mul_div_cancel₀ _ hp.ne', sub_self, mul_zero]
    · rw [min_eq_right h]
      exact mul_nonneg (sub_nonneg.2 ha.2) (sub_nonneg.2 ((le_div_iff₀' hp).1 h))
  · rw [max_eq_right hb, zero_div, min_eq_left hc, zero_sub, mul_zero, sub_zero]
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 ha.1) hb

/-- **In numbers**: drift `5%`, volatility `20%`, risk aversion `0.01`, one year. Trading is worth
`3.125` without a rule and under the ban, and `2` under a cap of `50`. -/
theorem five_percent (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (x : ℝ) :
    IsGreatest (utilities hB 1 (5 / 100) (20 / 100) (1 / 100) univ 0 x)
        (caraUtility (1 / 100) (x + 3.125)) ∧
      IsGreatest (utilities hB 1 (5 / 100) (20 / 100) (1 / 100) (Ici 0) 0 x)
        (caraUtility (1 / 100) (x + 3.125)) ∧
      IsGreatest (utilities hB 1 (5 / 100) (20 / 100) (1 / 100) (Icc 0 50) 0 x)
        (caraUtility (1 / 100) (x + 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · convert free (T := 1) (b := 5 / 100) (s := 20 / 100) (α := 1 / 100) h0 hBc
      (by norm_num) (by norm_num) x using 3
    norm_num
  · convert ban (T := 1) (b := 5 / 100) (s := 20 / 100) (α := 1 / 100) h0 hBc
      (by norm_num) (by norm_num) x using 3
    norm_num
  · convert cap (T := 1) (b := 5 / 100) (s := 20 / 100) (α := 1 / 100) h0 hBc
      (by norm_num) (by norm_num) (c := 50) (by norm_num) x using 3
    norm_num [gain]

/-- **The amounts in numbers.** For the drift `5%` the fund holds `125` without a rule and under the
ban, and `50` under a cap of `50`. For the drift `-5%` it holds nothing under the ban. -/
theorem amounts_in_numbers (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (x : ℝ) : IsBestAmount hB 1 (5 / 100) (20 / 100) (1 / 100) univ x 125 ∧
      IsBestAmount hB 1 (5 / 100) (20 / 100) (1 / 100) (Ici 0) x 125 ∧
      IsBestAmount hB 1 (5 / 100) (20 / 100) (1 / 100) (Icc 0 50) x 50 ∧
      IsBestAmount hB 1 (-5 / 100) (20 / 100) (1 / 100) (Ici 0) x 0 := by
  refine ⟨isBestAmount h0 hBc (by norm_num) (by norm_num) isClosed_univ (mem_univ _) ?_ x,
    isBestAmount h0 hBc (by norm_num) (by norm_num) isClosed_Ici (by norm_num) ?_ x,
    isBestAmount h0 hBc (by norm_num) (by norm_num) isClosed_Icc (by norm_num) ?_ x,
    isBestAmount h0 hBc (by norm_num) (by norm_num) isClosed_Ici (by norm_num) ?_ x⟩
  · intro a _
    norm_num
  · intro a _
    norm_num
  · rintro a ⟨-, ha⟩
    linarith
  · intro a ha
    have h1 : 0 ≤ a := ha
    linarith

/-- **A falling stock**, with the drift `-5%`: trading is worth `3.125` without a rule, and the ban
takes all of it away. -/
theorem falling_stock (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (x : ℝ) :
    IsGreatest (utilities hB 1 (-5 / 100) (20 / 100) (1 / 100) univ 0 x)
        (caraUtility (1 / 100) (x + 3.125)) ∧
      IsGreatest (utilities hB 1 (-5 / 100) (20 / 100) (1 / 100) (Ici 0) 0 x)
        (caraUtility (1 / 100) x) := by
  refine ⟨?_, ?_⟩
  · convert free (T := 1) (b := -5 / 100) (s := 20 / 100) (α := 1 / 100) h0 hBc
      (by norm_num) (by norm_num) x using 3
    norm_num
  · convert ban (T := 1) (b := -5 / 100) (s := 20 / 100) (α := 1 / 100) h0 hBc
      (by norm_num) (by norm_num) x using 2
    norm_num

end Rules

section Price

/-- **The seller's price** of the claim `F` under the rule `A`: a fund that receives `q` and owes
`F` reaches the same largest expected utility as without the deal, for every initial wealth. For a
linear space of gains this is `exponentialSellerPrice` (`eq_exponentialSellerPrice_iff`); a
constraint set is not a linear space. -/
def IsSellerPrice (hB : IsBrownianFamily B ℱ μ) (T : ℝ≥0) (b s α : ℝ) (A : Set ℝ) (F : Ω → ℝ)
    (q : ℝ) : Prop :=
  ∀ x v, IsGreatest (utilities hB T b s α A 0 x) v ↔ IsGreatest (utilities hB T b s α A F (x + q)) v

variable {hBm : ∀ j t, Measurable (B j t)}

/-- The largest expected utility with a bounded claim is that of the wealth minus a number. -/
lemma exists_isGreatest_utilities (h : IsBrownianFamily B (jointNatFiltration hBm) μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hs : 0 < s) (hα : 0 < α) (hA : IsClosed A)
    (hA0 : A.Nonempty)
    (hF : AEStronglyMeasurable[nullAugmentation (jointNatFiltration hBm) μ T] F μ)
    {M : ℝ} (hFM : ∀ᵐ ω ∂μ, |F ω| ≤ M) : ∃ y : ℝ, ∀ x,
      IsGreatest (utilities h.nullAugmentation T b s α A F x) (caraUtility α (x - y)) := by
  obtain ⟨a, ha⟩ := hA0
  have h0 : (holdings A).Nonempty := ⟨WithLp.toLp 2 fun _ ↦ a, ha⟩
  obtain ⟨_, _, y, -, -, -, -, h1⟩ := (isEllipticMarket (b := b)
    hs).exists_isGreatest_integral_caraUtility h hBc (isClosed_holdings hA) h0 hα hF hFM
  exact ⟨y, fun x ↦ (h1 x).1⟩

/-- **There is exactly one seller's price** of a bounded claim, under every rule that admits some
amount. -/
theorem existsUnique_price (h : IsBrownianFamily B (jointNatFiltration hBm) μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hs : 0 < s) (hα : 0 < α) (hA : IsClosed A)
    (hA0 : A.Nonempty)
    (hF : AEStronglyMeasurable[nullAugmentation (jointNatFiltration hBm) μ T] F μ)
    {M : ℝ} (hFM : ∀ᵐ ω ∂μ, |F ω| ≤ M) :
    ∃! q, IsSellerPrice h.nullAugmentation T b s α A F q := by
  obtain ⟨y, hy⟩ := exists_isGreatest_utilities (b := b) h hBc hs hα hA hA0 hF hFM
  obtain ⟨y₀, hy₀⟩ := exists_isGreatest_utilities (T := T) (b := b) (F := 0) h hBc hs hα hA hA0
    aestronglyMeasurable_const (M := 0) (by simp)
  refine ⟨y - y₀, fun x v ↦ ?_, fun q hq ↦ ?_⟩
  · have h1 := hy (x + (y - y₀))
    rw [show x + (y - y₀) - y = x - y₀ by ring] at h1
    exact ⟨fun h2 ↦ h2.unique (hy₀ x) ▸ h1, fun h2 ↦ h2.unique h1 ▸ hy₀ x⟩
  · have h1 := (strictMono_caraUtility hα).injective
      (((hq 0 _).1 (hy₀ 0)).unique (hy (0 + q)))
    linarith

/-- **Without trading the price is the entropic risk** of the claim: a fund that may not hold the
stock asks for `(1/α) log E e^{αF}`. -/
theorem price_without_trading (h : IsBrownianFamily B (jointNatFiltration hBm) μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hs : 0 < s) (hα : 0 < α)
    (hF : AEStronglyMeasurable[nullAugmentation (jointNatFiltration hBm) μ T] F μ)
    {M : ℝ} (hFM : ∀ᵐ ω ∂μ, |F ω| ≤ M) :
    IsSellerPrice h.nullAugmentation T b s α {0} F (entropicRisk F μ α) := by
  have h0 : nullsAlg mΩ μ ≤ nullAugmentation (jointNatFiltration hBm) μ 0 := le_sup_right
  have hA : holdings {0} = {0} := by
    ext a
    exact ⟨fun h ↦ by ext; exact h, fun h ↦ congrFun (congrArg _ h) ()⟩
  obtain ⟨_, _, y, -, -, -, -, h1⟩ := (isEllipticMarket (b := b)
    hs).exists_isGreatest_integral_caraUtility (A := holdings {0}) h hBc
      (isClosed_holdings isClosed_singleton) ⟨0, rfl⟩ hα hF hFM
  -- the wealth without trading is constant, and its exposure `0` is the only one
  have h2 : IsConstrainedInvestment h.nullAugmentation T (fun _ _ ↦ drift b) (fun _ _ ↦ vol s)
      (holdings {0}) α 0 (fun _ _ ↦ 0) fun _ _ ↦ 0 :=
    ⟨ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl,
      by simpa using HasItoDifferential.const h.nullAugmentation hBc T 0, ae_of_all _ fun _ ↦ rfl,
      fun _ ↦ stronglyMeasurable_const, uniformIntegrable_const le_rfl ENNReal.one_ne_top
        (memLp_const _)⟩
  have h3 := ((h1 0).2.2 _ _ h2).2 (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ by
    simp [hA, Metric.infDist_singleton])
  have h4 : entropicRisk F μ α = y := by
    simp only [caraUtility, integral_neg, neg_inj, zero_sub, neg_mul_neg] at h3
    rw [entropicRisk, h3, Real.log_exp, inv_mul_cancel_left₀ hα.ne']
  intro x v
  have h5 := isGreatest_utilities (hB := h.nullAugmentation) (T := T) (b := b) h0 hBc hs hα
    isClosed_singleton (mem_singleton (0 : ℝ)) (by rintro _ rfl; rfl) x
  have h6 := (h1 (x + y)).1
  rw [show gain b s α 0 = 0 by simp [gain], zero_mul, add_zero] at h5
  rw [add_sub_cancel_right] at h6
  rw [h4]
  exact ⟨fun h7 ↦ h7.unique h5 ▸ h6, fun h7 ↦ h7.unique h6 ▸ h5⟩

/-- **A stricter rule does not make the claim cheaper**, if it still admits the amount `a₀` that the
fund would like to hold without the claim. -/
theorem price_le_price (h : IsBrownianFamily B (jointNatFiltration hBm) μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hs : 0 < s) (hα : 0 < α) (hA : IsClosed A)
    (hA' : IsClosed A') (hAA' : A ⊆ A') {a₀ : ℝ} (ha₀ : a₀ ∈ A)
    (hmax : ∀ a ∈ A', gain b s α a ≤ gain b s α a₀)
    (hF : AEStronglyMeasurable[nullAugmentation (jointNatFiltration hBm) μ T] F μ)
    {M : ℝ} (hFM : ∀ᵐ ω ∂μ, |F ω| ≤ M) (hq : IsSellerPrice h.nullAugmentation T b s α A F q)
    (hq' : IsSellerPrice h.nullAugmentation T b s α A' F q') : q' ≤ q := by
  have h0 : nullsAlg mΩ μ ≤ nullAugmentation (jointNatFiltration hBm) μ 0 := le_sup_right
  obtain ⟨y, hy⟩ := exists_isGreatest_utilities (b := b) h hBc hs hα hA ⟨a₀, ha₀⟩ hF hFM
  -- without the claim both rules give the same utility
  have h1 := (hq 0 _).1 (isGreatest_utilities h0 hBc hs hα hA ha₀ (fun a ha ↦ hmax a (hAA' ha)) 0)
  have h2 := (hq' 0 _).1 (isGreatest_utilities h0 hBc hs hα hA' (hAA' ha₀) hmax 0)
  obtain ⟨π, X, hX, h3⟩ := (hy (0 + q')).1
  have h4 := h2.2 ⟨π, X, { hX with mem := hX.mem.mono fun ω h5 ↦ h5.mono fun t h6 ↦ hAA' h6 }, h3⟩
  rw [h1.unique (hy (0 + q)), (strictMono_caraUtility hα).le_iff_le] at h4
  linarith

/-- **A ban on short sales does not lower the seller's price of a bounded claim** for a fund that
would not be short without the claim. -/
theorem price_le_price_ban (h : IsBrownianFamily B (jointNatFiltration hBm) μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hs : 0 < s) (hα : 0 < α) (hb : 0 ≤ b)
    (hF : AEStronglyMeasurable[nullAugmentation (jointNatFiltration hBm) μ T] F μ)
    {M : ℝ} (hFM : ∀ᵐ ω ∂μ, |F ω| ≤ M)
    (hq : IsSellerPrice h.nullAugmentation T b s α (Ici 0) F q)
    (hq' : IsSellerPrice h.nullAugmentation T b s α univ F q') : q' ≤ q :=
  price_le_price h hBc hs hα isClosed_Ici isClosed_univ (subset_univ _)
    (mem_Ici.2 (by positivity : 0 ≤ b / (α * s ^ 2))) (fun a _ ↦ gain_le_gain_div hs hα a) hF hFM hq
    hq'

end Price

end MathFinLib.Examples.ShortSaleBan
