/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Choice.Performance.Kelly
public import MathFinLib.Choice.Performance.BetSizeSigmoid
public import MathFinLib.Choice.Utility.MarketMarginalUtility
public import MathFinLib.Choice.Utility.StatePriceDensity
public import MathFinLib.Pricing.OneDateMarket

/-!
# The Kelly numéraire portfolio in a two-state betting market

The market contains a unit bond and a bet that pays `b > 0` with physical probability
`0 < p < 1` and loses one unit otherwise. At unit initial wealth, the Kelly fraction
`f* = kellyFraction p b` maximizes expected log wealth among fractions that keep wealth
positive in both states. Its terminal wealth is `W*₊ = 1 + f*·b` on a win and
`W*₋ = 1 − f*` on a loss.

Dividing the physical state probabilities by the Kelly wealth gives the fair-odds
pricing probabilities `q₊ = p/W*₊ = 1/(b+1)` and `q₋ = (1−p)/W*₋ = b/(b+1)`.
They sum to one and give the bet zero expected gain. `kelly_statePrices` derives
both prices from the first-order condition for expected log wealth.

In the library's `Market` structure the same conclusion follows from Kelly's global
growth inequality `kelly_log_le`. It gives a local maximum on the budget set, and
`Market.foc_of_isLocalMaxOn_log` supplies stationarity. The complete-market pricing
theorems then give the stochastic discount factor `1/W` and the prices
`E_P[S_k(1)/W] = S_k(0)` for the bond and the bet. The pricing probability of a win
also determines the direction of the position when compared with the physical probability.

## Main definitions

* `kellyPayoff`, `kellyPrice` — the Kelly market as a payoff matrix and a price vector: the unit
  bond and the bet, which costs nothing.
* `kellyLaw`, `kellyFairLaw`, `kellyMarket` — the physical law, the fair-odds law and the Kelly
  market as a `Market (Fin 2) (Fin 2)`.

## Main results

* `kellyGOPWealth_win`, `kellyGOPWealth_lose` — the growth-optimal terminal wealths
  `W*₊ = p(b+1)` and `W*₋ = (1-p)(b+1)/b` from `Choice/Performance/Ratios.lean`.
* `kellyDeflatedProb_win`, `kellyDeflatedProb_lose` — the GOP-deflated probabilities
  `q₊ = 1/(b+1)`, `q₋ = b/(b+1)`.
* `kellyDeflatedProb_sum_one` — `q₊ + q₋ = 1` (a probability measure).
* `kellyNumeraire_isRiskNeutral` — `q₊·b + q₋·(−1) = 0`: under the GOP-deflated probabilities
  the bet has price zero. The pricing law itself is `kellyFairLaw_isPricingMeasure`.
* `kelly_statePrices` — the GOP-deflated probabilities `q₊, q₋` are a state-price vector of the
  Kelly market, pricing the bond (`q₊ + q₋ = 1`) and the bet (`q₊·b − q₋ = 0`): the logarithmic
  instance of `logUtility_statePrices_of_stationary` (`Choice/Utility/StatePriceDensity`), whose
  stationarity hypothesis is `kelly_foc`.
* `kellyEvenMoney_pricesBet_iff_betSize` — for even money, the positive-wealth stake whose
  deflated weights price the bet is the sigmoid stake at the standardized win probability.

* `kelly_log_le` — Kelly's inequality: the Kelly fraction has the largest expected log-growth among
  the fractions with positive wealth in both states.
* `kellyGrowth_prod_n_periods_le` — the same fixed fraction maximizes expected log compounded
  wealth over any finite number of iid bets.
* `kelly_isLocalMaxOn` — the Kelly portfolio is a local maximum of the expected log-wealth on the
  budget set of the Kelly market.
* `kelly_foc` — the Kelly portfolio is stationary for the expected log-wealth on the budget set.
* `kellyFairLaw_isPricingMeasure` — the fair-odds law is a pricing measure of `kellyMarket`.
* `kellyMarket_position_of_isPricingMeasure` — an investor takes a long position exactly when
  the physical probability of a win exceeds the pricing probability, and no position when
  they coincide.
* `kellyMarket_numeraire_portfolio` — in `kellyMarket`, `sdf = 1 / W` under `kellyFairLaw` and
  `E_P[S_k(1) / W] = S_k(0)` for the Kelly wealth `W`.

## References

* [Long (1990)][Long1990]
* [J. L. Kelly, *A new interpretation of information rate*][Kelly1956]
* [López de Prado, *Advances in Financial Machine Learning*][LopezDePrado2018], ch. 10

## Tags

numéraire portfolio, growth-optimal portfolio, benchmark approach, risk-neutral probabilities,
Kelly criterion, fair odds, MSC 91G10, MSC 91G20, JEL G12
-/

@[expose] public section

namespace MathFinLib

open Real

variable {p b : ℝ}

/-- **GOP-deflated winning probability** `q₊ = p / W*₊ = 1/(b+1)`: the physical `p`,
deflated by the growth-optimal wealth, is the fair-odds risk-neutral probability —
independent of `p`. -/
lemma kellyDeflatedProb_win (hp : 0 < p) (hb : 0 < b) :
    p / (1 + kellyFraction p b * b) = 1 / (b + 1) := by
  rw [kellyGOPWealth_win hb.ne']
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- **GOP-deflated losing probability** `q₋ = (1-p) / W*₋ = b/(b+1)`. -/
lemma kellyDeflatedProb_lose (hp1 : p < 1) (hb : 0 < b) :
    (1 - p) / (1 - kellyFraction p b) = b / (b + 1) := by
  have hq : 0 < 1 - p := by linarith
  rw [kellyGOPWealth_lose hb.ne']
  rw [div_div_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- **The GOP-deflated probabilities form a probability measure**: `q₊ + q₋ = 1`. -/
theorem kellyDeflatedProb_sum_one (hp : 0 < p) (hp1 : p < 1) (hb : 0 < b) :
    p / (1 + kellyFraction p b * b) + (1 - p) / (1 - kellyFraction p b) = 1 := by
  rw [kellyDeflatedProb_win hp hb, kellyDeflatedProb_lose hp1 hb]
  have : (b : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- The **Kelly market** on the states `0` (win) and `1` (lose), as a payoff matrix: asset `0` is
the unit bond, asset `1` the bet, paying `b` or `-1`. A portfolio `θ` pays `θ 0 + θ 1 * b` when
the bet wins and `θ 0 - θ 1` when it loses. -/
def kellyPayoff (b : ℝ) : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![b, -1]]

/-- The prices of the Kelly market: the bond costs `1`, the bet nothing. -/
def kellyPrice : Fin 2 → ℝ := ![1, 0]

lemma kellyPayoff_win (θ : Fin 2 → ℝ) :
    portfolioPayoff (kellyPayoff b) θ 0 = θ 0 + θ 1 * b := by
  simp [portfolioPayoff, Matrix.vecMul, dotProduct, kellyPayoff, Fin.sum_univ_two]

lemma kellyPayoff_lose (θ : Fin 2 → ℝ) :
    portfolioPayoff (kellyPayoff b) θ 1 = θ 0 - θ 1 := by
  simp [portfolioPayoff, Matrix.vecMul, dotProduct, kellyPayoff, Fin.sum_univ_two]
  ring

lemma kellyCost (θ : Fin 2 → ℝ) : portfolioCost kellyPrice θ = θ 0 := by
  simp [portfolioCost, dotProduct, kellyPrice, Fin.sum_univ_two]

/-- The win and lose probabilities `![p, 1 - p]` are positive for `0 < p < 1`. -/
lemma kellyWeights_pos (hp : 0 < p) (hp1 : p < 1) (ω : Fin 2) : 0 < ![p, 1 - p] ω := by
  fin_cases ω
  · simpa using hp
  · simpa using sub_pos.mpr hp1

/-- **The Kelly portfolio is stationary for the expected log-wealth.** The portfolio of the
Kelly market with one unit in the bond and the fraction `f*` on the bet has the first-order
condition of `u = log` on the budget set: `∑ ω, P ω * W⁻¹ * (payoff of d) = 0` for every
budget-neutral `d` (`d 0 = 0`, the bet costs nothing). This is the Kelly first-order condition
`kellyGrowth_deriv_at_kelly`, `g'(f*) = 0`, multiplied by the change in the stake `d 1`.
Both statements use the derivative formula `hasDerivAt_kellyGrowth`. -/
theorem kelly_foc (hp : 0 < p) (hp1 : p < 1) (hb : 0 < b) (d : Fin 2 → ℝ) (hd : d 0 = 0) :
    ∑ ω, ![p, 1 - p] ω * (portfolioPayoff (kellyPayoff b) ![1, kellyFraction p b] ω)⁻¹ *
      portfolioPayoff (kellyPayoff b) d ω = 0 := by
  have h1 := kellyWealth_win_pos hp hb
  have h2 := kellyWealth_lose_pos hp1 hb
  have h0 := (kellyGrowth_deriv_at_kelly hp hp1 hb).unique
    (hasDerivAt_kellyGrowth (p := p) h1.ne' h2.ne')
  rw [Fin.sum_univ_two]
  simp only [kellyPayoff_win, kellyPayoff_lose, hd, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (-d 1) * h0

/-- **Kelly's inequality**: among the fractions `y` with positive wealth in both states
(`1 + y b > 0`, `1 − y > 0`), the Kelly fraction has the largest expected log-growth,
`p log(1 + y b) + (1 − p) log(1 − y) ≤ p log(1 + f* b) + (1 − p) log(1 − f*)`. From
`log x ≤ x − 1` applied to the wealth ratios `W / W*`, whose `P`-mean is `1` by the first-order
condition `kelly_foc` along the budget-neutral direction `(0, y − f*)`: the first-order condition
and the concavity of `log` give the global bound. -/
lemma kelly_log_le (hp : 0 < p) (hp1 : p < 1) (hb : 0 < b) {y : ℝ} (hA : 0 < 1 + y * b)
    (hB : 0 < 1 - y) :
    p * Real.log (1 + y * b) + (1 - p) * Real.log (1 - y) ≤
      p * Real.log (1 + kellyFraction p b * b) + (1 - p) * Real.log (1 - kellyFraction p b) := by
  have hA' := kellyWealth_win_pos hp hb
  have hB' := kellyWealth_lose_pos hp1 hb
  have h1 : Real.log (1 + y * b) - Real.log (1 + kellyFraction p b * b) ≤
      (1 + y * b) / (1 + kellyFraction p b * b) - 1 := by
    rw [← Real.log_div hA.ne' hA'.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hA hA')
  have h2 : Real.log (1 - y) - Real.log (1 - kellyFraction p b) ≤
      (1 - y) / (1 - kellyFraction p b) - 1 := by
    rw [← Real.log_div hB.ne' hB'.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hB hB')
  have key : p * ((1 + y * b) / (1 + kellyFraction p b * b) - 1) +
      (1 - p) * ((1 - y) / (1 - kellyFraction p b) - 1) = 0 := by
    have h := kelly_foc hp hp1 hb ![0, y - kellyFraction p b] rfl
    rw [Fin.sum_univ_two] at h
    simp only [kellyPayoff_win, kellyPayoff_lose, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    rw [div_sub_one hA'.ne', div_sub_one hB'.ne']
    linear_combination h
  nlinarith [mul_le_mul_of_nonneg_left h1 hp.le, mul_le_mul_of_nonneg_left h2 (sub_pos.2 hp1).le]

open MeasureTheory in
/-- The single-period Kelly fraction maximizes expected log compounded wealth over any fixed
number of iid repetitions, among fixed fractions with positive wealth in both states. -/
theorem kellyGrowth_prod_n_periods_le (n : ℕ) (hp : 0 < p) (hp1 : p < 1) (hb : 0 < b)
    {f : ℝ} (hwin : 0 < 1 + f * b) (hlose : 0 < 1 - f) :
    (∫ R : Fin n → ℝ, Real.log (∏ i, R i)
        ∂(Measure.pi fun _ : Fin n ↦ kellyReturnMeasure p b f)) ≤
      ∫ R : Fin n → ℝ, Real.log (∏ i, R i)
        ∂(Measure.pi fun _ : Fin n ↦ kellyReturnMeasure p b (kellyFraction p b)) := by
  rw [kellyGrowth_prod_n_periods n hp.le hp1.le hwin hlose,
    kellyGrowth_prod_n_periods n hp.le hp1.le (kellyWealth_win_pos hp hb)
      (kellyWealth_lose_pos hp1 hb)]
  exact mul_le_mul_of_nonneg_left (kelly_log_le hp hp1 hb hwin hlose) (Nat.cast_nonneg n)

/-- **The GOP-deflated probabilities are the state prices of the Kelly market.** The Kelly
portfolio (one unit in the bond, the fraction `f*` on the bet) has the marginal-utility density
`p / W*` of the logarithmic utility, and this density, which is `q₊, q₋`, prices both assets of the
Kelly market: the bond at `1` and the bet at `0`. -/
theorem kelly_statePrices (hp : 0 < p) (hp1 : p < 1) (hb : 0 < b) (k : Fin 2) :
    statePricePricing Finset.univ
      ![p / (1 + kellyFraction p b * b), (1 - p) / (1 - kellyFraction p b)]
      (kellyPayoff b k) = kellyPrice k := by
  have hW : portfolioPayoff (kellyPayoff b) ![1, kellyFraction p b] =
      ![1 + kellyFraction p b * b, 1 - kellyFraction p b] := by
    funext ω
    fin_cases ω <;> simp [kellyPayoff_win, kellyPayoff_lose]
  have hq : (fun ω : Fin 2 ↦ 1 * ![p, 1 - p] ω /
      portfolioPayoff (kellyPayoff b) ![1, kellyFraction p b] ω) =
      ![p / (1 + kellyFraction p b * b), (1 - p) / (1 - kellyFraction p b)] := by
    funext ω
    fin_cases ω <;> simp [hW]
  have hpos := kellyWeights_pos hp hp1
  have hWpos : ∀ ω, 0 < portfolioPayoff (kellyPayoff b) ![1, kellyFraction p b] ω := by
    intro ω
    rw [hW]
    fin_cases ω
    · simpa using kellyWealth_win_pos hp hb
    · simpa using kellyWealth_lose_pos hp1 hb
  have hfoc : ∀ d, portfolioCost kellyPrice d = 0 →
      ∑ ω, ![p, 1 - p] ω * (portfolioPayoff (kellyPayoff b) ![1, kellyFraction p b] ω)⁻¹ *
        portfolioPayoff (kellyPayoff b) d ω = 0 := fun d hd ↦
    kelly_foc hp hp1 hb d (by rwa [kellyCost] at hd)
  obtain ⟨-, hprice⟩ := logUtility_statePrices_of_stationary (p := ![p, 1 - p])
    (A := kellyPayoff b) (pr := kellyPrice) (θ := ![1, kellyFraction p b]) (w₀ := 1)
    (by rw [kellyCost]; simp) one_pos hpos (by simp [Fin.sum_univ_two]) hWpos hfoc
  exact (congrArg (fun q ↦ statePricePricing Finset.univ q (kellyPayoff b k)) hq).symm.trans
    (hprice k)

/-- In an even-money bet with positive wealth in both states, the wealth-deflated weights price
the bet at zero exactly at the sigmoid stake computed from the standardized win probability. -/
theorem kellyEvenMoney_pricesBet_iff_betSize {w f : ℝ} (hw : 0 < w) (hp : 0 < p) (hp1 : p < 1)
    (hwin : 0 < 1 + f) (hlose : 0 < 1 - f) :
    statePricePricing Finset.univ ![p / (1 + f), (1 - p) / (1 - f)] (kellyPayoff 1 1) =
      kellyPrice 1 ↔ f = betSize w (√w * ((p - 1 / 2) / √(p * (1 - p)))) := by
  rw [betSize_sqrt_mul_zScore hw hp hp1]
  constructor
  · intro h
    norm_num [statePricePricing, Fin.sum_univ_two, kellyPayoff, kellyPrice] at h
    field_simp [hwin.ne', hlose.ne'] at h
    have hwealth := kellyGOPWealth_win (p := p) (b := 1) one_ne_zero
    norm_num at hwealth
    linarith only [h, hwealth]
  · rintro rfl
    simpa using kelly_statePrices (b := 1) hp hp1 one_pos 1

/-! ### The Kelly market as a `Market`

The bet is the one-date market of the payoff `![b, -1]` (quoted at `0`, no discounting, date `1`);
the bond is a second asset worth `1` throughout. The numéraire is the money market `e^{0·t} = 1`. -/

open MeasureTheory MathFinLib.Contracts

/-- The physical law of the bet: the winning state `0` has probability `p`, the losing state `1`
probability `1 - p`. -/
noncomputable def kellyLaw (p : ℝ) : Measure (Fin 2) :=
  Measure.ofWeights Finset.univ ![p, 1 - p]

/-- The fair-odds law `q₊ = 1/(b+1)`, `q₋ = b/(b+1)`. -/
noncomputable def kellyFairLaw (b : ℝ) : Measure (Fin 2) :=
  Measure.ofWeights Finset.univ ![1 / (b + 1), b / (b + 1)]

/-- The bet alone: the one-date market (`Market.oneDate`) whose asset is quoted at `0` before the
date `1` and pays `![b, -1]` from then on, at zero rate, under the law `kellyLaw p`. -/
noncomputable def kellyBetMarket (p b : ℝ) : Market Unit (Fin 2) :=
  Market.oneDate (kellyLaw p) (measurable_of_finite ![b, -1]) 0 0 1

/-- **The Kelly market** on the two states: asset `0` is the bond (price `1` at every date), asset
`1` the bet of `kellyBetMarket`, with the money market `1` as numéraire. -/
noncomputable def kellyMarket (p b : ℝ) : Market (Fin 2) (Fin 2) where
  P := (kellyBetMarket p b).P
  𝓕 := (kellyBetMarket p b).𝓕
  asset i t ω := if i = 0 then 1 else (kellyBetMarket p b).asset () t ω
  numeraire := (kellyBetMarket p b).numeraire
  numeraire_pos := (kellyBetMarket p b).numeraire_pos
  asset_adapted i t := by
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte]
      exact stronglyMeasurable_const
    · simp only [hi, ↓reduceIte]
      exact (kellyBetMarket p b).asset_adapted () t
  numeraire_adapted := (kellyBetMarket p b).numeraire_adapted

lemma isProbabilityMeasure_kellyLaw (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (kellyLaw p) :=
  Measure.isProbabilityMeasure_ofWeights (fun i _ ↦ by
    fin_cases i
    · simpa using hp
    · simpa using hp1) (by simp [Fin.sum_univ_two])

lemma kellyLaw_real_singleton (ω : Fin 2) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (kellyLaw p).real {ω} = ![p, 1 - p] ω := by
  fin_cases ω <;> simp [kellyLaw, Measure.real, Measure.ofWeights, Fin.sum_univ_two,
    Measure.dirac_apply', ENNReal.toReal_ofReal, hp, sub_nonneg.mpr hp1]

/-- The terminal asset payoffs of the Kelly market are the columns of `kellyPayoff`. -/
lemma kellyMarket_asset_one (k ω : Fin 2) : (kellyMarket p b).asset k 1 ω = kellyPayoff b k ω := by
  fin_cases k <;> fin_cases ω <;>
    simp [kellyMarket, kellyBetMarket, Market.oneDate, kellyPayoff]

/-- The initial prices of the Kelly market are `kellyPrice`. -/
lemma kellyMarket_asset_zero (k ω : Fin 2) : (kellyMarket p b).asset k 0 ω = kellyPrice k := by
  fin_cases k <;> simp [kellyMarket, kellyBetMarket, Market.oneDate, kellyPrice]

/-- **The Kelly portfolio maximises the expected log-wealth locally on the budget set.** In the
Kelly market (`p ∈ (0, 1)`, `b > 0`), the portfolio with one unit in the bond and the fraction `f*`
on the bet is a local maximum of `θ ↦ ∫ log W(θ) ∂P` on the budget set `{θ | cost θ = 1}`, that is,
of the expected log-growth `kellyGrowth` of the bet. The wealths of the portfolios near it are
positive in both states, and there Kelly's inequality (`kelly_log_le`) bounds the objective by its
value at `θ*`. -/
theorem kelly_isLocalMaxOn (hp : 0 < p) (hp1 : p < 1) (hb : 0 < b) :
    IsLocalMaxOn
      (fun θ : Fin 2 → ℝ ↦ ∫ ω, Real.log (portfolioPayoff (kellyPayoff b) θ ω) ∂(kellyLaw p))
      {θ | portfolioCost kellyPrice θ = 1} ![1, kellyFraction p b] := by
  have hc0 : Continuous fun θ : Fin 2 → ℝ ↦ portfolioPayoff (kellyPayoff b) θ 0 := by
    simp only [kellyPayoff_win]
    fun_prop
  have hc1 : Continuous fun θ : Fin 2 → ℝ ↦ portfolioPayoff (kellyPayoff b) θ 1 := by
    simp only [kellyPayoff_lose]
    fun_prop
  have h0 : 0 < portfolioPayoff (kellyPayoff b) ![1, kellyFraction p b] 0 := by
    simpa [kellyPayoff_win] using kellyWealth_win_pos hp hb
  have h1 : 0 < portfolioPayoff (kellyPayoff b) ![1, kellyFraction p b] 1 := by
    simpa [kellyPayoff_lose] using kellyWealth_lose_pos hp1 hb
  have hev : ∀ᶠ θ in nhds ![1, kellyFraction p b],
      0 < portfolioPayoff (kellyPayoff b) θ 0 ∧ 0 < portfolioPayoff (kellyPayoff b) θ 1 :=
    (hc0.continuousAt.eventually (lt_mem_nhds h0)).and
      (hc1.continuousAt.eventually (lt_mem_nhds h1))
  have hobj (θ : Fin 2 → ℝ) :
      ∫ ω, Real.log (portfolioPayoff (kellyPayoff b) θ ω) ∂(kellyLaw p) =
        p * Real.log (θ 0 + θ 1 * b) + (1 - p) * Real.log (θ 0 - θ 1) := by
    have := isProbabilityMeasure_kellyLaw hp.le hp1.le
    rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two,
      kellyLaw_real_singleton _ hp.le hp1.le, kellyLaw_real_singleton _ hp.le hp1.le,
      kellyPayoff_win, kellyPayoff_lose]
    simp
  unfold IsLocalMaxOn IsMaxFilter
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with θ hpos hmem
  have hθ0 : θ 0 = 1 := by simpa [kellyCost] using hmem
  obtain ⟨hA, hB⟩ := hpos
  rw [kellyPayoff_win, hθ0] at hA
  rw [kellyPayoff_lose, hθ0] at hB
  rw [hobj, hobj, hθ0]
  simpa using kelly_log_le hp hp1 hb hA hB

/-- **The fair-odds law prices the Kelly market.** For `p ∈ (0, 1)` and `b > 0` the law
`q₊ = 1/(b+1)`, `q₋ = b/(b+1)` is equivalent to the physical law and makes the deflated bond and
bet martingales up to the date `1`. -/
theorem kellyFairLaw_isPricingMeasure (hp : 0 < p) (hp1 : p < 1) (hb : 0 < b) :
    (kellyMarket p b).IsPricingMeasure 1 (kellyFairLaw b) := by
  have hpos := kellyWeights_pos hp hp1
  have hqpos : ∀ i, 0 < ![1 / (b + 1), b / (b + 1)] i := fun i ↦ by
    fin_cases i
    · simpa using by positivity
    · simpa using by positivity
  have hprob : IsProbabilityMeasure (kellyFairLaw b) :=
    Measure.isProbabilityMeasure_ofWeights (fun i _ ↦ (hqpos i).le) (by
      simp [Fin.sum_univ_two]
      field_simp
      ring)
  have hQ : (kellyBetMarket p b).IsPricingMeasure 1 (kellyFairLaw b) :=
    Market.isPricingMeasure_oneDate (Measure.ofWeights_absolutelyContinuous_of_pos hpos)
      (Measure.ofWeights_absolutelyContinuous_of_pos hqpos) .of_finite (by
        rw [kellyFairLaw, Measure.integral_ofWeights _ fun i _ ↦ (hqpos i).le]
        simp [Fin.sum_univ_two]
        field_simp
        ring)
  refine Market.IsPricingMeasure.of_isEquivProbMeasure ⟨hprob,
    Measure.ofWeights_absolutelyContinuous_of_pos hpos,
    Measure.ofWeights_absolutelyContinuous_of_pos hqpos⟩ fun i ↦ ?_
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · have e : (fun t ↦ (kellyMarket p b).deflated 0 (min t 1)) = fun _ _ ↦ 1 := by
      funext t ω
      simp [Market.deflated, kellyMarket, kellyBetMarket, Market.oneDate]
    rw [e]
    exact martingale_const _ _ _
  · exact hQ.martingale ()

/-- In the Kelly market the bond and bet payoffs span both states. -/
theorem kellyMarket_isFiniteComplete (hp : 0 < p) (hp1 : p < 1) (hb : 0 < b) :
    (kellyMarket p b).IsFiniteComplete 1 1 kellyPrice := by
  have hPr (ω : Fin 2) : 0 < (kellyMarket p b).P.real {ω} := by
    rw [show (kellyMarket p b).P = kellyLaw p from rfl, kellyLaw_real_singleton ω hp.le hp1.le]
    exact kellyWeights_pos hp hp1 ω
  have hN₀ (ω : Fin 2) : (kellyMarket p b).numeraire 0 ω = 1 := by
    simp [kellyMarket, kellyBetMarket, Market.oneDate]
  refine ⟨hPr, hN₀, kellyMarket_asset_zero, ?_⟩
  intro x hx
  have h0 := hx 0
  have h1 := hx 1
  simp only [kellyMarket_asset_one, Fin.sum_univ_two, kellyPayoff] at h0 h1
  simp at h0 h1
  have : (b + 1) * x 0 = 0 := by linarith
  have hx0 : x 0 = 0 := (mul_eq_zero.mp this).resolve_left (by positivity)
  funext ω
  fin_cases ω
  · simpa using hx0
  · simpa [hx0] using h0

/-- The sign of the Kelly position compares the physical and pricing probabilities of a win.
A long position occurs exactly when the physical probability is higher, and the investor
takes no position exactly when the two probabilities agree. -/
theorem kellyMarket_position_of_isPricingMeasure (hp : 0 < p) (hp1 : p < 1) (hb : 0 < b)
    {Q : Measure (Fin 2)} (hQ : (kellyMarket p b).IsPricingMeasure 1 Q) :
    (kellyFraction p b = 0 ↔ (kellyMarket p b).P.real {0} = Q.real {0}) ∧
      (0 < kellyFraction p b ↔ Q.real {0} < (kellyMarket p b).P.real {0}) := by
  have hQeq := (kellyMarket_isFiniteComplete hp hp1 hb).pricingMeasure_eq hQ
    (kellyFairLaw_isPricingMeasure hp hp1 hb)
  have hfair : (kellyFairLaw b).real {0} = 1 / (b + 1) := by
    have hweight : 0 ≤ b + 1 := by positivity
    simp [kellyFairLaw, Measure.real, Measure.ofWeights, Fin.sum_univ_two,
      Measure.dirac_apply', hweight]
  rw [hQeq, hfair, show (kellyMarket p b).P = kellyLaw p from rfl,
    kellyLaw_real_singleton _ hp.le hp1.le, Matrix.cons_val_zero,
    kellyFraction_eq_zero_iff p hb.ne', kellyFraction_pos_iff p hb]
  have hb1 : 0 < b + 1 := by positivity
  exact ⟨(eq_div_iff hb1.ne').symm, (div_lt_iff₀ hb1).symm⟩

/-- **The Kelly wealth is the numéraire portfolio of the betting market.** In the Kelly market
(`kellyMarket`, a bond and a bet paying odds `b` with win probability `p ∈ (0, 1)`, `b > 0`), let
`W` be the terminal wealth of the portfolio with one unit in the bond and the Kelly fraction
`f* = kellyFraction p b` on the bet. Under the fair-odds pricing measure `kellyFairLaw b`, the
stochastic discount factor is `1 / W` in every state. The physical expectations satisfy
`E_P[S_k(1) / W] = S_k(0)` for the bond (`k = 0`, `E_P[1 / W] = 1`)
and the bet (`k = 1`, `E_P[payoff / W] = 0`, its price). The Kelly portfolio is a local maximum of
the expected log-wealth (`kelly_isLocalMaxOn`), hence stationary
(`Market.foc_of_isLocalMaxOn_log`); the identities are
`IsPricingMeasure.sdf_eq_div_of_logOptimal` and `IsPricingMeasure.integral_div_logOptimal_mul`
for the market. -/
theorem kellyMarket_numeraire_portfolio (hp : 0 < p) (hp1 : p < 1) (hb : 0 < b) :
    (∀ ω, (kellyMarket p b).sdf (kellyFairLaw b) 1 ω =
        1 / portfolioPayoff (kellyPayoff b) ![1, kellyFraction p b] ω) ∧
      ∀ k, ∫ ω, kellyPayoff b k ω / portfolioPayoff (kellyPayoff b) ![1, kellyFraction p b] ω
        ∂(kellyLaw p) = kellyPrice k := by
  have hP : IsProbabilityMeasure (kellyMarket p b).P := isProbabilityMeasure_kellyLaw hp.le hp1.le
  have hA : (fun j ↦ (kellyMarket p b).asset j 1) = kellyPayoff b :=
    funext fun j ↦ funext (kellyMarket_asset_one j)
  have hQ := kellyFairLaw_isPricingMeasure hp hp1 hb
  have hθ : portfolioCost kellyPrice ![1, kellyFraction p b] = 1 := by
    rw [kellyCost]; simp
  have hW (ω : Fin 2) : 0 < portfolioPayoff (kellyPayoff b) ![1, kellyFraction p b] ω := by
    fin_cases ω
    · simpa [kellyPayoff_win] using kellyWealth_win_pos hp hb
    · simpa [kellyPayoff_lose] using kellyWealth_lose_pos hp1 hb
  have hfoc : ∀ d, portfolioCost kellyPrice d = 0 →
      ∑ ω, (kellyMarket p b).P.real {ω} *
        (portfolioPayoff (kellyPayoff b) ![1, kellyFraction p b] ω)⁻¹ *
        portfolioPayoff (kellyPayoff b) d ω = 0 := by
    have hmax : IsLocalMaxOn (fun θ' : Fin 2 → ℝ ↦ ∫ ω,
        Real.log (portfolioPayoff (fun j ↦ (kellyMarket p b).asset j 1) θ' ω) ∂(kellyMarket p b).P)
        {θ' | portfolioCost kellyPrice θ' = 1} ![1, kellyFraction p b] := by
      rw [hA]
      exact kelly_isLocalMaxOn hp hp1 hb
    have h := Market.foc_of_isLocalMaxOn_log hmax hθ (by rw [hA]; exact hW)
    rwa [hA] at h
  have hS := kellyMarket_isFiniteComplete hp hp1 hb
  have h1 := hQ.sdf_eq_div_of_logOptimal hS (w₀ := 1) (θ := ![1, kellyFraction p b])
    hθ one_pos (by rw [hA]; exact hW) (by rw [hA]; exact hfoc)
  have h2 := hQ.integral_div_logOptimal_mul hS (w₀ := 1) (θ := ![1, kellyFraction p b])
    hθ one_pos (by rw [hA]; exact hW) (by rw [hA]; exact hfoc)
  rw [hA] at h1 h2
  refine ⟨fun ω ↦ h1 ω, fun k ↦ ?_⟩
  have h3 := h2 k
  simp only [kellyMarket_asset_one, div_one] at h3
  exact h3

/-- Deflating by the Kelly wealth gives the bet zero expected gain. This is the
bet-price identity of `kellyMarket_numeraire_portfolio` expanded over the two states. -/
theorem kellyNumeraire_isRiskNeutral (hp : 0 < p) (hp1 : p < 1) (hb : 0 < b) :
    p / (1 + kellyFraction p b * b) * b
      + (1 - p) / (1 - kellyFraction p b) * (-1) = 0 := by
  have := isProbabilityMeasure_kellyLaw hp.le hp1.le
  have h := (kellyMarket_numeraire_portfolio hp hp1 hb).2 (1 : Fin 2)
  rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two,
    kellyLaw_real_singleton _ hp.le hp1.le, kellyLaw_real_singleton _ hp.le hp1.le,
    kellyPayoff_win, kellyPayoff_lose] at h
  simp only [kellyPayoff, kellyPrice, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] at h
  linear_combination h

end MathFinLib
