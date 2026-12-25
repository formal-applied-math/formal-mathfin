/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.MartingaleRepresentation
public import MathFinLib.Pricing.ReplicationPricing
public import MathFinLib.Pricing.EquivMartingaleMeasure
public import MathFinLib.Pricing.Market
public import MathFinLib.Pricing.UpperPrice

/-!
# Market completeness: replication, superreplication, and the pricing measure

The finance reading of `MartingaleRepresentation`. On the Brownian filtration `𝓕ᴮ`, with `μ` the
measure under which `B` is a Brownian motion — the model's reference measure, which
`measure_eq_of_pricesGainsAtZero` then shows *is* the pricing measure on `𝓕ᴮ_T` — the
representation theorem says exactly that the market driven by `B` is **complete**: every
square-integrable `𝓕ᴮ_T`-claim is the terminal wealth of a strategy started at the claim's
price `𝔼_μ[H]`. Three consequences are recorded here: replication, the superreplication
duality, and uniqueness of the pricing measure. "The market driven by `B`" is one whose deflated
asset is `B` itself (a Bachelier-type market), so that `μ` is its pricing measure; in a market whose
deflated asset has a drift under `μ`, such as the Black–Scholes market under its physical measure,
`μ` is not a pricing measure and `PricesGainsAtZero` concerns the wrong measure.

## The strategy class

Hedges are the **Itô-integrable predictable** integrands `Lp ℝ 2 (trimMeasureT T)`, the domain
of `itoIntegralCLM` — strictly wider than `ContinuousMarket.SimpleStrategy`. The widening is
forced, not chosen: the hedge the representation theorem returns is a general predictable
process, and a general `L²` claim is not the terminal value of any piecewise-constant holding,
so a completeness statement over simple strategies would have no witnesses. `ContinuousMarket`
is untouched; this file is additive.

## `emm_unique_of_complete` — what is proved and what is hypothesised

The textbook second FTAP ("complete ⟹ the martingale measure is unique") runs: for `A ∈ 𝓕_T`
replicate `1_A`; observe that the replicating **wealth process is a stochastic integral against
the price `S`**, hence a martingale under *every* EMM; read off `Q A = V₀`, a number that does
not depend on `Q`.

The middle step is the load-bearing one, and it is unavailable here. The wealth process built by
martingale representation is an integral against `B`, whereas an EMM `Q` for `S` is a measure
under which `S` — not `B` — is a martingale; `S` and `B` share only a filtration. Nothing in
`IsEMM 𝓕 P S T Q` makes `∫₀ᵀ φ dB` a `Q`-fair game, so the uniqueness statement does **not** follow
from `IsEMM` alone. The missing link in this module is a stochastic integral `∫ φ dS` for this
strategy class. The vector integral of `Probability/Martingales/Semimartingale/VectorIntegral` is
one, and with it completeness is equivalent to uniqueness of the pricing law
(`tfae_sigmaMartingaleLaws`, `Pricing/FTAP/Continuous/CompletenessJumps`). The theorems here do not
use it.

The traded-gains condition is therefore hypothesised, under its own name: `PricesGainsAtZero Q`
says every terminal Itô integral is `Q`-integrable with zero `Q`-mean — a fair game for this
strategy class, and precisely what `∫ φ dS` would deliver from `IsEMM`. Two facts keep that
hypothesis honest rather than convenient. It is *satisfied*: `pricesGainsAtZero_self` shows `μ`
itself is such a measure, so nothing here is vacuous, and it shows it through the second fact, the
Itô integral process being a `μ`-martingale from `0`. And it is *implied by the textbook
condition*: `pricesGainsAtZero_of_gains_martingale` derives it from a gains process that is a
`Q`-martingale started at `0`.

With it the conclusion is sharper than uniqueness. `measure_eq_of_pricesGainsAtZero` shows every
gains-neutral measure dominated by `μ` agrees with `μ` on `𝓕ᴮ_T` — `μ` *is* the pricing measure
— and `emm_unique_of_complete` is the two-measure corollary landed on `IsEMM`.
Both are the argument of `ReplicationPricing.lean`, the one the discrete market's
`IsEMM.measure_eq_of_isCompleteMarket` is also an instance of: replicate the indicator, and every
gains-neutral measure gives the event the initial wealth.
The corollary uses the probability and absolute-continuity fields of `IsEMM`. When the stock
is a version of a Brownian integral plus a constant and its volatility is nonzero almost
everywhere, `martingale_iff_pricesGainsAtZero_of_pricePath` identifies the gains condition
with the stopped stock's martingale property for any probability dominated by `μ`.

## Scope of the completeness and superhedging results

The uniqueness proof here uses Brownian Itô integrals and `PricesGainsAtZero`.
`existsUnique_trim_martingaleLaw_iff_replicating_portfolios` in `BrownianCompleteness`
proves the converse for martingale prices driven by one Brownian motion. The portfolio
value at maturity is an unconditional `L²` sum of terminal gains.
For discrete trading `noArbitrage_and_isCompleteMarket_iff_existsUnique_trim_isEMM`
proves both directions on an arbitrary probability space, with finitely many dates
and a finite-dimensional price process.

For continuous paths `Pricing/FTAP/Continuous/ExtremePricingLaw` characterizes an extreme
equivalent local martingale law by `L¹` density of cash and elementary trades in the
stopped prices. `existsUnique_trim_localMartingaleLaw_iff_boundedReplication` equates
uniqueness on a chosen σ-algebra with NFLVR and exact bounded replication of its bounded
claims. The hedge is a limit of elementary gains with uniform two-sided bounds. Whether
each limit is one integral against the prices (`SemimartingaleIntegral`) is a separate problem.

The Brownian `superReplication_eq_emm_price` follows from representation. Finite-state
duality is `superhedgingPrice_isLUB` in `Risk/Superhedging`. In the continuous admissible
completion, `isLeast_superhedge_sSup` gives the least capital even when no equivalent
local martingale law realizes the supremum.

## Main definitions

* `Replicates`: the strategy `φ ∈ L²(trimMeasureT T)` replicates the claim `H` from initial wealth
  `x` when `x + ∫₀ᵀ φ dB = H` almost everywhere.
* `superReplicationPrice`: the least initial wealth from which some Itô-integrable strategy
  dominates `H` at the horizon.
* `PricesGainsAtZero`: a measure `Q` for which every terminal Itô integral against `B` on `[0, T]`
  is `Q`-integrable with zero `Q`-mean.

## Main results

* `exists_replicating_strategy` — **completeness**: every `L²` `𝓕ᴮ_T`-claim is replicated from
  its price `𝔼_μ[H]`, by a unique hedge.
* `superReplication_eq_emm_price` — superreplication duality: that price is `𝔼_μ[H]`.
* `pricesGainsAtZero_of_trim_eq` transfers zero valuation to a dominated law with the
  same terminal restriction.
* `pricesGainsAtZero_self` — `μ` prices its own traded gains at zero, derived through
  `pricesGainsAtZero_of_gains_martingale` from the Itô integral process (`itoProcess`).
* `pricesGainsAtZero_of_gains_martingale` — the textbook hypothesis implies it.
* `integral_eq_of_pricesGainsAtZero` — every such measure prices every replicable claim at
  `𝔼_μ[H]`.
* `measure_eq_of_pricesGainsAtZero` — and agrees with `μ` on `𝓕ᴮ_T`.
* `emm_unique_of_complete` — **uniqueness of gains-neutral measures from completeness**, stated on
  `IsEMM`: two EMMs that both satisfy `PricesGainsAtZero` agree on `𝓕ᴮ_T`. That hypothesis is not
  derived from `IsEMM` here, so the martingale field of `IsEMM` is not used.
* `Market.IsPricingMeasure.of_pricesGainsAtZero` — on the trunk: in a market on `𝓕ᴮ` for which
  `μ` is a pricing measure up to `T`, so is every measure dominated by `μ` that prices the traded
  gains at zero.
* `Market.superReplicationPrice_eq_price` — in such a market, the superreplication price of a
  contract whose deflated present value is in `L²` and known at `T` is its price `Market.price`
  under every such measure, which is a pricing measure.
* `Market.superPrice_eq_superReplicationPrice` — the upper price over those gains-neutral
  pricing measures is the superreplication price.

## References

* [Y. F. Saporito, *Stochastic Processes*][Saporito], Ch 9
* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], 5.3;
  5.4

## Tags

market completeness, second fundamental theorem of asset pricing, replication, superreplication,
unique pricing measure, Brownian filtration, MSC 91G20, MSC 60H05, JEL G13
-/

@[expose] public section

open MathFinLib.FilteredIto.CommonIntegral (itoIntegralCLMT)
open MathFinLib.FilteredIto.CommonProcessGeneral
  (integral_itoIntegralCLMT itoProcess itoProcessCLM_terminal_eq itoProcessCLM_zero_time
    itoProcess_ae_eq itoProcess_martingale)

open MathFinLib.ItoIntegralL2 (natFiltration)
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT)
namespace MathFinLib

open MeasureTheory ProbabilityTheory
open ItoIntegralL2
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)

/-! ### Replication -/

/-- `φ` **replicates** the claim `H` from initial wealth `x`: the terminal wealth
`x + ∫₀ᵀ φ dB` of the self-financing strategy holding `φ` is `H`, almost everywhere. Reading
the Itô integral as the traded gain fixes the normalisation, and it is the only place this
file leaves `S` behind: the discounted price *is* `B` (a Bachelier-type market), so `φ` counts
units held and `∫₀ᵀ φ dB` is what holding them earns — the general `S` returns only in
`emm_unique_of_complete`, where it is *not* identified with `B`. -/
def Replicates (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t)) (x : ℝ)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))) (H : Ω → ℝ) : Prop :=
  H =ᵐ[μ] fun ω ↦ x + itoIntegralCLMT (hB.isFilteredPreBrownian hBmeas) T φ ω

/-- **The Brownian market is complete.** Every square-integrable `𝓕ᴮ_T`-claim is replicated from
initial wealth `𝔼_μ[H]`, and the hedge is unique. This is the terminal martingale representation
theorem read as a trading statement: the price is the reference expectation because the
integrand it produces has zero mean, and the integrand *is* the hedge. -/
theorem exists_replicating_strategy (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) (T : ℝ≥0) (H : Lp ℝ 2 μ)
    (hHmeas : AEStronglyMeasurable[ItoIntegralL2.natFiltration hBmeas T] (⇑H) μ) :
    ∃! φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)),
      Replicates hB T hBmeas (∫ ω, H ω ∂μ) φ (⇑H) :=
  exists_itoIntegral_representation hB hBmeas hBcont T H hHmeas

/-! ### Superreplication -/

/-- The **superreplication price** of `H`: the least initial wealth from which some
Itô-integrable strategy dominates `H` at the horizon. -/
noncomputable def superReplicationPrice (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (H : Ω → ℝ) : ℝ :=
  sInf {x : ℝ | ∃ φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)),
    H ≤ᵐ[μ] fun ω ↦ x + itoIntegralCLMT (hB.isFilteredPreBrownian hBmeas) T φ ω}

/-- **No superreplication cost undercuts the price.** Integrating `H ≤ x + ∫₀ᵀ φ dB` kills the
Itô integral (`integral_itoIntegralCLM`) and leaves `𝔼_μ[H] ≤ x`. -/
private theorem integral_le_of_superReplicates (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (H : Lp ℝ 2 μ) {x : ℝ} {φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))}
    (hφ : (⇑H) ≤ᵐ[μ] fun ω ↦ x + itoIntegralCLMT (hB.isFilteredPreBrownian hBmeas) T φ ω) :
    ∫ ω, H ω ∂μ ≤ x := by
  have hgain : Integrable (itoIntegralCLMT (hB.isFilteredPreBrownian hBmeas) T φ) μ :=
    (Lp.memLp (itoIntegralCLMT (hB.isFilteredPreBrownian hBmeas) T φ)).integrable one_le_two
  have hdom : Integrable (fun ω ↦ x + itoIntegralCLMT (hB.isFilteredPreBrownian hBmeas) T φ ω) μ :=
    (integrable_const x).add hgain
  have h := integral_mono_ae ((Lp.memLp H).integrable one_le_two) hdom hφ
  rwa [integral_add (integrable_const x) hgain, integral_itoIntegralCLMT, integral_const,
    probReal_univ, one_smul, add_zero] at h

/-- **Superreplication duality in continuous time.** The least initial wealth from which an
Itô-integrable strategy dominates a square-integrable `𝓕ᴮ_T`-claim is exactly its price
`𝔼_μ[H]`. One inequality is that the exact replicating strategy is in particular a
superreplicating one; the other is that every superreplication cost dominates the price. -/
theorem superReplication_eq_emm_price (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) (T : ℝ≥0) (H : Lp ℝ 2 μ)
    (hHmeas : AEStronglyMeasurable[ItoIntegralL2.natFiltration hBmeas T] (⇑H) μ) :
    superReplicationPrice hB T hBmeas (⇑H) = ∫ ω, H ω ∂μ := by
  have hlb (x : ℝ) (hx : ∃ φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)),
      (⇑H) ≤ᵐ[μ] fun ω ↦ x + itoIntegralCLMT (hB.isFilteredPreBrownian hBmeas) T φ ω) : ∫ ω,
        H ω ∂μ ≤ x :=
    integral_le_of_superReplicates hB T hBmeas H hx.choose_spec
  obtain ⟨φ, hφ, -⟩ := exists_replicating_strategy hB hBmeas hBcont T H hHmeas
  have hmem : ∃ ψ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)),
      (⇑H) ≤ᵐ[μ] fun ω ↦ (∫ ω, H ω ∂μ) + itoIntegralCLMT (hB.isFilteredPreBrownian hBmeas) T ψ ω :=
    ⟨φ, Filter.EventuallyEq.le hφ⟩
  exact le_antisymm (csInf_le ⟨_, hlb⟩ hmem) (le_csInf ⟨_, hmem⟩ hlb)

/-! ### The pricing measure -/

/-- `Q` **prices the traded gains at zero**: every terminal Itô integral against `B` on `[0,T]`
is `Q`-integrable with zero `Q`-mean. This is what it means for the strategy class to be a fair
game under `Q`, and it is what a stochastic integral against the price process would deliver
from `IsEMM`. -/
def PricesGainsAtZero (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t)) (Q : Measure Ω) : Prop :=
  ∀ φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)),
    Integrable (itoIntegralCLMT (hB.isFilteredPreBrownian hBmeas) T φ) Q ∧
      ∫ ω, itoIntegralCLMT (hB.isFilteredPreBrownian hBmeas) T φ ω ∂Q = 0

/-- A `Q`-martingale started at `0` has zero mean at every time: condition down to time `0`,
where `integral_condExp` preserves the mean. -/
theorem integral_eq_zero_of_martingale_zero_start {Q : Measure Ω} [IsFiniteMeasure Q]
    {𝓖 : Filtration ℝ≥0 mΩ} {V : ℝ≥0 → Ω → ℝ} (hV : Martingale V 𝓖 Q) (hV0 : V 0 =ᵐ[Q] 0)
    (t : ℝ≥0) : ∫ ω, V t ω ∂Q = 0 := by
  rw [← integral_condExp (𝓖.le 0), integral_congr_ae ((hV.2 0 t zero_le).trans hV0)]
  simp

/-- **The centering hypothesis is the textbook one.** If every integrand's gains *process* is a
`Q`-martingale that starts at `0` and ends at `∫₀ᵀ φ dB`, then `Q` prices the traded gains at
zero. Stated over an abstract family of wealth processes so that it applies to whatever
construction supplies them — in this repo `itoProcessCLM`, in a theory with `∫ φ dS` the
self-financing wealth of the hedge. -/
theorem pricesGainsAtZero_of_gains_martingale (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    {Q : Measure Ω} [IsFiniteMeasure Q]
    {V : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)) → ℝ≥0 → Ω → ℝ}
    (hmart : ∀ φ, Martingale (V φ) (ItoIntegralL2.natFiltration hBmeas) Q)
    (hzero : ∀ φ, V φ 0 =ᵐ[Q] 0)
    (hterm : ∀ φ, V φ T =ᵐ[Q] itoIntegralCLMT (hB.isFilteredPreBrownian hBmeas) T φ) :
    PricesGainsAtZero hB T hBmeas Q := fun φ ↦
  ⟨((hmart φ).integrable T).congr (hterm φ),
    (integral_congr_ae (hterm φ)).symm.trans
      (integral_eq_zero_of_martingale_zero_start (hmart φ) (hzero φ) T)⟩

/-- A probability dominated by `μ` with the same terminal law prices every
Brownian Itô gain at zero. Domination transfers the endpoint identities for
the chosen integral representatives. -/
theorem pricesGainsAtZero_of_trim_eq (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    {Q : Measure Ω} [IsProbabilityMeasure Q] (hQ : Q ≪ μ)
    (he : Q.trim ((natFiltration hBmeas).le T) = μ.trim ((natFiltration hBmeas).le T)) :
    PricesGainsAtZero hB T hBmeas Q := by
  refine pricesGainsAtZero_of_gains_martingale hB T hBmeas
    (V := fun φ t ↦ itoProcess (hB.isFilteredPreBrownian hBmeas) T φ (min t T)) ?_ ?_ ?_
  · exact fun φ ↦ martingale_min_of_trim_eq he.symm
      (martingale_min_of_martingale (itoProcess_martingale (hB.isFilteredPreBrownian hBmeas) T φ) T)
  · intro φ
    rw [min_eq_left zero_le]
    exact hQ.ae_eq ((itoProcess_ae_eq (hB.isFilteredPreBrownian hBmeas) T φ 0).trans
      (by rw [itoProcessCLM_zero_time]; exact Lp.coeFn_zero ℝ 2 μ))
  · intro φ
    rw [min_self]
    exact hQ.ae_eq ((itoProcess_ae_eq (hB.isFilteredPreBrownian hBmeas) T φ T).trans
      (by rw [itoProcessCLM_terminal_eq]))

/-- **The hypothesis has a witness, through the textbook condition**: the reference measure prices
its own traded gains at zero because the gains process of every integrand, the Itô integral
process `itoProcess`, is a `μ`-martingale that starts at `0` and ends at `∫₀ᵀ φ dB`. So
`pricesGainsAtZero_of_gains_martingale` is exhibited with all three hypotheses inhabited. -/
theorem pricesGainsAtZero_self (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t)) :
    PricesGainsAtZero hB T hBmeas μ :=
  pricesGainsAtZero_of_trim_eq hB T hBmeas Measure.AbsolutelyContinuous.rfl rfl

/-- **Every gains-neutral measure prices every claim at the reference expectation.** Completeness
supplies a replicating strategy; the strategy's gains are worth zero under `Q`, so only the
initial wealth `𝔼_μ[H]` survives. -/
theorem integral_eq_of_pricesGainsAtZero (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) (T : ℝ≥0) {Q : Measure Ω}
    [IsProbabilityMeasure Q] (hQ : Q ≪ μ) (hg : PricesGainsAtZero hB T hBmeas Q) (H : Lp ℝ 2 μ)
    (hHmeas : AEStronglyMeasurable[ItoIntegralL2.natFiltration hBmeas T] (⇑H) μ) :
    ∫ ω, H ω ∂Q = ∫ ω, H ω ∂μ := by
  obtain ⟨φ, hφ, -⟩ := exists_replicating_strategy hB hBmeas hBcont T H hHmeas
  exact integral_eq_of_replicates hQ (hg φ).1 (hg φ).2 hφ

/-- **`μ` is the pricing measure.** A probability measure dominated by `μ` that prices the traded
gains at zero agrees with `μ` on the whole of `𝓕ᴮ_T`. This is `measure_eq_of_replicates`
(`ReplicationPricing.lean`, shared with the discrete market) for the class of terminal Itô
integrals, applied to `Q` and to `μ` itself, which prices them at zero (`pricesGainsAtZero_self`);
completeness is the replication of the indicator of every `𝓕ᴮ_T`-event, a bounded `𝓕ᴮ_T`-measurable
claim (`exists_replicating_strategy`). -/
theorem measure_eq_of_pricesGainsAtZero (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) (T : ℝ≥0) {Q : Measure Ω}
    [IsProbabilityMeasure Q] (hQ : Q ≪ μ) (hg : PricesGainsAtZero hB T hBmeas Q) {A : Set Ω}
    (hA : MeasurableSet[ItoIntegralL2.natFiltration hBmeas T] A) :
    Q A = μ A :=
  measure_eq_of_replicates hQ Measure.AbsolutelyContinuous.rfl
    (Gains := Set.range fun φ ↦ (itoIntegralCLMT (hB.isFilteredPreBrownian hBmeas) T φ : Ω → ℝ))
    (by rintro _ ⟨φ, rfl⟩; exact hg φ)
    (by rintro _ ⟨φ, rfl⟩; exact pricesGainsAtZero_self hB T hBmeas φ)
    ((ItoIntegralL2.natFiltration hBmeas).le T)
    (fun A hA ↦ by
      have hmem : MemLp (A.indicator fun _ ↦ (1 : ℝ)) 2 μ :=
        memLp_indicator_const 2 ((ItoIntegralL2.natFiltration hBmeas).le T A hA).nullMeasurableSet
          1 (Or.inr (measure_ne_top μ A))
      obtain ⟨φ, hφ, -⟩ := exists_replicating_strategy hB hBmeas hBcont T
        (hmem.toLp (A.indicator fun _ ↦ (1 : ℝ)))
        ((stronglyMeasurable_const.indicator hA).aestronglyMeasurable.congr
          hmem.coeFn_toLp.symm)
      exact ⟨_, _, ⟨φ, rfl⟩, hmem.coeFn_toLp.symm.trans hφ⟩) hA

/-- **EMM uniqueness from completeness** — the second FTAP in the direction completeness gives.
Two equivalent martingale measures for the discounted price `S` that price the traded gains at
zero agree on `𝓕ᴮ_T`, both being `μ` there. Only `isProb` and `ac` of `IsEMM` are consumed: the
`Q`-martingale property of `S` is what would *supply* `PricesGainsAtZero` in a theory with the
stochastic integral `∫ φ dS`, which is exactly the hypothesis stated here instead. See the
module docstring for why this replaces the `S`-only statement, and for the converse's scope. -/
theorem emm_unique_of_complete (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) (T : ℝ≥0) {S : ℝ≥0 → Ω → ℝ}
    {Q₁ Q₂ : Measure Ω}
    (h₁ : IsEMM (ItoIntegralL2.natFiltration hBmeas) μ S T Q₁)
    (h₂ : IsEMM (ItoIntegralL2.natFiltration hBmeas) μ S T Q₂)
    (hg₁ : PricesGainsAtZero hB T hBmeas Q₁) (hg₂ : PricesGainsAtZero hB T hBmeas Q₂)
    {A : Set Ω} (hA : MeasurableSet[ItoIntegralL2.natFiltration hBmeas T] A) :
    Q₁ A = Q₂ A :=
  have := h₁.isProb
  have := h₂.isProb
  (measure_eq_of_pricesGainsAtZero hB hBmeas hBcont T h₁.ac hg₁ hA).trans
    (measure_eq_of_pricesGainsAtZero hB hBmeas hBcont T h₂.ac hg₂ hA).symm

/-! ### On the trunk: the market's pricing measure and its price -/

open Contracts

/-- The superreplication price sees its claim only up to `μ`-null sets. -/
theorem superReplicationPrice_congr_ae (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t)) {H H' : Ω → ℝ}
    (hHH' : H =ᵐ[μ] H') :
    superReplicationPrice hB T hBmeas H = superReplicationPrice hB T hBmeas H' := by
  simp only [superReplicationPrice]
  congr 1
  ext x
  exact exists_congr fun _ ↦ ⟨hHH'.symm.le.trans, hHH'.le.trans⟩

/-- **A measure that prices the traded gains at zero is a pricing measure** of any market on the
Brownian information `𝓕ᴮ` up to `T` for which `μ` is one: it agrees with `μ` on `𝓕ᴮ_T`
(`measure_eq_of_pricesGainsAtZero`), and a pricing measure up to `T` is one only through its
restriction to `𝓕 T` (`Market.IsPricingMeasure.of_trim_eq`). -/
theorem Market.IsPricingMeasure.of_pricesGainsAtZero (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) {ι : Type*} {M : Market ι Ω} {T : ℝ≥0}
    (h𝓕 : M.𝓕 T = ItoIntegralL2.natFiltration hBmeas T) (hμ : M.IsPricingMeasure T μ)
    {Q : Measure Ω} [IsProbabilityMeasure Q] (hQ : Q ≪ μ) (hg : PricesGainsAtZero hB T hBmeas Q) :
    M.IsPricingMeasure T Q :=
  hμ.of_trim_eq <| @Measure.ext _ (M.𝓕 T) _ _ fun A hA ↦ by
    rw [trim_measurableSet_eq _ hA, trim_measurableSet_eq _ hA]
    exact (measure_eq_of_pricesGainsAtZero hB hBmeas hBcont T hQ hg (h𝓕 ▸ hA)).symm

/-- **The superreplication price of a contract is its price under a pricing measure.** In a
market on the Brownian information `𝓕ᴮ` up to `T` for which `μ` is a pricing measure, every measure
dominated by `μ` that prices the traded gains at zero (`μ` among them, `pricesGainsAtZero_self`) is
a pricing measure (`Market.IsPricingMeasure.of_pricesGainsAtZero`), and under it a contract whose
deflated present value is square-integrable and known at `T` is priced at its superreplication
price. That price is `𝔼_μ` of the deflated payoff (`superReplication_eq_emm_price`), which every
such measure shares (`integral_eq_of_pricesGainsAtZero`); the price is that expectation by
definition. -/
theorem Market.superReplicationPrice_eq_price (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) {ι : Type*} {M : Market ι Ω} {T : ℝ≥0}
    (h𝓕 : M.𝓕 T = ItoIntegralL2.natFiltration hBmeas T) (hμ : M.IsPricingMeasure T μ)
    (c : Contract ι)
    (hc : MemLp (fun ω ↦ c.pathPV (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω)) 2 μ)
    (hcT : AEStronglyMeasurable[ItoIntegralL2.natFiltration hBmeas T]
      (fun ω ↦ c.pathPV (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω)) μ)
    {Q : Measure Ω} [IsProbabilityMeasure Q] (hQ : Q ≪ μ) (hg : PricesGainsAtZero hB T hBmeas Q) :
    M.IsPricingMeasure T Q ∧
      superReplicationPrice hB T hBmeas
          (fun ω ↦ c.pathPV (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω))
        = M.price Q c := by
  refine ⟨Market.IsPricingMeasure.of_pricesGainsAtZero hB hBmeas hBcont h𝓕 hμ hQ hg, ?_⟩
  have hT := hcT.congr hc.coeFn_toLp.symm
  rw [superReplicationPrice_congr_ae hB T hBmeas hc.coeFn_toLp.symm,
    superReplication_eq_emm_price hB hBmeas hBcont T _ hT,
    ← integral_eq_of_pricesGainsAtZero hB hBmeas hBcont T hQ hg _ hT,
    Market.price_contract]
  simp only [Contract.value_eq_integral]
  exact integral_congr_ae (hQ.ae_le hc.coeFn_toLp)

/-- The upper price over the gains-neutral pricing measures is the Brownian superreplication
price. The reference pricing measure belongs to the family. -/
theorem Market.superPrice_eq_superReplicationPrice (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) {ι : Type*} {M : Market ι Ω} {T : ℝ≥0}
    (h𝓕 : M.𝓕 T = ItoIntegralL2.natFiltration hBmeas T) (hμ : M.IsPricingMeasure T μ)
    (c : Contract ι)
    (hc : MemLp (fun ω ↦ c.pathPV (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω)) 2 μ)
    (hcT : AEStronglyMeasurable[ItoIntegralL2.natFiltration hBmeas T]
      (fun ω ↦ c.pathPV (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω)) μ) :
    M.superPrice T c {Q | Q ≪ μ ∧ PricesGainsAtZero hB T hBmeas Q} =
      superReplicationPrice hB T hBmeas
        (fun ω ↦ c.pathPV (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω)) := by
  refine Market.superPrice_eq_of_price_eq
    (A := {Q : Measure Ω | Q ≪ μ ∧ PricesGainsAtZero hB T hBmeas Q}) ?_ ?_
  · exact ⟨μ, hμ, Measure.AbsolutelyContinuous.rfl, pricesGainsAtZero_self hB T hBmeas⟩
  · intro Q hQ
    have hprob := hQ.1.isProb
    exact (Market.superReplicationPrice_eq_price hB hBmeas hBcont h𝓕 hμ c hc hcT
      hQ.2.1 hQ.2.2).2.symm

end MathFinLib
