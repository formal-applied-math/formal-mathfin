# The contract atlas: connecting the tree through what is paid — proposal

**Date:** 2026-12-04 · **Status:** decided (§6), in progress
**Measured on:** the ratchet baselines of main at `03074310` (#703), and the declaration index of
2026-12-02 for the per-cell figures (`trunk_reach`, `chain_reach`, `program_tree`).
**Companions:** [`2026-08-16-contracts-tower-design.md`](2026-08-16-contracts-tower-design.md),
[`2026-11-07-one-trunk-design.md`](2026-11-07-one-trunk-design.md),
[`2026-11-08-chain-design.md`](2026-11-08-chain-design.md),
[`../organization.md`](../organization.md)

---

## 0. Summary

The trunk prices `Contract`s, and most of what is disconnected in the tree is a statement about a
formula rather than about the object the formula computes. The 41 price definitions of
`tools/verify/trunk.toml` are all still closed forms, and the market price is proved equal to them.
So the arrows point the wrong way: every theorem that cites the closed form misses the trunk,
and that accounts for all 171 off-trunk price entries. The same pattern, and a dozen shared objects
that were never made nodes, account for most of the 278 entries off the blueprint. Nine moves
follow (§2). The first two turn the arrows around (the object is the definition, the formula a
theorem) and tag the shared objects. The others make `Contracts/` the one catalogue of
instruments, make the static parities a single calculus, and grow the language where the field's
contracts need it (decisions, continuous path functionals). The atlas of 100 contracts (§3) is the
work list. Each row gives what the contract pays, whether the language can write it today, what
the library already proves, the theorems it should hold, and the blueprint node it hangs from. §4
counts what the atlas asks of the language, §5 orders the work and §6 records the decisions.

---

## 1. What the counts say

| count (main `03074310`) | value | what it measures |
|---|---|---|
| `prices_off_trunk` | **41 of 41** | price definitions (`trunk.toml [prices]`) whose definition does not reach the pricing functional. None has been re-founded yet. |
| `price_entries_off_trunk` | 171 | corpus entries whose proof reaches one of those prices but not the trunk |
| `corpus_off_blueprint` | 278 | corpus entries whose citations reach no blueprint node |
| chain reach R3 | 72.9% | finance theorems within three statement hops of the spine |

The weakest cells by R3 (2 December index): dynamic choice 40%, collective risk theory 44%, credit
portfolio risk 47%, exposure 48%, market microstructure 55%, static replication 62%, American
options 64% (the largest cell, 1110 theorems), portfolio choice 65%.

What the off-map and off-trunk lists contain:

* **Rates: 50 off-map entries, the most of any cell.** Bond yield, duration, convexity,
  bootstrapping, clean and dirty price, FRA, swap, annuity, Vasicek, Hull–White and GSR bond
  prices. The node `thm:zero-coupon-bond-price` already proves that the formula is the market
  price (`Rates.bondPortfolioValue_eq_price`). But the formula `zcb` is upstream of that
  theorem, so an entry that cites `zcb` never depends on the node.
* **Black–Scholes and jumps: 119 of the 171 off-trunk entries** reach a Black–Scholes or jump
  price and no anchor. Rates prices account for 34, lattice prices for 12, insurance and markets
  for 6. 47 of the 119 are Greeks by their ids. Each differentiates `bsV`, `bsP`, a digital,
  `bsVGarman` or a Merton price, a formula on ℝ that mentions no market.
  `price_europeanCall_eq_bsV` ties the formula to the price, but nothing downstream goes through
  it. These entries are on the blueprint map (they cite `Phi`, a node) and off the trunk.
* **Payoff lemmas stated on ℝ** are off the map although their content is a contract identity:
  `mf-butterfly-payoff-nonneg`, `mf-bull-call-spread-payoff-le`, `mf-barrier-inout-parity`,
  `mf-chooser-decompose`, `mf-lookback-payoff-ge-vanilla`, `mf-asian-geom-le-arith-two`. Even
  `mf-no-arb-putcall-parity` (put–call parity from no arbitrage) is off the map, and
  `mf-box-spread-identity` is off the trunk.
* **Risk has the same shape.** `gaussianVaR μ σ z` is defined as `μ + σ * z`, and
  `valueAtRisk_of_hasLaw_gaussianReal` proves that the VaR of a Gaussian law equals it. The 16
  off-map entries on Gaussian VaR and CVaR (translation, homogeneity, subadditivity) are proved of
  the formula, so they miss `def:value-at-risk`.

What the 281 off-map entries of the 2 December snapshot depend on (a greedy cover over the
MathFin definitions their proofs reach; each count is of entries not already covered by a row
above it):

| object | entries | where |
|---|---|---|
| `WienerIntegralL2.wienerIntegralLp` | 22 | 16 rates (Vasicek, Hull–White, GSR bond prices) |
| `ItoIntegralL2.natFiltration` | 15 | Brownian calculus |
| `zcb` | 13 | rates |
| `jumpDiffusionLogReturn` | 12 | jumps (the jump-diffusion law; frontier `thm:jump-diffusion-law`) |
| `statePricePricing` | 9 | a trunk anchor, but not a node |
| `gaussianVaR`, `gaussianCVaR` | 16 | risk |
| `BSCallHyp` | 7 | the Black–Scholes hypothesis bundle |
| `crrUpProb`, `crrStep`, `reflectAfter` | 12 | trees |
| `survivalProbability` | 5 | a member of the survival-function duplicate set |
| `beta`, `minPortfolioVarTwo`, `kellyFraction` | 15 | choice |

The twelve largest picks cover 114 entries, and 25 picks cover 158. Another 50 entries reach no
MathFin definition at all: they are lemmas on ℝ (AM–GM, payoff inequalities) and facts about
laws.

One diagnosis covers all of this: **the statement is about the formula, not the object,** or about
an object that is not a node. The cure is one rule, applied wave by wave (M1), and a dozen nodes
(M2).

A second finding. The library writes about 40 instruments as `Contract` or `Payoff` terms, and
21 of them are defined outside `Contracts/Instruments/`, in model or limb files:

* `caplet`, `cap`, `bondPut` (`Models/Rates/Caplet`);
* `payerSwap`, `fixedLeg`, `floatingLeg` (`Models/Rates/DeterministicCurve`);
* `payerSwaption`, `cmsCaplet`, `cmsSwaplet`, `cmsFloorlet` (`Models/Rates/CMSContract`);
* `defaultableZCB` (`Models/Credit/MertonMarket`);
* `cdsAccrualLeg`, `cdsPremiumLegAccrual` and `cdsBuyerAccrual` (`Models/Credit/DefaultTimeAccrual`);
* `trancheLeg` (`Risk/Credit/TrancheLeg`);
* `termInsurance`, `pureEndowment`, `lifeAnnuityFlows` (`Insurance/AnnuityValue`);
* `constantProductPayoff`, `constantMeanPayoff`, `lpPayoff` (`Markets/DeFi/LPContract`, `ConstantMeanLPContract`).

The language helper `Payoff.obsSum` (with `Payoff.eval_obsSum`), which baskets, arithmetic Asians
and realized variance all need, lives in `Models/Rates/CMSContract.lean`. Nobody can read off the
library what it can write.

---

## 2. Nine moves, ranked by what they connect

### M1. Object first: the price is the definition, the closed form a theorem

The rule, for `docs/design.md` beside the junk-value rule: *a closed form is never a definition
of the thing it computes. The object is defined: a `Market.price` of a `Contract`, a
`valueAtRisk` of a law, a derivative of a price. The formula is a theorem about it, and every
property is stated of the object.* `trunk.toml` already says this for prices ("defined as a
price, its closed form a theorem"). It has not been applied to any of the 41.

The canonical market exists: `Market.oneDate` is the market of a law at one date, and
`Market.price_europeanCall_oneDate` prices the call in it. Re-founding `bsV` means
`bsV S K r σ T := (Market.oneDate … (S·exp((r − σ²/2)T + σ√T·Z)) S r T).price γ (europeanCall K T)`
on `(ℝ, gaussianReal 0 1)`, with `bsV_eq` the closed form. Every proof that unfolded `bsV` then
rewrites with `bsV_eq`, and every Greek becomes a derivative of a price.

Waves, cheapest first:

1. **Rates** (deterministic; `price_fixedFlows_deterministicMarket` exists). Re-found `zcb`,
   `bondPriceDisc`, `bondPriceKeyRate`, `cleanPrice`, `dirtyPrice` and `bondForwardPrice` as
   prices of `fixedFlows` in `DeterministicMarket`, and `vasicekBondV` in `VasicekMarket`.
   Duration and convexity become derivatives of the price, as
   `sum_deriv_keyRate_eq_deriv_price` already is. Target: the 34 rates entries off the trunk,
   and 25 of the 50 rates entries off the map (the Wiener integral of M2 takes 16 more).
2. **Black–Scholes and its relatives** (15 prices; with the jumps, 119 off-trunk entries, 47 of
   them Greeks), on `Market.oneDate` with the Gaussian law. `hasDerivAt_value_cdsBuyerAccrual`
   (the CDS CS01 of the December wave) is the model of a sensitivity stated on the price.
3. **Jumps** (6 prices, Merton mixture laws on `Market.oneDate`; `Jumps.market` exists).
4. **Lattices**: `binomialPrice`, `bermudanPrice` and `MathFin.americanPrice` (Binomial)
   defined through `Contracts.Binomial.market` and `Market.americanPrice`.
5. **Insurance**: `lifeAnnuityDue` as the value of `lifeAnnuityFlows`; the premium principles as
   pricing functionals (`Pricing/ConvexPricingFunctional.lean`).
6. **Risk formulas**: the Gaussian VaR and ES entries restated of `valueAtRisk` of a Gaussian law,
   through `valueAtRisk_of_hasLaw_gaussianReal`.

Measured target: `prices_off_trunk` 41 → 0. `price_entries_off_trunk` 171 → 0: an entry reaches a
re-founded price, so it reaches the anchor. `corpus_off_blueprint` falls by about 55: the 39
off-map entries that reach a price (25 rates, 6 jumps, 5 lattice, 4 insurance) and the 16 Gaussian
VaR and CVaR entries.

### M2. Nodes for the shared objects the off-map entries hang on

The rest of the §1 table is objects that several limbs use but no node tags, each with its tie
to the tree already proved or one theorem away. The tree's rule allows a node to join through a
bridge theorem that uses it (`CLAUDE.md`, the program tree):

* the Wiener integral (22 entries), joined to `def:ito-integral-clm` by the integral of a
  deterministic integrand;
* the natural Brownian filtration (15), tied to the filtration of `def:brownian-motion`, or
  replaced by Mathlib's `Filtration.natural` if it is the same object;
* the jump-diffusion law (12), the frontier node `thm:jump-diffusion-law` delivered;
* `statePricePricing` (9), tagged and joined by `Market.price_pay_eq_statePricePricing`;
* the CRR tree's up-probability and step (12), joined to `def:coin-flip-measure`;
* `BSCallHyp` (7), joined to the Black–Scholes market by the theorem that its `Q` prices
  `Market.oneDate`;
* `survivalProbability` (5), retired, its callers moved to `SurvivalModel.survivalFunction`
  (`def:survival-function`), since `trunk.toml` already lists it as a duplicate;
* the CAPM beta, the two-asset minimum variance and the Kelly fraction (15), joined to
  `thm:capm-equilibrium`, `def:portfolio-variance` and `thm:kelly-criterion`.

Measured target: about 105 entries onto the map. With M1 that is about 160 of the 281 of the
snapshot.

### M3. One home for instruments: `Contracts/Instruments` is the catalogue

The 2026-10-28 amendment of the tower spec already says `Instruments/` holds the instruments and
what they pay, with no model. Do it fully:

* Move the instrument definitions listed in §1 into `Contracts/Instruments/` (`Rates.lean`,
  `Credit.lean`, `Insurance.lean`, `Mechanisms.lean`), keeping their pricing theorems where they
  are. Where a definition needs an index type from a model file (a forward-rate or swap-rate
  underlying), that type moves too: under the 2026-10-31 rule an observed rate is an underlying
  tied by a model bundle, so its index carries no model.
* Move `Payoff.obsSum` and `Payoff.eval_obsSum` beside `obsProd` and `obsMax`
  (`Instruments/Options.lean`), or into `Contracts/Core.lean`.
* Add a test to `test_architecture`: every `def … : Contract ι` and `def … : Payoff ι` in
  `MathFin/` lives under `Contracts/`, and every one appears in the atlas (M8). There is one home
  per instrument, and the atlas is complete by construction.

### M4. The parity calculus: equal cash flows, equal prices

Put–call parity is a node (`thm:put-call-parity`). The other static parities are real-valued
lemmas in separate files where they exist at all: the box spread, knock-in plus knock-out,
payer minus receiver swaption, the chooser decomposition, the call as an asset-or-nothing minus a
cash-or-nothing. The corpus entries among them sit off the map or off the trunk (§1). Others have
no statement: cap − floor = swap, the floater at par, CLN = bond − CDS, and
reverse convertible = bond − down-and-in put. One object and one theorem make them a single
calculus:

```lean
/-- Two contracts are equivalent when they have the same present value on every scenario under
every discount curve. -/
def Contract.Equiv (c d : Contract ι) : Prop := ∀ D s, c.pathPV D s = d.pathPV D s

theorem Market.price_congr_equiv (h : c.Equiv d) : M.price Q c = M.price Q d
```

(`c.Equiv d` with fixed-dated contracts, or with cash flows equal after aggregation by date.
`Contract.value_eq_of_pathPV_eq` is the existing seed.) Each parity becomes a `Contract.Equiv`
proof, by `simp` on `pathPV` and a pointwise identity, plus a one-line price corollary that holds
in every market. The new node `thm:static-parity` generalizes `thm:put-call-parity`, and every
row of §3 marked *parity* rests on it.

### M5. Decisions in the language: value nodes and exercise rights

`Contract` has no choice. The American price is `Market.americanPrice` beside the language, and
four objects compute an early-exercise price: `Market.americanPrice`, `MathFin.americanPrice`
(Binomial), `bermudanPrice` (Binomial), and `BlackScholes.AmericanPut.Stopping.canonicalPrice`.
Theorems tie them for the put (`americanPrice_market_europeanPutPayoff`,
`americanPrice_market_europeanPutPayoff_eq_canonicalPrice`), but only the first is the trunk's.
`Contracts.chooser` takes the rate `r`, a model quantity inside a contract, because the choice is
written through parity.
Fifteen rows of §3 need a decision: Bermudans, compound options, callables, convertibles, swing
options, VIX options, CVA.

A choice at a fixed date needs no new syntax when the continuation value is a model-free function of
observed prices. `payerSwaption` already writes the swaption that way: the swap's value at `T₀` is
`1 − P(T₀,Tₙ) − Kδ Σ P(T₀,Tᵢ)` in observed bond prices. The new layer is needed when the
continuation value depends on the model: a call on an equity call, or a Bermudan right with a
later right inside it.

The proposal keeps `Contract` pathwise, since law invariance and M4 depend on its scenario
semantics, and adds a second layer over it. The signature below is a sketch for discussion, not a
design:

```lean
inductive Claim (ι : Type*) where
  | contract (c : Contract ι)
  | valueAt (t : ℝ≥0) (f : List ℝ → Payoff ι) (cs : List (Claim ι))  -- pay at t a payoff of the
                                                                     -- prices at t of cs
  | exercise (s T : ℝ≥0) (g : ℝ≥0 → Payoff ι)                        -- holder's stopping right
  | both (a b : Claim ι) | scale (c : ℝ) (a : Claim ι)
```

The price of a claim in a market is defined by recursion on its depth: `valueAt` through
`Market.priceAt`, and `exercise` through `stoppingValue`. The holder's choice at a fixed date is a
`valueAt` that pays the larger of two prices, the issuer's choice is the same under `scale (-1)`,
and a Bermudan right is a nest of them. So:

* the chooser pays at `t₁` the larger of the prices of a call and a put, and the parity
  decomposition becomes a theorem under deterministic rates;
* the compound option pays at `T₁` the positive part of the price of a call, less `K₁`;
* callable bond = `bond − Bermudan receiver swaption`, a theorem;
* the VIX is a `valueAt` of a log contract;
* `payerSwaption`'s observed-price form becomes a theorem: it equals the `valueAt` paying the
  positive part of the swap's price at `T₀`, in every market whose bundle ties the observed bond
  prices to `priceAt`.

Its theorems: price of a Bermudan claim = the Snell envelope (generalizing
`thm:american-price-snell-envelope` from the tree to every discrete market); the Snell martingale
duality of the December wave (`Probability/Discrete/SnellDuality.lean`) as the dual price;
European ≤ Bermudan ≤ American in every market. `exercise` then unifies the four American prices.
This move reaches the largest and one of the least connected cells.

### M6. Path functionals, observation at the payment date, and integrability at a hitting time

* **Continuous path functionals.** `Payoff.runMax i s t`, `runMin`, `avg` (time average),
  `occupation i A s t` and `qv i s t` (quadratic variation of an observed log-price). Their
  measurability needs path regularity (continuous or càdlàg observations). That is a hypothesis
  on the model, as the integrability of the deflated cash flows already is. The reflection principle
  (`thm:reflection-principle`) and the quadratic variation (`thm:quadratic-variation`) are proved
  and waiting for a contract to be about. Barriers, lookbacks, Asians, Parisian options, variance,
  volatility and gamma swaps, and Black–Cox all need them.
* **Observation at the payment date.** A `payAtHit` amount is observed at fixed dates. GMDB
  guarantees (`max(F_τ, G)` at death), CVA (`V_τ⁺` at default) and rebates paying the asset at the
  hit need the amount read at `τ`: a payoff constructor `Payoff.obsAtPay i`.
* **Integrability at a hitting time.** `Contracts/Adapted.lean` proves measurability and
  integrability for fixed-dated contracts only, and `termInsurance`, `cdsProtectionAtDefault`,
  one-touches and liquidations are written with `payAtHit`. Two cases close it. For a default or
  death indicator the hitting time is the default time itself, a stopping time as soon as the
  indicator is adapted. For a continuous spot path, `isStoppingTime_hittingAfter_of_open`
  (`Probability/Brownian/BrownianMartingale.lean`) is the stopping-time half, stated for open
  sets and ℝ-indexed filtrations, to be read on `ℝ≥0`.

### M7. Positions in the other limbs: the joints the weak cells are missing

Each weak cell lacks the same thing: its position is not a `Contract`.

* **Exposure (48%) and CVA.** The default-loss claim prices observed exposure
  (`thm:cva-is-price`). The remaining connection is to make this exposure the conditional
  market price of an underlying contract, with `EE(t) = 𝔼_Q[(priceAt t c)⁺]` and
  `PFE_α(t)` the quantile of `priceAt t c`.
* **Collective risk (44%).** Reinsurance treaties are options on the aggregate loss: stop-loss is
  a call on `S_N`, excess-of-loss a sum of call spreads on claims. With the aggregate claims of the
  December wave (`Insurance/AggregateClaims.lean`), premiums become prices under a premium
  principle, and the cedant's ruin problem is the retained contract's.
* **Choice and insurance.** Arrow's theorem: for a risk-averse insured and an expected-value
  premium, the optimal indemnity is a deductible `(X − d)⁺`. It joins expected utility
  (`thm:expected-utility-axioms`) to the stop-loss contract, and is a new joint.
* **Dynamic choice (40%).** The martingale method (Cox–Huang; Karatzas–Lehoczky–Shreve): the
  optimal terminal wealth is a claim whose price is the initial wealth, and marginal utility at it
  is a state-price density. The one-period form is proved (`thm:marginal-utility-is-sdf`); its
  continuous-time form, in the Black–Scholes market, is the joint the cell needs.
* **Credit portfolio risk (47%).** The portfolio loss as the loss of a portfolio of
  `defaultableZCB` contracts in the Merton market, so that `oneFactorPD` and `kmvPD` meet in a
  statement about positions.

### M8. The product axis as a view: the contract × family matrix

`organization.md` has questions × families, and §1.3 of the chain design rejected instruments as
the *place* axis (it hides that Black–Scholes, Bachelier, Black-76 and the Vasicek caplet are one
computation). That decision stands. A view is different: **the atlas (§3) as a matrix, rows
contracts, columns families.** A cell is green when a theorem
`(family market).price Q (contract) = …` exists, and a row shows its model-free theorems
(parities, bounds, static replication) across all columns. The matrix is generated from the
declaration index by the statement's shape (`Market.price` or `Contract.value` of a named
`Contract` in a family's market), drawn on the docs site beside the program tree, and backed by
`docs/contracts.toml`, the atlas as data, read the way `taxonomy.toml` is.

What it buys: a reader searching by instrument (how Hull and every desk search) finds the
row, and the row shows that the answer is one computation per family. The empty cells form a
work list ranked by how much of the trunk they reuse.

A second step, only if the view earns it: the valuation cells of `taxonomy.toml` mix families
(Trees, Black–Scholes, Jump models, Volatility models, Interest rates, Credit, Life contingencies,
Static replication, which repeat the family axis) with product cells (American options, The
smile, Forwards). If the matrix works, the valuation cells could become the atlas's product
classes, and the family axis would carry the models.

### M9. What the tables miss

* `trunk.toml` lists no duplicate for the American price. `Market.americanPrice`,
  `MathFin.americanPrice` (Binomial), `bermudanPrice` and `canonicalPrice` are one concept;
  `concept_duplicates` reads 0 because the table does not list them.
* `Contracts.chooser` takes `r`. Under the tower spec's own thesis it should not; M5 removes it.
* `Contracts.forwardStartCall`, `upAndIn` and `geomAsianCall` are written. Their down, out and
  arithmetic siblings are one-line `Contract`s over existing nodes (`obsMax`, `obsSum`,
  `indicatorLt`) that no one has written. That is the cheapest part of §3.

---

## 3. The atlas: 100 contracts

**Notation.** `S_t` underlying, `K` strike, `T` maturity, `x⁺ = max(x, 0)`, `P(t,T)` zero-coupon
price, `L_i` the forward rate fixing for `[T_{i−1}, T_i]` with accrual `δ_i`, `M_T`, `m_T` the
running max and min on `[0,T]`, `τ` a default or death time, `T_x` a lifetime.

**Language status.**
* **W**: written as a `Contract` term (name given).
* **E**: expressible now with the existing constructors.
* **U**: expressible once the reading is an observed underlying tied by a model bundle: log-price,
  FX rate, forward or swap rate, compounding index, return, CPI, aggregate loss, default count,
  realized mortality. This is the 2026-10-31 rule; there is no new syntax, only the bundle.
* **V**: needs a value node (M5: a payoff of prices at a date; fixed-date choice).
* **X**: needs an exercise right over an interval (M5: a stopping time; games; multiple stopping).
* **P**: needs a continuous path functional (M6).
* **A**: needs the amount read at the random payment date (M6).
* **†**: written with `payAtHit`, whose integrability is not yet a theorem (M6).

**Targets** say first what must hold *in every market* (model-free), then the closed forms *in a
family*. **Node** is an existing blueprint label, a frontier label (*f:*), or a proposed new one
(*new:*).

### A. Linear claims and the discount curve

Every target here is model-free: the price is fixed by today's curve and forwards.

| # | Contract | Pays | Lang | In the library | Targets | Node |
|---|---|---|---|---|---|---|
| 1 | Zero-coupon bond | 1 at T | W `.pay T (.const 1)` | `bondPrice`, `zcb` (formula), Vasicek, Hull–White, Ho–Lee and GSR bond prices | `zcb` re-founded as a price (M1); affine bond prices as `Market.price` theorems; CIR | `thm:zero-coupon-bond-price`, *f:* `thm:affine-term-structure`, `thm:cir-bond-loadings` |
| 2 | Fixed-coupon bond and annuity-certain | cδ at tᵢ, and 1 at T | W `fixedFlows` | `price_fixedFlows_deterministicMarket`, `value_fixedFlows_vasicek`, `cleanPrice_eq_dirty_sub_accrued`, `balance_levelPayment` | price = Σ cδP(0,tᵢ) + P(0,T) in every market; duration and convexity as derivatives of the price; a loan balance is the `priceAt` of the remaining flows | `thm:bond-immunization`, `thm:key-rate-market-price` |
| 3 | Floating-rate note | Lᵢδᵢ at Tᵢ, and 1 at Tₙ | U | — | the floater is worth par at every reset date, in every market whose bundle ties `L` to bond prices | *new:* `thm:static-parity` |
| 4 | Forward-rate agreement | δ(L − K) at Tᵢ | U | `fraValue`, `value_payerSwap_one_eq_fraValue` | the FRA is a one-period swap; its fair rate is the forward rate | `thm:forward-measure` |
| 5 | Fixed-for-floating swap | Σ δᵢ(Lᵢ − K) at Tᵢ | W `payerSwap` | `value_payerSwap_eq_zero_iff` | swap = FRN − coupon bond (parity); par rate = (P(0,T₀) − P(0,Tₙ)) / annuity | *new:* `thm:static-parity` |
| 6 | Overnight-indexed swap | (Π(1 + rⱼδⱼ) − 1 − Kδ) at Tᵢ | U | `onEffectiveTime` | the compounded leg is worth P(0,Tᵢ₋₁) − P(0,Tᵢ) in every market (telescoping; no convexity term) | `thm:forward-measure` |
| 7 | Cross-currency swap | domestic leg vs foreign leg converted at X_t | U | — | in a two-currency market the foreign leg is worth X₀ times its foreign value | `def:fx-forward` |
| 8 | Forward with carry (dividends, storage, convenience yield) | S_T − F at T | W `forward` | `value_forward_of_martingale`, `storageForward_from_no_arbitrage`, `schwartzFuturesPrice_eq_integral` | F = S₀e^{(r−q)T} as a market theorem with the carry leg; the Schwartz forward curve | `thm:put-call-parity`, `thm:schwartz-commodity-futures` |
| 9 | FX forward | X_T − F at T | U | `covered_interest_parity`, `market_covered_interest_parity` | covered interest parity in a two-currency market | `def:fx-forward`, `thm:interest-rate-parity` |
| 10 | Futures (daily settlement) | F_{t_k} − F_{t_{k−1}} at each t_k | U | `futuresForwardBasis_gaussian`, `black_futures_formula` | the futures price is a pricing-measure martingale; it equals the forward under deterministic rates; the convexity adjustment | `thm:futures-basis-convergence`, *f:* `thm:futures-forward-convexity` |
| 11 | Total return swap | (Rᵢ − Lᵢ − s)δᵢ at Tᵢ | U | — | the fair spread is 0 when funding is at the numéraire's rate, in every market | *new:* `thm:static-parity` |

### B. European claims on one underlying

The price depends on the law of `S_T` only, and every claim is spanned by calls.

| # | Contract | Pays | Lang | In the library | Targets | Node |
|---|---|---|---|---|---|---|
| 12 | European call | (S_T − K)⁺ | W `europeanCall` | Black–Scholes, binomial (CRR → BS), Bachelier, jump-diffusion, local vol, Carr–Madan, Breeden–Litzenberger, Roper, SVI | the reference row. Missing as `Market.price` theorems: Heston (characteristic function only), CEV, SABR, variance gamma, Kou | `thm:bs-call`, `thm:bachelier-call`, `thm:jump-diffusion-price`, *f:* `thm:cev-call`, `thm:variance-gamma-call`, `thm:kou-jump-diffusion`, `thm:bates-cf` |
| 13 | European put | (K − S_T)⁺ | W `europeanPut` | `value_europeanCall_eq_put_add_forward` | — | `thm:put-call-parity` |
| 14 | Cash-or-nothing digital | 1{S_T > K} | W `digitalCall` | `value_digitalCall`, CRR convergence (`CRRDigital`) | digital = −∂_K call wherever the law has no atom at K; the limit of call spreads | `thm:breeden-litzenberger` |
| 15 | Asset-or-nothing digital | S_T·1{S_T > K} | E | `bs_asset_or_nothing_formula` (formula) | call = AoN − K·CoN (parity); AoN = S₀·Q^S(S_T > K) under the stock numéraire | `thm:change-of-numeraire` |
| 16 | Gap option | (S_T − K₁)·1{S_T > K₂} | E | — | = AoN(K₂) − K₁·CoN(K₂) (parity) | *new:* `thm:static-parity` |
| 17 | Bull and bear spreads | (S_T − K₁)⁺ − (S_T − K₂)⁺ | W `cappedCall` | `value_cappedCall`, `cappedCall_eq_bull_spread` | 0 ≤ price ≤ (K₂ − K₁)P(0,T) in every market | `thm:put-call-parity` |
| 18 | Butterfly | C(K−h) − 2C(K) + C(K+h) | E | `butterfly_payoff_nonneg` (on ℝ) | price ≥ 0 in every market, equivalently call prices are convex in K | `thm:smile-no-arbitrage` |
| 19 | Straddle, strangle, risk reversal | (S−K)⁺ + (K−S)⁺, … | E | `fxRiskReversal` (volatility quotes only) | Black–Scholes vega > 0; the risk reversal as skew | `thm:implied-vol-existence` |
| 20 | Box spread | bull call spread − bull put spread | E | `box_spread_identity` (on ℝ) | = (K₂ − K₁)P(0,T) in every market | *new:* `thm:static-parity` |
| 21 | Power option | (S_T^a − K)⁺ | W `powerCall` | `value_powerCall` | — | `thm:bs-call` |
| 22 | Log contract | log S_T | U | `integral_logContract` (formula) | −2× log contract + a forward replicates variance on continuous paths (Neuberger) | *f:* `thm:model-free-variance` |
| 23 | General European claim | f(S_T) | W `StaticHedge.contract` (piecewise linear) | `value_callPortfolio`, `Payoff.IsPiecewiseLinear.exists_hedge`, `CarrMadanMarket` | Carr–Madan spanning for C² f as a contract identity with a strike integral | `thm:carr-madan`, `thm:market-carr-madan` |
| 24 | Option on a futures (Black-76) | (F_T − K)⁺ | U | `black_futures_formula` | Black-76 as a price in a futures market | `thm:black76-caplet` |

### C. European claims on several underlyings

These need the joint law, a change of numéraire, or a dependence bound.

| # | Contract | Pays | Lang | In the library | Targets | Node |
|---|---|---|---|---|---|---|
| 25 | Exchange option | (S¹_T − S²_T)⁺ | W `exchangeOption` | `value_exchangeOption`, `price_twoAssetMarket` (binomial) | Margrabe through the S²-numéraire | `thm:margrabe`, *f:* `thm:margrabe-numeraire` |
| 26 | Spread option | (S¹_T − S²_T − K)⁺ | E | `kirkSpreadPrice` (approximation), `bachelier_spread_call` (exact) | the Bachelier spread as `Market.price`; Kirk stated as an approximation with its error, not as a price | `thm:bachelier-call` |
| 27 | Basket option | (Σ wᵢSⁱ_T − K)⁺ | E (`obsSum`) | `basketMomentMatchPrice` | comonotonic upper bound Σ wᵢC(Kᵢ) in every market, a joint with dependence | `thm:frechet-hoeffding`, `def:convex-order` |
| 28 | Best-of and worst-of (rainbow) | (max(S¹, S²) − K)⁺ | E | `stulzCallMax` (formula) | Stulz as a price; max(S¹,S²) = S² + (S¹ − S²)⁺ (parity) | *f:* `thm:two-asset-option-formulas` |
| 29 | FX option (Garman–Kohlhagen) | (X_T − K)⁺ | U | `bsVGarman` (formula) | Garman–Kohlhagen as a two-currency price; a call in one currency is a put in the other | `def:fx-forward`, *f:* `thm:siegel-paradox` |
| 30 | Quanto option | (S_T − K)⁺ in domestic, S foreign | U | `quantoOption_eq_blackOnQuantoForward`, `quantoForward` | the quanto call as a price in a two-currency market | `def:fx-forward` |
| 31 | Composite option | (X_T·S_T − K)⁺ | U | — | Black–Scholes with the composite volatility | `def:fx-forward` |

### D. Discretely path-dependent claims

These depend on the law of finitely many observations, and the language writes them today.

| # | Contract | Pays | Lang | In the library | Targets | Node |
|---|---|---|---|---|---|---|
| 32 | Forward-start option | (S_T − αS_{t₁})⁺ | W `forwardStartCall` | `value_forwardStartCall` | — | `thm:forward-start-call` |
| 33 | Cliquet (local caps, global floor) | max(F, Σ min(max(R_k, f), c)) | U (returns) | — | Black–Scholes: a sum of independent forward-start legs | `thm:forward-start-call` |
| 34 | Discrete geometric Asian | ((Π S_{t_k})^{1/n} − K)⁺ | W `geomAsianCall` | `value_geomAsianCall` | — | `thm:bs-call` |
| 35 | Discrete arithmetic Asian (average price and average strike) | (Σ S_{t_k}/n − K)⁺ | E (`obsSum`) | `geomAsianN_bsV_le_arith`, `integral_max_expSum_hasLaw` | geometric ≤ arithmetic in every market; the Rogers–Shi and Thompson bounds | — |
| 36 | Discretely monitored barrier (up or down, in or out) | f·1{max_k S_{t_k} ≥ B}, … | W `upAndIn`; the others E | `price_upAndIn_market`, `knockIn_add_knockOut_eq_vanilla` (on Ω), `bgkDownOutCall` | in + out = vanilla as `Contract.Equiv`; the BGK shift as a limit theorem | `thm:binomial-knock-in-market`, `thm:binomial-barrier-reflection` |
| 37 | Discrete lookback | (max_k S_{t_k} − K)⁺ | E (`obsMax`) | `lookback_payoff_ge_vanilla` (on ℝ) | lookback ≥ vanilla in every market | — |
| 38 | Autocallable note | redemption at the first t_k with S ≥ B, else protection or a put at T | W `autocall` | `value_autocall`, `value_autocallUnit_le` | the Black–Scholes price | — |
| 39 | Barrier reverse convertible | coupon + 1 − (1/K)(K − S_T)⁺·1{min_k S_{t_k} ≤ B} | E | — | = bond − down-and-in put (parity) | *new:* `thm:static-parity` |
| 40 | Target redemption note | coupons until their sum reaches a target, then redemption | E (products of indicators, as the autocall) | — | value bounds; the parity with the capped-coupon note | — |

### E. Continuously path-dependent claims

| # | Contract | Pays | Lang | In the library | Targets | Node |
|---|---|---|---|---|---|---|
| 41 | Continuous single barrier (eight types, rebate) | f(S_T)·1{M_T < B}, … | P | `bboB1`, `ptDownOutCall`, `BarrierReflection` (formulas) | Merton and Reiner–Rubinstein from the reflection principle; in–out parity | `thm:reflection-principle`, *f:* `thm:barrier-lookback-closed-forms` |
| 42 | Double barrier | f(S_T)·1{L < m_T, M_T < U} | P | — | the Kunitomo–Ikeda series | `thm:reflection-principle` |
| 43 | One-touch and no-touch | 1 at τ_B; 1{τ_B > T} at T | one-touch W-able by `payAtHit` †; no-touch P | — | the first-passage law; at zero rates the one-touch is twice the digital | `thm:reflection-principle` |
| 44 | Lookback (floating and fixed strike) | S_T − m_T; (M_T − K)⁺ | P | `lookbackFloatingPrice`, `lookbackFloatingCall_ge_bsV` | Goldman–Sosin–Gatto as prices | *f:* `thm:barrier-lookback-closed-forms` |
| 45 | Continuous arithmetic Asian | ((1/T)∫S_t dt − K)⁺ | P | — | the Rogers–Shi lower bound; Geman–Yor | — |
| 46 | Parisian and occupation-time options | f(S_T)·1{an excursion above B lasts ≥ D}; a function of ∫1{S_t > B}dt | P | — | Chesney–Jeanblanc–Yor; Linetsky step options | — |

### F. Exercise rights and decisions

| # | Contract | Pays | Lang | In the library | Targets | Node |
|---|---|---|---|---|---|---|
| 47 | American put | (K − S_t)⁺ at a chosen t ≤ T | X (today `Market.americanPrice`, beside `Contract`) | `americanPutValue` and its boundary tower, `americanPrice_eq_snellEnvelope`, `price_europeanPut_lt_americanPrice_of_deep_in_the_money`, `SnellDuality` | price = Snell envelope = superhedging price; one object for the four American prices | `thm:american-price-snell-envelope`, *f:* `thm:american-put-superhedging-price` |
| 48 | American call | (S_t − K)⁺ | X | `americanCallPrice_eq_binomialPrice` (binomial) | Merton 1973: no early exercise in every market whose deflated stock is a martingale and whose rate is ≥ 0 (a trunk theorem, not a tree fact) | `def:american-price` |
| 49 | Bermudan option | exercise at t₁ < … < tₙ | V | `bermudanPrice`, `binomialPrice_le_bermudanPrice_le_americanPrice` | European ≤ Bermudan ≤ American in every market; Bermudan → American as the grid refines | `def:snell-envelope` |
| 50 | Perpetual American put | (K − S_τ)⁺, τ < ∞ | X | — | K − S* (S/S*)^{−2r/σ²} | *f:* `thm:perpetual-american` |
| 51 | Chooser | at t₁, the better of a call and a put | W `chooser` (static, takes r); V | `value_chooser`, `chooser_payoff_decompose` | the genuine choice; the static decomposition as a theorem under deterministic rates | `thm:put-call-parity` |
| 52 | Compound option | at T₁, (C(T₁; K₂, T₂) − K₁)⁺ | V | — | Geske (a bivariate normal; needs the bivariate Φ) | `thm:bs-call` |
| 53 | Shout option | lock in S_τ − K at a chosen τ, receive max at T | X | `shoutFloorAtmPut_eq_marketPut` | — | `def:american-price` |
| 54 | Russian option | e^{−ατ}·max_{s≤τ} S_s, perpetual | X, P | — | Shepp–Shiryaev | `def:american-price` |
| 55 | Callable and puttable bonds | coupon bond with an issuer (holder) redemption right | V (issuer by negation) | — | callable = bond − Bermudan receiver swaption (parity); the Snell envelope | *f:* `thm:bermudan-callable-snell` |
| 56 | Convertible bond | the holder converts, the issuer calls | X (game) | — | the Dynkin game value (Kifer); without the call, bond + Bermudan call on the stock | *new:* `def:dynkin-game` |
| 57 | Swing option | n exercise rights, a volume each | X (multiple stopping) | — | the multiple-stopping Snell recursion (Carmona–Touzi) | `def:snell-envelope` |
| 58 | Real option to invest | pay I to receive V_τ at a chosen τ | X | — | the McDonald–Siegel threshold; investment as optimal stopping, a choice joint | `def:american-price` |

### G. Interest-rate derivatives

| # | Contract | Pays | Lang | In the library | Targets | Node |
|---|---|---|---|---|---|---|
| 59 | Caplet and cap | δ(L − K)⁺ at Tᵢ | W `caplet`, `cap` | `value_caplet_black76`, `value_cap_eq_bondPuts`, Jamshidian | — | `thm:black76-caplet` |
| 60 | Floorlet and floor | δ(K − L)⁺ at Tᵢ | E | — | cap − floor = swap (parity) | *new:* `thm:static-parity` |
| 61 | Zero-coupon bond option | (P(T₀,T) − K)⁺ at T₀ | W `bondPut` | `value_bondPut_vasicek`, `value_bondPut_hullWhite`, `value_bondPut_gsr` | — | `thm:forward-measure` |
| 62 | Coupon-bond option | (Σ cᵢP(T₀,Tᵢ) − K)⁺ at T₀ | U | — | Jamshidian's decomposition into bond options in a one-factor model | `thm:forward-measure` |
| 63 | European swaption | annuity × (S_{T₀} − K)⁺ | W `payerSwaption` | `value_payerSwaption_black`, `swaption_payer_receiver_parity` | payer − receiver = forward swap (parity); Black under the annuity measure | `thm:change-of-numeraire` |
| 64 | Bermudan swaption | the right to enter the swap at T₀ < … < Tₙ₋₁ | V | — | the Snell envelope over the exercise dates | *f:* `thm:bermudan-callable-snell` |
| 65 | CMS swaplet, caplet and floorlet | δ(S_CMS − K)⁺ at T_p | W `cmsCaplet`, `cmsSwaplet` | `value_cmsCaplet`, `value_cmsSwaplet_eq` | the convexity adjustment | *f:* `thm:cms-convexity-adjustment` |
| 66 | SOFR and Eurodollar futures | 1 − the compounded rate, marked to market | U | — | futures rate ≥ forward rate in Gaussian short-rate models | *f:* `thm:futures-forward-convexity` |
| 67 | Inflation swaps and caps (zero-coupon, year-on-year) | I_T/I₀ − (1 + K)^T | U | `breakeven_eq`, `yoyConvexity_eq`, `jyVariance`, `JarrowYildirimDynamics` | Jarrow–Yildirim as a market | `thm:forward-measure` |

### H. Volatility and correlation products

| # | Contract | Pays | Lang | In the library | Targets | Node |
|---|---|---|---|---|---|---|
| 68 | Variance swap | (1/T)⟨log S⟩_T − K | P (continuous), U (discrete) | `varianceSwap_fairStrike`, `varianceSwap_log_contribution` | K = (2/T)(rT − 𝔼 log(S_T/S₀)) on continuous paths, by the log contract; the jump bias | `thm:quadratic-variation`, `thm:variance-swap-jump-bias`, *f:* `thm:model-free-variance` |
| 69 | Volatility swap | √RV − K | P | `volSwapFairStrike`, `volSwapFairStrike_lt_sqrt` | K_vol ≤ √K_var in every market (Jensen) | `thm:quadratic-variation` |
| 70 | Gamma swap | (1/T)∫(S_t/S₀)d⟨log S⟩ − K | P | `gammaSwapFairStrike`, `IsPricingMeasure.integral_eq_gammaSwap` | — | `thm:quadratic-variation` |
| 71 | Corridor variance swap and range accrual | ∫1{L < S < U}d⟨log S⟩; Σ 1{L ≤ S_{t_k} ≤ U} | P; range accrual E | — | Carr–Lewis replication | `thm:carr-madan` |
| 72 | VIX index, futures and options | VIX²_T = −(2/τ)𝔼_T[log(S_{T+τ}/F_T)] | V, U | — | VIX² is the fair variance strike on continuous paths; the VIX future ≤ √(forward VIX²) | *f:* `thm:schrodinger-spx-vix` |
| 73 | Correlation swap and dispersion | realized correlation − K | U | — | — | `def:copula` |

### I. Credit, corporate and counterparty claims

| # | Contract | Pays | Lang | In the library | Targets | Node |
|---|---|---|---|---|---|---|
| 74 | Defaultable zero-coupon bond (reduced form) | 1{τ > T}, recovery at τ | E; recovery † | `survivalFromIntensity`, `HazardBootstrap` | spread = ∫λ under independence; the recovery conventions (market value, face value, treasury) | `def:hazard-survival`, `thm:intensity-default-model` |
| 75 | Equity and debt in the Merton model | (V_T − D)⁺; min(V_T, D) | W `defaultableZCB` | `price_defaultableZCB_add_price_europeanCall`, `kmvPD`, `MertonCalibration` | the Merton credit spread | `thm:merton-structural-default`, *f:* `thm:merton-credit-spread` |
| 76 | Black–Cox first-passage bond | default at the first hit of a barrier | P, † | — | Black–Cox from the reflection principle | *f:* `thm:black-cox-default` |
| 77 | Credit default swap | premium leg vs (1 − R) at τ | W `cdsBuyer`, `cdsBuyerAccrual` | `value_cdsBuyer_coxDefaultTime`, `value_cdsBuyerAccrual_eq_zero_iff`, `hasDerivAt_value_cdsBuyerAccrual` (CS01), `cdsFairSpread` | the contract's par spread is λ(1 − R) at a constant hazard with continuous premium (today `cdsFairSpread` is defined as that formula, M1); the CDS–bond basis as a parity | `thm:intensity-default-model` |
| 78 | Credit-linked note | coupon bond paid while τ > t, recovery at τ | E, † | — | CLN = bond − CDS protection (parity) | *new:* `thm:static-parity` |
| 79 | First- and nth-to-default baskets | protection on the n-th default | U (default count) | `firstToDefault_spread_eq_sum_hazards` | first-to-default spread = Σ hazards under independence; copula dependence | *f:* `thm:one-factor-copula-default` |
| 80 | CDO tranche | (L_T − a)⁺ − (L_T − d)⁺ | W `trancheLeg` | `value_trancheLeg`, `tendsto_integral_tranchePayoff_oneFactorLossFraction` | the tranche as a call spread on the loss (parity); the large-pool price | `thm:tranche-leg-price`, `thm:large-portfolio-limit`, *f:* `thm:large-pool-loss` |
| 81 | CVA and DVA of a contract | (1 − R)·D(τ)·(V_τ)⁺·1{τ ≤ T}, V = `priceAt` | V, A | `DefaultLossClaim`, `price_defaultLoss_eq_cva`, `cva`, `dva` | Identify exposure with `Market.priceAt` and derive EE and PFE | `thm:cva-is-price`, `thm:unilateral-cva`, `thm:potential-future-exposure` |
| 82 | Collateralized derivative | cash flows plus the collateral account | E (a numéraire change) | — | the price under the collateral-rate numéraire; FVA as the difference of two numéraires | `thm:change-of-numeraire` |
| 83 | Warrant | (n/(n + m))·(V_T/n − K)⁺ | E | — | Black–Scholes with dilution (Galai–Schneller) | `thm:bs-call` |

### J. Insurance, pensions and risk transfer

| # | Contract | Pays | Lang | In the library | Targets | Node |
|---|---|---|---|---|---|---|
| 84 | Pure endowment | 1{T_x > n} at n | W `pureEndowment` | `value_pureEndowment` | — | `thm:life-insurance-epv` |
| 85 | Term life insurance | 1 at T_x if T_x ≤ n | W `termInsurance` † | `value_termInsurance` | — | `thm:life-insurance-epv` |
| 86 | Whole life and endowment insurance | 1 at T_x; 1 at min(T_x, n) | E † | `wholeLife_add_endowment_eq_annuityDue` (formula) | ä = (1 − A)/d as a contract identity (parity) | *new:* `thm:static-parity` |
| 87 | Life annuity | Σ 1{T_x > k} at k | W `lifeAnnuityFlows` | `value_lifeAnnuityFlows` | the annuity and the CDS premium leg as one contract (O9 of the chain design) | joint "life annuity-due is a contract value" |
| 88 | Deferred annuity and defined-benefit pension | an annuity from the retirement age | E | — | Thiele's equation for the reserve | `thm:thiele-reserve` |
| 89 | Variable annuity guarantees (GMMB, GMDB) | max(F_T, G)·1{T_x > T}; max(F_{T_x}, G) at T_x | GMMB E; GMDB A | — | GMMB = survival × (fund + put) when mortality is independent of the market | `def:survival-function`, `thm:bs-call` |
| 90 | Stop-loss reinsurance | (S_N − d)⁺, S_N the aggregate claims | U | `integral_max_sub_add_of_gap`, `AggregateClaims` | a call on the aggregate loss; the premium principles as prices; the ruin of the retained risk | `thm:premium-is-price`, *f:* `thm:panjer-recursion`, `thm:lundberg-ruin-bound` |
| 91 | Excess-of-loss reinsurance | Σ min((Xᵢ − d)⁺, l) | U | — | a sum of call spreads on the claims | `thm:premium-is-price` |
| 92 | Deductible insurance (Arrow) | indemnity (X − d)⁺ | E | — | Arrow's theorem: the optimal indemnity is a deductible, a joint of choice and insurance | `thm:expected-utility-axioms` |
| 93 | Catastrophe bond | principal·1{L_T ≤ trigger} + coupons | U | — | the price under an Esscher or Wang tilt in an incomplete market | `thm:esscher-premium-is-price` |
| 94 | Longevity swap and q-forward | realized minus fixed mortality | U | — | — | `def:survival-function` |

### K. Market mechanisms

| # | Contract | Pays | Lang | In the library | Targets | Node |
|---|---|---|---|---|---|---|
| 95 | Constant-function LP position (constant product, constant mean) | the pool's value at T | W `constantProductPayoff`, `constantMeanPayoff` | `price_constantProductPayoff_le_hodl`, `price_constantMeanPayoff`, `LossVersusRebalancing` | LVR as the price of the rebalancing loss | `thm:lp-position-price`, `thm:impermanent-loss` |
| 96 | Concentrated-liquidity LP (Uniswap v3) | `lpPayoff L a b T` | W `lpPayoff` | `price_lpPayoff`, `coveredCall_sub_v3PositionValue` | the position as a covered call (parity) | `thm:uniswap-v3-covered-call`, `def:v3-position-value` |
| 97 | Perpetual future | funding flows (F_t − S_t)δ, no maturity | U | — | the no-arbitrage perpetual price under a funding rule (He–Manela–Ross–von Wachter) | `thm:futures-basis-convergence` |
| 98 | Lending deposit (cToken, aToken) | the growth of the exchange-rate index | U | the Compound and Aave modules (formulas) | the exchange rate is a money-market account | *f:* `thm:compound-exchange-rate-bridge` |
| 99 | Over-collateralized loan with liquidation | repayment, or liquidation at the first passage of the health factor | † | `prob_isLiquidatable_eq_kmvPD` | a defaultable bond with first-passage default | `thm:aave-liquidation-kmv`, *f:* `thm:liquidation-first-passage` |
| 100 | Event (prediction-market) contract | 1{A} at T | E | — | price = Q(A); the bound on how far a price can sit from the mean belief (Manski), a choice joint | `def:pricing-measure` |

---

## 4. What the atlas asks of the language

| status | rows | count |
|---|---|---|
| W (written today) | 1, 2, 5, 8, 12, 13, 14, 17, 21, 23, 25, 32, 34, 36, 38, 51, 59, 61, 63, 65, 75, 77, 80, 84, 85, 87, 95, 96 | 28 |
| E (writable now) | 15, 16, 18, 19, 20, 26, 27, 28, 35, 37, 39, 40, 60, 71*, 74, 78, 82, 83, 86, 88, 89*, 92, 100 | 23 |
| U (observed underlying + bundle) | 3, 4, 6, 7, 9, 10, 11, 22, 24, 29, 30, 31, 33, 62, 66, 67, 68*, 72*, 73, 79, 90, 91, 93, 94, 97, 98 | 26 |
| V (value node) | 49, 51, 52, 55, 64, 72, 81 | 7 |
| X (exercise right) | 47, 48, 50, 53, 54, 56, 57, 58 | 8 |
| P (path functional) | 41, 42, 43*, 44, 45, 46, 54, 68, 69, 70, 71, 76 | 12 |
| A (amount at the payment date) | 81, 89* | 2 |
| † (integrability at a hitting time) | 43, 74, 76, 78, 85, 86, 99 | 7 |

`*` marks rows with two statuses (part of the row writable, part not). Read it as: the language
already reaches half the field. Bundles reach another quarter. Decisions (V, X) and path functionals
(P) reach the rest. Of the written rows, only some are priced as `Market.price` in more than one
family. Filling the matrix (M8) is most of the work, and it reuses the trunk at every cell.

---

## 5. Order of work

Each wave lowers a count that exists today, and lands as one integration branch with one CI run.

The counts are measured on the 2 December snapshot. Each entry that reaches a re-founded price
reaches the anchor, so the off-trunk figures are exact for that snapshot.

1. **Wave R, rates on the trunk** (M1 and M2 for rates, M3 for the rates instruments). This is the
   cheapest wave. Re-found the seven rates prices (`zcb`, `bondPriceDisc`, `bondPriceKeyRate`,
   `vasicekBondV`, `cleanPrice`, `dirtyPrice`, `bondForwardPrice`) on `DeterministicMarket` and
   the short-rate markets. Tag the Wiener integral. Move rows 59–65's instruments to
   `Contracts/Instruments/Rates.lean`. Counts: `prices_off_trunk` −7, `price_entries_off_trunk`
   up to −34, `corpus_off_blueprint` about −25 from the prices and −22 from the Wiener integral.
2. **Wave N, the shared nodes** (the rest of M2). The natural filtration, the jump-diffusion law,
   `statePricePricing`, the CRR tree, `BSCallHyp`, `survivalProbability`, and the three choice
   objects. Count: `corpus_off_blueprint` about −80.
3. **Wave P, the parity calculus** (M4). `Contract.Equiv`, `thm:static-parity`, and the parities
   of rows 3, 5, 11, 15, 16, 20, 28, 36, 39, 51, 55, 60, 63, 78, 80, 86 and 96, plus the E rows
   they need written. Counts: the payoff-lemma entries of §1 move onto the map; about 15 new
   `Contract`s.
4. **Wave B, Black–Scholes and jumps on the trunk** (M1). `bsV` and its 14 siblings and the six
   jump prices on `Market.oneDate`; the Greeks as derivatives of prices; then the lattice and
   insurance prices and the Gaussian risk formulas. Counts: `prices_off_trunk` −21 for
   Black–Scholes and jumps (−34 with the lattice, insurance, credit and market prices),
   `price_entries_off_trunk` −119 (−137 with the rest), `corpus_off_blueprint` about −30.
5. **Wave D, decisions** (M5). `Claim`, value nodes, `exercise`; the Snell theorem for Bermudan
   claims in every discrete market; the American duplicates merged (M9). Rows 47–58 and 64.
   Count: the American cell's R3.
6. **Wave Q, path functionals** (M6). Rows 41–46, 68–71 and 76, using the reflection principle
   and quadratic variation that are already proved.
7. **Wave J, the joints of the weak cells** (M7). Exposure and CVA (row 81), reinsurance (90 and
   91), Arrow (92), the martingale method, and credit portfolio positions. Counts: R3 of exposure,
   collective risk, dynamic choice and credit portfolio risk.
8. **The atlas as data and as a view** (M8). `docs/contracts.toml` from §3, the generated matrix
   page, and the architecture test of M3. This can start in parallel with wave R, since it only
   reads.

---

## 6. Decisions

Decided on 2026-12-04 (the maintainer delegated the four choices).

1. **Decisions live in a `Claim` layer over `Contract`.** `Contract` keeps its scenario semantics,
   which law invariance and the parity calculus rest on. Putting `or` and `anytime` in `Contract`
   itself, as Peyton Jones–Eber–Seward do, would give one language, but `pathPV` would stop being
   defined per scenario and M4 would lose its ground.
2. **Prices are re-founded by definition, wave by wave.** The price is the definition and the
   formula a theorem, which is the `trunk.toml` rule. Restating only the downstream entries would
   move them one by one and leave `prices_off_trunk` at 41, the arrows still pointing the wrong
   way. Rates go first (deterministic, cheapest), then Black–Scholes and jumps, whose 72 modules
   that mention `bsV` rewrite with the closed-form theorem.
3. **The valuation cells stay.** The atlas's eleven sections are its product classes, carried by
   `docs/contracts.toml` and drawn as the contract × family matrix. Whether the cells become
   those classes is decided once the matrix page exists and has been read (M8, second step). The
   cells feed the issue labels, the blueprint bot and the site, so the reversible step comes
   first.
4. **The atlas is data.** `docs/contracts.toml` holds the hundred rows. `tools/verify/contract_atlas.py`
   reads it with the declaration index. A test requires every `Contract` definition in `MathFin/`
   to sit in a row or in the list of payoff helpers. The library's other structure is stated once
   and read everywhere, and the atlas follows suit.

Scope of the 100. The list favours breadth across the field and the contracts the textbooks
name. Some rows (TARN, cliquet, swing) are desk products whose theorems are value bounds and
parities rather than landmarks. They are on the list because the language should be able to
write them, not because each needs a blueprint node.

---

## 7. Progress

### 2026-12-04, the first pass

**The atlas as data** (M8, first step). `docs/contracts.toml` holds the hundred rows and the eleven
classes; `python3 -m tools.verify.contract_atlas check` holds them against the library (every name
resolves, every `Contract` or `Payoff` definition sits in a row or the helper list) and
`… matrix <decl-index.json>` draws the contract × family matrix, which the docs site renders as
`contracts.html`. After this pass: W 34, E 20, U 26, V 7, X 8, P 12, A 2, H 7.

**Wave R, begun** (M1). `zeroCouponBond T` (`Contracts/Instruments/FixedIncome.lean`) pays 1 at
`T`. `bondPriceDisc` and `bondPriceKeyRate` are defined as sums of its `Contract.value`s on the
yield's discount curve `(1 + y)^{−⌊u⌋}`, and their sums of discounted cash flows are theorems
(`bondPriceDisc_eq_sum`, `bondPriceKeyRate_eq_sum`); `dirtyPrice` and `cleanPrice` inherit the
foundation. The statements that wrote the bond as `.pay T (.const 1)` (the conditional bond price,
the deterministic and Vasicek bond prices, the FX forward's domestic bond, the static hedge's bond
leg) now name `zeroCouponBond`, so the atlas places them on row 1; `value_pay_const_one` is renamed
`value_zeroCouponBond`. M9: `vasicekBondV` is the variance of the integrated short rate, not a
price; the trunk table lists `vasicekBondPrice` in its place. Not yet re-founded: `zcb` (a
function of a rate and two real dates, where `Contract` dates are `ℝ≥0`, so it waits for the
short-rate market's `priceAt` form, `priceAt_pay_eq_zcb`, to become its definition),
`vasicekBondPrice` and `bondForwardPrice`.

**Wave N** (M2). Nodes for the natural Brownian filtration, the Wiener integral, state-price
pricing, the CRR risk-neutral probability, the Black–Scholes law, the jump-diffusion log-return,
Gaussian VaR and ES, and the Gaussian expected-shortfall theorem. CAPM beta and the Kelly fraction
are not re-tagged: `docs/blueprint_retired.toml` folded them into `thm:capm-equilibrium` and
`thm:kelly-criterion` as waypoints, and that decision stands. Deferred: `survivalProbability`
(tagging it needs an import restructure first; five entries wait on it) and
`minPortfolioVarTwo` (no theorem ties it to the portfolio node yet).

**Wave P** (M4). Static equivalence is a `Setoid` on `Contract` rather than a bare
`Contract.Equiv`: `a ≈ b` reads as the mathematics does, and `Setoid.trans`/`Setoid.symm` chain
parities (the call is the gap call at its own strike, which is an asset-or-nothing call less
digitals). `Contract.value_eq_of_equiv` is the node `thm:static-parity`, `Market.price_eq_of_equiv` its market
form, and put–call parity now proves through it. Written: the asset-or-nothing and gap calls, the
straddle and strangle, the butterfly, the box spread, the up-and-out barrier, the floorlet and the
floor (rows 15, 16, 18, 19, 20, 36, 60). The parities as equivalences: call = put + forward,
call = AoN − K·CoN, gap = AoN − K₁·CoN, box = (K₂ − K₁) bonds, in + out = vanilla,
cap − floor = swaplets; in every model the box needs no hypothesis and the others the
integrability of their legs; the butterfly's price is nonnegative in every market. Five corpus
entries publish them. Left for later waves: the parities of rows 3, 5, 11, 28, 39, 51, 55, 63,
78, 80, 86 and 96, which need U or V rows (an observed rate tied by a bundle, a value node) or a
payment at a hitting time.

**What the pass moved** (the branch's declaration index, #705): the blueprint has 216 proved
nodes and still no islands; corpus entries off the blueprint fell from 278 to 193, prices off the
trunk from 41 to 37, price entries off the trunk from 171 to 158, and the per-mille of finance
theorems beyond three hops of the spine from 271 to 270. The ratchet holds the new baselines.

**Not started.** M3 (one home for instruments), M5–M7, and waves B, D, Q, J.

**A finding for wave B.** `bsV` cannot simply become a market price with the closed form as a
theorem: at `σ = 0` or `T = 0` the closed form divides by `σ√T`, which Lean evaluates to `0`, so
`bsV` there is a junk value and differs from the market price of the call, which at `σ = 0` is
`(S₀ − K e^{−rT})⁺`. Re-founding it by definition changes its value at the degenerate parameters, and
every theorem stated without `0 < σ` and `0 < T` has to be read again. #452 already settles the
direction: `bsCallPrice` is the call's price in the canonical model, total and equal to the payoff
at `τ = 0`, and the closed form becomes `bsCallFormula`, a theorem for `σ, τ > 0`. The wave starts
there, with the list of `bsV` theorems that hold at the degenerate parameters.
