/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLibExamples.Applications.AmericanPutHedge
public import MathFinLibExamples.Applications.Attainability
public import MathFinLibExamples.Applications.BinomialTree
public import MathFinLibExamples.Applications.BlackScholesCalculus
public import MathFinLibExamples.Applications.BlackScholesMarket
public import MathFinLibExamples.Applications.Bootstrapping
public import MathFinLibExamples.Applications.BrownianBarrier
public import MathFinLibExamples.Applications.BrownianDigital
public import MathFinLibExamples.Applications.CalibratedDigital
public import MathFinLibExamples.Applications.CappedCall
public import MathFinLibExamples.Applications.ChainLadderReserve
public import MathFinLibExamples.Applications.CompleteLogMarket
public import MathFinLibExamples.Applications.ContinuousMarginal
public import MathFinLibExamples.Applications.ContinuousTrading
public import MathFinLibExamples.Applications.CounterpartyRisk
public import MathFinLibExamples.Applications.CreditCorrelation
public import MathFinLibExamples.Applications.DelbaenStress
public import MathFinLibExamples.Applications.DependenceCalibration
public import MathFinLibExamples.Applications.DiscreteDeltaHedge
public import MathFinLibExamples.Applications.DividendStream
public import MathFinLibExamples.Applications.DynamicHedge
public import MathFinLibExamples.Applications.ExponentialIndifference
public import MathFinLibExamples.Applications.FilteredItoGains
public import MathFinLibExamples.Applications.FiniteDynamicLog
public import MathFinLibExamples.Applications.FiniteUtilityMarket
public import MathFinLibExamples.Applications.GaussianExponentialHedge
public import MathFinLibExamples.Applications.GaussianRiskReport
public import MathFinLibExamples.Applications.HJMBondFinancing
public import MathFinLibExamples.Applications.LocalItoEnergy
public import MathFinLibExamples.Applications.MarketValueFinancing
public import MathFinLibExamples.Applications.MinimumVariance
public import MathFinLibExamples.Applications.PayerSwap
public import MathFinLibExamples.Applications.PerpetuityTransversality
public import MathFinLibExamples.Applications.PerpetuityValuation
public import MathFinLibExamples.Applications.PolicyReserve
public import MathFinLibExamples.Applications.Provenance
public import MathFinLibExamples.Applications.PutCallParity
public import MathFinLibExamples.Tour

/-!
# Worked examples

Demonstrations of the library's public API, built by default with `lake build`. Each file imports
only the umbrella `MathFinLib`, as a downstream project would. Nothing in `MathFinLib/`
imports them.
Each application states what the library supplies and what it does not.

* `Tour`: five representative theorems (Black–Scholes delta, minimum variance, Gaussian VaR,
  Kelly, variance swap) restated in a few lines each.
* `Applications.AmericanPutHedge`: least hedging capital for a two-step put with early exercise
  and the value of restricting the exercise dates.
* `Applications.Attainability`: prices a call on a three-state stock and recovers replication of
  every terminal claim after a straddle is listed.
* `Applications.BinomialTree`: a binomial tree checked for no-arbitrage, hedge, put–call parity
  and the Cox–Ross–Rubinstein limit.
* `Applications.BlackScholesCalculus`: compare spot and futures option quotes, compute a synthetic
  forward’s sensitivities and verify its terminal condition.
* `Applications.BlackScholesMarket`: proves call price agreement across pricing laws, absence of
  free lunches with vanishing risk, and bounded digital replication in a Brownian market.
* `Applications.Bootstrapping`: a discount curve solved from par bonds, repricing every input.
* `Applications.BrownianBarrier`: a crossing probability from a local martingale and the
  probability of a digital event under a change of measure.
* `Applications.BrownianDigital`: prices a one-year digital at one half in a Bachelier market and
  obtains a replicating holding from agreement of valuation laws.
* `Applications.CalibratedDigital`: shows how terminal digital quotes lower the superhedging
  capital of a claim that also depends on the initial state, and bounds its exponential
  indifference price.
* `Applications.CappedCall`: a term sheet written in the payoff language and priced in a
  Black–Scholes market, with static bounds.
* `Applications.ChainLadderReserve`: a chain-ladder reserve computed exactly over `ℚ` and
  certified against the real chain ladder.
* `Applications.CompleteLogMarket`: computes the optimal wealth and state-price density of a
  complete two-state market.
* `Applications.ContinuousMarginal`: prices a digital on a uniform terminal stock and
  characterizes its covers in the Fatou closure.
* `Applications.ContinuousTrading`: finance the call hedge with predictable stock and bank
  holdings and compare it with a position in the stock.
* `Applications.CounterpartyRisk`: the effect of coupling default and exposure at the same CDS
  spread, and the effect of collateral on a netting set.
* `Applications.CreditCorrelation`: default probabilities and default correlation in a one-factor
  Gaussian threshold pool.
* `Applications.DelbaenStress`: calculate the capital for a default loss and characterize the
  stress laws that support the risk bound, with continuous and binary scenarios.
* `Applications.DependenceCalibration`: invert a Gaussian calibration, recover the missing
  correlation band, and reject three lognormal quotes that are separately feasible.
* `Applications.DiscreteDeltaHedge`: bounds the expected shortfall of a sold call whose delta
  hedge is rebalanced on a finite grid, and finds a number of dates that keeps it below a stated
  amount.
* `Applications.DividendStream`: a two-year coupon bond valued on the coupon date and after
  maturity.
* `Applications.DynamicHedge`: the least cost of hedging a call contingent on the first move in a
  two-period market with six terminal states.
* `Applications.ExponentialIndifference`: calculates a seller’s price for a digital, compares it
  with stock delivery and checks both limits in risk aversion.
* `Applications.FilteredItoGains`: a tracking error and a gain barrier under more information, and
  a stopped payoff with a random initial state.
* `Applications.FiniteDynamicLog`: rebalances a portfolio and prices cash in units of the optimal
  portfolio at two nodes.
* `Applications.FiniteUtilityMarket`: solves a three-state investment problem with redundant
  stocks, prices a digital under two laws and clears the market for two investors.
* `Applications.GaussianExponentialHedge`: identifies the minimum-entropy martingale law of a
  Gaussian futures market and computes the entropy.
* `Applications.GaussianRiskReport`: VaR, expected shortfall and the diversification benefit of a
  two-position Gaussian book.
* `Applications.HJMBondFinancing`: buy a zero-coupon bond with a bank loan in the zero-volatility
  Ho–Lee model for an arbitrary continuous initial forward curve.
* `Applications.LocalItoEnergy`: expected payoff under a budget for integrated squared exposures
  and a stochastic integral representation when the Itô drift vanishes.
* `Applications.MarketValueFinancing`: compare two positive quotes with the same financing cost
  and identify which has vanishing adjusted continuation.
* `Applications.MinimumVariance`: the minimum-variance split between two assets.
* `Applications.PayerSwap`: a par payer swap valued just before and after settling its first
  coupon.
* `Applications.PerpetuityTransversality`: derives a geometric perpetuity value under two Poisson
  laws with an unbounded likelihood ratio and isolates the constant residual excluded by
  transversality.
* `Applications.PerpetuityValuation`: bound the fraction of value paid within 21 periods and sum
  the payments on both laws of a countable exit model.
* `Applications.PolicyReserve`: the prospective reserve before and after a premium on a two-year
  term insurance policy.
* `Applications.Provenance`: the shared record of where an example's inputs come from and what it
  does not model.
* `Applications.PutCallParity`: put–call parity as a check on a pair of quoted prices.
-/
