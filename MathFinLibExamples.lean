/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLibExamples.Applications.BinomialTree
public import MathFinLibExamples.Applications.BlackScholesCalculus
public import MathFinLibExamples.Applications.BlackScholesMarket
public import MathFinLibExamples.Applications.Bootstrapping
public import MathFinLibExamples.Applications.CappedCall
public import MathFinLibExamples.Applications.ChainLadderReserve
public import MathFinLibExamples.Applications.CreditCorrelation
public import MathFinLibExamples.Applications.DependenceCalibration
public import MathFinLibExamples.Applications.GaussianRiskReport
public import MathFinLibExamples.Applications.MarketValueFinancing
public import MathFinLibExamples.Applications.MinimumVariance
public import MathFinLibExamples.Applications.PerpetuityValuation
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
* `Applications.BinomialTree`: a binomial tree checked for no-arbitrage, hedge, put–call parity
  and the Cox–Ross–Rubinstein limit.
* `Applications.BlackScholesCalculus`: compare spot and futures option quotes, compute a synthetic
  forward’s sensitivities and verify its terminal condition.
* `Applications.BlackScholesMarket`: a concrete Black–Scholes market on Brownian motion, its
  pricing measure and the price of a call.
* `Applications.Bootstrapping`: a discount curve solved from par bonds, repricing every input.
* `Applications.CappedCall`: a term sheet written in the payoff language and priced in a
  Black–Scholes market, with static bounds.
* `Applications.ChainLadderReserve`: a chain-ladder reserve computed exactly over `ℚ` and
  certified against the real chain ladder.
* `Applications.CreditCorrelation`: default probabilities and default correlation in a one-factor
  Gaussian threshold pool.
* `Applications.DependenceCalibration`: invert a Gaussian calibration, recover the missing
  correlation band, and reject three lognormal quotes that are separately feasible.
* `Applications.GaussianRiskReport`: VaR, expected shortfall and the diversification benefit of a
  two-position Gaussian book.
* `Applications.MarketValueFinancing`: compare two positive quotes with the same financing cost
  and identify which has vanishing adjusted continuation.
* `Applications.MinimumVariance`: the minimum-variance split between two assets.
* `Applications.PerpetuityValuation`: bound the fraction of value paid within 21 periods and sum
  the payments on both laws of a countable exit model.
* `Applications.Provenance`: the shared record of where an example's inputs come from and what it
  does not model.
* `Applications.PutCallParity`: put–call parity as a check on a pair of quoted prices.
-/
