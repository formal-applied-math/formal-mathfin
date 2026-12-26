/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLibExamples.Applications.AmericanPutHedge
public import MathFinLibExamples.Applications.AmericanPutOnTree
public import MathFinLibExamples.Applications.Attainability
public import MathFinLibExamples.Applications.BarrierAtStrike
public import MathFinLibExamples.Applications.BasketSurface
public import MathFinLibExamples.Applications.BinaryPayoffMartingale
public import MathFinLibExamples.Applications.BinomialTree
public import MathFinLibExamples.Applications.BlackScholesCalculus
public import MathFinLibExamples.Applications.BlackScholesMarket
public import MathFinLibExamples.Applications.BlockTradeExecution
public import MathFinLibExamples.Applications.Bootstrapping
public import MathFinLibExamples.Applications.BrownianBarrier
public import MathFinLibExamples.Applications.BrownianDigital
public import MathFinLibExamples.Applications.CalibratedDigital
public import MathFinLibExamples.Applications.CallUpperPrice
public import MathFinLibExamples.Applications.CappedCall
public import MathFinLibExamples.Applications.CappedDividends
public import MathFinLibExamples.Applications.CashOrPhysicalSettlement
public import MathFinLibExamples.Applications.CashToHoldAShare
public import MathFinLibExamples.Applications.ChainLadderReserve
public import MathFinLibExamples.Applications.ClaimWithoutVariance
public import MathFinLibExamples.Applications.ClaimsPooling
public import MathFinLibExamples.Applications.CollaredIndexNote
public import MathFinLibExamples.Applications.CompleteLogMarket
public import MathFinLibExamples.Applications.ContinuousMarginal
public import MathFinLibExamples.Applications.ContinuousTrading
public import MathFinLibExamples.Applications.ConvertibleForcedConversion
public import MathFinLibExamples.Applications.CorrelatedProductGain
public import MathFinLibExamples.Applications.CounterpartyRisk
public import MathFinLibExamples.Applications.CrashRiskDrift
public import MathFinLibExamples.Applications.CreditCorrelation
public import MathFinLibExamples.Applications.DefaultSwap
public import MathFinLibExamples.Applications.DefaultSwapGain
public import MathFinLibExamples.Applications.DefaultableBondCIR
public import MathFinLibExamples.Applications.DelbaenStress
public import MathFinLibExamples.Applications.DeltaHedgeJumps
public import MathFinLibExamples.Applications.DeltaWeight
public import MathFinLibExamples.Applications.DependenceCalibration
public import MathFinLibExamples.Applications.DiscountedBrownianReward
public import MathFinLibExamples.Applications.DiscreteDeltaHedge
public import MathFinLibExamples.Applications.DividendStream
public import MathFinLibExamples.Applications.DividendWait
public import MathFinLibExamples.Applications.DriftSampleSize
public import MathFinLibExamples.Applications.DynamicHedge
public import MathFinLibExamples.Applications.EarningsGap
public import MathFinLibExamples.Applications.EarlyExercisePremium
public import MathFinLibExamples.Applications.EquationOnlyCall
public import MathFinLibExamples.Applications.ExerciseBoundaryInterpolation
public import MathFinLibExamples.Applications.ExitValuation
public import MathFinLibExamples.Applications.ExponentialClaimsRuin
public import MathFinLibExamples.Applications.ExponentialIndifference
public import MathFinLibExamples.Applications.FadingWingSurface
public import MathFinLibExamples.Applications.FairCoin
public import MathFinLibExamples.Applications.FarStrikeDigital
public import MathFinLibExamples.Applications.FilteredItoGains
public import MathFinLibExamples.Applications.FinancedContinuation
public import MathFinLibExamples.Applications.FiniteDynamicLog
public import MathFinLibExamples.Applications.FiniteUtilityMarket
public import MathFinLibExamples.Applications.ForcingShiftSpread
public import MathFinLibExamples.Applications.FlooredRate
public import MathFinLibExamples.Applications.ForeignRateParity
public import MathFinLibExamples.Applications.ForwardStartBounds
public import MathFinLibExamples.Applications.FundedDividendHedge
public import MathFinLibExamples.Applications.GarchDiffusion
public import MathFinLibExamples.Applications.GaussianExponentialHedge
public import MathFinLibExamples.Applications.GaussianRiskReport
public import MathFinLibExamples.Applications.HJMBondFinancing
public import MathFinLibExamples.Applications.HeavyTailedClaims
public import MathFinLibExamples.Applications.HedgedShortfallCapital
public import MathFinLibExamples.Applications.HestonTwoDesks
public import MathFinLibExamples.Applications.ImpermanentLoss
public import MathFinLibExamples.Applications.InformationLeak
public import MathFinLibExamples.Applications.InsiderLiquidity
public import MathFinLibExamples.Applications.InstalmentCall
public import MathFinLibExamples.Applications.JointDefaultClayton
public import MathFinLibExamples.Applications.JointDefaultGaussian
public import MathFinLibExamples.Applications.JointDefaultStudentT
public import MathFinLibExamples.Applications.JumpGains
public import MathFinLibExamples.Applications.JumpRiskHedge
public import MathFinLibExamples.Applications.LeastFavourablePrice
public import MathFinLibExamples.Applications.NoiseSpectrum
public import MathFinLibExamples.Applications.PositionLimit
public import MathFinLibExamples.Applications.PortfolioInsurance
public import MathFinLibExamples.Applications.LargestLoss
public import MathFinLibExamples.Applications.LeveragedCrash
public import MathFinLibExamples.Applications.LocalItoEnergy
public import MathFinLibExamples.Applications.LocalVolBand
public import MathFinLibExamples.Applications.MarketValueFinancing
public import MathFinLibExamples.Applications.MinimumVariance
public import MathFinLibExamples.Applications.NumeraireChange
public import MathFinLibExamples.Applications.OneIntoFourSwaption
public import MathFinLibExamples.Applications.OneTouchOnTree
public import MathFinLibExamples.Applications.OrderFlow
public import MathFinLibExamples.Applications.PathwiseDelta
public import MathFinLibExamples.Applications.PayerSwap
public import MathFinLibExamples.Applications.PerpetuityTransversality
public import MathFinLibExamples.Applications.PerpetuityValuation
public import MathFinLibExamples.Applications.PerpetualPowerStream
public import MathFinLibExamples.Applications.PolicyReserve
public import MathFinLibExamples.Applications.PriceLevelTarget
public import MathFinLibExamples.Applications.Provenance
public import MathFinLibExamples.Applications.PutCallParity
public import MathFinLibExamples.Applications.PutPricingEquation
public import MathFinLibExamples.Applications.PutUnderAllMartingaleLaws
public import MathFinLibExamples.Applications.RiskMeasureFreeHedge
public import MathFinLibExamples.Applications.RoughHestonLimit
public import MathFinLibExamples.Applications.RuinCapital
public import MathFinLibExamples.Applications.SemimartingaleGains
public import MathFinLibExamples.Applications.ShadowRateBond
public import MathFinLibExamples.Applications.SharedNoiseWeights
public import MathFinLibExamples.Applications.ShortSaleBan
public import MathFinLibExamples.Applications.SmileView
public import MathFinLibExamples.Applications.SpreadFromCovariance
public import MathFinLibExamples.Applications.SquareRootAbsorption
public import MathFinLibExamples.Applications.SquareRootStop
public import MathFinLibExamples.Applications.SquareRootTransition
public import MathFinLibExamples.Applications.StochasticVolatilityJumpDrift
public import MathFinLibExamples.Applications.StableStraddleBound
public import MathFinLibExamples.Applications.StopLossStartGain
public import MathFinLibExamples.Applications.StopLossTarget
public import MathFinLibExamples.Applications.SwitchingPosition
public import MathFinLibExamples.Applications.ThreeAuctionInsider
public import MathFinLibExamples.Applications.ThreeNumerairesCall
public import MathFinLibExamples.Applications.TiedScenarios
public import MathFinLibExamples.Applications.TwoDeskWorstCase
public import MathFinLibExamples.Applications.TwoDriverHedge
public import MathFinLibExamples.Applications.TwoEngines
public import MathFinLibExamples.Applications.TwoInterestRates
public import MathFinLibExamples.Applications.TwoInvestorCAPM
public import MathFinLibExamples.Applications.TwoLoanCapital
public import MathFinLibExamples.Applications.TwoRateScenarios
public import MathFinLibExamples.Applications.TypicalPoolLoss
public import MathFinLibExamples.Applications.UnboundedAttainability
public import MathFinLibExamples.Applications.UsdJpyAtTheMoney
public import MathFinLibExamples.Applications.VShapedSmile
public import MathFinLibExamples.Applications.RaisedSmile
public import MathFinLibExamples.Applications.VannaVolgaWings
public import MathFinLibExamples.Applications.VarianceSwapCrash
public import MathFinLibExamples.Applications.UnmodelledSignal
public import MathFinLibExamples.Applications.WorstCaseVolatility
public import MathFinLibExamples.Applications.WrongFraction
public import MathFinLibExamples.Applications.WrittenDownBond
public import MathFinLibExamples.Applications.AccumulatingPayouts
public import MathFinLibExamples.Applications.CheapestSuperhedge
public import MathFinLibExamples.Applications.CoveredCallFinancing
public import MathFinLibExamples.Applications.CrashInsurance
public import MathFinLibExamples.Applications.CreditLineTarget
public import MathFinLibExamples.Applications.DefaultCompensator
public import MathFinLibExamples.Applications.DriftAndNoise
public import MathFinLibExamples.Applications.GridTimeSteps
public import MathFinLibExamples.Applications.GrowthBenchmark
public import MathFinLibExamples.Applications.LimitsOfPortfolios
public import MathFinLibExamples.Applications.MarketComparison
public import MathFinLibExamples.Applications.ModelErrorHedge
public import MathFinLibExamples.Applications.OutageNews
public import MathFinLibExamples.Applications.QuotedClaim
public import MathFinLibExamples.Applications.SameTargetSameWealth
public import MathFinLibExamples.Applications.TwoFunds
public import MathFinLibExamples.Applications.TickPriceEsscher
public import MathFinLibExamples.Applications.TwoModels
public import MathFinLibExamples.Applications.UnlistedClaim
public import MathFinLibExamples.Applications.VarianceBudget
public import MathFinLibExamples.Applications.RegimeAlarm
public import MathFinLibExamples.Applications.VolatilitySampleBias
public import MathFinLibExamples.Applications.VolatilityMisspecification
public import MathFinLibExamples.Tour
public import MathFinLibExamples.Applications.LogReturnWithJumps
public import MathFinLibExamples.Applications.MeasureChangeTest
public import MathFinLibExamples.Applications.MergedClaims
public import MathFinLibExamples.Applications.PerfectCorrelationVaR
public import MathFinLibExamples.Applications.PriceWithoutMean
public import MathFinLibExamples.Applications.RecursiveUtility
public import MathFinLibExamples.Applications.RepairedCallQuotes
public import MathFinLibExamples.Applications.SquareFromGainsAndVariance
public import MathFinLibExamples.Applications.TenDayValueAtRisk
public import MathFinLibExamples.Applications.UnboundedPriceOfRisk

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
* `Applications.AmericanPutOnTree`: the value of early exercise of a put read from a fine
  Cox–Ross–Rubinstein tree is positive and hardly more than the interest on the strike.
* `Applications.Attainability`: prices a call on a three-state stock and recovers replication of
  every terminal claim after a straddle is listed.
* `Applications.BarrierAtStrike`: a knock-out call with the barrier at the strike and a dividend yield
  equal to the rate: its price at every volatility, and what a shorter monitoring window adds.
* `Applications.BinaryPayoffMartingale`: the price process of a claim that pays 1 or -1 with
  probability one half each has at most the mean exposure `√(2/π)` to its Brownian motion.
* `Applications.BinomialTree`: a binomial tree checked for no-arbitrage, hedge, put–call parity
  and the Cox–Ross–Rubinstein limit.
* `Applications.BlackScholesCalculus`: compare spot and futures option quotes, compute a synthetic
  forward’s sensitivities and verify its terminal condition.
* `Applications.BlackScholesMarket`: proves call price agreement across pricing laws, absence of
  free lunches with vanishing risk, and bounded digital replication in a Brownian market.
* `Applications.BlockTradeExecution`: selling a block under permanent linear price impact. For a
  price with no drift, every bounded adapted schedule, blocks included, has the same expected
  proceeds; the variance is the inventory squared against the variance rate of the price.
* `Applications.Bootstrapping`: a discount curve solved from par bonds, repricing every input.
* `Applications.BrownianBarrier`: a crossing probability from a local martingale and the
  probability of a digital event under a change of measure.
* `Applications.BrownianDigital`: prices a one-year digital at one half in a Bachelier market and
  obtains a replicating holding from agreement of valuation laws.
* `Applications.CalibratedDigital`: shows how terminal digital quotes lower the superhedging
  capital of a claim that also depends on the initial state, and bounds its exponential
  indifference price.
* `Applications.CallUpperPrice`: a lognormal stock traded at two dates only, where no bound on the
  call price is better than the stock price, and the squared stock has no superhedge. A seller at
  that price holds one share and keeps the smaller of stock and strike.
* `Applications.CappedCall`: a term sheet written in the payoff language and priced in a
  Black–Scholes market, with static bounds.
* `Applications.CappedDividends`: a firm that may pay dividends at a capped rate and is closed when
  its surplus is used up. If the cap is small compared with the risk, the full rate is the best
  policy; with a large cap a smaller rate can be worth more.
* `Applications.CashOrPhysicalSettlement`: a two-year swaption on a coin, ordered against cash
  settlement by sufficient conditions on the yield of the last bond.
* `Applications.CashToHoldAShare`: with a constant ask and bid price, buying one share and keeping
  it needs exactly the spread in cash.
* `Applications.ChainLadderReserve`: a chain-ladder reserve computed exactly over `ℚ` and
  certified against the real chain ladder.
* `Applications.ClaimWithoutVariance`: a claim on a Black–Scholes stock whose payoff has a mean but no
  variance. A self-financing portfolio whose value is a martingale costs `√2` and delivers it.
* `Applications.ClaimsPooling`: two independent books of insurance claims pooled into one, and the
  reserve per book whose Chebyshev bound the pooling halves.
* `Applications.CollaredIndexNote`: a floored and capped index note compiles to bonds and a call
  spread, with model-free price limits under a pricing measure.
* `Applications.CompleteLogMarket`: computes the optimal wealth of a complete two-state market and
  evaluates its Kelly state-price density. The covariance of the bet with that density offsets its
  positive mean.
* `Applications.ContinuousMarginal`: the digital quotes of a uniform terminal stock fix the price
  of a call, and the covers of that call in the Fatou closure start at the same amount.
* `Applications.ContinuousTrading`: finance the call hedge with predictable stock and bank
  holdings and compare it with a position in the stock.
* `Applications.ConvertibleForcedConversion`: a convertible bond whose shares are worth its call
  price before maturity is worth exactly the shares, and the issuer should call it at once. On a
  two-step tree the bond is worth 90, against 102 with a call price out of reach, so the issuer's
  call is worth 12.
* `Applications.CorrelatedProductGain`: the expected price in reais of a barrel of oil when the oil
  price and the exchange rate are correlated: 396 in a year, not today's 400.
* `Applications.CounterpartyRisk`: the effect of coupling default and exposure at the same CDS
  spread, and the effect of collateral on a netting set.
* `Applications.CrashRiskDrift`: the martingale drift that a 20% crash at Poisson times forces on
  a constructed jump-diffusion, parity there, and the forward error of keeping the Black-Scholes
  drift.
* `Applications.CreditCorrelation`: default probabilities and default correlation in a one-factor
  Gaussian threshold pool.
* `Applications.DefaultSwap`: the premium of a credit default swap bounds the probability of a
  default, for a loss known only up to an interval, and the seller of default cover has a hedge.
* `Applications.DefaultSwapGain`: at a constant hazard rate, with no recovery and no interest,
  protection pays 1 at the first default and nothing after it. The gain at the fair premium has mean
  zero, and its variance is the probability of a default before the maturity.
* `Applications.DefaultableBondCIR`: the value and the credit spread of a corporate zero-coupon bond
  whose issuer defaults with a square-root intensity, in closed form from a Brownian motion alone.
* `Applications.DelbaenStress`: calculate the capital for a default loss and characterize the
  stress laws that support the risk bound, with continuous and binary scenarios. A rule with a
  deducted scenario is convex and not coherent, and its least penalty is below the one it was built
  from. A rule given by a formula gets its stress laws from the convex representation.
* `Applications.DependenceCalibration`: invert a Gaussian calibration, recover the missing
  correlation band, and reject three lognormal quotes that are separately feasible.
* `Applications.DiscountedBrownianReward`: shows that the bounded viscosity solution of the
  stationary equation of a discounted Brownian reward is unique, is explicit and is its value.
* `Applications.DiscreteDeltaHedge`: bounds the expected shortfall of a sold call whose delta
  hedge is rebalanced on a finite grid, and finds a number of dates that keeps it below a stated
  amount.
* `Applications.DividendStream`: a two-year coupon bond valued on the coupon date and after
  maturity.
* `Applications.DividendWait`: two insurers on the boundary of the region in which one of them pays a
  dividend at once; on a piece of it every optimal strategy pays nothing for a positive time.
* `Applications.DriftSampleSize`: shows that sampling a Brownian log price more often does not
  sharpen its drift estimate and that 800 years at 20% volatility put it within 0.02 with
  probability 95%.
* `Applications.DynamicHedge`: the least cost of hedging a call contingent on the first move in a
  two-period market with six terminal states.
* `Applications.EarningsGap`: a stock that follows a local volatility equation and opens at one of
  two levels after its earnings; the value of a path-dependent claim is the sum of the two runs,
  each on the event that its level is the open.
* `Applications.InformationLeak`: two models with almost the same prices, one of which announces
  the next move, stay apart in adapted Wasserstein distance.
* `Applications.LeastFavourablePrice`: with a positive bid at date 0 and nonnegative
  holdings, a logarithmic investor's value with transaction costs is the least frictionless value
  over the prices between bid and ask.
* `Applications.TwoEngines`: a book on one stock with a local volatility function, priced by an
  equity engine with one driver and by a hybrid engine whose stock is correlated with a volatility
  factor; the two prices are equal for every correlation, by uniqueness in law.
* `Applications.FlooredRate`: a short rate that a central bank keeps from falling below zero, by the
  equation reflected at zero: no bond costs more than its face value.
* `Applications.HestonTwoDesks`: two desks that build the Heston model with the same parameters on
  different probability spaces quote the same price for every contract that pays at fixed dates and
  reads the asset only.
* `Applications.ShadowRateBond`: Black's model, in which the short rate is a shadow rate cut off at
  zero; the zero-coupon bond at a later date is one function of the time to maturity and of the
  shadow rate on that date, whatever the path was, and it is continuous in the shadow rate.

* `Applications.EarlyExercisePremium`: bounds what the European formula misses of an American put by
  the interest on the strike, at every spot and volatility.
* `Applications.EquationOnlyCall`: a stock given only by the equation `dX = rX dt + σX dB` stays
  positive and its call has the Black–Scholes value, however the solution was built.
* `Applications.ExerciseBoundaryInterpolation`: the American put exercise boundary lies strictly
  below its chord from expiry, which bounds its level at other expiries from the one-year level.
* `Applications.ExitValuation`: a firm that exits at a random date: discounting forecasts at the
  subjective rate gives half of its value, and the risk-neutral payments give all of it.
* `Applications.ExponentialIndifference`: calculates a seller’s price for a digital, identifies the
  optimal wealth and the pricing law attaining the dual, compares it with stock delivery and checks
  both limits in risk aversion.
* `Applications.FadingWingSurface`: for a wing premium c ≥ 0 that fades with maturity, the
  total-variance surface is free of calendar arbitrage exactly when c ≤ 1/25.
* `Applications.FairCoin`: the two-state law of probability one half each, and the one-stock market
  on it, that several examples share.
* `Applications.FilteredItoGains`: a tracking error and a gain barrier under more information, and
  a stopped payoff with a random initial state.
* `Applications.FinancedContinuation`: a firm with debt at half its market value: every growing
  continuation solves the pricing recursion, and the discounted payments stay worth one.
* `Applications.FiniteDynamicLog`: rebalances a portfolio and prices cash in units of the optimal
  portfolio at two nodes.
* `Applications.FiniteUtilityMarket`: solves a three-state investment problem with redundant
  stocks, prices a digital under two laws and clears the market for two investors.
* `Applications.ForcingShiftSpread`: a permanent shift in Hull-White forcing moves the four-year
  zero-coupon yield one year ahead by between 40 and 47 basis points on the same driving noise.
* `Applications.ForeignRateParity`: in the Garman-Kohlhagen family no volatility reproduces an
  illustrative quoted call-less-put, and the euro rate the quote implies is above the deposit rate
  by more than 50 basis points.
* `Applications.ForwardStartBounds`: the cheapest and the dearest martingale model for a
  forward-start call when only calls are quoted, and two hedges with one strike.
* `Applications.FundedDividendHedge`: the holdings that fund a two-date dividend stream with a
  terminal value, the same claim valued with the stock as numéraire and up to a stopping date, and
  its exposure netted against a debt.
* `Applications.GarchDiffusion`: the GARCH diffusion has one solution over a year, it stays
  nonnegative, and the mean of the variance at the end of the year.
* `Applications.GaussianExponentialHedge`: identifies the minimum-entropy martingale law of a
  Gaussian futures market and computes the entropy.
* `Applications.GaussianRiskReport`: VaR, expected shortfall and the diversification benefit of a
  two-position Gaussian book.
* `Applications.HJMBondFinancing`: buy a one-year bond with a bank loan in the Ho–Lee model, and
  find the standard deviation of the discounted position at each date.
* `Applications.HeavyTailedClaims`: how many contracts an insurer with exponential utility writes on
  three claims; its marginal utility prices an exponential claim and not two with heavier tails.
* `Applications.HedgedShortfallCapital`: expected-shortfall capital for a claim cash and one asset
  cannot replicate, 2/3 without trading and 1/3 with the best hedge, and a level at which it is
  not bounded below.
* `Applications.ImpermanentLoss`: the fees, about 15.4 on a deposit of 200, that a year in a
  constant-product pool must earn to match holding the deposit, at a volatility of 80%.
* `Applications.InsiderLiquidity`: the insider's trade, the price impact and the expected profit
  in every equilibrium of a Kyle market, as functions of the noise volume.
* `Applications.InstalmentCall`: a call paid in two instalments, the second optional.
  The first instalment plus the discounted second is never less than the price of the call; the
  excess is the price of the right to walk away.
* `Applications.JointDefaultClayton`: the joint default probability of two loans under a Clayton
  copula, and the chance of the second default given the first as the loans get safer.
* `Applications.JointDefaultGaussian`: Li's one-factor Gaussian copula model for two names with
  a given default probability each: some loading fits every joint default probability from the
  independent one to the comonotone one, and the probability of a second early default given the
  first.
* `Applications.JointDefaultStudentT`: two safe names under a Student-t and a Gaussian copula. The
  Student-t joint default probability exceeds every multiple of the Gaussian one as the names get
  safer.
* `Applications.JumpGains`: trading around an announcement which moves a stock from 100 to 110 or to
  90. A stop order bears the whole jump, every predictable locally bounded holding has an integrable
  gain with mean zero, and the holding which buys with hindsight is adapted and not predictable.
* `Applications.PortfolioInsurance`: a fund with a floor holds a multiple of its cushion in a stock
  that can crash. The wealth exists and is unique, and the size of the largest crash decides whether
  the floor holds.
* `Applications.PositionLimit`: a desk with a position limit in a stock whose price can gap. Twice
  the limit times the price of the forward straddle bounds the `Q`-probability of a gain or loss of
  a given size. A desk with a loss limit which can win can also lose.
* `Applications.DeltaHedgeJumps`: what a gap in the price costs a desk which has sold an option and
  holds the delta. Jumps never help the seller of a convex option, and a straddle marked at 8 costs
  at least 12 when the stock opens at 80 from 100 and the delta was 0.
* `Applications.DeltaWeight`: why the two simulation estimators of the delta of a call have the same
  mean, and the delta of a straddle with the same weight. The payoff is not differentiated.
* `Applications.JumpRiskHedge`: how much stock to hold against a claim when the price also jumps,
  and the risk that is left.
* `Applications.LargestLoss`: the mean gain and the mean largest loss of a portfolio without a
  credit limit, from the mean root of its integrated squared exposure. A position whose size has
  mean `√2` and no variance still gains nothing in the mean, and its mean largest loss is at most
  `16 √2 σ`.
* `Applications.LeveragedCrash`: a position with constant leverage in a stock which can crash by
  40%. The equity is a stochastic exponential. With leverage 2 no crash ruins it; with leverage 3
  the first crash does, and the probability of ruin within `T` years is `1 − e^{−T/10}` at one crash
  in ten years.
* `Applications.LocalItoEnergy`: expected payoff under a budget for integrated squared exposures
  and a stochastic integral representation when the Itô drift vanishes.
* `Applications.LocalVolBand`: a path-dependent volatility in [5, 25] keeps the maturity
  derivative of smeared call values between the two Breeden–Litzenberger multiples of the band.
* `Applications.MarketValueFinancing`: compare two positive quotes with the same financing cost
  and identify which has vanishing adjusted continuation.
* `Applications.MinimumVariance`: the minimum-variance split between two assets.
* `Applications.TwoFunds`: a fund house needs two funds to give each client the portfolio of least
  variance for the expected return the client names.
* `Applications.NumeraireChange`: a call hedge measured in shares, and holdings that are
  self-financing in bank units but not in currency.
* `Applications.OneIntoFourSwaption`: a one-into-four payer swaption in Hull–White as four bond
  puts struck at one critical short rate, with bounds on its value.
* `Applications.PathwiseDelta`: in a local volatility model without a closed formula, the discounted
  mean of a smooth payoff solves the pricing equation, a solution of polynomial growth is that mean,
  at time zero it is the market price under the measure for which the asset solves the equation, and
  its delta is a mean along the same simulated paths.
* `Applications.OneTouchOnTree`: the limit of the tree prices of a one-touch, and why the contract
  costs exactly two digital calls when the interest rate is half the squared volatility.

* `Applications.OrderFlow`: how long a market maker waits for an order on each side, when one order
  in four is a buy: no buy in two minutes and no sell in one has the probability `exp (-5/2)`,
  because the two sides are independent as processes.
* `Applications.PayerSwap`: a par payer swap valued just before and after settling its first
  coupon.
* `Applications.PerpetualPowerStream`: obtains the value of a stream that pays a power of a
  geometric Brownian motion from the verification theorem, checking transversality from moments.
* `Applications.PerpetuityTransversality`: derives a geometric perpetuity value under two Poisson
  laws with an unbounded likelihood ratio and isolates the constant residual excluded by
  transversality.
* `Applications.PerpetuityValuation`: bound the fraction of value paid within 21 periods and sum
  the payments on both laws of a countable exit model.
* `Applications.PolicyReserve`: the prospective reserve before and after a premium on a two-year
  term insurance policy.
* `Applications.PriceLevelTarget`: a contract that pays the squared gap between a price index and
  its target, when only a bound on inflation is known. If inflation can move, the largest cost has a
  kink at the target. It is the only bounded viscosity solution of an equation that has no bounded
  classical solution.
* `Applications.Provenance`: the shared record of where an example's inputs come from and what it
  does not model.
* `Applications.PutCallParity`: put–call parity as a check on a pair of quoted prices.
* `Applications.PutPricingEquation`: a solution of the Black–Scholes pricing equation for a put,
  read at today's spot, is its expected discounted payoff: between 7.9 and 8 for a stock and strike
  at 100, no interest, a volatility of 20 % and one year.
* `Applications.PutUnderAllMartingaleLaws`: a put with three exercise dates on a bounded stock, when
  only today's price is known: before the last date the Snell envelope for all martingale laws is
  the value of a static hedge, `105` in cash and `0.525` shares short, and the largest American
  price is 52.5.
* `Applications.RiskMeasureFreeHedge`: one hedge ratio that is optimal, when the loss and the
  instrument are jointly Gaussian, for every law-invariant, cash-additive, positively homogeneous
  risk functional nonnegative on a standard normal loss, and the fifth it takes off the charge.
* `Applications.RoughHestonLimit`: a rough Heston pricer run with the exponent `H = 1/2` must return
  the price of the Heston model, for every contract that pays at fixed dates and reads the asset
  only.
* `Applications.RuinCapital`: a capital of 47 that bounds by 1% the ruin probability of an insurer
  with 50 exponential claims a year and a 25% premium loading.
* `Applications.SemimartingaleGains`: gains of a continuously held position in a stock whose random
  part stops at a random time while its drift goes on, as the limit of rebalancing on the dyadic
  dates; and a holding on rational dates for which such sums mislead.
* `Applications.SharedNoiseWeights`: the weights of a long-only fund in three sectors move as a
  diffusion in a disc with weak mean reversion. Two managers who run the model on one noise see the
  same weights at all times, and on two noises the same law.
* `Applications.ShortSaleBan`: what a ban on short sales costs a fund with exponential utility, and
  how it changes the seller's price of a claim.
* `Applications.SmileView`: an investor with exponential utility and a view of the joint law of an
  index and its volatility index trades three option smiles. The best portfolio is given by the
  Schrödinger potentials of the calibrated law closest to the view, and it is worth their relative
  entropy divided by the risk aversion.

* `Applications.SpreadFromCovariance`: an option on the spread of two shares priced from a singular
  covariance matrix of the shares and a fund that holds both.
* `Applications.StochasticVolatilityJumpDrift`: the drift that makes the discounted price of a stock
  with jumps a local martingale for a constant volatility does so for every predictable, locally
  bounded volatility which does not anticipate the drivers, so the mean discounted payoff of a call
  is at most the price of the stock today.
* `Applications.StableStraddleBound`: the cheapest price of a forward-start straddle moves
  continuously with the quoted forwards and call prices.
* `Applications.StopLossStartGain`: a sold call hedged by holding one unit forward only above the
  strike. The strategy looks free of cost, and its mean shortfall is the whole time value.
* `Applications.StopLossTarget`: a position without drift, closed at a loss of `L` or a gain of `G`,
  gains with probability `L / (L + G)`; the mean holding time, over both outcomes, is `L G / σ²`.
  Without the stop, the loss passes every credit line with positive probability.

* `Applications.SquareRootAbsorption`: the probability that a share with the volatility `σ √S` is
  worthless at a date, `e^{−2 s₀ / (σ² T)}` at the rate zero, while its mean stays the forward.
* `Applications.SquareRootStop`: a stop at the distance `c √t` below the median path of a
  Black–Scholes stock is met at once and at arbitrarily late dates, for every `c`. The distance
  `σ √(2 t log log t)` separates the stops that are crossed again and again from those that are not.
* `Applications.SwitchingPosition`: a trader who turns short when the price has fallen still has
  gains with the law `N(0, T)`.
* `Applications.ThreeAuctionInsider`: how an informed trader spreads a trade over three auctions,
  how much of each order flow is informed, and how far 1,000 shares move the price.
* `Applications.ThreeNumerairesCall`: one call with the same price, 16, under the money-account,
  stock and bond numéraires, with the probability each gives the good state.
* `Applications.TiedScenarios`: a bank whose capital does not say how it is shared between two desks,
  because two scenarios tie, and why this has probability zero if the sizes have a density.
* `Applications.TwoDeskWorstCase`: the largest expected shortfall of two Gaussian desks over every
  dependence between them, and the diversification credit an independence assumption would claim.
* `Applications.TwoDriverHedge`: replicates every square-integrable claim with two correlated
  Bachelier stocks, prices the option to exchange them, and bounds the error when one stock cannot
  be traded.
* `Applications.TwoInvestorCAPM`: the unique equilibrium excess returns of two mean–variance
  investors in two stocks, with their betas and market premium.
* `Applications.TwoLoanCapital`: two loans with no 99% value-at-risk of their own can need one
  unit of capital together, and neither independence nor joint default shows it.
* `Applications.TwoRateScenarios`: a mean-reverting rate gap that starts at one of two levels; the
  forward equation gives the integral of an unbounded function against its density at every date.

* `Applications.TypicalPoolLoss`: the most likely default rate of a large loan pool is below the
  median, and the median is below the expected rate. At an expected rate of 8.1% they are about
  0.003% and 4.0%.
* `Applications.UnboundedAttainability`: a hedge that must grow without bound with a Gaussian
  signal, and the open interval of prices of a digital on that signal which no strategy
  replicates.
* `Applications.UsdJpyAtTheMoney`: a dollar–yen at-the-money volatility belongs to a strike two yen
  lower when the delta includes the premium, and, at that volatility, a premium-included delta of
  1/4 belongs to a call struck on each side of it.
* `Applications.VShapedSmile`: the exact wing slopes, b² ≤ a(4 − a), at which the call price of
  the smile w(k) = a + b|k| is convex in the strike, for 0 < a ≤ 2.
* `Applications.VannaVolgaWings`: the vanna-volga method gives the call and put at the
  at-the-money-volatility 25-delta strikes, with the quoted wing volatilities assigned to them,
  their prices at those volatilities, and one volatility prices the two together.
* `Applications.RaisedSmile`: an SVI smile with `b > 0` and `σ > 0`, lifted by a constant `c > 0`,
  stays above the first one, and the crossing quartic sees it exactly when `c < 2bσ`. The smiles
  `4 + √(k² + 1)` and `5 + √(k² + 1)` are quoted by two markets with strictly ordered calls.
* `Applications.VarianceSwapCrash`: the strip quote of a variance swap when the asset can crash,
  about a quarter of a volatility point below the volatility of the log-return.
* `Applications.WorstCaseVolatility`: the worst expected payoff of a put when only a band for the
  volatility is known, and one scenario rule that is nearly the worst at every price.
* `Applications.WrongFraction`: a saver who holds the wrong constant share of stocks loses as much
  as by a yearly fee of γσ²(π − π*)²/2, and no trading rule makes up for it.
* `Applications.WrittenDownBond`: a bond that loses a fraction of its claim at every credit event.
  Its spread is the rate of the events weighted with the fraction lost, also for infinitely many
  small losses: 1% if events come at 2% a year and each halves the claim.

* `Applications.AccumulatingPayouts`: a lender's view of the unseen cash of a firm whose payout
  dates pile up at the end of the year. The Zakai equation fixes it: two desks agree, and without
  business risk and reports it is the first estimate moved down by the amount paid.
* `Applications.CheapestSuperhedge`: when prices jump and allow no free lunch with vanishing risk,
  hedging two claims in one book needs at most the sum of the two least capitals.
* `Applications.CoveredCallFinancing`: the smaller of today's price and the strike is enough to
  deliver a covered call when nobody knows the volatility, with a bound on what can be withdrawn.
* `Applications.CrashInsurance`: a stock that can crash earns more than the money account. Every
  positive price of an insurance against the crash agrees with the price of the stock.
* `Applications.CreditLineTarget`: a trader who may lose 1 reaches a gain of 99 with a probability
  of at most one percent under the pricing law, whatever the strategy, also when prices jump.
* `Applications.DefaultCompensator`: every default time has a compensator, and the mean of the
  protection against it prices each predictable amount and each maturity.
* `Applications.DriftAndNoise`: a price which is a supermartingale for the market has a drift and a
  noise for a trader with another law and less information.
* `Applications.GridTimeSteps`: an explicit finite-difference grid with 2.5% spacing needs 64 time
  steps a year at 20% volatility to keep the order of payoffs, and then does not amplify errors.
* `Applications.GrowthBenchmark`: in a market with jumps, a fund ends with twice the growth-optimal
  wealth with a probability of at most one half.
* `Applications.LimitsOfPortfolios`: a limit of self-financing portfolios in the semimartingale
  topology is self-financing, and its holdings are limits of holdings.
* `Applications.MarketComparison`: one of two markets superhedges all that the other does exactly
  when its martingale measures are limits of those of the other.
* `Applications.ModelErrorHedge`: a small error in the price model makes a small error in the gain
  of a holding, uniformly in time.
* `Applications.OutageNews`: a power price moves once, by an unbounded amount. Nobody can trade with
  bounded losses, and a pricing law is as near to the real law as one likes.
* `Applications.QuotedClaim`: the quotes of a new claim which leave no free lunch with vanishing
  risk are the conditional means of its payoff under one pricing law.
* `Applications.SameTargetSameWealth`: two investors whose final wealths approach the same maximal
  target hold nearly the same wealth at all times before.
* `Applications.TickPriceEsscher`: a price that moves only by ticks. Under the Esscher measure one
  tick is a fair game, and a trend makes the ticks come less often than without one, by 40% if nine
  of ten go up.
* `Applications.TwoModels`: an investor who trusts neither of two models gets the value of the
  market under one mixture of them.
* `Applications.UnlistedClaim`: a payment that depends on an unlisted company, hedged with a listed
  share. The news is priced with the quoted probability, the rest with the seller's certainty
  equivalent.
* `Applications.VarianceBudget`: a limit on the variance taken by an unbounded holding bounds the
  probability of a large loss.
* `Applications.RegimeAlarm`: the market is calm or turbulent and nobody sees which. One large loss
  moves the probability of another on the next day from 2.5% to 6.46%.

* `Applications.NoiseSpectrum`: with twice as many assets as days, the Marchenko-Pastur law of pure
  noise has half its mass at `0` and none above the upper edge used as the noise cut.
* `Applications.VolatilitySampleBias`: a 20% volatility estimated from four daily returns is
  reported as 18.8% on average; the correction, and the size of the error.
* `Applications.VolatilityMisspecification`: the price is `σ₁ W` and the hedge uses `σ₂ W`; the
  hedging errors of a Lipschitz claim differ by at most `16 (L + k) |σ₁ - σ₂| √T`.
* `Applications.LogReturnWithJumps`: the log-return of a positive price with jumps as the return of
  the price, a correction for the continuous variation and a sum over the jumps.
* `Applications.MeasureChangeTest`: how to check under the physical measure that a price is a local
  martingale under an equivalent one, and what a change of measure does to a Brownian price.
* `Applications.MergedClaims`: two claim streams merged into one Poisson process, and its large
  claims split off as an independent one.
* `Applications.PerfectCorrelationVaR`: value at risk of two Gaussian desks adds up at correlation
  one and is 5 rather than 7 quantiles at correlation zero.
* `Applications.PriceWithoutMean`: a one-period price which may have no mean still has an equivalent
  martingale measure when it can move both ways.
* `Applications.RecursiveUtility`: the recursive utility of a constant consumption plan, and a plan
  which consumes at least as much is worth at least as much.
* `Applications.RepairedCallQuotes`: call quotes of two dates that admit arbitrage, and the one law
  below the later one in convex order that is closest to the earlier one.
* `Applications.SquareFromGainsAndVariance`: a squared price is trading gains plus realised variance
  on every path.
* `Applications.TenDayValueAtRisk`: when ten-day value at risk is `√10` times one-day value at risk,
  and how a drift or a heavy tail breaks the rule.
* `Applications.UnboundedPriceOfRisk`: a price of risk bounded only in conditional mean still gives
  a density of mean one.
-/
