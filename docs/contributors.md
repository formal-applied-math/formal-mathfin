# Contribution notes

[Raphael Coelho](https://github.com/raphaelrrcoelho) maintains the library. This list records
work on the project. Lean module headers and commit history identify formalization authors, and
the [bibliography](references.bib) credits the mathematical sources.

- [Code-yD](https://github.com/Code-yD): finite-law value-at-risk commutes with nondecreasing
  transformations, including at level one, and flips the level under nonincreasing ones; the
  quantile identity for the historical value-at-risk of a Uniswap v3 position.
- [Andreas Löffler](https://github.com/andreasloe): stochastic discounted cash flow, including
  risk-neutral valuation, corporate income tax with debt financing, transversality on an infinite
  horizon and the Miles–Ezzell adjustment.
- [Huishu Xue](https://github.com/IvyXRobotics): general European Monte Carlo pricing,
  measurable terminal claims, CDS grid bounds and convergence, population Longstaff–Schwartz
  convergence, Merton calibration and equity dynamics, the compensated Bates characteristic
  function, the Ho–Lee affine bond pricing formula at arbitrary observation dates, Hull–White
  rates and Vasicek bond prices from HJM, interpolation and flat extrapolation on a tenor grid, the
  real-rate drift shift with the Gaussian inflation caplet, and the forward LIBOR martingale under
  the payment-date measure.
- [Granville Gu](https://github.com/GgMacroFinance-dotcom): the Heston characteristic function and its stochastic integration foundations.
- [Godstime Aburu](https://github.com/BboyGT): the issue-label taxonomy.
- [Adam Benenson](https://github.com/abenenson): the CRR cash-or-nothing call price limit and the European call error bound.
- [Alfredo Garcia](https://github.com/oxarbitrage): Glosten–Milgrom adverse selection, a drift term
  in the Itô-process price, the CIR bond loadings, and the Lean proof of Monteiro and Tourky's
  theorem that the one-period Kyle equilibrium is unique.
- [Pavel Gusev](https://github.com/ProfitChef): implied volatility at large strikes and Piterbarg's
  conjecture in the form of Gulisashvili's formula (55) (Gulisashvili's Theorem 4.2, the criterion
  by sharp rises of the scale and a counterexample), and the market of a value revealed at a random time
  ([preprint](https://doi.org/10.5281/zenodo.24967704)).
- [Robert Martin](https://github.com/robertmartin8): American put boundary geometry and
  hypertranscendence, joint price regularity, and the SVI polynomial-sign certificate, ported from
  [AmericanPutConvexity](https://github.com/robertmartin8/AmericanPutConvexity) and
  [ButterflyFreeSVI](https://github.com/robertmartin8/ButterflyFreeSVI).
- [Anoop R. Menon](https://github.com/anoopmenon9): Doob's Lᵖ maximal inequality for
  right-continuous submartingales, the family of independent Brownian motions on one filtration, the
  arguments behind Itô's formula for a finite state and its localised form, the Skorokhod map with
  the reflected equation at a floor, the law of a reflected Ornstein–Uhlenbeck process, and the
  Brownian drawup, ported from
  [MindFormal](https://github.com/anoopmenon9/mindformal) (what each port took is in
  [`sources.md`](sources.md)).
- [Aleksey Salkutsan](https://github.com/kernelpanic888): forward rate agreements, downside
  performance metrics, and first-order stochastic dominance of any two laws on the line as the order
  of the expectations of bounded nondecreasing utilities.
- [Mert Unsal](https://github.com/mertunsall): the Black–Scholes charm and speed, the Black-76
  speed, and the Black-76 caplet and floorlet with their parity.
- [WorldianAI](https://github.com/WorldianAI): the time-zero Ho–Lee bond price, the security policy and the
  pin-bump policy.
- [Yang Ye](https://github.com/leafyoung), much of whose work mirrors QuantLib's pricing engines in
  Lean and proves the limits and special cases the code handles by hand: the integrated Itô–drift
  identity, Hull–White calibration, a Monte Carlo pricer, Cox credit, CMS rates and curve
  bootstrapping; the bivariate normal CDF, the Schwartz futures price, CVA, inflation, the LHP
  tranche loss, calendar arbitrage, joint elicitability, CreditMetrics, SA-CCR, two-asset options
  and DeFi lending and AMM mechanics; trinomial and willow lattices, arbitrage-free interpolation of
  call quotes, natural cubic splines, FX smile quotes, SABR chain-rule Greeks, the continuous
  lookback and the shout floor, Marchenko–Pastur edges and historical VaR for concentrated
  liquidity; the Bachelier spread call, the Nelson–Siegel–Svensson decay limit, the backward-looking
  caplet, the lognormal volatility swap, the Jarrow–Yildirim inflation caplet and year-on-year
  forward, the average-strike Asian conditioning bound, the Heston transform at maturity and the
  Broadie–Glasserman–Kou barrier shift for discrete monitoring; the forward-start call, the strict
  American put premium, contango and basis convergence, the Balancer constant-mean pool, the
  numéraire density as a Radon–Nikodym derivative, the Ho–Lee limit of Vasicek, Monte Carlo variance
  reduction, credit recovery conventions, swap cash-flow formulas, and GARCH and EWMA; the
  vanna–volga price with the broker strangle, the premium-included delta, the explicit
  finite-difference step as a trinomial step, the exit of a Brownian motion from an interval, the
  limits and the tail dependence of the Gaussian copula with Li's default times, the density and the
  mode of the large-pool loss, the Student-t copula with its tail dependence, the forward equation
  of the Ornstein–Uhlenbeck density, the price bounds and the quotes that follow from put–call
  parity, the callable convertible bond with default as the value of a game, gap options and Geske's
  compound options, and the CEV call price from the stochastic equation absorbed at zero.
- [Adam Kiezun](https://github.com/akiezun): whole-life insurance on the survival function, the
  life table, two-life annuities, Thiele's reserve equation, Bühlmann credibility, sampled stopping
  rules, CDS recovery timing, the stop-loss recursion, discrete Almgren–Chriss liquidation, and
  the chain ladder with its exact rational evaluation.
- [axknxla](https://github.com/axknxla): hitting times of closed sets by continuous paths, the
  Black–Cox default time as a stopping time with its law, the strong Markov property of Brownian
  motion with a first application to its first-passage times, its law of the iterated logarithm,
  complete mixability of the uniform laws on a parallelotope and on a triangle, the closed form for
  the perpetual American put, the worst-case value-at-risk of a sum attained by complete mixability,
  the formalization of Strassen's theorem and of Liu's Kellerer theorem for the raw filtration in
  finite dimension, the duality of martingale optimal transport with static hedges in calls,
  weak optimal transport with its duality, monotone plans and the Brenier–Strassen theorem,
  the stability of martingale optimal transport on the line,
  the adapted Wasserstein distance with the stability of hedging errors, also for continuous
  semimartingales, the Bass martingale, the L¹-L^∞ duality for the robust multi-period binomial model, the SABR model
  absorbed at zero with its right tail, optimal portfolios and no arbitrage in one period, the
  representation of convex risk measures with the least penalty, superhedging and the optional
  decomposition in discrete time on any probability space, the stochastic integral of
  semimartingales with jumps with its covariation, Itô's formula and the stochastic exponential, the
  local time of a continuous semimartingale with the Itô–Tanaka–Meyer formula, the vector stochastic
  integral of integrands that are not locally bounded with the theorems of Émery, Mémin, and
  Bichteler and Dellacherie, predictable compensators, projections and brackets, the theorem of
  Girsanov and Meyer, the Esscher measure of a jump-diffusion process, the decomposition of
  Galtchouk, Kunita and Watanabe, stochastic differential equations driven by semimartingales with
  their stability, the fundamental theorem of Delbaen and Schachermayer for prices with jumps of any
  size with its superhedging duality, the optional decomposition and the second fundamental theorem
  through stochastic integrals for the same prices, utility maximisation by duality in incomplete
  markets (Kramkov and Schachermayer) and its robust version (Schied and Wu), exponential hedging by
  duality with relative entropy and the local martingale law of least entropy, Lipschitz backward
  stochastic differential equations with their comparison theorem and stochastic differential
  utility, backward equations of quadratic growth with exponential utility under trading
  constraints, the representation of integrable claims and local martingales as Brownian integrals,
  Itô's formula for predictable coefficients with the change of numéraire for self-financing
  holdings, the verification theorem for the Hamilton–Jacobi–Bellman equation on a finite and on an
  infinite horizon, with Merton's portfolio problem, the early-exercise premium of the American put
  with the integral equation of its boundary, the limit of the American put price on the binomial
  tree, the equilibrium of Kyle's model with several auctions, the Rubinstein–Reiner and Heynen–Kat
  barrier formulas as prices, default times with a random intensity and the Cox–Ingersoll–Ross bond
  price as an expectation, Doob's representation of continuous local martingales with Lévy's
  characterization of a Brownian family, the Malliavin derivative with its duality to the Itô
  integral, Lipschitz stochastic equations on a filtered space, the Yamada–Watanabe theorem, the
  Markov property of Lipschitz stochastic equations, the solution notion of a stochastic Volterra
  equation, the exponential ruin bound for any surplus, the Carr–Madan call price, integration by
  parts for an Itô process and a path of finite variation, measurable selection from analytic sets
  with one step of a robust dynamic programme, laws of least relative entropy under moment
  constraints, Donsker's invariance principle with the limit of the path of the binomial tree, the
  optimal dividend problem of several insurers with a free boundary on which waiting is the only
  optimal control, pathwise uniqueness for diffusions in the unit ball with any mean reversion, the
  Burkholder–Davis–Gundy inequalities for continuous local martingales with the moments of Itô
  integrals, the differentiability of the solution of a stochastic differential equation in its
  starting point with the construction of the solution of the Feynman–Kac equation, Poisson
  processes from exponential waiting times, the existence of Poisson random measures with their
  Laplace functional and jump counts, Alexandrov's theorem on the second-order expansion of convex
  functions, Ishii's lemma with the comparison of viscosity solutions of Hamilton–Jacobi–Bellman
  equations, the Itô–Lévy formula for jumps of finite variation with its martingale problem, and
  Lean proofs of uniqueness for the Zakai equation with a singular control, of one Snell envelope
  for a nondominated family of laws, and of Schrödinger potentials for the joint calibration to SPX
  and VIX (the first public written accounts of these three are Zhouding Liu's).

Each module's header names its authors.