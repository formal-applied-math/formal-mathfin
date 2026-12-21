# Stochastic discounted cash flow valuation

*Mathematical foundations and formalization in Lean · Andreas Löffler*

In corporate finance practice, firms are typically valued by discounting expected future cash flows at appropriate costs of capital. Mathematical finance, by contrast, typically relies on risk-neutral valuation. The purpose of this branch is to establish a rigorous connection between these two approaches.

We investigate under which assumptions risk-neutral valuation can equivalently be expressed in terms of expected cash flows under the physical probability measure and suitable costs of capital. This provides a formal mathematical foundation for discounted cash flow (DCF) methods widely used in corporate finance, including the weighted average cost of capital (WACC) approach.

Particular attention is given to the dependence of costs of capital on market values, the valuation of firms with an infinite lifetime, and the additional interdependencies that arise when corporate taxation is introduced.

[Market prices](#1-market-values-and-risk-neutral-pricing) · [Cost of capital](#2-the-cost-of-capital) · [Growth](#3-martingale-like-cash-flows) · [Infinite life](#4-firms-with-an-infinite-life) · [Tax and debt](#5-corporate-income-tax-and-debt) · [Fernández](#6-the-tax-shield-and-the-fernández-identity) · [APV](#7-adjusted-present-value) · [FTE, TCF and WACC](#8-fte-tcf-and-wacc) · [Adjustments](#9-the-milesezzell-adjustment) · [Perpetual financing](#10-market-value-financing-over-an-infinite-horizon) · [Continuous time](#11-the-milesezzell-adjustment-in-continuous-time) · [References](#12-references) · [Lean guide](#13-guide-to-the-lean-source-files)

## 1. Market values and risk-neutral pricing

At each date, cash flows are paid immediately before the firm is traded. An investor who buys the firm at date $t$ for its market value $V_t$ therefore receives no payment at that date. At date $t+1$, the investor first receives the cash flow $C_{t+1}$ and can then sell the firm for its ex-payment market value $V_{t+1}$.

We write $E_t^P$ and $E_t^Q$ for expectations conditional on the information available at $t$, under the subjective probability measure $P$ and a specified equivalent risk-neutral measure $Q$. Equalities of random variables hold almost surely. We assume that payments and prices are adapted and integrable under the measures used, and that deterministic risk-free rates have positive gross factors. A deterministic rate may differ from one date to the next.

**Where do prices enter?** Under the hypotheses of the finite-horizon Fundamental Theorem of Asset Pricing, absence of arbitrage implies the existence of an equivalent martingale measure $Q$. Under this measure, the discounted gains process is a martingale. Consequently, the market value of the firm satisfies the one-period pricing equation

$$
V_t = \frac{E_t^Q[C_{t+1}+V_{t+1}]}{1+r_{f,t}}.
$$

Iterating this pricing equation over a finite horizon $T$ yields

$$
V_0 = E_0^Q\left[
\sum_{s=1}^{T}
\frac{C_s}{\prod_{j=0}^{s-1}(1+r_{f,j})}
+
\frac{V_T}{\prod_{j=0}^{T-1}(1+r_{f,j})}
\right].
$$

Thus, the firm's market value equals the risk-neutral expected present value of the cash flows received up to date $T$ and its remaining market value at that date.

The Fundamental Theorem of Asset Pricing does not, in general, guarantee the uniqueness of $Q$. For firms with an infinite lifetime, we assume the existence of a single equivalent martingale measure under which the one-period pricing equation holds at every date. The existence of such a measure does not follow merely from its existence on each finite horizon.

*Lean:* [`noArbitrage_discountedGains_iff_exists_riskNeutral_of_integrable`](MarketPricing.lean#L50) · [`isEMM_discountedGains_iff`](DiscountedGains.lean#L91) · [`priceAt_eq_of_discountedGains`](MarketPricing.lean#L79)

## 2. The cost of capital

Having specified market values, we can ask what return the buyer expects under $P$. For $V_t\ne 0$ the conditional expected net return is

$$
k_t = \frac{E_t^P[C_{t+1}+V_{t+1}]}{V_t}-1.
$$

By definition, the cost of capital $k_t$ is known at date $t$. This does not imply, however, that future costs of capital are already known at date zero.

**Assumption (Deterministic costs of capital).** For the following DCF representation, we assume that the costs of capital are deterministic. That is, for each date $t$, the rate $k_t$ is the same in almost every state of the world. Costs of capital may therefore vary across dates, but not across states.

This additional assumption is essential to the following derivation: it allows future discount factors to be taken outside earlier conditional expectations. Without it, the DCF representation below does not generally hold.

Assuming nonzero gross factors and nonzero market values before the end of the firm's life, we rearrange the definition of the cost of capital, recursively substitute the corresponding pricing equations, and apply the law of iterated expectations. For any finite horizon $T>t$, we obtain

$$
V_t =
\sum_{s=t+1}^{T}
\frac{E_t^P[C_s]}{\prod_{j=t}^{s-1}(1+k_j)}
+
\frac{E_t^P[V_T]}{\prod_{j=t}^{T-1}(1+k_j)}.
$$

If the firm's life ends at date $T$, its final cash flow is $C_T$. Since the firm ceases to exist immediately after this payment, its ex-payment market value satisfies $V_T=0$. Hence, the valuation equation reduces to

$$
V_t =
\sum_{s=t+1}^{T}
\frac{E_t^P[C_s]}{\prod_{j=t}^{s-1}(1+k_j)}.
$$

The same iteration under $Q$ uses the risk-free rates. At the end of life both sums give the same price. Equality of the sums does not imply equality of the summands as we will see.

*Lean:* [`costOfCapital`](CostOfCapital.lean#L48) · [`DeterministicCostOfCapital`](CostOfCapital.lean#L54) · [`ValuationInputs`](CostOfCapital.lean#L60) · [`valuationWithContinuation`](ContinuationValue.lean#L61) · [`valuation_under_subjective_measure`](MarketValue.lean#L46) · [`subjective_valuation_eq_risk_neutral_valuation`](RiskNeutralValuation.lean#L82)

## 3. Martingale-like cash flows

### Conditional growth, the cost of capital and the price-dividend ratio

We call cash flows martingale-like under $P$ if, for deterministic growth rates $g_t$,

$$
E_t^P[C_{t+1}] = (1+g_t)C_t.
$$

For positive gross growth factors, dividing by accumulated growth gives a martingale. The growth assumption does not impose any restriction on the sign of the cash flows. Although permanently negative cash flows are of little economic relevance, they need not be excluded on mathematical grounds. Any sign restrictions required for the results below are stated explicitly.

For a firm whose life ends at date $T$, deterministic costs of capital $k_t$ and deterministic conditional growth rates $g_t$ imply

$$
E_t^P[C_s] = C_t\prod_{j=t}^{s-1}(1+g_j).
$$

Substituting this expression into the finite-horizon DCF valuation equation yields

$$
V_t = C_t\sum_{s=t+1}^{T}
\prod_{j=t}^{s-1}\frac{1+g_j}{1+k_j}.
$$

Hence, the market value of the firm is proportional to its current cash flow:

$$
V_t = A_t C_t,
\qquad
A_t = \sum_{s=t+1}^{T}
\prod_{j=t}^{s-1}\frac{1+g_j}{1+k_j}.
$$

The proportionality factor $A_t$ is deterministic. Whenever $C_t\neq 0$, it can be interpreted as the price-dividend ratio. Its determinism is not an additional assumption but a consequence of deterministic costs of capital and deterministic conditional growth rates.

Indeed, conditional growth determines the expected payment at every future date. Substitution in Section 2 gives the formula without dividing by the current cash flow. The end-of-life condition supplies the boundary value $A_T=0$. This boundary condition is what allows us to infer the ratios from growth and costs alone in the finite-life case. Compare Laitenberger and Löffler (2006, Propositions 1–2).

### Equivalence of valuation concepts for individual payments

For firms with a martingale-like structure of cash flows valuation under $P$ using costs of capital and risk-neutral valuation under $Q$ agree not only on the total market value of the firm but also on the present value of each individual future cash flow.

More precisely, under deterministic costs of capital, deterministic risk-free rates, nonnegative gross growth factors, and positive gross discount factors, we obtain for every $s>t$ up to the end of the firm's life

$$
\frac{E_t^P[C_s]}{\prod_{j=t}^{s-1}(1+k_j)} = \frac{E_t^Q[C_s]}{\prod_{j=t}^{s-1}(1+r_{f,j})}.
$$

To see this, recall that the next period's total payoff is

$$
C_{t+1}+V_{t+1}=(1+A_{t+1})C_{t+1}.
$$

Since $1+A_{t+1}$ is deterministic and strictly positive, it can be cancelled when equating the one-period pricing equations under $P$ and $Q$. This establishes the equality for the next cash flow. Repeated application of the law of iterated expectations extends the result to every subsequent cash flow.

We will apply the same argument to the **unlevered** cash flows in Section 9.

*Lean:* [`growthAdjustedCashFlow_martingale`](MartingaleCashFlows.lean#L89) · [`cost_of_growth_ratio`](LaitenbergerLoeffler.lean#L64) · [`growth_of_cost_ratio`](LaitenbergerLoeffler.lean#L81) · [`finite_ratio`](LaitenbergerLoeffler.lean#L99) · [`condExp_cashFlow_riskNeutral_eq_subjective`](CashFlowChangeOfMeasure.lean#L55) · [`valuation_equivalence_finite`](ValuationEquivalence.lean#L126)

## 4. Firms with an infinite life

### Which prices are unique?

Fix the payment process, the measure and the discount rates. For each $t$, consider the following two conditions, each with its own pricing equation:

$$
\text{Q-transversality:}\quad
\lim_{T\to\infty}\frac{E_t^Q[V_T]}{\prod_{j=t}^{T-1}(1+r_{f,j})}=0.
$$

$$
\text{P-transversality:}\quad
\lim_{T\to\infty}\frac{E_t^P[V_T]}{\prod_{j=t}^{T-1}(1+k_j)}=0.
$$

In either case, Section 2 shows that the discounted sum of expected payments converges to the current price **if and only if** the corresponding condition holds. No interchange of an expectation and an infinite sum is needed.

Suppose prices $W$ satisfying the pricing equation and the relevant transversality condition already exist. Other prices $V$ satisfying the same equation agree with $W$ at every date if and only if they too satisfy that condition. Both must then equal the limit of the same partial sums. This is a uniqueness result, not an existence proof.

For given cash flows and a fixed $Q$, Q-transversality thus selects the market value, if it exists. P-transversality tells us whether we recover this value by discounting expected payments at deterministic costs of capital. Equivalent measures agree on null events, not on conditional means.

### When do the two conditions coincide?

The equality of the present values of individual cash flows has a direct implication for the transversality conditions under $P$ and $Q$.

If both valuation methods assign the same present value to each individual cash flow, the present values of all payments up to any finite date $T$ are also equal. Since both methods yield the same current market value, the corresponding discounted continuation values must coincide.

Consequently, the discounted continuation value converges to zero under $P$ if and only if it converges to zero under $Q$. The two transversality conditions are therefore equivalent. This result holds independently of any martingale-like structure of the cash flows.

Under additional assumptions, a converse can be established. Suppose that:

- both one-period pricing equations hold under equivalent measures $P$ and $Q$;
- the gross growth and discount factors are deterministic and strictly positive;
- cash flows have a martingale-like structure under $P$ and are almost surely nonzero at every date;
- **the transversality condition under $Q$ holds.**

Then the following statements are equivalent:

1. Prices satisfy P-transversality.
2. There are deterministic positive price-dividend ratios at all dates.
3. The two rules agree on the next payment at every date.
4. They agree on every individual future payment at every valuation date.
5. The classical DCF sums under $P$ converge to the market values at all dates.

For the first implication, divide the converging finite payment sums by the current nonzero cash flow. The ratios are limits of deterministic sums. The one-step cancellation in Section 3 gives statement 3, and iterated conditioning gives statement 4. The cutoff argument brings us back to P-transversality. Without Q-transversality the last step would lack its premise.

*Lean:* [`valuation_eq_iff_conditional_transversality`](DCFValueUniqueness.lean#L50) · [`riskNeutral_value_unique`](DeflatedTransversality.lean#L94) · [`infinite_valuation_iff_conditional_transversality`](Transversality.lean#L247) · [`transversality_iff_of_termwise`](TermwiseTransversality.lean#L85) · [`perpetual_equivalences`](PerpetualEquivalences.lean#L122)

### Gordon–Shapiro and a counterexample

For constant $g,k$ with $0\leq 1+g\lt 1+k$, the geometric series converges. Under the subjective recursion and martingale-like growth,

$$
V_t = \frac{1+g}{k-g}C_t
\quad\Longleftrightarrow\quad
\lim_{n\to\infty}\frac{E_t^P[V_{t+n}]}{(1+k)^n}=0.
$$

This statement requires neither $Q$ nor positive payments. The inequality $g\lt k$ ensures convergence of the series. It does not identify its sum with a given price.

Consider the countable exit tree in [`PositiveMartingaleExample`](PositiveMartingaleExample.lean). Until exit, $C_t=1$ and $V_t=1+4^t$. After exit the payment stays at its new positive level and the price equals that payment. Under $P$ the payments form a martingale. Both gross rates are two. The two laws have the same null sets and both one-period equations hold. Yet at date zero:

| Quantity | Under $P$ | Under $Q$ |
|---|---:|---:|
| Present value of the first payment | $1/2$ | $3/4$ |
| Limit of the discounted expected future price | $1$ | $0$ |
| Limit of the discounted payment sums | $1$ | $2$ |

The initial price is two. Under $P$, each expected payment is one, so discounting at a gross rate of two gives one. The missing unit is precisely the limit in the second row. The failure is visible even in the valuation of the first payment. Lean computes conditional means directly on the information sets of the tree. A separate example in [`ConstantCostCounterexample`](ConstantCostCounterexample.lean) uses measure-theoretic conditional expectations and nonnegative payments.

### Two sufficient conditions for P-transversality

**Bounded price-dividend ratios.** Suppose prices are nonnegative, gross costs are positive and $V_s\leq A C_s$ at every future date for a fixed finite $A\gt 0$. The part of the payoff represented by the next price is bounded by $A/(1+A)$ times the total payoff. Iterating this bound gives

$$
0\leq\frac{E_t^P[V_{t+n}]}{\prod_{j=t}^{t+n-1}(1+k_j)}
\leq\left(\frac{A}{1+A}\right)^n V_t.
$$

This argument requires no change of measure. The bound itself implies nonnegative future payments.

**Bounded likelihood ratio.** Alternatively, assume Q-transversality, nonnegative prices, integrable discounted values, equivalent measures, $0\lt dP/dQ\leq M$ for a finite constant $M$, and $k_j\geq r_{f,j}$ with positive gross factors. The conditional change of measure bounds the subjective term by the risk-neutral term times $M/E_t^Q[dP/dQ]$. For fixed $t$ this factor is finite almost surely and independent of the horizon. The direction of the density bound matters.

*Lean:* [`gordon_growth_iff_transversality`](GordonGrowth.lean#L222) · [`first_payment`](PositiveMartingaleExample.lean#L260) · [`both_limits`](PositiveMartingaleExample.lean#L280) · [`geometric_bound`](BoundedPriceDividend.lean#L80) · [`subjective_conditional_transversality_of_bounded_density`](PerpetualAdjustmentProof.lean#L118)

## 5. Corporate income tax and debt

We compare two firms that undertake the same investments. Let $X_t^u$ and $X_t^l$ denote their cash flows before tax and financing. Their equality is a **model assumption**. An identical tax base before interest would not establish it.

Let the unlevered tax base $B_t^u$ be an adapted real random variable. We do not specify how it is calculated. For every real tax base the tax rate is $\tau$, with $0\lt\tau\lt 1$. The tax payment is $\tau B_t$; a negative amount is a refund. We assume that the only difference between the two tax bases is deductible interest:

$$
X_t^l=X_t^u,\qquad B_{t+1}^l=B_{t+1}^u-I_{t+1}.
$$

Write $C_t^i=X_t^i-\tau B_t^i$ for the after-tax payment to all providers of capital, for $i=u,l$. Subtraction gives $C_{t+1}^l-C_{t+1}^u=\tau I_{t+1}$. The tax base has disappeared from the comparison.

### Why does debt earn the risk-free rate?

At $t$ the market value of debt is $D_t$. At $t+1$ the firm repays this amount with interest and borrows $D_{t+1}$ for the next period. The net payment to creditors is $C_{t+1}^D=D_t+I_{t+1}-D_{t+1}$. Creditors also hold the new claim. Their total payoff is therefore

$$
C_{t+1}^D+D_{t+1}=D_t+I_{t+1}.
$$

Full repayment is certain and interest is known at $t$. Applying the gains pricing equation to debt gives $(1+r_{f,t})D_t=D_t+I_{t+1}$, hence $I_{t+1}=r_{f,t}D_t$. Tomorrow's debt need not be known today. It cancels from the payoff on which the return is calculated.

*Lean:* [`IsConstantTaxTariff`](FirmIncomeTax.lean#L54) · [`firmIncomeTax`](FirmIncomeTax.lean#L59) · [`debtCashFlow_add_value`](FirmIncomeTax.lean#L145) · [`debtInterest_eq_of_isEMM`](TaxShield.lean#L87) · [`firmCashFlowAfterTax_difference`](TaxShield.lean#L166)

## 6. The tax shield and the Fernández identity

What does the buyer of the levered firm receive that the buyer of the unlevered firm does not? At each date $s$ the difference is the tax saving on interest. At $t$ the value of the savings through $T$ is

$$
TS_t(T)=\sum_{s=t+1}^T
\frac{\tau r_{f,s-1} E_t^Q[D_{s-1}]}{\prod_{j=t}^{s-1}(1+r_{f,j})}.
$$

If the lives of both firms end at $T$, their ex-payment values there are zero. Subtracting their valuations under the same $Q$ gives the Modigliani–Miller decomposition $V_t^l=V_t^u+TS_t(T)$. For infinite lives, ordinary Q-transversality of both firm values gives the corresponding limit for the difference. This calculation compares given payment streams. It does not settle whether a financing rule uniquely determines those streams.

### Why do changes in debt enter a formula for interest tax savings?

Consider the saving on the next payment. Divide the interest by its gross risk-free factor, add and subtract the discounted new debt, and take conditional expectations. Since today's debt is known,

$$
\frac{r_{f,t}D_t}{1+r_{f,t}} =
D_t+\frac{E_t^Q[D_{t+1}-D_t]}{1+r_{f,t}}
-\frac{E_t^Q[D_{t+1}]}{1+r_{f,t}}.
$$

In the next period the last amount reappears with the opposite sign after discounting back to $t$. Repeating the operation and using iterated expectations gives the Fernández identity at a finite cutoff:

$$
TS_t(T)=\tau D_t
+\tau\sum_{s=t+1}^{T}\frac{E_t^Q[D_s-D_{s-1}]}{\prod_{j=t}^{s-1}(1+r_{f,j})}
-\tau\frac{E_t^Q[D_T]}{\prod_{j=t}^{T-1}(1+r_{f,j})}.
$$

The differences compare consecutive market values of debt. They are not separate borrowing transactions. The identity requires no particular financing policy.

**Finite life.** At the end of life $D_T=0$. For $t\lt T$, the last change in the sum is still $-D_{T-1}$. Omitting that change would overstate the tax shield. Substitution gives the firm-value version of Fernández (2004, eq. 12; 2005, eq. 16a):

$$
V_t^l=V_t^u+\tau D_t
+\tau\sum_{s=t+1}^{T}\frac{E_t^Q[D_s-D_{s-1}]}{\prod_{j=t}^{s-1}(1+r_{f,j})}.
$$

As a check, suppose only one period remains. Current debt is 100, the risk-free rate is 5% and the tax rate is 30%. The buyer receives a tax saving of 1.50 next period. The two calculations give

$$
\frac{1.50}{1.05}=30-\frac{30}{1.05}=\frac{10}{7}.
$$

The amount 30 on its own would value the saving as if the firm could keep the debt outstanding forever. The last debt change corrects precisely this error.

**Infinite life.** At an arbitrary cutoff the debt need not be zero. We require Q-transversality of **debt**:

$$
\lim_{T\to\infty}\frac{E_t^Q[D_T]}{\prod_{j=t}^{T-1}(1+r_{f,j})}=0.
$$

This is exactly the condition under which discounting the net payments to creditors recovers $D_t$. It removes the last term of the cutoff identity. It does not establish convergence of the tax shield. The perpetual Fernández theorem assumes a finite limit for the tax shield and identifies the limit of current tax-weighted debt plus discounted debt changes. The firm-value argument above supplies that limit when both firm values are Q-transversal.

*Lean:* [`taxShield`](TaxShield.lean#L178) · [`modiglianiMiller_withTaxes`](TaxShield.lean#L268) · [`modiglianiMiller_withTaxes_perpetual`](TaxShield.lean#L309) · [`taxShield_eq_debtChanges_withContinuation`](TaxShield.lean#L362) · [`fernandezTheorem`](TaxShield.lean#L437) · [`debtPolicyTransversality_iff_valuation`](TaxShield.lean#L554) · [`fernandezTheorem_perpetual`](TaxShield.lean#L585)

## 7. Adjusted present value

Suppose the firm announces a schedule of debt market values $D_s=d_s$ that does not depend on future events. Interest and the corresponding tax saving at each date are then known. In the deterministic-debt case of adjusted present value (APV), associated with Myers (1974), we obtain

$$
V_t^l=V_t^u+\sum_{s=t+1}^T
\frac{\tau r_{f,s-1}d_{s-1}}{\prod_{j=t}^{s-1}(1+r_{f,j})}.
$$

The tax-shield theorem evaluates the sum; the decomposition in Section 6 supplies the firm value. The schedule need not be level. If instead debt is held at $d$ indefinitely and $r_f\gt 0$ is constant, the savings are a perpetuity of $\tau r_f d$ per period. Their value is $\tau d$.

A fixed debt amount and a fixed debt ratio are different policies. When the value of the firm changes, a firm following the second policy generally has to change the amount borrowed.

*Lean:* [`myersTheorem`](TaxShield.lean#L471) · [`myersTheorem_perpetual_constantDebt`](TaxShield.lean#L621)

## 8. FTE, TCF and WACC

Let $E_t$ denote equity market value, so $V_t^l=E_t+D_t$. After paying creditors, shareholders receive

$$
C_t^E=C_t^l-I_t-D_{t-1}+D_t,\qquad t\geq 1.
$$

New debt is a receipt for the firm. It enters the equity payment with a plus sign. When we add the ex-payment equity value $E_t=V_t^l-D_t$, the two occurrences of $D_t$ cancel. This is why the amount borrowed at the payment date appears in the cash flow but not in the combined payoff.

### Three conditional returns and three valuation formulas

For any payment and value pair $(Y,W)$ in the table, define the corresponding rate at $t$ by

$$
k_t(Y,W)=\frac{E_t^P[Y_{t+1}+W_{t+1}]}{W_t}-1.
$$

| Method | Payment at $t$ | Value at $t$ | Rate at $t$ |
|---|---|---|---|
| Flow to equity (FTE) | $C_t^E$ | $E_t$ | $k_t^E$ |
| Total cash flow (TCF) | $C_t^l$ | $V_t^l$ | $k_t^{TCF}$ |
| Weighted average cost of capital (WACC) | $C_t^u$ | $V_t^l$ | $w_t$ |

WACC pairs **unlevered payments with levered values**. It is not the expected return on a claim that pays the levered total cash flow. That return is the TCF rate.

For a firm whose life ends at $T$, apply Section 2 separately to each row. Assume the corresponding value vanishes at $T$ and is nonzero before $T$, the required integrability and nonzero gross factors, and determinism of **only the rate in that row**.

**FTE theorem (2.8).**

$$
E_t=\sum_{s=t+1}^T\frac{E_t^P[C_s^E]}{\prod_{j=t}^{s-1}(1+k_j^E)}.
$$

**TCF theorem (2.9).**

$$
V_t^l=\sum_{s=t+1}^T\frac{E_t^P[C_s^l]}{\prod_{j=t}^{s-1}(1+k_j^{TCF})}.
$$

**WACC theorem (2.11).**

$$
V_t^l=\sum_{s=t+1}^T\frac{E_t^P[C_s^u]}{\prod_{j=t}^{s-1}(1+w_j)}.
$$

These are three applications of one Lean theorem. None requires martingale-like cash flows or a rate constant over time.

### Textbook formulas and the role of leverage

Write $l_t=D_t/V_t^l$. Given observable debt, nonzero equity and firm values and integrable payoffs, add equity and creditor payoffs and divide by the levered firm value. The TCF textbook formula (2.10) follows. Replacing the levered payment by the unlevered payment subtracts the interest tax saving per unit of firm value and gives the WACC textbook formula (2.12):

$$
k_t^{TCF}=(1-l_t)k_t^E+l_t r_{f,t},
$$

$$
w_t=(1-l_t)k_t^E+l_t(1-\tau)r_{f,t}.
$$

Consequently $k_t^{TCF}-w_t=\tau r_{f,t}l_t$. These are one-period identities. They do not assume deterministic costs of capital.

If $l_t$ is deterministic and $1-l_t\ne 0$, knowing any one of the three deterministic rate schedules determines the other two. Conversely, recovering a weight from a weighted average requires distinct component rates. For instance, if $k_t^E=r_{f,t}$, the TCF formula reveals nothing about leverage.

When all three valuation hypotheses hold, dividing the FTE value by $1-l_t$ gives the same levered firm value as TCF and WACC. This result neither identifies the three rates nor implies the deterministic debt schedule of Section 7.

*Lean:* [`leveredEquityCashFlow_eq_netRepayment`](TaxedValuation.lean#L66) · [`leveredCostOfEquity`](TaxedValuation.lean#L81) · [`tcfCostOfCapital`](TaxedValuation.lean#L87) · [`waccCostOfCapital`](TaxedValuation.lean#L93) · [`valuation_under_subjective_measure`](MarketValue.lean#L46) · [`tcf_textbookFormula`](TaxedValuation.lean#L107) · [`tcf_eq_wacc_add_taxDebt`](TaxedValuation.lean#L153) · [`wacc_textbookFormula`](TaxedValuation.lean#L190) · [`debtRatio_of_distinct_rates`](TaxedValuation.lean#L223) · [`deterministicCapitalCosts_iff`](TaxedValuation.lean#L276) · [`valuationMethods_agree`](TaxedValuation.lean#L324)

## 9. The Miles–Ezzell adjustment

Suppose the firm chooses a deterministic sequence of debt ratios and borrows $D_t=l_tV_t^l$ at each date. The next tax saving $\tau r_{f,t}l_tV_t^l$ is known at $t$, although later savings generally are not. Substitute it in the risk-neutral pricing equation and move it to the left:

$$
[1+r_{f,t}(1-\tau l_t)]V_t^l=E_t^Q[C_{t+1}^u+V_{t+1}^l].
$$

We now have two recursions with the same unlevered cash flow. One prices the unlevered firm at $r_{f,t}$ under $Q$. The other prices the levered firm at the adjusted rate $r_{f,t}(1-\tau l_t)$ under $Q$. This adjusted rate is not in general the WACC under $P$.

**Finite life (Theorem 2.13).** In addition to the assumptions of Section 5, assume both risk-neutral valuations with zero end-of-life values, equivalent measures, observable integrable debt, nonzero adjusted gross factors and martingale-like **unlevered after-tax** cash flows under $P$. The theorem uses the integrability and nonzero-value conditions of the corresponding valuation inputs. We do not impose martingale-like growth on levered payments.

Given deterministic unlevered costs $k_t^u$, the valuation of individual unlevered payments links their conditional expectations under the two measures. In the positive-gross-factor case of Section 3, for instance,

$$
E_t^Q[C_{t+1}^u]=\frac{1+r_{f,t}}{1+k_t^u}E_t^P[C_{t+1}^u].
$$

Since both firms end at $T$, backward valuation makes the levered price at the next date proportional to the same payment with a deterministic coefficient. The same change of measure therefore applies to the combined payoff. Substitution gives

$$
1+w_t=(1+k_t^u)\left(1-\frac{\tau r_{f,t}l_t}{1+r_{f,t}}\right).
$$

Conversely, starting from deterministic WACC, the formalization derives deterministic unlevered costs using the adjusted pricing equation. The adjustment does not require either rate to be constant over time.

### Equity, TCF and the Modigliani–Miller adjustment

Inserting the adjustment into the WACC textbook formula and solving for the equity return when $1-l_t\ne 0$ gives equation (2.30):

$$
k_t^E=k_t^u+\frac{l_t}{1-l_t}(k_t^u-r_{f,t})
\left(1-\frac{\tau r_{f,t}}{1+r_{f,t}}\right).
$$

Similarly, adding the tax saving per unit of value gives

$$
k_t^{TCF}=k_t^u-\frac{\tau r_{f,t}l_t(k_t^u-r_{f,t})}{1+r_{f,t}}.
$$

These substitutions use the stated identities, not an additional determinism assumption. Under the finite-life market-value financing assumptions, imposing the Modigliani–Miller adjustment $w_t=k_t^u(1-\tau l_t)$ leads to a contradiction if $\tau l_t(k_t^u-r_{f,t})\ne 0$ at any date (Theorem 2.14). This does not refute Modigliani–Miller under its own financing assumptions.

*Lean:* [`MarketValueFinancingInputs`](AdjustmentFormulas.lean#L181) · [`marketValueFinancing_pricingStep`](AdjustmentFormulas.lean#L151) · [`milesEzzell_from_unlevered`](AdjustmentFormulas.lean#L225) · [`milesEzzell_from_wacc`](AdjustmentFormulas.lean#L246) · [`milesEzzell_equity_adjustment`](AdjustmentFormulas.lean#L260) · [`milesEzzell_tcf_adjustment`](AdjustmentFormulas.lean#L289) · [`modiglianiMiller_adjustment_inconsistent`](AdjustmentFormulas.lean#L334)

## 10. Market-value financing over an infinite horizon

### Which cash flows stay fixed when we compare prices?

Section 4 compares two prices for the same payments. Here a change in the proposed price changes the amount borrowed and thus next period's tax saving. Two proposed levered prices need not price the same levered cash flows. Moving the saving to the left, as in Section 9, restores a common payment stream: $C^u$.

**A deterministic example.** Take $r_f=1/5$, $\tau=l=1/2$ and $C_t^u=3/20$. The adjusted gross factor is $23/20$. For every $c\geq 0$ put

$$
V_t^l=1+c(23/20)^t,\qquad D_t=V_t^l/2.
$$

Substitution gives $(23/20)V_t^l=3/20+V_{t+1}^l$. Ordinary risk-free discounting divides by $(6/5)^n$. Since $(23/20)/(6/5)=23/24$, both the discounted firm value and the discounted debt tend to zero. This holds for every $c$. Discounting instead at the adjusted rate gives

$$
\lim_{n\to\infty}\frac{V_{t+n}^l}{(23/20)^n}=c(23/20)^t.
$$

Only $c=0$ makes this limit zero. No uncertainty is needed. The adjustment holds throughout the family; the rate alone does not determine the price. This differs from Section 4's example, which compares two probability measures for a fixed payment stream.

### Existence and uniqueness

For the adjusted recursion the relevant Q-condition is

$$
\lim_{T\to\infty}\frac{E_t^Q[V_T^l]}
{\prod_{j=t}^{T-1}(1+r_{f,j}(1-\tau l_j))}=0.
$$

With nonzero adjusted gross factors, any two adapted integrable prices satisfying that recursion and this condition coincide. Indeed, subtracting the recursions cancels the common unlevered payment. The discounted expected difference at any later date equals today's difference. Its limit is zero.

To construct a price, assume deterministic conditional growth $g_j^Q$ for the unlevered payment under $Q$. If the following sums converge at every date, set

$$
A_t^l=\sum_{s=t+1}^{\infty}\prod_{j=t}^{s-1}
\frac{1+g_j^Q}{1+r_{f,j}(1-\tau l_j)},\qquad V_t^l=A_t^l C_t^u.
$$

Separating the first payment proves the recursion. The tails of the convergent sums give the adjusted Q-condition. This construction establishes existence for the adjusted equation; it does not construct a risk-neutral measure.

For constant parameters, put $b=r_f(1-\tau l)$. If $0\leq 1+g^Q\lt 1+b$, the value is $(1+g^Q)C_t^u/(b-g^Q)$. Strictly positive payments and $1+g^Q\gt 0$ give a strictly positive price. Positivity of payments is not needed to compare two transversal prices.

When the unlevered payment identity gives $1+g^Q=(1+g)(1+r_f)/(1+k^u)$, positive gross factors and the Miles–Ezzell formula turn $g^Q\lt b$ into $g\lt w$. This is a convergence test for the construction, not a substitute for the boundary condition on an arbitrary candidate price.

*Lean:* [`ordinary_transversality`](MilesEzzellDeterministicExample.lean#L65) · [`debt_ordinary_transversality`](MilesEzzellDeterministicExample.lean#L103) · [`adjusted_continuation_dcf`](MilesEzzellDeterministicExample.lean#L80) · [`milesEzzell_values_eq_iff_adjusted_transversality`](MilesEzzellUniqueness.lean#L49) · [`milesEzzell_variable_value_exists`](MilesEzzellExistence.lean#L163) · [`milesEzzell_constant_value_exists`](MilesEzzellExistence.lean#L188) · [`milesEzzell_growth_condition_iff`](MilesEzzellExistence.lean#L217)

### Passing from one cost of capital to the other

**WACC-transversality** under $P$ means

$$
\lim_{T\to\infty}\frac{E_t^P[V_T^l]}{\prod_{j=t}^{T-1}(1+w_j)}=0.
$$

This and the adjusted Q-condition have different denominators and expectations. They coincide as conditions if the two recursions assign the same present value to each individual unlevered payment, by Section 4. We must not assume that conclusion in order to derive the adjustment.

The two perpetual proofs retain the one-period pricing and integrability hypotheses. Both start from martingale-like unlevered payments under $P$, nonnegative gross growth, positive gross factors for the given subjective rate and nonzero adjusted gross factors. In each direction the two deterministic sums for the price-dividend ratios must converge at every date.

| Given | Subjective boundary condition | Risk-neutral boundary condition | Derived |
|---|---|---|---|
| Deterministic unlevered cost | P-transversality of the unlevered price | Adjusted Q-condition for the levered price | Deterministic WACC |
| Deterministic WACC and adjusted pricing | WACC-transversality of the levered price | Ordinary Q-transversality of the unlevered price | Deterministic unlevered cost |

In each row, the first valuation gives a deterministic price-dividend ratio and thus a change of measure for the next unlevered payment. This determines its growth under $Q$. The second valuation gives the other price-dividend ratio, allowing the same comparison of total payoffs as in Section 9.

Miles and Ezzell (1985, pp. 1488–1489, eqs. 19–22) pass from a finite sum to a level perpetuity with constant expected future firm values. Here we state separately the convergence and transversality hypotheses used in the infinite-horizon proofs.

*Lean:* [`milesEzzell_perpetual_from_unlevered`](PerpetualAdjustmentProof.lean#L269) · [`milesEzzell_perpetual_from_wacc_of_adjusted_pricing`](PerpetualAdjustmentProof.lean#L330) · [`milesEzzell_residual_identity`](MilesEzzellResidual.lean#L108)

## 11. The Miles–Ezzell adjustment in continuous time

*Research note. The following calculation is not yet formalized in Lean.*

Suppose debt is continuously rebalanced to maintain the deterministic ratio $l_t$. How much does the firm distribute to all investors per unit of time? Write $c_t^l=\delta_t V_t^l$ for this payment rate. If the two firms differ only by the interest tax saving, the unlevered firm pays $c_t^u=c_t^l-\tau r_{f,t}l_t V_t^l$. To obtain its payout yield we must divide by **its own** market value.

Löffler (2004, Section C, Theorem 2) values the interest tax savings through $T$. Assume deterministic continuous risk-free rates, payout yields of the levered firm and debt ratios. Under the risk-neutral dynamics of the paper, assume the levered value discounted at the net rate $r_f-\delta$ is a true martingale. Its conditional mean, discounted at the risk-free rate, is then the current levered value times the payout discount factor. Integrating the tax savings, assuming conditional Fubini applies, gives

$$
TS_t=V_t^l L_t,\qquad
L_t=\int_t^T \tau r_{f,s}l_s \exp\left(-\int_t^s\delta_u\,du\right)ds.
$$

Here $T$ ends the tax savings under consideration. It need not be the end of the firm's life. If these savings account for the entire difference in values, APV gives $V_t^u=(1-L_t)V_t^l$. For positive values the unlevered payout yield is therefore

$$
\delta_t^u=\frac{c_t^u}{V_t^u} =\frac{\delta_t-\tau r_{f,t}l_t}{1-L_t}.
$$

Why does this distinction matter for equation (12) of the paper? Let $\mu_t^i$ denote the instantaneous expected rate of capital gain under $P$, excluding payments. The product rule applied to the APV identity gives equal relative volatilities and

$$
\mu_t^l-\mu_t^u=\frac{L'_t}{1-L_t}.
$$

Adding the same $\delta_t$ to both capital gains preserves this difference, as in equation (12). To compute each firm's expected **total return**, however, we add its own payout yield. Differentiating the integral gives $L'_t=\delta_t L_t-\tau r_{f,t}l_t$. Hence the difference in payout yields exactly offsets the difference in capital gains:

$$
\delta_t^u-\delta_t=\frac{L'_t}{1-L_t},
\qquad k_t^u=\mu_t^u+\delta_t^u=\mu_t^l+\delta_t=k_t^{TCF}.
$$

WACC combines the unlevered payment with the levered value, just as in Section 8. Thus

$$
k_t^{WACC}=\mu_t^l+\frac{c_t^u}{V_t^l}=k_t^u-\tau r_{f,t}l_t.
$$

For constant parameters and a positive levered payout yield, taking the upper integration limit to infinity gives $L=\tau r_f l/\delta$, provided the infinite-horizon tax shield is priced by that integral. In this case the two payout yields coincide.

## 12. References

Section and theorem numbers refer to the book unless a paper is named. The Lean statements specify the hypotheses used here, including those for the infinite-horizon extensions.

- Kruschwitz, L. and A. Löffler (2027). *Stochastic Discounted Cash Flow: Firm Valuation in a Discrete-Time Asset Pricing Framework*. Springer, Chapters 1–2.
- Laitenberger, J. and A. Löffler (2006). [The structure of the distributions of cash flows and discount rates in multiperiod valuation problems](https://doi.org/10.1007/s00291-005-0001-8). *OR Spectrum* 28, 289–299, Propositions 1–2.
- Fernández, P. (2004). [The Value of Tax Shields and the Risk of the Net Increase of Debt](https://www.iese.edu/media/research/pdfs/DI-0544-E.pdf). IESE Working Paper 544, eq. (12).
- Fernández, P. (2005). Reply to “Comment on the Value of Tax Shields Is Not Equal to the Present Value of Tax Shields”. *Quarterly Review of Economics and Finance* 45, 188–192, eq. (16a).
- Löffler, A. (2004). [Zwei Anmerkungen zu WACC](https://www.wiwiss.fu-berlin.de/fachbereich/bwl/pruefungs-steuerlehre/loeffler/forschung/Loeffler_2004_-_ZfB_-_WACC.pdf). *Zeitschrift für Betriebswirtschaft* 74, 933–942, Section C, Theorem 2.
- Myers, S. C. (1974). [Interactions of Corporate Financing and Investment Decisions: Implications for Capital Budgeting](https://doi.org/10.1111/j.1540-6261.1974.tb00021.x). *Journal of Finance* 29, 1–25.
- Miles, J. A. and J. R. Ezzell (1980). [The weighted average cost of capital, perfect capital markets, and project life: A clarification](https://doi.org/10.2307/2330405). *Journal of Financial and Quantitative Analysis* 15, 719–730.
- Miles, J. A. and J. R. Ezzell (1985). Reformulating tax shield valuation: A note. *Journal of Finance* 40, 1485–1492.

## 13. Guide to the Lean source files

The links above point to individual declarations. To read the proofs in context, start with the following modules.

| Section | Modules |
|---|---|
| 1. Market pricing | [`DiscountedGains`](DiscountedGains.lean) · [`MarketPricing`](MarketPricing.lean) · [`RiskNeutralValuation`](RiskNeutralValuation.lean) |
| 2. Costs and finite sums | [`CostOfCapital`](CostOfCapital.lean) · [`DiscountFactors`](DiscountFactors.lean) · [`ContinuationValue`](ContinuationValue.lean) · [`MarketValue`](MarketValue.lean) · [`Corollaries`](Corollaries.lean) |
| 3. Conditional growth and payments | [`MartingaleCashFlows`](MartingaleCashFlows.lean) · [`ProportionalValue`](ProportionalValue.lean) · [`LaitenbergerLoeffler`](LaitenbergerLoeffler.lean) · [`CashFlowChangeOfMeasure`](CashFlowChangeOfMeasure.lean) · [`ValuationEquivalence`](ValuationEquivalence.lean) |
| 4. Boundary conditions | [`Transversality`](Transversality.lean) · [`DeflatedTransversality`](DeflatedTransversality.lean) · [`DCFValueUniqueness`](DCFValueUniqueness.lean) · [`TermwiseTransversality`](TermwiseTransversality.lean) · [`PerpetualEquivalences`](PerpetualEquivalences.lean) · [`GordonGrowth`](GordonGrowth.lean) |
| 4. Examples and sufficient conditions | [`PositiveMartingaleExample`](PositiveMartingaleExample.lean) · [`ConstantCostCounterexample`](ConstantCostCounterexample.lean) · [`BoundedPriceDividend`](BoundedPriceDividend.lean) · [`PerpetualAdjustmentProof`](PerpetualAdjustmentProof.lean) |
| 5. Tax and default-free debt | [`FirmIncomeTax`](FirmIncomeTax.lean) · [`TaxShield`](TaxShield.lean) |
| 6–7. Tax shields, Fernández and Myers | [`TaxShield`](TaxShield.lean) |
| 8. Payments, values and rates | [`TaxedValuation`](TaxedValuation.lean) |
| 9. Finite-life adjustments | [`AdjustmentFormulas`](AdjustmentFormulas.lean) |
| 10. Infinite-life financing | [`MilesEzzellDeterministicExample`](MilesEzzellDeterministicExample.lean) · [`MilesEzzellExistence`](MilesEzzellExistence.lean) · [`MilesEzzellUniqueness`](MilesEzzellUniqueness.lean) · [`PerpetualAdjustmentProof`](PerpetualAdjustmentProof.lean) · [`MilesEzzellResidual`](MilesEzzellResidual.lean) |
