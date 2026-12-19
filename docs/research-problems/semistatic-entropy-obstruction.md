# An entropy obstruction for semistatic FTAP

This example concerns [MF-OP-005](https://github.com/formal-applied-math/formal-mathfin/issues/330),
the trading criterion for the finite-entropy calibration hypothesis in equation (1.3) of
[Nutz, Wiesel and Zhao](https://www.math.columbia.edu/~mnutz/docs/MartingaleSchroedingerBridges.pdf#page=3).
It gives a bounded two-date price process with a unique calibrated equivalent martingale
measure of infinite relative entropy. The target terminal law is already the reference
terminal law.

For each integer $n \ge 1$, take disjoint intervals
$I_n=[2^{-n},3\cdot 2^{-(n+1)}]$. Let $Y$ take values at the two endpoints of
$I_n$, and let $X$ take the two interior points at one-quarter and three-quarters
of its length. The trading information is $\mathcal F_0=\sigma(X)$ and
$\mathcal F_1=\sigma(X,Y)$. The reference law $P$ gives block $n$ mass $2^{-n}$ and its
two initial points equal conditional mass. At each initial point it sends
$Y$ to the farther endpoint with probability $\epsilon_n=e^{-2^n}$ and to the
nearer endpoint with probability $1-\epsilon_n$. Set $\nu=P_Y$.

Any law $Q$ equivalent to $P$ stays on the four pairs in each block. The
martingale condition forces its farther-endpoint probability to be $1/4$
at both initial points. Calibration $Q_Y=\nu$ fixes the block masses and
gives the two terminal endpoints equal conditional masses. With these
transition probabilities, equality of the two terminal masses forces equality
of the two initial masses in each block. This specifies $Q$ uniquely.
All four transition pairs retain positive probability in each block, so
$Q$ is equivalent to $P$.

Their block and initial-point probabilities coincide. The relative entropy is
therefore
$$
 H(Q\mid P)=\sum_{n\ge1}2^{-n}
 D\!\left(\operatorname{Bern}(1/4)\,\middle\|\,\operatorname{Bern}(\epsilon_n)\right).
$$
Each binary divergence is at least $2^n/4-h(1/4)$, where
$h(a)=-a\log a-(1-a)\log(1-a)$. The sum diverges.

A bounded predictable stock holding and an integrable static payoff of $Y$
have zero net expected gain under $Q$. Equivalence then excludes ordinary
semistatic arbitrage for this class of trades. This example shows the need
for an entropy-sensitive condition even when the vanilla option prices under
the reference law already agree with the calibration target.

The Lean result `MathFin.noSemistaticArbitrage_of_calibrated` formalizes the
no-arbitrage implication used here. The countable construction and entropy
calculation above are a mathematical proof in prose.
