# External sources

The one place for external credit: the formalisations, packages and texts this library depends on
or has learned from. For each, what was taken, how (a dependency, a port, a design idea, an
alignment of the corpus) and where it lives in the library.

**The rule.** An external formalisation is a source, not a template. Where the library designs in
its own idiom it cites by name and takes no code. Where it ports code, the module header names the
original author and the licence is kept (see Martin below).

## Mathlib and BrownianMotion

The library is built on Mathlib and on BrownianMotion, the formalization of Brownian motion and
stochastic integration led by Rémy Degenne. Both are dependencies, pinned in `lake-manifest.json`,
not ported code. Mathlib supplies measure theory, conditional expectation, martingales and convex
analysis; BrownianMotion supplies the Brownian motion, filtrations and the stochastic-integration
infrastructure that `MathFinLib/Probability/Brownian/` extends. Where a statement is already in
either, the library uses it rather than restating it.

## Saporito, *Stochastic Processes*

Yuri F. Saporito, *Stochastic Processes*. The stochastic-processes part of the benchmark
(for example `martingales.json`, `continuous_martingales.json`, `brownian_motion.json` and
`stochastic_calculus.json`) follows its chapters; each entry's `reference` names the source. This is an alignment of statements to a textbook, not a port; the proofs are in
`MathFinLib/Probability/`.

## Martin, AmericanPutConvexity and ButterflyFreeSVI

Robert Martin's [AmericanPutConvexity](https://github.com/robertmartin8/AmericanPutConvexity)
(Apache-2.0) and the manuscript *Log-convexity of the exercise boundary of an American put option*
are ported into `MathFinLib/Models/BlackScholes/American/`, with the module headers naming Martin as
author. The same repository, at commit `5dabcb0`, with the manuscript *Hypertranscendence of the
American put exercise boundary*, is the source of the analyticity and hypertranscendence modules
(`American/{Geometry,Hypertranscendence}/`, `American/Stopping/Smoothness/` and
`Probability/Analysis/Parabolic/QuantitativeHopf.lean`), pruned to what the headline proof uses.
The results, their statements and their provenance are on
[`american-put-boundary.md`](american-put-boundary.md).

His [ButterflyFreeSVI](https://github.com/robertmartin8/ButterflyFreeSVI) is ported into
`MathFinLib/Models/ModelFree/SVI/`: the polynomial-sign certificate that characterises when the
Black–Scholes call with a raw SVI volatility is convex in the strike. The modules carry Martin's name
and the landmark `MathFinLib.SVI.extendedCertificateFormula_iff_bsSmile_convex` records its scope.

**Licence.** The upstream ButterflyFreeSVI repository carries no licence file. The grant is
Robert Martin's reply on [#174](https://github.com/formal-applied-math/mathfinlib/issues/174),
in answer to the maintainer's offer to port the certificate under this repository's Apache-2.0
licence: "Apache-2.0 is fine with me." The port is therefore Apache-2.0, and the headers keep Martin's
copyright. A LICENSE file upstream would make the grant self-standing, but the library does not
wait on one.

## Menon, MindFormal

Anoop R. Menon's [MindFormal](https://github.com/anoopmenon9/mindformal) (Apache-2.0; "MindFormal,
the Lean formalization of One Mind. Copyright 2026 Anoop R. Menon") carries a ported slice of
BrownianMotion with proofs of the two statements of Doob's Lᵖ inequality in continuous time
that BrownianMotion's `StochasticIntegral/DoobLp` leaves `sorry`, unchanged. The proof
is ported into `MathFinLib/Probability/Martingales/DoobLp.lean` (from MindFormal v1.0.0, commit
`f21542b`), whose header names Menon as author and whose docstring lists what changed: the
inequalities are stated for non-negative right-continuous submartingales, with the martingale
statements of the source as corollaries. The discrete-time inequality `maximal_ineq_Lp` and the continuous-time
Brownian bound `E[sup_{s ≤ t} B_s²] ≤ 4t` are now instances of it. MindFormal in turn carries a
ported copy of this library for its Itô integral.

The `BrownianFiltration` of MindFormal (independent Brownian motions on one filtration, with the joint future
increments independent of the past) is ported as `IsBrownianFamily`
(`MathFinLib/Probability/Brownian/Ito/Filtered/BrownianFamily.lean`): it replaces `IndependentPair`,
and the independent pair is the family on `Fin 2`. Its finite-state Itô formula
(`finiteRowIto_boundedGradient`) is the model of `CommonIto.ito_formula`, Itô's formula for a
finite state driven by the family (drift plus `∑ⱼ ∫ bⁱʲ dBⱼ`, correction
`½ ∑ ∂ᵢₖf ∑ⱼ bⁱʲ bᵏʲ`), and its `localizedRowIto`, a cutoff of the test function stopped where the
state leaves a ball, is the model of `ito_formula_localised` (`CommonItoLocal.lean`). Argument
ported, encodings not: the library's exit time, Itô integrals and `ItoProc` replace the row
structures of the source. The modules that carry the argument name Menon in `Authors:`.

The reflected-path chain is ported from the same commit, onto this library's objects rather than
MindFormal's encodings. Modules whose header names Menon (`Authors: Anoop R. Menon, Raphael Coelho`)
and what each took:

* `MathFinLib/Probability/Brownian/Reflected/Skorokhod.lean`: the Skorokhod map at the zero floor
  (`Skorokhod.lean`, `ReflectedProcess.lean`) with the running-maximum regulator, its Lipschitz
  bound in the supremum norm and the product map; changed: uniqueness of the regulator is proved
  by a last-contact argument on the difference of two regulators instead of MindFormal's
  comparison of two solutions of the reflected integral equation, and `reflection_comp` is new.
* `MathFinLib/Probability/Brownian/Reflected/ReflectedODE.lean`: the reflected Picard map for a
  Lipschitz drift and a continuous driver, its iterated contraction and the unique fixed point
  (`ReflectedODE.lean`, `ReflectedContraction.lean`); changed: the scalar equation is the
  one-coordinate case of the vector one, and the horizon is a compact interval of `ℝ`.
* `MathFinLib/Probability/Brownian/Reflected/ReflectedOUPath.lean`,
  `ReflectedOUGaussian.lean`, `ReflectedOUHalfNormal.lean`: the integrating factor, the clock,
  the clocked Brownian motion and the half-normal law (`ReflectedOU/`); changed: the Wiener
  integral is identified with the pathwise integral through
  `MathFinLib/Probability/Brownian/Wiener/WienerIntegralByParts.lean` and `WienerIntegralCut.lean`
  (Riemann sums, cut-off kernels) in place of the Itô filtration of the source, and the law is stated as the
  pushforward of a Gaussian by `abs`.
* `MathFinLib/Probability/Brownian/Reflected/BrownianDrawup.lean` and
  `MathFinLib/Probability/Gaussian/GaussianAbsTail.lean`: the time reversal of a Brownian motion, the
  reflected endpoint as the maximum of the reversed increments, and the half-normal tail
  (`BrownianTimeReversal.lean`, `HalfNormal.lean`); changed: the tail is derived from this
  library's reflection principle.

Partly ported: the scalar reflected SDE at the zero floor with Lipschitz coefficients
(`ReflectedLipschitzSDE`): the Picard map `Γ(x₀ + ∫b(Z) + ∫σ(Z) dB)` on the library's filtered SDE
layer, contracting in the band energy through Doob's inequality up to each band
(`CommonPathCLM.lintegral_iSup_itoContinuousMod_le`) and the 2-Lipschitz bound of the Skorokhod map, with predictability of `Γ` on
the almost surely continuous modifications (`PredictableModification`, `ReflectedProcess`).
Not ported: the vector equation with floors and caps (`IntervalReflection`), which needs a
vector SDE layer the library does not have.

## Bilokon, *The Contract Is Not the Model* (2026)

Paul Bilokon, *The Contract Is Not the Model: Proof-Carrying Exotic Derivatives
and the Economics of Model Risk*, working paper, 9 August 2026. Mathematical
Finance, Department of Mathematics, Imperial College London.
Code: <https://github.com/thalesians/lean_contracts>, Apache-2.0.

**Taken** (as ideas, credited in every `MathFinLib/Contracts/*.lean` docstring): the
"contract is not the model" thesis; the five-layer decomposition; contract-semantic
risk as a named category; unmodelled clauses as first-class data; the
lifecycle-as-state-machine design — not yet built, and when it is, it is built as
Bilokon's design.

**Not taken:** no code. Our type design (typed underlying index, `ℝ≥0` time, a
single inductive), the measurability and adaptedness theorems, and the reduction
of reified instruments to our existing Black–Scholes closed forms have no
counterpart in the source.

**Onward credit:** that paper builds on Peyton Jones, Eber and Seward (2000);
Bahr, Berthold and Elsman (2015); Annenkov (2018); and Arusoaie et al. (Findel).
Cite the tradition, not only the nearest author.

**In the code:** the `## Source` blocks in `MathFinLib/Contracts/*.lean` (gated by
`tests/test_values.py::test_contracts_cite_source`); `metadata.reference` on every
`mf-contract-*` corpus entry (gated by
`test_contracts_corpus_entries_cite_source`);
`docs/specs/2026-08-16-contracts-tower-design.md` section 6.

## Ito, AFP `Actuarial Mathematics`

Yosuke Ito's entry in the Archive of Formal Proofs, in particular its `Survival_Model` theory, is
the source for the classical result set of the actuarial survival layer. The design and the
Lean are the library's, and `MathFinLib/Insurance/SurvivalModel.lean` lines its declarations up with
the AFP names for readers coming from Isabelle. The statements of `SurvivalRelations.lean` (survival
relations, deferred mortality, the curtate future lifetime and its law), `LifeExpectancy.lean`
(complete, curtate and temporary expectations of life) and `SurvivalForce.lean` (the force of
mortality and the survival function rebuilt from it) follow the entry's theorems in the theory
`Survival_Model`; the proofs are written in Lean from the mathematics, with Mathlib's conditional
measure, layer-cake formula and dominated convergence in place of the entry's measure-theoretic
infrastructure, and the entry is credited in each module docstring. See the module docstrings in
`MathFinLib/Insurance/`.

## Nagy, *From Itô to Black–Scholes* (2026)

Tamás Nagy, *From Itô to Black–Scholes: A Machine-Verified Derivation in Lean 4*, SSRN working
paper 6336503, March 2026. The paper has earlier Lean proofs of the discrete Itô formula (Theorem
3.1), of the drift of the logarithm of geometric Brownian motion (Theorem 5.2) and of the
fundamental theorem for a market with two states (Theorems 7.1 to 7.3).

Until December 2026 three modules here adapted the Lean printed in the paper. They have since been
replaced. The market with two states is now a case of the market with finitely many states, with a
condition on signs and unique weights (`MathFinLib/Pricing/FTAP/FTAPTwoState.lean`). The discrete Itô
formula is proved in time and space by induction on the number of steps, and the formula for a
function of space is a case of it (`MathFinLib/Probability/Discrete/DiscreteIto.lean`). The drift of
the log-price is computed from the derivatives of the logarithm
(`MathFinLib/Probability/Brownian/Ito/ItoLemma2D.lean`). The modules cite the paper as the earlier
Lean proof.

## Pusceddu and Bartoletti, automated market makers

Daniele Pusceddu and Massimo Bartoletti, *Formalizing Automated Market Makers in the Lean 4 Theorem
Prover*, FMBC 2024 ([doi](https://doi.org/10.4230/OASIcs.FMBC.2024.5), code at
[lean4-amm](https://github.com/dpusceddu/lean4-amm)), with the theory of Bartoletti, Chiang and
Lluch-Lafuente, *A theory of Automated Market Makers in DeFi* (2022).
`MathFinLib/Markets/DeFi/ConstantProductAMM.lean` follows their constant-product invariant, swap
output, invariant preservation and arbitrage gain, stated for real reserves and one pair. No Lean
was copied.

## Garry, LevyStochCalc

Christian Garry's [LevyStochCalc](https://github.com/cgarryZA/LevyStochCalc) (Apache-2.0) is where the
fields of the Poisson random measure in `MathFinLib/Probability/Jumps/PoissonRandomMeasure.lean` were
consulted, after Applebaum's Definition 2.3.1. LevyStochCalc v0.1.1 proves the compensated Poisson
isometry for processes (`itoLevyIsometry`); the isometry in `MathFinLib/Probability/Jumps/` is proved
separately, and its modules cite Garry's.
