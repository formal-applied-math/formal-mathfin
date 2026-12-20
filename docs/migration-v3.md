# Upgrading to MathFinLib

MathFinLib is the new name of the Lean library previously published as `formal-mathfin`.
Version 3 uses one name for the package, import root and Lean namespace.

| Through v2.2.0 | v3 |
|---|---|
| Lake package `MathFin` | `MathFinLib` |
| `import MathFin` or `import MathFin.…` | `import MathFinLib` or `import MathFinLib.…` |
| `MathFin.bsCallPrice` | `MathFinLib.bsCallPrice` |
| `formal-applied-math/formal-mathfin` | `formal-applied-math/mathfinlib` |
| `formal-applied-math/formal-mathfin-theorems` | `formal-applied-math/mathfinlib-theorems` |
| `ghcr.io/formal-applied-math/mathfin-verify` | `ghcr.io/formal-applied-math/mathfinlib-verify` |
| `mathfin.toml`, `mathfin-verify`, `MATHFIN_*` | `mathfinlib.toml`, `mathfinlib-verify`, `MATHFINLIB_*` |
| `lake exe mathfin_index`, `lake exe mathfin_shake` | `lake exe mathfinlib_index`, `lake exe mathfinlib_shake` |

Use the Lake requirement in the [README](../README.md#building-and-using) and run
`lake update`, `lake exe cache get`, and `lake build` after migrating imports and qualified names.

This GNU `sed` command updates imports and qualified names in a downstream Lean file.

```sh
sed -i 's/\<MathFin\>/MathFinLib/g' MyProof.lean
```

The repository's `python3 -m tools.verify.migrate_mathfinlib rewrite` command updates references
on a branch that already has the new layout. Run its `stray` command to locate remaining names.
References to the old release can still use its tag and its original Lake package.

Existing clones can update the central repository remote with
`git remote set-url origin https://github.com/formal-applied-math/mathfinlib.git`.
Maintainers using the semantic ledger merge driver can install its renamed key with the commands
in [ledger_merge.py](../tools/verify/ledger_merge.py). The verification Compose project defaults to
`mathfinlib`. Pull the new image before starting the project.

Hugging Face's default configuration reads `mathfinlib-theorems.jsonl`. The dataset's earlier
revisions still contain their original Lean sources and theorem tables.

The [docs site](https://formal-applied-math.github.io/mathfinlib/) uses the new project path.
GitHub redirects repository URLs and Git remotes. Project Pages use their own URL rules, so update
bookmarks and published links that used the old site path. The concept DOI
[10.5281/zenodo.20477781](https://doi.org/10.5281/zenodo.20477781) continues to identify the library.
The theorem corpus IDs and blueprint labels carry forward.

## Pricing and probability changes after v3.0.0

All names below are relative to `MathFinLib`. The value of a contract and a real
function intended to calculate it have distinct names.

| Earlier API | Current API |
|---|---|
| `cirBondPrice`, `cirBondPrice_solves_pde`, `hasDerivAt_neg_log_cirBondPrice` | Replace `cirBondPrice` with `cirBondFormula` in each name. The Riccati equation and PDE identify a candidate. |
| `lookbackFloatingPrice` | `lookbackFloatingFormula` |
| `twoFactorBondPrice`, `twoFactorBondPrice_affine`, `twoFactorBondPrice_independent` | Replace `twoFactorBondPrice` with `twoFactorBondFormula` in each name. |
| `twoFactorBondPrice_eq` | `integral_exp_neg_twoFactorIntegratedRate` for the Gaussian integral. Use `Contracts.twoFactorBondPrice_eq_formula` for the unit-payment valuation. |
| `vanillaValue` | `discountedValue` |
| `discountedValue_eq_contract_value` | The contract value is now the definition. Use `discountedValue_eq_integral` for the old integral expression. |
| `escrowedCallValue` unfolded to `bsCallFormula` | The definition uses `bsCallPrice`. Apply `escrowedCallValue_eq_formula` for positive reduced spot, strike, volatility and maturity. |
| `ouSemigroup_comp` | Pass measurability and nonnegative times. For former inputs use `hc.measurable`, `ht.le` and `hs.le`. |
| `integrable_bdd_mul_shift` and `abs_ouSemigroup_le` | Supply measurability with `hc.measurable` if the payoff is continuous. |
| `integral_scaledHermite_vasicekShortRate … hn` with `hn : n ≤ 2` | Pass the degree `n` directly. All natural degrees are supported. |

The Gaussian lemmas `integral_add_div_gaussianReal`, `integral_add_sq_gaussianReal`
and `integrable_add_sq_gaussianReal` keep their names. For a direct import use
`MathFinLib.Probability.Gaussian.PolynomialStein`.

## Gaussian portfolio risk after v3.0.0

`expectedShortfall_portfolio_le_iff` and
`isMinOn_expectedShortfall_iff_isMinOn_dotProduct_mulVec` now take
`α ∈ Set.Ioo 0 1`. A caller with `hα : α ∈ Set.Ioo (1 / 2) 1` can pass
`⟨by linarith [hα.1], hα.2⟩`. The corresponding value-at-risk equivalences
still require a level strictly above the median.
