# Formalization Status

This project distinguishes two claims:

1. **Backend verification coverage:** active Lean code checks successfully.
2. **Faithful theorem formalization:** the checked statement closely matches the course theorem AND the proof is a real derivation, not a structural projection from an axiomatized conclusion.

The first claim is useful engineering evidence. The second is the academic claim. Do not collapse them.

## Status Vocabulary

- `full`: a faithful formal **derivation** of the textbook theorem from its hypotheses. The hypotheses must be encoded honestly (not the conclusion in disguise) and the proof must do real work — `ring`/`simp`/`rfl` on a structure-projection target does NOT qualify.
- `library_wrapper`: the active code directly invokes a named Lean library theorem whose statement matches the benchmark theorem. The library does the real work.
- `reduced_core`: the active code is honest but narrower than the textbook theorem. This includes:
  - Algebraic / analytic / distributional core checks (e.g., a constant-θ MGF identity behind Wald's exponential).
  - Lean specifications where the textbook conclusion is encoded as a structure field and the proof reads it off via projection. The structure pins down the textbook STATEMENT but does not derive the conclusion.
- `placeholder`: active prover code verifies but does not yet encode a meaningful formal statement of the textbook theorem.

For delivery claims, count only:

```text
full + library_wrapper
```

Report `reduced_core` and `placeholder` separately. **Spec-with-axiomatized-conclusion is `reduced_core`, not `full`.**

## Current Audit


### The continuous-funding limit (2026-11-30)

One `full` entry in `benchmarks/credit.json`. Corpus 935 → 936 (891 full before, 892 after;
909 → 910 delivery-ready).

- **`mf-continuous-funding-limit`** (`MathFin/Models/Credit/Funding.lean`): the deterministic
  continuous-funding limit — a payoff stream funded continuously at deterministic rate `f`
  against deterministic default intensity `lam` prices as the same stream read against the
  risky annuity kernel at rate `f`: `∫₀ᵀ c(s)·exp{−∫₀ˢ(f+lam)} ds = ∫₀ᵀ c(s)·e^{−fs}·
  hazardSurvival lam s ds` (`MathFin.Funding.stream_eq_riskyAnnuityWeighted`), the funded
  unit stream is the risky annuity at the funding rate `∫₀ᵀ exp{−∫₀ˢ(f+lam)} ds =
  Cox.cdsAnnuity f lam T` (`MathFin.Funding.unitStream_eq_cdsAnnuity`), and at flat funding
  and flat intensity the funded discount collapses to one rate with no hypotheses,
  `∫₀ᵀ e^{−(f+lam)s} ds = Cox.cdsAnnuity f (fun _ ↦ lam) T`
  (`MathFin.Funding.unitStream_const_eq_cdsAnnuity`). The funded discount lemma is
  `exp{−∫₀ˢ(f+lam)} = e^{−fs}·hazardSurvival lam s` (`Funding.fundedDiscount_eq`, private).
  This is the deterministic instance, at `t = 0`, of the funding-without-collateral limit
  `V̄_t(0;F) = E_t[∫_t^T Π(u,u+du)·exp{−∫_t^u (f⁺_v + λ^{C<I}_v) dv}]` printed in
  Pallavicini–Perini–Brigo §4.3.2; Hull ch. 9 defines FVA narratively and supplies no formula.
  Disclosed out of scope: stochastic funding rates or intensities, the recursive funding
  pricing equation under discrete funding dates, the on-default close-out term, and the
  funding valuation adjustment `FVA = V̄(C;0) − V̄(C;F)` (PPB §5); the source's conditional
  default intensity `λ^{C<I}` is modelled as a plain deterministic intensity. Axioms-clean,
  `full`.

### The 2026-11-25 merge
