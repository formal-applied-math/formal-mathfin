## Summary

<!-- One paragraph: what theorem / doc / tooling change does this add, and why. -->

<!-- The blueprint node(s) this delivers or advances, on its own line (a bot reads it).
If it delivers a frontier node, tag the declaration in MathFinLib/Blueprint.lean with the same
label and remove the entry from docs/blueprint_frontier.toml in this PR. -->

Blueprint: thm:<node-label>

## Checklist

### Attribution

- [ ] New files name you on both the `Copyright` and the `Authors:` line, not a name copied from another module's header.
- [ ] Commits are authored under your own name, and you are listed under Contributors in `README.md`.

### For Lean proof contributions

- [ ] Proof lives in `MathFinLib/<Layer>/…/<Module>.lean`, not inlined in JSON (unless it's a single-line library wrapper).
- [ ] `@[expose] public section` present in the module after the docstring.
- [ ] `#print axioms <myTheorem>` shows only `[propext, Classical.choice, Quot.sound]` — no `sorryAx`.
- [ ] **`lake build && lake lint`** both exit cleanly. CI runs the linter and `lake build` does
      not — a green build alone will still go red on a missing `def` docstring or an unused
      argument. Every `def`, `structure` and `inductive` needs a doc comment.
- [ ] `./scripts/lean-check.sh MathFinLib/<Layer>/…/<Module>.lean` returns `"success": true`.
- [ ] For each new foundational result, link a named proof in `MathFinLibExamples/Applications/`
      that uses the public API to solve a further problem. State the inputs and limits.
- [ ] Benchmark re-export shim added (or updated) in `benchmarks/*.json`.
- [ ] Each new module connects to the library: it imports the library objects it reuses (or
      proves its own equal to them), and it is imported by another module or cited by a corpus
      entry (`tests/test_architecture.py`). Its imports point down the layers
      (`Probability/` → `Contracts/` → `Pricing/` → limbs; `tools/verify/layers.py`).
- [ ] `metadata.formalization_status` set to `full` / `library_wrapper` / `reduced_core` (never `placeholder` to merge).
- [ ] `description` states what the entry **proves**, not the textbook theorem it is named after,
      and carries any narrowing in that same field — `description` and `formalization_scope` are
      the only fields published to the HF dataset, so a limit stated only in the PR body or in
      `metadata.provenance` does not ship.
- [ ] If the result bears on an entry in `docs/open-problems.md`, that entry is reconciled in the
      same PR — the repo must not list a problem as open and prove it in the same tree.
- [ ] `docs/coverage.md` updated when an entry's status or scope changes.
- [ ] `python3 -m tools.verify.axiom_audit_gen --write` re-run (regenerates `MathFinLib/AxiomAuditGen.lean`).
- [ ] `python3 -m tools.verify.ledger status` exits 0 (all entries fresh).
- [ ] `docker compose -f docker/docker-compose.yml run --rm --entrypoint python3 verify -m pytest tests/ -q` passes.

### For documentation contributions

- [ ] No dead relative links introduced.
- [ ] File referenced from `docs/README.md` or the appropriate index if it is new.

### For Python tooling contributions

- [ ] Host-side, Python stdlib only (no new deps unless discussed).
- [ ] `pytest tests/` passes.

## Related issues

Closes #
