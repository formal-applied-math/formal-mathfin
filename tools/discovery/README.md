# Private research in financial mathematics

An operator can give a research remit or ask for a specific result from a source.
The output is a private research record. It can contain a rejected conjecture, a
counterexample, partial progress, or an assembled change ready for a maintainer to read.
Nothing here publishes a proof, labels an issue, changes a schedule or merges a branch.

Use a full Linux clone with the [private author's prerequisites](../replay/README.md).
Fetch the current main branch, use the project's Python test environment and put the
notebook in a new directory **outside** any checkout. The location should have a private
parent directory. Keep that directory until the investigation is closed. It also holds
the exact declaration index and dependency sources obtained for the main commit.

## Start with a question

Write a short remit in a text file. For example, ask where a bound on a pricing input
would give a genuinely useful guarantee on a decision, including at degenerate inputs.
Name any conventions that must be preserved. Provide the verified contributor name for
new files. Existing attribution is preserved. The owner must still verify attribution.

```sh
python3 -m tools.discovery start "$work/notebook" \
    --remit "$work/remit.txt" --contributor "$contributor" --max-calls 24
python3 -m tools.discovery status "$work/notebook"
python3 -m tools.discovery resume "$work/notebook" --wait-lean 900
```

Add `--author` and `--reader` to choose the engine of each role, for example
`--author claude/claude-sonnet-5-6`. The author proposes and drafts. The reader selects, checks the
translation and judges. Add `--pin` to keep the notebook's base while main moves. A pinned
result needs a recheck on the current main before any handoff. A call the provider refuses is not
counted, and `resume` repeats it. See the [queue's notes](../replay/README.md#choose-the-engine).

To work from a particular paper, add `--source "$work/excerpt.txt"` to **start**.
Supply a self-contained excerpt with the actual theorem, assumptions, notation and
source reference. The operator chooses the excerpt. There is no automatic access to
the rest of the paper. Remits and excerpts are sent to the configured model provider.
Give only material authorized for this use. For a transfer test, `--exclude` takes a
JSON array of modules held out of consideration. Archive it with the protocol.

Add `--prepare-only` to stop once the formal specification and its hidden application
are frozen. A subsequent resume uses the remaining budget. Start permits 13 to 32
calls for the entire notebook. Thirteen covers only the shortest design path, two
independent searches, a possible synthesis, one submission, three readings and one
challenge. A revision can use up this allowance. The limit counts model turns, including
reservations. It does not bound tokens or money. Each interactive turn separately
limits elapsed time and Lean requests.

Create `STOP` in the notebook to pause at a step boundary. After the active step has
settled, move the marker aside to resume. Use the same code and base. A reservation
without a validated response needs investigation. It never triggers a blind paid retry.
A changed main, index, design, code or sealed review invalidates continuation. Keep the
old run and start a new experiment if its premises have changed. Status returns zero
only for a complete private handoff. An incomplete investigation returns 3 and an
operational pause can return 2. Inspect the notebook and queue records before deciding
whether the interruption is recoverable.

## What the evidence means

1. The agenda lists public blueprint results in modules directly imported by full
   entries. The verification budget covers at most three affected entries per problem.
   The research catalogue remains visible, including problems missing mathematical
   objects. These problems are not automatically reduced to easier statements.
2. For discovery, the proposer studies three different modules and cites literal
   source text. For a specified theorem it proposes three possible encodings and
   quotes the supplied source. A separate editor may reject every option. A quotation
   establishes where the text came from. The mathematical correspondence needs review.
3. The designer writes a closed proposition and an economic consequence. The proof of
   the consequence has to work with the proposed proposition as a hypothesis and fail
   with the chosen existing theorem substituted. Failure for a different calling
   convention alone is weak evidence. The independent reader must look for this.
   A separate Lean sweep tries elementary closures, contradictions and refutations.
   A deterministic heartbeat timeout alone permits one retry of the same scratch
   diagnostics at one million heartbeats per example. Both runs are recorded.
   An inconclusive retry stops the investigation. Proof budgets stay unchanged.
   Failure to find one gives no proof of consistency or novelty.
4. A reader sees just the Lean type and the base. A different reading compares its
   reconstruction to the original remit, source, proposal and use. Any revision needs
   new controls and readings. Only acceptance freezes a job. The authors see the
   reviewed specification. They do not see the hidden application. This measures
   formalization at the design stage and proving at the solver stage. A human-designed
   blind assignment can instead use the [private queue](../replay/README.md).
5. Two independent searches try different arguments. A separate Lean file tests the
   exact scratch theorem against the closed type and its negation. A checked negation
   blocks positive submission. A different type counts as a fragment, even if an adapter
   could finish the proof. When neither search closes the claim but at least one fragment
   checks, a third turn tries to supply the missing implication. Unchecked results never
   supply proof evidence. A final author must integrate and expose the result in the
   existing library, with full examples and a worked application.
6. Verification checks the API, the hidden proof and its direct dependency, the public
   example, corpus, axioms, kernel replay, index, blueprint, ledger and repository gates.
   Economics, reuse and style readers examine the same assembled bytes. Only unanimous
   advancement permits a new Lean experiment using the result. A human still checks
   whether that experiment distinguishes a meaningful economic boundary.

The design and the solver share a budget. Their evidence is in `turn-*/receipt.json`,
`design-*/`, `jobs/handoff.json` and `jobs/investigation/state.json`. Raw transcripts,
source material, tracker snapshots and candidates are private. Copying a patch out of
the notebook does not carry its verdict to a different base. The records detect drift
under a trusted operator. They are not signatures against someone rewriting the archive.

## Deciding whether to rely on it

Report the entire frozen denominator, first and final submissions, refutations,
interventions, model calls, elapsed time and every unresolved objection. Distinguish
mathematical progress from review readiness. Count a human repair separately. Compare
against direct authors on the same untouched assignments, tools, time and financial
rubric before claiming parity. Reviews by separate sessions of one provider can share
the same blind spot. The maintainer decides on library value and research novelty.

The bounded automatic path extends an existing model and full benchmark. A new foundational
object, a large migration, an unsupported paper assumption or a large dependency footprint
calls for a separately scoped investigation. The notebook does not establish a literature
priority claim. It does not run the public chair or give approval for production.
