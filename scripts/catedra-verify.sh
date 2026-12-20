#!/usr/bin/env bash
# Called from the trusted archive, after staging only permitted source paths. Regenerate
# derived files here. The chair cannot supply ledger rows, tests in tests/, or a lakefile.
set -euo pipefail
: "${T:?}"
outcome=${1:?}
preview=()
python3 -B -I "$T/chair-base/tools/replay/records.py" "$T/chair-base"
if [ "$outcome" = proof ]; then
  python3 -m tools.verify.axiom_audit_gen --write
  git add -- MathFinLib/AxiomAuditGen.lean
fi
before=$(git write-tree)
lake build
git diff --quiet
test "$(git write-tree)" = "$before"
if [ "$outcome" = proof ]; then
  lake exe blueprint_export MathFinLib.Blueprint > "$T/export.json"
  lake exe mathfinlib_index "$T/candidate-index.json" 2
  PYTHONPATH="$T/chair-base" python3 -P -m tools.verify.proof_obligation "$T"
  preview=(--proposed-pr "$T/links.md")
  cp "$T/export.json" docs/blueprint_nodes.json
  git add -- docs/blueprint_nodes.json
  git diff --cached --no-renames --name-only -z --diff-filter=ACMT -- 'MathFinLib/*.lean' |
    lake env bash "$T/chair-base/scripts/kernel-replay.sh"
  if grep -q '"chain_beyond_r3_indexed_permille"' ratchet.json; then
    lake exe mathfinlib_index "$T/frontier-index.json" 1 MathFinLibFrontier
    python3 -m tools.verify.decl_index check-frontier "$T/frontier-index.json"
  fi
  python3 -m tools.verify.ratchet check --index "$T/candidate-index.json"
  python3 -m tools.verify.decl_index check "$T/candidate-index.json"
  python3 -m tools.verify.decl_diff decl-index.json "$T/candidate-index.json"
  LEDGER_EXEC_LOCAL=1 python3 -m tools.verify.ledger verify --stale --exec
  git add -- verification_ledger.json
fi
python3 tools/blueprint_render.py
python3 -m tools.formalization_yaml --write
git add -- docs/blueprint.md formalization.yaml Palomar/*/formalization.yaml
git diff --cached --check
candidate=$(git write-tree)
python3 -m pytest tests/ -q
python3 -m tools.verify.ledger status
python3 -m tools.formalization_yaml --check
python3 -m tools.verify.blueprint_issues check --branch "${preview[@]}"
test "$(git write-tree)" = "$candidate"
