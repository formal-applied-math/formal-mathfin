#!/usr/bin/env bash
# Read NUL-delimited tracked Lean paths, inside lake env. Each module gets its own checker.
set -euo pipefail

modules=()
index=0
while IFS= read -r -d '' path; do
  case "$path" in
    MathFinLib/Examples.lean|MathFinLib/AxiomAudit*.lean|MathFinLib/Blueprint.lean) continue ;;
    MathFinLib/*.lean) ;;
    *) continue ;;
  esac
  index=$((index + 1))
  if (( index % ${SHARDS:-1} == ${SHARD:-0} )); then
    module=${path%.lean}
    modules+=("${module//\//.}")
  fi
done
total=${#modules[@]}
echo "shard ${SHARD:-0}/${SHARDS:-1}: checking $total modules"

failed=()
index=0
for module in "${modules[@]}"; do
  index=$((index + 1))
  echo "::group::$module ($index/$total)"
  start=$SECONDS
  if output=$(MATHFINLIB_REPLAY_MODULE="$module" timeout --kill-after=10s 3m \
      lean scripts/replay-module.lean < /dev/null) && [[ "$output" == "Kernel accepted $module" ]]; then
    echo "$module ok in $((SECONDS - start))s"
  else
    status=$?
    printf '%s\n' "$output"
    echo "::error::$module failed kernel replay (exit $status, $((SECONDS - start))s)"
    failed+=("$module")
  fi
  echo "::endgroup::"
done

if (( ${#failed[@]} )); then
  printf 'Failed kernel replay: %s\n' "${failed[@]}"
  exit 1
fi
echo "shard ${SHARD:-0}: $total modules replayed"
