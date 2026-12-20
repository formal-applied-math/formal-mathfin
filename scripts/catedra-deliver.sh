#!/usr/bin/env bash
# Deliver one cátedra chair run (.github/workflows/catedra.yml, step "Deliver"), from the
# repository root, after the chair has left its work in the tree.
#
#   CHAIR TARGET MODEL RUN_URL T [ISSUE]  T is the directory holding `result.json`, the
#                                         `claude -p --output-format json` result
#
# `python3 -m tools.verify.catedra ending` reads how the run ended, before anything is pushed:
# - --check runs without push credentials. Check the staged candidate before delivering it.
# - a partial result goes to the attempt log and issue, without a source PR;
# - it used its turn budget first: its row (`nothing`) goes in the log, nothing else;
# - anything else (a crash, no result, a malformed report): nothing is delivered and the script
#   fails, so the run is red.
# A row goes on the pull request when there is one, or else on the `catedra/log` branch, rebuilt
# from main with the rows main lacks, whose one open pull request collects them.
#
# `origin` and `gh` are whatever the caller set up: the workflow points them at GitHub with
# MAIN_PR_TOKEN; tests/test_catedra_deliver.py points them at a local bare repository and a
# stand-in `gh`.
set -euo pipefail
: "${CHAIR:?}" "${TARGET:?}" "${T:?}"
ISSUE="${ISSUE:-}"

if [ "${1:-}" = --check ]; then
  # The runner executes this from its clean archive, with the candidate as cwd.
  test -z "$(git diff --cached --name-only)"
  for f in catedra-report.json catedra-comment.md; do
    test ! -L "$f"
  done
  (cd "$T/chair-base" && python3 -m tools.verify.catedra ending "$T/result.json" \
    --report "$OLDPWD/catedra-report.json") > "$T/ending.json" || {
    echo "::error::the $CHAIR run on $TARGET is not delivered"
    exit 1
  }
  if [ "$(jq -r .keep "$T/ending.json")" = true ]; then
    changes=()
    library=()
    drafts=()
    api=()
    git ls-files --modified --others --exclude-standard --deduplicate -z > "$T/files"
    while IFS= read -r -d '' path; do
      case "$path" in
        catedra-report.json|catedra-comment.md) continue ;;
        MathFinLib/*.lean) library+=("$path") ;;
        MathFinLibFrontier/*.lean) drafts+=("$path") ;;
        MathFinLibTest/*.lean) if [ -f "$path" ]; then api+=("$path"); fi ;;
        MathFinLib.lean|MathFinLibFrontier.lean|MathFinLibTest.lean|MathFinLibExamples/*.lean|\
        Catedra/*.lean|comparator/*.json|benchmarks/*.json|docs/*.md|docs/blueprint_frontier.toml|\
        docs/research-problems/problems.json|README.md) ;;
        *) echo "::error::unexpected chair edit: $path"; exit 1 ;;
      esac
      test ! -L "$path"
      changes+=("$path")
    done < "$T/files"
    if [ "${#changes[@]}" -gt 0 ]; then
      git --literal-pathspecs add -A -- "${changes[@]}"
      git diff --cached --check
    fi
    outcome=$(jq -r .outcome "$T/ending.json")
    if [ "$outcome" != proof ] && ! git diff --cached --quiet -- MathFinLib MathFinLib.lean \
        MathFinLibTest MathFinLibTest.lean MathFinLibExamples benchmarks Catedra; then
      echo "::error::only a verified proof may deliver library changes"
      exit 1
    fi
    case "$outcome" in
      statement)
        test "$CHAIR" = formalizer
        test "${#drafts[@]}" -gt 0 || { echo 'missing draft'; exit 1; }
        for draft in "${drafts[@]}"; do
          PYTHONPATH="$T/chair-base" python3 -P -m tools.verify.draft_gates "$draft" --timeout 900
        done ;;
      proof)
        test "$CHAIR" = prover
        test "${#library[@]}" -gt 0 || { echo 'missing library proof'; exit 1; }
        test "${#api[@]}" -gt 0 || { echo 'missing downstream test'; exit 1; } ;;
      *)
        if [ "${#drafts[@]}" -gt 0 ]; then echo 'unexpected draft'; exit 1; fi ;;
    esac
    if [ "${#changes[@]}" -gt 0 ]; then
      (cd "$T/chair-base" && python3 -m tools.verify.catedra pick --chairs "$CHAIR" \
        --target "$TARGET") > "$T/rechecked.json"
      bash "$T/chair-base/scripts/catedra-verify.sh" "$outcome"
      git diff --exit-code --quiet
      (cd "$T/chair-base" && python3 -m tools.verify.catedra pick --chairs "$CHAIR" \
        --target "$TARGET") > "$T/after.json"
      cmp "$T/rechecked.json" "$T/after.json"
      if [ "${GITHUB_EVENT_NAME:-}" = schedule ]; then
        latest=$(gh api "repos/$GITHUB_REPOSITORY/commits/main" --jq .sha)
        if [ "$latest" != "$GITHUB_SHA" ]; then
          echo "::error::main advanced while the chair worked. Recheck the candidate on the new base."
          exit 1
        fi
      fi
    fi
  fi
  git write-tree > "$T/checked-tree"
  exit 0
fi

: "${MODEL:?}" "${RUN_URL:?}"
test "$(git write-tree)" = "$(cat "$T/checked-tree")"
for f in catedra-report.json catedra-comment.md; do
  rm -f "${T:?}/$f"
  if [ -f "$f" ]; then mv "$f" "$T/"; fi
done
OUTCOME=$(jq -r .outcome "$T/ending.json")
NOTE=$(jq -r .note "$T/ending.json")
TOKENS=$(jq -r '.tokens // empty' "$T/ending.json")
KEEP=$(jq -r .keep "$T/ending.json")
SLUG=$(printf '%s' "$TARGET" | tr -c 'A-Za-z0-9-' '-')

PR=""
COMMENT=""
if [ "$KEEP" = true ] || [ "$OUTCOME" = partial ]; then
  if [ ! -s "$T/catedra-comment.md" ]; then
    printf '%s chair, model: %s.\n\n%s\n' "${CHAIR^}" "$MODEL" "$NOTE" > "$T/catedra-comment.md"
  fi
  if [ "$KEEP" = true ] && ! git diff --cached --quiet; then
    BRANCH="catedra/$CHAIR-${SLUG#-}-${RUN_URL##*/}"
    git checkout -q -b "$BRANCH"
    git commit -q -m "$CHAIR on $TARGET: $OUTCOME" -m "$NOTE"
    git push -q origin "$BRANCH"
    { echo "$CHAIR run on $TARGET (model $MODEL, run $RUN_URL)."; echo;
      echo "outcome: $OUTCOME. $NOTE"
      if [ "$OUTCOME" = proof ]; then echo; cat "$T/links.md"; fi
      echo; echo "Independent values review and maintainer decision pending."
    } > "$T/pr.md"
    PR=$(gh pr create --head "$BRANCH" --draft --title "$CHAIR on $TARGET: $OUTCOME" --body-file "$T/pr.md")
    printf '\nPull request: %s\n' "$PR" >> "$T/catedra-comment.md"
  fi
  printf '\nRun: %s\n' "$RUN_URL" >> "$T/catedra-comment.md"
  if [ -n "$ISSUE" ]; then
    COMMENT=$(gh issue comment "$ISSUE" --body-file "$T/catedra-comment.md")
  fi
fi
if [ "$KEEP" != true ]; then
  echo "::warning::$NOTE"
  git checkout -q -- .
  git clean -qfd
fi
LINK="${PR:-${COMMENT:-$RUN_URL}}"

if [ -z "$PR" ]; then
  git fetch -q origin main
  git checkout -q -B catedra/log origin/main
  previous=""
  remote_log=$(git ls-remote --heads origin refs/heads/catedra/log)
  if [ -n "$remote_log" ]; then
    git fetch -q origin catedra/log
    previous=$(git rev-parse FETCH_HEAD)
    git show FETCH_HEAD:docs/research-problems/attempts.jsonl > "$T/log.jsonl"
    grep -vxF -f docs/research-problems/attempts.jsonl "$T/log.jsonl" \
      >> docs/research-problems/attempts.jsonl || true
  fi
fi
PYTHONPATH="$T/chair-base" python3 -P -m tools.verify.catedra log --chair "$CHAIR" --model "$MODEL" --target "$TARGET" \
  ${ISSUE:+--issue "$ISSUE"} --outcome "$OUTCOME" --note "$NOTE" \
  ${TOKENS:+--tokens "$TOKENS"} --link "$LINK"
git add docs/research-problems/attempts.jsonl
git commit -q -m "attempt log: $CHAIR on $TARGET, $OUTCOME"
if [ -n "$PR" ]; then
  git push -q origin HEAD
else
  git push -q --force-with-lease="refs/heads/catedra/log:$previous" origin catedra/log
  if [ -z "$(gh pr list --head catedra/log --state open --json number -q '.[].number')" ]; then
    gh pr create --head catedra/log --title "attempt log" \
      --body "Attempts with no delivered library change. Merge when convenient."
  fi
fi
