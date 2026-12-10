#!/usr/bin/env bash
# Deliver one cátedra chair run (.github/workflows/catedra.yml, step "Deliver"), from the
# repository root, after the chair has left its work in the tree.
#
#   CHAIR TARGET MODEL RUN_URL T [ISSUE]  T is the directory holding `result.json`, the
#                                         `claude -p --output-format json` result
#
# `python3 -m tools.verify.catedra ending` reads how the run ended, before anything is pushed:
# - the chair reported: its edits become a pull request, its comment goes on the issue, its row
#   goes in the attempt log;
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
: "${CHAIR:?}" "${TARGET:?}" "${MODEL:?}" "${RUN_URL:?}" "${T:?}"
ISSUE="${ISSUE:-}"

for f in catedra-report.json catedra-comment.md; do
  rm -f "${T:?}/$f"
  if [ -f "$f" ]; then mv "$f" "$T/"; fi
done
if ! python3 -m tools.verify.catedra ending "$T/result.json" --report "$T/catedra-report.json" \
    > "$T/ending.json"; then
  echo "::error::the $CHAIR run on $TARGET is not delivered; its log is $RUN_URL"
  exit 1
fi
OUTCOME=$(jq -r .outcome "$T/ending.json")
NOTE=$(jq -r .note "$T/ending.json")
TOKENS=$(jq -r '.tokens // empty' "$T/ending.json")
KEEP=$(jq -r .keep "$T/ending.json")
SLUG=$(printf '%s' "$TARGET" | tr -c 'A-Za-z0-9-' '-')

PR=""
COMMENT=""
if [ "$KEEP" = true ]; then
  if [ ! -s "$T/catedra-comment.md" ]; then
    printf '%s chair, model: %s.\n\n%s\n' "${CHAIR^}" "$MODEL" "$NOTE" > "$T/catedra-comment.md"
  fi
  if [ -n "$(git status --porcelain)" ]; then
    BRANCH="catedra/$CHAIR-${SLUG#-}-${RUN_URL##*/}"
    git checkout -q -b "$BRANCH"
    git add -A
    git commit -q -m "$CHAIR on $TARGET: $OUTCOME" -m "$NOTE"
    git push -q origin "$BRANCH"
    { echo "$CHAIR run on $TARGET (model $MODEL, run $RUN_URL)."; echo;
      echo "outcome: $OUTCOME. $NOTE"; } > "$T/pr.md"
    PR=$(gh pr create --head "$BRANCH" --title "$CHAIR on $TARGET: $OUTCOME" --body-file "$T/pr.md")
    printf '\nPull request: %s\n' "$PR" >> "$T/catedra-comment.md"
  fi
  printf '\nRun: %s\n' "$RUN_URL" >> "$T/catedra-comment.md"
  if [ -n "$ISSUE" ]; then
    COMMENT=$(gh issue comment "$ISSUE" --body-file "$T/catedra-comment.md")
  fi
else
  echo "::warning::$NOTE"
  git checkout -q -- .
  git clean -qfd
fi
LINK="${PR:-${COMMENT:-$RUN_URL}}"

if [ -z "$PR" ]; then
  git fetch -q origin main
  git checkout -q -B catedra/log origin/main
  if git fetch -q origin catedra/log 2>/dev/null; then
    git show FETCH_HEAD:docs/research-problems/attempts.jsonl > "$T/log.jsonl"
    grep -vxF -f docs/research-problems/attempts.jsonl "$T/log.jsonl" \
      >> docs/research-problems/attempts.jsonl || true
  fi
fi
python3 -m tools.verify.catedra log --chair "$CHAIR" --model "$MODEL" --target "$TARGET" \
  ${ISSUE:+--issue "$ISSUE"} --outcome "$OUTCOME" --note "$NOTE" \
  ${TOKENS:+--tokens "$TOKENS"} --link "$LINK"
git add docs/research-problems/attempts.jsonl
git commit -q -m "attempt log: $CHAIR on $TARGET, $OUTCOME"
if [ -n "$PR" ]; then
  git push -q origin HEAD
else
  git push -q -f origin catedra/log
  if [ -z "$(gh pr list --head catedra/log --state open --json number -q '.[].number')" ]; then
    gh pr create --head catedra/log --title "attempt log" \
      --body "rows of scheduled chair runs that changed nothing in the library. merge when convenient."
  fi
fi
