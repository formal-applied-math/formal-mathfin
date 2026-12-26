#!/usr/bin/env bash
set -euo pipefail
revision=$(git rev-parse HEAD)
run=$(gh run list --repo "$GITHUB_REPOSITORY" --workflow build.yml --branch main \
  --event push --commit "$revision" --limit 1 --json conclusion,databaseId \
  --jq '.[0] | select(.conclusion == "success") | .databaseId')
if [[ -z "$run" ]]; then
  echo "Waiting for a successful main build of $revision."
  if [[ "$GITHUB_EVENT_NAME" == workflow_dispatch ]]; then
    exit 1
  fi
  exit 0
fi
echo "revision=$revision" >> "$GITHUB_OUTPUT"
echo "run_id=$run" >> "$GITHUB_OUTPUT"
