#!/usr/bin/env bash
# TRUSTED. Prints the seal: one hash that changes if any trusted file, or the list itself, changes.
# Compare it with the seal recorded outside the repository before trusting a result.
set -euo pipefail
cd "$(dirname "$0")/.."
sha256sum --quiet -c TRUSTED.sha256
# The live workflow, when present, must be the trusted one and the only one.
if [ -e .github ]; then
  others=$(find .github -mindepth 1 -not -path '.github/workflows' -not -path '.github/workflows/check.yml' || true)
  [ -z "$others" ] || { echo "unexpected files under .github/:"; echo "$others"; exit 1; }
  if [ -e .github/workflows/check.yml ]; then
    [ ! -L .github/workflows/check.yml ] && cmp -s ci/check.yml .github/workflows/check.yml \
      || { echo ".github/workflows/check.yml differs from the trusted ci/check.yml"; exit 1; }
  fi
fi
echo "seal $(sha256sum TRUSTED.sha256 | cut -c1-64)"
