#!/usr/bin/env bash
# MAINTAINER ONLY. Freezes the trusted files: writes TRUSTED.sha256 and prints the seal.
# Run after a deliberate change to the challenge, never as part of solving it.
set -euo pipefail
cd "$(dirname "$0")/.."
[ -f lake-manifest.json ] || lake update
sha256sum lean-toolchain lakefile.toml lake-manifest.json Challenge/A3.lean.in Check/Verify.lean \
  scripts/answer.py scripts/scan_solution.py scripts/check.sh scripts/changed_paths.sh \
  scripts/bootstrap.sh scripts/seal.sh scripts/selftest.py GOAL.md AGENTS.md .gitignore \
  ci/check.yml > TRUSTED.sha256
scripts/seal.sh
