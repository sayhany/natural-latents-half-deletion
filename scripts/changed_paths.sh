#!/usr/bin/env bash
# TRUSTED. A submission may change only Solution.lean, Solution/, answer.json and lab/.
# Usage: changed_paths.sh <base-ref> [<head-ref>]
set -euo pipefail
base="${1:?usage: changed_paths.sh <base-ref> [<head-ref>]}"
head="${2:-HEAD}"
# The diff runs on its own line so that a failure (for example no common ancestor) stops the script.
changed=$(git diff --name-only "$base"..."$head")
bad=$(printf '%s\n' "$changed" | grep -v -E '^(Solution\.lean|Solution/.*|answer\.json|lab/.*)$' | grep -v '^$' || true)
if [ -n "$bad" ]; then
  echo "Submission changes paths outside Solution.lean, Solution/, answer.json and lab/:"; echo "$bad"; exit 1
fi
# No symbolic links, submodules or Lean files smuggled into the free workspace.
modes=$(git ls-tree -r "$head" -- Solution.lean Solution answer.json lab | awk '$1 == "120000" || $1 == "160000" {print $4}')
if [ -n "$modes" ]; then echo "Symbolic links or submodules are not allowed:"; echo "$modes"; exit 1; fi
stray=$(git ls-tree -r --name-only "$head" -- lab | grep -E '\.(lean|olean|ilean)$' || true)
if [ -n "$stray" ]; then echo "Lean files are not allowed under lab/:"; echo "$stray"; exit 1; fi
echo "changed paths ok"
