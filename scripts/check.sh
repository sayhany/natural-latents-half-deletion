#!/usr/bin/env bash
# TRUSTED. The one command that decides whether the current claims are proved.
# Deterministic; fails closed.
#
#   scripts/check.sh --quick   scan, build, statement match, axiom audit   (seconds once built)
#   scripts/check.sh           the above, then replays the solution modules in the kernel
#   scripts/check.sh --fresh   the above, then replays everything, dependencies included, in a
#                              fresh kernel (about eight minutes). This is what CI runs.
#
# A local run is for iteration. The verdict that counts is the `check` workflow on a pull
# request, which runs `--fresh` with this script taken from the base branch.
set -euo pipefail
cd "$(dirname "$0")/.."
quick=0; fresh=0
case "${1:-}" in
  --quick) quick=1 ;;
  --fresh) fresh=1 ;;
  "") ;;
  *) echo "usage: scripts/check.sh [--quick|--fresh]"; exit 2 ;;
esac
start=$SECONDS
step() { printf '== %s  [+%ss]\n' "$1" "$((SECONDS - start))"; }

step "1. trusted files unchanged"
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

step "2. no stray Lean files outside Solution/, Challenge/, Check/"
stray=$(find . -name '*.lean' -not -path './.lake/*' -not -path './Solution/*' \
  -not -path './Challenge/*' -not -path './Check/*' -not -path './Solution.lean' || true)
[ -z "$stray" ] || { echo "stray Lean files:"; echo "$stray"; exit 1; }
extra=$(find Challenge Check -type f -not -name 'A3.lean.in' -not -name 'A3.lean' -not -name 'Verify.lean' || true)
[ -z "$extra" ] || { echo "unexpected files in Challenge/ or Check/:"; echo "$extra"; exit 1; }

step "3. answer.json and the challenge statement"
claims=$(mktemp)
trap 'rm -f "$claims"' EXIT
python3 -I scripts/answer.py --claims-file "$claims"

step "4. static scan of the solution"
python3 -I scripts/scan_solution.py

step "5. dependencies are the pinned commits, unmodified"
[ -d .lake/packages/mathlib/.lake/build/lib ] || lake exe cache get
python3 -I - <<'PY'
import json, subprocess, sys
def git(d, *a):
    return subprocess.run(["git", "-C", d, *a], capture_output=True, text=True, check=True).stdout.strip()
for pkg in json.load(open("lake-manifest.json"))["packages"]:
    d = ".lake/packages/" + pkg["name"]
    head = git(d, "rev-parse", "HEAD")
    if head != pkg["rev"]:
        sys.exit(f"{d} is at {head}, the manifest pins {pkg['rev']}")
    dirty = git(d, "status", "--porcelain", "--untracked-files=all")
    if dirty:
        sys.exit(f"{d} has local changes:\n{dirty}")
PY

step "6. build (the Lean kernel checks every proof)"
lake build --log-level=error Challenge Solution

step "7. statement match and axiom audit"
out=$(lake env lean Check/Verify.lean 2>&1) || { echo "$out"; exit 1; }
echo "$out" | grep -E 'CHECK (PASS|FAIL|DONE)' || true
while read -r thm stmt; do
  echo "$out" | grep -qF "CHECK PASS: $thm proves $stmt" \
    || { echo "not verified: $thm : $stmt"; exit 1; }
done < "$claims"
n=$(wc -l < "$claims" | tr -d ' ')
echo "$out" | grep -qF "CHECK DONE: $n claim(s) verified" \
  || { echo "the verifier and answer.json disagree on the number of claims"; exit 1; }

if [ "$quick" = 1 ]; then
  echo
  python3 -I scripts/answer.py --report --verified
  echo "QUICK PASS  [$((SECONDS - start))s]  (no kernel replay; run scripts/check.sh before reporting a result)"
  exit 0
fi

step "8. replay the solution modules in the kernel"
mods=""
while IFS= read -r f; do
  m=${f#./}; m=${m%.lean}
  if [ -f ".lake/build/lib/lean/$m.olean" ]; then mods="$mods ${m//\//.}"; fi
done < <(find . \( -path './Solution.lean' -o -path './Solution/*.lean' \) -type f | sort)
[ -n "$mods" ] || { echo "no built solution modules found"; exit 1; }
case " $mods " in *" Solution "*) ;; *) echo "Solution.lean was not built"; exit 1 ;; esac
# One module at a time: each replay loads that module's whole import closure, and running them
# side by side multiplies the memory.
# shellcheck disable=SC2086
LEAN_NUM_THREADS=1 lake env leanchecker $mods

if [ "$fresh" = 1 ]; then
  step "9. replay every declaration, dependencies included, in a fresh kernel"
  lake env leanchecker --fresh Solution
fi

step "10. trusted files still unchanged"
sha256sum --quiet -c TRUSTED.sha256

echo
python3 -I scripts/answer.py --report --verified
if [ "$fresh" = 1 ]; then
  echo "PASS  [$((SECONDS - start))s]  (fresh-kernel replay of everything)"
else
  echo "PASS  [$((SECONDS - start))s]  (solution replayed in the kernel; CI adds the fresh replay of dependencies)"
fi
