# AGENTS.md

Read `GOAL.md`. It is the whole task.

- You may edit `Solution.lean`, `Solution/`, `answer.json` and `lab/`. Every other file is trusted
  and hash-locked, and a pull request that touches one is rejected.
- The first `scripts/check.sh --quick` downloads prebuilt Mathlib and builds the pinned upstream
  library (about five minutes). After that only your own modules rebuild, so keep `Solution/` in
  small files and import the Mathlib modules you use, never `Mathlib` itself. Iterate with
  `scripts/check.sh --quick`; confirm with `scripts/check.sh`.
- A result exists only when the `check` workflow is green on a pull request. Never describe
  unverified work as proved.
- When an approach stalls, change approach inside the goal and keep going. Send a short update
  when a new claim passes or the direction changes.
