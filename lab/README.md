# Lab: fast numerics for hunting hard laws

Nothing here is a proof and nothing here is trusted. It exists so that a conjecture can be tested
in seconds before any Lean is written. You may change or replace any of it.

## Commands

```sh
python3 lab/search.py --alph 2 2 2 --seconds 60            # three binary variables (budget 1)
python3 lab/search.py --alph 2 2 2 2 --support 9           # four binary variables, budget 2, 9-state supports
python3 lab/search.py --alph 2 2 2 2 --delete 1 --support 9   # the one-deletion score of A2, for comparison
python3 lab/search.py --alph 2 2 2 2 --start lab/results/n4_m2_2x2x2x2_max.json   # refine a stored law
python3 lab/certify.py lab/results/n4_m2_2x2x2x2_max.json --max-support 11   # exact rational bounds
python3 lab/test_lab.py                                    # checks the kernels (about 15 seconds)
```

The deletion budget defaults to the challenge's, `m = ⌊n/2⌋`. `--delete m` (and `Law(..., deletion=m)`)
selects another budget. Result files record their budget under `"deletion"`; files without that key
are one-deletion results from challenge A2, and `certify.py` treats them as `m = 1`. The kernels
handle up to 8 variables (`binom(8, 4) = 70` deletion sets).

The C kernels in `core.c` compile themselves on first use (`gcc`, OpenMP if available).

## What the numbers mean

For a law `p` and budget `m`, `natlat.Law` computes, with `D` over every set of `m` coordinates,

- `T_exact`: the true deterministic optimum, by enumerating every set partition of the support;
- `tau_upper`: the best stochastic score a local optimiser finds, so only an upper bound on `τ`.

`T_exact / tau_upper` is therefore a floating-point **lower** bound on the constant for that law.
A weak optimiser can only make the reported ratio too small, never too large.

`certify.py` rounds a law and a latent to rationals and redoes both bounds in exact integer
arithmetic with outward-rounded logarithms. Its output is a rigorous computer-assisted bound and a
precise target for a Lean proof: an explicit rational law, an explicit rational latent, the optimal
code, and the number of partitions that had to be ruled out.

## Speed

| Operation | Time |
|---|---|
| Exact `T`, 8 support states (4,140 partitions) | 0.3 ms |
| Exact `T`, 12 support states (4.2 million partitions) | 0.2 s |
| Stochastic score with gradient | 20 µs |
| `tau_upper`, 18 restarts | 60 ms |
| One full ratio for three binary variables | about 0.1 s |

Exact enumeration stops at 13 support states. Beyond that, `Law.T_local` gives an upper bound on
`T`, which proves nothing about the ratio.

## Stored results

`results/` holds the best laws found so far and their certificates. `search.py` overwrites a stored
result only with a better one for the same budget.

| Variables | Budget | Float ratio | Exact bound (`certify.py`) | Support | File |
|---|---|---|---|---|---|
| 4, binary | 2 | 2.782 | 2.768 | 9 after rounding | `results/n4_m2_2x2x2x2_max*` (about five minutes of search on two cores; surely not optimal) |

`results/a2_one_deletion/` holds the stale results of challenge A2 (budget 1). For 2 and 3
variables the A3 budget is also 1, so those two (2.824 and 3.785) are valid for A3 as well; the
four-variable one (4.131) is for budget 1 and says nothing about A3. See the README there.
