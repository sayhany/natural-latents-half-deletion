# Dimension-Free Bounds for Half-Deletion Natural Latents (Lean 4)

A machine-checked Lean 4 proof resolving the dimension dependence of the stochastic-to-deterministic natural-latent constant under **half deletion** ($m = \lfloor n/2 \rfloor$) and establishing an $O(n/m)$ upper bound for every positive deletion budget $1 \le m \le n$.

Every definition of substance is imported unmodified from Satya Benson's [`satchlj/general_stoch_to_det`](https://github.com/satchlj/general_stoch_to_det) (pinned at commit `a82d50c`).

## Main Results (Kernel-Verified in Lean 4)

For a finite joint law $p$ on $n \ge 2$ variables $X = (X_1, \dots, X_n)$ and deletion budget $m = \lfloor n/2 \rfloor$:
- **Stochastic optimum:** $\tau_m(p) = \inf_Y \bigl[\operatorname{TC}(X \mid Y) + \max_{|D|=m} I(Y; X_D \mid X_{-D})\bigr]$
- **Deterministic optimum:** $T_m(p) = \min_{Z = \Gamma(X)} \bigl[\operatorname{TC}(X \mid Z) + \max_{|D|=m} H(Z \mid X_{-D})\bigr]$

Prior upstream work proved $T_m(p) \le C(n, m)\,\tau_m(p)$ with a factor containing $\binom{n}{m}^2$, which grows exponentially ($\sim 4^n\,\mathrm{poly}(n)$) at $m = \lfloor n/2 \rfloor$.

This repository proves:

1. **Dimension-free universal constant for half deletion (`A3Challenge.DimensionFree`):**
   $$2.76 < C(n, \lfloor n/2 \rfloor) \le 67.605 \quad \text{for every } n \ge 2.$$
   (Formally: `Solution.resolution`, `Solution.upper_growth`, `Solution.growth`.)
2. **General deletion-budget upper bound (`Solution.Coupling.upper`):**
   For every $n \ge 1$ and every positive budget $1 \le m \le n$,
   $$T_m(p) \le \left(1 + 29.6019 \cdot \frac{n}{m}\right) \tau_m(p)$$
   (with sharper small-$n$ coefficients via `Solution.Coupling.price`). Whenever a constant fraction $m = \alpha n$ of coordinates may be deleted, the determinization constant stays bounded independently of $n$ and alphabet sizes.
3. **Certified small-dimension bounds:**

| Variables $n$ | Budget $m$ | Strict Lower Bound | Upper Bound | Lean Theorems |
|---:|---:|---:|---:|---|
| 2 | 1 | $2.852$ (`713/250`) | $35.4075$ (`14163/400`) | `Solution.lower_2`, `Solution.upper_2` |
| 3 | 1 | $3.911$ (`3911/1000`) | $57.20929$ (`5720929/100000`) | `Solution.lower_3`, `Solution.upper_3` |
| 4 | 2 | $3.128$ (`391/125`) | $42.06848$ (`131464/3125`) | `Solution.lower_4`, `Solution.upper_4` |

## Companion Repositories

- **Single deletion ($m = 1$):** `natural-latents-one-deletion` proves the sharp linear growth $3n/10 < C(n, 1) \le 21.5n - 0.8$ and an arbitrary absolute gap ($T(p) > 1/7$ bit with $\tau(p) < \varepsilon$). Together, the two repositories show a sharp qualitative separation between single-coordinate deletion ($\Theta(n)$) and proportional deletion ($O(1)$).
- **Two variables ($n = 2$, sum redundancy):** `natural-latents-two-variable` proves $2.01582001 < C^* \le 5.447985627$ and seven structural theorems.

## Reading the Proof

- **[`Solution/Proof.md`](Solution/Proof.md):** Complete human-readable mathematical exposition of the survivor-block selection inequality $m(t+d) \le n(t+r)$, signed covariance/rank TV bound, directed shortfall and capped posterior grouping, shared Gumbel race, product-of-square-roots rounding ($4.6\,\operatorname{TC} + 6.6\,I$), finite certificates for $n \in \{2,3,4\}$, and the uniform disjoint-arms lower bound ($2.76$).
- **[`Challenge/A3.lean.in`](Challenge/A3.lean.in):** Frozen challenge definitions importing `satchlj/general_stoch_to_det`.
- **[`Solution.lean`](Solution.lean):** Top-level theorem statements and exports.
- **[`Check/Verify.lean`](Check/Verify.lean):** Trusted syntactic type-match and axiom auditor.

## Verification

All claims are checked by Lean's kernel against the frozen statement with no `sorry`, no `native_decide`, no custom axioms, and only `[propext, Classical.choice, Quot.sound]`:

```bash
scripts/check.sh --quick   # scan, build, statement match & axiom audit
scripts/check.sh           # plus leanchecker replay of Solution modules
scripts/check.sh --fresh   # plus fresh-kernel replay of all dependencies (CI mode)
```

`TRUSTED.sha256` pins all verification scripts, challenge definitions, `lakefile.toml`, `lake-manifest.json`, and the GitHub Actions workflow (`ci/check.yml` / `.github/workflows/check.yml`).

## AI Assistance & Provenance

This proof was developed using **AI-assisted theorem proving in Lean 4** (human problem design, frozen challenge harness, statement auditing, and direction; LLM-assisted proof search, Lean 4 formalization, and exposition drafting). Because every claimed theorem is mechanically verified by the Lean 4 kernel and audited by `scripts/check.sh` against unmodified upstream definitions, the mathematical validity of the results relies solely on the Lean 4 kernel and standard axioms rather than trust in any language model.

## License and Attribution

Licensed under the Apache License, Version 2.0 (see [`LICENSE`](LICENSE)). See [`NOTICE`](NOTICE) for full upstream credits.
