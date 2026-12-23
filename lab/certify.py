#!/usr/bin/env python3
"""Turn a search result into exact bounds.

    python3 lab/certify.py lab/results/n3_2x2x2_max.json [--den 1000] [--latent-den 1000]

The law is rounded to rationals with denominator --den and the latent to denominator --latent-den.
For that rational law the script then proves, in exact integer arithmetic with outward-rounded
logarithms:

    T(p) >= T_lo      by checking every set partition of the support,
    tau(p) <= tau_hi  by evaluating the explicit rational latent,

so the constant for this number of variables is at least T_lo / tau_hi. This is a rigorous
computer-assisted bound and a precise target for a Lean proof. It is NOT something
scripts/check.sh accepts: only a Lean theorem is.
"""
import argparse, itertools, json, pathlib, sys
from decimal import Decimal, getcontext
from fractions import Fraction
import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from natlat import Law, deletion_sets, survivors  # noqa: E402

getcontext().prec = 60
SCALE = 10 ** 40
_ln = {}


def ln_bounds(a):
    """Integers (lo, hi) with lo <= ln(a) * SCALE <= hi. Decimal.ln is correctly rounded at 60
    digits, and the bounds are widened by one unit at 40 digits."""
    if a not in _ln:
        if a == 1:
            _ln[a] = (0, 0)
        else:
            v = int(Decimal(a).ln() * SCALE)
            _ln[a] = (v - 1, v + 2)
    return _ln[a]


def G(cells):
    """Bounds on sum a * ln(a) over positive integer cells, scaled by SCALE."""
    lo = hi = 0
    for a in cells:
        if a > 0:
            l, h = ln_bounds(a)
            lo += a * l
            hi += a * h
    return lo, hi


def partitions(S):
    lab = [0] * S

    def rec(s, nb):
        if s == S:
            yield lab
            return
        for b in range(nb + 1):
            lab[s] = b
            yield from rec(s + 1, nb + 1 if b == nb else nb)

    yield from rec(1, 1)


def rationalise(v, den):
    a = [int(round(x * den)) for x in v]
    a[max(range(len(a)), key=lambda i: a[i])] += den - sum(a)
    if min(a) < 0:
        raise SystemExit("rounding produced a negative entry; raise the denominator")
    return a


def tables(n, dsets, states, weights, labels, nlab):
    """Integer cell tables for (label), (X_i, label) and (X_{-D}, label) for each deletion set D."""
    z = [0] * nlab
    xi = [dict() for _ in range(n)]
    xm = [dict() for _ in dsets]
    for st, w, b in zip(states, weights, labels):
        z[b] += w
        for i in range(n):
            xi[i][(st[i], b)] = xi[i].get((st[i], b), 0) + w
        for d, D in enumerate(dsets):
            key = (survivors(st, D), b)
            xm[d][key] = xm[d].get(key, 0) + w
    return z, xi, xm


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("result")
    ap.add_argument("--den", type=int, default=1000)
    ap.add_argument("--latent-den", type=int, default=1000)
    ap.add_argument("--max-support", type=int, default=10)
    a = ap.parse_args()
    res = json.loads(pathlib.Path(a.result).read_text())
    if res.get("mode", "max") != "max":
        raise SystemExit("only the max objective is the challenge's objective")
    alph, n = res["alph"], len(res["alph"])
    # Results written before the half-deletion lab carry no "deletion" key: they are one-deletion.
    m = int(res.get("deletion", 1))
    dsets = deletion_sets(n, m)
    all_states = list(itertools.product(*[range(k) for k in alph]))
    P_full = rationalise(res["p"], a.den)
    keep = [s for s in range(len(all_states)) if P_full[s] > 0]
    states = [all_states[s] for s in keep]
    P = [P_full[s] for s in keep]
    S = len(states)
    if S > a.max_support:
        raise SystemExit(f"support {S} exceeds --max-support {a.max_support}")

    # A latent for the ROUNDED law: re-optimise in floats, then round its table.
    law = Law(alph, [Fraction(x, a.den) for x in P_full], deletion=m)
    rng = np.random.default_rng(0)
    warm = None
    if res.get("latent_q") is not None and len(res["latent_q"]) == S:
        q0 = np.maximum(np.asarray(res["latent_q"], float), 1e-9)
        warm = (0.0, np.log(q0).ravel(), q0.shape[1])
    lat = law.tau_upper(rng, restarts=24, ks=(2, 3, 4, 5), warm=warm)
    k = lat[2]
    Q = [rationalise(row, a.latent_den) for row in law.latent_table(lat[1], k)]
    cols = [y for y in range(k) if any(Q[s][y] for s in range(S))]
    Q = [[row[y] for y in cols] for row in Q]
    k = len(cols)

    # ---- tau(p) <= tau_hi : exact evaluation of the rational latent, common denominator DD ----
    DD = a.den * a.latent_den
    jstates, jw, jlab = [], [], []
    for s in range(S):
        for y in range(k):
            if Q[s][y]:
                jstates.append(states[s]); jw.append(P[s] * Q[s][y]); jlab.append(y)
    zy, xiy, xmy = tables(n, dsets, jstates, jw, jlab, k)
    gY, gXY = G(zy), G(jw)
    gX = G([p * a.latent_den for p in P])
    tc_hi = (n - 1) * gY[1] + gXY[1] - sum(G(xiy[i].values())[0] for i in range(n))
    red_hi = []
    for d, D in enumerate(dsets):
        marg = {}
        for st, p in zip(states, P):
            key = survivors(st, D)
            marg[key] = marg.get(key, 0) + p * a.latent_den
        gm, gmy = G(marg.values()), G(xmy[d].values())
        red_hi.append((gm[1] - gmy[0]) - (gX[0] - gXY[1]))
    tau_hi = Fraction(tc_hi + max(red_hi), DD * SCALE)

    # ---- T(p) >= T_lo : every set partition of the support, common denominator den ----
    gXd = G(P)
    gm_d = []
    for D in dsets:
        marg = {}
        for st, p in zip(states, P):
            key = survivors(st, D)
            marg[key] = marg.get(key, 0) + p
        gm_d.append(G(marg.values()))
    best, best_lab, count = None, None, 0
    for lab in partitions(S):
        count += 1
        z, xi, xm = tables(n, dsets, states, P, lab, S)
        tc_lo = (n - 1) * G(z)[0] + gXd[0] - sum(G(xi[i].values())[1] for i in range(n))
        red_lo = max(gm_d[d][0] - G(xm[d].values())[1] for d in range(len(dsets)))
        v = tc_lo + red_lo
        if best is None or v < best:
            best, best_lab = v, list(lab)
    T_lo = Fraction(best, a.den * SCALE)

    if tau_hi <= 0:
        raise SystemExit("the latent has score zero; nothing to certify")
    ratio = T_lo / tau_hi
    ln2 = Fraction(int(Decimal(2).ln() * SCALE), SCALE)
    claim = f"{(int(ratio * 1000) - 1) / 1000:.3f}"
    print(f"law: {n} variables, alphabets {alph}, support {S}, denominator {a.den}, deletion budget {m}")
    print(f"checked {count} partitions")
    print(f"T(p)   >= {float(T_lo / ln2):.9f} bits")
    print(f"tau(p) <= {float(tau_hi / ln2):.9f} bits   (latent with {k} values, denominator {a.latent_den})")
    print(f"constant for {n} variables >= {float(ratio):.6f}")
    if m == n // 2:
        print(f'a claim with margin: "lower": {{"{n}": "{claim}"}}   (needs a Lean proof to count)')
    else:
        print(f"deletion budget {m} is not this challenge's budget {n // 2}: not a claim for A3")
    out = pathlib.Path(a.result).with_suffix(".cert.json")
    out.write_text(json.dumps({
        "n": n, "deletion": m, "alphabets": alph, "common_alphabet_size": max(alph),
        "note": "Challenge laws use one alphabet Fin (k+1) for every variable: take k+1 = common_alphabet_size "
                "and give the unused states probability zero.",
        "law_denominator": a.den,
        "law": [{"state": list(st), "numerator": p} for st, p in zip(states, P)],
        "latent_values": k, "latent_denominator": a.latent_den,
        "latent": [{"state": list(st), "numerators": Q[s]} for s, st in enumerate(states)],
        "optimal_code": [{"state": list(st), "block": b} for st, b in zip(states, best_lab)],
        "partitions_checked": count,
        "T_lower_nats": str(Decimal(T_lo.numerator) / Decimal(T_lo.denominator)),
        "tau_upper_nats": str(Decimal(tau_hi.numerator) / Decimal(tau_hi.denominator)),
        "ratio_lower_bound": f"{ratio.numerator}/{ratio.denominator}",
        "ratio_lower_bound_decimal": float(ratio), "suggested_claim": claim,
    }, indent=1))
    print(f"written {out}")


if __name__ == "__main__":
    main()
