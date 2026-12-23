#!/usr/bin/env python3
"""Checks for the lab. Run: python3 lab/test_lab.py   (about 20 seconds)

The C kernels are compared with slow, independent NumPy formulas, the exact minimum with brute
force, and the search with three known values.
"""
import itertools, json, math, pathlib, subprocess, sys, tempfile
import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from natlat import Law, LN2, survivors  # noqa: E402


def H(cells):
    v = np.asarray(list(cells), float)
    v = v[v > 0]
    return float(-(v * np.log2(v)).sum())


def marg(states, weights, key):
    out = {}
    for s, w in zip(states, weights):
        out[key(s)] = out.get(key(s), 0.0) + w
    return out.values()


def ref_code_score(law, labels, mode="max"):
    st = [law.states[s] for s in law.support]
    p, n = law.p, law.n
    hz = H(marg(range(law.S), p, lambda s: labels[s]))
    tc = sum(H(marg(range(law.S), p, lambda s: (st[s][i], labels[s]))) - hz for i in range(n)) - (H(p) - hz)
    red = [H(marg(range(law.S), p, lambda s: (survivors(st[s], D), labels[s])))
           - H(marg(range(law.S), p, lambda s: survivors(st[s], D))) for D in law.dsets]
    return tc + (max(red) if mode == "max" else sum(red))


def ref_latent_score(law, q, mode="max"):
    st = [law.states[s] for s in law.support]
    n, k = law.n, q.shape[1]
    pairs = [(s, y) for s in range(law.S) for y in range(k)]
    w = [law.p[s] * q[s, y] for s, y in pairs]
    hy = H(marg(pairs, w, lambda t: t[1]))
    hxy = H(w)
    tc = sum(H(marg(pairs, w, lambda t: (st[t[0]][i], t[1]))) - hy for i in range(n)) - (hxy - hy)
    red = []
    for D in law.dsets:
        rest = lambda s: survivors(st[s], D)
        h_y_given_rest = H(marg(pairs, w, lambda t: (rest(t[0]), t[1]))) - H(marg(range(law.S), law.p, rest))
        red.append(h_y_given_rest - (hxy - H(law.p)))
    return tc + (max(red) if mode == "max" else sum(red))


def partitions(S):
    lab = [0] * S

    def rec(s, nb):
        if s == S:
            yield list(lab)
            return
        for b in range(nb + 1):
            lab[s] = b
            yield from rec(s + 1, nb + 1 if b == nb else nb)

    yield from rec(1, 1)


def main():
    rng = np.random.default_rng(7)
    checks = 0
    cases = [(a, mode, dl) for a in ([2, 2], [2, 3], [2, 2, 2], [3, 2, 2], [2, 2, 2, 2], [2, 2, 2, 2, 2])
             for mode in ("max", "sum") for dl in (None, 1)]
    for alph, mode, dl in cases:
        if True:
            N = int(np.prod(alph))
            p = rng.dirichlet(0.7 * np.ones(N))
            if N > 8:
                p[rng.choice(N, N - 8, replace=False)] = 0
                p /= p.sum()
            law = Law(alph, p, mode=mode, deletion=dl)
            assert law.m == (len(alph) // 2 if dl is None else dl)
            for _ in range(5):                       # code scores
                lab = rng.integers(0, 3, law.S)
                assert abs(law.code_score(lab) - ref_code_score(law, lab, mode)) < 1e-9
            for k in (1, 2, 4):                      # latent scores and gradients
                th = rng.standard_normal((law.S, k))
                q = law.latent_table(th, k)
                assert abs(law.latent_score(th, k) - ref_latent_score(law, q, mode)) < 1e-9
                v, g = law.latent_score(th, k, beta=20.0, grad=True)
                e = 1e-6
                for j in rng.choice(law.S * k, min(6, law.S * k), replace=False):
                    d = np.zeros(law.S * k); d[j] = e
                    num = (law.latent_score(th.ravel() + d, k, beta=20.0) - law.latent_score(th.ravel() - d, k, beta=20.0)) / (2 * e)
                    assert abs(num - g[j]) < 1e-5, (alph, mode, k, num, g[j])
            if law.S <= 8:                           # exact minimum against brute force
                T, code = law.T_exact()
                brute = min(ref_code_score(law, lab, mode) for lab in partitions(law.S))
                assert abs(T - brute) < 1e-9, (alph, mode, T, brute)
                assert abs(law.code_score(code) - T) < 1e-9
            checks += 1
    # identities
    law = Law([2, 2, 2], rng.dirichlet(np.ones(8)))
    st = law.states
    tc_x = sum(H(marg(range(8), law.p, lambda s: st[s][i])) for i in range(3)) - H(law.p)
    assert abs(law.code_score([0] * 8) - tc_x) < 1e-9            # the constant code scores TC(X)
    assert abs(law.latent_score(np.zeros(8), 1) - tc_x) < 1e-9   # and so does the constant latent
    # known values (lower bounds on the binary constants; see README)
    known = [([2, 2], "sum", [0.4654, 0.0557, 0.0542, 0.4247], 1.80),
             ([2, 2], "max", [0.4207, 0.0002, 0.1573, 0.4218], 2.83),
             ([2, 2, 2], "max", [0.0161, 0.0103, 0.005, 0.2508, 0.2769, 0.2038, 0.0837, 0.1533], 3.68)]
    for alph, mode, p, floor in known:
        p = np.array(p) / sum(p)
        r = Law(alph, p, mode=mode).ratio(np.random.default_rng(0), restarts=12, ks=(2, 3, 4, 5))[0]
        assert r > floor, (alph, mode, r)
    # the certifier's exact bound sits just below the float ratio
    with tempfile.TemporaryDirectory() as tmp:
        p = np.array(known[2][2]) / sum(known[2][2])
        law = Law([2, 2, 2], p)
        r, T, tau, lat, code = law.ratio(np.random.default_rng(0), restarts=12, ks=(2, 3, 4, 5))
        f = pathlib.Path(tmp) / "r.json"
        f.write_text(json.dumps({"alph": [2, 2, 2], "mode": "max", "p": p.tolist(),
                                 "latent_q": law.latent_table(lat[1], lat[2]).tolist()}))
        out = subprocess.run([sys.executable, str(pathlib.Path(__file__).with_name("certify.py")), str(f)],
                             capture_output=True, text=True, check=True).stdout
        cert = json.loads(f.with_suffix(".cert.json").read_text())
        assert 0.97 * r < cert["ratio_lower_bound_decimal"] < 1.03 * r, (r, cert["ratio_lower_bound_decimal"])
    print(f"all lab checks passed ({checks} random systems, 3 known values, 1 certificate)")


if __name__ == "__main__":
    main()
