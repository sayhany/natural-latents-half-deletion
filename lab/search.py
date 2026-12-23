#!/usr/bin/env python3
"""Search for laws with a large constant T / tau.

    python3 lab/search.py --alph 2 2 2 --seconds 120            # three binary variables
    python3 lab/search.py --alph 2 2 --mode sum --seconds 30     # regression: Lorell's objective
    python3 lab/search.py --alph 2 2 2 --start lab/results/x.json --seconds 60   # refine a result
    python3 lab/search.py --alph 2 2 2 2 --delete 1 --support 9     # the one-deletion score of A2

The deletion budget defaults to the challenge's, half of the variables rounded down.

Every ratio printed is a floating-point lower bound on the constant for that law (exact T, upper
bound on tau). It is evidence, not proof. Results go to lab/results/ as JSON for lab/certify.py.
"""
import argparse, json, multiprocessing as mp, os, pathlib, time
import numpy as np


def worker(args):
    alph, mode, seconds, seed, start, support, m = args
    os.environ["OMP_NUM_THREADS"] = "1"
    from natlat import law_from_logits
    rng = np.random.default_rng(seed)
    N = int(np.prod(alph))
    t0 = time.time()

    mask = np.zeros(N)
    if support and support < N and start is None:
        mask[rng.choice(N, N - support, replace=False)] = -np.inf   # these states get probability zero

    def ev(logits, warm=None, heavy=False):
        law = law_from_logits(alph, np.asarray(logits) + mask, mode, deletion=m)
        r, T, tau, lat, code = law.ratio(rng, restarts=24 if heavy else 4, ks=(2, 3, 4, 5) if heavy else (2, 3, 4), warm=warm)
        return r, law, T, tau, lat, code

    pool = []
    if start is not None:
        z = np.log(np.maximum(np.asarray(start, float), 1e-12))
        r = ev(z)
        pool.append((r[0], z, r[4]))
    while time.time() - t0 < seconds * 0.3 or not pool:
        conc = rng.choice([0.2, 0.5, 1.0, 3.0])
        z = np.log(rng.dirichlet(conc * np.ones(N)) + 1e-12)
        r = ev(z)
        pool.append((r[0], z, r[4]))
    pool.sort(key=lambda x: -x[0])
    pool = pool[:3]
    best = None
    for r0, z, lat in pool:
        cur, step, t1 = (r0, z, lat), 0.6, time.time()
        while time.time() - t1 < seconds * 0.7 / len(pool) and step > 0.01:
            cand = cur[1] + step * rng.standard_normal(N)
            r = ev(cand, warm=cur[2])
            if r[0] > cur[0] * 1.0005:
                cur = (r[0], cand, r[4])
            else:
                step *= 0.97
        r, law, T, tau, lat, code = ev(cur[1], warm=cur[2], heavy=True)   # re-verify with a heavier tau search
        out = {"alph": list(alph), "mode": mode, "deletion": law.m, "seed": seed, "ratio_lower_bound": r, "T_bits": T,
               "tau_upper_bits": tau, "p": law.p_full.tolist(), "support": law.support,
               "code": code, "latent_k": lat[2] if lat else 1,
               "latent_q": law.latent_table(lat[1], lat[2]).tolist() if lat else None}
        if best is None or r > best["ratio_lower_bound"]:
            best = out
    return best


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--alph", type=int, nargs="+", required=True, help="alphabet size of each variable")
    ap.add_argument("--mode", choices=["max", "sum"], default="max")
    ap.add_argument("--seconds", type=float, default=60.0, help="budget per worker")
    ap.add_argument("--workers", type=int, default=os.cpu_count() or 1)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--support", type=int, default=0,
                    help="restrict each worker to this many randomly chosen states (exact T needs at most 13)")
    ap.add_argument("--start", help="JSON result whose law seeds the search")
    ap.add_argument("--delete", type=int, default=None,
                    help="deletion budget m (default: the challenge's, n // 2)")
    ap.add_argument("--out", help="where to write the best result (default lab/results/<name>.json)")
    a = ap.parse_args()
    start = json.loads(pathlib.Path(a.start).read_text())["p"] if a.start else None
    m = len(a.alph) // 2 if a.delete is None else a.delete
    jobs = [(tuple(a.alph), a.mode, a.seconds, a.seed + w, start, a.support, m) for w in range(a.workers)]
    t0 = time.time()
    with mp.Pool(a.workers) as pool:
        results = pool.map(worker, jobs)
    best = max(results, key=lambda r: r["ratio_lower_bound"])
    for r in sorted(results, key=lambda r: -r["ratio_lower_bound"]):
        print(f"seed {r['seed']}: ratio >= {r['ratio_lower_bound']:.4f}   T = {r['T_bits']:.5f}  tau <= {r['tau_upper_bits']:.5f}")
    name = a.out or str(pathlib.Path(__file__).resolve().parent / "results" /
                        f"n{len(a.alph)}_m{m}_{'x'.join(map(str, a.alph))}_{a.mode}.json")
    out = pathlib.Path(name)
    out.parent.mkdir(parents=True, exist_ok=True)
    if out.exists() and not a.out:
        old = json.loads(out.read_text())
        if old.get("deletion", 1) == m and old.get("ratio_lower_bound", 0) >= best["ratio_lower_bound"]:
            print(f"kept the better stored result ({old['ratio_lower_bound']:.4f}) in {out}")
            return
    out.write_text(json.dumps(best, indent=1))
    print(f"best ratio >= {best['ratio_lower_bound']:.4f} written to {out}  [{time.time() - t0:.0f}s]")


if __name__ == "__main__":
    main()
