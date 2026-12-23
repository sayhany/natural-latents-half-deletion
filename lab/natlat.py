"""Numerics for the natural-latent lab.

Objective (the one in Challenge/A3.lean.in), for a deletion budget m:
    stochastic latent Y:      TC(X | Y) + max_{|D| = m} I(Y; X_D | X_{-D})
    deterministic Z = g(X):   TC(X | Z) + max_{|D| = m} H(Z | X_{-D})
The default budget is the challenge's, m = n // 2 (half of the variables, rounded down); pass
`deletion=1` for the one-deletion objective of the previous challenge A2 (the two agree for n = 2, 3).
`tau` is the infimum of the first, `T` the minimum of the second, and the constant for a law is
T / tau. All numbers returned here are in bits. mode="sum" replaces the max by a sum (for two
variables this is the objective of Lorell's theorem; it is here as a regression check only).

What is exact and what is not:
  * `T_exact` enumerates every set partition of the support. It is the true minimum, in floats.
  * `tau_upper` is a local optimisation over latents, so it is only an UPPER bound on tau.
  * Hence `T_exact / tau_upper` is a floating-point LOWER bound on the constant for that law.
None of this is a proof. `lab/certify.py` turns a result into exact rational bounds, and only a
Lean theorem checked by `scripts/check.sh` counts as a result.
"""
import ctypes, itertools, math, os, pathlib, subprocess
import numpy as np
from scipy.optimize import minimize

LN2 = math.log(2.0)
HERE = pathlib.Path(__file__).resolve().parent
MAX_EXACT_SUPPORT = 13      # Bell(13) = 27.6 million partitions, about 10 s on two cores
_lib = None


def _load():
    global _lib
    if _lib is not None:
        return _lib
    src, out = HERE / "core.c", HERE / "build" / "libcore.so"
    if not out.exists() or out.stat().st_mtime < src.stat().st_mtime:
        out.parent.mkdir(exist_ok=True)
        base = ["gcc", "-O3", "-march=native", "-shared", "-fPIC", "-o", str(out), str(src), "-lm"]
        if subprocess.run(base[:3] + ["-fopenmp"] + base[3:], capture_output=True).returncode != 0:
            subprocess.run(base, check=True)
    lib = ctypes.CDLL(str(out))
    D, I = ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_int)
    lib.exact_T.restype = ctypes.c_double
    lib.exact_T.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.c_int, D, I, I, ctypes.c_double, D, ctypes.c_int, I]
    lib.code_score.restype = ctypes.c_double
    lib.code_score.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.c_int, D, I, I, ctypes.c_double, D, ctypes.c_int, I]
    lib.latent_obj.restype = ctypes.c_double
    lib.latent_obj.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, D, D, I, I, I, I,
                               ctypes.c_double, D, ctypes.c_double, ctypes.c_int, D]
    _lib = lib
    return lib


def _d(a):
    return a.ctypes.data_as(ctypes.POINTER(ctypes.c_double))


def _i(a):
    return a.ctypes.data_as(ctypes.POINTER(ctypes.c_int))


def deletion_sets(n, m):
    """Every set of m coordinates out of n, as sorted tuples (upstream's `DeletionSet n m`)."""
    if not 1 <= m < n:
        raise ValueError(f"deletion budget must satisfy 1 <= m < n, got m = {m}, n = {n}")
    return list(itertools.combinations(range(n), m))


def survivors(state, D):
    """The surviving block X_{-D} of a state, in coordinate order."""
    return tuple(v for j, v in enumerate(state) if j not in D)


def entropy_nats(v):
    v = np.asarray(v, float)
    v = v[v > 0]
    return float(-(v * np.log(v)).sum())


class Law:
    """A finite law on n variables. `alph[i]` is the alphabet size of variable i and `p` lists the
    probabilities in the order of itertools.product(range(alph[0]), ..., range(alph[n-1])).
    `deletion` is the budget m; None means the challenge's m = n // 2."""

    def __init__(self, alph, p, mode="max", deletion=None):
        self.alph = [int(a) for a in alph]
        self.n = len(self.alph)
        self.mode = mode
        self.m = self.n // 2 if deletion is None else int(deletion)
        self.dsets = deletion_sets(self.n, self.m)
        self.nd = len(self.dsets)
        p = np.asarray(p, float)
        states = list(itertools.product(*[range(a) for a in self.alph]))
        if p.shape != (len(states),):
            raise ValueError(f"p must have {len(states)} entries")
        if (p < 0).any() or abs(p.sum() - 1) > 1e-9:
            raise ValueError("p must be a probability vector")
        self.p_full = p / p.sum()
        self.states = states
        keep = [s for s in range(len(states)) if self.p_full[s] > 0]
        self.support = keep
        self.S = len(keep)
        self.p = np.ascontiguousarray(self.p_full[keep])
        xi = np.zeros((self.n, self.S), dtype=np.intc)
        xmi = np.zeros((self.nd, self.S), dtype=np.intc)
        ami = np.zeros(self.nd, dtype=np.intc)
        hxmi = np.zeros(self.nd)
        for i in range(self.n):
            for j, s in enumerate(keep):
                xi[i, j] = states[s][i]
        for d, D in enumerate(self.dsets):
            index = {}
            for j, s in enumerate(keep):
                xmi[d, j] = index.setdefault(survivors(states[s], D), len(index))
            ami[d] = len(index)
            hxmi[d] = entropy_nats(np.bincount(xmi[d], weights=self.p, minlength=len(index)))
        self.xi, self.xmi = np.ascontiguousarray(xi), np.ascontiguousarray(xmi)
        self.ai = np.ascontiguousarray(np.array(self.alph, dtype=np.intc))
        self.ami, self.hxmi = ami, hxmi
        self.hx = entropy_nats(self.p)
        self._sum = 1 if mode == "sum" else 0

    # ---- deterministic side -------------------------------------------------------------
    def T_exact(self):
        """Minimum deterministic score in bits and one optimal code, as a block label per support
        state. Exact up to floating point."""
        if self.S > MAX_EXACT_SUPPORT:
            raise ValueError(f"support of {self.S} states is too large for exact enumeration "
                             f"(limit {MAX_EXACT_SUPPORT}); use T_local for an upper bound")
        best = np.zeros(self.S, dtype=np.intc)
        v = _load().exact_T(self.n, self.nd, self.S, _d(self.p), _i(self.xi), _i(self.xmi), self.hx,
                            _d(self.hxmi), self._sum, _i(best))
        return max(v, 0.0) / LN2, best.tolist()

    def code_score(self, labels):
        """Deterministic score in bits of the code that gives support state s the label labels[s]."""
        lab = np.ascontiguousarray(np.asarray(labels, dtype=np.intc))
        v = _load().code_score(self.n, self.nd, self.S, _d(self.p), _i(self.xi), _i(self.xmi), self.hx,
                               _d(self.hxmi), self._sum, _i(lab))
        return v / LN2

    def T_local(self, rng, restarts=20):
        """Local search over codes for supports too large to enumerate. Only an UPPER bound on T,
        so a ratio built from it proves nothing."""
        best, best_lab = math.inf, None
        for r in range(restarts):
            lab = np.zeros(self.S, dtype=np.intc) if r == 0 else rng.integers(0, min(self.S, 4), self.S).astype(np.intc)
            cur = self.code_score(lab)
            improved = True
            while improved:
                improved = False
                for s in rng.permutation(self.S):
                    old = lab[s]
                    for b in range(min(self.S, int(lab.max()) + 2)):
                        if b == old:
                            continue
                        lab[s] = b
                        v = self.code_score(lab)
                        if v < cur - 1e-12:
                            cur, old, improved = v, b, True
                        lab[s] = old
            if cur < best:
                best, best_lab = cur, lab.copy()
        return best, best_lab.tolist()

    # ---- stochastic side ----------------------------------------------------------------
    def latent_score(self, theta, k, beta=0.0, grad=False):
        """Score in bits of the latent with q(y | state) = softmax(theta[state, :])."""
        th = np.ascontiguousarray(np.asarray(theta, float).reshape(self.S * k))
        g = np.zeros(self.S * k) if grad else None
        v = _load().latent_obj(self.n, self.nd, self.S, k, _d(self.p), _d(th), _i(self.xi), _i(self.ai),
                               _i(self.xmi), _i(self.ami), self.hx, _d(self.hxmi), float(beta),
                               self._sum, _d(g) if grad else None)
        return (v / LN2, g / LN2) if grad else v / LN2

    def tau_upper(self, rng, restarts=6, ks=(2, 3, 4), warm=None):
        """Best stochastic score found, in bits, with its latent (theta, k). An UPPER bound on tau."""
        best = (self.latent_score(np.zeros(self.S), 1), np.zeros(self.S), 1)   # the constant latent
        cands = []
        if warm is not None and warm[1] is not None and len(warm[1]) == self.S * warm[2]:
            cands.append((np.asarray(warm[1]) + 0.05 * rng.standard_normal(self.S * warm[2]), warm[2]))
        for k in ks:
            for r in range(restarts):
                cands.append(((0.3, 1.0, 3.0)[r % 3] * rng.standard_normal(self.S * k), k))
        betas = (0.0,) if self.mode == "sum" else (30.0, 300.0)
        for th, k in cands:
            for beta in betas:
                res = minimize(lambda t: self.latent_score(t, k, beta=beta if beta else 1.0, grad=True),
                               th, jac=True, method="L-BFGS-B", options={"maxiter": 400})
                th = res.x
            v = self.latent_score(th, k)
            if v < best[0]:
                best = (v, th.copy(), k)
        return best

    def latent_table(self, theta, k):
        """q(y | support state) as an S-by-k array."""
        th = np.asarray(theta, float).reshape(self.S, k)
        q = np.exp(th - th.max(axis=1, keepdims=True))
        return q / q.sum(axis=1, keepdims=True)

    def ratio(self, rng, restarts=6, ks=(2, 3, 4), warm=None):
        """(lower bound on T/tau, T, tau upper bound, latent, code). Zero when T is negligible."""
        T, code = self.T_exact()
        if T < 1e-6:
            return 0.0, T, 0.0, None, code
        lat = self.tau_upper(rng, restarts=restarts, ks=ks, warm=warm)
        if lat[0] < 1e-10:
            return 0.0, T, lat[0], lat, code
        return T / lat[0], T, lat[0], lat, code


def law_from_logits(alph, logits, mode="max", deletion=None):
    z = np.asarray(logits, float)
    p = np.exp(z - z.max())
    p[p < 1e-12 * p.max()] = 0.0
    return Law(alph, p / p.sum(), mode=mode, deletion=deletion)
