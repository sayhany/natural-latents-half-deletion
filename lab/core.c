// Fast kernels for the natural-latent lab. Build: see lab/natlat.py (gcc -O3 -march=native -fopenmp).
//
// A system has n variables, S support states and nd deletion sets D (all sets of m coordinates).
// For state s: xi[i*S+s] is the value of X_i, and xmi[d*S+s] is an index for the tuple of the
// surviving coordinates X_{-D} for the d-th deletion set (0 <= index < S).
// All entropies are in nats here; the Python side converts to bits.
#include <math.h>
#include <stdlib.h>
#include <string.h>
#ifdef _OPENMP
#include <omp.h>
#endif

#define MAXN 8
#define MAXD 70   /* binom(8, 4) */
#define MAXS 16
#define MAXA 16

static inline double xlogx(double x) { return x > 0.0 ? x * log(x) : 0.0; }

typedef struct {
  int n, nd, S;
  const double *p; const int *xi, *xmi;
  double HX, HXmi[MAXD];
  double mass[MAXS], fmass[MAXS];
  double mXi[MAXN][MAXS][MAXA], fXi[MAXN][MAXS][MAXA];
  double mXmi[MAXD][MAXS][MAXS], fXmi[MAXD][MAXS][MAXS];
  double FZ, FXi[MAXN], FXmi[MAXD];
  int lab[MAXS], bestlab[MAXS];
  double best;
  int mode_sum;
} St;

static inline void put(St *st, int s, int b, double sign) {
  // add (sign=+1) or remove (sign=-1) state s to block b, keeping the running sums of x log x
  double w = sign * st->p[s], m, f;
  m = st->mass[b] + w; if (m < 1e-300) m = 0.0; f = xlogx(m);
  st->FZ += f - st->fmass[b]; st->mass[b] = m; st->fmass[b] = f;
  for (int i = 0; i < st->n; i++) {
    int v = st->xi[i * st->S + s];
    m = st->mXi[i][b][v] + w; if (m < 1e-300) m = 0.0; f = xlogx(m);
    st->FXi[i] += f - st->fXi[i][b][v]; st->mXi[i][b][v] = m; st->fXi[i][b][v] = f;
  }
  for (int d = 0; d < st->nd; d++) {
    int u = st->xmi[d * st->S + s];
    m = st->mXmi[d][b][u] + w; if (m < 1e-300) m = 0.0; f = xlogx(m);
    st->FXmi[d] += f - st->fXmi[d][b][u]; st->mXmi[d][b][u] = m; st->fXmi[d][b][u] = f;
  }
}

static inline double leaf_score(const St *st) {
  // TC(X|Z) = sum_i H(X_i,Z) - (n-1) H(Z) - H(X);  red_D = H(X_{-D},Z) - H(X_{-D})
  double tc = (st->n - 1) * st->FZ - st->HX, red = 0.0, sum = 0.0;
  for (int i = 0; i < st->n; i++) tc -= st->FXi[i];
  for (int d = 0; d < st->nd; d++) {
    double r = -st->FXmi[d] - st->HXmi[d];
    sum += r; if (d == 0 || r > red) red = r;
  }
  return tc + (st->mode_sum ? sum : red);
}

static void rec(St *st, int s, int nb) {
  if (s == st->S) {
    double sc = leaf_score(st);
    if (sc < st->best) { st->best = sc; memcpy(st->bestlab, st->lab, sizeof(int) * st->S); }
    return;
  }
  for (int b = 0; b <= nb && b < st->S; b++) {
    st->lab[s] = b; put(st, s, b, 1.0);
    rec(st, s + 1, b == nb ? nb + 1 : nb);
    put(st, s, b, -1.0);
  }
}

static void init(St *st, int n, int nd, int S, const double *p, const int *xi, const int *xmi,
                 double HX, const double *HXmi, int mode_sum) {
  memset(st, 0, sizeof(St));
  st->n = n; st->nd = nd; st->S = S; st->p = p; st->xi = xi; st->xmi = xmi; st->HX = HX; st->mode_sum = mode_sum;
  for (int d = 0; d < nd; d++) st->HXmi[d] = HXmi[d];
  st->best = INFINITY;
}

// Exact deterministic optimum: minimum over every set partition of the S support states.
// Returns the score in nats and writes an optimal labelling to best[0..S-1].
double exact_T(int n, int nd, int S, const double *p, const int *xi, const int *xmi,
               double HX, const double *HXmi, int mode_sum, int *best) {
  if (n > MAXN || nd > MAXD || nd < 1 || S > MAXS || S < 1) return NAN;
  int depth = S < 6 ? 1 : 6;          // enumerate all prefixes of this length, then go parallel
  int cap = 256, np = 0;
  int (*pre)[MAXS] = malloc(sizeof(int[MAXS]) * cap);
  int *prenb = malloc(sizeof(int) * cap);
  int cur[MAXS]; memset(cur, 0, sizeof(cur));
  // iterative enumeration of restricted growth strings of length `depth`
  int pos = 1; cur[0] = 0; int mx[MAXS]; mx[0] = 0;
  if (depth == 1) { memcpy(pre[0], cur, sizeof(cur)); prenb[0] = 1; np = 1; }
  else {
    cur[1] = -1;
    while (pos >= 1) {
      cur[pos]++;
      if (cur[pos] > mx[pos - 1] + 1) { pos--; continue; }
      mx[pos] = cur[pos] > mx[pos - 1] ? cur[pos] : mx[pos - 1];
      if (pos == depth - 1) {
        if (np == cap) { cap *= 2; pre = realloc(pre, sizeof(int[MAXS]) * cap); prenb = realloc(prenb, sizeof(int) * cap); }
        memcpy(pre[np], cur, sizeof(cur)); prenb[np] = mx[pos] + 1; np++;
      } else { pos++; cur[pos] = -1; }
    }
  }
  double gbest = INFINITY; int glab[MAXS]; memset(glab, 0, sizeof(glab));
#pragma omp parallel
  {
    St *st = malloc(sizeof(St));
#pragma omp for schedule(dynamic, 1)
    for (int k = 0; k < np; k++) {
      init(st, n, nd, S, p, xi, xmi, HX, HXmi, mode_sum);
      for (int s = 0; s < depth; s++) { st->lab[s] = pre[k][s]; put(st, s, pre[k][s], 1.0); }
      rec(st, depth, prenb[k]);
#pragma omp critical
      { if (st->best < gbest) { gbest = st->best; memcpy(glab, st->bestlab, sizeof(int) * S); } }
    }
    free(st);
  }
  memcpy(best, glab, sizeof(int) * S);
  free(pre); free(prenb);
  return gbest;
}

// Score of one given labelling (nats). Labels must be in 0..S-1.
double code_score(int n, int nd, int S, const double *p, const int *xi, const int *xmi,
                  double HX, const double *HXmi, int mode_sum, const int *lab) {
  if (n > MAXN || nd > MAXD || nd < 1 || S > MAXS) return NAN;
  St *st = malloc(sizeof(St));
  init(st, n, nd, S, p, xi, xmi, HX, HXmi, mode_sum);
  for (int s = 0; s < S; s++) put(st, s, lab[s], 1.0);
  double sc = leaf_score(st); free(st); return sc;
}

// Stochastic score of the latent with conditional law q(y|s) = softmax(theta[s,:]), and its gradient.
//   score = TC(X|Y) + max_D I(Y; X_D | X_{-D})        (sum over D instead of max if mode_sum)
// beta > 0 smooths the max by log-sum-exp (used while optimising); beta <= 0 gives the exact max
// (then the gradient is a subgradient at the active term). Returns nats. grad may be NULL.
double latent_obj(int n, int nd, int S, int k, const double *p, const double *theta,
                  const int *xi, const int *ai, const int *xmi, const int *ami,
                  double HX, const double *HXmi, double beta, int mode_sum, double *grad) {
  if (n > MAXN || nd > MAXD || nd < 1 || k > 64) return NAN;
  double *J = malloc(sizeof(double) * S * k), *q = malloc(sizeof(double) * S * k);
  double *Mt = calloc(k, sizeof(double));
  double Fid = 0.0;
  for (int s = 0; s < S; s++) {
    const double *t = theta + (size_t)s * k; double mx = t[0], z = 0.0;
    for (int y = 1; y < k; y++) if (t[y] > mx) mx = t[y];
    for (int y = 0; y < k; y++) { q[s * k + y] = exp(t[y] - mx); z += q[s * k + y]; }
    for (int y = 0; y < k; y++) {
      q[s * k + y] /= z; double j = p[s] * q[s * k + y];
      J[s * k + y] = j; Mt[y] += j; Fid += xlogx(j);
    }
  }
  double Ft = 0.0; for (int y = 0; y < k; y++) Ft += xlogx(Mt[y]);
  double **Mi = malloc(sizeof(double *) * n), **Mm = malloc(sizeof(double *) * nd);
  double Fi[MAXN], Fm[MAXD], red[MAXD], w[MAXD];
  for (int i = 0; i < n; i++) {
    Mi[i] = calloc((size_t)ai[i] * k, sizeof(double));
    for (int s = 0; s < S; s++) for (int y = 0; y < k; y++) Mi[i][xi[i * S + s] * k + y] += J[s * k + y];
    Fi[i] = 0.0; for (int c = 0; c < ai[i] * k; c++) Fi[i] += xlogx(Mi[i][c]);
  }
  for (int d = 0; d < nd; d++) {
    Mm[d] = calloc((size_t)ami[d] * k, sizeof(double));
    for (int s = 0; s < S; s++) for (int y = 0; y < k; y++) Mm[d][xmi[d * S + s] * k + y] += J[s * k + y];
    Fm[d] = 0.0; for (int c = 0; c < ami[d] * k; c++) Fm[d] += xlogx(Mm[d][c]);
    // I(Y; X_D | X_{-D}) = H(Y | X_{-D}) - H(Y | X) = (H(X_{-D},Y) - H(X_{-D})) - (H(X,Y) - H(X))
    red[d] = (-Fm[d] - HXmi[d]) - (-Fid - HX);
  }
  // TC(X|Y) = sum_i H(X_i,Y) - (n-1) H(Y) - H(X,Y)
  double tc = (n - 1) * Ft + Fid; for (int i = 0; i < n; i++) tc -= Fi[i];
  double rmax = red[0]; int arg = 0;
  for (int d = 1; d < nd; d++) if (red[d] > rmax) { rmax = red[d]; arg = d; }
  double val;
  if (mode_sum) { val = tc; for (int d = 0; d < nd; d++) { val += red[d]; w[d] = 1.0; } }
  else if (beta > 0) {
    double z = 0.0; for (int d = 0; d < nd; d++) { w[d] = exp(beta * (red[d] - rmax)); z += w[d]; }
    for (int d = 0; d < nd; d++) w[d] /= z;
    val = tc + rmax + log(z) / beta;
  } else { for (int d = 0; d < nd; d++) w[d] = (d == arg); val = tc + rmax; }
  if (grad) {
    double wsum = 0.0; for (int d = 0; d < nd; d++) wsum += w[d];
    for (int s = 0; s < S; s++) {
      double D[64]; double avg = 0.0;
      for (int y = 0; y < k; y++) {
        double j = J[s * k + y];
        double lid = j > 0 ? log(j) : -690.0, lt = Mt[y] > 0 ? log(Mt[y]) : -690.0;
        // d/dJ of each x log x sum is log(cell) + 1; the +1 terms cancel across the whole score
        double d = (n - 1) * lt + lid + wsum * lid;
        for (int i = 0; i < n; i++) {
          double a = Mi[i][xi[i * S + s] * k + y];
          d -= a > 0 ? log(a) : -690.0;
        }
        for (int e = 0; e < nd; e++) {
          double b = Mm[e][xmi[e * S + s] * k + y];
          d -= w[e] * (b > 0 ? log(b) : -690.0);
        }
        D[y] = d; avg += q[s * k + y] * d;
      }
      for (int y = 0; y < k; y++) grad[s * k + y] = J[s * k + y] * (D[y] - avg);
    }
  }
  for (int i = 0; i < n; i++) free(Mi[i]);
  for (int e = 0; e < nd; e++) free(Mm[e]);
  free(Mi); free(Mm); free(J); free(q); free(Mt);
  return val;
}
