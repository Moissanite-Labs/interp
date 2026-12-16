/* SPDX-License-Identifier: MIT
 * Discrete midpoint energy on a small projected tangent space.
 */
#include "geodesic_relax.h"

#include <float.h>
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#define SQUARE (MAX_DIM * MAX_DIM)

static int factor(size_t d, const double *a, double *L) {
    for (size_t i = 0; i < d; ++i) {
        for (size_t j = 0; j <= i; ++j) {
            double x = a[i*d+j];
            if (!isfinite(x) || !isfinite(a[j*d+i]) ||
                fabs(x - a[j*d+i]) > 1e-10 * (1.0 + fabs(x))) return 1;
            for (size_t k = 0; k < j; ++k) x -= L[i*d+k] * L[j*d+k];
            if (i == j && !(x > 0.0)) return 1;
            L[i*d+j] = i == j ? sqrt(x) : x / L[j*d+j];
        }
    }
    return 0;
}

static void solve(size_t d, const double *L, double *x) {
    for (size_t i = 0; i < d; ++i) {
        for (size_t j = 0; j < i; ++j) x[i] -= L[i*d+j] * x[j];
        x[i] /= L[i*d+i];
    }
    for (size_t i = d; i-- > 0;) {
        for (size_t j = i+1; j < d; ++j) x[i] -= L[j*d+i] * x[j];
        x[i] /= L[i*d+i];
    }
}

/* For step u, let p_e = G_e (u_{e+1} - u_e). Solving
   D^T G D u = -grad gives p_e = p_0 + prefix_e(grad).
   The fixed endpoints impose sum_e inv(G_e) p_e = 0, determining p_0.
   Only d x d solves are needed even for long paths. */
int direction(size_t m, size_t d, const double *G, const double *grad, double *out) {
    if (!G || !grad || !out || !d || d > MAX_DIM || m < 2 ||
        m > SIZE_MAX / sizeof(double) / d / d) return 1;
    double sum[SQUARE] = {0}, p[MAX_DIM] = {0}, prefix[MAX_DIM] = {0};
    double L[SQUARE], x[MAX_DIM], u[MAX_DIM] = {0};
    for (size_t e = 0; e < m; ++e) {
        if (factor(d, G+e*d*d, L)) return 1;
        for (size_t j = 0; j < d; ++j) {
            memset(x, 0, d*sizeof(*x));
            x[j] = 1.0;
            solve(d, L, x);
            for (size_t i = 0; i < d; ++i) {
                sum[i*d+j] += x[i];
                p[i] -= x[i] * prefix[j];
            }
        }
        if (e+1 < m)
            for (size_t i = 0; i < d; ++i) prefix[i] += grad[e*d+i];
    }
    if (factor(d, sum, L)) return 1;
    solve(d, L, p);
    for (size_t e = 0; e+1 < m; ++e) {
        if (factor(d, G+e*d*d, L)) return 1;
        memcpy(x, p, d*sizeof(*x));
        solve(d, L, x);
        for (size_t i = 0; i < d; ++i) {
            u[i] += x[i];
            p[i] += grad[e*d+i];
            if (!isfinite(u[i])) return 1;
            out[e*d+i] = u[i];
        }
    }
    return 0;
}

static int valid(const Fisher *f, size_t m) {
    return f && f->W && f->bias && f->d && f->d <= MAX_DIM &&
           f->k && f->k <= SIZE_MAX / sizeof(double) / f->d &&
           isfinite(f->ridge) && f->ridge > 0.0 &&
           m >= 1 && m < SIZE_MAX / sizeof(double) / f->d / f->d;
}

static double logit(const Fisher *f, size_t r, const double *x) {
    double z = f->bias[r];
    for (size_t i = 0; i < f->d; ++i) z += f->W[r*f->d+i] * x[i];
    return z;
}

/* Return E(a,b) with G at (a+b)/2. Both endpoint derivatives contain
   1/4 E_p[(w-Ew) ((w-Ew).(b-a))^2], the derivative through softmax. */
static double edge(const Fisher *f, const double *a, const double *b,
                   double *G, double *left, double *right) {
    const size_t d = f->d;
    double mid[MAX_DIM], v[MAX_DIM], mean[MAX_DIM] = {0};
    double max = -INFINITY, norm = 0.0, energy = 0.0;
    for (size_t i = 0; i < d; ++i) {
        mid[i] = 0.5 * (a[i] + b[i]);
        v[i] = b[i] - a[i];
        energy += f->ridge * v[i] * v[i];
        right[i] = f->ridge * v[i];
        left[i] = -right[i];
        for (size_t j = 0; j < d; ++j) G[i*d+j] = i == j ? f->ridge : 0.0;
    }
    for (size_t r = 0; r < f->k; ++r) max = fmax(max, logit(f, r, mid));
    for (size_t r = 0; r < f->k; ++r) {
        double w = exp(logit(f, r, mid) - max);
        norm += w;
        for (size_t i = 0; i < d; ++i) mean[i] += w * f->W[r*d+i];
    }
    for (size_t i = 0; i < d; ++i) mean[i] /= norm;
    for (size_t r = 0; r < f->k; ++r) {
        double p = exp(logit(f, r, mid) - max) / norm;
        double u[MAX_DIM], s = 0.0;
        for (size_t i = 0; i < d; ++i) {
            u[i] = f->W[r*d+i] - mean[i];
            s += u[i] * v[i];
        }
        energy += p * s * s;
        for (size_t i = 0; i < d; ++i) {
            right[i] += p * u[i] * s * (1.0 + 0.25*s);
            left[i] += p * u[i] * s * (-1.0 + 0.25*s);
            for (size_t j = 0; j < d; ++j) G[i*d+j] += p * u[i] * u[j];
        }
    }
    return 0.5 * energy;
}

static double objective(const Fisher *f, size_t m, const double *x,
                        double *G, double *grad) {
    const size_t d = f->d;
    double total = 0.0, left[MAX_DIM], right[MAX_DIM];
    for (size_t e = 0; e < m; ++e) {
        total += edge(f, x+e*d, x+(e+1)*d, G+e*d*d, left, right);
        for (size_t j = 0; j < d; ++j) {
            if (e) grad[(e-1)*d+j] += left[j];
            if (e+1 < m) grad[e*d+j] = right[j];
        }
    }
    return total;
}

int relax(const Fisher *f, size_t m, double *path, size_t steps) {
    if (!valid(f, m) || m < 2 || !path || !steps) return 1;
    const size_t d = f->d, n = (m-1)*d;
    double *G = malloc(m*d*d*sizeof(double)), *grad = malloc(n*sizeof(double));
    double *u = malloc(n*sizeof(double)), *trial = malloc((m+1)*d*sizeof(double));
    int status = 1;
    if (!G || !grad || !u || !trial) goto done;
    memcpy(trial, path, (m+1)*d*sizeof(double));
    double E = objective(f, m, path, G, grad);
    if (!isfinite(E)) goto done;
    for (size_t s = 0; s < steps; ++s) {
        if (direction(m, d, G, grad, u)) goto done;
        double slope = 0.0;
        for (size_t i = 0; i < n; ++i) slope += grad[i] * u[i];
        if (!isfinite(slope) || slope > 0.0) goto done;
        if (slope >= -1e-23) break;
        double t = 1.0;
        for (;;) {
            for (size_t i = 0; i < n; ++i) trial[d+i] = path[d+i] + t*u[i];
            double value = objective(f, m, trial, G, grad);
            /* At stationarity, roundoff can exceed the predicted decrease. */
            if (isfinite(value) && value <= E + 1e-4*t*slope + 8.0*DBL_EPSILON*E) {
                memcpy(path+d, trial+d, n*sizeof(double));
                E = value;
                break;
            }
            t *= 0.5;
            if (t < 1e-12) goto done;
        }
    }
    status = 0;
done:
    free(G);
    free(grad);
    free(u);
    free(trial);
    return status;
}

/* Make x, m, y stationary at m. For the diagonal we hold x,y fixed and
   solve for m. For reflection we hold x,m fixed and solve for y.
   The leading Jacobian is G(x,m)+G(m,y) or -G(m,y), respectively. */
static int stationary(const Fisher *f, const double *x, double *m, double *y,
                      int reflect) {
    const size_t d = f->d;
    double A[SQUARE], B[SQUARE], L[SQUARE], u[MAX_DIM], v[MAX_DIM], tmp[MAX_DIM];
    for (int k = 0; k < 32; ++k) {
        edge(f, x, m, A, tmp, u);
        edge(f, m, y, B, v, tmp);
        if (!reflect)
            for (size_t i = 0; i < d*d; ++i) B[i] += A[i];
        if (factor(d, B, L)) return 1;
        for (size_t i = 0; i < d; ++i) u[i] += v[i];
        solve(d, L, u);
        double delta = 0.0;
        for (size_t i = 0; i < d; ++i) {
            if (!isfinite(u[i])) return 1;
            delta = fmax(delta, fabs(u[i]));
            if (reflect) y[i] += u[i];
            else m[i] -= u[i];
        }
        if (delta < 1e-14) return 0;
    }
    return 1;
}

/* Schild's ladder transports a finite displacement. Subdivide long sides
   before calling to keep both local geodesic solves in their basins. */
int ladder(const Fisher *f, size_t m, const double *path, double *v) {
    if (!valid(f, m) || !path || !v) return 1;
    const size_t d = f->d;
    double mid[MAX_DIM], tip[MAX_DIM], y[MAX_DIM];
    for (size_t e = 0; e < m; ++e) {
        const double *x = path+e*d;
        for (size_t i = 0; i < d; ++i) {
            y[i] = x[d+i];
            tip[i] = x[i] + v[i];
            mid[i] = (tip[i] + y[i]) * 0.5;
        }
        if (stationary(f, tip, mid, y, 0)) return 1;
        for (size_t i = 0; i < d; ++i) tip[i] = 2.0*mid[i] - x[i];
        if (stationary(f, x, mid, tip, 1)) return 1;
        for (size_t i = 0; i < d; ++i) v[i] = tip[i] - y[i];
    }
    return 0;
}
