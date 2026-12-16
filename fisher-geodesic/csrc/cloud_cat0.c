/* SPDX-License-Identifier: MIT
 * Batched cloud distances and interpolation without an external BLAS.
 */
#include "cloud_cat0.h"

#include <float.h>
#include <math.h>
#include <stdint.h>
#include <string.h>

#define SQUARE (CLOUD_MAX_DIM * CLOUD_MAX_DIM)

static int cholesky(size_t d, const double *a, double *l) {
    for (size_t i = 0; i < d; ++i) {
        for (size_t j = 0; j <= i; ++j) {
            double x = a[i*d+j];
            if (!isfinite(x) || !isfinite(a[j*d+i]) ||
                fabs(x - a[j*d+i]) > 1e-14 + 1e-12*fabs(x)) return 1;
            for (size_t k = 0; k < j; ++k) x -= l[i*d+k]*l[j*d+k];
            if (i == j && !(x > 0)) return 1;
            l[i*d+j] = i == j ? sqrt(x) : x / l[j*d+j];
        }
    }
    return 0;
}

static double dot(size_t d, const double *x, const double *y) {
    double v = 0;
    for (size_t k = 0; k < d; ++k) v += x[k]*y[k];
    return v;
}

/* One-sided Jacobi SVD. Orthogonalize the columns of inv(L_a) L_c,
   stored contiguously as rows of w. The right singular vectors are
   unnecessary. Column norms give relative radii directly. */
static int orthogonalize(size_t d, double *w) {
    for (size_t sweep = 0; sweep < 64; ++sweep) {
        int changed = 0;
        for (size_t i = 0; i < d; ++i) {
            double *p = w + i*d;
            for (size_t j = i+1; j < d; ++j) {
                double *q = w + j*d;
                double a = dot(d, p, p), b = dot(d, q, q), h = dot(d, p, q);
                if (fabs(h) <= 8*DBL_EPSILON*sqrt(a)*sqrt(b)) continue;
                double tau = 0.5*(b - a) / h;
                double t = copysign(1.0 / (fabs(tau) + hypot(1.0, tau)), tau);
                double c = 1.0 / sqrt(1.0 + t*t), s = c*t;
                for (size_t k = 0; k < d; ++k) {
                    double pk = p[k];
                    p[k] = c*pk - s*q[k];
                    q[k] = s*pk + c*q[k];
                }
                changed = 1;
            }
        }
        if (!changed) return 0;
    }
    return 1;
}

static int gram(size_t d, const double *w, double *out) {
    for (size_t i = 0; i < d; ++i) {
        for (size_t j = 0; j <= i; ++j) {
            double x = 0;
            for (size_t k = 0; k < d; ++k) x += w[k*d+i]*w[k*d+j];
            if (!isfinite(x)) return 1;
            out[i*d+j] = out[j*d+i] = x;
        }
    }
    return 0;
}

enum operation { METRICS, GEODESIC, JOIN_MEET };

static int batch(size_t n, size_t d, const double *a, const double *c,
                 const double *param, double *out, enum operation op) {
    if (!n || !d || d > CLOUD_MAX_DIM || !a || !c || !out ||
        (op != JOIN_MEET && !param) || n > SIZE_MAX / sizeof(double) / 3 ||
        n > SIZE_MAX / sizeof(double) / d / d / (op == JOIN_MEET ? 2 : 1))
        return 1;
    double l[SQUARE], r[SQUARE], w[SQUARE];
    for (size_t b = 0; b < n; ++b, a += d*d, c += d*d) {
        double u = param ? param[b] : 0;
        if (!isfinite(u) || (op == GEODESIC && (u < 0 || u > 1)) ||
            cholesky(d, a, l) || cholesky(d, c, r)) return 1;
        if (op == GEODESIC && (u == 0 || u == 1)) {
            memcpy(out, u == 0 ? a : c, d*d*sizeof(double));
            out += d*d;
            continue;
        }
        for (size_t j = 0; j < d; ++j) {
            double *p = w + j*d;
            for (size_t i = 0; i < d; ++i)
                p[i] = i < j ? 0 : (r[i*d+j] - dot(i, l+i*d, p)) / l[i*d+i];
        }
        if (orthogonalize(d, w)) return 1;
        double tail = 0, gap = 0, squared = 0;
        for (size_t j = 0; j < d; ++j) {
            double *p = w + j*d;
            double radius = sqrt(dot(d, p, p));
            if (!(radius > 0) || !isfinite(radius)) return 1;
            if (op == METRICS) {
                double xi = log(radius);
                tail += fmax(0, xi-u) / d;
                gap += fmax(0, xi);
                squared += xi*xi;
                continue;
            }
            /* w stores U diag(exp(xi)). Apply L_a in descending row
               order and change the radii to exp(u xi) or to max/min
               with 1. Reuse the second Cholesky buffer for the meet. */
            double scale = op == GEODESIC ? exp((u-1)*log(radius)) : fmax(1, 1/radius);
            for (size_t i = d; i-- > 0;) {
                double x = dot(i+1, l+i*d, p);
                p[i] = scale*x;
                if (op == JOIN_MEET) r[j*d+i] = fmin(1, 1/radius)*x;
            }
        }
        if (op == METRICS) {
            if (!isfinite(tail)) return 1;
            *out++ = tail;
            *out++ = gap;
            *out++ = sqrt(squared);
            continue;
        }
        if (gram(d, w, out)) return 1;
        out += d*d;
        if (op == JOIN_MEET) {
            if (gram(d, r, out)) return 1;
            out += d*d;
        }
    }
    return 0;
}

int cloud_metrics(size_t n, size_t d, const double *a, const double *c,
                  const double *s, double *out) {
    return batch(n, d, a, c, s, out, METRICS);
}

int cloud_geodesic(size_t n, size_t d, const double *a, const double *c,
                   const double *u, double *out) {
    return batch(n, d, a, c, u, out, GEODESIC);
}

int cloud_join_meet(size_t n, size_t d, const double *a, const double *c, double *out) {
    return batch(n, d, a, c, NULL, out, JOIN_MEET);
}
