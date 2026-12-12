/* SPDX-License-Identifier: MIT
 * Small noisy multiplicity-three probes. Each branch keeps or discards
 * a whole packet. A shared prefix of retained nodes needs only one QR.
 */
#include "ksy_packets.h"

#include <float.h>
#include <math.h>

#define MAX_NODES 16
#define MAX_COEFF 17

typedef struct {
    double r[MAX_COEFF][MAX_COEFF+1];  /* last column is transformed RHS */
    double residual;
} QR;

typedef struct {
    size_t m, n;
    double rows[MAX_NODES][3][MAX_COEFF+1];
    double best, *out;
} Search;

/* Insert one row by Givens rotations. The discarded component adds
 * to the residual, giving a lower bound for every extension. */
static void insert(QR *qr, size_t n, const double *row) {
    double b[MAX_COEFF+1];
    for (size_t i = 0; i <= n; ++i) b[i] = row[i];
    for (size_t j = 0; j < n; ++j) {
        if (!b[j]) continue;
        double *a = qr->r[j];
        double h = hypot(a[j], b[j]), c = a[j] / h, s = b[j] / h;
        a[j] = h;
        for (size_t i = j+1; i <= n; ++i) {
            double x = a[i];
            a[i] = c*x + s*b[i];
            b[i] = c*b[i] - s*x;
        }
    }
    qr->residual += b[n]*b[n];
}

static void search(Search *p, size_t at, size_t skip, const QR *qr) {
    if (!(qr->residual < p->best)) return;
    if (p->m-at == skip) {
        double x[MAX_COEFF];
        for (size_t i = p->n; i-- > 0;) {
            const double *r = qr->r[i];
            if (!(r[i] > DBL_EPSILON)) return;
            double y = r[p->n];
            for (size_t j = i+1; j < p->n; ++j) y -= r[j]*x[j];
            x[i] = y / r[i];
            if (!isfinite(x[i])) return;
        }
        p->best = qr->residual;
        for (size_t i = 0; i < p->n; ++i) p->out[i] = x[i];
        return;
    }
    QR next = *qr;
    for (size_t j = 0; j < 3; ++j) insert(&next, p->n, p->rows[at][j]);
    search(p, at+1, skip, &next);
    if (skip) search(p, at+1, skip-1, qr);
}

int ksy_consensus(size_t m, size_t degree, size_t errors,
                  const double *nodes, const double *packets, double *out) {
    if (!nodes || !packets || !out || m > MAX_NODES || degree >= MAX_COEFF ||
        errors >= m || 3*(m-errors) <= degree) return 1;
    /* With faults, a square retained system interpolates every subset.
       Roundoff alone would select which packets to discard. */
    if (errors && 3*(m-errors) == degree+1) return 1;
    Search p = {.m=m, .n=degree+1, .best=INFINITY, .out=out};
    for (size_t i = 0; i < m; ++i) {
        double t = nodes[i];
        if (!(fabs(t) <= 1.0)) return 1;
        for (size_t j = 0; j < i; ++j) if (t == nodes[j]) return 1;
        for (size_t j = 0; j < 3; ++j) {
            if (!isfinite(packets[3*i+j])) return 1;
            p.rows[i][j][p.n] = packets[3*i+j];
        }
        /* Multiply each monomial jet by (t + dt) to get the next. */
        p.rows[i][0][0] = 1;
        for (size_t k = 1; k < p.n; ++k) {
            for (size_t j = 0; j < 3; ++j) {
                p.rows[i][j][k] = t * p.rows[i][j][k-1];
                if (j) p.rows[i][j][k] += p.rows[i][j-1][k-1];
            }
        }
    }
    QR qr = {0};
    search(&p, 0, errors, &qr);
    return !isfinite(p.best);
}
