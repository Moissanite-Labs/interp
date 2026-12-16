/* SPDX-License-Identifier: MIT */
#ifndef GEODESIC_RELAX_H
#define GEODESIC_RELAX_H

#include <stddef.h>

/* Arrays are contiguous doubles in row-major order. The caller owns all
   buffers. Functions return zero on success. Output is invalid on failure. */
#define MAX_DIM 32

/* G[m,d,d], grad[m-1,d], out[m-1,d]. Endpoints fixed. */
int direction(size_t m, size_t d, const double *G, const double *grad, double *out);

/* Affine logits W[k,d] x + bias[k]. The damping ridge must be positive. */
typedef struct {
    size_t d, k;
    const double *W, *bias;
    double ridge;
} Fisher;

/* Update the interior of path[m+1,d] in place. */
int relax(const Fisher *f, size_t m, double *path, size_t steps);

/* Advance tip displacement v[d] in place along path[m+1,d]. */
int ladder(const Fisher *f, size_t m, const double *path, double *v);

#endif
