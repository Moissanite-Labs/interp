/* SPDX-License-Identifier: MIT */
#ifndef CLOUD_CAT0_H
#define CLOUD_CAT0_H

#include <stddef.h>

#define CLOUD_MAX_DIM 32

/* A and C are n row-major SPD matrices of dimension d. Parameters have
   length n. Caller owns disjoint buffers. A nonzero return invalidates out. */

/* out[n,3] contains the normalized tail F_AC(s), total gap Delta(C,A)
   at shift zero and Euclidean distance between log radii. */
int cloud_metrics(size_t n, size_t d, const double *a, const double *c,
                  const double *s, double *out);

/* out[n,d,d] contains the geodesic evaluated at u in [0,1]. */
int cloud_geodesic(size_t n, size_t d, const double *a, const double *c,
                   const double *u, double *out);

/* out[n,2,d,d] contains the pairwise spectral join then meet. */
int cloud_join_meet(size_t n, size_t d, const double *a, const double *c, double *out);

#endif
