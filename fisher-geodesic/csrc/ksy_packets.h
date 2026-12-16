/* SPDX-License-Identifier: MIT */
#ifndef KSY_PACKETS_H
#define KSY_PACKETS_H

#include <stddef.h>

/* Fit normalized jets [f, f', f''/2] at distinct points in [-1, 1].
 * Discard exactly errors nodes, minimizing the retained squared residual.
 * Require overdetermined retained data when discarding nodes.
 * m <= 16, degree <= 16. Return nonzero on failure, else write degree+1
 * ascending coefficients. */
int ksy_consensus(size_t m, size_t degree, size_t errors,
                  const double *nodes, const double *packets, double *out);

#endif
